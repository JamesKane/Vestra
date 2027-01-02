# 8. The package manifest: a design draft

Written 2026-12-27. The four decisions in §9 are made; the rest is **a proposal, and not part of the specification** until SPEC.md says it. SPEC.md refers to a package manifest in a dozen places and lists its format as open (§16).
Two things now wait for it: checking inactive `@when` branches (§10), and dynamic libraries (§13). No compiler reads this yet, and nobody has reviewed it.

## 1. In short

- One file for each package, `Vestra.toml`, in TOML, at the package's root. All paths are relative to it, use `/`, and stay inside it, except those of dependencies.
- It describes; it does not compute. There are no scripts, conditions, globs or environment variables, and **a build runs no code of a package**. Generated sources are made by another tool beforehand, and listed like any others.
- It has two parts. **Package facts** hold wherever the package is used. **Build choices** count only in the package that is being built, and are ignored in a dependency.
- An unknown key is an error, as an unknown attribute is (SPEC §3).
- Where order matters (§10 tries things "in manifest order") the format uses lists, since TOML tables have no order.

## 2. A library

```toml
[package]
name = "codec"
targets = ["aarch64-macos", "x86_64-linux", "vectraos-aarch64"]
features = ["simd", "trace"]
forbid = ["Mmio", "Asm"]
comptime-steps = 4_000_000

[[option]]
name = "tables"
values = ["small", "fast"]

[modules]
"codec" = ["src/codec.vst"]
"codec.huffman" = ["src/huffman/decode.vst", "src/huffman/tables.vst"]

[dependencies]
std = { toolchain = true }
platform = { path = "../platform" }
bits = { path = "../bits", features = ["wide"], options = { order = "msb" } }
```

- **`name`** is one identifier. The first part of every module's name is its package's name: `codec.huffman` belongs to `codec`. So an `import` shows which package it reaches, and no search or renaming is needed.
- **`[modules]`** lists each module's files, one by one (§6.1). A `.vst` file below the root that no module lists is an error, so a forgotten file is noticed. A package nested in another has a manifest of its own, and its files do not count.
- **`targets`** are the ones the package is meant for, in the order that §10 uses.
- **`features`** are off unless something turns them on. **An option** takes one of its values, which are strings; the first is the default. `cfg.has` and `cfg.option` see only the package's own. Naming one that is not declared is an error.
- **`forbid`** applies to every module of the package, in addition to what each module's header forbids.
- **`comptime-steps`** is the budget of §10 for evaluations written in this package.

## 3. Dependencies

- `path` names the folder of another package. `toolchain = true` takes a package that comes with the compiler. `interface` names an interface file (§13.1), for a library that was built elsewhere.
- Only a package that is listed can be imported. What a dependency depends on is not importable through it.
- **A program contains one build of each package.** Two packages of one name are an error, whatever their paths. This is what "at most one conformance" (§7.3) and "one home" (§13.1) rest on.
- So the requests of all users are joined. A feature is on if anyone asks for it, and must therefore only add. If two users ask for different values of an option, that is an error, which the package being built can settle by listing the dependency itself.
- **There are no version numbers.** The source tree says what is built. Fetching and version selection can come later, as a tool that writes `path` entries.

## 4. Targets

```toml
[[target]]
name = "vectraos-aarch64"
base = "aarch64-freestanding"
os = "vectraos"
cpu = "cortex-a76"   # a processor LLVM names, not an architecture level
```

- The compiler knows a list of names, such as `aarch64-macos`, `x86_64-linux` and `riscv64-freestanding`. Each fixes `arch`, `os`, `endian`, `pointerBits`, a baseline processor, the guard size (§9.1) and the fiber reserve (§12.7).
- A package may define another from a `base`, and change its `os`, `cpu`, `guard-size` and `thread-local`. Packages that depend on it, directly or not, may use the name. Two definitions of one name are an error. A system keeps its targets in a small package without dependencies, `platform` in these examples, since every other package needs them.
- `cfg.os == .vectraos` is legal in a package if one of its `targets` has that `os`. Otherwise the name is unknown, and a misspelling is noticed.

## 5. Build choices

```toml
[package]
name = "player"
targets = ["vectraos-aarch64"]

[modules]
"player" = ["src/main.vst"]

[dependencies]
std = { toolchain = true }
platform = { path = "../platform" }
vos = { path = "../vos" }
codec = { path = "../codec", features = ["simd"] }

[[image]]
name = "player"
kind = "program"
main = "player.run"
uses = ["system"]
c-libraries = ["vulkan"]
panic = "abort"

[profile.debug]
stack-factor = 4

[profile.release]
optimize = "speed"
debug-info = true
```

**`[[image]]`** is one result of the build (§13.1). `vestra build` makes them all, or those that are named.

| Key | Meaning |
|---|---|
| `name` | the image's name, without the target's prefix or ending |
| `kind` | `"program"`, `"library"` (Vestra interface) or `"c-library"` |
| `main` | for a program under an operating system: the function it starts with, with no parameters and a result of `Unit` or `Int32` |
| `entry` | for a freestanding program, instead of `main`: the symbol where it starts |
| `exports` | for a `library`: the packages whose interface it offers |
| `copies` | packages to copy into this image instead of giving them one home (§13.1). They may declare no `static`. An image that uses this one and links the same package gets a copy too |
| `uses` | Vestra libraries to load with it: an image of this manifest or of a dependency's. A package that such a library exports comes from there; every other one is linked in |
| `c-libraries` | C libraries to load with it (§13) |
| `objects` | object files to link in, made by other tools |
| `linker-script` | a script for the target's linker |
| `panic` | `"abort"`, `"hang"` or `"reset"`: a handler from the toolchain. Without the key the program has its own `@panic_handler` (§9). Both, or neither, is an error |
| `targets` | those it is built for, if not all of the package |

**`[profile.debug]` and `[profile.release]`** are the two values of `cfg.profile`. Each may set `optimize` (`"none"`, `"size"`, `"speed"`), `debug-info`, and `stack-factor` (§12.7, default 1). `"size"` has no effect on a program without an operating system that computes the remainder of a float ([09](09-backend.md)). No setting changes what a program means or which traps it has (§9.1).

**`[build]`** holds what must be equal for everything linked together: `nofp = true` (§12.3).

## 6. A system with shared libraries, and a kernel

```toml
[package]
name = "vos"
targets = ["vectraos-aarch64"]

[modules]
"vos" = ["src/vos.vst"]

[dependencies]
std = { toolchain = true }
platform = { path = "../platform" }
io = { path = "../io" }
sched = { path = "../sched" }

[[image]]
name = "system"
kind = "library"
exports = ["vos", "io", "sched"]
copies = ["std"]
```

```toml
[package]
name = "kernel"
targets = ["aarch64-freestanding", "x86_64-freestanding"]
features = ["smp"]

[modules]
"kernel.boot" = ["boot/start.vst"]
"kernel.ipc" = ["ipc/port.vst", "ipc/queue.vst"]

[build]
nofp = true

[[image]]
name = "kernel"
kind = "program"
entry = "_start"
linker-script = "ld/kernel.ld"
objects = ["build/firmware.o"]
```

**Not buildable yet:** a review pointed out that the compiler cannot know how a program starts, aborts or loads a library on a system of one's own, here `vectraos`. SPEC.md §13.2 therefore makes `main`, `uses`, `panic = "abort"` and libraries errors there, until it is designed what such a system supplies. The examples with `player` and `vos` show what is intended. Until then such a program has an `entry` and is linked as one image.

Where this draft and SPEC.md §13.2 differ, SPEC.md is right.

## 7. What is left out

- **A registry, version ranges and a lock file.** See §3.
- **Build scripts.** A generator such as `idlc` runs before `vestra`, under whatever builds the rest of the system.
- **Tests and benchmarks.** SPEC.md does not say yet how a test is written.
- **Shared settings for many packages.** With a hundred packages, `targets` is repeated a hundred times. A list shared through a file could be added, if this turns out to hurt.
- **Demanding a ban from a dependency,** such as "this package may not use `RawMemory`". `vestra audit` shows it today.
- **Loadable and reloadable images** (`docs/07-dynamic-linking.md`), as further values of `kind`.

## 8. What it settles in SPEC.md

- §10: the targets, features and options that inactive branches are checked against, and their order.
- §13 and §13.1: which libraries a program uses, which packages a library exports or copies, and the stack factor.
- **A gap:** nothing in SPEC.md says where a program under an operating system starts. `main` does, without a reserved name.
- **A contradiction:** §13 lets the manifest choose the panic behaviour, while §9 demands exactly one `@panic_handler`. The key `panic` supplies the handler.
- **A correction:** §13 lists the panic behaviour with the facts of a package. It belongs to the program.

## 9. Decided (2026-12-27)

The user agreed to all four.

1. Every file is listed by name, without globs. A module is closed (§6.1), and the list shows in review who joins it. The price is a line for each new file; the compiler names a file that is missing from the list.
2. A module's name begins with its package's name.
3. A build runs no code from packages.
4. There are no version numbers for now.
