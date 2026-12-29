# RFD 8: position-independent images, and UEFI applications

State: **accepted** 2026-12-29, both parts; built 2026-12-29. Written 2026-12-29, against `vestrac` at `4c9c467`.

## The problem

`vestrac` links a freestanding image to run at the one address its linker script
says. Code for a target without a system is compiled with static relocations,
and no key or flag changes that. There is also no target whose output is a UEFI
application.

A boot loader needs both. UEFI loads a PE32+ file wherever it has room, and a
kernel that is loaded at an address chosen at boot has to be position
independent.

## Evidence

The second blind pilot (2026-12-29) built this pipeline around the compiler:

1. `vestrac build --emit-bitcode`
2. `llc -relocation-model=pic`
3. `ld.lld -pie`
4. its own ELF to PE32+ converter, about 180 lines

It works, and it booted under edk2 on `aarch64` and `x86_64`. It also loses what
the compiler checks about the code it makes: `vestrac audit --stack` measures the
compiler's own code, and `llc` makes other code, without the profile's passes and
settings unless each is repeated by hand.

`--emit-object` in place of step 1 does not work: a static object cannot be
linked with `-pie` on `x86_64`, and the object has no `memcpy`, `memmove`,
`memset` or `memcmp`.

One pilot. No other tree here loads an image at an address it did not choose.

## Proposal

### A. `pie` on an image

```toml
[[image]]
name = "kernel"
kind = "program"
entry = "start"
pie = true
```

- Allowed on an image that has an `entry`. Every package linked into it is
  compiled position independent.
- It is linked as a static position-independent executable. The only dynamic
  relocations left are the relative ones of the target; any other is a build
  error.
- **The program applies them** before it uses an address that is held in data: a
  `static` that holds a `StrConst`, an `fn` or a `dyn` value is wrong until then.
  The compiler does not do it. This is a new item in what a freestanding program
  must supply (§13), and a condition of §15.

### B. Targets `aarch64-uefi` and `x86_64-uefi`

- `os` is `uefi`, so `cfg.os == .uefi` selects code for it.
- An image has an `entry`, declared `@extern("efiapi")`. It is written as PE32+
  with its base relocations, which the firmware applies, so it needs no `pie`
  and no code of its own for relocating.
- The C ABI of the target is that of UEFI: on `x86_64`, `@extern("C")` is the
  Microsoft convention, not System V.
- There is no system (§13.3): everything is linked in, and the program has a
  `@panic_handler`. The toolchain offers the runtime symbols, as elsewhere.
- No red zone, and the same assumptions about unaligned access as on a
  freestanding machine (§13).

## What was tried

With bitcode from `vestrac` retargeted by hand, `llc -mtriple=...-unknown-windows`
and then `lld-link /subsystem:efi_application` wrote a PE32+ EFI application for
both architectures, with no converter. `x86_64` also needed a definition of
`_fltused`, a marker symbol that the compiler would define. The program was
empty, neither was booted, and retargeting bitcode keeps the System V lowering of
C arguments, so this shows that the linker step works and nothing more.

## Cost

- **A** is small: a manifest key, the relocation model, `-pie` and a check of the
  relocations in the output.
- **B** is larger: the C argument lowering of the Microsoft convention on
  `x86_64` for the whole target (`efiapi` has it for single functions), COFF
  sections and symbols for statics, fibers and the stack check, `lld-link` as a
  second linker, and module-level `asm` written for ELF not carrying over.

**A** can be built and used without **B**.

## Against

- **A** gives the program a duty that nothing checks: code that reads a relocated
  address too early gets a wrong one, silently.
- **B** adds a second object format to maintain for one kind of program.
- The pilot's way works today.

## Alternatives

- **Only A, and leave PE32+ to tools.** The converter stays in each project, and
  the compiler's checks then apply to the code that is shipped.
- **The toolchain converts ELF to PE32+.** No COFF back end, but `efiapi` would
  still have to be written on every function the firmware calls or is called by,
  as now.

## Not part of this

- `--emit-object` leaving out the runtime symbols. §13 already says the toolchain
  offers them, so this is for the compiler to fix.
- `main` arguments and file access for host tools. Another RFD.

## Decision

Accepted by the owner, 2026-12-29, with B: any operating system project needs
it, or does what the pilot did. It is in `SPEC.md` §13.2.

Writing it into the specification settled what the proposal left open:

- The compiler makes no word of its own that needs relocating in a `pie` image.
- `pie` is an error on a `uefi` target, on an image without an `entry` or with
  `exports`, and on a target that names a `system`.
- A `uefi` target is treated as a freestanding one wherever nothing else is said.
  `cfg.os == .freestanding` is false on it.
- `objects` are COFF there, and `linker-script` is an error.

## Review

An independent review of the wording, 2026-12-29, found it unsafe to build from,
and its corrections are in `SPEC.md`. What the proposal above has wrong:

- **The compiler does put addresses in data today:** the method tables of `dyn`
  values, the pointer tables LLVM makes for a `match` in a release build, and the
  table through which an `@extern` `static` is reached. Building `pie` includes
  removing all three: offsets in place of addresses in method tables, no lookup
  tables of pointers, and `@extern` items reached directly.
- **`_fltused`** is needed by the `-windows` triple that was tried, not by
  `x86_64-unknown-uefi`.
- **The `aarch64` triple matters.** `aarch64-pc-windows-msvc` passes variadic
  floating-point arguments as Windows does, not as UEFI does.
- **`x86_64-uefi` calls `__chkstk`** for a large frame, a symbol the toolchain
  has to supply.
- **`@thread_local`** compiles for these triples to Windows accesses that do not
  work under UEFI, so it is refused.

## Built

2026-12-29. `compiler/RunTests/pie/` is loaded away from where it was linked and
boots on `aarch64` and `riscv64`; `compiler/RunTests/uefi/` boots under the
firmware QEMU comes with on `aarch64` and `x86_64`, with the C ABI checks of
`cabi/`. Neither has run on hardware.

Building it found:

- **A word the program must relocate that no `static` holds.** A `const` that is
  viewed in place (§5.4) is static data, and one holding a `StrConst` needs
  relocating. §13.2 asked the program to relocate before reading such a `static`
  only; it now names a `const` viewed in place too.
- **`x86_64-uefi` takes no `probe-stack`,** which LLVM reads there as the name of
  the function to call.
- **The fiber routines keep System V on `x86_64-uefi`** and are called by that
  convention.

