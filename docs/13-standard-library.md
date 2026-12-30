# A first standard library

**Status:** built on 2026-12-29 as written here, in `std/`. The run tests are in
`compiler/RunTests/std/` and the refused lock order is `conformance/extra/X43.vst`.
The questions at the end were answered as this design had them.

## Why

Three runs of the VectraOS kernel pilot each wrote the same small utilities: a ranked
ticket lock (copied from the guide), byte comparison, fixed-capacity text and number
printing. No library shipped with `vestrac`, although a manifest could already say
`std = { toolchain = true }`.

## Rules for anything in it

- It works without an operating system: no allocation, no system call, no `@extern`.
  Modules declared only under one, `std.process`, `std.fs`, `std.io` and
  `std.time`, are the exception.
- It needs no language change.
- A module forbids every unsafe capability that it does not need.
- Nothing is in it because it might be useful: each item has been written by hand at
  least twice.

## Wiring

- The source is a package named `std` in `std/` at the root of this repository.
- `vestrac` gives a `toolchain = true` dependency named `std` its folder, and from
  there it is an ordinary package.
- The folder is found at `$VESTRA_STD`, then beside the installed compiler
  (`../share/vestra/std`), then in the source tree the compiler was built from.
- It is built for the targets of whoever uses it. The `targets` its manifest lists
  are what its `@when` branches are checked against (`SPEC.md` §10).
- A trap reports a file of a package as `std/text.vst`, not by where it is, so two
  machines build the same bytes.
- `audit` lists its discharges with everyone else's.

## The modules

They build and run in debug and release on `aarch64-macos`, and a program using all
three builds for `aarch64-freestanding`. It has not been booted, and the lock has
not been contended.

### `std.sync` (forbids `Mmio`, `Asm`, `Extern`)

```vestra
public unique struct Rank[const Cur: Int]
@nopanic public func rootRank() -> Rank[0]

public unique struct Lock[T: Escapable, const R: Int] where R > 0 {
    public comptime static func make(_ value: sink T) -> Lock[T, R]
    public func hold[const Held: Int, Out: Escapable](
        _ rank: inout Rank[Held],
        _ body: sink nonescaping linear (inout T, inout Rank[R]) -> Out
    ) -> Out where R > Held
}
```

It is the guide's lock unchanged. Two limits come with it and must be in its
documentation: it does not mask interrupts, and `rootRank()` is public, so the order
also rests on review.

### `std.text` (forbids all four)

```vestra
@nopanic public func equal(_ a: Span[UInt8], _ b: Span[UInt8]) -> Bool
@nopanic public func startsWith(_ text: Span[UInt8], _ prefix: Span[UInt8]) -> Bool
@nopanic public func nextWord(_ text: Span[UInt8], from: Int, separator: UInt8 = 32) -> (Int, Int)?
@nopanic public func decimal(_ text: Span[UInt8]) -> UInt?

public struct FixedText[const N: Int] where N > 0 {
    public comptime static func empty() -> FixedText[N]
    public inout func push(_ byte: UInt8) -> Bool          // false when full
    public inout func append(_ bytes: Span[UInt8]) -> Bool // all or nothing
    public func bytes() -> Span[UInt8]
    public func count() -> Int
    public inout func clear()
}
```

A full `FixedText` says so by what `push` and `append` return.

### `std.fmt` (forbids all four)

```vestra
public func decimal[const N: Int](_ out: inout text.FixedText[N], _ value: UInt) -> Bool where N > 0
public func hex[const N: Int](_ out: inout text.FixedText[N], _ value: UInt) -> Bool where N > 0
```

It writes text and sends it nowhere: where it goes is the caller's.

### `std.process` (RFD 9)

Declared where `cfg.os` is `.macos`, `.linux` or `.windows`. `SPEC.md` §13.2 has
what it promises.

```vestra
public enum CommandLine {
    public static func arguments() -> Arguments
}
public struct Arguments {
    public let count: Int                              // the program's name is the first
    @bounded(by: self) public func bytes(_ index: Int) -> Span[UInt8]
}
```

It is the one module that needs the compiler: the `main` it writes keeps `argc` and
`argv` in two words that `std.process` declares as `@extern` statics. It discharges
`Extern` and `RawMemory` to read them.

### `std.fs` (forbids `Mmio`, `Asm`)

**Added** on 2026-12-29, after the rest.

Two projects wrote file access by hand: the kernel pilot's image tool and the
`bwa` port. Both terminate paths, read a whole file into a `malloc` buffer and
free it in a `deinit`. The tool's open flags are those of macOS, so on Linux it
would open files wrongly, and it cuts a file over 4 MiB short without saying so.

Declared where `cfg.os` is `.macos` or `.linux`. It forbids `Mmio` and `Asm`.

```vestra
/// The authority to open a file by name.
public capability struct Files {
    private let token: Unit
    public static func system() -> Files
}

public enum Error {
    case notFound; case denied; case exists; case isDirectory; case noSpace
    case badPath                        // too long, or holds a zero byte
    case other(Int32)                   // the system's `errno`
}

public unique struct File {
    public static func open(_ path: Span[UInt8]) using Files throws(Error) -> File    // to read
    public static func create(_ path: Span[UInt8]) using Files throws(Error) -> File  // made, or emptied
    public static func append(_ path: Span[UInt8]) using Files throws(Error) -> File
    public inout func read(into buffer: inout MutSpan[UInt8]) throws(Error) -> Int    // 0 at the end
    public inout func write(_ bytes: Span[UInt8]) throws(Error)                      // all of it
    public sink func close() throws(Error)
    // `deinit` closes and drops the error.
}

/// A whole file, in memory of its own that its `deinit` frees.
public unique struct Contents {
    @bounded(by: self) public func bytes() -> Span[UInt8]
}

public func read(_ path: Span[UInt8]) using Files throws(Error) -> Contents
public func write(_ path: Span[UInt8], _ bytes: Span[UInt8]) using Files throws(Error)
```

- A path is bytes, as `std.process` gives an argument: `"a.txt".bytes()`.
- A program writes `with fs.Files = fs.Files.system() { ... }` once. An open
  `File` needs no capability: it holds its own authority (`SPEC.md` §8.3).
- Anyone can make a `Files`. It records which functions open files, and lets
  `forbid` and `@without` rule it out. It does not stop a module that has not
  forbidden it, and a test cannot put a false file system in its place.
- `read` grows its buffer as it goes, so a pipe works and nothing is cut short.

**It departs from two of the rules above.** It calls the C library, as
`std.process` does, and `Contents` allocates, which nothing else in `std` does.
Both are in modules declared only under an operating system.

**Left out:** seeking, directories, removing and renaming, file metadata,
Windows, and reads that suspend a fiber (they block the thread). Mapping a file
is left out because another process can change what a `Span` over it views.

**Tests.** `compiler/RunTests/std/files.vst`: writing, reading back, appending,
the failures that can be brought about, and a file larger than the first buffer.
It runs on `aarch64-macos` and `x86_64-macos`. For Linux it is only linked, where
`zig` is installed, so the Linux constants are checked by reading and not by
running.

## The four small gaps

**Added** on 2026-12-29.

A function name is declared once in a module, whatever its types or labels, so
text and bytes have different names.

### `std.io`: standard output and error

Declared where `cfg.os` is `.macos` or `.linux`.

```vestra
public func print(_ text: Str)                        // the text and a newline
public func write(_ bytes: Span[UInt8]) -> Bool       // exactly these; false if not all went
public func printError(_ text: Str)                   // as `print`, to standard error
public func writeError(_ bytes: Span[UInt8]) -> Bool
```

- **No capability.** A program is given these streams and does not open them,
  and a line printed to see what a function does should not change its
  signature. So `forbid` cannot rule them out.
- **Nothing is buffered.** Each call writes to the system, so a line costs a
  call for `print` and is best built in a `FixedText` first. Output written
  through C's `putchar` is buffered, and the two may come out of order.
- `print` drops a failure, and `write` is the one that reports it. A closed
  pipe ends the program, as it does in C.
- What the compiler says where `print` is not found names `std.io`.

Reading standard input is left out: no program here has needed it.

### `std.fmt`: signed numbers

```vestra
public func signed[const N: Int](_ out: inout text.FixedText[N], _ value: Int) -> Bool where N > 0
```

### `std.mem`: filling and copying a span

Everywhere, and forbids all four unsafe capabilities.

```vestra
@nopanic public func fill[T: Trivial](_ out: sink MutSpan[T], repeating value: T)
@nopanic public func copyInto[T: Trivial](_ out: sink MutSpan[T], from source: Span[T]) -> Bool
```

`copyInto` writes `source` to the front of `out`, or nothing where it does not
fit. A part of a buffer is named by slicing it. The parameter is `sink` so that
`mem.fill(buffer.mutSpan(), repeating: 0)` can be written; a view held in a
variable is moved by the call, and a slice of it is not.

### `std.endian`: integers in a byte order

Everywhere, and forbids all four.

```vestra
@nopanic public func readU16LE(_ data: Span[UInt8], at offset: Int) -> UInt16?   // and U32, U64, and BE
@nopanic public func writeU16LE(_ out: sink MutSpan[UInt8], at offset: Int, _ value: UInt16) -> Bool
```

`nil` or `false` where the value does not lie wholly inside. They are written
with shifts, so they mean the same on a machine of either order.

### `std.time`: a clock that does not go back

Declared where `cfg.os` is `.macos` or `.linux`.

```vestra
public func monotonicNanos() -> UInt64   // since a moment the system chooses
```

It takes no capability, for the reason `std.io` takes none.

**Tests.** In `compiler/RunTests/std/`: `printing.vst`, `filling.vst`, and
`freemem.vst`, which builds `std.mem`, `std.endian` and `fmt.signed` without a
system.

## Left for later

| Item | Why it waits |
|---|---|
| `std.ring` | The memory ordering between two address spaces needs its own design |
| `std.pool` | Whether its references are `linear` decides its whole shape |
| `std.math` | `alignUp` and `alignDown` are small enough to add with the first user |

ELF, manifests, system call wrappers, page tables and drivers belong to an operating
system and not here.

## Tests

One run test for each module, a bare-metal build of a program that uses all three,
and a conformance case that takes two locks in the wrong order and is refused.

## Decided

1. **It lives** in `std/` in this repository.
2. **One file without a manifest** cannot import `std`, since it names no
   dependency. Letting `import std.…` work there would change `SPEC.md` §13.2.
3. **Formatting** is functions in `std.fmt`, not methods on `FixedText`.
