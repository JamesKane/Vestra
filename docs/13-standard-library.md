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
