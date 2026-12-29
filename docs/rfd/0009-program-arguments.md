# RFD 9: a program reads its arguments, as in Swift

State: **accepted** 2026-12-29, built. Written 2026-12-29, against `vestrac` at `c9fc909`.

## The problem

`main` has no parameters (§13.2), and nothing in the language or in `std` gives
a program what it was started with. A command-line tool has to call the
operating system's C library itself, under `Extern` and `RawMemory`, with names
that differ on each system.

## Evidence

- The second blind pilot (2026-12-29) wrote its host tool against
  `_NSGetArgc` and `_NSGetArgv`, which exist on macOS only.
- A benchmark program in `~/Projects/OS/languages` does the same.

Both are tools for the machine they were written on. Neither would build for
Linux.

## What Swift does

`main` takes no parameters there either. The standard library has
`CommandLine.arguments`, readable from anywhere, and the start-up code keeps what
the system passed. The environment and files are left to Foundation.

## Proposal

Follow Swift: `main` stays as it is, and `std` has the arguments.

```vestra
import std.process

func main() -> Int32 {
    let args = process.CommandLine.arguments()
    if args.count < 2 { return 2 }
    let name = Str.from(utf8: args.bytes(1)) ?? "?"
    greet(name)
    0
}
```

```vestra
module std.process

public enum CommandLine {
    public static func arguments() -> Arguments
}

public struct Arguments {          // Copyable, two words
    public let count: Int          // the program's name is the first
    public func bytes(_ index: Int) -> Span[UInt8]
}
```

- `bytes(i)` traps unless `0 <= i < count`. It is the argument without its zero
  byte, and its bound is the `Arguments` value (§5.4).
- An argument is **bytes**. A system does not promise UTF-8, so text is made
  with `Str.from(utf8:)` (§4.3), which says when it cannot be. Swift repairs the
  bytes instead, which needs an owned string that Vestra does not have.
- Arguments never change, so the same ones are read on every thread and fiber.
  In a `comptime` evaluation the call is an error.
- **The start function.** The `main` that the compiler writes for the system
  takes `argc` and `argv` and keeps them in two words of the program, which `std`
  reads. They are in place before any Vestra code runs, initializers of C
  libraries aside. Every image reads the program's.
- **Where there is none.** In a `c-library` image the program's `main` is not
  Vestra's, and `count` is 0. `std.process` is not declared where `cfg.os` is
  `freestanding` or `uefi`, or is a system the compiler does not know.

## Changes

- `std`: the module `std.process`.
- Compiler: the parameters of the `main` it writes, and the two words.
- `SPEC.md` §13.1 (the start function) and §13.2.

No new syntax, and no change to what `main` may be.

## Cost

Small: two stores before `vestra_start`, in every program, and one module.

## Against

- **Any function can read the arguments**, and nothing in its signature says so.
  Elsewhere in Vestra what a function can reach shows in its row or in what it
  is handed (§8). Arguments are fixed, read-only input of the whole process, and
  `std.process` must be imported, so `forbid` is not offered for them.
- **`main` could take them instead**, as `func main(_ args: Arguments)`. That
  keeps them a value that is handed down, which fits §8 better. It is not what
  Swift does, and it makes a second shape of `main`.
- A library that reads them behaves differently from one caller to the next.

## Alternatives

- **A capability**, `using Args`, discharged in `main`. It answers the first
  point under Against, at the price of a row on every function between `main`
  and the parser.
- **`std` alone, with no compiler change**, through `_NSGetArgv` on macOS. Linux
  has no such call, so it would need the change anyway.

## Not part of this

The environment, files and the exit of a process from below `main`. Swift takes
these from Foundation rather than from its standard library, and each needs more
of an owned string or of errors from the system than this does. File access is
the next thing the same two programs needed.

## Decision

Accepted as recommended by the owner, 2026-12-29: `main` keeps no parameters and
any function may read the arguments. It is in `SPEC.md` §13.2.
