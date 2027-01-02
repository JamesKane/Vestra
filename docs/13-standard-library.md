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
  Modules declared only under one, `std.process`, `std.fs`, `std.io`,
  `std.time` and `std.heap`, are the exception.
- It needs no language change.
- A module forbids every unsafe capability that it does not need.
- Nothing is in it because it might be useful: each item has been written by hand at
  least twice.

Integer helpers (`std.math`) and later additions to `std.text` and `std.fmt` are
in [15-math-and-text.md](15-math-and-text.md).

## Wiring

- The source is a package named `std` in `std/` at the root of this repository.
  In `std/image/` is a second package, `image`, which opens images while a program runs (SPEC §13.4, [17](17-vectraos-libraries.md)).
  It is no part of `std`, as it has a `static` and so one home.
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
@nopanic public func writeU16LE(_ out: inout MutSpan[UInt8], at offset: Int, _ value: UInt16) -> Bool
```

A writer takes its span `inout`, so that one field after another goes into the
same span (changed on 2026-12-29: it was `sink`, and a span took one write). The
cost is that a temporary cannot be passed: write `var out = buffer.mutSpan()`,
then `endian.writeU16LE(&out, at: 0, n)`.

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

## `std.vec`

**Added** on 2026-12-29, with `std.alloc` and `std.heap`. It needed no change to
the language.

### `std.alloc`: where memory comes from

Everywhere. It forbids `Mmio` and `Asm`.

```vestra
/// Memory an allocator hands out.
public unique struct Block {
    private let at: MutPtr[UInt8]
    private let size: Int
    public static func over(_ at: MutPtr[UInt8], size: Int) using RawMemory -> Block
    public func start() -> MutPtr[UInt8]
    public func count() -> Int
}

public protocol Allocator: Escapable & Discardable {
    func allocate(size: Int, alignment: Int) -> Block?      // nil when there is none
    func release(_ block: sink Block, alignment: Int) using RawMemory
}
```

**Why `Block`.** A container writes into what its allocator returns, so an
allocator that returns the wrong memory breaks safety. Were `allocate` to return
a pointer, a module that forbids `RawMemory` could write one and hand back the
address of a single byte of a `static`. `over` takes `RawMemory`, so making a
`Block` is a discharge with a `// Safety:` comment, and `audit` lists it. Its
author says that the memory is `size` bytes, aligned as asked, and used by
nothing else until it is released.

**Why `release` takes `RawMemory`.** It frees what it is given, so calling it
says that the block is one this allocator gave. Without that, safe code could
take a block from one allocator and have another free it. A module that forbids
`RawMemory` can still write a conformance, whose `release` then leaves the
memory where it is, and can get `allocate` wrong by asking another allocator for
less. So `Vec` checks the size and alignment of what it is given, and panics.

### `std.heap`: the C library's memory

Declared where `cfg.os` is `.macos` or `.linux`. `public struct Heap` conforms to
`Allocator`, and honours any alignment.

### `std.vec`: a growable array

Everywhere. It forbids `Mmio`, `Asm` and `Extern`.

```vestra
public unique struct Vec[T: Escapable & Discardable, A: Allocator] {
    public static func make(_ allocator: sink A) -> Vec[T, A]
    public func count() -> Int
    public func capacity() -> Int
    public inout func reserve(_ more: Int) -> Bool   // room for `more` beyond `count`
    public inout func push(_ value: sink T)          // panics when there is no memory
    public inout func pop() -> T?
    public inout func clear()
    @bounded(by: self) public func span() -> Span[T]
    @bounded(by: self) public inout func mutSpan() -> MutSpan[T]
    // `deinit` destroys the elements, last first, and releases the memory.
}
```

- **Out of memory.** `push` panics, as Swift's `append` does. Code that has to
  carry on calls `reserve` first: after it says `true`, that many pushes cannot
  fail. So no error has to carry a value back.
- **Elements** may not be views or `linear`. Holding `linear` ones would need a
  way to drain the array, and nothing has asked for it.
- **Reaching an element** is through a view: `v.span()[i]`, `for x in v.span()`,
  `v.mutSpan()[i] = x`. An element that is not copied cannot be bound by `let`.
  A type cannot give itself `v[i]`.
- **Threads.** It is `Sendable` or `Shareable` where `T` and `A` are.
- **The name of the type** carries the allocator, as `SPEC.md` §8.3 has it:
  `vec.Vec[Name, heap.Heap]`. A program may shorten it with
  `typealias List[T: Escapable & Discardable] = vec.Vec[T, heap.Heap]`.

**The rule it does not meet.** Nothing here has been written by hand twice: the
surveyed programs are mostly kernels, which use fixed arrays. It is proposed for
the programs not yet written, which the next pilot is to be.

**Left out:** inserting and removing in the middle, a boxed value, a string, a
map, and an arena. `fs.Contents` keeps its own memory.

**Tests.** In `compiler/RunTests/`: `std/growing.vst` (destruction counted
however an element leaves, nesting, alignment, elements of no size, an
allocator that runs out), `std/freevec.vst` (without a system),
`std/vecaligned.vst`, and `vectypes.vst`, `vecviews.vst` and `vecblock.vst` for
what is refused.

## Sorting, comparing and appending

**Added** on 2026-12-29. The application pilot (a log summarizer in about 500
lines) had written a sort, a byte-order comparison and a loop to append a span
by hand. None of the three needed a change to the language.
This departs from the rule above that a thing is written twice first: it has
been written once.

### `std.sort`

Everywhere, with no allocation. It forbids `Mmio`, `Asm` and `Extern`.

```vestra
/// Smallest first.
public func ascending[T: Ord & Escapable & Discardable](_ items: sink MutSpan[T])

/// In the order `before` gives: `before(a, b)` says that `a` goes first.
public func by[T: Escapable & Discardable](
    _ items: sink MutSpan[T], _ before: nonescaping (T, T) -> Bool)

/// Exchanges two elements. Panics where there is no such element.
public func swap[T: Escapable & Discardable](_ items: inout MutSpan[T], _ i: Int, _ j: Int)
```

So a program writes `sort.ascending(numbers.mutSpan())`, or
`sort.by(people.mutSpan(), { a, b => a.age < b.age })`.

- **Not stable.** Equal elements may change places. A program that needs their
  order kept makes it part of `before`, as the pilot did with an index. A stable
  sort needs memory, and is left for later.
- **Never worse than n log n comparisons,** with no recursion, so the stack it
  needs is fixed: a heapsort. The algorithm is not promised.
- **A `before` that is no order** (not transitive, say) leaves the elements in
  some order. It cannot touch memory it should not.
- **Any element that can be moved,** `unique` ones too: nothing is copied or
  destroyed. Views and `linear` values are left out, as in `std.vec`.

**Unsafe code.** Only `swap`, which takes two values out of two slots and puts
each in the other. Safe code has no way to do that for an element that cannot be
copied. Everything else calls it.

**Why `swap` is here** and not a method, `items.swap(i, j)`: a method on
`MutSpan` would be one the compiler knows, which changes `SPEC.md`.

### `std.text.compare`

```vestra
/// Byte order, a shorter text before a longer one that starts with it.
@nopanic public func compare(_ a: Span[UInt8], _ b: Span[UInt8]) -> Ordering
```

`Span[UInt8]` is not `Ord`, and making it so is a language change.

### `Vec.append`

```vestra
extension[T: Trivial, A: alloc.Allocator] Vec[T, A] {
    /// Pushes each of `values`. Panics where there is no memory.
    public inout func append(_ values: Span[T])
}
```

It reserves first, so the vector gets all of them or none. Only `Trivial`
elements: others are never duplicated silently. Appending a vector's own span is
refused by the compiler, as any change to what is viewed is.

With this, formatting into a `Vec[UInt8]` needs no code of its own:
`fmt.decimal` into a `FixedText`, then `append` of its bytes.

**Tests.** In `compiler/RunTests/`: `std/sorting.vst` (every length to 200,
`unique` elements, the number of comparisons, `compare` and `append`),
`std/freesort.vst` (without a system), `std/sorttrap.vst`, and `sorttypes.vst`
and `sortviews.vst` for what is refused.

### Not here: a map

A map is the largest thing the pilot wrote (80 lines) and it needs its own
design. The questions:

- **What are the keys?** The pilot's were byte spans out of a file, and a
  container cannot hold views. A map over keys it owns would need an owned
  string, which the library does not have. A map over byte strings could copy
  them into itself, as the pilot did, and serve no other key.
- **Looking up by a view** of an owned key, without allocating.
- **Hashing.** `Hash` and `Hasher` are in the language; which hasher the library
  gives, and whether it must resist chosen keys.

Also left out: `min` and `max` (one line each), option parsing, and a stable
sort.

## `std.map`

**Added** on 2026-12-29, with no change to the language. The application pilot
had written a hash map from byte keys in 80 lines. In a copy of that program,
`BytesMap` in its place passed every check at the same speed.

A container cannot hold a view, so `Span[UInt8]` and `Str` cannot be keys, and
`std` has no owned string. So there are two maps: `Map[K, V]`, and `BytesMap[V]`,
which copies byte keys into itself. An owned string with lookup by another type
may later make one map of them.

### The calls

```vestra
public unique struct Map[K: Hash & Escapable & Discardable,
                         V: Escapable & Discardable, A: Allocator & Trivial] {
    public static func make(_ allocator: A, seed: UInt64) -> Map[K, V, A]
    public func count() -> Int
    public func find(_ key: K) -> Int?
    /// By a view of a key: `hash` is what `hasher()` gives for it.
    public func findWhere(hash: UInt64, _ same: nonescaping (K) -> Bool) -> Int?
    public func hasher() -> SipHasher
    /// Puts, or replaces the value that was there, keeping its key.
    @discardable public inout func set(_ key: sink K, _ value: sink V) -> Int
    /// The entry's number, putting `value` where there was none.
    public inout func index(of key: sink K, orPut value: sink V) -> Int
    @discardable public inout func remove(at index: Int) -> (K, V)
    public inout func clear()
    @bounded(by: self) public func keys() -> Span[K]
    @bounded(by: self) public func values() -> Span[V]
    @bounded(by: self) public inout func mutValues() -> MutSpan[V]
    /// The keys and the values at once.
    @bounded(by: self) public inout func parts() -> (Span[K], MutSpan[V])
}
```

`BytesMap[V, A]` has the same calls with `Span[UInt8]` for the key, `key(at:)`
in place of `keys()`, and `entry(at:)`, one entry's key with its value to change,
in place of `parts()`. It has no `findWhere`, and no `remove` yet. Both are safe
code over one private table of hashes and entry numbers, which never sees a key.

Counting, then, is
`let i = counts.index(of: path, orPut: 0); counts.mutValues()[i] += 1`. It takes
two statements: the compiler refuses the two calls in one. Where the key is there
already, the key and value passed are destroyed.

- **Entries are numbered,** from 0, in the order they were put. There are no
  references, so a number is how a caller comes back to an entry, and `values()`
  and `mutValues()` are how it reaches what is there. Iteration is the same on
  every run, whatever the seed.
- **`remove` moves the last entry into the gap.** A number kept for the last
  entry then names another, and the order is no longer that of insertion. Only
  `remove` and `clear` change numbers.
- **`parts()` is needed** because `keys()` holds the whole map: without it, no
  program could change a value while it reads a key.
- **A key that owns memory** has to be made for `index(of:orPut:)` even when it
  is there. `findWhere` looks first without making one.
- **The allocator is `Trivial`,** since a map holds three or four vectors.
  `heap.Heap` is. An allocator with state of its own reaches it through a handle.
- **Out of memory panics,** as `Vec.push` does. A `reserve` that reports it can
  follow.

### Hashing

The keys of a program that reads other people's input can be chosen to collide,
which makes a map take time that grows with the square of the number of keys.
FNV-1a is small and fast and does not resist this, seeded or not. SipHash-1-3
with a secret seed does, and is proposed as the only hasher. It must give one
result however its input is divided among calls of `write` (`SPEC.md` §7.3). The
seed has no default, so that a program which takes `seed: 0` says so. `std` has
no source of randomness; one over the system's would be a proposal of its own.

The hasher is public, as `map.SipHasher`. A review measured a trial of it at
about 2.6 ns for an `Int` key and 13 ns for a 27-byte one in a release build.

**Tests.** In `compiler/RunTests/`: `std/mapping.vst` (the hash against a
reference that agrees with CPython's, however the input is cut; random puts,
lookups and removals against two lists; struct and `StrConst` keys; `BytesMap`
through its growth), `std/freemap.vst` (without a system), `std/maptrap.vst`, and
`maptypes.vst` and `mapviews.vst` for what is refused.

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
