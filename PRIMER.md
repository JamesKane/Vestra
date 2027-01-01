# A Primer on Vestra

*A plain-English guide to Vestra for programmers coming from C, C++, Go, Swift, or Rust. No type-theory jargon — just what the language does, why it works that way, and how to read and write it.*

> **Note on status:** The authoritative rules live in [SPEC.md](SPEC.md). The compiler, `vestrac` in `compiler/`, checks and builds programs for macOS and Linux (`aarch64` and `x86_64`), for bare-metal `aarch64` and `riscv64`, and UEFI applications. What it does not build yet is listed in [docs/09-backend.md](docs/09-backend.md) §9.12, chiefly dynamic libraries. Its standard library is small so far (synchronization, text and number formatting, spans and byte order, arguments, files, output, a clock, a growable array, sorting and maps, in [`std/`](std/)): where this primer names `Box`, `String` or `Mutex`, it means code a library would hold. A package that uses it says `std = { toolchain = true }` under `[dependencies]`; a single file just imports the module ([docs/13-standard-library.md](docs/13-standard-library.md)).

To try it:

```sh
cd compiler && swift build          # the compiler is .build/debug/vestrac
vestrac run hello.vst               # build one file and run it
vestrac run hello.vst -- a b        # ... with arguments for the program
vestrac check --package <dir>       # check a package without building it
vestrac explain <code>              # what an error code means and how to fix it
vestrac fmt hello.vst
```

`--message-format short` prints each error on one line, which suits scripts and coding agents.

---

## 1. The 60-Second Pitch

Vestra is a systems programming language built first for **operating systems, drivers, and embedded or performance-critical software**.

Its syntax looks a lot like Swift or Scala, and its safety guarantees feel a lot like Rust, but it makes a different set of trade-offs so you can **hold the whole language in your head**:

- **No garbage collector and no hidden reference counting.** Memory is owned directly, like C++ or Rust.
- **No `null`, no exceptions, no classes, no macros, no preprocessor.**
- **No `&T` / `&mut T` references and no `'a` lifetime annotations.** Instead of annotating lifetimes everywhere, functions say whether they read, edit, or take ownership of each argument.
- **No single `unsafe` keyword.** Dangerous low-level operations are split into four explicit permissions (`RawMemory`, `Mmio`, `Asm`, `Extern`), which you can ban for entire modules.
- **No hidden globals or magic runtime.** Everything from allocators to loggers to fibers is explicit, and `Box`, `Vec`, `String`, `Mutex`, and schedulers are ordinary library code.

### The One Golden Rule

> **What a function needs from its caller is in its signature. What it does on its own authority is written in its body, at a `with`.**

Pick almost any line of Vestra code and you can answer five practical questions without hunting through other files:

1. **Can this allocate?** Look for `Alloc` in the function's `using` list, or a type that carries an allocator like `Vec[T, A]`. If a function is marked `@without(Alloc)`, the compiler guarantees it never allocates or frees through `Alloc`, no matter how deep its calls go.
2. **Does this copy a big value?** Only where you see the word `copy`. Plain values of 64 bytes or less copy automatically; anything bigger or resource-owning never copies silently.
3. **Is this a direct call or an indirect (dynamic) call?** Everything is a direct call unless you see `dyn Protocol`, a function value, or a protocol capability in `using`.
4. **Can this fail?** Recoverable errors are always marked `throws(...)` and handled with `try` / `catch`. Sudden crashes (traps like divide-by-zero) are a short, fixed list — and `@nopanic` guarantees a function cannot hit any of them.
5. **What permissions does this need from its caller?** They are listed right in `using ...`.

---

## 2. The Basics: Familiar Syntax, No Surprises

A Vestra file starts with its module name, optional `forbid` and `import` lines, and declarations in any order. Blocks always use `{ }`. Newlines end statements, so semicolons are optional.

```vestra
module app.math

func clamp(_ value: Int, min lo: Int, max hi: Int) -> Int {
    if value < lo {
        lo
    } else if value > hi {
        hi
    } else {
        value
    }
}
```

A few things to notice right away:

- **Blocks return their last expression.** Use `return` only when exiting early. `if` and `match` are expressions too.
- **Argument labels are on by default** (like Swift). Write `_` to omit a label at the call site: `clamp(x, min: 0, max: 100)`.
- **Square brackets `[T]` are used for generics**, so `<` and `>` are always comparisons.
- **Bindings:**
  - `let x = 10` — immutable local variable.
  - `var x = 10` — mutable local variable.
  - `let x: Int` — declared now, given its value later: once on every path before you use it. The first value is always the whole thing, so you can't build a struct up field by field.
  - `const LIMIT: Int = 64` — compile-time constant.
  - `static COUNTER: Atomic[Int] = Atomic(0)` — fixed-address global storage, always initialized at compile time (never with hidden startup code). Plain mutable globals do not exist.

### Numbers That Don't Lie

Vestra has `Int8`..`Int128`, `UInt8`..`UInt128`, pointer-sized `Int`/`UInt`, `Float32`, `Float64`, and `Bool`.

- **Overflow always stops the program — in debug *and* release builds.** `+`, `-`, `*`, division by zero, and out-of-range shifts trap consistently in every build profile. The program you test is the program you ship.
- **Want wrap-around math?** Ask for it explicitly with `&+`, `&-`, `&*` (and `&+=`, `&-=`, `&*=`), and `.shiftedWrapping(left: n)`. You can also use `.addingChecked` (returns `(value, didOverflow)`), `.addingSaturating` (clamps at min/max), or `a.dividingChecked(b)` (returns `nil` where `/` would trap).
- **No surprise conversions.** Integers never silently widen, truncate, or change sign:
  - `x.to[UInt32]()` — converts, trapping if `x` doesn't fit.
  - `x.toChecked[UInt32]()` — returns `UInt32?` (`nil` if out of range).
  - `x.toWrapping[UInt32]()` — truncates or extends without trapping.
  - `x.toSaturating[UInt32]()` — clamps to the target range.
- **Bits:** `x.countOnes`, `x.leadingZeros`, `x.trailingZeros` and, above 8 bits, `x.byteSwapped`.
- **Literals adopt their context type.** `let mask: UInt64 = 1 << 32` computes in `UInt64`, not 32-bit `Int`.

### No `null` — Only `Optional` (`T?`)

Absence is always written `T?`:

```vestra
func firstByte(_ data: Span[UInt8]) -> UInt8 {
    if let b = data.get(0) {
        b
    } else {
        0
    }
}

// Or even shorter with the fallback operator `??`:
func firstByteShort(_ data: Span[UInt8]) -> UInt8 {
    data.get(0) ?? 0
}
```

In a `match`, a `?` after a pattern opens the optional: `case let b?:` binds what is inside, and `case nil:` is the empty case.

You also get optional chaining (`header?.length`) and force-unwrap (`opt!`, which traps on `nil`). And a nullable pointer `Ptr[T]?` is guaranteed to be a single machine word (where `0` means `nil`), matching C's `T*`.

### Text

Vestra does not bake a heap-allocated `String` into the language:

- `"hello"` has type `StrConst` — a validated UTF-8 string baked into read-only static memory. It copies cheaply and can be stored anywhere.
- `Str` is a borrowed UTF-8 view over any bytes (like a slice of a buffer). A string literal works wherever a `Str` is expected.
- `b"PING"` is a fixed byte array `[4]UInt8`; `b'A'` is a `UInt8`.
- A span of a byte string or of a `const` array (`b"PING".span()`, `TABLE.span()`) views static data, so you can return it or store it anywhere. Every other use of a `const` gives you a fresh copy.
- Bytes become text with `Str.from(utf8: bytes)`, which is `nil` if they are not UTF-8 and copies nothing: the `Str` views the bytes.
- Growable heap `String`s live in the standard library so bare-metal code never pays for them.

For text over several lines, use `"""`. The indentation of the closing `"""` is removed from each line:

```vestra
let usage: StrConst = """
    usage: tool [file]
      -h  this help
    """
```

The same works in `asm`, so a block of instructions needs no quotes on each line:

```vestra
with Asm {
    asm {
        """
        wfe
        ret
        """
    }
}
```


---

## 3. Structs, Enums, and Pattern Matching

Vestra has **no classes and no inheritance**. You model data with `struct` and `enum`, and shared behavior with `protocol` and `extension`.

### Structs and Visibility

```vestra
public struct Handle {
    private var id: UInt32
    public const INVALID: UInt32 = 0xFFFF_FFFF

    public func raw() -> UInt32 { self.id }
}
```

Visibility has four levels:
- `private` — **only this file** (even an `extension` in another file cannot peek inside).
- `internal` — this module (the default). Modules are closed: an outside file cannot declare itself part of your module.
- `package` — this package.
- `public` — anywhere.

Two rules make this much stronger than in C++:
1. A struct's auto-generated initializer `Handle(id: ...)` is only as visible as its **most private field**. Because `id` is `private`, no code outside `Handle`'s own file can construct a `Handle` out of thin air.
2. Bit-casting (`bytes as Handle`) is also rejected if any field inside the target is `private` to you. You cannot forge a handle or permission token by casting raw bytes.

Inside a struct, a `let` field cannot be modified individually after creation (though you can replace the whole struct if the variable holding it is `var`). A `var` field can be mutated in place.

### Enums and `match`

Enums come in two flavours:

```vestra
// 1. Hardware / ABI constants with a backing integer
public enum Status: UInt32 {
    case ok        = 0
    case badHandle = 1
    case revoked   = 2
}
// Status.ok.rawValue -> 0
// Status.from(raw: 99) -> nil

// 2. Choices that carry data
public enum Request {
    case read(offset: UInt64, count: Int)
    case flush
    case close(handle: UInt32)
}
```

`match` must cover every case — missing one is a compile error:

```vestra
func describe(_ req: Request) -> StrConst {
    match req {
        case .read(_, let n) where n == 0: "empty read"
        case .read(_, _):                  "read"
        case .flush:                       "flush"
        case .close(_):                    "close"
    }
}
```

---

## 4. Ownership Without `&T` or `'a`: Three Parameter Modes

If you have used Rust, you are used to writing `&T`, `&mut T`, and `'a` everywhere. If you have used C++, you are used to worrying about dangling pointers and accidental deep copies.

Vestra replaces references with **parameter modes** on functions and methods:

| Mode | Meaning | How you pass it | On a method |
|---|---|---|---|
| `read` *(default — usually omitted)* | Borrow read-only. Zero-copy. Caller keeps it. | `inspect(pkt)` | `func inspect()` |
| `inout` | Borrow exclusively to edit in place. Caller keeps it. | `update(&pkt)` | `inout func update()` |
| `sink` | Hand over ownership. Caller can no longer use it. | `send(pkt)` | `sink func close()` |

```vestra
struct Packet {
    var length: Int
    var payload: [128]UInt8
}

func size(of p: Packet) -> Int { p.length }              // read (default)
func reset(_ p: inout Packet) { p.length = 0 }           // inout (edits caller's value)
func transmit(_ p: sink Packet) { /* now owns p */ }     // sink (takes ownership)

func demo() {
    var pkt = Packet(length: 4, payload: [0; 128])
    let n = size(of: pkt)     // pkt is still ours
    reset(&pkt)               // & marks the mutation clearly at the call site
    transmit(pkt)             // ownership moves into transmit
    // let m = pkt.length     // Compile error: `pkt` was already moved!
}
```

### When Does Something Copy vs. Move?

- **Small plain values copy automatically:** numbers, `Bool`, pointers, `StrConst`, and plain structs/arrays made of them — **as long as they are 64 bytes or smaller**.
- **Big plain values (`[4096]UInt8`) and non-trivial copyable values require the word `copy`:** e.g., `let backup = copy bigArray`. You will never accidentally trigger a 4 KB `memcpy` by forgetting a `&`.
- **Move-only values cannot be copied at all:**
  - `unique struct` (for handles, streams, tokens that must only ever have one owner)
  - Any struct with a `deinit` (destructor)
  - `linear` types, `MutSpan[T]`, `Atomic[T]`, `RawCell[T]`

### One Writer *or* Many Readers (Exclusivity)

While a variable is borrowed `inout`, nothing else can read or write it — so `swap(&a, &a)` or `append(&list, list.items.span())` is caught at compile time.

A small value that is copied out for the call is no longer borrowed, so `add(&list, list.count)` and `self.wake(self.current)` are fine: the callee gets the value as it was when the argument was evaluated. "Small" means what copies implicitly (up to 64 bytes) and holds no view.

Distinct struct fields are independent (`bump(&stats.hits)` doesn't conflict with reading `stats.misses`). And if a struct contains a writable `MutSpan[T]` field, reading the struct through `read` automatically downgrades that field to a read-only `Span[T]`. You can't sneak a write through a `read` parameter.

### Predictable Cleanup: `deinit` and `defer`

- A struct or enum can declare a `deinit { ... }` block that runs automatically when the value leaves scope, **always in reverse declaration order** (never shortened early, never delayed by a GC).
- Need cleanup for something that isn't a custom struct? Use `defer { ... }`, which runs whenever control leaves the current block — whether by falling off the end, `return`, `break`, or `try` returning an error:

```vestra
let guard = lock.acquire()
defer { guard.release() }
try updateSharedState(guard)
```

- Want to mutate an enum payload or element in place without moving it out? Use `match inout`, `if inout`, or `for inout`:

```vestra
for inout item in items {
    item += 1
}

match inout state {
    case .active(inout count): count += 1
    case .idle: ()
}
```

In `for inout` and `if inout`, bare names in the pattern are editable unless you write `let`: `for inout (total, let step) in pairs { total += step }`. In `match inout`, write `inout` on each payload binding you want to edit (`case .active(inout count):`); a bare name in a `match` arm is a read-only binding.

---

## 5. Values You Cannot Forget to Finish (`linear`)

Ordinary destructors (`deinit`) are great for freeing memory, because freeing memory can't fail and doesn't need extra arguments.

Systems code often has resources that **cannot** just be silently dropped:
- A **DMA buffer lent to hardware** must be explicitly retired before you reuse the memory.
- A **waiting fiber's wake-up handle** must be woken or cancelled — silently dropping it hangs the caller forever.
- A **database transaction** must be explicitly committed or rolled back.

In Vestra, you mark such a type `linear`:

```vestra
public linear struct Loan {
    private var buffer: BufferClean

    public sink func retire() -> BufferClean {
        // Destructuring `self` consumes the linear value;
        // because `buffer` is `private`, only this file can do it!
        let Loan(buffer: buf) = self
        buf
    }
}
```

The rule for a `linear` value is simple and strict: **you must finish it on every single path out of the function** — normal return, early `return`, `if`/`else`, `throw`, and the error branch of every `try` — and before calling a function that never returns (`-> Never`), other than `panic`. Letting it fall out of scope is a compile error.

There are only three ways to satisfy the compiler:
1. **Hand it off** (return it, or pass it to a `sink` parameter like `loan.retire()`).
2. **Take it apart** with a pattern (`let Loan(buffer: buf) = self`) — which only works where all fields are visible, so the defining file controls the only legal exit!
3. **Prove an optional slot is empty** (`nil`).

### Storing Linear Values in a Table

You can even keep `linear` values in a fixed array of optionals (`[8]Loan?`) without any runtime leak tricks:

```vestra
var table: [4]Loan? = [nil, nil, nil, nil]

// Put a loan in slot 0 (allowed because the compiler knows slot 0 is `nil`)
table[0] = device.startDma(buffer)

// Move it out with `.take()` (leaves slot 0 as `nil`)
if let loan = table[0].take() {
    let clean = loan.retire()
}

// Drain whatever is left at the end with a consuming loop:
for slot in sink table {
    if let loan = sink slot {
        _ = loan.retire()
    }
}
```

If you try to assign over a slot that might already hold a `Loan`, the compiler stops you. Use `slot.put(loan)` (traps if occupied) or `slot.replace(loan)` (returns the old `Loan?` so you must retire it).

`slot.replace` needs an Optional slot. To exchange the value in any other place, such as one element of a state machine's array, write this small function. It works for move-only and `linear` values, since the place is never left empty:

```vestra
func replace[T: Escapable](_ place: inout T, _ value: sink T) -> T {
    let old = place
    place = value
    old
}

let old = replace(&self.calls[i], .empty)   // then consume `old`
```

---

## 6. Views: Borrowing Data Without Lifetime Syntax

Because Vestra has no `&T` pointers, how do you pass around a slice of an array, a piece of a string, or a handle to a device's registers without copying?

You use a **view** (`nonescaping` type):

- `Span[T]` — read-only slice (pointer + length). Cheap to copy.
- `MutSpan[T]` — exclusive writable slice. Cannot be copied.
- `Str` — read-only UTF-8 string view.
- **Your own `nonescaping struct`** — any library type that borrows from something else.

```vestra
public nonescaping struct RegisterView {
    private var base: UInt64
    public func readStatus() -> UInt32 { ... }
}

func regs(of lease: Lease) -> RegisterView { ... }
```

### How It Works Without `'a` Annotations

You only need four plain rules to understand views:

1. **A view remembers what it came from.** `let s = buf.span()` remembers `buf`. `let r = regs(of: lease)` remembers `lease`.
2. **You can't outlive or disturb the source while the view is still in use.** You can't return `buf.span()` from the function that created `buf`, and you can't retire `lease` while you still plan to call `r.readStatus()`.
   A *writable* view goes further: while `buf.mutSpan()` is in use, nobody else may even read `buf`.
3. **As soon as you finish using the view, the source is unlocked again.** Once `r` has no more uses left in the function, `lease.end()` compiles cleanly.
4. **Views stay on the stack.** You can't store a view in a global `static`, behind a raw pointer, or inside a heap container like `Box` or `Vec`.

A name bound by `if let`, `match` or a `for` loop **points into** what it was taken from. Change that, and the name can't be used any more:

```vestra
var current: Span[UInt8]? = data
if let view = current {
    let first = view[0]      // fine: `first` is a byte of its own
    current = other
    // view[1]               // Compile error: `current` was changed while it was viewed
}
```

The same goes for a loop: `for s in scores` views `scores` until it ends. To change the elements as you go, write `for inout s in scores`, or loop over indices.

### Splitting Mutable Buffers

Need two writable halves of one buffer at the same time? Use the built-in `split` or `chunks`:

```vestra
var (left, right) = buf.mutSpan().split(at: mid)
fillHeader(&left)
fillPayload(&right)   // Both `left` and `right` are safely disjoint!
```

To take just part of a buffer, use `slice`. It never traps: bounds that don't fit give `nil`.

```vestra
if let header = packet.slice(from: 0, to: 4) { parse(header) }   // a `Span` or a `MutSpan`
let (head, body) = packet.split(at: 4)                          // `Span` splits too; traps if out of range
```

A part of a `MutSpan` locks the span it came from, like any writable view, so to hold two writable parts at once use `split`.

You can wrap `split` in a function of your own and use both returned pieces together, too. `buf` stays locked until you are done with both.

### Handing Out Writable Views

If you write a function that returns a `MutSpan`, one rule applies, and the compiler checks it from the signature alone: **to hand out write access, you must have been given write access.** That means an `inout` parameter, or a `sink` parameter that holds a writable view:

```vestra
inout func whole() -> MutSpan[UInt8] { ... }   // OK: locks `self` while the view is in use
func whole() -> MutSpan[UInt8] { ... }         // Compile error: `self` is only borrowed `read`
```

Why? If the second one were legal, a caller could pass both the object and the view into one function, and that function would have no way of knowing that the two overlap.

The one exception is `@disjoint`, described next.

### Writing a Guard Over Its Owner

Because Vestra has no `&mut T` references to store in a struct, there are two ways to expose guarded access to data inside an owner (such as a lock or a state slot):

1. **Callback form (fully safe, no `RawMemory`).** Take a `nonescaping` closure and pass the inner field by `inout`:

```vestra
public inout func withLocked[R, using C, throws E](
    _ f: nonescaping (inout T) using C throws(E) -> R
) using C throws(E) -> R {
    // acquire...
    defer { /* release... */ }
    try f(&self.value)
}
```

The closure borrows `self.value` directly, carries the caller's capabilities and errors, and needs no unsafe code.

2. **Guard value form (`linear nonescaping` struct with a `MutPtr`).** When the caller needs a guard value rather than a callback, return a `linear nonescaping struct` from an `inout` method:

```vestra
public linear nonescaping struct Guard {
    private let data: MutPtr[UInt32]

    public inout func set(_ v: UInt32) {
        // Safety: `Guard` is `nonescaping` and borrows the owner `inout` until `unlock()`.
        with RawMemory { self.data.store(v) }
    }

    public sink func unlock() {
        let Guard(data: _) = self
    }
}

extension Holder {
    public inout func lock() -> Guard {
        Guard(data: MutSpan.of(&self.value).pointer)
    }
}
```

Because `Guard` is `nonescaping` and returned from an `inout` method, the compiler locks the owner while `Guard` is live — writing, moving, or returning past a live guard is rejected — and because it is `linear`, the caller cannot forget to call `unlock()`.

**What keeping `.pointer` obliges a library to do:** A raw `Ptr[T]` or `MutPtr[T]` is itself `Escapable`, so storing one in an ordinary struct is allowed by design (only dereferencing it requires `with RawMemory`). That means when a library extracts `.pointer` from a `Span` or `MutSpan` and stores it in a handle, **the library owes the `nonescaping` marker on the handle** (or another lifetime invariant backed by its `// Safety:` comment) so the pointed-to storage cannot be moved, mutated concurrently, or destroyed while the pointer can still be dereferenced.

### Two Annotations You'll See in Libraries

By default, if a function returns a view, the compiler assumes it might depend on *every* non-number argument you passed in. That's safe, and usually invisible. Two small attributes let library authors be more precise when needed:

- **`@bounded(by: ...)` / `@bounded(through: self)`** — tells the caller *which* input a returned view actually came from. For example, a tokenizer takes `(input: Str, pos: inout Int)` and marks `@bounded(by: input)` so the caller can keep updating `pos` while holding the returned token. An iterator over a `Str` marks `@bounded(through: self)` on `next()` so you can call `iter.next()` again while keeping the previous token.
- **`@disjoint`** — a promise by the library author that each returned `MutSpan` covers storage nothing else is using. Region allocators (like an `Arena`) need it, because `alloc()` hands out writable memory while only borrowing the arena `read`. In return, you can edit any number of allocations at the same time, and the compiler still blocks `arena.reset()` until all of them are done. The promise is backed by the allocator's own `with RawMemory` block and its `// Safety:` comment; ordinary code can only pass along what a `@disjoint` function gave it.

---

## 7. Errors Without Exceptions (`throws` and `Result`)

Vestra has **no stack unwinding and no untyped exceptions**. Errors are ordinary values returned inside `Result[T, E]`.

`throws(E)` is just clean syntax for returning `Result[T, E]`:

```vestra
struct ParseError { let line: Int }

func parsePort(_ text: Str) throws(ParseError) -> UInt16 {
    // ...
    if bad { throw ParseError(line: 1) }
    8080
}
```

- **Propagate with `try`:** `let port = try parsePort(input)` returns the error to your caller if it fails.
  *(Heads up: `try` covers the whole expression to its right, so write `(try fetch()).size` when accessing a field on the result.)*
- **Handle inline with `do` / `catch`:** an error from a `try` or a `throw` inside the `do` goes to its `catch`.

```vestra
let port = do {
    try parsePort(input)
} catch ParseError(let err) {
    logBadLine(err.line)
    80
}
```

- **Inspect directly without `try`:** Calling `let res = parsePort(input)` without `try` gives you the `Result[UInt16, ParseError]` value directly (cases `.ok(value)` and `.err(error)`). You cannot silently ignore a `Result`.
- **Shortcuts:** `try? expr` turns an error into `nil` (`T?`); `try! expr` panics on error.

### Multiple Error Types Without Boilerplate

A function can list several error types separated by `|`:

```vestra
func loadProfile(_ id: Int) throws(DbError | Timeout) -> Profile {
    let user = try fetchUser(id)     // throws(DbError) — widens automatically!
    let avatar = try fetchAvatar(id) // throws(Timeout) — widens automatically!
    Profile(user: user, avatar: avatar)
}
```

When you catch one error, the compiler narrows what's left for the next `catch`:

```vestra
do {
    try loadProfile(7)
} catch Timeout(_) {
    cachedProfile(7)
} catch let err {
    throw err    // The compiler knows `err` can only be `DbError` now!
}
```

To catch any error and ignore which it was, write `catch {` with no pattern.

### Recoverable Errors vs. Panics (`@nopanic`)

Bugs like integer overflow, out-of-bounds indexing, or `opt!` trigger a **trap** (`panic`), which immediately stops the program (calling your `@panic_handler` on bare metal) without unwinding.

For code that **must never crash** — panic handlers, audio callbacks, critical kernel paths — mark the function `@nopanic`. The compiler verifies that nothing in its body (or anything it calls or destroys) can panic or trap, guiding you toward non-trapping alternatives like `span.get(i)`, `&+`, `.toChecked`, and `for x in span`.

---

## 8. Capabilities (`using` and `with`): Explicit Authority

Instead of ambient globals (a global allocator, a global logger, global I/O) or a single coarse `unsafe { ... }` block, Vestra routes all permissions through one mechanism: **`using` and `with`**.

A function asks for permissions in its signature with `using`:

```vestra
func parseConfig(_ bytes: Span[UInt8]) using Alloc, Log throws(ParseError) -> Config {
    Log.info("parsing config")
    // ...
}
```

A caller supplies them for a block with `with`:

```vestra
with Alloc = myArena, Log = serialLog {
    let cfg = try parseConfig(rawBytes)
}
```

Inside `parseConfig`, `Alloc` and `Log` are in scope automatically — no threading them manually through 15 layers of function parameters, yet every function in the chain still declares honestly what it uses.

The block only *borrows* `myArena`. So something you allocated inside may still be used after the block, for as long as `myArena` itself is around.

### The Four Built-In Unsafe Capabilities

There is no `unsafe` keyword. Low-level power is split into four fine-grained capabilities:

| Capability | Allows |
|---|---|
| `RawMemory` | Dereferencing `Ptr`/`MutPtr`, pointer arithmetic, `Span.raw`/`MutSpan.raw`, reading unions |
| `Mmio` | Volatile hardware loads and stores (`volatileLoad`, `volatileStore`) |
| `Asm` | Inline assembly (`asm { ... }`) and `@naked` functions |
| `Extern` | Calling `@extern` C functions and controlling linker symbols |

To use one, you discharge it explicitly in your body with a required `// Safety:` comment explaining why it is sound:

```vestra
func readStatusReg(_ base: UInt) -> UInt32 {
    // Safety: `base` is the mapped UART MMIO base address.
    with RawMemory, Mmio {
        volatileLoad(Ptr[UInt32].fromAddress(base + 0x18))
    }
}
```

Even better, any module can ban them at the top of the file, and a package can ban them for all its modules in its manifest (section 12):

```vestra
module driver.net
forbid RawMemory, Mmio, Asm, Extern
```

In a `forbid` module, you can neither open a `with RawMemory` block nor even accept `RawMemory` from a caller — and `vestrac audit --unsafe` lists every discharge across the whole codebase.

### Your Own Capabilities & Mutable Capabilities

- **Token capabilities (`capability struct`):** Great for phase or context restrictions. A `capability struct` can never be stored in a `static` or `const`. For example, if boot code creates a private `capability struct BootPhase` inside `with BootPhase = BootPhase(...) { earlyInit() }`, once that block ends, **nothing in the program can ever call a `using BootPhase` function again**. A token like this, with no methods and only `private let` fields, need not be used inside the function that asks for it.
- **Service capabilities (`protocol`):** Define `protocol Log { func info(_ msg: Str) }`, bind a real logger in production and a fake logger in tests.
- **Stateful capabilities (`using inout`):** Need a mutable PRNG or an in-memory test log without resorting to raw pointers? Declare `using inout Rng` and bind it with `with Rng = &prng { ... }`.

### Guaranteeing Absence: `@without(Cap)`

While `using Alloc` tells you a function asks its caller for an allocator, a function could still create or hold its own allocator internally. When you need a **hard guarantee** that a call tree never touches a capability — for example, a real-time audio callback — mark it `@without(Alloc)`. The compiler rejects any call, `with`, or destructor (`Box` drop) anywhere beneath it that could use `Alloc`.

---

## 9. Generics, Protocols, and Closures

### Protocols: Three Ways to Use Them, Three Clear Costs

Define an interface with `protocol` and implement it with `extension`.

```vestra
protocol Checksum {
    inout func write(_ bytes: Span[UInt8])
    func finish() -> UInt64
}

struct Fnv1a { var state: UInt64 }

extension Fnv1a: Checksum {
    inout func write(_ bytes: Span[UInt8]) {
        for b in bytes {
            self.state = (self.state ^ b.to[UInt64]()) &* 0x100000001b3
        }
    }
    func finish() -> UInt64 { self.state }
}
```

When using a protocol, you choose the exact performance trade-off:

1. **`[T: Checksum]` (Generic parameter):** The compiler generates a specialized version for each concrete type. Direct calls, zero overhead.
2. **`some Checksum` (Opaque return type):** Return a specific concrete type without naming it in your public API. Still zero overhead.
3. **`dyn Checksum` (Borrowed interface view):** Two machine words (pointer to the value + method table). Calls go through the table, **never allocates**, and borrows the value in place (it is a `nonescaping` view). If the protocol leaves a type open, you must fill it in, even one it inherits: `dyn Source[Item = UInt8]`.

You can also pass compile-time constants as generic parameters (`struct Ring[T, const N: Int] where N > 0`) and validate invariants with `where` clauses. A `where` can also reach inside a type: `where I.Element: Eq`.

### Closures

Closures are written `{ params => body }`. A body of several lines goes below the `=>`, and its last line is the value:

```vestra
let order = pick(3, { a, b =>
    let x = weights[a]
    let y = weights[b]
    if x != y { x > y } else { a < b }
})
```

A closure can't return a view of what it captured; return an index, or a copy. How closures capture outer variables is decided automatically by how they are used:

- **Non-escaping closures** (passed to a `nonescaping` parameter, like `forEach` or `withLock`): capture local variables by borrow — read-only if only read, `inout` if modified — with zero heap allocation:
  ```vestra
  var total = 0
  forEach(scores.span(), { x => total += x })
  ```
  Because such a closure may change what it borrowed, it must never run inside itself. So if a function receives one, it can call it as often as it likes, but it cannot `copy` it. If you store one in a struct, you need `inout` access to the struct to call it. (Closures marked `@shareable` change nothing, so neither limit applies to them.) What it borrowed is free again when the call ends, unless the function hands back something that still holds the closure; then it stays locked for as long as you use that.
- **Escaping closures** (stored in a struct, returned, or sent to another thread): copy or move their captures into their own inline value. Because each closure keeps its own concrete size, you never get a surprise heap allocation; functions accept them via a generic bound like `func later[F: linear () -> Unit](_ job: sink F)`.
- **Once-only closures (`linear`):** Guaranteed to run exactly once, so they can consume `linear` values (like retiring a `Loan` inside a `withLock` callback or a scheduled job).
- **Plain function pointers (`fn(Int) -> Int`):** Just a single code address with no captures — compatible with C callbacks when marked `@extern("C")`. To get one for a method, write a small closure that calls it.

### Keeping Handles From Two Devices Separate (`[Brand]`)

Sometimes you discover two identical devices at runtime — they have the exact same type, so normal type checking can't stop you from accidentally submitting Device A's queue to Device B.

Vestra solves this with zero runtime cost using a tagged callback parameter:

```vestra
withDevice(rawA, { [Brand] devA =>
    let qA = devA.makeQueue()          // Queue[Brand]
    withDevice(rawB, { [Brand2] devB =>
        // devB.submit(qA)             // Compile error: Brand != Brand2!
        devA.submit(qA)                // OK
    })
})
```

Each call to `withDevice` invents a fresh, unnameable tag for `Brand`, and nothing tagged with `Brand` can escape the block.

### Reusable Helpers That Forward Capabilities and Errors

Suppose you want one `retry` helper that works whether the code inside it uses a database, a logger, fails with `DbError`, fails with `Timeout`, or doesn't fail at all. You abstract over the caller's permissions with `using C` and errors with `throws E`:

```vestra
func retry[A, using C, throws E: Discardable](
    _ times: Int,
    _ body: nonescaping () using C throws(E) -> A
) using C throws(E) -> A {
    var left = times
    while left > 0 {
        do { return try body() }
        catch { left -= 1 }
    }
    try body()
}

// Works with any capabilities and errors — inferred automatically from the closure!
let user = try retry(3, { try Db.findUser(7) })
let seven = retry(3, { 7 })   // No `try` needed when the closure can't fail!
```

---

## 10. Concurrency: Threads, Safety Markers, and Lightweight Fibers

Vestra does **not** put `async`/`await`, `spawn`, or channels into the grammar. Concurrency is built in libraries on top of a few compiler-checked rules.

### Thread-Safety Markers (Derived Automatically)

The compiler checks two thread-safety properties automatically from a type's fields:

- **`Sendable`** — safe to **move** sole ownership to another thread or CPU core.
- **`Shareable`** — safe to **read concurrently** from multiple cores at once (required for `static` globals and shared `Arc[T]`).

Why split them? A single-threaded arena or `RawCell[T]` is safe to hand off to one other core (`Sendable`), even though two cores must never read it at the same time (not `Shareable`). Raw pointers (`Ptr`, `MutPtr`) are neither unless a library author explicitly writes `@asserted extension ...` with a `// Safety:` comment (audited by `vestrac audit --unsafe`).

Cross-core shared mutation always goes through `Atomic[T]` (using the standard C++20 memory orders: `.relaxed`, `.acquire`, `.release`, `.acqRel`, `.seqCst`) or a library lock built on `Atomic[T]` and `RawCell[T]`.

### Pausable Functions and Fibers (`Suspend`)

If you want thousands of concurrent tasks (like Go goroutines or ZIO fibers) without `async`/`await` coloring every combinator:

- Functions that may pause simply list `using Suspend` in their signature.
- Helpers like `retry` pass `Suspend` through their `[using C]` parameter automatically — **no separate async version needed**.
- While a fiber runs, only suspending functions live on the fiber's tiny stack; ordinary functions run on the worker thread's stack. The compiler computes each fiber's exact stack size ahead of time — no 16 KB guard pages per sleeping fiber.
- Values tied to a specific OS thread or CPU core (like a spinlock guard or per-core pointer) are marked `@threadbound`, and the compiler refuses to let you hold one across a suspension point.
- Structured concurrency (`zipPar`, `race`, `withScope`) and cancellation (`Cancelled` error) are ordinary library code on top of `Suspend` and `Fiber`:

```vestra
func loadPage(_ id: Int) using Suspend, Db, Http throws(DbError | HttpError | Cancelled | NoStacks) -> Page {
    let (user, posts) = try zipPar(
        try reserve[2](),
        { try retry(3, { try Db.user(id) }) },
        { try Http.posts(id) }
    )
    Page(user: user, posts: posts)
}
```

If you are writing a kernel or single-threaded tool that doesn't use fibers, you never need to touch `Suspend` at all.

---

## 11. Compile-Time Code and Bare-Metal Control

### `comptime`: No Macros, No Preprocessor

Instead of `#ifdef` or token-generating macros, Vestra runs pure, sandboxed Vestra functions at compile time using the **target machine's** exact integer sizes and layout:

```vestra
comptime func alignUp(_ n: Int, to a: Int) -> Int {
    (n + a - 1) / a * a
}

const PAGE_ALIGNED: Int = alignUp(5000, to: 4096)
```

- **Gate a whole file:** `@when(cfg.arch == .x86_64)` written above the `module` line applies to every declaration and import in the file.
- **Compile-time checks that always run:** `comptime { assert(Type.of(Regs).field("ctrl").offset == 0x10, "bad layout") }` checks struct layouts, constant ranges, or even walks a message type's fields with `Type.of(T)` to prove it contains no pointers before sending it across address spaces.
- **`derive`:** `derive(Eq, Hash, Clone) for Config` generates standard implementations without macros — and respects `private` fields, so outsiders cannot derive `Clone` on your handle type. You can also write them by hand: `Eq` asks for `eq`, `Ord` for `compare`, `Hash` for `hash(into:)` and `Clone` for `clone()`. `==` and `<` then use what you wrote. Floats have `==` and `<` but are neither `Ord` nor `Hash`, because of `NaN`.
- **Conditional compilation that doesn't rot:**
  ```vestra
  comptime if cfg.arch == .aarch64 {
      aarch64Flush()
  } else if cfg.arch == .x86_64 {
      x86Flush()
  }
  ```
  Unlike C's `#ifdef` or Rust's `#[cfg]`, **every branch is parsed and type-checked** against a matching target configuration from your manifest, so code for other architectures doesn't silently break while you work on your own machine. A normal build checks the names and types in such code. Run `vestrac check --all-targets` in CI to get every check, borrows and moves included, for each target you list.
- **Embedding binary assets:** `static FONT: [embedSize("font.bin")]UInt8 = embedBytes("font.bin")`.

### Hardware Layout, SIMD, MMIO, Assembly, and C FFI

- **Fixed arrays & portable SIMD (`[N]T`):** Always laid out contiguously like a C array. Numeric arrays support lane-wise wrapping math (`&+`, `&-`, `&*`), comparisons (`a.laneEq(b)`), branch-free `select(mask, a, b)`, reordering (`v.shuffle[[3, 2, 1, 0]]()`), reductions (`.sum()`, `.min()`, `.max()`), and saturating lanes (`.addingSaturating`, `.subtractingSaturating`). Plain `a == b` compares whole arrays and returns a `Bool`.
- **Exact layouts:** `@repr(C)`, `@repr(packed)`, `@repr(packed(N))`, `@repr(align(N))`, `@repr(union)`, and bitfields with `@bits(N)`. Misaligned packed fields cannot be borrowed by address — you read or assign them by value, preventing hardware alignment faults.
- **Safe byte parsing:** `bytes.loadAs[Header](at: offset)` decodes fixed-layout plain structs from any `Span[UInt8]` without needing `RawMemory` or alignment guarantees.
- **Inline assembly (`Asm`):** an operand is `name: value`, which the compiler puts in a register of its choosing and the template names as `{name}`, or `"register": value`, which pins it, as a system call needs: `in: ["rax": number, "rdi": first], lateout: ["rax": &result]`. A label in an `asm` block is a number, so the block can be copied wherever the function is; names are for module-level `asm` and `@naked` functions. On `x86_64` the template is in Intel syntax, where `1b` is a binary number, so use other digits (`2:` and `jmp 2b`).
  ```vestra
  func readCycleCounter() using Asm -> UInt64 {
      var out: UInt64
      asm(out: [r: &out], options: [nomem, preservesFlags]) {
          "mrs {r}, cntvct_el0"
      }
      out
  }
  ```
  A brace that belongs to the assembly itself is doubled: `"st1 {{v0.16b}}, [{p}]"`.
- **Interrupt handlers & no-FP builds:** `@interrupt func irqHandler()`, `@nofp` (forbids floating-point and vector registers — even for `memcpy`), and `@cpu("avx2")` (gated on `Asm` so callers must check CPU support first).
- **C interop (`Extern`):** `@extern("C") func write(_ fd: Int32, _ buf: Ptr[UInt8], _ n: UInt) -> Int` (plus `"sysv64"`, `"win64"`, `"aapcs"`, `"aapcs64"`, and `"efiapi"`).
  - Only types that C has may cross: numbers, `Bool`, pointers, C function pointers, enums with a backing integer, and plain `@repr(C)` structs. No `Span`, no `throws`.
  - A function pointer that comes *from* C says `using Extern` in its type, so calling it needs the permission too.
  - `p.asFunction[F]()` turns an address you looked up at run time into a C function pointer.
  - C++ exceptions and `longjmp` must never pass through Vestra code, because its cleanup would be skipped.

---

## 12. Packages, Programs, and Libraries

> These rules are in [SPEC.md](SPEC.md) §13. `vestrac` reads the manifest and builds programs, with the packages they depend on compiled in. Library images, C libraries, and the loading and replacement of libraries described below are specified but **not built yet**.

### The Manifest: `Vestra.toml`

Every package has one `Vestra.toml` that lists what is in it and what to build:

```toml
[package]
name = "player"
targets = ["aarch64-macos", "x86_64-linux"]
features = ["trace"]
forbid = ["Asm"]

[modules]
"player" = ["src/main.vst"]
"player.audio" = ["src/audio/mixer.vst", "src/audio/output.vst"]

[dependencies]
std = { toolchain = true }
codec = { path = "../codec" }

[[image]]
name = "player"
kind = "program"
main = "player.run"
panic = "abort"
```

- **Every source file is listed by name.** No wildcards, so nobody can slip a file into your module. Forget one, and the compiler tells you.
- **A module's name starts with its package's name,** so every `import` shows where it leads.
- **A build never runs code from a package.** There are no build scripts. If you generate source files, do it before you call `vestrac build`.
- **To build it,** run `vestrac build --package . --release` in that folder, which leaves a program named after the image there. `vestrac run --package . -- args` builds and runs it.
- **No version numbers for now.** A dependency is a folder, or comes with the compiler. A program contains exactly one build of each package.
- **`main` is an ordinary function that you name here.** It takes nothing and returns nothing or an `Int32` exit status. A kernel gives an `entry` symbol instead.

### What the Program Was Started With

`main` has no parameters. As in Swift, the arguments are something you ask the standard library for, from anywhere in the program:

```vestra
module count

import std.process

func main() -> Int32 {
    let args = process.CommandLine.arguments()
    for i in 1..<args.count {                        // argument 0 is the program's name
        if Str.from(utf8: args.bytes(i)) == nil { return 100 }
    }
    (args.count - 1).to[Int32]()
}
```

- **An argument is bytes** (`Span[UInt8]`), because no system promises UTF-8. `Str.from(utf8:)` turns it into text, or tells you it isn't.
- **You name it through the module,** `process.CommandLine`, as with anything you import. To pass the arguments to a function, their type is `process.Arguments`.
- **It exists on macOS, Linux and Windows.** A freestanding program has no arguments, and there `std.process` declares nothing.

Files come from `std.fs`, on macOS and Linux:

```vestra
module duplicate

import std.fs
import std.process

func duplicate(_ from: Span[UInt8], _ to: Span[UInt8]) using fs.Files throws(fs.Error) {
    let contents = try fs.read(from)
    try fs.write(to, contents.bytes())
}

func main() -> Int32 {
    let args = process.CommandLine.arguments()
    if args.count != 3 { return 2 }
    with fs.Files = fs.Files.system() {
        do {
            try duplicate(args.bytes(1), args.bytes(2))
            0
        } catch let e {
            match e { case .notFound: 3; case _: 1 }
        }
    }
}
```

- **Opening a file by name takes `fs.Files`,** so a signature says which functions do. `main` makes one with `fs.Files.system()`, and a module can rule files out with `forbid fs.Files`.
- **An open `fs.File` needs nothing more.** It reads into a buffer of yours, writes, and closes itself; `close()` reports the failure that `deinit` would drop.
- **`fs.read` gives a `Contents`,** which owns the memory and frees it. `bytes()` views it.
- **A path is bytes,** as an argument is: `"notes.txt".bytes()`.

### Printing, and Other Small Things

```vestra
module total

import std.fmt
import std.io
import std.text
import std.time

func main() {
    let start = time.monotonicNanos()
    var sum = 0
    for i in 0..<100 { sum += i }

    var line = text.FixedText[64].empty()
    _ = line.append(b"sum ".span())
    _ = fmt.signed(&line, sum)
    _ = io.write(line.bytes())
    io.print("")
    if time.monotonicNanos() < start { io.printError("the clock went back") }
}
```

- **`io.print` writes a `Str` and a newline,** and `io.write` writes bytes as they are. `printError` and `writeError` go to standard error.
- **A line is built, then written.** There is no format string: `fmt.decimal`, `fmt.signed` and `fmt.hex` append to a `FixedText`.
- **Nothing is buffered,** so each call writes to the system.
- **`std.text`** works on bytes: `text.equal(a, b)`, `text.startsWith(line, prefix)`, `text.compare(a, b)` for byte order (an `Ordering`), `text.nextWord(line, from: i)` for the next word's two ends, and `text.decimal(word)`, which gives a `UInt?` and takes no sign.
- **`std.mem`** fills a span and copies into one: `mem.fill(buffer.mutSpan(), repeating: 0)`, `mem.copyInto(buffer.mutSpan(), from: data)`.
- **`std.endian`** reads and writes integers in a named byte order at any offset: `endian.readU32LE(data, at: 8)`. A writer takes a span of yours `inout`, field after field: `var out = buffer.mutSpan()`, then `endian.writeU16LE(&out, at: 0, n)`.

`std.io` and `std.time` exist on macOS and Linux; `std.mem`, `std.endian` and the formatting work without an operating system.

### A Growable Array

```vestra
module squares

import std.heap
import std.io
import std.sort
import std.vec

func total(_ values: Span[Int]) -> Int {
    var sum = 0
    for value in values { sum += value }
    sum
}

func main() {
    var squares = vec.Vec[Int, heap.Heap].make(heap.Heap.make())
    for i in 0..<10 { squares.push(i * i) }
    squares.mutSpan()[0] = 100
    sort.ascending(squares.mutSpan())
    if total(squares.span()) == 385 { io.print("385") }
}
```

- **The rest of it:** `count()`, `capacity()`, `pop()` (a `T?`) and `clear()`. To shorten the type's name, write `typealias Numbers = vec.Vec[Int, heap.Heap]`, which also works to call `Numbers.make(...)`.
- **Appending and sorting:** `v.append(span)` pushes all of a span of plain values. `sort.ascending(v.mutSpan())` puts them smallest first, and `sort.by(v.mutSpan(), { a, b => a > b })` in the order you say. The sort isn't stable, and `sort.swap(&s, i, j)` exchanges two elements.
- **For a map,** see below.
- **The allocator is part of the type.** `heap.Heap` is the C library's memory, on macOS and Linux. Without an operating system you write your own `alloc.Allocator`.
- **You reach elements through a view:** `span()`, or `mutSpan()` to change them. While a view lives, the compiler won't let you `push`.
- **`push` panics when there is no memory.** Code that must carry on calls `reserve(n)` first, which says `false`.
- **Elements are destroyed with the array.** They can't be views or `linear` values.
- **Writing an allocator takes `RawMemory`:** making an `alloc.Block` says the memory is yours to give, and `release` says it came from you.

### Maps

```vestra
module words

import std.heap
import std.io
import std.map

func main() {
    var counts = map.BytesMap[Int, heap.Heap].make(heap.Heap.make(), seed: 0)
    let text: [3]StrConst = ["tea", "milk", "tea"]
    for word in text {
        let i = counts.index(of: word.bytes(), orPut: 0)
        counts.mutValues()[i] += 1
    }
    if counts.values()[counts.find(b"tea".span())!] == 2 { io.print("2") }
}
```

- **Two maps.** `map.BytesMap[V, A]` is keyed by bytes, which it copies into itself; use it for text. `map.Map[K, V, A]` is keyed by any `Hash` type it can own, such as a number or a small struct.
- **Entries are numbered,** in the order they were put. `find` and `index(of:orPut:)` give you the number, and `values()` or `mutValues()` reach the value.
- **It takes two statements to count:** the compiler won't let `index(of:orPut:)` run inside `mutValues()[...]`.
- **The other calls:** `set(key, value)`, `count()`, `clear()`, `key(at:)` on a `BytesMap`, and `keys()` and `remove(at:)` on a `Map`. To change a value while reading its key, use `parts()`, or `entry(at:)` on a `BytesMap`. Removing moves the last entry into the gap, so its number changes.
- **The seed guards against chosen keys.** `0` is fine for input you trust; otherwise pass a secret number.

Environment variables are not in the standard library yet; call C for those (`Extern`).

### Dynamic Libraries

There are two ways to share code between separately built files:

| | C interface | Vestra interface |
|---|---|---|
| Works with | any language, any compiler version | Vestra code from the same compiler |
| Keeps ownership, errors, and capabilities | no | yes |
| Must match exactly | not checked | checked before `main` runs |

A library's manifest says which packages it **exports**, and everything `public` in them is available. The price of the Vestra interface is that *any* change to it, even an added function, means rebuilding the programs that use it. Changing only the body of an ordinary function does not.

Three rules are worth knowing:

1. **A package that has a `static` lives in exactly one library.** Two copies of an "is this device taken?" flag would hand out the device twice.
2. **Libraries are never unloaded,** so a function pointer or a string constant from one stays valid.
3. **Generic code is compiled into whoever uses it.** A fix in `Vec` therefore rebuilds its users.

If you are writing your own operating system, a target can name the image that starts programs on it. The compiler then puts a small start function into each program, which checks all libraries before `main` runs.

### Loading Code While the Program Runs

- **Plug-ins and hot reload:** a program can open a special kind of library (`loadable`) while it runs, look up a function by name, and call it. Such a library keeps no changeable state of its own; the program passes its state in. So an old and a new build can be open side by side. Opening one needs the `Load` permission, which a module can forbid.
- **Replacing a shared library inside running programs:** an operating system can turn this on for its own libraries. Only the inside of functions may change, not types or signatures. It is off by default, and Vestra's safety guarantees hold only if the author of the change vouches for it.

---

## 13. Things That Catch Newcomers

Most habits from another language get an error that names the Vestra spelling. These are the ones worth knowing before you start:

| You might write | What Vestra wants |
|---|---|
| `guard let x = f() else { ... }` | There is no `guard`: `let x = if let y = f() { y } else { return nil }` |
| `if let a = f(), let b = g()` | One binding for each `if let`: nest them |
| `case .a, .b:` | `case .a \| .b:` |
| Two statements in a `match` arm | Braces: `case .a: { ... }` |
| `.done` alone on a line after another statement | A leading `.` continues the line above: write `;.done` or `return .done` |
| `t.0` on a tuple | Take it apart: `let (a, b) = t` |
| `self.send(self.big)` or `self.load(self.table.span())` in an `inout` method | A view, or a value too big to copy implicitly, is borrowed until the call returns: take what the callee needs into a local first |
| `func main(_ args: ...)` | `main` takes nothing: `import std.process`, then `process.CommandLine.arguments()` |
| Changing `o` inside `if let v = o`, then using `v` | Copy what you need out of `v` first |
| `if let x = slot { consume(x) }` | To take it out, `slot.take()`; in a consuming loop, `if let x = sink slot` |
| `try f() == 3` | `try` covers the comparison too: `(try f()) == 3` |
| A call through a function pointer to keep a function from being inlined | `@inline(.never)` on the function (it has no effect on one that can suspend) |
| `some`, `with`, `copy` or `protocol` as a name | They are keywords |
| `1:` and `jmp 1b` in `x86_64` assembly | Other digits: `2:` and `jmp 2b`. A number made of 0s and 1s reads as binary there |
| A named label, `.Lhalt:`, in an `asm` block | A numbered one. Names are for module-level `asm` and `@naked` functions |

`forbid` covers a whole module, though one file's header writes it: code that needs an unsafe capability goes in another module.

Ownership only helps where a resource is a type. A handle kept as a `UInt` can be leaked or used twice without a word from the compiler. Wrap it in a `unique struct` with `private` fields, or a `linear struct` if forgetting it must not compile, and let nothing else make one.

---

## 14. Quick Map: Coming from Another Language

| Concept | C / C++ | Rust | Swift | Vestra |
|---|---|---|---|---|
| Read-only borrow | `const T&` | `&T` | `borrowing` | `read` *(default)* |
| Mutable borrow | `T&` | `&mut T` | `inout` | `inout` (`&x` at call site) |
| Move ownership | `std::move(x)` | by value | `consuming` | `sink` |
| Slice / borrowed view | `std::span<T>` | `&[T]` / `&mut [T]` | `Span<T>` | `Span[T]` / `MutSpan[T]` |
| Must-consume handle | *(none)* | *(none; `Drop` only)* | `~Copyable` *(optional)* | `linear struct` |
| Nullable value | `T*` / `optional` | `Option<T>` | `T?` | `T?` (`Optional[T]`) |
| Error handling | errno / exceptions | `Result<T, E>` + `?` | typed `throws` | `throws(E)` + `try` / `Result` |
| Interfaces / traits | virtual / concepts | `trait` / `dyn Trait` | `protocol` / `any P` | `protocol` / `[T: P]` / `dyn P` |
| Unsafe boundary | none | `unsafe { ... }` | `UnsafePointer` | `with RawMemory` / `Mmio` / `Asm` / `Extern` + `forbid` |
| Conditional compile | `#ifdef` | `#[cfg(...)]` | `#if` | `comptime if cfg...` (all branches checked) |
| Package manifest | CMake, make, ... | `Cargo.toml` | `Package.swift` | `Vestra.toml` (no build scripts) |
| Audit trail | external tools | `grep unsafe` | manual | `vestrac audit --unsafe / --asm / --capabilities / --stack` |

---

## Where to Go Next

- **[SPEC.md](SPEC.md)** — The complete, exact language specification and grammar.
- **[ENFORCEMENT.md](ENFORCEMENT.md)** — How Vestra catches 18 real OS/driver safety bugs (forged handles, dropped DMA loans, wrong-device queues, raw MMIO bypasses) at compile time.
- **[conformance/effects/](conformance/effects/)** — Worked examples of capabilities, error sets, and lightweight fibers (`F1`–`F8` for valid programs, `R1`–`R32` for mistakes the compiler rejects).
- **[docs/05-core-calculus.md](docs/05-core-calculus.md)** — A small, tested model of the borrowing rules in sections 4–6, and the holes it found.
- **[docs/08-package-manifest.md](docs/08-package-manifest.md)** — More examples of `Vestra.toml`, and the reasons behind it.
- **[conformance/controls/](conformance/controls/)** — Short, idiomatic examples of valid ownership, linear tables, and view patterns (`W1`–`W11`).
