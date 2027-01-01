# Diagnostic codes

Made from `compiler/Sources/VestraDiagnostics/Explanations.swift`; edit that, then run
`vestrac explain --markdown > docs/diagnostics.md`. `vestrac explain <code>` prints one.
Section numbers are those of [SPEC.md](../SPEC.md). Each program below lacks only its `module` line.

## `asm-in-suspending`

An `asm` block is in a function that may suspend (§12.7).

**Fix:** Put the block in an ordinary function and call that.

## `brand-escapes`

A value tied to a scope, such as a child of `withScope`, would leave it (§12.6).

**Fix:** Join it inside the scope and return its result.

## `closed-module`

A package's files and its `[modules]` table disagree (§13.2).

**Fix:** List every `.vst` file of the package under the module that its `module` line declares.

## `comptime-assert`

A check that is made at compile time fails, or cannot be made (§10, §11).

**Fix:** Read the message: it names the value that is wrong.

Gets this code:

```vestra
comptime { assert(1 + 1 == 3, "sums") }
```

Put right:

```vestra
comptime { assert(1 + 1 == 2, "sums") }
```

## `copy-of-move-only`

A `unique` or `linear` value cannot be copied (§5.2).

**Fix:** Move it, or borrow it.

Gets this code:

```vestra
unique struct T { let x: Int }
func f(_ t: T) { let u = copy t; _ = u.x }
```

Put right:

```vestra
unique struct T { let x: Int }
func f(_ t: T) { _ = t.x }
```

## `deferred`

A warning from `check`: something is decided only when code is generated.

**Fix:** Run `vestrac build` to have it checked.

## `duplicate-conformance`

A type would conform to one protocol twice (§7.3).

**Fix:** Keep one of them. Some built-in types conform already.

Gets this code:

```vestra
struct P { let x: Int }
derive(Eq) for P
derive(Eq) for P
```

Put right:

```vestra
struct P { let x: Int }
derive(Eq) for P
```

## `duplicate-member`

One name is declared twice where it must be one thing. There is no overloading.

**Fix:** Rename one.

Gets this code:

```vestra
func f() { let a = 1; let a = 2; _ = a }
```

Put right:

```vestra
func f() { let a = 1; let b = 2; _ = a + b }
```

## `exclusivity`

While one thing may change a value, nothing else may read or change it (§5.4).

**Fix:** Take what the other needs into a local first, or end the first use.

Gets this code:

```vestra
struct K { var n: Int }
func take(_ k: inout K) -> Int { k.n += 1; return k.n }
func add(_ k: inout K, _ v: Int) { k.n += v }
func f(_ k: inout K) { add(&k, take(&k)) }
```

Put right:

```vestra
struct K { var n: Int }
func take(_ k: inout K) -> Int { k.n += 1; return k.n }
func add(_ k: inout K, _ v: Int) { k.n += v }
func f(_ k: inout K) { let n = take(&k); add(&k, n) }
```

## `forbidden-capability`

A capability is used where `forbid` or `@without` rules it out, or an unsafe `with` lacks its `// Safety:` comment (§8).

**Fix:** Move the work to a module that may, or write above the `with` what has to be true for it.

Gets this code:

```vestra
func f() {
    with RawMemory {}
}
```

Put right:

```vestra
func f() {
    // Safety: nothing is done with it.
    with RawMemory {}
}
```

## `interrupt-row`

An `@interrupt` handler has a shape or a use that hardware entry cannot have (§12.3).

**Fix:** Make it a free function with no parameters or one `inout` frame, and name it only with `addr`.

Gets this code:

```vestra
@interrupt func onIrq() {}
func f() { onIrq() }
```

Put right:

```vestra
@interrupt func onIrq() {}
func f() { _ = addr(onIrq) }
```

## `invalid-cast`

`as` reinterprets bits, and these types cannot be read as each other.

**Fix:** To convert a value use `.to[T]()` or `.toWrapping[T]()`. `as` needs two `Trivial` types of one size.

Gets this code:

```vestra
func f(_ x: Int) -> UInt32 { x as UInt32 }
```

Put right:

```vestra
func f(_ x: Int) -> UInt32 { x.to[UInt32]() }
```

## `invalid-ordering`

An atomic operation was given a memory order that it cannot have.

**Fix:** A load takes `.relaxed`, `.acquire` or `.seqCst`; a store `.relaxed`, `.release` or `.seqCst`.

Gets this code:

```vestra
static FLAG: Atomic[UInt32] = Atomic(0)
func f() -> UInt32 { FLAG.load(order: .release) }
```

Put right:

```vestra
static FLAG: Atomic[UInt32] = Atomic(0)
func f() -> UInt32 { FLAG.load(order: .acquire) }
```

## `io-error`

A file could not be read, or no file was given.

**Fix:** Check the path and the command line.

## `linear-not-consumed`

A `linear` value must be used up exactly once on every path, and on some path it is not (§5.5).

**Fix:** Pass it on to a `sink` parameter or call its `sink` method, on each path. `defer` does it for all of them but one that ends in a call that does not return: consume it before that call, or pass it on.

Gets this code:

```vestra
linear struct T { let x: Int }
func end(_ t: sink T) { let T(x: _) = t }
func f(_ early: Bool) {
    let t = T(x: 1)
    if early { return }
    end(t)
}
```

Put right:

```vestra
linear struct T { let x: Int }
func end(_ t: sink T) { let T(x: _) = t }
func f(_ early: Bool) {
    let t = T(x: 1)
    if early { end(t); return }
    end(t)
}
```

## `misaligned-borrow`

A field of a packed struct would be borrowed, and may be misaligned (§6.3).

**Fix:** Copy it to a local, change that, and assign it back.

Gets this code:

```vestra
@repr(packed) struct W { var tag: UInt8; var n: UInt32 }
func bump(_ n: inout UInt32) { n = n &+ 1 }
func f(_ w: inout W) { bump(&w.n) }
```

Put right:

```vestra
@repr(packed) struct W { var tag: UInt8; var n: UInt32 }
func bump(_ n: inout UInt32) { n = n &+ 1 }
func f(_ w: inout W) { var n = w.n; bump(&n); w.n = n }
```

## `missing-capability`

A call needs a capability that is not in scope here (§8.1).

**Fix:** Add it to this function's `using`, or bring one into scope with `with`.

Gets this code:

```vestra
capability struct Db { private let seal: UInt8 }
func find() using Db -> Int { 1 }
func go() -> Int { find() }
```

Put right:

```vestra
capability struct Db { private let seal: UInt8 }
func find() using Db -> Int { 1 }
func go() using Db -> Int { find() }
```

## `move-out-of-borrow`

A value that was only lent would be moved (§5.6, §5.7).

**Fix:** Declare the parameter `sink` to own it, or leave it where it is.

Gets this code:

```vestra
unique struct T { let x: Int }
func take(_ t: sink T) {}
func f(_ t: T) { take(t) }
```

Put right:

```vestra
unique struct T { let x: Int }
func take(_ t: sink T) {}
func f(_ t: sink T) { take(t) }
```

## `move-out-of-capture`

A closure would move away what it captured (§5.7, §7.4).

**Fix:** Pass the value as an argument of the closure, or capture only what is read.

Gets this code:

```vestra
unique struct T { let x: Int }
func take(_ t: sink T) {}
func f(_ t: sink T) { let g = { take(t) }; g() }
```

Put right:

```vestra
unique struct T { let x: Int }
func take(_ t: sink T) {}
func f(_ t: sink T) { take(t) }
```

## `moved-while-borrowed`

A value is moved while something still views it (§5.4).

**Fix:** Finish with the view before the move.

Gets this code:

```vestra
unique struct B { let bytes: [4]UInt8 }
func take(_ b: sink B) {}
func f() -> Int {
    let b = B(bytes: [0; 4])
    let view = b.bytes.span()
    take(b)
    return view.count
}
```

Put right:

```vestra
unique struct B { let bytes: [4]UInt8 }
func take(_ b: sink B) {}
func f() -> Int {
    let b = B(bytes: [0; 4])
    let view = b.bytes.span()
    let n = view.count
    take(b)
    return n
}
```

## `needs-disjoint`

A result that can be written through does not say what it can alias (§5.4).

**Fix:** Take the source `inout`, or mark the function `@disjoint` if no two results overlap.

## `no-member`

A name, type or member that was looked for is not there.

**Fix:** Check the spelling and the `import`. A line that starts with `.` continues the line above.

Gets this code:

```vestra
struct S { let x: Int }
func f(_ s: S) -> Int { s.y }
```

Put right:

```vestra
struct S { let x: Int }
func f(_ s: S) -> Int { s.x }
```

## `non-exhaustive`

A `match` or `catch` leaves a case out (§6.2).

**Fix:** Add the case, or `default`.

Gets this code:

```vestra
enum E { case a; case b }
func f(_ e: E) -> Int {
    match e {
        case .a: 1
    }
}
```

Put right:

```vestra
enum E { case a; case b }
func f(_ e: E) -> Int {
    match e {
        case .a: 1
        case .b: 2
    }
}
```

## `nopanic`

`@nopanic` code does something that can trap (§9.1).

**Fix:** Use the form that returns an Optional or wraps: `get`, `&+`, `slice`, `addingChecked`.

Gets this code:

```vestra
@nopanic func f(_ a: Int) -> Int { a + 1 }
```

Put right:

```vestra
@nopanic func f(_ a: Int) -> Int { a &+ 1 }
```

## `not-shareable`

What more than one thread reaches is not `Shareable`, or what moves to one is not `Sendable` (§4.3).

**Fix:** Use an `Atomic`, or a lock type that declares `Shareable` and says why.

Gets this code:

```vestra
static TOTAL: RawCell[Int] = RawCell(0)
```

Put right:

```vestra
static TOTAL: Atomic[Int] = Atomic(0)
```

## `not-visible`

A name is used where its `private`, `internal` or `package` does not reach. `private` means the file.

**Fix:** Use what the owner offers, or move the use into its file.

## `row-bound`

A capability or function does not meet a bound that the other side of a call requires (§8).

**Fix:** Give what the message names, or ask for less in the signature.

## `row-capture`

A closure captures a capability in a way that it may not (§8).

**Fix:** Give the closure the capability where it runs, or pass the closure where it cannot escape.

## `slot-not-empty`

An assignment would destroy a `linear` value that may be in the slot (§5.5).

**Fix:** Use `put`, which traps if it is full, or `replace`, and consume what comes out.

Gets this code:

```vestra
linear struct T { let x: Int }
func f(_ slot: inout T?) { slot = nil }
```

Put right:

```vestra
linear struct T { let x: Int }
func f(_ slot: inout T?, _ t: sink T) { slot.put(t) }
```

## `stack-budget`

More stack is needed than the budget written for it (§12.7).

**Fix:** Raise the budget, or make the frames smaller. `vestrac audit --stack` shows them.

## `suspending-recursion`

Suspending functions recurse, so their frames have no bound (§12.7).

**Fix:** Use a loop, or make the recursive part a function that does not suspend.

## `syntax`

The source is not Vestra's grammar.

**Fix:** Read the message: it names what was expected, or how Vestra spells what was written. Fix the first one first.

Gets this code:

```vestra
func f() { let mut x = 1; x = 2 }
```

Put right:

```vestra
func f() { var x = 1; x = 2 }
```

## `threadbound-suspend`

A `@threadbound` value is held where the fiber may move to another thread (§12.7).

**Fix:** End its life before the call that suspends.

## `type-mismatch`

What was written does not have the type or the form that its place needs. This code covers many rules.

**Fix:** The message carries the fix. Numbers are not converted implicitly: write `x.to[T]()`.

Gets this code:

```vestra
func f(_ x: UInt32) -> Int { x }
```

Put right:

```vestra
func f(_ x: UInt32) -> Int { x.to[Int]() }
```

## `unimplemented`

Vestra has this and `vestrac` does not build it yet.

**Fix:** Write it another way, and report it.

## `unreachable`

An arm or `catch` can never be taken (§6.2).

**Fix:** Delete it, or put the narrower case first.

Gets this code:

```vestra
enum E { case a; case b }
func f(_ e: E) -> Int {
    match e {
        case .a: 1
        case .b: 2
        case .a: 3
    }
}
```

Put right:

```vestra
enum E { case a; case b }
func f(_ e: E) -> Int {
    match e {
        case .a: 1
        case .b: 2
    }
}
```

## `unused-capability`

A warning: a function asks for a capability that it never uses (§8.1).

**Fix:** Take it out of `using`, so that callers need not hold it.

Gets this code:

```vestra
capability struct Log { var lines: Int }
func f() using Log {}
```

Put right:

```vestra
capability struct Log { var lines: Int }
func f() using Log -> Int { Log.lines }
```

## `unused-result`

A `Result` is dropped, so its error would be lost.

**Fix:** Write `try`, `match` it, or discard it with `_ =`.

Gets this code:

```vestra
enum E { case bad }
func g() -> Result[Int, E] { .ok(1) }
func f() { g() }
```

Put right:

```vestra
enum E { case bad }
func g() -> Result[Int, E] { .ok(1) }
func f() { _ = g() }
```

## `use-after-move`

A value is used after it was moved away, or may have been (§5.7).

**Fix:** Use it before the move, `copy` it if its type allows, or give the place a new value.

Gets this code:

```vestra
unique struct T { let x: Int }
func take(_ t: sink T) {}
func f() -> Int { let t = T(x: 1); take(t); return t.x }
```

Put right:

```vestra
unique struct T { let x: Int }
func take(_ t: sink T) {}
func f() -> Int { let t = T(x: 1); let x = t.x; take(t); return x }
```

## `use-before-init`

A part of a value is set before the value is there (§5.7).

**Fix:** Assign the whole value first.

Gets this code:

```vestra
struct P { var x: Int; var y: Int }
func f() -> Int {
    var p: P
    p.x = 1
    p.y = 2
    return p.x
}
```

Put right:

```vestra
struct P { var x: Int; var y: Int }
func f() -> Int {
    var p: P
    p = P(x: 1, y: 2)
    return p.x
}
```

## `view-escapes`

A view would outlive what it views, or a signature does not say what its result views (§5.4).

**Fix:** Return an index or a value in place of the view, or name the source with `@bounded(by:)`.

Gets this code:

```vestra
func f() -> Span[UInt8] { let a: [4]UInt8 = [0; 4]; return a.span() }
```

Put right:

```vestra
func f() -> Int { let a: [4]UInt8 = [0; 4]; return a.span().count }
```
