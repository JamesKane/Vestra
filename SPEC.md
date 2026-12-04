# Vestra 2 Language Specification

*Vestra 2 is a systems programming language designed so a developer can hold the **whole language** in their head. It combines Swift- and Scala-3-flavoured surface syntax with value semantics, affine/linear ownership, non-escapable views, and compile-time capability rows — with no garbage collector, no hidden runtime, no surface references, no lifetime annotations, and no library baked into the grammar.*

Vestra 2 has one organizing rule:

> **Everything that matters is in the signature. Nothing that matters is hidden.**

A function's signature states what it borrows versus consumes (`read`/`inout`/`sink`), how it can fail (`throws(E)`), and what authority it can reach (`using ...`). If a behaviour is not written in a type or signature, the compiler guarantees it cannot occur.

---

## 1. Vision, priorities, and non-goals

Vestra 2 serves **operating systems** (bare-metal kernels, drivers, userland services) and **high-performance applications** (engines, audio, numerics, simulation) with **one language and no mode switch**. There is no freestanding vs. hosted dialect, no strict vs. managed split, and no global allocator assumption.

Priorities, in order: **safety, performance, security — weighted by comprehensibility.** When expressive power conflicts with comprehensibility, comprehensibility wins, and the boundary is bridged by ordinary libraries or external code generators (e.g., machine-description compilers), never by adding language magic.

**Non-goals (design invariants):**

- **No GC and no implicit reference counting.** Shared ownership is an ordinary library type (`Arc[T]`), never a language mode.
- **No null.** Absence is `Optional[T]` (`T?`).
- **No exceptions or stack unwinding.** Errors are values (`Result[T, E]` / `throws(E)`).
- **No inheritance, no classes, no virtual-by-default.** Composition and protocols only.
- **No surface references (`&T`/`&mut T`) and no lifetime syntax (`'a`).** Ownership is parameter modes; view lifetimes are inferred from scope and signature.
- **No concurrency runtime in the language.** No `async`/`await`, `spawn`, `select`, `Channel`, or `Future` in the grammar. Concurrency is built in libraries over `Atomic[T]`, move semantics, and non-escaping closures.
- **No macro language or AST quasiquoting.** Compile-time work is pure `comptime` evaluation, read-only type reflection, and `derive`. Large-scale code generation (registers, IPC stubs, machine graphs) is done by host tools outside the language.
- **No `unsafe` keyword.** Unsafe operations are four granular capabilities (`RawMemory`, `Mmio`, `Asm`, `Extern`) governed by the same `using`/`with` mechanism as every other authority, and bannable per module/package.
- **No preprocessor.** Conditional compilation is `comptime` branching on `cfg`, with every branch type-checked.
- **No ambient authority.** No mutable non-atomic `static` bindings, no implicit global allocator, no built-in I/O or math globals.
- **No significant whitespace.** Blocks are always brace-delimited.

---

## 2. The whole language

**The local-reasoning test.** Pick any line of Vestra 2; a developer can answer five questions from the signatures and types in scope and the line itself, without reading another file:

1. Does this allocate? *(only if `Alloc` is in the row, or the line uses a value whose type names an allocator it owns — `Box[T, A]`, `Vec[T, A]`; §8.3)*
2. Does this copy a non-trivial value? *(only where `copy` is written; implicit copies are `Trivial` values of at most 64 bytes and read-only views of two words, §5.2)*
3. Does this call indirectly? *(only through `dyn Protocol`, a function value, or a protocol capability in the row, §8.1)*
4. Can this fail recoverably? *(only if `throws(E)` / `try` is present. Traps are a separate, closed list: §9.1)*
5. What authority can this reach? *(its `using` capability row, plus authority held by the values passed to it, §8.3)*

**The compiler-known core.** Only types and operations whose semantics the compiler *must* enforce are built into the language:

- **Primitives:** `Int8`..`Int64`, `UInt8`..`UInt64`, `Int`, `UInt`, `Float32`, `Float64`, `Bool`, `Unit`, `Never`, fixed arrays/vectors `[N]T`.
- **Core algebraic types:** `Optional[T]` (`T?`), `Result[T, E]` (`throws(E)`).
- **Memory & views:** `Ptr[T]`, `MutPtr[T]`, `Span[T]`, `MutSpan[T]`, `Str` (UTF-8 `Span[UInt8]` view), `StrConst` (static string, §4.4), `RawCell[T]` (§12.4).
- **Concurrency & hardware primitives:** `Atomic[T]`, `MemoryOrder`, volatile load/store intrinsics, inline `asm`.
- **Compile-time reflection:** `Type`, `Field`, `cfg`.
- **Marker protocols:** `Primitive`, `Trivial`, `Copyable`, `Discardable`, `Escapable`, `Sendable` (§7.3).

Everything else — `Box`, `Vec`/`Buffer`, `Arc`, `String`, `HashMap`, `Mutex`, `Channel`, `MmioView`, `Sysreg`, `PerCpu`, `Matrix`, `Arena` — is **ordinary library code** with no special compiler status.

---

## 3. Lexical structure and syntax

The surface syntax is Swift- and Scala-3-flavoured: `func`, `struct`, `enum`, `protocol`, `extension`, `match`, argument labels, `let`/`var`. Type parameters use brackets `[T]`, avoiding `<T>` ambiguity.

- **Brace-delimited blocks always.** Indentation is formatting, never grammar.
- **Newlines separate.** Inside `{ }`, and at file level, a newline ends a statement, declaration, member or `match` arm; `;` does the same and is optional. A newline does **not** separate:
  1. while the innermost unclosed bracket is `(` or `[` (a `{` opened inside them separates by newline within its own body);
  2. after a line that **ends** with a binary or assignment operator, `.`, `,`, `:` or `=>`, or with a complete attribute;
  3. before a line that **begins** with `.`, `else`, `catch`, or a binary operator that has no prefix form (every binary operator except `-` and `&`);
  4. in a declaration header, before a line that begins with `using`, `throws`, `->` or `where`;
  5. between the strings of an `asm` template.

  So a line beginning with `(`, `[`, `-` or `&` always starts something new, never a call, index, subtraction or bit-and on the previous line. A line beginning with `.` continues a method chain; a leading-dot value such as `.none` that must stand on its own line follows a `;`.
- **Expression blocks:** A block evaluates to its final expression; `return` is for early exit. `if` and `match` are expressions.
- **Block heads:** In the head of `if`, `while`, `for` and `match`, a `{` always opens the body. A closure literal there must be parenthesized.
- **Brackets after an expression:** `e[...]` parses as one *bracket-application*. It is a generic instantiation when `e` names a type or a generic function, and an index otherwise. The grammar stays context-free; the distinction is made in name resolution.
- **Comments:** `//` to end of line; `/* ... */` block comments **nest**.
- **Source encoding:** UTF-8. Identifiers are ASCII letters/digits/`_` (starting with letter or `_`).
- **Contextual words:** `read`, `type`, `asm`, `volatile`, `out` and `clobbers` are reserved only in the position where the grammar uses them (a parameter mode, a protocol or extension member, a statement opening with `asm(`, an `asm` argument). Elsewhere they are ordinary identifiers, so a method may be named `read`.

---

## 4. Primitives, literals, bindings, and text

### 4.1 Numeric primitives and arithmetic

Integers: `Int8`, `Int16`, `Int32`, `Int64`, `UInt8`, `UInt16`, `UInt32`, `UInt64`, and pointer-sized `Int`, `UInt`. Floats: `Float32`, `Float64`. Each integer type exposes compile-time `T.min`, `T.max`, and `T.bitWidth`.

- **Overflow:** `+`, `-`, `*`, unary `-`, and `MIN / -1` **trap in every profile** (never undefined behaviour, and never a silent wrap). The program that is tested is the program that ships. Constant expressions that overflow are compile errors.
- **Explicit wrapping & checked ops:** `&+`, `&-`, `&*` always wrap, and are the written opt-out for hot paths and modular arithmetic. `addingChecked`, `subtractingChecked`, and `multiplyingChecked` return `(T, Bool)` where the second element is `true` on overflow.
- **Division/remainder by zero** traps in all profiles.
- **Shifts:** `<<` and `>>` operate in the left operand's type (`>>` is arithmetic on signed, logical on unsigned). A shift amount `< 0` or `>= T.bitWidth` traps in every profile; on constants it is a compile error. `x.shiftedWrapping(left: n)` / `(right: n)` take the amount modulo `T.bitWidth`.
- **Typed literals:** Unannotated integer and float literals adopt their expected context type (including inside shifts, binary ops, `if`/`match` arms, and calls) before codegen — e.g. `let k: UInt64 = 1 << 32` computes in `UInt64`, never in 32-bit `int`. A literal with no context type is `Int` or `Float64`.
- **No implicit numeric conversions:**
  - `x.to[T]()` converts and **traps** if `x` does not fit `T` (including `NaN` or out-of-range float-to-int).
  - `x.toWrapping[T]()` truncates or sign/zero-extends without trapping.
  - `T(literal)` types a literal explicitly (`UInt64(1)`). `T(x)` on a non-literal numeric `x` is a compile error naming `.to` and `.toWrapping`.

### 4.2 Byte reinterpretation (`as`)

`x as T` reinterprets the bits of `x` as type `T`. It is permitted **only** when:
1. Both source and target types are `Trivial`,
2. Both have identical compile-time size and alignment, computed from the real layout including `@repr` and `@bits` attributes,
3. **Every bit pattern of the source is a valid value of the target.** So the target may not be or contain a `Bool`, an `enum`, an `Optional`, a `Ptr`/`MutPtr` or a `StrConst` (use `E.from(raw)`, `x != 0`, or `Ptr.fromAddress` under `RawMemory`),
4. The source has no padding bytes,
5. **Every part of both types is visible at the call site.** For every struct held by value (§5.8) in the source or the target, at any depth, all of its fields are accessible there. Wrapping a type does not hide it: `bytes as [1]Handle` and `bytes as Wrapper` are rejected whenever `bytes as Handle` is. This prevents forging private capability and handle types by bit-casting.
6. **Neither type mentions a type parameter or a brand** (§7.4). `as` therefore cannot move a value from one brand to another, and a generic body cannot cast on a caller's behalf to a type it cannot inspect.

### 4.3 Bindings

- `let` (immutable) and `var` (mutable) at local scope. Every local is definitely-assigned before use.
- `const` at module or struct scope: immutable, compile-time-evaluated value.
- `static` at module scope: fixed-address storage. A `static` may hold **only** an immutable value, an `Atomic[T]`, a `RawCell[T]` (§12.4), or a struct/array composed of those — never a plain mutable value. Every core can reach a `static`, so its type must be `Sendable` (§7.3): a bare `RawCell` is rejected, a library `Mutex[T]` that asserts `Sendable` is accepted.
- `@noinit static` (§12.3): uninitialized `.bss` storage of a `Trivial` type, reachable only via `addr(decl)` under `RawMemory`.

**Static initialization.** A `static` other than a `@noinit` one is initialized **at compile time, in every profile**.

- Its initializer is any expression `comptime` can evaluate (§10): for example literals, operators, `if`, struct, enum, tuple and array construction, `Atomic(v)`, `RawCell(v)` and calls to `comptime func`s, including a type's `comptime static func`. A library type with `private` fields that is meant to live in a `static` offers such a constructor. A call to any other function is a compile error.
- It may contain `addr(decl)` and `addr(table[i])`. These are link-time constants: they can be stored in the value being built, but compile-time code cannot read through them, compare them or take their `.address`.
- The storage is emitted already holding the value. No guard, flag, lazy path or initializer code exists for it, so it may be used from an exception vector or the panic handler. An all-zero value may be placed in zero-filled storage; whatever loads the image, or runs first in it, must have cleared that storage.
- A `static` is never destroyed: its `deinit` does not run. Its type may not be `linear`, since nothing could consume it.
- A `static` has **exactly one definition**, emitted by the module that declares it. Every use in every module refers to that storage, including uses in generic or inlined code compiled elsewhere. (What separately loaded images share is a matter for a dynamic-linking model, which this specification does not yet have.)

### 4.4 Text

Vestra 2 has **no owned `String` type and no heap-allocating string interpolation in the language**.

- A string literal `"..."` has type **`StrConst`**: an immutable, UTF-8-validated view over bytes in static storage. `StrConst` is `Trivial` and escapes freely, so it can be a struct field (`struct Err { let msg: StrConst }`), a `const` or a return value.
- **`Str`** is the non-escapable UTF-8 view (§5.4) over any bytes. A literal adopts `Str` where the context expects one, and `c.str()` views a `StrConst` as a `Str`.
- A byte-string literal `b"..."` has type `[N]UInt8`.
- A byte-char literal `b'x'` has type `UInt8`.
- `Str` and `StrConst` expose `bytes() -> Span[UInt8]` and `count: Int`. Owned growable `String`, formatting (`Display`/`Sink`), and Unicode scalar iteration live in the standard library.

---

## 5. Values, ownership, exclusivity, and views

Vestra 2 has **value semantics with no surface references (`&T`/`&mut T`) and no lifetime syntax (`'a`)**. Mutation of a value owned elsewhere happens only through parameter modes.

### 5.1 Parameter modes

Every parameter (and method receiver) has one of three modes:

| Mode | Meaning | At the call site |
|---|---|---|
| `read` (default — omitted) | Transitive immutable view. Zero-copy. Caller keeps value. | `f(x)` |
| `inout` | Exclusive mutable view. Caller keeps value, mutated. | `f(&x)` |
| `sink` | Ownership transfers in. Caller's binding ends. | `f(x)` |

Method receivers use the same modes: `func` (`read self`), `inout func` (`inout self`), `sink func` (`sink self`).

**Function types carry parameter modes:** `(inout Table, Entry) using C -> Unit`. This allows factoring out scoped helpers (such as minting views and passing a table `inout` to a callback).

### 5.2 Affine bindings, `Trivial`, and `copy`

Every binding is **affine**: passing it to a `sink` parameter, returning it, or otherwise moving it leaves its place uninitialised (§5.7). Use-after-move is a compile error naming the move site — including when moving out of a struct field or an `Optional` slot via `.take()`.

- **`Trivial` types.** A type is `Trivial` if it is a primitive, a `Ptr[T]`/`MutPtr[T]`, a `StrConst`, or a `struct`, `enum` (with or without payloads), `Optional[T]`, `[N]T` or tuple whose fields and payloads are all `Trivial` — provided it has no `deinit`, is not `unique` or `linear`, is not `nonescaping`, and holds no `Atomic` or `RawCell`. This one definition governs implicit copy, `as` (§4.2), `@noinit` (§12.3) and `@repr(union)` (§6.3).
- **Implicit copy.** A `Trivial` value of **at most 64 bytes** copies implicitly. A larger `Trivial` value (such as `[4096]UInt8`) is `Copyable` but needs `copy x`, so a large `memcpy` is never silent. Passing by `read` never copies, whatever the size.
- **Views copy implicitly.** `Span[T]` and `Str` are not `Trivial` (they are `nonescaping`), but they copy implicitly: a copy is another read-only view with the same bound. A `MutSpan[T]` is **never** `Trivial` and **never** `Copyable`.
- **Non-trivial `Copyable` types require explicit `copy x`.** Duplicating a non-trivial value is never silent.
- **`unique struct`.** A struct declared `unique` has exactly one owner: it is never `Trivial` and never `Copyable`, whatever its fields. Unlike a `linear` value it may simply go out of scope. It is how a capability, token or lease says so in its declaration, without an empty `deinit`. A `unique` or `linear` type may also be `nonescaping`; every `linear` type is already move-only.
- **Move-only types** (`unique` types, types with `deinit`, `linear` types, `MutSpan[T]`, `Atomic[T]`, `RawCell[T]`, and types with non-copyable fields) cannot be copied at all; `copy` on them is a compile error.

### 5.3 The Law of Exclusivity (transitive)

For any storage location `L` at any program point:
1. Any number of `read` accesses to `L` may overlap, **or**
2. Exactly one `inout` access to `L` may be live — never both.
3. **Transitivity through views:** Reaching a `MutSpan[T]` field through a `read` parameter or `let` binding downgrades it to read-only (`Span[T]`). Writing through `t.slots[0] = v` inside `func inspect(_ t: DomainTable)` is a compile error.
4. **Disjointness:** Distinct struct fields are independent locations. Elements of a fixed array with distinct constant indices are independent; dynamic indices conflict with any other element of the same array. The fields of a `@repr(union)` struct overlap: together they are one location. Conflicts are judged by **path**, not by name: `h.hits += 1` does not conflict with a borrow of `h.m`.
5. **Disjoint partitions (compiler-known).** `MutSpan[T].split(at: i) -> (MutSpan[T], MutSpan[T])` returns two disjoint pieces that may be used `inout` at the same time. `MutSpan[T].chunks(n) -> MutChunks[T]` returns a `unique nonescaping` sequence whose `next() -> MutSpan[T]?` yields pieces disjoint from each other and independent of the sequence. All pieces take the bound of the span that was split, which stays held until every piece and the sequence are dead. **No other function gets this treatment:** pieces returned by a function you write, even one built from these two, are bounded under §5.4 like any result and conflict with each other.
6. **Interior cells:** The contents of an `Atomic[T]` or `RawCell[T]` are outside this law; only their own operations reach them.

**Views of arrays.** `a.span()` borrows the array `a` (`read`) and yields a `Span[T]`; `a.mutSpan()` borrows a `var` array `inout` and yields a `MutSpan[T]`. Neither moves `a`: the array is usable again once the view is no longer live (§5.4). There is no implicit array-to-span conversion.

### 5.4 Non-escapable views (`nonescaping`)

A type may be declared **`nonescaping struct`** — generalizing the compiler's non-escapability rule from built-in `Span[T]`/`MutSpan[T]`/`Str` to **any library type** (such as a `RegisterView` tied to a hardware `Lease`).

Every view has a **bound**: the set of *sources* it depends on. A source is a place, a temporary or a raw discharge. A view may be used only while all its sources are in scope and undisturbed. The bound is fixed by how the view arises:

| How the view arises | Its bound |
|---|---|
| `a.span()`, `a.mutSpan()`, forming a `dyn P` | the place `a`, and, if `a` is `nonescaping`, `a`'s own bound |
| Reading a `MutSpan` as a `Span` | the `MutSpan`'s bound, and the `MutSpan` itself when it is a named place, which it borrows `read` |
| A view of static data (a `StrConst`'s `str()`, a span of an immutable `static`) | empty: it may go anywhere |
| A copy, a move, a view field read, a pattern binding | the bound of the original |
| An initializer, tuple, array or enum case | every source of every view put into it; if no view was put in, it is **unattached**, tied to the scope that built it |
| A raw mint (`Span.raw`, `MutSpan.raw`, §12.1) inside a `with` discharge | unattached, tied to that discharge block |
| The result or thrown error of a call | given by the signature, below |

**At the call: the bound comes from the signature.** The sources of a returned view are gathered from the arguments, and no body is consulted:

- Every `read` and `inout` argument, the receiver and each capability in the row is a source, **except a `read` argument or receiver whose declared type is `Primitive` (§7.3: an integer, float or `Bool`), a `Ptr`/`MutPtr` or a `StrConst`.**
- The two rules here that look at a type look at the **declared** parameter type. A parameter declared with a type parameter, an associated type or `some P` is always a source by its place, whatever it is instantiated with.
- A `Span`, `Str` or `dyn P` argument passes on its own bound, so `first(a.span())` is bounded by `a`, not by the temporary span. Passed `inout`, the place holding it is a source too. A `MutSpan` passes on its own bound and, when it is a named place, that place as well, so a result reborrows it.
- Any other argument contributes its place, and, if it is itself `nonescaping`, its own bound as well.
- A `nonescaping` argument passed `sink` contributes its own bound. Other `sink` arguments contribute nothing.
- A temporary that is a source lives to the end of the enclosing statement, and the view cannot be used after that.
- A source reached through an `inout` argument is held exclusively while the result is live.
- An unattached view keeps its scope through a call: a result that takes its bound from one is confined to that scope too.

This default is deliberately conservative: `find(table, key: k) -> Span[T]` is bounded by `k` too if `k` is a `Str` or a struct, though not if it is an `Int`.

**Narrowing the bound.** A function, method or protocol requirement may replace the default with a `@bounded` attribute that lists the sources of its result and thrown error:

```vestra
@bounded(by: input) func token(_ input: Str, _ pos: inout Int) -> Str
@bounded(through: self) inout func next() -> Str?      // on an iterator over a Str
```

- The list is not empty, and only what it lists is a source. Other arguments, the receiver and capabilities in the row contribute nothing. Each entry names a parameter or `self`.
- `by: p`: `p` contributes exactly what it would under the rules above. Listing an argument those rules exempt is an error.
- `through: p`: `p` contributes **only its own bound**, that is, what it views, and not itself. The caller may go on using, changing or destroying `p` while the result lives. This is allowed only where `p`'s declared type is `nonescaping`-capable and `Copyable`, the result and error types are known `Copyable`, and none of them holds a `dyn P`. So neither side can hold a `MutSpan` or another exclusive view that two calls could hand out twice.
- In the body, a parameter's **place** and its **own bound** are different sources. Every source of a returned or thrown view must be one the list contributes, static data, or unattached. Under `through: p` that means a view `p` already holds, or one derived from it, never a view of `p`'s own inline storage. An unattached view may be returned only if the list has a `by:` entry.
- An implementation of a requirement may not contribute more than the requirement lists; if the requirement has no `@bounded`, the default applies to callers through the protocol. A call through a function type always uses the default.

**In the body: what a returned view may be made from.** Every source of a returned or thrown view must be one of those the signature gives the caller, static data, or unattached. A view of a local, of a temporary, of storage owned by a `sink` parameter, or of anything else the caller cannot see is rejected. An unattached view may be returned only by a function whose signature gives it at least one source, and it then takes the signature's bound: so `RegisterView(base: lease.base)`, or a span minted from raw memory, returned from `regs(of lease:)` is tied to `lease`. Otherwise an unattached view stays in the scope that built it, and a raw mint inside its discharge block. A closure body is held to the same rule with its own parameters; its captures are not sources it may return.

**Storing a view.** One rule covers every store of a `nonescaping` value (storing anything else is not restricted here), and it is keyed on where the view lands. Assigning a place, writing an element or field reached through a view, `put`, `replace`, and a closure's assignment to a capture are all stores. A store through a view is a store into that view's sources.

- Every source of the stored view must stay in scope for as long as every destination is used afterwards. The destination then holds those sources; where paths join it holds all of them. No place may hold a view of itself.
- Some destinations are visible to a caller: anything reached through a `read` or `inout` parameter, through a view received as a parameter in any mode (however it is then moved or copied), or through a closure capture. Into such a destination a view may be stored only if it is static data or derived from that destination's own current bound, and never one of its own inline storage. So a cursor may advance itself, but a callee cannot plant one argument's view in another.
- A view goes in a `static` only if it is static data, and is never captured by an escaping closure. No view is written to heap storage or through a pointer: that requires the stored type to be `Escapable`, so a container such as `Box[T, A]` that keeps its elements behind a pointer requires `T: Escapable`.

- Any type that holds a `nonescaping` value (§5.8) is itself `nonescaping`.
- A `nonescaping` type may not declare a `deinit`, so shortening its life to its last use is never observable. It may be `linear`, either declared `linear nonescaping` or because it holds both kinds (§5.8). A linear view lives until it is consumed, so its sources are held until then.
- **A live view holds its sources.** While a view is live, no place in its bound can be moved, consumed or assigned. A view taken through a `read` borrow leaves the source readable; one taken through an `inout` borrow gives the view exclusive use of it (§5.3).
- **Clean release of the source:** Once all `nonescaping` views derived from a binding `x` are no longer live (their scope ends or after their last use), `x` is unborrowed and may be mutated or consumed (`sink`).

```vestra
// Library type: a register view tied to a Lease borrow — catches E06 at compile time.
nonescaping struct RegisterView {
    private var base: UInt64
    func readStatus() -> UInt32 { ... }
}

func regs(of lease: read Lease) -> RegisterView { ... }
// The returned RegisterView cannot outlive `lease`.
// Once the RegisterView's scope ends, `lease` can be retired with `retire(lease)`.
```

### 5.5 Linear types (`linear`)

A `struct` or `enum` may be declared `linear`:

- A `linear` value **must be consumed on every non-panicking control-flow path** before its scope ends. Reaching scope exit with a live `linear` binding is a compile error. Every exit counts as a path: `return`, `break`, `continue`, `throw`, and the error path of each `try`.
- **Transitive linearity:** Any type that holds a `linear` value (§5.8) is itself `linear`.
- **There are exactly three ways to consume a linear value:**
  1. **Transfer it:** return it, or pass it to a `sink` parameter. The obligation moves with it.
  2. **Destructure it** with a struct or enum pattern (§6.2): `let Loan(buffer: b, id: _) = loan`. The fields become ordinary bindings. A struct pattern is legal only where every field is visible, so a type with a `private` field can be destructured only in its defining file. That is what makes `retire` the only way to end a `Loan`.
  3. **Prove it empty:** an `Optional[L]` the compiler knows is `nil` is consumed.

  There is **no implicit drop**, in the defining module or anywhere else: a `sink` parameter of a linear type carries the same obligation as a local. The `sink` loop and `sink` scrutinee forms below are transfers.
- **Nothing discards one indirectly.** No construct may take ownership of a linear value without binding, transferring or destructuring it, and no exit may strand one. The list below applies that rule to the cases most easily missed; it is not exhaustive:
  - A linear temporary may only be bound, transferred or destructured. It cannot be passed `read` or `inout`, matched by borrow, erased to `dyn P`, or be the receiver of a non-`sink` method, because nothing would be left to consume it.
  - Assigning over a place that holds a live linear value is an error.
  - `_`, `default` and `..` may not cover a linear field or payload that the pattern takes ownership of.
  - A case pattern written without its payload list covers the whole payload.
  - An `if let` or `while let` over an owned value must bind the whole wrapped value (§5.6).
  - `try?`, and a `catch` without a pattern, require an error type that is `Discardable`.
  - No `try` or other early exit may occur while a linear value is held by an unfinished expression: a temporary, or a binding already moved into a call, tuple, array or initializer that has not yet completed.
- **Aggregates.** A linear array is consumed element by element with a consuming loop, `for x in sink table { ... }`, which moves each element into `x`; the body must consume `x`, and no `break`, `return`, `throw` or `try` may leave such a loop early. A linear struct or tuple is consumed by destructuring it and consuming each linear field.
- **Storage discipline for tables (`Optional[Linear]`):**
  - Reading an `Optional` slot with `if let x = slot` borrows `x` (`read`).
  - Moving out uses `if let x = slot.take()` (leaves `slot` as `nil`, yields owned `x`).
  - Writing `slot = v` or `slot = nil` is accepted only where `slot` is **known to be `nil`** (§5.7).
  - Otherwise use `slot.put(v)`, which **traps** if the slot is occupied, or `slot.replace(v) -> T?`, which returns the displaced value for the caller to consume.
- **Generics.** An abstract type (a type parameter, an associated type or a `some P` result) is assumed to have no property its bounds do not state. Unless known `Discardable` it is treated as linear: it must be moved on every path and may not be left to fall out of scope. Unless known `Escapable` it is treated as `nonescaping`: it may not be stored in a `static` or captured by an escaping closure. Unless known `Copyable` it may not be copied. The markers `Primitive` and `Trivial` imply all three. A bound on any other protocol grants none of them unless that protocol refines a marker that does. So every generic container says in its signature what it can hold.
- **Closures.** A closure may not capture a `linear` value: a closure can run zero or many times. Pass it as a `sink` argument instead.
- **Destruction:** Ordinary affine types with `deinit` are destroyed deterministically in **reverse declaration order at scope exit** (never shortened to last-use), on every exit path. A `deinit` has an empty capability row; it reaches authority only through the value's own fields (§8.3). `panic` is terminal and runs no `deinit`s.

### 5.6 Evaluation order and borrows within one expression

- **Left to right, always.** Operands of a binary operator, arguments of a call, elements of an array or tuple literal, and fields of a struct initializer are evaluated in the order **written** (not field-declaration order). A callee expression is evaluated before its arguments. In an assignment, the sub-expressions of the left side are evaluated first, then the right side, then the store. `&&`, `||` and `??` short-circuit in every context, including `static` and `const` initializers.
- **An argument's access lasts until the call returns.** The `read`, `inout` or `sink` access of each argument begins when that argument is evaluated and ends when the call returns. So `f(x, eat(x))` with `eat` taking `sink` is a compile error: the move overlaps the earlier `read` of `x`. So are `g(&x, x)` and `g(&t, t.count)`; read the field into a local first.
- **Scrutinees.** `match e` and `if let p = e` over a named place **borrow** it (`read`) for the arm, and their bindings are read-only views into it. Changing a place the arm borrows from, while a binding from it is still live, is an exclusivity error under §5.3 rule 4. To take ownership instead, write `match sink x`, or, for an `Optional`, `if let p = sink x` (likewise `while let`), where `p` is a single name that takes the whole wrapped value. Any other pattern over an owned value goes through `match sink x`, which is exhaustive. The bindings own their payloads, and `x` is moved on every path, including the failing path of `if let`, where it was `nil`. A scrutinee that is a temporary (a call result, `.take()`) is always owned.

### 5.7 Initialization state

The compiler tracks, at every point of a function, whether each **place** — a local, a parameter, or a field path of one — is initialised. The analysis follows control flow; it never depends on a run-time value.

- **Using** a place requires it to be initialised on **every** path that reaches the use.
- **Moving** from a place leaves it uninitialised. A `let` or `sink` parameter may be moved from but never assigned.
- **Assigning** a moved `var` initialises it again. A loop body must leave every place that is live at the loop head as it found it, on the back edge and on every `continue`.
- **Assigning over a live value** destroys the old value (running its `deinit`) after the right side has been evaluated. Over a live `linear` value it is an error.
- **Scope exit** destroys whatever is still initialised on the path taken. Where a value with a `deinit` was moved on only some paths, the compiler keeps a hidden flag to destroy it exactly once.
- **Partial moves.** A field may be moved out of a local or a `sink` parameter, and reassigned if the root is a `var`. Until then the whole value cannot be used, and its other fields remain usable. At scope exit the remaining fields are destroyed in reverse declaration order. Nothing may be moved out of: a value whose type has a `deinit`; a `read` parameter; any closure capture; a borrowed pattern binding; a `static`; or an indexed element (use `.take()` or a consuming loop).
- **`inout` parameters are whole at every exit.** Anything moved out of one, the whole value or a field, must be reassigned before every exit, including the error path of each `try`.
- **Known `nil`.** For an `Optional` place, including an array element at a constant index, the compiler also tracks whether it is known to be `nil`. This becomes true when the place is initialised or assigned with `nil` (an array literal does so element by element), after `.take()`, inside `if x == nil`, and after `if x != nil` whose body cannot complete. It holds at a point only if it holds on every path reaching it. It ends at any write, or any `inout` access, that **may overlap** the place (§5.3 rule 4): assigning it anything but `nil`; `put` or `replace`; an assignment or `put` through a dynamic index into the same array; taking `mutSpan()`; an `inout` method on a value holding it; passing such a value `&`; or a closure that borrows it `inout`. A `linear` `Optional` that is known `nil` is consumed.

### 5.8 What a type holds

A type **holds by value** the types of: its struct fields and enum payloads, the wrapped type of `Optional`, both sides of `Result`, the elements of a fixed array or tuple, and the contents of a `RawCell`, at any depth. A closure value likewise holds its captures. `Ptr`, `MutPtr`, `Span`, `MutSpan`, `Str` and `dyn P` refer to a value and do not hold it.

Every property that spreads from a part to a whole spreads along exactly this relation: linearity (§5.5), non-escapability (§5.4), being move-only (§5.2), the visibility `as` demands (§4.2), not being `Sendable` (§7.3, unless an `@asserted` conformance stops it), holding a struct capability (§8.3) and mentioning a brand (§7.4). A type is `Discardable` if it holds nothing linear, and `Escapable` if it holds nothing `nonescaping`.

---

## 6. Structs, enums, protocols, and layout

### 6.1 Structs and member visibility

```vestra
public struct Handle {
    private var id: UInt32
    public const INVALID: UInt32 = 0xFFFF_FFFF

    public func raw() -> UInt32 { self.id }
}
```

- Visibility applies to top-level declarations **and** struct fields/methods:
  - `private` — the defining **file** only. An `extension` in another file does not see `private` members, whoever writes it.
  - `internal` — the defining module (the default).
  - `package` — the defining package.
  - `public` — anywhere.
- **Modules are closed.** The files of a module are exactly those its package manifest lists (§13). A file elsewhere that declares `module kernel.ipc` is a compile error, so no outside file can join a module to reach its `internal` members.
- **Extensions get no extra access.** An `extension` has the access of the file it is written in. It cannot add stored fields or a `deinit`, and it cannot redeclare an existing member.
- A struct gets a synthesized memberwise initializer **only** at the visibility of its least-visible field. A struct with a `private` field cannot be constructed by literal outside its defining file — making capability/handle forgery impossible.
- A struct that stands for authority is declared `unique` (§5.2) so that it cannot be duplicated. `unique` does not prevent forging: that takes a `private` field.
- Structs may declare associated `const` members and `static func` methods. Two members of one type may not share a name; there is no overloading.
- A type may not contain itself by value, directly or through other types. Recursion goes through a pointer or a library `Box`.

### 6.2 Enums (tagged sums and raw-value enums)

```vestra
// Raw-value enum (ABI / hardware constants)
public enum Status: UInt32 {
    case ok        = 0
    case badHandle = 1
    case revoked   = 2
}
// Status.ok.rawValue -> UInt32; Status.from(raw: UInt32) -> Status?

// Algebraic sum enum
public enum Request {
    case capCopy(src: UInt32, dst: UInt32)
    case capClose(slot: UInt32)
}
```

- `match` is exhaustive over enums, `Bool`, `Optional`, and tuples of exhaustive types. A match over an integer or `StrConst` needs a `default`. Missing cases are compile errors, never undefined behaviour.
- Patterns support literals (including negative integers `case -1:`), wildcards `_`, bindings `let x`, or-patterns `case .a | .b:`, guards `where expr`, and nested patterns.
- **Struct patterns** `Point(x: let a, y: _)` destructure a struct whose fields are all visible at that point. Every field must be named or covered by a trailing `..`; a `linear` struct may not use `..`.
- **Bare identifiers.** In a `case` pattern, a bare identifier must name a `const` or a payload-free enum case and is compared with `==`; `let x` binds. In a `let`, `var` or `for` pattern, a bare identifier binds.
- **Or-patterns** must bind the same names at the same types in every alternative. A guard sees its arm's bindings as read-only borrows and cannot move them; ownership passes only when the arm is taken. A guard that fails moves on to the next arm.

### 6.3 Layout attributes

- `@repr(C)` — C-compatible field order and padding.
- `@repr(packed)` — alignment 1, no padding.
- `@repr(align(N))` — minimum alignment `N` (power of two).
- `@repr(union)` — untagged overlay of `Trivial` fields (sized/aligned to max). Reading a field requires `RawMemory`.
- `@bits(N)` on fields of a `@repr(packed)` struct for fixed bit-width register layouts.
- Absent a `@repr` attribute, the compiler may reorder fields to minimize padding.
- `Type.of(T).size` and `.alignment` are defined for **every** type, including enums, optionals and types from other modules, and always reflect these attributes.

---

## 7. Functions, generics, protocols, and closures

### 7.1 Functions and labels

Parameters carry argument labels by default; `_` omits the external label (`func copyBytes(_ src: Span[UInt8], to dst: MutSpan[UInt8])`). Omitting `-> T` means returning `Unit`.

- **Results are not silently dropped.** Discarding a non-`Unit` result is a compile error; write `_ = f()` or mark the function `@discardable`. A `Result` or a `linear` value can never be discarded this way.
- A function returning a value must end in a value or be unable to complete normally. A `-> Never` body must not complete normally.

### 7.2 Generics

Generics are always **monomorphized** (no specialization, no SFINAE, no HKT, no GATs). Generic parameters may be types (`[T: Ord]`), compile-time constants (`[const N: Int]`), or capability rows (`[using C]`, §8.2). A protocol may itself take type parameters (`protocol Store[T]`), which is how a table is written once over both span-backed and array-backed storage.

### 7.3 Protocols: `[T: P]`, `some P`, and `dyn P`

Vestra 2 keeps all three protocol uses, each with one clear cost model:

- **`[T: P]`** — generic bound, monomorphized, statically dispatched, zero cost.
- **`some P`** — opaque concrete type (return-position static polymorphism, no witness table). The caller knows only what is written, so it treats a `some P` result like an unconstrained type parameter: linear, and `nonescaping` with the bound §5.4 gives. Write `some P & Discardable & Escapable` for an ordinary owned value; the concrete type must satisfy every bound written.
- **`dyn P`** — explicit existential **view** (two words: the address of a value + a witness table). The *only* dynamic dispatch in the language besides protocol capabilities (§8.1). Nothing moves into a `dyn P` and nothing is allocated: it borrows a value that stays where it is, and is `nonescaping`, bounded by that value. It is formed wherever `dyn P` is expected and a conforming value is given. A `dyn P` binding is a read view and copies implicitly; the one mutable form is an argument, `f(&x)` to an `inout dyn P` parameter, through which `inout` methods may be called. `sink` methods cannot be called through `dyn`. Owned collections of mixed types are written as an `enum`.

Protocols may declare associated types (`type Element`), pinned by name in brackets (`some Iterator[Element = UInt8]`), and conformances bind them (`extension MyIter: Iterator { type Element = UInt8; ... }`).

**Conformance rules** (these close the "second definition under a trusted name" bypass, A8):

- A conformance is declared in the package owning either the type or the protocol. A foreign conformance requires `@retroactive`, and is rejected if either the type or the protocol is marked `@sealed`.
- `@sealed protocol P` accepts conformances only from its own package. `@sealed struct T` accepts extensions only from its own package.
- There is at most one conformance of a type to a protocol in a program. A second one is a link error, never a silent choice.
- A protocol may carry a `comptime` requirement (§10). It is evaluated for **every** conformance, hand-written or derived, so a conformance cannot skip the check.

**Marker protocols** are compiler-known and **cannot be conformed to by hand**; the compiler derives them from a type's structure:

| Marker | Holds when |
|---|---|
| `Primitive` | the type is an integer, float or `Bool` |
| `Trivial` | §5.2 |
| `Copyable` | not move-only (§5.2) |
| `Discardable` | holds nothing `linear` (§5.8) |
| `Escapable` | holds nothing `nonescaping` (§5.8) |
| `Sendable` | every field is `Sendable`. Primitives, `Atomic[T]`, `StrConst`, `Ptr`/`MutPtr` (an address; using it needs `RawMemory` or `Mmio`) and function pointers are. `Span[T]`/`MutSpan[T]` are when `T` is. **`RawCell[T]` is not.** |

`Sendable` means a value may be moved to, or read from, another thread or core. It is the property a library `spawn`, channel or per-core hand-off demands of what crosses (`func spawn[T: Sendable & Escapable](_ value: sink T, ...)`).

- **`Sendable` is the one marker that may be asserted.** A type that holds a `RawCell` and guards it (a `Mutex`, an `Arc`) declares `@asserted extension Mutex: Sendable {}` in its defining package. The assertion is listed by `vestra audit --unsafe`, requires a `// Safety:` comment, and is a compile error in a module that forbids `RawMemory`.
- A closure value is `Sendable` when every capture is. A function-typed or `dyn` parameter demands it in its type: `@sendable (T) -> U`, `dyn P & Sendable`.

### 7.4 Closures and generative branding

Closures are written `{ params => body }`. How a closure captures is decided by the type it is checked against, never by an annotation in the closure:

- **An escaping closure captures by value** (copying implicitly copyable captures, moving the rest). It may outlive its scope, so it holds nothing borrowed. A closure bound to a `let`, stored, or returned is escaping.
- **A closure passed directly to a `nonescaping` parameter captures by borrow.** A captured place the body only reads is borrowed `read`; one it assigns to, passes `&` or calls an `inout` method on is borrowed `inout`. The borrows last exactly as long as the call the closure is passed to, and obey the Law of Exclusivity (§5.3) like any other argument: `forEach(xs.span(), { x => sum += x })` is legal, while `apply(&sum, { x => sum += x })` is an error because `sum` is accessed `inout` twice in one call. Nothing can be moved out of a capture, borrowed or owned, because a closure may run more than once.
- **`nonescaping` closure parameters** may also receive and capture `nonescaping` views, because the callee cannot store or return the closure.
- A closure's capability row is the row of the function type it is checked against (§8.2), never the row of the place it is written.
- **Generative branding (rank-2 `nonescaping` closures):** A `nonescaping` closure parameter may introduce a universally-quantified phantom type parameter `[Brand]`:

```vestra
public func withDevice(
    _ raw: RawDevice,
    _ body: nonescaping [Brand](Device[Brand]) -> Unit
) {
    // Compiler mints a fresh, unnameable opaque type for Brand per call.
    body(Device.internalNew(raw))
}

withDevice(raw, { [Brand] dev =>
    let q = dev.makeQueue()      // Queue[Brand]
    dev.submit(q)
})
```

Inside `body`, `Device[Brand]` and any `Queue[Brand]` created from it share the same `Brand`. A queue from a second `withDevice` call has a distinct `Brand2` and **cannot** be passed to the first device (catching runtime-discovered instance mix-ups like E17 at compile time, with zero runtime cost and zero lifetime annotations). A value whose type mentions `Brand`, or that holds one (§5.8), cannot leave `body`: it cannot be returned, stored in a `dyn P`, or written to a place declared outside the closure.

---

## 8. Capabilities — the `using` row

Every authority a function consumes — allocators, loggers, hardware access, FFI — flows through one compile-time mechanism: the **`using` row**.

```vestra
func parse(_ input: Span[UInt8]) using Alloc throws(ParseError) -> Ast { ... }

with Alloc = myArena {
    let ast = try parse(bytes)
}
```

### 8.1 What a capability is

A capability is an ordinary **type** named in a row. There are three kinds:

| Kind | Example | Bound by | Passed as |
|---|---|---|---|
| **Built-in marker** | `RawMemory`, `Mmio`, `Asm`, `Extern` | `with RawMemory { ... }`, anywhere the module does not `forbid` it | nothing (erased) |
| **Struct capability** | `unique struct Sleep { private let token: Unit }`, `unique struct ThreadCtx` | `with Sleep = value { ... }` | a `read` hidden parameter; erased when zero-sized |
| **Protocol capability** | `protocol Alloc`, `protocol Log` | `with Alloc = value { ... }`, any value conforming to the protocol | a hidden `dyn P` pair: calls through it are indirect |

- **Authority is possession of a value.** `with Cap = v` type-checks `v` against `Cap`. Who may discharge a struct or protocol capability is therefore whoever can obtain a value of it, which the type's visibility controls (§6.1): a `Sleep` with a `private` field can be minted only by its defining file.
- Inside a body with `using Cap`, the capability is in scope as a value named by its type (`Log.info(...)`, `Alloc.allocate(...)`).
- A `using` capability the body never uses is a warning.

### 8.2 Rows on functions, closures and generics

- `using Cap1, Cap2` declares required capabilities in the signature. A call is legal only where every capability in the callee's row is in scope.
- `with` binds lexically. A nested `with` of the same capability shadows the outer one for its block. `with Cap = place` borrows the place (`read`) for the block and never moves it; `with Cap = expression` over a temporary owns it for the block, so the temporary may not be `linear`.
- **Row polymorphism:** Higher-order functions abstract over unknown capability sets with a row parameter, declared `using C` in the generic list:
  `func forEach[T, using C](_ xs: Span[T], _ f: nonescaping (T) using C -> Unit) using C`
- **`@interrupt` functions** (§12.3) have an empty row, and their bodies may discharge only `RawMemory`, `Mmio` and `Asm`. No struct or protocol capability can be bound inside one. This restricts the handler's own body: a function it calls may bind any capability whose value that function can obtain. So nothing reachable from a handler can require a capability that such a function cannot mint (one with a `private` field and no public source, §6.1). For a capability anyone can implement, such as a protocol, it gives no such guarantee.

### 8.3 Stored authority

A value may hold a capability value in a field — a `Box[T, A]` holds the allocator that will free it. Using such a value needs no row, because the authority arrived as an argument, visibly, in a type. Two rules keep this honest:

- A library type that holds an allocator names it in its type (`Box[T, A: Alloc]`, `Vec[T, A: Alloc]`), so local-reasoning question 1 is answered by the types on the line.
- A `static` or `const` may not hold, **at any depth** (§5.8), a value of a **struct capability**: a struct type named in a `using` row anywhere in the program. Token authority cannot be parked where every function can reach it, in a wrapper or otherwise. A value that implements a **protocol capability** may be stored, so a global container may hold its allocator; what protects such a capability is who can obtain the value, not this rule.

### 8.4 Capability bans (`forbid`)

A package manifest or module header may declare `forbid RawMemory, Mmio, Asm, Extern` (or any other capability type). In a module that forbids `Cap`, each of these is a compile error:

1. a `with` discharge of `Cap` (and, for `RawMemory`, an `@asserted` `Sendable` conformance, §7.3);
2. `Cap` in the `using` row of any function, closure or function type the module declares;
3. instantiating a row parameter with a row that contains `Cap`;
4. for `Extern`: declaring an `@extern` item or using any linkage attribute (§12.3);
5. for `Asm`: declaring a `@naked` function.

So a forbidden module can neither exercise the capability nor be handed it by a caller. This gives granular, macro-proof `#![forbid(unsafe_code)]` enforcement. Generic code and `derive` defaults that another package wrote are checked in **that** package: their discharges are that package's, and that package is trusted code.

---

## 9. Errors and optionals

- **Typed errors only:** `throws(E)` is sugar for returning `Result[T, E]`. There is no untyped `throws` and no implicit error widening (convert explicitly with `.mapError(...)`). Methods may throw like any function.
- `try expr` propagates the error (early return); `try? expr` converts to `T?`; `try! expr` panics on error. `try` and its variants cover the **whole expression to their right**: `try! f().field` is the field of the unwrapped value.
- `do { ... } catch e { ... }` handles errors inline (as statement or expression). Every `try` inside one `do` must have the same error type `E`. `throw` is legal anywhere in a `throws(E)` function, including inside a `match` arm and inside a `catch` handler, and always returns the error.
- **Optionals:** `T?` (`Optional[T]`) is the only form of absence. A `T` converts to `T?` where `T?` is expected. There are no implicit numeric or user-defined conversions; the other implicit adjustments are a literal adopting its context type, forming a `dyn P` view, and reading a `MutSpan` as a `Span`. Supports `??` (short-circuiting), `?.`, `if let`, `while let`, postfix `!`, `.take()`, `.put(...)` and `.replace(...)`.
- **Niche optimization:** `Ptr[T]?` and `MutPtr[T]?` are guaranteed one machine word (null = `.none`), ABI-compatible with C `T*`.
- **`panic`:** Terminal, no unwinding, no `deinit`s. Freestanding targets bind exactly one `@panic_handler` function at link time; zero or two is a link error. The handler receives the file and line, and must be `@nopanic` (§9.1) so that a panic cannot recurse.

### 9.1 Traps

A trap is a `panic` the language raises. This is the complete list:

| Trap | Profiles |
|---|---|
| Integer overflow of `+ - *`, unary `-`, `MIN / -1` | all |
| Shift amount out of range | all |
| Division or remainder by zero | all |
| `x.to[T]()` out of range | all |
| Array or span index out of bounds | all |
| `split(at: i)` with `i` outside `0...count`; `chunks(n)` with `n <= 0` | all |
| Postfix `!` on `nil`; `try!` on an error | all |
| `slot.put(v)` on an occupied slot | all |
| `Atomic` ordering held in a variable that the operation cannot carry | all |

Nothing else in safe code traps, and no trap depends on the build profile.

**`@nopanic`.** A function marked `@nopanic` is checked to be unable to trap or panic. Its body may not contain any operation in the table above, a call to `panic`, or a call to a function that is not itself `@nopanic`. In practice it uses `&+`/`&-`/`&*`, the checked operations, `if let`, `??` and `span.get(i) -> T?` in place of their trapping forms. An indirect call is allowed only through a function type written `@nopanic (T) -> U` or a protocol requirement marked `@nopanic`. The attribute is part of the signature: it is required on the `@panic_handler` (§9), and optional everywhere else, including `@interrupt` handlers.

---

## 10. Compile-time execution and reflection

Vestra 2 has **no macro system**. Compile-time programming has two layers:

1. **Pure `comptime` evaluation:** `const` declarations, `comptime { ... }` blocks, `comptime func`, and `comptime { assert(...) }` run in a deterministic, sandboxed compiler interpreter with no I/O, no clock, and no unsafe capabilities.
   - It computes with the **target's** semantics (pointer width, integer widths, IEEE-754 floats evaluated in software), so a result never depends on the host.
   - It has a step budget (manifest option, default 1,000,000 steps per top-level evaluation). Exceeding it is a compile error naming the evaluation.
   - A `comptime func` has an empty capability row and may call only other `comptime func`s. Anything that cannot be evaluated is a compile error, never a warning. Unless its signature involves `Type` or `Field`, ordinary code may also call it at run time.
   - **An assertion always runs.** A `comptime { assert(...) }` at module scope runs once. One in a generic body, or over a `const` generic, runs for **every instantiation**, whether or not its value is used and at every optimization level.
2. **Read-only reflection and `derive`:** At compile time, `Type.of(T)` yields a `Type` value (shape below). Protocols may provide a `comptime` reflective default implementation adopted via `derive(Eq, Hash, Clone, Ord) for T`.
   - Fixed arrays `[N]T` and tuples support `derive(Eq, Hash, Clone)` natively, so array-backed kernel state can be cloned and hashed in host state-space checkers. A table over `MutSpan` fields is move-only and cannot be cloned; a table meant for both homes is written over a `Store[T]` protocol parameter (§7.2), instantiated with spans in the kernel and arrays on the host.
   - A derived conformance is visible wherever the type and protocol are, across modules.
   - **`derive` gets no access its author lacks.** `derive(P) for T` is legal only where every field of `T` is visible at the `derive` declaration and every field and payload type conforms to `P`. So a type with a `private` field can be derived only in its defining file, and a driver cannot derive `Clone` for a model's handle. `derive(Clone)` for a `unique` or `linear` type is rejected everywhere.
   - A `comptime` field walk over `T` (or the standard `PureData` / `WireSafe` protocol, whose check is a `comptime` requirement, §7.3) statically rejects pointers or views at any nesting depth in cross-domain messages (catching E14).

**The shape of `Type`.** `Type` and `Field` values exist only at compile time. Every type has exactly one `kind`, from a closed enum, so a walk that accepts a list of kinds rejects everything else:

| `kind` | Types | Also exposes |
|---|---|---|
| `.primitive` | integers, floats, `Bool`, `Unit`, `Never` | |
| `.record` | structs, including `nonescaping`, `linear` and `@repr(union)` | `.fields` |
| `.sum` | enums and `Result` | `.cases`, each with `.name` and `.fields` |
| `.tuple` | tuples | `.fields` |
| `.array` | `[N]T` | `.element`, `.count` |
| `.optional` | `T?` | `.element` |
| `.pointer` | `Ptr`, `MutPtr` | `.element` |
| `.view` | `Span`, `MutSpan`, `Str`, `StrConst` | `.element` |
| `.cell` | `RawCell` | `.element` |
| `.atomic` | `Atomic` | `.element` |
| `.function` | function types | |
| `.existential` | `dyn P` | |

Every type also has `.name`, `.size`, `.alignment` and `.kind`. `.fields` and `.cases` are compile-time arrays; each `Field` has `.name`, `.type`, `.offset` and `.size`.

- **Shape is public; values are not.** Reflection lists **every** field, `private` ones included, so a check cannot be evaded by hiding a field. It gives names, types and layout only.
- Reading a field of a value reflectively (`self[f]`), and building a value field by field (`Self.make({ f => ... })`, called once per field in declaration order), are legal only inside a reflective default adopted by `derive`, where the `derive` site's visibility rule has already been applied. These two operations are defined for records; reflective defaults over sum types are not.
- **`assert(condition, message)`** is a compile-time operation. A failed assertion is a compile error carrying the message and naming the instantiation.

### Conditional compilation (`cfg` and `@when`)

- `cfg` is a `comptime` constant exposing `.arch`, `.os`, `.endian`, `.pointerBits`, `.profile`, plus manifest-declared `cfg.has("feature")` and `cfg.option("key")`.
- `@when(predicate)` gates declarations; `comptime if` / `comptime match` branch statements/expressions.
- **Every branch is parsed, name-resolved and type-checked — against its own configuration.** An inactive branch sees the declarations its own predicate selects, not the active build's. Only the active branch is lowered. Two things are deferred to the build that activates a branch: the text of `asm` templates, and layout-dependent `comptime` assertions. A reference to a declaration that a branch's configuration lacks is an error naming that configuration.

---

## 11. Fixed arrays and portable SIMD (`[N]T`)

`[N]T` is both the fixed-size array and the portable SIMD vector type:

- Array literals `[a, b, c]` and repeat literals `[val; N]` (`val` must be implicitly copyable or `const`).
- Bounds-checked indexing `a[i]` (traps on out-of-bounds).
- **Integer lanes never trap.** On integer `[N]T`, lane-wise arithmetic is written with the wrapping operators `&+ &- &*`; plain `+ - *` on an integer vector is a compile error naming them, so a vector line cannot hide a wrap or a per-lane check. Lane-wise `/` and `%` trap if any divisor lane is zero, and shift amounts are per-lane modulo the width. Float lanes use `+ - * /`.
- For numeric `T`, `[N]T` supports portable lane-wise arithmetic/logic (`+ - * / % & | ^ << >>` and the wrapping forms, as above), comparisons yielding `[N]Bool`, branch-free `select(mask, t, f)`, reductions (`.sum()`, `.min()`, `.max()`), and compile-time `shuffle`. Target-specific exotic instructions live in `@when`-gated library functions using `asm`.

---

## 12. Systems programming, atomics, and FFI

### 12.1 The four unsafe capabilities

| Capability | Gates |
|---|---|
| `RawMemory` | `Ptr`/`MutPtr` dereference, `Ptr.fromAddress`, `Span.raw`/`MutSpan.raw`, unchecked indexing, reading a `@repr(union)` field |
| `Mmio` | Volatile load/store intrinsics (`volatileLoad`, `volatileStore`) |
| `Asm` | Inline `asm` blocks, `@naked` functions |
| `Extern` | Calling `@extern` foreign functions; declaring `@extern` items and linkage attributes (§8.4) |

Every `with` discharge of an unsafe capability is audit-visible (`vestra audit --unsafe`) and requires a `// Safety:` comment.

**Raw pointers.** `Ptr[T]` and `MutPtr[T]` are non-null addresses. There is no dereference operator: storage behind a pointer is reached through a raw view, or through four whole-value operations. All of them require `RawMemory`.

| Operation | Effect |
|---|---|
| `Span.raw(p, count: n)` | a `Span[T]` over `n` values at `p` (`Ptr` or `MutPtr`) |
| `MutSpan.raw(p, count: n)` | a `MutSpan[T]` over `n` values at a `MutPtr` |
| `p.load() -> T` | copies the value out; `T: Copyable` |
| `p.store(v)` | assigns over the value at a `MutPtr`, destroying the old one; `T: Discardable` |
| `p.initialize(v)` | writes `v` (`sink`) to a `MutPtr` location that holds no value; destroys nothing |
| `p.take() -> T` | moves the value out of a `MutPtr` location, which then holds no value |

A single object is the element `[0]` of a one-element raw view, which can be borrowed `read` or `inout` like any element. The view's bound is given in §5.4, so it cannot outlive the discharge except as that section allows. Every `T` stored through a pointer is `Escapable`. A `linear` value goes in with `initialize` and comes out with `take`; the compiler does not track what raw storage holds, so consuming it is the author's contract. A pointer of another type is made from an address: `MutPtr[U].fromAddress(p.address + offset)`. Its caller owes a **non-zero** address at that call, since a zero pointer stored in a `Ptr[T]?` would read as `nil`; passing zero is undefined behaviour.

The author of a `RawMemory` **or `Mmio`** discharge owes all of the following, at every access through a pointer, raw view or volatile intrinsic. Breaking any of them is undefined behaviour. `Mmio` is therefore no safer than `RawMemory`: a module that forbids only one of them has no memory-safety guarantee.

1. **Valid:** every byte accessed is mapped, live storage of one allocation, `static` or hardware region. A pointer into a `RawCell`, or made from a view's address, is dead once the owner is moved or destroyed.
2. **Aligned** to the alignment of `T`.
3. **Initialized:** a read, `load` or `take`, including a read through a raw view, finds a valid value of `T` there. A raw view may cover storage that holds none, such as a `@noinit` static, if each element is written before it is read. Assigning an element destroys the old one, so a type with a `deinit` is first written with `initialize`.
4. **Not stolen:** nothing writes storage that safe code holds immutable or borrowed `read`, or touches storage that safe code holds borrowed `inout`. While a `MutSpan.raw` or a writing operation has access, nothing else accesses the same storage; while a `Span.raw` has it, nothing writes it. Atomic operations on an `Atomic` are exempt from this whole obligation, and writes to the contents of a `RawCell` (§12.4) from its first sentence. Accesses from other cores or devices are atomic, volatile, or ordered by synchronization.

**Layout, and atomics over existing memory.** `RawCell[T]` has the size, alignment and layout of `T`. `Atomic[T]` has the size and bit layout of `T` and an alignment **equal to its size**, which on some targets is stricter than `T`'s. So an existing word is viewed atomically by making a `Ptr[Atomic[T]]` from its address and taking a one-element `Span.raw`; atomic operations work through a `read` borrow. For as long as any agent uses that view, every access to those bytes is atomic and of the same size, apart from accesses ordered wholly before or after all of them.

### 12.2 Atomics and volatile intrinsics

- `Atomic[T]` is compiler-known for target-supported lock-free primitives (`UInt8`..`UInt64`, `Int8`..`Int64`, `UInt`, `Int`, `Bool`, `Ptr[U]`, `MutPtr[U]`, plus `UInt128` on targets with native 128-bit atomics — compile/link error if unsupported, never a silent lock).
- `enum MemoryOrder { case relaxed, acquire, release, acqRel, seqCst }`. Default is `.seqCst`. Invalid operation/ordering pairs (e.g. `load(.release)`, `store(.acquire)`, `failure > success` in CAS) are compile errors when the ordering is a literal, and trap when it is held in a variable (§9.1).
- `compilerFence` emits no instruction. The compiler moves no memory access of any kind across it. It orders nothing for other cores or devices.
- Operations: `load`, `store`, `exchange`, `fetchAdd`/`Sub`/`And`/`Or`/`Xor`, `compareExchange`, `compareExchangeWeak`, plus `compilerFence(order)`.
- Calling mutating methods on a `static x: Atomic[T]` does not require `var` (interior atomic mutability is what `Atomic` is for).
- **Volatile intrinsics:** `volatileLoad[T: Primitive](_ p: Ptr[T]) using Mmio -> T` and `volatileStore[T: Primitive](_ p: MutPtr[T], _ v: T) using Mmio`. Single access of exact width `sizeof(T)`. `T` is an integer or float type whose width the target can access in one instruction; any other width is a compile error, and so is `Bool`, since memory may hold neither value. Typed `MmioView[T]`, `MmioRegion[T]`, and endian-swapping wrappers are ordinary library types built on these two intrinsics.
- **Ordering of volatile accesses.** The compiler never removes, invents, duplicates, merges or splits one, and performs them in program order relative to each other and to `volatile` `asm` blocks. That is all. It **may** move ordinary and atomic accesses across them, and the processor may reorder any of them as the memory type allows. Code that fills a buffer and then rings a doorbell needs a barrier between the two: an `asm` block holding the target's instruction (§12.3), normally wrapped by a HAL library. Atomic orderings do not order device accesses.

### 12.3 Bare-metal layout, linkage, and inline assembly

- **Uninitialized statics:** `@noinit @section(".bss.tables") static buf: [4096]UInt8`. Element type must be `Trivial`. Not readable as a plain variable; obtain its address with `addr(buf)` and mint a `MutSpan.raw` under `RawMemory`.
- **Storage for a non-`Trivial` value** (a kernel object that holds linear handles) is sized by reflection, never by hand:
  `@noinit @repr(align(Type.of(Kernel).alignment)) static store: [Type.of(Kernel).size]UInt8`
- **Address-of-symbol:** `addr(decl)` yields `Ptr[T]` (or `MutPtr[T]` for `@noinit`) for a `static` or `func`, and `addr(table[i])` yields the address of one element of a `static` array (bounds-checked; a constant index is checked at compile time). It never applies to a local. Needs no capability; dereferencing requires `RawMemory`. Unambiguous with `&x` (`inout`).
- **Pointers to integers:** `p.address -> UInt` on a `Ptr`, `MutPtr` or function pointer, and `s.baseAddress -> UInt` on a `Span`, `MutSpan` or `Str`, need no capability. They are how an address reaches a page-table descriptor, `VBAR`, or a `(ptr, len)` syscall. The way back, `Ptr.fromAddress`, requires `RawMemory`.
- **Linkage attributes:** `@section("name")`, `@symbol("name")`, `@weak`, `@visibility(.default | .hidden | .protected)`, `@naked`, `@inline(.always | .never | .hint)`, `@panic_handler`. All but `@inline` change what a symbol is or where it lives, so they are rejected in a module that forbids `Extern` (§8.4), and `vestra audit --linkage` lists every use. A `@symbol` definition is Tier V unless it also carries `@extern("C")`.
- **Inline assembly:** `asm(volatile: true, in: [...], out: [...], inout: [...], clobbers: [...]) { "..." }` gated on `Asm`. Each operand is `name: value`, used in the template as `{name}`, or `"x0": value`, which pins a register. Undeclared register writes are compile errors on known targets.
  - **Memory.** The compiler assumes an `asm` block may read and write any memory whose address can be known outside it: statics, anything reached through a pointer, and anything whose address has been taken. It moves no access to such memory across the block. This is what makes a library barrier correct.
  - **`volatile`.** With `volatile: true`, the default, the block executes each time control reaches it and keeps program order with other volatile blocks and volatile accesses. `volatile: false` is the author's promise that the block writes no memory and has no effect beyond its outputs; it may then be removed when no output is used, or shared between identical uses. A block with no outputs must be volatile.
  - What the instructions themselves order or complete is defined by the target architecture, not by this specification.
- **Interrupt handlers:** `@interrupt func handler(_ frame: inout TrapFrame)` — emits target prologue/epilogue (or marks a vector-table entry), returns `Unit`, cannot `throw`, and has an empty capability row (§8.2).
- **FFI:** `@extern("C")` uses the platform C ABI (by-value scalars, C linkage, `Ptr[T]?` matching `T*`). Calling a foreign `@extern` function requires `Extern`.

### 12.4 Interior storage (`RawCell[T]`)

`RawCell[T]` is the one compiler-known way to mutate storage reached through `read`. It is what lets `Mutex[T]`, `PerCpu[T]`, `Arc[T]` and lock-protected `static` tables be ordinary library code.

- `RawCell(value)` wraps a value. It has two operations: `cell.ptr() -> MutPtr[T]`, which needs no capability (dereferencing the pointer needs `RawMemory`), and `sink cell.unwrap() -> T`, which gives the value back.
- A `RawCell[T]` holds its `T` (§5.8): it is `linear` or `nonescaping` when `T` is, and then a linear cell is consumed by `unwrap`. Destroying a cell destroys its contents.
- The compiler assumes nothing about a `RawCell`'s contents across calls: it is exempt from the `read` immutability rule and from the Law of Exclusivity (§5.3).
- A `RawCell` is move-only and never `Trivial`. A `static` may hold one.
- Safe code cannot observe it: every access is inside a `with RawMemory` or `with Mmio` block, which is audited. A library that wraps one (a `Mutex`) owns the proof that its accesses are exclusive.

### 12.5 Kernel idioms (non-normative)

Three checks that were language features in Vestra 1 are library patterns here. None needs anything beyond the rules above.

- **Boot-only code (was `@kernel_init`).** Declare `unique struct BootPhase { private let token: Unit }` in the boot file. Early-boot functions say `using BootPhase`. The boot entry is the only place that can mint the value, and it binds it for one block: `with BootPhase = BootPhase(token: ()) { earlyInit() }`. No `static` may hold a capability value (§8.3), so once that block ends nothing in the program can call a `using BootPhase` function again. The rule is one-way by construction.
- **Barriers after system-register writes (was `@no_auto_barrier` and the barrier audit).** The register table belongs to the `Sysreg` library or the machine-description generator, which emits each write with the barrier its table demands and offers an explicitly named unbarriered form. `vestra audit --asm` lists every `asm` block, so each hand-placed barrier remains reviewable.
- **Vector tables (was compiler-emitted).** A table of handler addresses is `@section(".vectors") static table: [16]Ptr[...] = [addr(syncHandler), ...]` over `@interrupt` functions. An architecture whose table holds code rather than addresses (aarch64) uses one `@naked` stub in the HAL that branches to those handlers.

---

## 13. Modules, packages, ABI, and tooling

- **Modules & packages:** A module (`module kernel.ipc`) is the namespace and compilation unit. A package manifest lists each module's files (§6.1) and defines dependencies, `cfg` features/options, panic behaviour (`abort`/`hang`/`reset`), the `comptime` step budget, and capability bans (`forbid RawMemory, Asm, Mmio, Extern`). Declarations in a module may appear in any order.
- **ABI:** **Tier C** for `@extern("C")` and `@repr(C)` items. **Tier V** for native Vestra items:
  - marker capabilities and zero-sized struct capabilities are erased; other capabilities pass as hidden parameters (§8.1);
  - `throws(E)` returns `Result[T, E]`;
  - `inout` passes by pointer; `read` passes by value a parameter whose declared type is `Primitive`, a pointer, `StrConst`, `Span`, `MutSpan`, `Str` or `dyn P`, and any other implicitly copyable value of at most two machine words by value unless the function's result or error type may be `nonescaping` (a returned view must not point at the callee's copy, §5.4); everything else passes by pointer, with compile-time-only lifetimes.

  So a typestate or capability layer over raw register access adds no instructions.
- **Tooling (`vestra`):** `build`, `check`, `test`, `fmt`, `audit`. `audit --capabilities` lists each function's row; `--unsafe` lists every discharge with its `// Safety:` comment; `--asm` lists every `asm` block with its template, so system-register writes stay reviewable now that `Sysreg` is a library; `--linkage` lists every linkage attribute.

---

## 14. Grammar

```ebnf
(* Lexical *)
LETTER      ::= 'a'..'z' | 'A'..'Z'
DIGIT       ::= '0'..'9'
HEX         ::= DIGIT | 'a'..'f' | 'A'..'F'
OCT         ::= '0'..'7'
BIN         ::= '0' | '1'
EXP         ::= ('e' | 'E') ('+' | '-')? DIGIT+
CHAR        ::= (* any UTF-8 scalar except '"', '\' and newline *)
BYTE        ::= (* any printable ASCII byte except '"', "'" and '\' *)
NEWLINE     ::= (* a line end that separates, per §3 *)
sep         ::= NEWLINE | ';'
IDENT       ::= (LETTER | '_') (LETTER | DIGIT | '_')*
INT         ::= DIGIT (DIGIT | '_')*
              | '0x' HEX (HEX|'_')* | '0o' OCT (OCT|'_')* | '0b' BIN (BIN|'_')*
FLOAT       ::= DIGIT (DIGIT|'_')* '.' DIGIT (DIGIT|'_')* EXP?
              | DIGIT (DIGIT|'_')* EXP
ESCAPE      ::= '\' ('n' | 'r' | 't' | '0' | '\' | '"' | "'" | 'x' HEX HEX | 'u{' HEX+ '}')
STRING      ::= '"'  ( CHAR | ESCAPE )* '"'
BYTESTRING  ::= 'b"' ( BYTE | ESCAPE )* '"'
BYTECHAR    ::= "b'" ( BYTE | ESCAPE ) "'"
COMMENT     ::= '//' (* any scalars up to the line end *)
              | '/*' (* any scalars, with nested comments *) '*/'
              (* trivia: removed before parsing; a line end after or inside one still counts *)

(* Keywords (53) *)
(* module import forbid func struct enum protocol extension deinit
   let var const static return if else match case default
   for in while break continue do catch throw throws with using where
   comptime copy inout sink nonescaping some dyn linear unique
   try as derive true false nil self Self addr
   private internal package public *)
(* Contextual, reserved only where the grammar names them: read type asm volatile out clobbers *)

(* Compilation unit *)
file        ::= sep* module sep+ (forbid-decl sep+)* (import sep+)*
                (declaration (sep+ declaration)*)? sep*
module      ::= 'module' dotted
forbid-decl ::= 'forbid' type (',' type)*
import      ::= 'import' dotted
dotted      ::= IDENT ('.' IDENT)*

declaration ::= attribute* visibility? ( func | struct | enum | protocol
                                       | extension | const | static | derive )
              | 'comptime' block                      (* module-scope assertion *)
attribute   ::= '@' IDENT ('(' args? ')')?
type-attr   ::= '@' IDENT                    (* sendable, nopanic: no arguments *)
visibility  ::= 'private' | 'internal' | 'package' | 'public'

func        ::= 'comptime'? 'static'? recv-mode? 'func' IDENT generics? params
                effects? ('->' type)? where? block?
recv-mode   ::= 'inout' | 'sink'
generics    ::= '[' gparam (',' gparam)* ']'
gparam      ::= IDENT (':' bound)?          (* type parameter *)
              | 'const' IDENT ':' type      (* constant parameter *)
              | 'using' IDENT               (* capability-row parameter *)
gargs       ::= '[' garg (',' garg)* ']'
garg        ::= type | const-expr | IDENT '=' type   (* type or constant: decided by name resolution *)
const-expr  ::= expr                         (* must be comptime-evaluable, §10 *)
params      ::= '(' (param (',' param)*)? ')'
param       ::= (IDENT | '_')? IDENT ':' pmode? type ('=' expr)?
pmode       ::= 'read' | 'inout' | 'sink'
effects     ::= ('using' type (',' type)*)? ('throws' '(' type ')')?
where       ::= 'where' expr

struct      ::= ('linear' | 'unique')? 'nonescaping'? 'struct' IDENT generics? where?
                '{' sep* (s-member (sep+ s-member)*)? sep* '}'
s-member    ::= attribute* visibility? ( ('var' | 'let') IDENT ':' type
                                       | const
                                       | 'deinit' block
                                       | func )
enum        ::= 'linear'? 'nonescaping'? 'enum' IDENT generics? (':' type)?
                '{' sep* (e-member (sep+ e-member)*)? sep* '}'
e-member    ::= 'case' variant (',' variant)*
              | attribute* visibility? (const | func)
variant     ::= IDENT ('(' (payload (',' payload)*)? ')' | '=' const-expr)?
payload     ::= (IDENT ':')? type

protocol    ::= 'protocol' IDENT generics? (':' type (',' type)*)?
                '{' sep* (p-member (sep+ p-member)*)? sep* '}'
p-member    ::= 'type' IDENT (':' bound)?
              | attribute* 'static'? recv-mode? 'func' IDENT generics? params effects? ('->' type)?
              | 'comptime' func                       (* reflective default *)
              | 'comptime' block                      (* conformance requirement *)
extension   ::= attribute* 'extension' type (':' type (',' type)*)? where?
                '{' sep* (ext-member (sep+ ext-member)*)? sep* '}'
                                                      (* attribute: @asserted, for Sendable only *)
ext-member  ::= 'type' IDENT '=' type
              | attribute* visibility? (const | func)

const       ::= 'const'  IDENT (':' type)? '=' expr
static      ::= 'static' IDENT ':' type ('=' expr)?       (* '=' omitted only with @noinit *)
derive      ::= 'derive' '(' type (',' type)* ')' 'for' type

(* Types *)
type        ::= dotted gargs? | 'Self'
              | '[' const-expr ']' type
              | type '?'
              | type-attr* ('nonescaping' brands?)?
                '(' (fn-param (',' fn-param)*)? ')' effects? '->' type
                                  (* '[' directly after 'nonescaping' opens a brand list *)
              | '(' type ')'                          (* grouping *)
              | '(' type (',' type)+ ')'
              | 'some' bound | 'dyn' bound
brands      ::= '[' IDENT (',' IDENT)* ']'
fn-param    ::= pmode? type
bound       ::= type ('&' type)*

(* Statements *)
block       ::= '{' sep* (statement (sep+ statement)*)? sep* '}'
statement   ::= ('let' | 'var') pattern (':' type)? '=' expr
              | expr
              | '_' '=' expr
              | 'return' expr?
              | 'break' IDENT? | 'continue' IDENT?
              | (IDENT ':')? 'for'   pattern 'in' 'sink'? expr block
              | (IDENT ':')? 'while' ('let' pattern '=' scrutinee | expr) block
              | 'with' w-bind (',' w-bind)* block
              | 'do' block ('catch' pattern? block)+
              | asm-stmt
              | lvalue assign-op expr
asm-stmt    ::= 'asm' '(' asm-arg (',' asm-arg)* ')' '{' sep* STRING (sep* STRING)* sep* '}'
asm-arg     ::= 'volatile' ':' ('true' | 'false')
              | ('in' | 'out' | 'inout') ':' '[' (asm-opnd (',' asm-opnd)*)? ']'
              | 'clobbers' ':' '[' (STRING (',' STRING)*)? ']'
asm-opnd    ::= (IDENT | STRING) ':' '&'? expr
w-bind      ::= type ('=' expr)?
assign-op   ::= '=' | '+=' | '-=' | '*=' | '/=' | '%=' | '&=' | '|=' | '^=' | '<<=' | '>>='
lvalue      ::= IDENT | 'self' | lvalue '.' IDENT | lvalue '[' args ']'
scrutinee   ::= 'sink'? expr

(* Expressions *)
expr        ::= literal | path
              | expr '(' args? ')'
              | expr '[' bracket-arg (',' bracket-arg)* ']'   (* index or instantiation: §3 *)
              | expr '.' IDENT | expr '?.' IDENT
              | expr '!'                              (* force-unwrap; same line as expr *)
              | unop expr | expr binop expr
              | expr 'as' type
              | 'if' ('let' pattern '=' scrutinee | expr) block ('else' (expr | block))?
              | 'match' scrutinee '{' sep* arm (sep+ arm)* sep* '}'
              | '{' closure-head? sep* (statement (sep+ statement)*)? sep* '}'
                  (* where a block could also begin, '{' opens a block: parenthesize the closure *)
              | 'comptime' (block | expr)
              | ('try' | 'try?' | 'try!') expr        (* covers the whole expr to its right *)
              | 'do' block ('catch' pattern? block)+
              | 'copy' expr | 'throw' expr
              | 'addr' '(' path ('[' expr ']')? ')'
              | '[' (expr (',' expr)* ','? | expr ';' const-expr)? ']'
              | '(' expr (',' expr)* ')'
closure-head ::= brands? IDENT (',' IDENT)* '=>'
bracket-arg ::= arg | type
literal     ::= INT | FLOAT | STRING | BYTESTRING | BYTECHAR | 'true' | 'false' | 'nil'
              | '(' ')'                               (* the Unit value *)
path        ::= IDENT | 'self' | 'Self' | dotted | '.' IDENT
args        ::= arg (',' arg)*
arg         ::= (IDENT ':')? '&'? expr
unop        ::= '-' | '!' | '~'
binop       ::= '*' | '/' | '%' | '&*' | '+' | '-' | '&+' | '&-' | '<<' | '>>'
              | '&' | '^' | '|' | '..' | '..<'
              | '==' | '!=' | '<' | '<=' | '>' | '>=' | '&&' | '||' | '??'
arm         ::= 'case' pattern ('|' pattern)* ('where' expr)? ':' (statement | block)
              | 'default' ':' (statement | block)

(* Patterns *)
pattern     ::= '_' | '-'? INT | FLOAT | STRING | BYTECHAR | 'true' | 'false' | 'nil'
              | 'let' IDENT | IDENT
              | '.' IDENT ('(' (pattern (',' pattern)*)? ')')?
              | dotted '(' (field-pat (',' field-pat)*)? (','? '..')? ')'
              | '(' pattern (',' pattern)+ ')'
field-pat   ::= IDENT ':' pattern
```

Construction `Point(x: 1, y: 2)` and conversion `UInt64(1)` are calls whose head names a type; `[4]UInt8` is not constructible by call (use a literal).

In a type, postfix `?` binds tighter than a leading `[N]`: `[3]T?` is three optionals, and an optional array is written `([3]T)?`.

**Operator precedence (tightest first):**
postfix `()  []  .  ?.  !` → `copy  -unary  !  ~` → `as` → `* / % &*` → `+ - &+ &-` → `<< >>` → `&` → `^` → `|` → `.. ..<` → `== != < <= > >=` → `&&` → `||` → `??` → `try  try?  try!  throw`.

Binary operators are left-associative, except that comparisons and ranges do not chain (`a < b < c` is an error).

---

## 15. Formal soundness guarantees

For every well-formed Vestra 2 program (outside discharged `RawMemory`/`Mmio`/`Asm`/`Extern` blocks, and assuming the library types that contain such blocks uphold their own contracts), a conforming implementation guarantees:

1. **Memory safety:** No use-after-free, no uninitialized reads, no out-of-bounds accesses, no null dereferences, no dangling `nonescaping` views, no invalid values produced by `as`.
2. **No use-after-move:** Consumed affine bindings (including moved struct fields and `.take()`n slots) are rejected statically.
3. **Transitive exclusivity:** No aliasing mutable accesses; `read` views cannot mutate through nested `MutSpan` fields; `MutSpan` cannot be duplicated. `RawCell` contents are the one exception and are reachable only under `RawMemory` or `Mmio`.
4. **No leaked linear resources:** Every `linear` value is consumed on every non-panicking control-flow path, including through everything a type holds (§5.8) and through generic and opaque types; there is no implicit drop.
5. **Data-race freedom:** Only `Atomic[T]` may be mutated across threads/cores in safe code; every `static` and every value a library hands across threads is `Sendable`, which no type holding a `RawCell` is unless its package asserts it, audit-visibly; values handed across are moved, never aliased.
6. **Capability & boundary safety:** A function obtains authority only through its `using` row and the values passed to it; modules declaring `forbid Cap` can neither discharge `Cap` nor receive it; no file outside a module's manifest list reaches its `private` or `internal` members.
7. **Deterministic destruction, evaluation & reproducible `comptime`:** Live bindings run `deinit` in reverse declaration order at scope exit; evaluation is left to right; `comptime` evaluation is pure, bounded, and independent of the host.

---

## 16. Open questions

No design question is deliberately deferred.

**Decided (2026-12-04), recorded here because each reverses or extends an earlier position:**

- Arithmetic overflow and out-of-range shifts trap in every profile (§4.1). Vestra 1 wrapped in release (decision of 2026-12-01).
- `unique struct` declares a move-only type (§5.2). Without it a token struct is `Trivial` and copies silently.
- `as` checks visibility at every depth and refuses type parameters and brands (§4.2); tuples are transitively `linear` and `nonescaping` (§5.4, §5.5); `derive` requires every field visible (§10). The first two close holes found by porting the conformance cases.
- *Accepted, not yet independently reviewed:* a `@bounded` attribute narrows view bounds, replacing the earlier deferral (§5.4); only the compiler's own `split` and `chunks` yield simultaneous mutable pieces (§5.3); an `Mmio` discharge carries the obligations of a `RawMemory` one (§12.1); a type may be both `linear` and `nonescaping` (§5.4); no `static` holds a struct capability at any depth (§8.3).
- *Accepted, not yet independently reviewed:* statics are initialized at compile time and defined once (§4.3); storage behind a pointer is reached through raw views and four whole-value operations, with a closed list of obligations, and `Atomic[T]` has a promised layout (§12.1); volatile ordering and the memory effect of `asm` are defined, and device barriers stay library code (§12.2, §12.3).
- Every view has a bound, checked where a function returns one and wherever one is stored; only a `read` argument declared `Primitive`, pointer or `StrConst` fails to bound a result (§5.4).
- A `dyn P` is a borrowed view and owns nothing (§7.3); a `some P` result is linear and `nonescaping` unless its bounds say otherwise.
- `Escapable` is a derived marker (§7.3). `RawCell[T]` holds its `T` and has a consuming `unwrap` (§12.4).
- Initialization state, partial moves and known-`nil` are flow-sensitive rules (§5.7).
- Reflection lists every field but reads and builds values only inside a `derive`d default (§10).
- `Sendable` is a derived marker (§7.3). Vestra 1 omitted `Send`/`Sync` while `spawn` was in the language; with concurrency in libraries the compiler no longer sees the thread boundary.
- `nonescaping` closures capture by borrow (§7.4).
- `@nopanic` is a checked attribute, required on the panic handler (§9.1).
- `@kernel_init`, the barrier audit and compiler-emitted vector tables are library idioms, not language features (§12.5).
