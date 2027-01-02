# Vestra Language Specification

*Vestra is a systems programming language designed so a developer can hold the **whole language** in their head. It combines Swift- and Scala-3-flavoured surface syntax with value semantics, affine/linear ownership, non-escapable views, and compile-time capability rows — with no garbage collector, no hidden runtime, no surface references, no lifetime annotations, and no library baked into the grammar.*

Vestra has one organizing rule:

> **What a function needs from its caller is in its signature. What it does on its own authority is written in its body, at a `with`.**

A function's signature states what it borrows versus consumes (`read`/`inout`/`sink`), how it can fail recoverably (`throws(E)`), and what authority its caller must supply (`using ...`). A body may also bind authority it can obtain itself: `with RawMemory { ... }`, or `with Alloc = value { ... }` over a value it can name. That is visible in the body, not in the signature, and unsafe discharges are audited (§12.1). Where a caller needs a guarantee that something **cannot** happen, however deep the call, the signature says so with `@nopanic` (§9.1) or `@without(Cap)` (§8.5), and the compiler checks it.

---

## 1. Vision, priorities, and non-goals

Vestra is **first a language for operating systems**: bare-metal kernels, drivers and userland services. It also suits performance-critical application code (engines, audio, numerics, simulation) that fits the same constraints, with **one language and no mode switch**. Where the two pull apart, the kernel wins. Applications should know what is absent today: stackless coroutines (fibers have a small stack each, §12.7), loading a library with a Vestra interface while the program runs (required, §16; the rest of dynamic linking is in §13), and heap containers of views (§5.4, §16). There is no freestanding vs. hosted dialect, no strict vs. managed split, and no global allocator assumption.

Priorities, in order: **safety, performance, security — weighted by comprehensibility.** When expressive power conflicts with comprehensibility, comprehensibility wins, and the boundary is bridged by ordinary libraries or external code generators (e.g., machine-description compilers), never by adding language magic. One exception is deliberate: effect-oriented programs (typed environment, typed errors, composable effects, structured fibers) are supported at the cost of a few extra generic forms (§7.2, §7.4, §8.2, §9). Code that does not use them need not know them. §12.6 shows the result.

**Non-goals (design invariants):**

- **No GC and no implicit reference counting.** Shared ownership is an ordinary library type (`Arc[T]`), never a language mode.
- **No null.** Absence is `Optional[T]` (`T?`).
- **No exceptions or stack unwinding.** Errors are values (`Result[T, E]` / `throws(E)`).
- **No inheritance, no classes, no virtual-by-default.** Composition and protocols only.
- **No surface references (`&T`/`&mut T`) and no lifetime syntax (`'a`).** Ownership is parameter modes; view lifetimes are inferred from scope and signature.
- **No concurrency runtime in the language.** No `async`/`await`, `spawn`, `select`, `Channel`, or `Future` in the grammar. Threads, fibers and structured concurrency are built in libraries over `Atomic[T]`, move semantics, and non-escaping closures (§12.6). The language knows only which functions may suspend (`Suspend`, §12.7); it never schedules anything.
- **No macro language or AST quasiquoting.** Compile-time work is pure `comptime` evaluation, read-only type reflection, and `derive`. Large-scale code generation (registers, IPC stubs, machine graphs) is done by host tools outside the language.
- **No `unsafe` keyword.** Unsafe operations are four granular capabilities (`RawMemory`, `Mmio`, `Asm`, `Extern`) governed by the same `using`/`with` mechanism as every other authority, and bannable per module/package.
- **No preprocessor.** Conditional compilation is `comptime` branching on `cfg`, with every branch type-checked.
- **No ambient authority.** No mutable non-atomic `static` bindings, no implicit global allocator, no built-in I/O or math globals.
- **No significant whitespace.** Blocks are always brace-delimited.

---

## 2. The whole language

**The local-reasoning test.** Pick any line of Vestra; a developer can answer five questions from the signatures and types in scope and the line itself, without reading another file:

1. Can this allocate? *(certainly not if the callee is `@without(Alloc)`, §8.5. Otherwise an `Alloc` in the row, or a type naming an allocator — `Box[T, A]`, `Vec[T, A]`, §8.3 — says that it may; their absence is not a guarantee, since a callee may bind an allocator it can name, or use a value that wraps one)*
2. Does this copy a non-trivial value? *(only where `copy` is written; implicit copies are `Trivial` values of canonical size at most 64 bytes and read-only views of two words, §5.2; naming a `const` also writes its value out at each use, §4.3)*
3. Does this call indirectly? *(only through `dyn Protocol`, a function value, or a protocol capability in the row, §8.1)*
4. Can this fail recoverably? *(only if `throws(E)` / `try` is present. Traps are a separate, closed list, and `@nopanic` excludes them: §9.1)*
5. What authority does this take from its caller? *(its `using` capability row, plus authority held by the values passed to it, §8.3. What it may bind for itself is limited by what it can name, by its module's `forbid`, §8.4, and by `@without`, §8.5)*

**The compiler-known core.** Only types and operations whose semantics the compiler *must* enforce are built into the language:

- **Primitives:** `Int8`..`Int128`, `UInt8`..`UInt128`, `Int`, `UInt`, `Float32`, `Float64`, `Bool`, `Unit`, `Never`, fixed arrays/vectors `[N]T`.
- **Core algebraic types:** `Optional[T]` (`T?`), `Result[T, E]` (`throws(E)`), ranges (`a..<b`, `a..b`).
- **Memory & views:** `Ptr[T]`, `MutPtr[T]`, `Span[T]`, `MutSpan[T]`, `Str` (UTF-8 `Span[UInt8]` view), `StrConst` (static string, §4.4), `RawCell[T]` (§12.4).
- **Concurrency & hardware primitives:** `Atomic[T]`, `MemoryOrder`, volatile load/store intrinsics, inline `asm`.
- **Suspension:** the capability `Suspend` and the type `Fiber` (§12.7).
- **Compile-time reflection:** `Type`, `Field`, `cfg`.
- **Marker protocols:** `Primitive`, `Trivial`, `Copyable`, `Discardable`, `Escapable`, `Sendable`, `Shareable` (§7.3).
- **Standard protocols:** `Eq`, `Ord`, `Hash`, `Clone`, with `Ordering` and `Hasher` (§7.3).

Everything else — `Box`, `Vec`/`Buffer`, `Arc`, `String`, `HashMap`, `Mutex`, `Channel`, `MmioView`, `Sysreg`, `PerCpu`, `Matrix`, `Arena` — is **ordinary library code** with no special compiler status.

---

## 3. Lexical structure and syntax

The surface syntax is Swift- and Scala-3-flavoured: `func`, `struct`, `enum`, `protocol`, `extension`, `match`, argument labels, `let`/`var`. Type parameters use brackets `[T]`, avoiding `<T>` ambiguity.

- **Brace-delimited blocks always.** Indentation is formatting, never grammar.
- **Newlines separate.** Inside `{ }`, and at file level, a newline ends a statement, declaration, member or `match` arm; `;` does the same and is optional. A newline does **not** separate:
  1. while the innermost unclosed bracket is `(` or `[` (a `{` opened inside them separates by newline within its own body);
  2. after a line that **ends** with a binary or assignment operator, `.`, `?.`, `,`, `:`, `->` or `=>`, or with a complete attribute;
  3. before a line that **begins** with `.`, `?.`, `else`, `catch`, or a binary operator that has no prefix form (every binary operator except `-` and `&`; `as` counts as one, here and in rule 2);
  4. in a declaration header, before a line that begins with `using`, `throws`, `->` or `where`;
  5. between the strings of an `asm` template.

  So a line beginning with `(`, `[`, `-` or `&` always starts something new, never a call, index, subtraction or bit-and on the previous line. A line beginning with `.` continues a method chain; a leading-dot value such as `.idle` that must stand on its own line follows a `;`.
- **Expression blocks:** A block evaluates to its final expression; `return` is for early exit. `if` and `match` are expressions.
- **Block heads:** In the head of `if`, `while`, `for` and `match`, a `{` always opens the body. A closure literal there must be parenthesized.
- **Brackets after an expression:** `e[...]` parses as one *bracket-application*. It is a generic instantiation when `e` names a type or a generic function, and an index otherwise. The grammar stays context-free; the distinction is made in name resolution.
- **Comments:** `//` to end of line; `/* ... */` block comments **nest**.
- **Attributes:** An attribute that this specification does not define is a compile error, so a misspelled one is never silently ignored.
- **Source encoding:** UTF-8. Identifiers are ASCII letters/digits/`_` (starting with letter or `_`).
- **Contextual words:** `read`, `type`, `asm`, `addr`, `volatile`, `out`, `lateout`, `sym`, `options` and `clobbers` are reserved only in the position where the grammar uses them (a parameter mode, a protocol or extension member, an expression or declaration opening with `asm(` or `asm {`, an expression opening with `addr(`, an `asm` argument). Elsewhere they are ordinary identifiers, so a method may be named `read`, and a parameter, field or local `addr`. `addr(x)` always means the address of a symbol (§12.3), so a function of that name can be called only as a member, as in `p.addr()`.

---

## 4. Primitives, literals, bindings, and text

### 4.1 Numeric primitives and arithmetic

Integers: `Int8`, `Int16`, `Int32`, `Int64`, `Int128`, `UInt8`, `UInt16`, `UInt32`, `UInt64`, `UInt128`, and pointer-sized `Int`, `UInt`. Floats: `Float32`, `Float64`. Each integer type exposes compile-time `T.min`, `T.max`, and `T.bitWidth`. The 128-bit types have an alignment of 16 on every target; `a.to[UInt128]() * b.to[UInt128]()` on two `UInt64`s is the full product.

- **Overflow:** `+`, `-`, `*`, unary `-`, `MIN / -1`, and `MIN % -1` **trap in every profile** (never undefined behaviour, and never a silent wrap). The program that is tested is the program that ships. Constant expressions that overflow are compile errors.
- **Explicit wrapping & checked ops:** `&+`, `&-`, `&*` always wrap, and are the written opt-out for hot paths and modular arithmetic; `&+=`, `&-=` and `&*=` are their compound forms (§5.6). On a `@bits` field (§6.3) they wrap in the width of the field's type, and the store then traps, as any store does, if the value does not fit the field's bits. `addingChecked`, `subtractingChecked`, and `multiplyingChecked` return `(T, Bool)` where the second element is `true` on overflow. `addingSaturating`, `subtractingSaturating` and `multiplyingSaturating` clamp to `T.min`/`T.max`. `a.dividingChecked(b) -> T?` and `a.remainderChecked(b) -> T?` give `nil` exactly where `/` and `%` would trap: when `b` is zero, and for `MIN` and `-1`.
- **Division/remainder by zero** traps in all profiles.
- **Bits.** Every integer type has `countOnes`, `leadingZeros` and `trailingZeros`, each an `Int`, counted in the bits of the value as two's complement in the width of its type; of zero, `leadingZeros` and `trailingZeros` are `T.bitWidth`. Every integer type wider than 8 bits also has `byteSwapped`, a `T` with the bytes in the reverse order. All are `@nopanic` and may be used in `comptime`.
- **Shifts:** `<<` and `>>` operate in the left operand's type (`>>` is arithmetic on signed, logical on unsigned). A shift amount `< 0` or `>= T.bitWidth` traps in every profile; on constants it is a compile error. The amount may be of any integer type, whatever the left operand's. `x.shiftedWrapping(left: n)` / `(right: n)` take the amount modulo `T.bitWidth`.
- **Typed literals:** Unannotated integer and float literals adopt their expected context type (including inside shifts, binary ops, `if`/`match` arms, and calls) before codegen — e.g. `let k: UInt64 = 1 << 32` computes in `UInt64`, never in 32-bit `int`. A literal with no context type is `Int` or `Float64`. An integer literal may adopt a float type that represents its value exactly, so `a * 2 + 1` is fine for a `Float64` `a`; if the type cannot, it is a compile error. So is a float literal too large for its type. A float literal never adopts an integer type.
- **No implicit numeric conversions:**
  - `x.to[T]()` converts and **traps** if `x` does not fit `T` (including `NaN` or out-of-range float-to-int).
  - `x.toWrapping[T]()` truncates or sign/zero-extends between integer types without trapping (a compile error on floats).
  - `x.toChecked[T]() -> T?` converts, and yields `nil` exactly where `.to` would trap.
  - `x.toSaturating[T]()` converts an integer or a float to an integer by clamping out-of-range values to `T.min`/`T.max` and mapping `NaN` to `0`.
  - `T(literal)` types a literal explicitly (`UInt64(1)`). `T(x)` on a non-literal numeric `x` is a compile error naming `.to`, `.toChecked`, `.toWrapping`, and `.toSaturating`.

### 4.2 Byte reinterpretation (`as`)

`x as T` reinterprets the bits of `x` as type `T`. It is permitted **only** when:
1. Both source and target types are `Trivial`,
2. Both have the same compile-time size, computed from the real layout including `@repr` and `@bits` attributes. Their alignments may differ, since `as` works on a value and not on an address. **The layout must be one this specification fixes:** at any depth, neither type may hold by value a tuple of two or more elements, an enum without a raw type, an `Optional` other than one of a pointer or function pointer (§9), or a struct that has two or more fields and is not `@repr(C)` or `@repr(packed)`, because the compiler orders the parts of those as it likes (§6.3),
3. **Every bit pattern of the source is a valid value of the target.** So the target may not be or contain a `Bool`, an `enum`, an `Optional`, a `Ptr`/`MutPtr`, a `StrConst`, or a function pointer (`fn` or `@interrupt fn`) (use `E.from(raw)`, `x != 0`, or `Ptr.fromAddress` under `RawMemory`). Two kinds are allowed, since every pattern of their bits is a value: a `@bits(1)` field of type `Bool`, and a raw-value enum whose cases cover every value of its raw type, or any that a `@bits(N)` field may have (§6.3). So a page-table entry can be read as `raw as Pte` with its flags as `Bool`s,
4. The source is not and does not contain a `@repr(union)`, whose bytes may be uninitialized beyond the active field, and has no padding bytes, and no unused bits in a struct with `@bits` fields (the bytes are taken in the target's own order),
5. **Every part of both types is visible at the call site.** For every struct held by value (§5.8) in the source or the target, at any depth, all of its fields are accessible there. Wrapping a type does not hide it: `bytes as [1]Handle` and `bytes as Wrapper` are rejected whenever `bytes as Handle` is. This prevents forging private capability and handle types by bit-casting.
6. **Neither type mentions a type parameter or a brand** (§7.4). `as` therefore cannot move a value from one brand to another, and a generic body cannot cast on a caller's behalf to a type it cannot inspect.

**From a byte buffer.** `bytes.loadAs[T](at: i) -> T?`, on a `Span[UInt8]`, copies `T`'s size in bytes starting at `i` and reinterprets them. It has every rule above for the target type, needs no capability, and gives `nil` if the bytes are not all in the span. It is how a parser reads a packet or disk header; fields in another byte order are swapped afterwards.

### 4.3 Bindings

- `let` (immutable) and `var` (mutable) at local scope. A declaration may omit its initializer (`let x: T`, `var x: T`); every local must be definitely-assigned before use (§5.7).
- **One name, one binding in a block.** A block may not bind a name twice, whether by `let`, `var` or a pattern in one of them, and a parameter counts as bound in the outermost block of its function or closure. A block inside may bind the name again and hides the outer one until it ends. The names in an `if let`, a `match` arm, a `for` or a `catch` belong to the block that they introduce. `_` binds nothing.
- `const` at module or struct scope: immutable, compile-time-evaluated value. A `const`'s type must be `Copyable`, `Discardable`, and `Escapable` — it may not be or hold a `unique`, `capability`, or `linear` type, a `nonescaping` view, an `Atomic`, or a `RawCell`, since each use materializes a fresh copy of the value. A `Span` of a `const`, or of a field or element of one, is the exception: it views one copy in static storage (§5.4).
- `static` at module scope: fixed-address storage. A `static` may hold **only** an immutable value, an `Atomic[T]`, a `RawCell[T]` (§12.4), or a struct/array composed of those — never a plain mutable value. Every core can read a `static` concurrently, so its type must be `Shareable` (§7.3): a bare `RawCell` is rejected (it is `Sendable` but not `Shareable`), while a library `Mutex[T]` that asserts `Shareable` is accepted.
- `@noinit static` (§12.3): uninitialized `.bss` storage of a `Trivial` type, reachable only via `addr(decl)` under `RawMemory`.

- `@extern("C") static name: T` **refers to** a data symbol defined elsewhere, in C, assembly or a linker script, and defines nothing. It has no initializer. The program cannot see who writes it, so, like a `@noinit` one, it is reachable only through `addr(name)`, a `MutPtr[T]`. With `@weak` the symbol may be missing, and `addr(name)` is a `MutPtr[T]?`. A linker-script label is declared as a `UInt8` and used for its address: `addr(__bss_start).address`. Declaring one is subject to `forbid Extern` (§8.4).
- `@thread_local static name: T = value` has one instance for each thread, each starting as the value given and never destroyed. It is reached only by `name.access(f)`, with `f: nonescaping (T) using C throws(E) -> R`, where `C` may not contain `Suspend`, and `R` and every member of `E` must be `Escapable`. Otherwise a fiber could resume on another thread with a view of the first one's instance, whether it suspended inside `f` or `f` handed the view back. Its type need not be `Shareable`, so a `RawCell` is allowed, but must be `Sendable`: a fiber may leave a value there and continue on another thread, and a reference count without atomics would then be used by two. A library's cell for each thread or core that asserts `Shareable` owes the same bound on what it holds. An `@extern` `@thread_local` may not be `@weak`, since `access` could not tell that it is missing. `@thread_local` is a compile error on a target that defines no thread-local storage.

**Static initialization.** A `static` other than a `@noinit` or `@extern` one is initialized **at compile time, in every profile**.

- Its initializer is any expression `comptime` can evaluate (§10): for example literals, operators, `if`, struct, enum, tuple and array construction, `Atomic(v)`, `RawCell(v)` and calls to `comptime func`s, including a type's `comptime static func`. A library type with `private` fields that is meant to live in a `static` offers such a constructor. A call to any other function is a compile error.
- It may contain `addr(decl)` and `addr(table[i])`. It may also contain `addr(decl.field)`, at any depth of `var` or `let` fields of a `static`. These are link-time constants: they can be stored in the value being built, but compile-time code cannot read through them, compare them or take their `.address`.
- The storage is emitted already holding the value. No guard, flag, lazy path or initializer code exists for it, so it may be used from an exception vector or the panic handler. An all-zero value may be placed in zero-filled storage; whatever loads the image, or runs first in it, must have cleared that storage.
- A `static` is never destroyed: its `deinit` does not run. A `linear` value may be kept in a `static` **only inside a `RawCell`** (§12.4), at any depth, as a locked table keeps frames, handles or reply tokens from one call to a later one; anywhere else it is an error, since nothing could consume it. The `static` lasts as long as the program, so what its cells keep is not lost, and §5.5 does not require that it be consumed: a value may be put there and never taken out, and nothing reports it. Values pass in and out only through the cell, so the type that gives the access owes obligation 4 of §12.1: no view of the contents outlives its access, so a lock bounds the result of its body by `Escapable`. A `@thread_local static` may not be or hold a `linear` value: its instance ends with its thread. Nothing is moved out of a `static` itself (§5.7), and its initializer reads no other `static`.
- A `static` has **exactly one definition**, emitted by the module that declares it. Every use in every module refers to that storage, including uses in generic or inlined code compiled elsewhere. (A dynamic library built with a C interface is a program of its own, §13. Between images with a Vestra interface, a `static` is in one of them, §13.1. An immutable one may exist once in each build of a `loadable` image, §13.4.)

### 4.4 Text

Vestra has **no owned `String` type and no heap-allocating string interpolation in the language**.

- A string literal `"..."` has type **`StrConst`**: an immutable, UTF-8-validated view over bytes in static storage. `StrConst` is `Trivial` and escapes freely, so it can be a struct field (`struct Err { let msg: StrConst }`), a `const` or a return value.
- **`Str`** is the non-escapable UTF-8 view (§5.4) over any bytes. A literal adopts `Str` where the context expects one, and `c.str()` views a `StrConst` as a `Str`.
- **`Str.from(utf8: bytes) -> Str?`** views a `Span[UInt8]` as a `Str`, and is `nil` unless the bytes are well-formed UTF-8: no overlong form, no surrogate and nothing above U+10FFFF. It copies nothing, takes time linear in the length, is `@nopanic` and may be used in `comptime`. The result has the bound of the `Span` (§5.4). There is no unchecked form. So a `Str` is well-formed for as long as it lives. For bytes behind a raw view that rests on obligation 4 of §12.1, which the `Str` extends as a copy of the `Span` would.
- A **multi-line** literal opens with `"""` at the end of a line and closes with `"""` alone on a later one. Its text is the lines between them, with a newline between each two and none after the last. The spaces and tabs before the closing delimiter are removed from the start of every line; a line that does not start with them is an error, and a blank line is empty. Escapes are read as in `"..."`, and `"` needs none, though three in a row are written `\"""`. It is a `STRING` wherever the grammar has one, so it may be an `asm` template, where one literal then holds several instructions.
- A byte-string literal `b"..."` has type `[N]UInt8`.
- A byte-char literal `b'x'` has type `UInt8`.
- `Str` and `StrConst` expose `bytes() -> Span[UInt8]` and `count: Int`. Owned growable `String`, formatting (`Display`/`Sink`), and Unicode scalar iteration live in the standard library.

---

## 5. Values, ownership, exclusivity, and views

Vestra has **value semantics with no surface references (`&T`/`&mut T`) and no lifetime syntax (`'a`)**. Mutation of a value owned elsewhere happens only through parameter modes.

### 5.1 Parameter modes

Every parameter (and method receiver) has one of three modes:

| Mode | Meaning | At the call site |
|---|---|---|
| `read` (default — omitted) | Transitive immutable view. Zero-copy (but see §5.6). Caller keeps value. | `f(x)` |
| `inout` | Exclusive mutable view. Caller keeps value, mutated. | `f(&x)` |
| `sink` | Ownership transfers in. Caller's binding ends. | `f(x)` |

Method receivers use the same modes: `func` (`read self`), `inout func` (`inout self`), `sink func` (`sink self`).

**Function types carry parameter modes:** `(inout Table, Entry) using C -> Unit`. This allows factoring out scoped helpers (such as minting views and passing a table `inout` to a callback).

### 5.2 Affine bindings, `Trivial`, and `copy`

Every binding is **affine**: passing it to a `sink` parameter, returning it, or otherwise moving it leaves its place uninitialised (§5.7). Use-after-move is a compile error naming the move site — including when moving out of a struct field or an `Optional` slot via `.take()`.

- **`Trivial` types.** A type is `Trivial` if it is a primitive, a `Ptr[T]`/`MutPtr[T]`, a `StrConst`, a function pointer `fn`, or a `struct`, `enum` (with or without payloads), `Optional[T]`, `[N]T` or tuple whose fields and payloads are all `Trivial` — provided it has no `deinit`, is not `unique`, `capability`, or `linear`, is not `nonescaping`, and holds no `Atomic` or `RawCell`. This one definition governs implicit copy, `as` (§4.2), `@noinit` (§12.3) and `@repr(union)` (§6.3).
- **Implicit copy.** A concrete `Trivial` value whose **canonical 64-bit size** (treating pointer-sized scalars `Int`, `UInt`, `Ptr`, `MutPtr`, `StrConst`, and `fn` as 8 bytes, so type-checking never varies between 32-bit and 64-bit targets) is **at most 64 bytes** copies implicitly. A larger `Trivial` value (such as `[4096]UInt8`) is `Copyable` but needs `copy x`, so a large `memcpy` is never silent. In generic code, a type parameter bounded only by `Trivial` does not copy implicitly (write `copy x`), whereas one bounded by `Primitive` always does. Passing by `read` never copies, whatever the size, except for the copy that §13 makes of an argument that §5.6 copies out.
- **Views copy implicitly.** `Span[T]`, `Str`, and `dyn P` are not `Trivial` (they are `nonescaping`), but they copy implicitly: a copy is another read-only view with the same bound. A `MutSpan[T]` is **never** `Trivial` and **never** `Copyable`.
- **Non-trivial `Copyable` types require explicit `copy x`.** Duplicating a non-trivial value is never silent.
- **`unique` and `capability` declarations.** A `struct` or `enum` declared `unique` has exactly one owner: it is never `Trivial` and never `Copyable`, whatever its fields. Unlike a `linear` value it may simply go out of scope. A `capability struct` (§8.1) is implicitly `unique` and may additionally be declared `linear` or `nonescaping`. A `unique` or `linear` type may also be `nonescaping`; every `linear` type is already move-only.
- **Move-only types** (`unique` and `capability` types, types with `deinit`, `linear` types, `MutSpan[T]`, `Atomic[T]`, `RawCell[T]`, `nonescaping` function values that are not `@shareable` (§7.4), and types with non-copyable fields) cannot be copied at all; `copy` on them is a compile error.

### 5.3 The Law of Exclusivity (transitive)

For any storage location `L` at any program point:
1. Any number of `read` accesses to `L` may overlap, **or**
2. Exactly one `inout` access to `L` may be live — never both.
3. **Transitivity through views:** Reaching a `MutSpan[T]` through any `read` path — a `read` parameter, `let` binding, struct field, enum payload, array element, or `Span` — downgrades it to read-only (`Span[T]`). Writing through `t.slots[0] = v` inside `func inspect(_ t: DomainTable)` is a compile error. A `sink` parameter is not a `read` path: the function owns the view, so with `w: sink MutSpan[Int]` it may write `w[0] = 1`, or pass `&w[0]`. That changes what `w` views and does not assign `w`, which §5.7 forbids.
4. **Disjointness:** Distinct struct fields are independent locations. Elements of a fixed array with distinct constant indices are independent; dynamic indices conflict with any other element of the same array. The fields of a `@repr(union)` struct overlap: together they are one location. Conflicts are judged by **path**, not by name: `h.hits += 1` does not conflict with a borrow of `h.m`.
5. **Disjoint partitions (compiler-known).** `MutSpan[T].split(at: i) -> (MutSpan[T], MutSpan[T])` returns two disjoint pieces that may be used `inout` at the same time. `MutSpan[T].chunks(n) -> MutChunks[T]` returns a `unique nonescaping` sequence whose `next() -> MutSpan[T]?` yields pieces disjoint from each other and independent of the sequence. All pieces take the bound of the span that was split, which stays held until every piece and the sequence are dead. `split` and `chunks` take their receiver `inout`; it may be a temporary, such as `a.mutSpan()`. The pieces are views of the array and not of that temporary, so it is not one of their sources, whatever the element type (§5.4), and they may be used after the statement. **Parts of a span.** `MutSpan[T].slice(from: i, to: j) -> MutSpan[T]?` yields the elements from `i` up to but not `j`, or `nil` unless `0 <= i <= j <= count`. It takes its receiver `inout` and binds as `split` does, so while one part lives the span that was sliced cannot be used, and no second part can be taken. `Span[T].slice(from:to:) -> Span[T]?` and `Span[T].split(at: i) -> (Span[T], Span[T])` yield copies with the span's own bound (§5.4). `slice` is `@nopanic`; `split` traps unless `0 <= i <= count`. Both labels of `slice` are required.
6. **Writable views are exclusive.** A view that can write (a `MutSpan`, or a view holding one) holds what it was made from exclusively (§5.4): borrowing that place again, reading it or writing it is an error while the view is live. (A `@disjoint` result holds the place of its `read` argument only `read`, since its storage is its own.) A view made **from a view**, with `MutSpan.of(&v[i])` or by passing `&v`, is a reborrow. It holds `v` in turn, and `v` can be used again once the reborrow is no longer live. A function that only reads its arguments cannot return a writable view unless it is `@disjoint` (§5.4), so no call gives two views of the same storage. **Distinct fields or elements of a single value are therefore independent** (rule 4), also after destructuring one (`var (a, b) = halves(&view)`, `let Pair(a: x, b: y) = p`): no value can hold two overlapping writable views. Each piece still carries the original value's bound, which stays held until every piece is dead.
7. **Interior cells:** The contents of an `Atomic[T]` or `RawCell[T]` are outside this law; only their own operations reach them.

**Views of arrays.** `a.span()` borrows the array `a` (`read`) and yields a `Span[T]`; `a.mutSpan()` borrows a `var` array `inout` and yields a `MutSpan[T]`. Neither moves `a`: the array is usable again once the view is no longer live (§5.4). There is no implicit array-to-span conversion.

**Views of one value.** `Span.of(place)` borrows any place `read` and yields a one-element `Span[T]`; `MutSpan.of(&place)` borrows a mutable place `inout` and yields a one-element `MutSpan[T]`. Both are compiler-known and need no capability. They are how a function returns a borrow of a field that is not an array:

```vestra
func header(of p: read Packet) -> Span[Header] { Span.of(p.header) }   // bounded by `p`
```

The place may not be a temporary, a field that cannot be borrowed (§6.3) or a union field.

### 5.4 Non-escapable views (`nonescaping`)

A type may be declared **`nonescaping struct`** — generalizing the compiler's non-escapability rule from built-in `Span[T]`/`MutSpan[T]`/`Str` to **any library type** (such as a `RegisterView` tied to a hardware `Lease`).

**In brief** (the rules below are the definition):

1. A view remembers what it was made from, and cannot outlive it or be used after it is disturbed.
2. A view returned by a call is assumed to come from every argument it could have come from. `@bounded` says which ones it really comes from.
3. While a writable view lives, nothing else uses its source. `split`, `chunks` and `@disjoint` functions give several at once, over storage that does not overlap.
4. A view may be stored only where it cannot outlive its sources, so never behind a pointer.

A compiler that rejects a program under this section names the source that was outlived or disturbed, where the view was made, and, for a call result, the parameter that made it a source.

Every view has a **bound**: the set of *sources* it depends on. A source is a place, a temporary or a raw discharge. A view may be used only while all its sources are in scope and undisturbed. The bound is fixed by how the view arises:

| How the view arises | Its bound |
|---|---|
| `a.span()`, `a.mutSpan()`, `Span.of(a)`, `MutSpan.of(&a)`, forming a `dyn P` | the place `a`, and, if `a` is `nonescaping`, `a`'s own bound. If `a` is reached through a view, as `s[0]` is, that view's bound too; and if the first view on the way is a `Span`, not the place, since a `Span` is copied and not borrowed |
| A closure passed to a `nonescaping` parameter (§7.4) | each place it captures by borrow, held with the access the closure needs, the own bound of every `nonescaping` value it captures, and the block that wrote it, where its captures are kept |
| Reading a `MutSpan` as a `Span` | the `MutSpan`'s bound, and the `MutSpan` itself when it is a named place, which it borrows `read` |
| A view of static data (a `StrConst`'s `str()`; a span of an immutable `static`, of a `const` or a byte-string literal, or of a field or element of one) | empty: it may go anywhere |
| A copy, a move, a view field read, a pattern binding | the bound of the original |
| `nil`, and any enum case without a payload | empty: there is nothing in it to point anywhere |
| Any other initializer, tuple, array or enum case | every source of every view put into it; if no view was put in, it is **unattached**, tied to the scope that built it, except a case of an `enum` not declared `nonescaping`, which views nothing |
| A raw mint (`Span.raw`, `MutSpan.raw`, §12.1) inside a `with` discharge | unattached, tied to that discharge block |
| The result or thrown error of a call | given by the signature, below |

**At the call: the bound comes from the signature.** The sources of a returned view are gathered from the arguments, and no body is consulted:

- Every `read` and `inout` argument, the receiver and each capability in the row is a source, **except a `read` argument or receiver whose declared type is `Primitive` (§7.3: an integer, float or `Bool`), a `Ptr`/`MutPtr`, a `StrConst`, or a function pointer `fn`.**
- The two rules here that look at a type look at the **declared** parameter type. A `read` or `inout` parameter whose declared type **is** a type parameter, an associated type or `some P` is always a source by its place, whatever it is instantiated with. (`sink` ones follow the `sink` rule below.) So with `func g[T: Copyable](_ x: T) -> T { copy x }`, a function that has a parameter `s: Str` cannot return `g(s)`, whose bound includes `s` itself. A generic function that gives back an argument should take it `sink`, as in `func g[T](_ x: sink T) -> T { x }`: then `g(s)` has only the bound of `s`, and may be returned.
- A `Span`, `Str` or `dyn P` argument or receiver, a `Span[T]` in generic code included, passes on its own bound, so `first(a.span())` is bounded by `a`, not by the temporary span. Its place is not a source, since a function gets a copy of it (§13): `func f(_ s: Span[Int]) -> Span[Span[Int]] { Span.of(s) }` is an error. Passed `inout`, the place holding it is a source too; for a `dyn P` formed at the call, that is a temporary. A `MutSpan` passes on its own bound and, when it is a named place or the result or thrown error may hold a view of a `nonescaping` value (a `dyn P`, or a `Span[MutSpan[T]]`), its place as well, so a result reborrows it. An abstract type may hold one, unless it is known to be `Escapable`.
- Any other argument contributes its place, and, if it is itself `nonescaping`, its own bound as well.
- A `nonescaping` argument passed `sink` contributes its own bound. Other `sink` arguments contribute nothing.
- A temporary that is a source lives as long as §5.5 says, most often to the end of the statement, and the view cannot be used after that. So it cannot be the value of the block whose final expression made the temporary, nor can a `catch` use an error that views a temporary of the `try` that failed. (The receiver of `split` or `chunks` is no source when it is a temporary, §5.3 rule 5.)
- An argument that is a function value is a source only where the result or thrown error may hold a function value, or a view of a `nonescaping` value. An abstract type may, unless it is known to be `Escapable`. So `find(xs.span(), { x => x > 1 })` is bounded by `xs` alone.
- An `inout` argument's **place** — or an `inout` capability in the row (§8.1) — is held exclusively while a result bounded by it is live. Sources in the argument's own bound keep whatever access the view holding them already had.
- An unattached view keeps its scope through a call: a result that takes its bound from one is confined to that scope too.

This default is deliberately conservative: `find(table, key: k) -> Span[T]` is bounded by `k` too if `k` is a `Str` or a struct, though not if it is an `Int`.

**Narrowing the bound.** A function, method or protocol requirement may replace the default with a `@bounded` attribute that lists the sources of its result and thrown error:

```vestra
@bounded(by: input) func token(_ input: Str, _ pos: inout Int) -> Str
@bounded(through: self) inout func next() -> Str?      // on an iterator over a Str
@bounded(by: input, by: table) func lookup(_ input: Str, _ table: Span[Str], _ log: inout Log) -> Str      // each with its own label
```

- The list is not empty, and only what it lists is a source. Other arguments, the receiver and capabilities in the row contribute nothing. Each entry names a parameter or `self`.
- `by: p`: `p` contributes exactly what it would under the rules above. Listing an argument those rules exempt is an error.
- `through: p`: `p` contributes **only its own bound**, that is, what it views, and not itself. The caller may go on using, changing or destroying `p` while the result lives. This is allowed only where `p`'s declared type is `nonescaping`-capable and `Copyable`, the result and error types are known `Copyable`, and every one of those types is **provably free of `dyn P`** (an abstract type parameter or associated type is rejected here unless instantiated or constrained to a concrete `dyn`-free type, since `dyn P` is itself `Copyable`). So neither side can hold a `MutSpan` or an address-taking existential view. If `p`'s type is `@threadbound` (§12.7), the result and error types must be too, or the view could leave the thread it belongs to; for an abstract type this is checked at each instantiation.
- In the body, a parameter's **place** and its **own bound** are different sources. Every source of a returned or thrown view must be one the list contributes, static data, or unattached. Under `through: p` that means a view `p` already holds, or one derived from it, never a view of `p`'s own inline storage. An unattached view may be returned only if the list has a `by:` entry.
- An implementation of a requirement may not contribute more than the requirement lists; if the requirement has no `@bounded`, the default applies to callers through the protocol, and an implementation may contribute no more than that. A call through a function type always uses the default.
- **Using a function as a value** of a function type is legal only if every source its own signature gives its result or error is also a source under the function type. So a generic function whose argument bounds its result cannot become a `(UInt8) -> dyn P`, where that argument would be exempt.

**Results that can write.** A function whose result or thrown error can write (it holds a `MutSpan` by value, §5.8) must have a source that can write: an `inout` parameter, receiver or capability, or a `sink` parameter that holds a writable view. Otherwise it must be marked `@disjoint`. This is checked from the signature alone, for functions, methods and protocol requirements. A result of abstract type is not counted, since the function its value came from was. A closure has no such mark: where its result can write and none of its own parameters can, it may return only what a `@disjoint` call gave it.

So `inout func whole() -> MutSpan[UInt8]` is legal and holds its receiver exclusively, while `func whole() -> MutSpan[UInt8]` is an error: a caller could pass the receiver and the view to one function, which could not know that they reach the same storage.

**Disjoint results.** `@disjoint` is the author's promise that the storage of the result is reached by no other live view and no other access, whatever else is called on the same source:

```vestra
@bounded(by: self) @disjoint func alloc[T: Trivial](_ count: Int, of value: T) -> MutSpan[T]?
```

- **At the call** the result has the sources its signature gives, like any other. Each is held as the argument held it: the place of a `read` argument `read`, and what the argument itself views with the access it had there. While the result lives they all stay in scope, and may not be moved, consumed, assigned or borrowed `inout`; and what the argument views through a `MutSpan` may not be read either, since the result may reach that `MutSpan` or lie in the storage under it. So any number of results may be live and used together, and none survives a `reset`.
- **In the body** nothing is special. Safe code cannot make a writable view out of `read` arguments, so the result comes from a raw mint (§12.1) or from another `@disjoint` call, and a module that forbids `RawMemory` can still wrap one `@disjoint` function in another. Whoever mints owes the promise, as part of obligation 4 of §12.1.
- Every source the signature gives must come from a `read` argument or receiver, or a `read` capability in the row. The result type must be able to hold a `nonescaping` value.
- An implementation of a `@disjoint` requirement must be `@disjoint`.
- A lock's guard is a `@disjoint` result too, if it holds a `MutSpan`: `acquire` takes the lock `read`, and the lock is what makes the promise true.

An allocator written this way holds a pointer, not a `MutSpan`: behind a `read` receiver a `MutSpan` field can only be read (§5.3 rule 3). §12.5 gives an arena.

**In the body: what a returned view may be made from.** Every source of a returned or thrown view must be one of those the signature gives the caller, static data, or unattached. So a method may return what `self.arena.alloc(...)` gave it, but not an allocation from an arena that is its own local. A view of a local, of a temporary, of storage owned by a `sink` parameter, or of anything else the caller cannot see is rejected. An unattached view may be returned only by a function whose signature gives it at least one source, and it then takes the signature's bound: so `RegisterView(base: lease.base)`, or a span minted from raw memory, returned from `regs(of lease:)` is tied to `lease`. Otherwise an unattached view stays in the scope that built it, and a raw mint inside its discharge block. A closure body is held to the same rule with its own parameters; its captures are not sources it may return, but for the closure given to `Self.make` (§10).

**Storing a view.** One rule covers every store of a `nonescaping` value (storing anything else is not restricted here), and it is keyed on where the view lands. Assigning a place, writing an element or field reached through a view, `put`, `replace`, and a closure's assignment to a capture are all stores. A store through a view is a store into the view itself and into each of its sources, except a place whose type can hold no `nonescaping` value.

- Every source of the stored view must stay in scope for as long as every destination is used afterwards. The destination then holds those sources; where paths join it holds all of them. No place may hold a view of itself.
- Some destinations are visible to a caller: anything reached through a `read` or `inout` parameter, through a view received as a parameter in any mode (however it is then moved or copied), or through a closure capture. Into such a destination a view may be stored only if it is static data or derived from that destination's own current bound, and never one of its own inline storage. Where there are several destinations, each is judged by its own bound and not by their union. So a cursor may advance itself, but a callee cannot plant one argument's view in another.
- Nor can it plant one part of an argument behind another part, since the caller would not know. A store through a view that came with a parameter may use that parameter's own bound only if the parameter's declared type holds one view and no other `nonescaping` value, and what that view reaches holds no `MutSpan` of `nonescaping` elements. An array of views counts as several. So a function may sort a `MutSpan[Str]`, but not copy a `Str` field of its argument through a `MutSpan[Str]` field beside it. Pass the caller's slot as an `inout` parameter, or return the view.
- A view goes in a `static` only if it is static data, and is never captured by an escaping closure. No view is written to heap storage or through a pointer: that requires the stored type to be `Escapable`, so a container such as `Box[T, A]` that keeps its elements behind a pointer requires `T: Escapable`.

- Any type that holds a `nonescaping` value (§5.8) is itself `nonescaping`.
- A `nonescaping` type may not declare a `deinit`, so shortening its life to its last use is never observable. Nor may any type that may hold a view, since a `deinit` could run after what it views is gone: a type parameter that such a type holds needs `: Escapable`. It may be `linear`, either declared `linear nonescaping` or because it holds both kinds (§5.8). A linear view lives until it is consumed, so its sources are held until then.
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

- A `linear` value **must be consumed on every non-panicking control-flow path** before its scope ends. Reaching scope exit with a live `linear` binding is a compile error. Every exit counts as a path: `return`, `break`, `continue`, `throw`, and the error path of each `try`. What a `static` keeps has no scope to end (§4.3).
- **A call that does not return is an exit too:** any call of type `Never`, also through a function value, a `try` of that type, and an `asm` with `noreturn` (§12.3). What the function owns must be consumed before it, or moved into it as a `sink` argument. It runs no `defer` and no `deinit`, so a `defer` consumes nothing there. `panic` and a trap are not exits, and neither is a loop without an end, which keeps what it holds. Only the function that makes the call is checked: a caller that holds a `linear` value is not told that what it calls may not come back.
- **Transitive linearity:** Any type that holds a `linear` value (§5.8) is itself `linear`.
- **There are exactly three ways to consume a linear value:**
  1. **Transfer it:** return it, pass it to a `sink` parameter, move it into a `linear` closure that captures it (§7.4), or, for a `linear` function value, call it. The obligation moves with it; a call discharges the function value's own.
  2. **Destructure it** with a struct or enum pattern (§6.2): `let Loan(buffer: b, id: _) = loan`. The fields become ordinary bindings. A struct pattern is legal only where every field is visible, so a type with a `private` field can be destructured only in its defining file. That is what makes `retire` the only way to end a `Loan`. (The same form ends a value with a `deinit` without running it, §5.7.)
  3. **Prove it empty:** an `Optional[L]` the compiler knows is `nil` is consumed.

  There is **no implicit drop**, in the defining module or anywhere else: a `sink` parameter of a linear type carries the same obligation as a local. The `sink` loop and `sink` scrutinee forms below are transfers.
- **Nothing discards one indirectly.** No construct may take ownership of a linear value without binding, transferring or destructuring it, and no exit may strand one. The list below applies that rule to the cases most easily missed; it is not exhaustive:
  - A linear temporary may only be bound, transferred or destructured. It cannot be passed `read` or `inout`, matched by borrow, erased to `dyn P`, or be the receiver of a non-`sink` method, because nothing would be left to consume it.
  - Assigning over a place that holds a live linear value is an error.
  - `_`, `default` and `..` may not cover a linear field or payload that the pattern takes ownership of.
  - A case pattern written without its payload list covers the whole payload.
  - An `if let` or `while let` over an owned value must bind the whole wrapped value (§5.6).
  - `try?`, and a `catch` without a pattern, require an error type that is `Discardable`.
  - No `try`, call that does not return, or other early exit may occur while a linear value is held by an unfinished expression: a temporary, or a binding already moved into a call, tuple, array or initializer that has not yet completed.
- **Aggregates.** A linear array is consumed element by element with a consuming loop, `for x in sink table { ... }`, which moves each element into `x`; the body must consume `x`, and no `break`, `return`, `throw`, `try` or call that does not return may leave such a loop early. A linear struct or tuple is consumed by destructuring it and consuming each linear field. One that is linear only because of what it holds is also consumed once every linear field has been moved out of it or is known to be `nil` (§5.7). One declared `linear` is not: its own obligation ends only by a transfer or by destructuring it whole.
- **Storage discipline for tables (`Optional[Linear]`):**
  - Reading an `Optional` slot with `if let x = slot` borrows `x` (`read`).
  - Moving out uses `if let x = slot.take()` (leaves `slot` as `nil`, yields owned `x`).
  - Writing `slot = v` or `slot = nil` is accepted only where `slot` is **known to be `nil`** (§5.7).
  - Otherwise use `slot.put(v)`, which looks at the slot and **traps** if it is occupied (so if it may hold a view, that is a use of the view, as `slot == nil` is, §5.4), or `slot.replace(v) -> T?`, which returns the displaced value for the caller to consume.
- **Generics.** An abstract type (a type parameter, an associated type or a `some P` result) is assumed to have no property its bounds do not state. Unless known `Discardable` it is treated as linear: it must be moved on every path and may not be left to fall out of scope. Unless known `Escapable` it is treated as `nonescaping`: it may not be stored in a `static` or captured by an escaping closure. Unless known `Copyable` it may not be copied. The markers `Primitive` and `Trivial` imply all three. A bound on any other protocol grants none of them unless that protocol refines a marker that does. So every generic container says in its signature what it can hold.
- **Closures.** Only a `linear` closure (`linear` or `nonescaping linear`, §7.4), which runs exactly once, may capture a `linear` value by move. Any other closure can run zero or many times: pass the value as a `sink` argument instead.
- **Destruction:** A `linear` type may **not** declare a `deinit` (since there is no implicit drop, a `deinit` could never run). Ordinary affine types with `deinit` are destroyed deterministically in **reverse declaration order at scope exit** (never shortened to last-use), on every exit path. A `deinit` has an empty capability row; it reaches authority only through the value's own fields (§8.3). `panic` is terminal and runs no `deinit`s.
  - **Parts go in reverse too:** the last field (as declared), tuple element, payload, array element or capture first. Captures count in the order in which the closure's body first names them. `sink` parameters are destroyed after all locals, the last one first, and `self` counts as the first parameter. The captures that a `linear` closure owns go after its locals and its `sink` parameters.
  - **Temporaries.** A temporary, if it was created and nothing has taken it over, is destroyed at the end of the innermost statement that contains its expression, the newest first. A binding already moved into a call, tuple, array or initializer that is not complete counts as a temporary. Those of a `return` or `throw` are destroyed once its value is formed, before any local.
    - The condition of an `if` or `while` ends before the body starts, or the `else`, and so does a guard.
    - Temporaries in the header of a `match`, `for`, `with`, or an `if` or `while` with `let` or `inout`, last until that `match`, `for`, `with` or `if` ends, also where it is an operand of something larger. Those of a `while` last for the round.
    - Those in the final expression of a block are destroyed before the block's locals.
    - What a pattern takes apart without binding it, by `_` or `..`, is destroyed at the end of the statement, of the `match`, or in the pattern of a loop at the end of the round. A `continue` ends the round for this too. On any other early exit it goes with the temporaries of the header, and before the elements that a `sink` loop has not reached.
  - **On an early exit,** everything is destroyed newest first, from the innermost statement outwards: the temporaries of the statement that is left, then the locals and `defer`s of its block in the usual order, then the temporaries in the header that the block belongs to, then those of the statement that contains the block, and so on up to where the exit leads. So the temporaries of an expression outlive whatever a block inside it declares, on every path. A `continue` ends the round: it leaves the loop's body, and with it the header temporaries of a `while` but not those of a `for`. If a `for x in sink arr` is left, the elements it has not reached are destroyed after the locals of its body, the last one first, and before the other temporaries of its header.
- **`defer { ... }`** runs its block when control leaves the enclosing block after reaching the `defer`. It means what writing that block at each such exit would mean, after the locals declared below the `defer` are destroyed and before those declared above it: `return`, `break`, `continue`, `throw`, the error path of each `try`, and the normal end. No other ownership rule is needed:
  - So a view of a local declared below it, stored in a variable declared above it, cannot be used in the block: its source is gone (§5.4). Several run last to first. The value of a `return`, a `throw` or the block itself is evaluated first, and is live while the block runs.
  - Until the exit, what the block uses is an ordinary live binding: it may be borrowed, and may be consumed only by the `defer`, since consuming it earlier would make the exit a use after move.
  - Names and capabilities mean what they mean where the `defer` is written. The block has type `Unit`, and may not contain a `return`, `throw`, `try`, `break` or `continue` that leaves it; a `try` or `throw` caught by a `do`/`catch` inside it is fine.
  - `panic` runs no `defer`, and neither does a call that does not return.

  ```vestra
  let guard = lock.acquire()          // linear nonescaping
  defer { guard.release() }           // also covers the error path of the `try`
  try update(guard)
  ```

### 5.6 Evaluation order and borrows within one expression

- **Left to right, always.** Operands of a binary operator, arguments of a call, elements of an array or tuple literal, and fields of a struct initializer are evaluated in the order **written** (not field-declaration order). A callee expression is evaluated before its arguments. In an assignment, the sub-expressions of the left side are evaluated first, then the right side, then the store. The place is found at the store: in `m[i()] = f(&m)`, `i()` is called, then `f`, and only then is the index checked against `m`, which `f` may have changed. `p op= e` means `p = p op e`, except that the sub-expressions of `p` are evaluated once. So the old value is read before `e` is evaluated, and an index is checked at that read and again at the store. An operand of any operator but `&&`, `||` and `??` that is not copied implicitly (§5.2) is borrowed `read` until the operator is applied; one that is copied is compared as it was, also by a hand-written `eq` or `compare`. The left operand of `??` is instead copied if it can be implicitly, and otherwise moved. `&&`, `||` and `??` short-circuit in every context, including `static` and `const` initializers.
- **An argument's access lasts until the call returns.** The `read`, `inout` or `sink` access of each argument begins when that argument is evaluated and ends when the call returns. So `f(x, eat(x))` with `eat` taking `sink` is a compile error where `x` is not copied implicitly (§5.2): the move overlaps the earlier `read` of `x`.
- **A copy conflicts with less.** An argument for a `read` or `sink` parameter, or such a receiver, is **copied out** if its value is copied implicitly (§5.2) and holds no view, and neither the call's result nor its thrown error is bounded by its place (§5.4). That is judged after instantiation: a result or error type that can hold no `nonescaping` value is bounded by nothing. A copied-out argument does not conflict with an exclusive access that the call itself makes, those made while a later argument is evaluated included: an `&` receiver or argument, a writable view or a closure formed for an argument, or an `inout` capability of the callee's row. So `self.wake(self.current)`, `g(&t, t.count)`, `h(x, &x)`, `fill(a.mutSpan(), a[0])` and, where `f` is `using inout Rng`, `f(Rng.seed)` are legal. An exclusive access that began before the call, such as a named `MutSpan` over the place or a live `inout` binding, still excludes the read (§5.3 rule 6). The read of a copied-out argument lasts until the call returns, as any argument's does; it only conflicts with less.
  - The callee sees the value as it was when the argument was evaluated, however the parameter is passed (§13).
  - The same holds for any other read made while the arguments are evaluated, if it ends before the call begins, that is, every view and binding it gave is dead by then: `self.wake(self.next(after: 1))` is legal where `next` takes `self` by `read`.
  - These stay errors: a view that lasts through the call (`self.load(self.table.span())`), a value that is not copied implicitly (`self.send(self.big)`), a move (`two(k.a, k)`, where the second parameter is `sink` and `k` is not copied implicitly, though `two(k.len(), k)` is legal, its read having ended when `len` returned), and two writers (`self.wake(self.takeNext())`, where `takeNext` is `inout`).
- **Scrutinees.** `match e` and `if let p = e` (likewise `while let`) over a named place **borrow** it (`read`) for as long as a binding from it is live, and their bindings are read-only views into it. Changing a place the arm borrows from, while a binding from it is still live, is an exclusivity error under §5.3 rule 4. Where an arm has a guard, the scrutinee place is also borrowed `read` from the first test until an arm is taken, whether or not anything is bound, and this holds for `match inout` too: a guard may not write it, move from it or take `inout` access to anything that overlaps it, since the tests of the arms below depend on what it holds.
  - **Mutable matching (`inout`).** `match inout place`, `if inout p = place`, and `while inout p = place` borrow a mutable lvalue `place` (including an element of a `var` array or `MutSpan`) **`inout`**, exclusively for as long as a binding from it is live. So `case .a(inout n): if n == 0 { s = .b }` over `s` is legal, since `n` is not used after the test. In a `match inout` arm, `inout x` binds a mutable exclusive view of that field or payload (disjoint fields/payloads in the same pattern are independent per §5.3 rule 4), and `let x` binds a read-only view. In `if inout`, `while inout` and `for inout` (§7.5) a bare name binds as `inout x` does, at any depth of the pattern, and `let x` is read-only there too. Because `place` is borrowed `inout`, assigning to `place` itself while any binding is live is an exclusivity error, so an enum's tag cannot change underneath a payload binding. Moving out of an `inout` pattern binding requires reassigning it before every arm exit (§5.7).
  - **Consuming matching (`sink`).** To take ownership instead, write `match sink x`, or, for an `Optional`, `if let p = sink x` (likewise `while let`), where `p` is a single name that takes the whole wrapped value. Any other pattern over an owned value goes through `match sink x`, which is exhaustive. The bindings own their payloads, and `x` is moved on every path, including the failing path of `if let`, where it was `nil`. If a guard fails on `match sink x`, ownership stays with the scrutinee for the remaining arms. A scrutinee that is a temporary (a call result, `.take()`) is always owned.

### 5.7 Initialization state

The compiler tracks, at every point of a function, whether each **place** — a local, a parameter, or a field path of one — is initialised. The analysis follows control flow; it never depends on a run-time value. A path ends at an expression of type `Never` (§7.1), so what was moved or assigned on it has no effect on the code after the branch. A statement that control cannot reach (§7.1) is an error. A loop is analysed until what is known at its head no longer changes, with no limit on rounds.

- **Using** a place requires it to be initialised on **every** path that reaches the use.
- **Declaring without a value.** `var x: T` and `let x: T` begin uninitialised. The first value is assigned to the whole binding, never field by field: a field may be assigned alone only to change it, or to refill one that was moved out. A `let` declared this way is assigned once on each path before it is used, and never again.
- **Moving** from a place leaves it uninitialised. An initialised `let`, and a `sink` parameter, may be moved from but never assigned.
- **Assigning** a moved `var` initialises it again. A loop body must leave every place that is live at the loop head as it found it, on the back edge and on every `continue`.
- **Assigning over a live value** destroys the old value (running its `deinit`) at the store, after the right side has been evaluated and before the statement's temporaries are destroyed. Over a live `linear` value it is an error.
- **Scope exit** destroys whatever is still initialised on the path taken. Where a value with a `deinit` was moved on only some paths, the compiler keeps a hidden flag to destroy it exactly once.
- **Partial moves.** A field may be moved out of a local or a `sink` parameter, and reassigned if the root is a `var`. Until then the whole value cannot be used, and its other fields remain usable. At scope exit the remaining fields are destroyed in reverse declaration order. Nothing may be moved out of: a value whose type has a `deinit` (but see the next rule); a `read` parameter; a closure capture, except in the body of a `linear` closure (§7.4); a borrowed pattern binding; a `static`; or an indexed element (use `.take()` or a consuming loop), also one of a temporary array or view. A pattern over any of these binds borrowed values.
- **Ending a value without its `deinit`.** In the file that defines a type with a `deinit`, an owned value of it may be destructured whole: by a struct pattern, `let File(fd: fd) = self`, or by `match sink` for an enum. The value ends there, its `deinit` does **not** run, and its fields become ordinary bindings, destroyed as usual if nothing consumes them. This is how a `sink func` such as `close() throws(E)` or `intoRaw()` takes over from the `deinit`. Outside the defining file such a pattern is an error, even if every field is visible, so nobody else can skip a type's cleanup.
- **`inout` parameters and `inout` pattern bindings are whole at every exit.** Anything moved out of one, the whole value or a field, must be reassigned before every exit, including the error path of each `try`.
- **Known `nil`.** For an `Optional` place, including an array element at a constant index and a place reached through a `MutSpan`, such as `m[0]` or `m[0].held`, the compiler also tracks whether it is known to be `nil`. This becomes true when the place is initialised or assigned with `nil` (an array literal does so element by element), after `.take()`, inside `if x == nil` where that is the whole condition, in a `case nil:` arm of a `match` over the place, and after `if x != nil` whose body cannot complete. When a value is moved, what is known of it and of its fields goes with it to the new place. It holds at a point only if it holds on every path reaching it. It ends at any write, or any `inout` access, that **may overlap** the place (§5.3 rule 4): assigning it anything but `nil`; `put` or `replace`; an assignment or `put` through a dynamic index into the same array; taking `mutSpan()` or `MutSpan.of`; an `inout` method on a value holding it; passing such a value `&`; or a closure that borrows it `inout`. Behind a `MutSpan` `m`, it also ends when `m` is assigned, and at a write through `m` at any other index, since only the elements of a fixed array are independent (§5.3 rule 4). What is known of a place is not known of a view of it: after `var s: Loan? = nil` and `var m = MutSpan.of(&s)`, `m[0]` is not known to be `nil` until it is tested or taken. At the start of a closure body, a captured place is known to be `nil` only if the closure is `linear` and owns the capture, and the place was known to be `nil` when it was captured. A place captured by borrow is reached through a view, and the body of any other closure may have run before. A `linear` `Optional` that is known `nil` is consumed.

### 5.8 What a type holds

A type **holds by value** the types of: its struct fields and enum payloads, the wrapped type of `Optional`, both sides of `Result`, the elements of a fixed array or tuple, and the contents of a `RawCell`, at any depth. A closure value likewise holds its captures. `Ptr`, `MutPtr`, `Span`, `MutSpan`, `Str` and `dyn P` refer to a value and do not hold it.

Every property that spreads from a part to a whole spreads along exactly this relation: linearity (§5.5), non-escapability (§5.4), being move-only (§5.2), the visibility `as` demands (§4.2), not being `Sendable` or `Shareable` (§7.3, unless an `@asserted` conformance stops it), holding a `capability struct` (§8.3), being `@threadbound` (§12.7) and mentioning a brand (§7.4).

For `Sendable`, `Shareable`, `@threadbound` and `capability struct`s, a generic type **also holds its type arguments**, whether or not any field contains them by value. So a heap box of a capability token or of a thread-bound guard is as restricted as what is in it, and a generic container over a non-`Sendable` or non-`Shareable` type inherits that restriction unless an `@asserted` conformance says otherwise (`Sendable` and `Shareable` only). A type is `Discardable` if it holds nothing linear, and `Escapable` if it holds nothing `nonescaping`.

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
- **Modules are closed.** The files of a module are exactly those its package manifest lists (§13.2). A file elsewhere that declares `module kernel.ipc` is a compile error, so no outside file can join a module to reach its `internal` members.
- **Extensions get no extra access.** An `extension` has the access of the file it is written in. It cannot add stored fields or a `deinit`, and it cannot redeclare an existing member.
- **Field mutability (`let` vs `var`):** A `let` field cannot be assigned or borrowed `inout` individually after the struct is initialized, even through a `var` binding or `inout` parameter; the whole struct value may still be reassigned as a unit. A `var` field may be mutated through a `var` binding or `inout` access.
- A struct gets a synthesized memberwise initializer **only** at the visibility of its least-visible field. A struct with a `private` field cannot be constructed by literal outside its defining file — making capability/handle forgery impossible.
- A struct that stands for authority is declared `capability struct` (§8.1) — which implies `unique` (§5.2) and bars it from `static` and `const` (§8.3) — or `unique` if it is a non-capability token or lease. Neither `unique` nor `capability` prevents forging: that takes a `private` field.
- Structs and enums may declare associated `const` members and `static func` methods, and (when neither `linear` nor `nonescaping`) a `deinit`. A `deinit` has `self` as `inout`, since nothing else can use the value any more, and leaves it whole; its fields are destroyed after it. Two members of one type may not share a name; there is no overloading.
- **Type aliases:** `typealias Name[Params] = Type` introduces a transparent alias for `Type` (no new type identity; inherits the declared visibility).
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

- **An enum with a raw type** gives a value to every case: `case busy` without one is an error, so that a case put in the middle never renumbers those after it. Each value fits the raw type, no two cases have the same one, and no case has a payload.
- `match` is exhaustive over enums, `Bool`, `Optional`, and tuples of exhaustive types. A match over an integer or `StrConst` needs a `default`. Missing cases are compile errors, never undefined behaviour. Arms are tried from top to bottom, and the first that matches is taken, so they may overlap. An arm that the unguarded arms before it cover completely, such as a repeated literal, can never be taken and is an error. So is an alternative that the arm's earlier ones cover, as in `case 1 | 1:`. A named `const`, whose value may change, or a `const` parameter never counts: it covers nothing, of whatever type, and makes no later arm or alternative unreachable. So a `Bool` is covered by the patterns `true` and `false` only.
- An `enum` may be declared `unique`, `linear`, or `nonescaping`, and (when neither `linear` nor `nonescaping`) may declare a `deinit`, with the same rules as structs.
- A case with a payload is not a function value: write `{ x => .capClose(slot: x) }`.
- Patterns support literals (including negative numbers, `case -1:`), wildcards `_`, bindings `let x` (and `inout x` in `match inout`, §5.6), or-patterns `case .a | .b:`, guards `where expr`, and nested patterns.
- **Struct patterns** `Point(x: let a, y: _)` destructure a struct whose fields are all visible at that point. Every field must be named or covered by a trailing `..`; a `linear` struct may not use `..`.
- **Bare identifiers.** In a `case` pattern, a bare identifier must name a `const`, which is compared with `==` (so its type needs `Eq`, and the comparison counts as a call of `eq` on the matched value, §7.3), or a payload-free enum case; `let x` binds. A dotted name does the same for an imported or associated one: `case trap.CALL_IPC:`, `case Handle.INVALID:`. In a `let`, `var` or `for` pattern, a bare identifier binds, and a dotted name without parentheses is an error.
- **Or-patterns** must bind the same names at the same types in every alternative. A guard sees its arm's bindings as read-only borrows and cannot move them; ownership passes only when the arm is taken. A guard that fails moves on to the next arm.

### 6.3 Layout attributes

- `@repr(C)` — C-compatible field order and padding.
- `@repr(packed)` — alignment 1, no padding. `@repr(packed(N))`, with `N` a power of two, caps each field's alignment and the struct's at `N`; the borrowing rule below then applies to fields whose own alignment is larger than `N`.
- `@repr(align(N))` — minimum alignment `N` (power of two). It may also be written on a `static`.
- `@repr(union)` — untagged overlay of `Trivial` fields (sized/aligned to max). Reading a field, by name, pattern or any other way, requires `RawMemory`. Its initializer names exactly one field, as in `U(a: 1)`, and the bytes beyond that field are uninitialized.
- `@bits(N)` on fields of a `@repr(packed)` struct for fixed bit-width register layouts. The type is an integer, a `Bool` (`N` = 1), or a raw-value enum whose case values are exactly `0..<2^N`, so that every value of the field is a case and every case fits it. **A value stored in the field must fit in `N` bits**, whether by an initializer or an assignment: a constant that does not is a compile error, and any other integer that does not **traps** (§9.1). Nothing is cut off silently. To keep only the low bits, write `x & MASK`. Fields are laid out in order, each from the least significant free bit of the lowest byte upwards, on every target. On a big-endian target a multi-byte field therefore does not match a native integer load.
- **Fields that cannot be borrowed.** Every field of a `@repr(packed)` struct must be `Trivial`. A `@bits` field, and any field of a packed struct whose type is not known to have alignment 1 (or at most `N`), may sit at an address no pointer to it could use. Such a field, and anything inside it, is only **read as a copy** or **assigned whole or by part**. It cannot be passed `&`, viewed (`span()`, `mutSpan()`, `Span.of`, `MutSpan.of`, `dyn P`), bound by `match inout`, or be the receiver of an `inout` method. Using it where a `read` borrow is expected copies it to a temporary first, so §5.2 applies: a value over 64 bytes, or of generic type, needs `copy`.
- **Combinations.** `C`, `packed`, `packed(N)` and `union` each choose a layout, and a struct has at most one of them. `packed` keeps the fields in the order written. `@repr(align(N))` may be added to any of these, as an attribute of its own: `@repr(C) @repr(align(16)) struct FpState { ... }`. It raises the alignment of the whole struct and rounds its size up to a multiple of that, with padding at the end, and it moves no field.
- Absent a `@repr` attribute that chooses a layout, the compiler may reorder fields to minimize padding.
- `Type.of(T).size` and `.alignment` are defined for **every** type, including enums, optionals and types from other modules, except one that another image exports by name only (§13.1), and always reflect these attributes.
- **Zero-sized types.** `Unit`, `Never`, a struct with no fields or only zero-sized ones, and `[0]T` have size 0. The alignment of `[0]T` is that of `T`, of a struct the largest of its fields', and otherwise 1. Values of such a type occupy no bytes, so views of them never overlap, even at equal addresses.

---

## 7. Functions, generics, protocols, and closures

### 7.1 Functions and labels

Parameters carry argument labels by default; `_` omits the external label (`func copyBytes(_ src: Span[UInt8], to dst: inout MutSpan[UInt8])`). Omitting `-> T` means returning `Unit`.

- **Default arguments:** A parameter may declare a default expression (`= expr`). It is evaluated at each call site that omits the argument, in left-to-right argument order, in the caller's scope and capability row; it may not refer to other parameters. It is checked where it is written, by the rules of §5 for what it moves. Default arguments are not part of a function type and do not apply when calling through a function value.
- **Results are not silently dropped.** Discarding a non-`Unit` result is a compile error; write `_ = f()` or mark the function `@discardable`. A `Result` or a `linear` value can never be discarded this way.
- A function returning a value must end in a value or be unable to complete normally. Control cannot pass a `return`, `throw`, `break` or `continue`, an expression of type `Never`, a `while true` with no `break` out of it, or an `if` or `match` none of whose branches can complete. A `-> Never` body must not complete normally.

### 7.2 Generics, `where` clauses, and conditional extensions

Generics are always **monomorphized** (no specialization, no SFINAE, no HKT, no GATs). Generic parameters may be types (`[T: Ord]`), compile-time constants (`[const N: Int]`), capability rows (`[using C]`, §8.2), or error sets (`[throws E]`, §9). A protocol may itself take type parameters (`protocol Store[T]`), which is how a table is written once over both span-backed and array-backed storage.

- **Unused type parameters.** A struct or enum may declare a type parameter that none of its fields mentions, as `Queue[Brand]` does (§7.4). Its properties come from its fields, except for the four that also spread through type arguments (§5.8).
- **Inferring type arguments.** A type argument that is not written is determined first by the call's arguments that are not closure literals, then by its closure literals, and last by the type expected of the result, which fixes only what no argument has. A numeric literal waits for the other arguments that are not closure literals: in `f(1, b)`, with `f[T](_ x: T, _ y: T)`, the type of `b` decides. Only if none of them does is `T` `Int` or `Float64`. The type expected of the result comes before that default, and reaches nested calls: with `Box[Box[UInt8]]` expected, `Box(v: Box(v: 1))` holds a `UInt8`. Where only literals are left for `T`, it is `Float64` if one of them is a float literal, in any order. One that none of these determines must be written.
- **No endless instantiation.** Generic code that would need larger and larger types, such as an `f[T]` that calls `f[Box[T]]` whatever `T` is, is a compile error. So is an `f[const N: Int]` that calls `f[N + 1]`, or one that passes itself a new closure around the one it was given. The limits are the same on every compiler: the types that an instantiation makes may be nested 64 levels deep, counting type arguments, element and pointee types, and the captures of closures (so `Box[Int]` is one level), and in a chain of instantiations, each needed by the body of the one before, one generic function may occur with 64 different lists of arguments, those of the type it is a member of included.
- **`const` generic parameter types:** A `const` parameter's type must be an integer, `Bool`, `StrConst`, a raw-value enum, or a `Trivial` struct, tuple, or fixed array composed of those.
- **Function types as bounds.** A function type written without `nonescaping` is not the type of a value. It is a **bound**, on a type parameter or after `some`: `func measure[A, using C, throws E, F: () using C throws(E) -> A](_ f: sink F) using C throws(E) -> A`. The bound is met by a closure literal, which then has **its own type** (§7.4), and by any `fn` value or closure value whose own type fits. One with a smaller row or error set fits too, with no adapter, since a call through `F` is monomorphized and direct. A bound joined to others by `&` is parenthesized: `[F: (linear () -> Unit) & Sendable]`. Writing a bare function type for a parameter, field or binding is a compile error that names the choices of §7.4.
- **`where` clauses:** A `func`, `struct`, `enum`, `protocol`, or `extension` may carry a `where` clause listing comma-separated constraints:
  - **Type bounds and same-type constraints:** `T: Eq & Hash`, `S.Element == UInt8`. Associated rows and error sets take them too: `where E.Env: Shareable, E.Failure: Discardable`.
  - **What a constraint may name.** The left side is a type parameter or a projection of one, at any depth (`I.Item.Sub`), that is declared by the item itself or by what encloses it. In a `protocol` it is one of the protocol's parameters or associated types, inherited ones included; each conformance is checked against it, and code generic over the protocol may rely on it. An `extension` and a `derive` take the same forms (`extension[I: Iterator] Peek[I]: Eq where I.Element: Eq`).
  - **What is an error.** A bare parameter on the left of `==`, as in `T == Int`: write the type in its place. A row or an error set beside `==`: pin it in brackets (§7.3). A constraint that names no parameter or associated type: use a `comptime` assertion (§10).
  - **Compile-time `const` predicates:** any `comptime`-evaluable boolean expression over `const` parameters (e.g. `where N > 0, N & (N - 1) == 0`), checked at every instantiation exactly like `comptime { assert(...) }` (§10).
- **Generic extensions and conditional conformances:** An `extension` may declare generic parameters and a `where` clause (`extension[T: Eq] Box[T]: Eq { ... }`, `@asserted extension[T: Sendable] Mutex[T]: Shareable {}`). Likewise, `derive` may declare generic parameters and bounds (`derive[T: Eq](Eq) for Pair[T]`). An extension declares every parameter it names, and each one is by itself an argument of the extended type, once: `extension[T] Box[T]`, never `extension Box` with a `T` from its declaration, and never `extension[T] Box[[2]T]`. So whether two conformances overlap can be read from their headers.

### 7.3 Protocols: `[T: P]`, `some P`, `dyn P`, and function pointers

Vestra keeps all three protocol uses, each with one clear cost model:

- **`[T: P]`** — generic bound, monomorphized, statically dispatched, zero cost.
- **`some P`** — opaque concrete type (static polymorphism, no witness table). As a **result** type, the caller knows only what is written, so it treats a `some P` result like an unconstrained type parameter: linear, and `nonescaping` with the bound §5.4 gives. Write `some P & Discardable & Escapable` (or a protocol/alias that refines both) for an ordinary owned value; the concrete type must satisfy every bound written. On a **local** (§7.4) `some` hides nothing: it states a bound the initializer is checked against, and the local keeps its concrete type with all its markers. As a **parameter** type, each `some P` is an unnamed type parameter of its own, so two of them may be different types; two in one result hide a type each. It may stand inside the type of a parameter, result or local, as in `Span[some P]` or `(some P)?`, but not inside a function type. Apart from parameters, results and locals, it is allowed nowhere. A function whose hidden type could only be known from itself, directly or through other functions, is an error.
- **`dyn P`** — explicit existential **view** (two words: the address of a value + a witness table). The *only* dynamic dispatch in the language besides protocol capabilities (§8.1). Nothing moves into a `dyn P` and nothing is allocated: it borrows a value that stays where it is, and is `nonescaping`, bounded by that value. It is formed wherever `dyn P` is expected and a conforming value is given. A `dyn P` binding is a read view and copies implicitly; the one mutable form is an argument, `f(&x)` to an `inout dyn P` parameter, through which `inout` methods may be called. An `inout dyn P` parameter cannot be reassigned as a whole (its concrete type is unknown). `sink` methods cannot be called through `dyn`. Owned collections of mixed types are written as an `enum`.
- **`dyn`-compatibility (object safety):** A protocol `P` may be used as `dyn P` or as a protocol capability (§8.1) only if:
  1. every callable (non-`sink`, non-`static`) requirement has no generic parameters of its own, `some` parameters included, and mentions `Self` only as its receiver (not in parameter or return types);
  2. every associated type, row and error set of `P`, and of every protocol that `P` refines, is pinned at the use site (`dyn Iterator[Element = UInt8]`). An inherited one is pinned by its name like `P`'s own: if `Sub` refines a `Base` with `type Item`, one writes `dyn Sub[Item = UInt8]`. Otherwise an inherited method could return a value whose type nobody knows.
  3. every callable requirement whose row contains `Suspend` declares a stack budget, `@stack(max: N)` (§12.7).

  `static` methods and `sink` methods on `P` do not prevent `dyn`-compatibility; they simply cannot be called through `dyn P`.
- **Standard protocols.** Four protocols and the two types they use are always in scope. No module may use one of these names for a declaration of its own, or for a type parameter.

  ```vestra
  enum Ordering: Int8 {
      case less = -1
      case equal = 0
      case greater = 1
  }
  derive(Eq, Ord, Hash, Clone) for Ordering

  protocol Eq { func eq(_ other: Self) -> Bool }
  protocol Ord: Eq { func compare(_ other: Self) -> Ordering }
  protocol Hash: Eq { func hash[H: Hasher](into hasher: inout H) }
  protocol Clone { func clone() -> Self }

  protocol Hasher {
      inout func write(_ bytes: Span[UInt8])
      func finish() -> UInt64
  }
  ```

  - **Operators.** `a == b` is `a.eq(b)` and `a != b` its opposite; `<`, `<=`, `>` and `>=` follow from `a.compare(b)`: `a < b` when it is `.less`, `a <= b` when it is not `.greater`, and so on. On a type that is not built in, an operator counts as a call of that method, for `@nopanic` too (§9.1). An `enum`, with a raw type or not, has them only through a conformance, such as `derive(Eq)`; a `case` pattern that names a case needs none.
  - **`e == nil` and `e != nil`** test only whether an optional is empty. They need no conformance, call no `eq` and are allowed under every promise.
  - **Conforming.** Each may be derived (§10) or written by hand. A `unique` type cannot derive `Clone` but may write it. The methods have an empty row and throw nothing, so a `clone` that takes an allocator from its row, or reports that memory ran out, cannot be this one.
  - **What they promise.** An `eq`, `compare` or `clone` that the compiler provides, derived or of a built-in type, carries `@nopanic` (§9.1), `@nofp` and each `@without(Cap)` (§8.5) when everything it does and calls allows it: with a float field, a derived `eq` is not `@nofp`. A `hash` that it provides does so when the `write` of its hasher allows it as well. This is judged for each instantiation, so `==` on two `[2]Int` is `@nopanic`. The requirements themselves are unmarked, so that anyone may write an `eq` that can trap. So `a == b` over `[T: Eq]` is an error in a function that makes one of these promises, whatever `T` turns out to be. (Under a build-wide `nofp`, the requirements are `@nofp`, §12.3.)
  - **What an author owes.** `eq` is an equivalence, except on floats; `compare` is a total order, and gives `.equal` exactly when `eq` is `true`; equal values feed a hasher the same bytes; and the result of a hasher depends on the bytes alone, not on how they are divided among calls of `write`. The compiler does not check this. Code that relies on it may give a wrong answer if it is broken, but safe code stays memory safe.
  - **Built-in types.** Integers, `Bool`, `Unit`, `Str` and `StrConst` conform to all four: `false` is less than `true`, and text is ordered by its bytes. Floats conform to `Eq` and `Clone` only, since `NaN` has no place in an order and `0.0 == -0.0`. Their operators, `<` included, are the native ones, but a float does not meet `[T: Ord]`. `Ptr` and `MutPtr` conform to `Eq`, by address, and `Clone`. They do not conform to `Hash`, which would expose the address (§12.1): hash `.address` instead. A `Span` conforms to `Clone` only, which copies the view and not its elements: whether two spans are compared by contents or by address is for the code to say. Function pointers `fn` and ranges conform to `Clone` only. Arrays, tuples and optionals are described in §10. No other built-in type conforms to any of the four. All this is fixed: declaring one of the four for a built-in type is an error, with `@retroactive` too.
  - **What is hashed.** An integer feeds all its bytes, the lowest first on every target; since `Int` and `UInt` have the target's width, a hash of one may differ between targets. A `Bool` feeds one byte, 0 or 1; `Unit` feeds nothing; text feeds its bytes and then its `count`, as an `Int`.

Protocols may declare associated types (`type Element`), pinned by name in brackets (`some Iterator[Element = UInt8]`, `dyn Iterator[Element = UInt8]`), and conformances bind them (`extension MyIter: Iterator { type Element = UInt8; ... }`).

**Associated rows and error sets.** A protocol may also leave open what its methods require and how they fail, with `using Name` and `throws Name` members. A conformance binds each with a parenthesized list, and a use site pins them the same way:

```vestra
protocol Effect {
    type Value
    using Env
    throws Failure
    sink func run() using Env throws(Failure) -> Value
}

extension LoadUser: Effect {
    type Value = User
    using Env = (Db, Log)
    throws Failure = (DbError)
    sink func run() using Db, Log throws(DbError) -> User { ... }
}

func timed[E: Effect](_ e: sink E) using E.Env, Clock throws(E.Failure) -> E.Value { ... }
// pinned: some Effect[Value = User, using Env = (Db), throws Failure = (DbError)]
```

A conformance writes all of them; none is inferred. For `dyn P`, and for `P` in a row, each must be pinned, like an associated type. Two members of one protocol may not share a name, whatever they are. A bound may be given as for a parameter: `using Env: Shareable`, `throws Failure: Discardable`.

**Function pointers vs. closures.** A **function pointer** `fn(T) using C throws(E) -> U` is a single non-capturing code address: it is `Trivial`, `Sendable`, `Shareable`, has `.address -> UInt`, and is ABI-compatible with a C function pointer when `@extern("C")`. Any named function or non-capturing closure converts implicitly to a matching `fn(...)` type (and `addr(f)` produces one, §12.3). The value of a foreign function, an `@extern` one declared without a body, has `using Extern` in its type, so a call through the pointer needs the capability as a direct call does (§12). A **closure** may carry captured state, and has no single type that hides what it captured (§7.4).

**Conformance rules** (these close the "second definition under a trusted name" bypass, A8):

- A conformance is declared in the package owning either the type or the protocol. A foreign conformance requires `@retroactive`, and is rejected if either the type or the protocol is marked `@sealed`.
- `@sealed protocol P` accepts conformances only from its own package. `@sealed struct T` accepts extensions only from its own package.
- There is at most one conformance for a type constructor and a protocol in a program, whatever the arguments of either: `Box[Int]: P` and `Box[Bool]: P` exclude each other, and so do `T: Store[Int]` and `T: Store[Bool]`. A second one is an error when the program is linked or loaded (§13.1), never a silent choice. Bounds that no type can meet for this reason, such as `S: P[Int] & P[Bool]`, are an error where they are written. What the protocols refine and what `where` adds count too. Only arguments that can never be the same type clash: `P[T] & P[U]` and `P[T] & P[Int]` over parameters are allowed.
- A protocol may carry a `comptime` requirement (§10). It is evaluated for **every** conformance, hand-written or derived, so a conformance cannot skip the check.
- A conformance is as visible as its type and its protocol. The visibility of a conforming method limits only calls that name the method, so a `private` one may satisfy a `public` protocol.
- A conforming method's argument labels, receiver mode, parameter modes and error set (§9) must match the protocol requirement. Its `using` row may be a subset (§8.2) and its `@bounded` list no wider (§5.4). It must carry every `@nopanic`, `@without` and `@disjoint` that the requirement does, and may carry more. It is held to the requirement's `@stack` budget without repeating it (§12.7).

**Marker protocols** are compiler-known and **cannot be conformed to by hand**; the compiler derives them from a type's structure:

| Marker | Holds when |
|---|---|
| `Primitive` | the type is an integer, float or `Bool` |
| `Trivial` | §5.2 |
| `Copyable` | not move-only (§5.2) |
| `Discardable` | holds nothing `linear` (§5.8) |
| `Escapable` | holds nothing `nonescaping` (§5.8) |
| `Sendable` | may be **moved** (`sink`) to another thread or core. Holds when every field (and type argument, §5.8) is `Sendable`. Primitives, `StrConst` and `fn` pointers are. `Atomic[T]`, `RawCell[T]` and `MutSpan[T]` are when `T: Sendable`. `Span[T]` is when `T: Shareable`. **`Ptr[T]` and `MutPtr[T]` are not.** |
| `Shareable` | may be **read concurrently** from multiple threads or cores (required for `static`, §4.3). Holds when every field (and type argument, §5.8) is `Shareable`. Primitives, `StrConst` and `fn` pointers are. `Atomic[T]` is when `T: Sendable`, since any thread may take the value out. `Span[T]` and `MutSpan[T]` are when `T: Shareable`. **`RawCell[T]`, `Ptr[T]`, and `MutPtr[T]` are not.** |

So an atomic integer may be shared as it is, while an atomic **pointer** is neither, like the pointer in it: a lock-free list is shared by asserting the conformance on the type that wraps it, where the proof belongs.

Separating `Sendable` (safe to transfer sole ownership across cores) from `Shareable` (safe to read concurrently across cores) lets a type with single-threaded interior storage — such as an `Arena` (§12.5) or a `CellCounter` — be moved to another core (`Sendable`) while still rejecting concurrent sharing in a `static` or `Arc` (not `Shareable`). A library `spawn` demands `Sendable & Escapable` (`func spawn[T: Sendable & Escapable](_ value: sink T, ...)`), while a `static` or read-sharing `Arc[T]` demands `Shareable`.

- **`Sendable` and `Shareable` are the two markers that may be asserted.** A library type that guards a `RawCell` or raw pointer declares an `@asserted` conformance in its defining package — for example:
  - `@asserted extension[T: Sendable] Mutex[T]: Shareable {}` (`Mutex[T]` is already `Sendable` when `T: Sendable`)
  - `@asserted extension[T: Sendable & Shareable] Arc[T]: Sendable, Shareable {}`
  - `@asserted extension[T: Sendable, A: Sendable] Box[T, A]: Sendable {}`
  Each assertion is listed by `vestra audit --unsafe`, requires a `// Safety:` comment, and is a compile error in a module that forbids `RawMemory`.
- **Closures:** A non-`linear` closure value is `Sendable` (respectively `Shareable`) when every capture is `Sendable` (respectively `Shareable`) **and its body changes none of them**: it assigns no captured place, passes none `&` and calls no `inout` method on one. State that threads share is changed through `Atomic` or a lock, whose operations take `read`. A `linear` closure (§7.4) may change its captures and still be `Sendable`, since whoever runs it owns it exclusively. For any closure each capture is judged by **how** it is captured, and one failure is enough:

  | Captured | `Sendable` requires |
  |---|---|
  | by value (copied or moved in) | its type is `Sendable` |
  | by `inout` borrow (`nonescaping linear` only) | the place's type is `Sendable` |
  | by `read` borrow, captured capabilities included | the place's type is `Shareable` |

  Function-typed and `dyn` parameters demand these in their type: `@sendable nonescaping (T) -> U`, `@shareable nonescaping (T) -> U`, `dyn P & Shareable`. A bound joins them with `&` (§7.2).

### 7.4 Closures and generative branding

Closures are written `{ params => body }`. Parameter types and modes may be omitted when inferred from an expected function type, or written explicitly (`{ x: Int, t: inout Table => ... }`). How a closure captures is decided by the type it is checked against, never by an annotation in the closure:

- **An escaping closure captures by value** (copying implicitly copyable captures, moving the rest). It captures the place that its body names and no more: one that uses only `a.r` captures that field, which must then be one that may be copied or moved out (§5.7). An element `a[i]` counts as below, and a path that goes through a view, `!` or `?.` captures the place before that: `s[0]` of a `Span` captures `s`. It may outlive its scope, so it holds nothing borrowed: every capture must be `Escapable`. Every closure is escaping except one passed directly to a `nonescaping` parameter.
- **An escaping closure has its own type.** The type is anonymous and holds (§5.8) the captures inline, at their own size. Nothing allocates and nothing is hidden: size, `Sendable`, `Shareable`, `Copyable` and the rest follow from the captures, and a `capability struct` or a brand among them restricts the closure value as it would a struct. It is copied only by `copy`. Since the type has no name, a place for such a value is written in one of these ways:

  | Place | Written |
  |---|---|
  | A parameter | `func later[F: linear () -> Unit](_ job: sink F)` |
  | A field | `struct Job[F: () -> Unit] { let run: F }` |
  | A result | `func make() -> some () -> Unit` |
  | A local | `let f = { ... }`, or `let f: some linear () -> Unit = { ... }` to state the bound |

  A function-type bound implies `Escapable`, and one that is not `linear` implies `Discardable`. A local without a stated bound is not `linear`.
- **Closures of different types in one place** need a type that says so: an `enum` with a case for each, a protocol the program implements, or an `fn` with its state passed beside it.
- **Only a `linear` escaping closure may change its captures** (§7.3) or move out of them, so its bound must be `linear`. Any other can be called through a `read` borrow, and so called again while a first call is still running: in `both(f, f)` with `func both(...) { a({ b({}) }) }`, both calls would hold the same capture `inout`. State that must change lives in an `Atomic` or a lock, or is passed as an `inout` argument.
- **A `nonescaping` function value is two words**, the code address and the address of the captures, which stay in the frame that wrote the closure. So neither the value nor anything that holds it can be returned from the function that wrote the closure, or be used after the block that did (§5.4). There is no limit on their size. If the row contains `Suspend` there is a third word, the stack the call needs (§12.7). An `fn` type whose row contains `Suspend` declares a budget instead, `@stack(max: N)`.
- **A closure passed directly to a `nonescaping` parameter captures by borrow.** A captured place the body only reads is borrowed `read`; one it assigns to, passes `&` or calls an `inout` method on is borrowed `inout`. An element `a[i]` is captured as that element only if `i` is a constant; otherwise the whole of `a` is captured, since no element is known until the body runs. The borrows last as long as the function value: to the end of the call the closure is passed to, and longer if a result or thrown error bounded by it outlives the call (§5.4). They obey the Law of Exclusivity (§5.3) like any other argument: `forEach(xs.span(), { x => sum += x })` is legal, while `apply(&sum, { x => sum += x })` is an error because `sum` is accessed `inout` twice in one call. Nothing can be moved out of a capture, borrowed or owned, unless the closure is `linear` (below).
- **`nonescaping` closure parameters** may also receive and capture `nonescaping` views, because the function value is itself `nonescaping` and holds their sources (§5.4).
- **A suspending `nonescaping` function value stays where its stack need is known.** Only a parameter may hold one, or a local initialized from one. It may not be a field, element or payload, nor the result of a call, also where a type parameter or a row is filled in so. Its need would otherwise be missing from its caller's (§12.7). For the same reason, what holds one keeps it: the parameter or local is never assigned again after it is initialized, no parameter of such a type is `inout`, and such a local is not passed with `&`.
- **Using a `nonescaping` function value is exclusive.** Such a closure may change what it borrows, so calling it, passing it on, or capturing it is an `inout` access to the place that holds it, although nothing is written at the use and the parameter need not be `inout`. The access lasts as long as the call. So calling it repeatedly is legal, while `f({ f({}) })` and `both(f, f)` are exclusivity errors. A parameter or local that is itself a function value may be used however it is declared. One held in a field, element or payload may be used only where that place can be borrowed `inout`, so not through a `read` parameter or a `Span`: two such borrows could reach one closure. For the same reason the value cannot be copied (§5.2). A value of type `@shareable nonescaping (T) -> U` changes nothing (§7.3): using it is a `read` access, and it may be copied.
- A closure's capability row is the row of the function type it is checked against (§8.2), never the row of the place it is written. Where that row is a row parameter still to be determined, or there is no expected function type, it is the closure's body row (§8.2). Only a captured row (§8.2) lets a closure use capabilities of the place it is written.
- **`linear` closures run exactly once.** A value whose bound is `linear (T) -> U` (escaping), or whose type is **`nonescaping linear (T) -> U`**, is `linear` (§5.5):
  - An escaping `linear` closure captures every referenced place by value (including `linear` values) and may not capture a `nonescaping` view.
  - A **`nonescaping linear`** closure combines both properties: it cannot escape the call, must be invoked exactly once on every non-panicking path in the callee, captures places the body moves out of by move (ending the caller's binding, including `linear` values), and captures all other places by borrow (`read` or `inout`, including `nonescaping` views). This lets bracketed APIs such as `withDevice`, `withLock`, and `withArena` both borrow locals and consume outer `linear` tokens inside their callback.
  - In a `linear` closure's body, each moved-in capture is an owned local, mutable if the captured binding was a `var`. It may be moved out, and a `linear` capture must be consumed on every path, error paths included. Whatever remains is destroyed when the body exits.
  - Calling a `linear` function value consumes it, so the callee must be a place that may be moved from (§5.7) or a temporary. A `linear` function value cannot be called through a `read` or `inout` parameter, and cannot be discarded without a call.
  - A named function or a closure value that is not `linear` also meets a `linear` bound or type; the value is then consumed. A `linear` one never becomes ordinary.

```vestra
func runLater[F: linear () -> Unit](_ job: sink F) { job() }

func finish[const N: Int](_ loan: sink Loan[N]) {
    runLater({ _ = loan.retire() })     // `loan` moves into the closure, which must consume it
}
```

- **Generative branding (rank-2 `nonescaping` closures):** A `nonescaping` (or `nonescaping linear`) closure parameter may introduce a universally-quantified phantom type parameter `[Brand]`:

```vestra
public func withDevice(
    _ raw: RawDevice,
    _ body: sink nonescaping linear [Brand](Device[Brand]) -> Unit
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

### 7.5 Iteration (`for`) and ranges

- **Ranges:** `a..<b` (half-open, empty when `a >= b`) and `a..b` (closed, empty when `a > b`) over any integer type `T` are compiler-known `Trivial` values. Neither traps on construction or iteration.
- **`for` loops:** `for p in expr { ... }` accepts:
  1. a range (`a..<b`, `a..b`): binds each integer value in order (`@nopanic`);
  2. a fixed array `[N]T`, `Span[T]`, or `MutSpan[T]`: borrows each element `read` (or `inout` when written `for inout x in expr` over a mutable array or `MutSpan`), `@nopanic`, with no bounds traps. The loop holds the whole array or span with the same access until it ends, also between two rounds, so a body that changes the array must leave the loop before the next round;
  3. `MutChunks[T]` (§5.3 rule 5): yields each disjoint `MutSpan[T]` chunk in order (`@nopanic`);
  4. `for x in sink arr` over a fixed array `[N]T` (including linear elements, §5.5): moves each element into `x`, consuming the array; no `break`, `return`, `throw`, `try` or call that does not return may leave a consuming loop over a `linear` element type;
  5. any type conforming to the standard `Iterator` protocol (`protocol Iterator { type Element; inout func next() -> Element? }`): repeatedly calls `next()` until `nil`. (`for` over a `linear` iterator requires the iterator to be consumed after exhaustion.)

  In forms 3 to 5 the loop's variable owns what it is given, as a `sink` parameter does (§5.3 rule 3): `for c in chunks { c[0] = 1 }` may write through `c`, though not assign `c`. A `MutChunks` or iterator that is named in the header is held `inout` until the loop ends, so it must be a place that can be changed. A `sink` parameter is not one: the program moves it into a `var` first.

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

A capability is one of four kinds of type named in a `using` row:

| Kind | Example | Bound by | Passed as |
|---|---|---|---|
| **Built-in marker** | `RawMemory`, `Mmio`, `Asm`, `Extern` | `with RawMemory { ... }`, anywhere the module does not `forbid` it | nothing (erased) |
| **Capability struct** | `capability struct Sleep { private let token: Unit }`, `capability struct ThreadCtx` | `with Sleep = value { ... }` (`read`) or `with ThreadCtx = &value { ... }` (`inout`) | a hidden `read` or `inout` parameter; erased when zero-sized |
| **Protocol capability** | `protocol Alloc`, `protocol Log`, `protocol Rng` (`dyn`-compatible, §7.3) | `with Alloc = value { ... }` (`read`) or `with Rng = &prng { ... }` (`inout`) | a hidden `dyn P` (or `inout dyn P`) pair: calls through it are indirect |
| **Suspension** | `Suspend` only | nothing the program writes: the body of a fiber receives it (§12.7) | one hidden word |

- **Explicit declaration:** Only a built-in marker, `Suspend`, a `capability struct` (which is implicitly `unique`, §5.2), or a `dyn`-compatible protocol may appear in a `using` row. An ordinary `struct` cannot be used as a capability, so downstream `using` rows can never retroactively restrict an upstream `static` (§8.3).
- **Mutable capabilities (`using inout Cap`):** A capability struct or protocol capability may be requested `inout` (`func sim() using inout Rng`). It is bound with `with Rng = &place { ... }` (exclusive `inout` borrow of `place` for the block) or `with Rng = expr { ... }` over a non-`linear` temporary. This allows stateful capabilities — such as a safe `BufferLogger`, deterministic `Prng`, or test mock — to be written in modules that `forbid RawMemory`, with no `RawCell`. While `using inout Cap` is in scope, exclusivity (§5.3) applies just like an `inout` parameter; left-to-right evaluation (§5.6) allows sequential calls (`f(Rng.next(), Rng.next())`) without conflict.
- **Authority is possession of a value.** `with Cap = v` type-checks `v` against `Cap`. Who may discharge a capability struct or protocol capability is therefore whoever can obtain a value of it, which the type's visibility controls (§6.1): a `Sleep` with a `private` field can be minted only by its defining file.
- Inside a body with `using Cap` (or `using inout Cap`), the capability is in scope as a value named by its type (`Log.info(...)`, `Alloc.allocate(...)`, `Rng.next()`). Where an expression is expected the name alone is that value (a `dyn P` for a protocol capability), borrowed in the mode of the row, so it may be passed on: `helper(&Rng)`. It cannot be moved. Where a type is expected the name is still the type, and `static` members are reached through it as usual. Built-in markers and `Suspend` have no value to name.
- A `using` capability the body never uses is a warning, except for a capability struct that has no method and whose fields are all `private let`. It has nothing to use, and its entry in the row is what it is for.
- Where a hot path cannot afford indirect `dyn P` dispatch through a protocol capability, pass a monomorphized generic parameter `[A: Alloc]` instead.

### 8.2 Rows on functions, closures and generics

- `using Cap1, inout Cap2` declares required capabilities in the signature. A call is legal only where every capability in the callee's row is in scope with at least the required mode (an `inout` binding satisfies both `Cap` and `inout Cap`; a `read` binding satisfies only `Cap`).
- `with` is an expression (evaluating to its block's final expression) and binds lexically. A nested `with` of the same capability shadows the outer one for its block. `with Cap = place` borrows `place` `read` for the block; `with Cap = &place` borrows `place` `inout` for the block; `with Cap = expression` over a temporary owns it for the block (satisfies `read` or `inout`), so the temporary may not be `linear`. A view of a capability bound to a place is a view of that place (§5.4): it may leave the block while the place lives, and holds the place as the capability did. Over a temporary, it may not leave the block. The two words of a protocol capability (its `dyn P`) belong to the block itself, whatever is bound. So a view of them, such as `Span.of(Cap)`, may not leave it, nor may the result or error of a call that takes the capability if it may hold a view of a `nonescaping` value (§5.4). The `dyn P` that the bare name stands for is a copy of the two words, and may leave with the bound of the value.
- **Row polymorphism:** Higher-order functions abstract over unknown capability sets (including their `read`/`inout` modes) with a row parameter, declared `using C` in the generic list:
  `func forEach[T, using C](_ xs: Span[T], _ f: nonescaping (T) using C -> Unit) using C`
- **Rows are sets.** Order and repetition do not matter; combining `Cap` and `inout Cap` in one row produces `inout Cap`. An explicit row argument is written `using (...)`: `retry[using (Db, inout Log)](...)`, or `using ()` for the empty row.
- **Body row.** The body row of a closure literal is every capability its body needs (with the strictest mode needed) and does not bind itself: the row of each function, method and function value it calls, and each capability it names, except where an enclosing `with` inside the body binds that capability. A nested closure contributes nothing by being written, only by being called or by being passed to a function whose row then contains its capabilities.
- **Inferring a row argument.** A row parameter that is not given explicitly is determined by the call's arguments. For each parameter whose function type has the row `C`, or `C` beside named capabilities, a closure literal contributes its body row and any other function value its declared row, less the capabilities named beside `C` (at or stronger than the required mode). `C` is the union of the contributions. The arguments are then checked against the resulting types, and the call needs `C` in scope like any other row. A function type with two undetermined row parameters is an error at the call; write the arguments. A type parameter with a function-type bound (§7.2) takes part as if the parameter had that function type.

  ```vestra
  func retry[using C](_ times: Int, _ body: nonescaping () using C throws(DbError) -> User) using C throws(DbError) -> User { ... }

  try retry(3, { try getUser(7) })    // getUser is `using Db, Log`, so C is Db, Log
  ```

  Only closures are inferred. A declared `func` always writes its row, and what it calls must fit within it. An inferred row counts as written for `forbid` (§8.4).
- **Bounded rows.** `[using C: Shareable]` accepts only a row whose every entry is `read` and is a capability struct or a protocol capability known to be `Shareable`; a protocol is known to be if it refines the marker (`protocol Db: Shareable`). Built-in markers, `Suspend` and `inout` entries are excluded: a body that needs raw memory discharges it itself, and an `inout` capability has one user at a time.
- **Captured rows.** A closure literal passed directly to a `nonescaping` parameter may begin with `using (...)`, naming capabilities, or a row parameter, that are in scope where it is written:

  ```vestra
  runBoth({ using (C) => first() }, { using (C) => second() })   // each is `() -> Unit` to runBoth
  ```

  Each is captured as a `read` borrow of the capability, like any borrowed place, and lasts as long as those do (§7.4). The body may use it, and it adds nothing to the closure's own row. It is a capture for `Sendable` and `Shareable` too, so a row parameter crosses to another thread only if bounded by `Shareable`. Neither a built-in marker nor `Suspend` can be captured, nor any capability `inout`. An escaping closure cannot capture a row: it would outlive the `with`.
- **A smaller row fits a larger one.** Where a function type is expected, a function whose type differs from it only by requiring a sub-row (fewer capabilities, or `read` where the expected type provides `inout`) is accepted:
  - a named function used as a value;
  - any function value passed directly to a `nonescaping` parameter.

  Capabilities may be hidden parameters (§8.1), so this can need an adapter. In the first case the adapter is static code and in the second it lives in the caller's frame, so the conversion never allocates. Elsewhere, wrap the value explicitly: `{ x => f(x) }`. The rule applies to the value itself, not inside another type: a `Span` of functions, or a function type that takes one, must match exactly. A larger or stricter row never fits a smaller one.
- **`@interrupt` functions** (§12.3) have an empty row, and their bodies may discharge only `RawMemory`, `Mmio` and `Asm`. No capability struct or protocol capability can be bound inside one. This restricts the handler's own body: a function it calls may bind any capability whose value that function can obtain. So nothing reachable from a handler can require a capability that such a function cannot mint (one with a `private` field and no public source, §6.1). For a capability anyone can implement, such as a protocol, it gives no such guarantee.

### 8.3 Stored authority

A value may hold a capability value in a field — a `Box[T, A]` holds the allocator that will free it. Using such a value needs no row, because the authority arrived as an argument, visibly, in a type. Two rules keep this honest:

- A library type that holds an allocator names it in its type (`Box[T, A: Alloc]`, `Vec[T, A: Alloc]`), so local-reasoning question 1 is answered by the types on the line.
- A `static` or `const` may not hold, **at any depth** (§5.8), a value of a **`capability struct`**. Token authority cannot be parked where every function can reach it, in a wrapper or otherwise. Because `capability struct` is declared on the type itself (§8.1), this check is completely modular. A value that implements a **protocol capability** may be stored in a `static` (if `Shareable`), so a global container may hold its allocator; what protects such a capability is who can obtain the value, not this rule.

### 8.4 Capability bans (`forbid`)

A package manifest or module header may declare `forbid RawMemory, Mmio, Asm, Extern` (or any other capability type). In a module that forbids `Cap`, each of these is a compile error:

1. a `with` discharge of `Cap` (and, for `RawMemory`, an `@asserted` `Sendable` or `Shareable` conformance, §7.3);
2. `Cap` (in either `read` or `inout` mode) in the `using` row, written or inferred, of any function, closure or function type the module declares;
3. instantiating a row parameter with a row that contains `Cap`, binding or pinning an associated row (§7.3) to one, or capturing `Cap` in a closure (§8.2);
4. for `Extern`: declaring an `@extern` item or using any linkage attribute other than `@inline` (§12.3);
5. for `Asm`: declaring a `@naked` function, module-level `asm`, or a `@cpu` function (§12.3).

So a forbidden module can neither exercise the capability nor be handed it by a caller. This gives granular, macro-proof `#![forbid(unsafe_code)]` enforcement. Generic code and `derive` defaults that another package wrote are checked in **that** package: their discharges are that package's, and that package is trusted code. Forbidding a protocol capability bans binding and requiring it, not calling a method on a value of a type that happens to conform; `@without` (§8.5) excludes that too.

### 8.5 Promising not to use a capability (`@without`)

`forbid` limits what a module writes. It says nothing about what the functions it calls do. `@without(Cap)` on a function is a promise about the whole call: `Cap` is not used, however deep. `Cap` is any capability type, and several may be listed. The body may not contain:

1. a `with` that binds or discharges `Cap`, or `Cap` in the function's own row;
2. a call to a requirement of `Cap`, when `Cap` is a protocol, directly on a value or through a conformance;
3. a call to a function that is not itself `@without(Cap)`, or an indirect call, unless the function type (`@without(Cap) (T) -> U`) or the protocol requirement is so marked;
4. destruction of a value whose `deinit`, or that of anything it holds, is not `@without(Cap)`; a value of abstract type counts as such unless it is known `Trivial`.

So an audio callback marked `@without(Alloc)` neither allocates nor frees through `Alloc`, and the drop of a `Box` inside it is an error. The attribute is part of the signature and of a function type; a marked function fits where an unmarked one is expected, never the reverse. A conforming method must carry each `@without` its requirement does. Compiler-known operations that use no capability are allowed. On an `@extern` declaration the promise is trusted, not checked. A type that hands out memory without conforming to `Alloc` is not seen by `@without(Alloc)`: the promise is about the named capability, not about a behaviour. Neither `@without` nor `@nopanic` passes through a higher-order function by itself: there is no parameter that stands for "as the argument is", as `using C` and `throws E` are for rows and errors. A combinator needs a marked version for each promise.

---

## 9. Errors and optionals

- **Typed errors only:** `throws(E)` is sugar for returning `Result[T, E]`, whose cases are `ok(T)` and `err(E)`. Calling a `throws(E)` function without `try` yields `Result[T, E]` directly (which may be matched, inspected, or converted with `.mapError(...)` — never silently discarded, §7.1). There is no untyped `throws`. Methods may throw like any function.
- `try expr` propagates the error (early return); `try? expr` converts to `T?`; `try! expr` panics on error. `try` and its variants are operators on a `Result`, and take the **whole expression to their right** (§14). So `try f().mapError(...)` transforms the error and then propagates it, while using the value goes outside: `(try f()).field`, `(try a()) + b`.
- `do { ... } catch pat { ... }` handles errors inline (as statement or expression). A `try` or a `throw` in its body, and not inside a closure written there, goes to the clauses of the innermost such `do`. Its error set `E` is the union of the sets of every `try` and `throw` inside it that no inner `do` or closure handles. A `throw` there has no type from the function to take, so an error is written with its type: `throw T.case`, not `throw .case`. Multiple `catch` clauses are matched top-to-bottom like `match` arms against `E` and must be exhaustive over `E` (a final `catch let e` or `catch` handles all remaining cases; an unmatched error is a compile error). Outside the body of any `do`, a `throw` returns the error from a `throws(E)` function or closure, including from a `match` arm, and from a `catch` handler that no other `do` holds. What is thrown is a struct, enum or primitive, as what `throws(...)` names is. Nothing unmatched passes on from a `do`: to leave the function from inside one, throw again from a clause.
- **Error sets.** `throws(A | B)` lists every type of error a function can fail with. Like a row it is a set: order and repetition do not matter, and equal types collapse, including after instantiation. `throws(Never)` is the empty set, and the same type as no `throws` at all. Whether a call without `try` yields `T` or `Result[T, E]` depends on the signature as written where the call is checked: `throws(E)` with an abstract `E` gives a `Result`, even if `E` is later instantiated as empty. Where the call itself fixes `E` as empty, as when `forEach` is given a closure that cannot fail, it yields a plain `T` and needs no `try`. `Result[T, Never]` has the layout of `T`, so nothing is paid for it.
  - **Widening.** `try` and `throw` accept an error whose set is contained in the one they propagate to. This is the only place an error changes set, it never wraps or converts a value, and the target set is always written on the function or formed by the `do`.
  - **Members are named types** (a struct, enum or primitive, with its arguments), never a tuple, array, `some P` or `dyn P`, and are told apart by type. A set of two or more can be named only in `throws(...)` and as the error argument of `Result[T, A | B]`. A value of one, such as `e` in `catch let e`, may be bound, moved, matched, thrown and put in a `Result` whose set contains its own. It cannot be a struct field or fill an ordinary type parameter. A linear one is consumed like any enum, by `match sink`. Its layout is unspecified (Tier V). It holds (§5.8) each member, so it is `linear` if one is.
  - **Matching.** `T(p)` matches an error of member type `T` against the pattern `p`: `DbError(.timeout)`, `Cancelled(let c)`. `let e` takes whatever is left, and so does a clause with no pattern. `T(p)` is allowed for a set of any size, so adding or removing an error does not disturb the other clauses; where the set as written has a single member, its patterns may also be used bare. For an error with no fields that is `Cancelled()`, a struct pattern, while in the form `T(p)` something must stand for `p`: `Cancelled(_)`. An unguarded `T(p)` whose `p` always matches removes `T`, and `e` in a later clause has the set that remains. A clause left with nothing to match by an instantiation is not an error. So handling one error and passing on the rest is explicit:

    ```vestra
    do { try fetch(id) }                     // throws(DbError | Timeout)
    catch Timeout(let t) { cached(id) }
    catch let e { throw e }                  // e: DbError
    ```
  - **Error-set parameters.** `[throws E]` abstracts over a set, may be bounded by markers that every member must satisfy (`[throws E: Discardable]`), and may be used only in `throws(...)`, in `Result` and as an argument to another. It is inferred as a row is (§8.2): each closure literal contributes the errors its body lets out, any other function value its declared set, less the members written beside `E`, and `E` is the union. An explicit argument is written `throws (A | B)`, or `throws ()` for the empty set. Removing a member from an abstract `E` leaves `E`. Since `E` may turn out to contain a type written beside it, a `T(p)` clause takes every `T`, whichever side it came from. A clause may also name a concrete type that is not written beside `E`: `catch Cancelled(let c)` on `throws(E)` handles that error if `E` turns out to contain it, and is dropped by an instantiation where it does not. The clause is type-checked once, in the generic body, like the rest of it, whether or not any instantiation keeps it. Within the clause the type is known to be a member of `E`, so `throw c` is legal. `.mapError` exists only where the `Result` has a single error type; for a set, use `do`/`catch`.
  - **A smaller set fits a larger one** where a function value is expected, in the same two cases as a smaller row (§8.2). This adapter also rebuilds the returned `Result` in the larger layout, so it is not free. A conforming method's set must equal its requirement's.
  - An ordinary type parameter used as `throws(E)` still stands for one error type.
- **Optionals:** `T?` (`Optional[T]`) is the only form of absence. Its cases have no names: `nil` is the pattern and the value for the empty one. As a value it takes its type from the context, and without one it is an error: `let x = if c { a } else { nil }` needs `let x: Int? = ...`. `if let` opens the other, and so does a pattern followed by `?` in a `match`: `case let v?:` binds what is inside, and `case 0?:` compares it. `case let v:` binds the `Optional` itself. A `T` converts to `T?` where `T?` is expected. There are no implicit numeric or user-defined conversions; the other implicit adjustments are a literal adopting its context type, forming a `dyn P` view, reading a `MutSpan` as a `Span`, converting a named function or non-capturing closure to `fn(...)` (§7.3), and using a function where a larger row (§8.2), a larger error set or a `linear` function type (§7.4) is expected. Supports `??` (short-circuiting; the right side has the type inside the optional, so it is no `T?` where the left one is), `?.`, `if let`, `if inout`, `while let`, `while inout`, postfix `!`, `.take()`, `.put(...)` and `.replace(...)`.
  - **Through `?.`.** `a?.b` and `a?.f()` are `nil` when `a` is. What they give is an Optional, and a field or result that is one already is not wrapped again: with `var v: Int?`, `s?.v` is an `Int?`, as a method that returns `Int?` gives through `?.`. Whether it is one is read where the expression is checked, so a member of a type parameter's type `T` gives `T?`, also where `T` stands for an Optional.
  - `try` does not apply through `?.`: what a throwing method gives there is an Optional of a `Result`, which is opened first (`if let r = a?.f() { let x = try r }`).
- **Niche optimization:** `Ptr[T]?` and `MutPtr[T]?` are guaranteed one machine word (null = `nil`), ABI-compatible with C `T*`. So is an optional function pointer, `(fn(...) -> ...)?`, and `(@interrupt fn)?`. For any other `T?` or enum the compiler may keep the tag in bit patterns that a payload never has. It promises no such size, and never uses bits inside a `RawCell` or an `Atomic`, which can change while the value is borrowed `read`, nor padding, nor any other bits that a valid payload leaves undetermined.
- **`panic`:** Terminal, no unwinding, no `deinit`s. A program has exactly one `@panic_handler` function, its own, the one that the manifest's `panic` chooses (§13.2), or that of the target's system (§13.3); zero or two is a link error, and a dynamic library with a Vestra interface has none (§13.1). The handler receives the file and line, where the file is the name of the package, `/`, and the path within the package with `/` between its parts, on every host, and must be `@nopanic` (§9.1) so that a panic cannot recurse: `@panic_handler @nopanic func onPanic(_ file: StrConst, _ line: UInt32) -> Never`, under any name.

### 9.1 Traps

A trap is a `panic` the language raises. This is the complete list:

| Trap | Profiles |
|---|---|
| Integer overflow of `+ - *`, unary `-`, `MIN / -1`, `MIN % -1` | all |
| Shift amount out of range | all |
| Division or remainder by zero | all |
| `x.to[T]()` out of range | all |
| An integer stored in a `@bits(N)` field that does not fit in `N` bits (§6.3) | all |
| Array or span index out of bounds | all |
| `split(at: i)` with `i` outside `0...count`; `chunks(n)` with `n <= 0` | all |
| Postfix `!` on `nil`; `try!` on an error | all |
| `slot.put(v)` on an occupied slot | all |
| `Atomic` ordering held in a variable that the operation cannot carry | all |

Nothing else in safe code traps, and no trap depends on the build profile.

**Stack exhaustion** is not a trap, because the panic handler would need the stack that has run out. It is a fault, and never a silent overwrite:

- The compiler makes every function touch its frame in address order, in steps no larger than the target's guard size, before using any of it. So a frame of any size reaches the guard region before anything beyond it. (`@naked` functions are the author's responsibility, under `Asm`. A suspending function on a fiber's stack needs no guard: its use is computed beforehand, §12.7.)
- Whoever creates a stack (a boot stub, a kernel, a thread library) owes an inaccessible region of at least the guard size below it, unless it is a fiber's stack (§12.7). This is a condition of §15, like the obligations of §12.1.
- What follows the fault is decided by the fault handler, which needs a stack of its own. `@nopanic` does not promise that the stack suffices. `vestra audit --stack` lists each function's frame size, the worst-case depth of every function whose calls are all direct and not recursive, and for each suspending function its stack need, the chain that causes it and the largest locals in it.

**`@nopanic`.** A function marked `@nopanic` is checked to be unable to trap or panic. Its body may not contain any potentially-trapping operation in the table above, a call to `panic`, a call to a function that is not itself `@nopanic`, or destruction of a value whose `deinit`, or that of anything it holds, is not `@nopanic`. Destruction counts wherever it happens: at scope exit, of a temporary, or by assignment over a live value. A value of abstract type counts as not `@nopanic` unless it is known `Trivial`. Statically non-trapping forms are permitted: indexing a fixed array `[N]T` by a compile-time constant in `0..<N`, dividing/taking remainder by a non-zero compile-time constant (other than `-1` on signed integers), shifting by a compile-time constant in `0..<T.bitWidth`, `x.to[T]()` where every value of the type of `x` fits `T` on the target, such as `UInt8` to `UInt64`, and storing in a `@bits(N)` field a value that is seen to fit: one of a type with no more than `N` bits and the same signedness, a read of a `@bits` field of the same signedness that is no wider, or, for unsigned integers, `e & C` with a constant `C` below `2^N`, or `e >> K` with a constant `K` that leaves no more than `N` bits. For dynamic indexing without traps, use `span.get(i) -> T?` (for `Copyable` `T`), the compiler-known closure accessors `span.withElement(at: i, _ f: nonescaping (T) -> R) -> R?` and `mutSpan.withMutElement(at: i, _ f: nonescaping (inout T) -> R) -> R?` (which borrow or mutate any `T`, including move-only or large types, without copying; the call has the row and error set of `f`, and is `@nopanic` exactly when `f` is), or `for` over ranges, arrays, and spans (§7.5), alongside `&+`/`&-`/`&*`, the checked and saturating operations (`dividingChecked` and `remainderChecked` for a divisor known only at run time), `.toChecked`, `.toSaturating`, `if let`, and `??`. An indirect call is allowed only through a function type written `@nopanic (T) -> U` (or `@nopanic fn(T) -> U`) or a protocol requirement marked `@nopanic`. The attribute is part of the signature and of a function type, and a `@nopanic` function fits where an unmarked one is expected, never the reverse. It is required on the `@panic_handler` (§9), and optional everywhere else, including `@interrupt` handlers.

---

## 10. Compile-time execution and reflection

Vestra has **no macro system**. Compile-time programming has two layers:

1. **Pure `comptime` evaluation:** `const` declarations, `comptime { ... }` blocks, `comptime func`, and `comptime { assert(...) }` run in a deterministic, sandboxed compiler interpreter with no I/O, no clock, and no unsafe capabilities. What runs there is owned by the rules of §5 as what runs later is. The one exception reads a build input: `embedBytes("path")` is the contents of a file as an `[N]UInt8`, and `embedSize("path")` is `N`. The path is a literal, relative to the package root and unable to leave it, and the file counts as part of the source, so it must exist even where only an inactive branch names it: `static font: [embedSize("font.bin")]UInt8 = embedBytes("font.bin")`.
   - It computes with the **target's** semantics (pointer width, integer widths, IEEE-754 floats evaluated in software), so a result never depends on the host. A `NaN` that arithmetic or a conversion makes at compile time is the same quiet `NaN` everywhere: the bits `0x7FF8_0000_0000_0000` in `Float64` and `0x7FC0_0000` in `Float32`.
   - It has a step budget (`comptime-steps` in the manifest, default 1,000,000 steps per top-level evaluation). Exceeding it is a compile error naming the evaluation. So is a call nested more than 2,000 deep, on every compiler and host.
   - A `comptime func` has an empty capability row and may call only other `comptime func`s. (A reflective default, below, is written the same way and is not bound by this.) Anything that cannot be evaluated is a compile error, never a warning. Unless its signature involves `Type` or `Field`, ordinary code may also call it at run time.
   - **Leaving a block.** A `comptime` block may not contain a `return`, `break`, `continue`, `throw` or `try` that leaves it. A `try` or `throw` caught inside it is fine. A branch of `comptime if` or `comptime match` is ordinary code, and may contain all of them.
   - **No `deinit` runs at compile time.** A value that has one may be made there and be part of what the evaluation gives. An evaluation that would destroy such a value, or write over one, is a compile error.
   - **The standard protocols** (§7.3) work at compile time as at run time: `==` calls `eq` there too. A method that the compiler provides may be called if everything it calls may. One written by hand must be declared `comptime func`, which a conformance may do whatever its requirement says; without that, using it or its operator at compile time is an error. In generic code this is judged for the types it is evaluated with, so a `comptime func` may use `==` over `[T: Eq]`.
   - **A requirement of any protocol**, called at compile time, runs what the type it is called on has for it, as at run time. That method must be a `comptime func`, by the same rule. The protocol's default runs only for a type that has no method of its own. So a generic `comptime func` may call such a requirement, judged for the types it is evaluated with.
   - **An assertion always runs.** A `comptime { assert(...) }` at module scope runs once. One in a generic body, or over a `const` generic, runs for **every instantiation**, whether or not its value is used and at every optimization level.
2. **Read-only reflection and `derive`:** At compile time, `Type.of(T)` yields a `Type` value (shape below). `derive(P) for T` makes `T` conform to `P` (or conditionally for generic types: `derive[T: Eq](Eq) for Pair[T]`). There are two kinds:
   - **`Eq`, `Hash`, `Clone` and `Ord`** are provided by the compiler, for structs and enums whose field and payload types all conform to the same protocol (§7.3). Since `Ord` and `Hash` refine `Eq`, a type that derives one of them needs `Eq` too, derived or written. Fields and payloads are taken in the order declared. `==` stops at the first difference, and two enum values are equal if their cases and payloads are. `<` and its relatives are decided by the first part of which one side is less than the other; cases rank by raw value if they have one and else in the order declared, and a payload counts only between equal cases. `Hash` takes the case first, as its raw value in the raw type or else its position from 0 as an `Int`, and `Clone` clones each part.
   - **Any other protocol** is derived through the reflective defaults it provides, each a `comptime func` with a body (below), and only for a struct. Its field types need not conform to it, but the body must type-check for each of them.
   - Fixed arrays `[N]T`, tuples and optionals conform to each of `Eq`, `Hash` and `Clone` whenever their elements conform to that one, without a `derive`; writing one for them is an error. They are never `Ord`. An array or tuple is hashed element by element, and an optional as an enum whose empty case is at position 0. So array-backed kernel state can be cloned and hashed in host state-space checkers. A table over `MutSpan` fields is move-only and cannot be cloned; a table meant for both homes is written over a `Store[T]` protocol parameter (§7.2), instantiated with spans in the kernel and arrays on the host.
   - A derived conformance is visible wherever the type and protocol are, across modules.
   - **`derive` gets no access its author lacks.** `derive(P) for T` is never legal for a `@repr(union)` type, whose fields cannot be read without `RawMemory`. It is otherwise legal only where every field of `T` is visible at the `derive` declaration. So a type with a `private` field can be derived only in its defining file, and a driver cannot derive `Clone` for a model's handle. `derive(Clone)` for a `unique` or `linear` type is rejected everywhere.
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
| `.view` | `Span`, `MutSpan`, `MutChunks`, `Str`, `StrConst` | `.element` |
| `.cell` | `RawCell` | `.element` |
| `.atomic` | `Atomic` | `.element` |
| `.function` | function types, `fn`, and a closure's own type, whose captures are not listed | |
| `.fiber` | `Fiber` | |
| `.errors` | an error set of two or more, as the payload of a `Result` case | `.members` |
| `.existential` | `dyn P` | |

Every type also has `.name: StrConst`, `.size: Int`, `.alignment: Int` and `.kind`; one that another image exports by name only has just the first (§13.1). A name does not identify a type across images (§13.4). `.fields` and `.cases` are compile-time arrays; `.count` on `.array` has type `Int`; each `Field` has `.name: StrConst`, `.type: Type`, `.offset: Int` and `.size: Int` in bytes, the offset being from the start of the whole struct, tuple or enum value, and `.bitOffset: Int` and `.bitSize: Int`. For a `@bits` field only the last two are defined, and using the others is a compile error; bits are numbered from the least significant. `Type.of(T).field("name")` is the `Field` of that name, or a compile error, so an offset is asserted in one line: `comptime { assert(Type.of(Regs).field("ctrl").offset == 0x10, "layout") }`.

- **Shape is public; values are not.** Reflection lists **every** field, `private` ones included, so a check cannot be evaded by hiding a field. It gives names, types and layout only. Of a type that another image exports by name only, it gives the name (§13.1).
- Reading a field of a value reflectively (`self[f]`, or `other[f]` of the same type), and building a value field by field (`Self.make({ f => ... })`), are legal only inside a reflective default adopted by `derive`, where the `derive` site's visibility rule has already been applied. These two operations are defined for records other than unions.
- **The walk** of a reflective default is `for f in Type.of(Self).fields { ... }`, with the field list written there and not taken from a variable, or the closure given to `Self.make`. The body of the default is written out for each type that adopts it, and the body of a walk once for each field, in the order declared. In each copy `f` is a constant, and it alone may stand in `self[f]` or `other[f]`, which may be read or lent `read`, but not moved out of, assigned or lent `inout`. In a `for`, `continue` goes on to the next field, `break` ends the walk and `return` returns from the function. Each copy is checked with its field's own type; a `comptime if` or `comptime match` on that type keeps only the branch taken, and the others are not checked for that field. Whether a statement can be reached (§5.7) is judged on the body as written, not on the copies, and for moves the body counts as that of a loop. The closure given to `Self.make` is `nonescaping`, gives a value of its field's type, may not throw, and may run again, so it cannot move out of what it captures. Where the field's type is known `Copyable`, the value may view what a captured view views, and that is then part of the bound of what `Self.make` gives (§5.4). It may not view a captured place itself: take the view before the call. Each copy is also checked for views, moves and borrows with its field's own type, and with the adopting type for `Self`. Apart from the walk it is an ordinary function that runs when the program does, and may call what is not `comptime`.
- **`assert(condition, message)`** is a compile-time operation. A failed assertion is a compile error carrying the message and naming the instantiation.

### Conditional compilation (`cfg` and `@when`)

- `cfg` is a `comptime` constant exposing `.arch`, `.os`, `.endian`, `.pointerBits`, `.profile`, plus manifest-declared `cfg.has("feature")` and `cfg.option("key")`.
- `@when(predicate)` gates declarations and imports, module-scope `comptime` blocks and module-level `asm` included; `comptime if` / `comptime match` branch statements/expressions.
- **A whole file.** `@when(predicate)` before a file's `module` line gates the file: it means what writing it on each import and declaration of the file would, and a `@when` inside the file is nested within it. The predicate is checked as that of a branch is, even where the file declares nothing. In a package the file is still one the manifest lists, and still names its module (§6.1). Its `forbid` header covers the module for every target, gated in or not (§8.4), and the types it names are resolved in the file's own configuration, with the file's imports active. A module whose files are all gated out declares nothing, and may still be imported.
- **Every branch is parsed, name-resolved and type-checked — against its own configuration.** A guard is built from comparisons of `cfg` fields and options with constants, `cfg.has`, `&&`, `||` and `!`. The manifest of the package that contains the branch, not that of the program being built, lists the package's targets, each fixing `arch`, `os`, `endian` and `pointerBits`, its features, and the values each option may take. An inactive branch is checked against **one** configuration, chosen the same way by every compiler:
  1. It must satisfy the branch's guard and every enclosing guard. An `else` branch, or a later `match` arm, has the negation of the guards before it.
  2. Features, options and the profile that no such guard mentions keep their active values.
  3. Among those that remain, the active target is tried first, whether or not this manifest lists it, then the others in manifest order; for each target, the features that a guard mentions in manifest order, each off before on, then such options in manifest order, each through its values in order, then the profile, `debug` before `release`. What is named earlier here varies slowest.
  4. Other packages are seen as they are for that target, with their active features and options. One that is known only by an interface file (§13.2), and has none for that target, may not be referred to in the branch.

  A branch that none of these configurations satisfies is a compile error: it could never be built. This check stops branches from rotting; it does not prove that every combination compiles. An inactive branch gets every check of names, types, rows and errors, but not those that follow the control flow of the whole function: initialization, moves, borrows and stack needs (§5, §12.7). `vestra check --all-targets` checks the package once for each listed target as if that were the active one, with all checks. Only the active branch is lowered. Sizes, alignments and `comptime` assertions in it are computed for the target of its chosen configuration. Only the text of `asm` templates is left to the build that activates the branch. A reference to a declaration that a branch's configuration lacks is an error naming that configuration.

---

## 11. Fixed arrays and portable SIMD (`[N]T`)

`[N]T` is both the fixed-size array and the portable SIMD vector type (`N: Int`, `N >= 0` at compile time):

- Array literals `[a, b, c]` and repeat literals `[val; N]` (`val` must be implicitly copyable or a `const`, and is evaluated once, whatever `N` is).
- **A repeat literal of values that are not copied.** `val` may have any other type if it is an expression that can be evaluated at compile time (§10). It is then evaluated anew for each element, and nothing is copied. So a table of locks or atomics needs no list: `static slots: [504]Slot = [Slot.empty(); 504]`, where `Slot.empty` is a `comptime static func`.
- Bounds-checked indexing `a[i]` (traps on out-of-bounds). A constant index outside a length that is known where it is written is a compile error.
- **Explicit wrapping on integer lanes.** On integer `[N]T`, lane-wise arithmetic is written with the wrapping operators `&+`, `&-`, `&*` and `.shiftedWrapping(left:)` / `.shiftedWrapping(right:)` (taking an array of `N` amounts of any one integer type, one for each lane and modulo the element width: `v.shiftedWrapping(left: [3; 4])`). Plain `+`, `-`, `*`, `<<`, `>>` on an integer vector are compile errors naming the wrapping forms, so a vector line never hides a wrap or a per-lane check. Lane-wise `/` and `%` trap if any divisor lane is zero (or on `MIN / -1`, `MIN % -1` for signed lanes). Float lanes use `+ - * /`.
- For numeric `T`, `[N]T` supports portable lane-wise arithmetic/logic (`&+ &- &* / % & | ^` on integers, `+ - * /` on floats, plus `.shiftedWrapping`), the lane-wise comparisons `a.laneEq(b)`, `laneNe`, `laneLt`, `laneLe`, `laneGt` and `laneGe` yielding `[N]Bool`, branch-free `select(mask, t, f)`, reductions (`.sum()`, `.min()`, `.max()`), and `v.shuffle[[3, 2, 1, 0]]()`, whose lane `i` is lane `I[i]` of `v`. Its declaration is `func shuffle[const M: Int, const I: [M]Int]() -> [M]T`; `M` comes from the list, and a position outside `0..<N` is a compile error. Target-specific exotic instructions live in `@when`-gated library functions using `asm`.
- **Reductions.** `.sum()` wraps on integers. On floats it adds the lanes in order, starting with lane 0, since the compiler never reassociates (below). The sum of a `[0]T` is 0. `.min()` and `.max()` need `N > 0`, which is judged at each instantiation, and are a compile error otherwise. On floats they are the `minimum` and `maximum` of IEEE 754: `NaN` if any lane is `NaN`, with `-0.0` below `0.0`, so the order of the lanes does not matter.
- **Saturating lanes.** On integer `[N]T`, `a.addingSaturating(b)` and `a.subtractingSaturating(b)` clamp each lane to `T.min` and `T.max`, as on a `T` (§4.1). Both are `@nopanic` and may be used in `comptime`.
- **`select`** takes lanes of a numeric type or `Bool`, and no other.
- **`==` compares whole arrays.** `[N]T` conforms to `Eq` when `T` does, and `a == b` is a `Bool`, as it is for every other type and in generic code. Arrays do not conform to `Ord`, so `<` on two arrays is an error naming `laneLt`.
- **One layout, whatever the use.** `[N]T` is `N` contiguous elements with the alignment of `T`, exactly like a C array, and `[N]Bool` is `N` bytes. Holding one in a vector register is an optimization that never shows in a size, an alignment or an ABI. A buffer that needs vector alignment asks for it with `@repr(align(N))` on a struct. The C ABI's own vector types are not expressible.
- **Fused multiply-add is written, never inferred.** `a.mulAdd(b, c)`, on floats and float lanes, computes `a * b + c` with one rounding, in software where the target has no instruction for it. The compiler never fuses, reassociates or otherwise changes the result of `+ - * /` on floats.

---

## 12. Systems programming, atomics, and FFI

### 12.1 The four unsafe capabilities

| Capability | Gates |
|---|---|
| `RawMemory` | `Ptr`/`MutPtr` dereference, `offset`, `byteOffset`, `cast`, `Ptr.fromAddress`, `Span.raw`/`MutSpan.raw`, unchecked indexing, reading a `@repr(union)` field |
| `Mmio` | Volatile load/store intrinsics (`volatileLoad`, `volatileStore`) |
| `Asm` | Inline `asm` blocks, `@naked` functions |
| `Extern` | Calling `@extern` foreign functions; `asFunction`; declaring `@extern` items and linkage attributes (§8.4) |

Every `with` discharge of an unsafe capability is audit-visible (`vestra audit --unsafe`) and requires a `// Safety:` comment.

**Raw pointers.** `Ptr[T]` and `MutPtr[T]` are non-null addresses. There is no dereference operator: storage behind a pointer is reached through a raw view, or through six whole-value operations. All of them require `RawMemory`.

| Operation | Effect |
|---|---|
| `Span.raw(p, count: n)` | a `Span[T]` over `n` values at `p` (`Ptr` or `MutPtr`) |
| `MutSpan.raw(p, count: n)` | a `MutSpan[T]` over `n` values at a `MutPtr` |
| `p.load() -> T` | copies the value out; `T: Copyable` |
| `p.store(v)` | assigns over the value at a `MutPtr`, destroying the old one; `T: Discardable` |
| `p.initialize(v)` | writes `v` (`sink`) to a `MutPtr` location that holds no value; destroys nothing |
| `p.take() -> T` | moves the value out of a `MutPtr` location, which then holds no value |
| `p.loadUnaligned() -> T` | as `load`, at any address; `T: Trivial` |
| `p.storeUnaligned(v)` | writes `v` to a `MutPtr` at any address; `T: Trivial` |

A single object is the element `[0]` of a one-element raw view, which can be borrowed `read` or `inout` like any element. The view's bound is given in §5.4, so it cannot outlive the discharge except as that section allows. Every `T` stored through a pointer is `Escapable`. A `linear` value goes in with `initialize` and comes out with `take`; the compiler does not track what raw storage holds, so consuming it is the author's contract. 

**Deriving pointers.** `p.offset(by: n)` moves by `n` elements, `p.byteOffset(by: n)` by `n` bytes, and `p.cast[U]()` changes the element type. All need `RawMemory`. The result belongs to the same allocation as `p` and may be used only within it; an offset that leaves it, other than to one past its end, is undefined behaviour. Pointers of one type, and optional ones, compare with `==` and `!=` by address; this needs no capability and does not expose the address. `Ptr.fromAddress(a)` is for addresses that come from outside: hardware, page tables, a system call. Its result may be used for any storage whose address the program has exposed through `.address` or `.baseAddress`, or that the program did not allocate. The compiler must assume more about such a pointer, so derived pointers optimize better, and a target with tagged pointers can support only those. The caller of `fromAddress` owes a **non-zero** address at that call, since a zero pointer stored in a `Ptr[T]?` would read as `nil`; passing zero is undefined behaviour.

The author of a `RawMemory` **or `Mmio`** discharge owes all of the following, at every access through a pointer, raw view or volatile intrinsic. Breaking any of them is undefined behaviour. `Mmio` is therefore no safer than `RawMemory`: a module that forbids only one of them has no memory-safety guarantee.

1. **Valid:** every byte accessed is mapped, live storage of one allocation, `static` or hardware region. A pointer into a `RawCell`, or made from a view's address, is dead once the owner is moved or destroyed.
2. **Aligned** to the alignment of `T`, except for `loadUnaligned` and `storeUnaligned`.
3. **Initialized:** a read, `load` or `take`, including a read through a raw view, finds a valid value of `T` there. A raw view may cover storage that holds none, such as a `@noinit` static, if each element is written before it is read. Assigning an element destroys the old one, so a type with a `deinit` is first written with `initialize`.
4. **Not stolen:** nothing writes storage that safe code holds immutable or borrowed `read`, or touches storage that safe code holds borrowed `inout`. While a `MutSpan.raw` or a writing operation has access, nothing else accesses the same storage; while a `Span.raw` has it, nothing writes it. Atomic operations on an `Atomic` are exempt from this whole obligation, and writes to the contents of a `RawCell` (§12.4) from its first sentence. Accesses from other cores or devices are atomic, volatile, or ordered by synchronization. A minted view that is returned has access for as long as the caller's view lives, and nothing the caller does is an excuse for overlap: it may pass the view and the object it came from to one function, which cannot tell that they are related. So the author of a `@disjoint` function (§5.4) must ensure that its result overlaps nothing else that is handed out while it lives, and a `Span` minted from a `read` receiver must not cover storage that anything may write meanwhile.

**Layout, and atomics over existing memory.** `RawCell[T]` has the size, alignment and layout of `T`. `Atomic[T]` has the size and bit layout of `T` and an alignment **equal to its size**, which on some targets is stricter than `T`'s. So an existing word is viewed atomically by making a `Ptr[Atomic[T]]` with `p.cast[Atomic[T]]()` and taking a one-element `Span.raw`; atomic operations work through a `read` borrow. For as long as any agent uses that view, every access to those bytes is atomic and of the same size, apart from accesses ordered wholly before or after all of them.

### 12.2 Atomics and volatile intrinsics

- `Atomic[T]` is compiler-known for target-supported lock-free primitives (`UInt8`..`UInt64`, `Int8`..`Int64`, `UInt`, `Int`, `Bool`, `Ptr[U]`, `MutPtr[U]`, `Ptr[U]?`, `MutPtr[U]?`, plus `[2]UInt` on targets with a double-word compare-and-swap — compile/link error if unsupported, never a silent lock).
- `enum MemoryOrder { case relaxed, acquire, release, acqRel, seqCst }`. Default is `.seqCst`. Invalid operation/ordering pairs (e.g. `load(order: .release)`, `store(v, order: .acquire)`, `failure > success` in CAS) are compile errors when the ordering is a constant, however it is written (`.release`, `MemoryOrder.release` or a `const`), and trap when it is held in a variable (§9.1).
- `compilerFence()` emits no instruction and takes no ordering. The compiler moves no memory access of any kind across it. It orders nothing for other cores or devices.
- `atomicFence(order)` orders the surrounding atomic and ordinary accesses for other cores, as the memory model below defines. It takes `.acquire`, `.release`, `.acqRel` or `.seqCst`; `.relaxed` is an invalid ordering. It does not order device accesses.
- Operations: `load`, `store`, `exchange`, `fetchAdd`/`Sub`/`And`/`Or`/`Xor`, `compareExchange`, `compareExchangeWeak`, plus `atomicFence(order)` and `compilerFence()`. Integers have them all, and `fetchAdd` and `fetchSub` **wrap**, never trap. `Bool` has all but `fetchAdd`/`Sub`. Pointers and `[2]UInt` have only `load`, `store`, `exchange` and the two compare-exchanges. On an `Atomic[T]` they are:

  ```vestra
  func load(order: MemoryOrder = .seqCst) -> T
  func store(_ value: T, order: MemoryOrder = .seqCst)
  func exchange(_ value: T, order: MemoryOrder = .seqCst) -> T       // the old value; every `fetch` likewise
  func compareExchange(expected: T, desired: T, success: MemoryOrder = .seqCst, failure: MemoryOrder) -> (Bool, T)
  ```

  `compareExchangeWeak` has the signature of `compareExchange`, and may also fail when the values are equal. The result says whether `desired` was stored, and gives the value that was found. If `failure` is left out it is `success` without its release part: `.relaxed` for `.relaxed` and `.release`, `.acquire` for `.acquire` and `.acqRel`, and `.seqCst` for `.seqCst`.
- Calling mutating methods on a `static x: Atomic[T]` does not require `var` (interior atomic mutability is what `Atomic` is for).
- **Memory model.** Vestra adopts the C++20 memory model for `Atomic[T]`, `atomicFence` and ordinary accesses, without `consume`. In outline:
  - Each `Atomic` has one order of modification that every thread agrees on.
  - A `.release` (or stronger) store **synchronizes with** an `.acquire` (or stronger) load that reads its value, or a value from the chain of read-modify-writes that follows it. Fences extend this to relaxed operations beside them, as in C++20.
  - An access **happens before** another if it comes earlier in one thread's evaluation order (§5.6), or through a chain of such steps and synchronizations.
  - All `.seqCst` operations and fences have a single total order consistent with this.
  - Two accesses to the same bytes from different threads, at least one of them a write and at least one not atomic, are a **data race** unless one happens before the other. A data race is undefined behaviour. Safe code cannot write one (§15); the author of a discharge must not (§12.1, obligation 4).
  - A **thread** is any independent flow of control: a core, a thread or fiber a library creates, or an interrupt handler. A handler and the code it interrupts run on one core, so between them `compilerFence` with relaxed atomics is enough. Starting a thread and waiting for one synchronize only because the library that does it uses atomics or `asm` to make them so.
  - Volatile accesses are not atomic and create no synchronization. A device is outside this model, and is ordered by barriers (below).
- **Volatile intrinsics:** `volatileLoad[T: Primitive](_ p: Ptr[T]) using Mmio -> T` and `volatileStore[T: Primitive](_ p: MutPtr[T], _ v: T) using Mmio`. Single access of exact width `sizeof(T)`. `T` is an integer or float type whose width the target can access in one instruction; any other width is a compile error, and so is `Bool`, since memory may hold neither value. Typed `MmioView[T]`, `MmioRegion[T]`, and endian-swapping wrappers are ordinary library types built on these two intrinsics.
- **Ordering of volatile accesses.** The compiler never removes, invents, duplicates, merges or splits one, and performs them in program order relative to each other and to `volatile` `asm` blocks. That is all. It **may** move ordinary and atomic accesses across them, and the processor may reorder any of them as the memory type allows. Code that fills a buffer and then rings a doorbell needs a barrier between the two: an `asm` block holding the target's instruction (§12.3), normally wrapped by a HAL library. Atomic orderings do not order device accesses.

### 12.3 Bare-metal layout, linkage, and inline assembly

- **Uninitialized statics:** `@noinit @section(".bss.tables") static buf: [4096]UInt8`. Element type must be `Trivial`. Not readable as a plain variable; obtain its address with `addr(buf)` and mint a `MutSpan.raw` under `RawMemory`.
- **Storage for a non-`Trivial` value** (a kernel object that holds linear handles) is sized by reflection, never by hand:
  `@noinit @repr(align(Type.of(Kernel).alignment)) static store: [Type.of(Kernel).size]UInt8`
- **Address-of-symbol:** `addr(decl)` yields `Ptr[T]` (or `MutPtr[T]` for `@noinit`) for a `static`, a function pointer `fn(...) -> ...` (§7.3) for a `func`, or a non-callable `@interrupt fn` code pointer for an `@interrupt` handler (both `Trivial`, `Sendable`, and `Shareable`). `addr(table[i])` yields the address of one element of a `static` array (bounds-checked; a constant index is checked at compile time). It never applies to a local. Needs no capability; dereferencing requires `RawMemory`. Unambiguous with `&x` (`inout`). A `static` method counts as a `func`. A method with a receiver has no address of its own: write a non-capturing closure that calls it, which converts to an `fn` (§7.3).
- **Pointers to integers:** `s.pointer` yields the `Ptr[T]` (from a `MutSpan`, the `MutPtr[T]`) at which a view starts. `p.address -> UInt` on a `Ptr`, `MutPtr` or function pointer (`fn` / `@interrupt fn`), and `s.baseAddress -> UInt` on a `Span`, `MutSpan` or `Str`, need no capability. Neither is ever zero: an empty view starts at some non-zero aligned address. They are how an address reaches a page-table descriptor, `VBAR`, or a `(ptr, len)` syscall. The way back, `Ptr.fromAddress`, requires `RawMemory`.
- **Linkage attributes:** `@section("name")`, `@symbol("name")`, `@weak`, `@visibility(.default | .hidden | .protected)`, `@naked`, `@inline(.always | .never | .hint)`, `@panic_handler`. All but `@inline` change what a symbol is or where it lives, so they are rejected in a module that forbids `Extern` (§8.4), and `vestra audit --linkage` lists every use. A `@symbol` definition is Tier V unless it also carries `@extern("C")`.
- **One definition of a name.** Two definitions of one external name are refused, unless exactly one of them is `@weak`. The two then have one type, or for functions one signature, and the one that is not `@weak` is used. A function and a `static` of one name are refused.
- **Inline assembly:** `asm(volatile: true, in: [...], out: [...], inout: [...], clobbers: [...]) { "..." }` gated on `Asm`. Each operand is `name: value` (or `name: &place` for `out`/`inout`), used in the template as `{name}`, or `"x0": value`, which pins a register. A pinned operand does not appear in the template, since the instruction uses the register by itself (`"dx"` in `out dx, al`). A brace that belongs to the assembly is doubled, as in `ld1 {{v0.16b}}, [{p}]`, and a single one that does not enclose the name of an operand is an error. A register has the names that the target's assembler gives it, including those for a part of it, and the value must have the size of what is named: `"al"` takes a `UInt8`, `"ax"` a `UInt16`, `"eax"` a `UInt32`. A named operand prints as the smallest named part of its register that holds the value: `w0` and not `x0` on aarch64 for 32 bits or less, `al`, `ax`, `eax` or `rax` on x86_64, and the one name that a register has on riscv64. Where that is wider than the value, the bits above the value are unspecified on entry and ignored on exit. An `out` operand writes to a mutable `place` (which may be uninitialized and becomes initialized on exit); an `inout` operand reads and writes an already-initialized mutable `place`. Undeclared register writes are compile errors on known targets. The block leaves the stack pointer as it found it. It is an expression of type `Unit`, or `Never` with `noreturn`.
  - **Memory.** The compiler assumes an `asm` block may read and write any memory whose address can be known outside it: statics, anything reached through a pointer, and anything whose address has been taken. It moves no access to such memory across the block. This is what makes a library barrier correct.
  - **`volatile`.** With `volatile: true`, the default, the block executes each time control reaches it and keeps program order with other volatile blocks and volatile accesses. `volatile: false` is the author's promise that the block writes no memory and has no effect beyond its outputs; it may then be removed when no output is used, or shared between identical uses. A block with no outputs must be volatile.
  - **Registers.** An `out` register is never shared with an input, since the block may write it before it has read them all. `lateout` instead of `out` permits sharing, for an output written only after the last input is read. Condition flags count as clobbered unless `options` says `preservesFlags`.
  - **Constants and symbols.** `const: [n: expr]` puts a compile-time integer or `StrConst` into the template text, an integer in decimal with a `-` if it is negative and nothing else (`256`, never `0x100` or `#256`), and may use `const` generic parameters, so one function serves every system register: `func readSys[const R: StrConst]() using Asm -> UInt64`. `sym: [f: decl]` puts in the symbol name of a function or `static`.
  - **`options: [...]`** may hold `nomem` (the block accesses no memory, so accesses may move across it even if it is volatile), `readonly` (it writes none), `preservesFlags`, and `noreturn` (control never leaves it, and the block has type `Never`). Each is the author's promise, like `volatile: false`.
  - **Labels.** A block inside a function is written out wherever the function is: once for each place it is inlined, once for each turn a loop is unrolled, and once for each type of a generic function. So a label that its template defines is a number, which may be defined again, and is reached as `2b`, the last one before, or `2f`, the next one after; any other label is a compile error. On `x86_64` a label made of the digits 0 and 1 only is one too, since its use reads as a binary number. In Intel syntax, that is: one defined after an `.att_syntax` directive of its template is allowed, if no line of the template in Intel syntax uses it. A named label may stand in module-level assembly, and in the body of a `@naked` function that is not generic, which are written out once. Another function is reached through a `sym:` operand. A label that an assembler macro or a `const:` operand makes is not seen by the check.
  - **Module-level assembly.** `asm { "..." }` as a declaration is assembled once, outside any function, and takes only `const` and `sym` operands. It is for what no function can express: aligned vector tables whose entries are code, fix-up sections, real-mode start-up code. Symbols it defines are declared to Vestra by `@extern` items. It needs a `// Safety:` comment, is listed by `vestra audit --asm`, and is rejected under `forbid Asm`.
  - What the instructions themselves order or complete is defined by the target architecture, not by this specification.
- **Naked functions.** The compiler adds nothing to a `@naked func`: no prologue, no epilogue and no return.
  - Its body is a single `asm` block, in the `with Asm` that discharges it. There are no locals and no other statements, the block takes only `const` and `sym` operands, and the parameters cannot be named. It need not leave the stack pointer as it found it, and control never passes its end: the instructions return, or jump elsewhere, themselves.
  - One that has parameters or a result must name its convention, as `@extern("C")` does, since its instructions have to follow it.
  - An entry point that only the hardware may enter is `@naked @interrupt func entry()`. The compiler then emits no interrupt prologue either. Like any `@interrupt` function it cannot be called, and `addr(entry)` is an `@interrupt fn`.
- **Interrupt handlers.** `@interrupt func` has two forms, told apart by its parameter:
  - `@interrupt func handler()` is entered **by the hardware**. The compiler emits the target's interrupt prologue and epilogue, saving every register it uses and ending with the interrupt-return instruction. It is a compile error on a target whose vectors cannot enter compiled code that way.
  - `@interrupt func handler(_ frame: inout F)`, with `F` a `@repr(C)` struct, is entered **by an assembly stub** (a `@naked` function in the HAL). It follows the C ABI, receives the frame's address as its only argument, and returns normally to the stub, which saves the registers, builds the frame and performs the interrupt return.

  Where the hardware enters on the stack that was interrupted, as on riscv64, the first form does not switch stacks, so it cannot be used while fibers run (§12.7).

  Neither form can be **called** by Vestra code or used as a callable function value; only `addr(handler)` (yielding `@interrupt fn`) and a `sym:` operand of `asm` may name it. Both return `Unit`, cannot `throw`, and have an empty capability row (§8.2).
- **CPU features.** `@cpu("avx2", ...)` lets the compiler use the named features of the target in one function. Running it on a processor without them is undefined behaviour, so calling it, taking its address or converting it to a function value requires `Asm`, except from a function or a build that has the same features. The usual shape is a check at start-up and one audited call.
- **No floating point.** A function marked `@nofp` uses no floating-point or vector register, not even to copy memory. The compiler expands its copies and comparisons itself and does not call `memcpy` and the like (§13) for them, except under a build-wide `nofp`, where those must use no such register either. It may not use floating-point types or lane-wise operations, and may call only `@nofp` functions, directly or through a function type or requirement so marked. The manifest can set this for a whole build, the standard library included. Every function, protocol requirement and function type then counts as `@nofp`, so generic code may use `==`. It is the normal choice for a kernel that does not save those registers; code that does use them then belongs to another program, or is an object file made by another tool and entered through `@extern("C")`.
- **FFI:** `@extern("C")` uses the platform C ABI (by-value scalars, C linkage, `Ptr[T]?` matching `T*`, `@extern("C") fn(...)` matching C function pointers). `@extern("sysv64")`, `@extern("win64")`, `@extern("aapcs")` (32-bit Arm) and `@extern("aapcs64")` name one convention whatever the platform's default, and are compile errors on an architecture that lacks it. The convention is part of an `fn` type, and two different ones never match. `@extern("efiapi")` is whatever UEFI uses on the target: `win64` on x86_64 and the platform's C convention elsewhere. A foreign C function with variable arguments is declared with a final `...` (`@extern("C") func printf(_ format: Ptr[UInt8], ...) -> Int32`) and may be called with integers of at least 32 bits, `Float64` and pointers; narrower values are converted explicitly. Vestra cannot define one. Calling a foreign `@extern` function requires `Extern`.
  - **What a signature may hold.** Every `@extern` function and `@extern fn` type, foreign or defined here, takes and returns only types that C has: integers, floats and `Bool`; `Ptr`, `MutPtr` and `@extern fn` types, and optionals of these; enums with a raw type; and `Trivial` structs that are `@repr(C)` or `@repr(union)`, whose fields are of these types or fixed arrays of them. The result may also be `Unit` or `Never`. A parameter is passed by value, and an `inout` one, whose type is of the same kinds, as a non-null pointer. None is `sink`, which would say nothing about a `Trivial` value. There is no `throws`, and the row holds only built-in markers, since C can neither receive an error nor pass a hidden parameter. The function is not generic.
  - **Functions that come from C.** An `@extern fn` type in the result of a foreign function, or in a parameter of an `@extern` function defined here, has `Extern` in its row, also where it is a field at any depth. It is written there; leaving it out is an error. C may put any function there, so calling it needs the capability like any other foreign call.
  - **What the author owes.** Whoever discharges `Extern` for a call promises that the declaration matches the foreign definition, that the arguments meet its contract, and that what comes back is valid for its type: no null in a `Ptr[T]`, no unknown value in an enum. An `@extern fn` without `Extern` in its row that foreign code stores through a pointer or an `inout` argument is a function that Vestra defined. Code that calls into Vestra from outside owes that every argument is valid for its type, and that an `inout` argument points at an initialized value that nothing else reads or writes until the call returns. What a foreign function writes through an `inout` argument is valid too. These are conditions of §15.
  - **Nothing unwinds through Vestra.** A C++ exception, a `longjmp` or a cancelled thread that would remove a Vestra frame is undefined behaviour, since no `deinit` would run.
  - **A function found at run time.** `p.asFunction[F]()` turns a `Ptr[UInt8]` into an `F`, an `@extern fn` type with `Extern` in its row. It needs `Extern`. Whoever discharges `Extern` for it promises that a function of that type is at that address, and stays there.

### 12.4 Interior storage (`RawCell[T]`)

`RawCell[T]` is the one compiler-known way to mutate storage reached through `read`. It is what lets `Mutex[T]`, `PerCpu[T]`, `Arc[T]` and lock-protected `static` tables be ordinary library code.

- `RawCell(value)` wraps a value. It has two operations: `cell.ptr() -> MutPtr[T]`, which needs no capability (dereferencing the pointer needs `RawMemory`), and `sink cell.unwrap() -> T`, which gives the value back.
- A `RawCell[T]` holds its `T` (§5.8): it is `linear` or `nonescaping` when `T` is, and then a linear cell is consumed by `unwrap`. Destroying a cell destroys its contents.
- The compiler assumes nothing about a `RawCell`'s contents across calls: it is exempt from the `read` immutability rule and from the Law of Exclusivity (§5.3).
- A `RawCell` is move-only and never `Trivial`. A `static` may hold one.
- Safe code cannot observe it: every access is inside a `with RawMemory` or `with Mmio` block, which is audited. A library that wraps one (a `Mutex`) owns the proof that its accesses are exclusive.

### 12.5 Kernel idioms (non-normative)

The first three were language features in the prototypes and are library patterns here; the fourth is a region allocator. None needs anything beyond the rules above.

- **Boot-only code (was `@kernel_init`).** Declare `capability struct BootPhase { private let token: Unit }` in the boot file. Early-boot functions say `using BootPhase`. The boot entry is the only place that can mint the value, and it binds it for one block: `with BootPhase = BootPhase(token: ()) { earlyInit() }`. No `static` may hold a `capability struct` (§8.3), so once that block ends nothing in the program can call a `using BootPhase` function again. The rule is one-way by construction.
- **Barriers after system-register writes (was `@no_auto_barrier` and the barrier audit).** The register table belongs to the `Sysreg` library or the machine-description generator, which emits each write with the barrier its table demands and offers an explicitly named unbarriered form. `vestra audit --asm` lists every `asm` block, so each hand-placed barrier remains reviewable.
- **Vector tables (was compiler-emitted).** A table of handler addresses is `@section(".vectors") static table: [16]@interrupt fn = [addr(syncHandler), ...]` over `@interrupt` functions. An architecture whose table holds code rather than addresses (aarch64) uses `@naked` stubs in the HAL that build the frame and branch to handlers of the second form (§12.3).
- **Arenas.** Many allocations from one buffer, all released at once, with no run-time check on use:

```vestra
public nonescaping struct Arena {
    private let base: MutPtr[UInt8]
    private let size: Int
    private var used: RawCell[Int]

    public static func over(_ memory: sink MutSpan[UInt8]) -> Arena {
        Arena(base: memory.pointer, size: memory.count, used: RawCell(0))
    }

    @bounded(by: self)
    @disjoint
    public func alloc[T: Trivial](_ count: Int, of value: T) -> MutSpan[T]? {
        if count <= 0 { return nil }
        let align = Type.of(T).alignment
        let (bytes, overflow) = count.multiplyingChecked(Type.of(T).size)
        if overflow { return nil }
        // Safety: `over` took the buffer's only writable view and the arena's
        // bound holds it. `used` only grows until `reset`, which needs every
        // result dead, so no two live results overlap.
        with RawMemory {
            var used = MutSpan.raw(self.used.ptr(), count: 1)
            let here = self.base.byteOffset(by: used[0]).address
            let rem = (here % align.to[UInt]()).to[Int]()
            let pad = if rem == 0 { 0 } else { align - rem }
            if pad > self.size - used[0] { return nil }
            let at = used[0] + pad
            if bytes > self.size - at { return nil }
            used[0] = at + bytes
            var out = MutSpan.raw(self.base.byteOffset(by: at).cast[T](), count: count)
            for i in 0..<count { out[i] = copy value }
            return out
        }
    }

    public inout func reset() { self.used = RawCell(0) }
}

// Safety: `over` took the only view of the buffer, and `alloc` results hold the
// arena, so an arena that can be moved has no allocation in use.
@asserted extension Arena: Sendable {}
```

  Results of `alloc` can be used side by side, because it is `@disjoint` (§5.4). `reset` takes `inout`, so it is a compile error while any of them lives; the buffer in turn is held until the arena is dead. Nothing allocated runs a `deinit`, which `T: Trivial` makes harmless. Allocations cannot hold views of each other (§5.4 lets no view be stored through a pointer), so linked structures use indices.

---

### 12.6 Effects idiom (non-normative)

This is how programs in the style of Scala's ZIO are written. Everything here is library code over the rules above and the fiber operations of §12.7. The examples have not been compiled.

**An effect is a function.** `ZIO[R, E, A]` is `() using R throws(E) -> A`. Code is written in direct style, and `try` takes the place of `flatMap`. An effect that must be kept, passed on or combined before it runs is a closure with its own type (§7.4), or a struct that conforms to a protocol such as `Effect` (§7.3).

| ZIO | Here |
|---|---|
| `R`, services | the `using` row; protocol capabilities |
| `E`, `E1 \| E2` | error sets (§9) |
| `provide`, `ZLayer` | `with`; a layer is a function that builds a service from others. Wiring is written out, not derived |
| test services | another value in the `with` |
| `acquireRelease`, `Scope` | `defer` and `linear` (§5.5); for a number of resources known only at run time, a library `Scope` that owns an allocator |
| `retry`, `Schedule`, `timeout`, `race`, `zipPar` | functions with a row and an error-set parameter |
| `Fiber`, `fork`, `join` | in a scope, a handle that interrupts its fiber if dropped; outside one, a `linear` handle, which must be joined or interrupted |
| `ZIO.async` | a `linear Resumer[T]` |
| `attemptBlocking` | a `Block` capability |
| `FiberRef` | `with`, inherited by the sides of `zipPar` and `race`; a job given to `scope.fork` must own the service and bind it again (§16). Changes come back as a value from `join` |
| interruption | the error `Cancelled`, thrown at suspension points |
| defects (`Cause.Die`) | none: `panic` ends the program (§9), and no supervisor sees it |
| `Ref`, `Queue`, STM, streams | libraries |

**Combinators.** One definition serves every environment and every way to fail, suspending or not:

```vestra
public func retry[A, using C, throws E: Discardable](
    _ times: Int,
    _ body: nonescaping () using C throws(E) -> A
) using C throws(E) -> A {
    var left = times
    while left > 0 {
        do { return try body() }
        catch Cancelled(let c) { throw c }     // only if E contains it: never retry an interruption
        catch { left -= 1 }
    }
    try body()
}
```

Around a closure that does not suspend, `Cancelled` is not in `E`, and the caller never hears of it.

**Suspension is in the row.** A function that may suspend says `using Suspend` (§12.7); one that does not cannot suspend the fiber that called it. So a parameter of type `nonescaping () -> Unit`, as a spinlock or a per-core accessor takes, already rules out suspending inside it. A library type tied to one core or thread is `@threadbound` (§12.7), and cannot be held across a suspension. Row parameters carry `Suspend` like any other capability, so no combinator needs a second, asynchronous version.

**The runtime.** A scheduler owns worker threads and a pool of stacks, and is built on the operations of §12.7. It keeps its own record for each fiber (queue links, the interruption flag, the mask depth) next to the fiber's stack, and finds it with `Fiber.stackAddress()`. The pool can run out, and this is where it shows: `reserve[N]()` takes room for `N` fibers and throws `NoStacks` if there is not enough. It returns a `unique Stacks[N]`, which gives the room back if dropped. Everything that starts fibers takes one: `zipPar` and `race` a `Stacks[2]`, `fork` a `Stacks[1]`. They cannot fail for lack of room themselves, and could not report it if they did, since they own `linear` closures that must be called on every path. The count is in the type, so a wrong one does not compile. A simple pool has blocks of one size, and a closure whose `stackSize` is larger is a mistake in the program, which panics. When a fiber resumes on another worker, the scheduler supplies the synchronization that makes it one thread of the memory model (§12.2).

**Waiting for an event.** `suspendUntil` hands its callback a `linear Resumer[T]`, which wakes the fiber with a value. Because it is `linear`, a completion path that forgets to wake the fiber does not compile. The callback stores it where the event will find it, typically an `Optional` slot. It also says how to take it back: on interruption the runtime does so, or finds that the event has already fired and lets it win. An operation a device cannot abandon, such as a DMA transfer, is not taken back; the fiber waits until the loan can be retired.

**Blocking.** `@threadbound capability struct Block` is given only to code on the runtime's blocking threads. A wrapper for a system call that blocks says `using Block`, so calling it on a worker does not compile; `blocking({ ... })` moves the work and suspends the caller. An `@extern` function that blocks without saying so is not caught. Workers do not preempt fibers either: a long computation calls `checkpoint()`, which lets others run and is a suspension point.

**Structured concurrency.** Both sides below run on fibers that end before the call returns, so they may borrow the caller's locals:

```vestra
public func zipPar[A: Sendable & Escapable & Discardable,
                   B: Sendable & Escapable & Discardable,
                   using C: Shareable,
                   throws E: Sendable & Escapable & Discardable](
    _ room: sink Stacks[2],
    _ a: sink @sendable nonescaping linear () using Suspend, C throws(E | Cancelled) -> A,
    _ b: sink @sendable nonescaping linear () using Suspend, C throws(E | Cancelled) -> B
) using Suspend, C throws(E | Cancelled) -> (A, B)
```

Each closure is moved into a job with a captured row, `{ using (C) => ... a() ... }`, whose own row is `Suspend` alone. When one side fails, the other is interrupted, and `zipPar` waits for it before it throws. An error the second side then throws is dropped, which `E: Discardable` permits; `zipParResults` returns both `Result`s instead. `race` has the same shape. Fibers whose number is not known in advance belong to a branded scope: `withScope(stacks, { [S] scope => ... })`, where `scope.fork` takes a `Stacks[1]` and a `sink F` with `F: (linear () using Suspend throws(E | Cancelled) -> A) & Sendable` and returns a `Child[S, ...]` that the brand keeps inside. A `Child` that is dropped, for example because joining another one threw, interrupts its fiber, and `withScope` waits for every fiber before it returns. A `Scope` that collects cleanup actions at run time stores each as an `fn` with its state beside it, and so fixes one `@stack(max: N)` budget for all of them. Such a job borrows nothing: it owns what it captures, including any service it needs, and binds that with `with`.

**Interruption.** Interrupting a fiber makes its current or next suspension point throw `Cancelled`, and every later one too, until the fiber ends. So `defer`, `deinit` and the linear rules clean up exactly as for any error, and a computation that never suspends is not interrupted. **Cleanup that suspends must be protected.** A `defer` may suspend if its function may, but in an interrupted fiber its first suspension point would throw `Cancelled` again and the rest would be skipped. So it is written `defer { uninterruptible({ close(conn) }) }`. ZIO does this by itself in `acquireRelease`; here a library `withResource` does it, and is the form to prefer. A `deinit` has an empty row and never suspends. `uninterruptible({ ... })` holds interruption back, and `interruptible({ ... })`, called inside it, lets it through again. Both take a `nonescaping linear` body, so that cleanup can consume a linear value. Acquiring a resource needs no such mask: interruption arrives only at a suspension point, so none can fall between acquiring a value and holding it.

A complete program:

```vestra
func loadPage(_ id: Int) using Suspend, Db, Http throws(DbError | HttpError | Cancelled | NoStacks) -> Page {
    let (user, posts) = try zipPar(
        try reserve[2](),                          // evaluated before either closure exists
        { try retry(3, { try Db.user(id) }) },     // for zipPar, C is Db, Http and E is DbError | HttpError
        { try Http.posts(id) })
    Page(user: user, posts: posts)
}
```

`Db` and `Http` refine `Shareable`, and their methods declare `using Suspend`, `Cancelled` and a stack budget (§12.7) where they wait.

### 12.7 Suspension and fiber stacks

A **fiber** is a computation that can stop in the middle and be continued later, by any thread. The compiler provides the stack discipline and six operations. Scheduling, waking, interruption and allocation are library code (§12.6).

**`Suspend`.** A function whose row contains `Suspend` is a *suspending* function. For one with a row parameter this is decided at each instantiation, so `retry` over a plain closure is an ordinary function. `Suspend` behaves as a `capability struct` that only the compiler can make: it is always `read`, is neither `Sendable` nor `Shareable`, cannot be bound by `with`, and is not a value a program can name, store or capture. It exists only inside the body of a fiber. So a function without it in its row cannot suspend the fiber that called it, however deep the call. It grants no unsafe power, and may be listed in `forbid` like any capability.

**Two stacks.** While a fiber runs, two stacks are in use:

- Suspending functions have their frames on the **fiber's stack**.
- Every other function runs on the **worker's stack**, that of the thread that resumed the fiber. This covers a `deinit`, an `@extern` function, the panic handler and any helper the compiler inserts. Such a call always returns before the fiber can suspend, so nothing of it needs keeping.

Every fiber's stack also has a fixed **reserve**, a constant of the target beyond the need below. A non-suspending call may stay on the fiber's stack only if everything it does fits in the reserve, and inlining one into a suspending function may enlarge that function's frame only at the reserve's expense, and only while no suspending call is under way: the frames of a whole chain are on the stack at once, and the reserve is there once. The red zone of a target, which code may use below the stack pointer, counts toward the need of a suspending function and toward what must fit in the reserve. So whether a budget holds never depends on which ordinary calls were inlined or moved. Neither stack ever moves, so borrows and views work across a suspension. An `asm` block may not appear in a suspending function, since its use of the stack is unknown; it goes in an ordinary function, which the suspending one calls. A call the compiler inserts, such as to the runtime symbols of §13, is a call like any other, even if it is added late in code generation: it runs on the worker's stack, unless the toolchain knows the implementation linked and that it fits in the reserve. The same holds for a dynamic linker's lazy symbol resolver.

**Thread-locals.** The address of a thread's instance is found anew at each `access` (§4.3). The compiler never carries it, or the thread pointer it came from, across a suspending call.

**Stack need.** The need of a suspending function is its own frame plus the largest need among the suspending calls it makes, together with whatever switching stacks costs. A variable that is live across a suspending call in the program as written counts toward the frame at its full size, even if an optimizer could remove it, so that whether a budget holds does not depend on that. So does a temporary, which is live from its creation until it is taken over or destroyed (§5.5), whether or not it has a `deinit`. (The rule for `@threadbound` values below has its own measure.) One suspending function may be inlined into another only if the need does not grow, even if it is `@inline(.always)`. Budgets, the third word of a function value and all reports use the need without inlining. A suspending closure counts where it is called, and where it is passed as a `nonescaping` argument to a suspending function that calls it or passes it on in turn. Merely forming one does not count, nor does handing it to `Fiber.start` or `startBorrowed`, which give it a stack of its own. No call is treated as a tail call for this purpose. The need of the callee is:

| Call | Its need |
|---|---|
| Direct, or through a generic bound | computed from the callee. If it is opaque in another image (§13.1), or in a replaceable library's own (§13.5), its budget, plus the largest need among the suspending closures passed to the call |
| Through a `nonescaping` function parameter | carried in the value: its third word (§7.4), computed where the closure is formed. If it may be one of several, the largest |
| Through `dyn P`, a protocol capability or an `fn` | the declared budget, `@stack(max: N)`, in bytes, plus the largest need among the suspending closures passed to the call |

A function that takes suspending `nonescaping` closures therefore has a need of the form "a constant, or a constant plus the need of one of them, whichever is largest". A closure it only starts on another fiber, as `zipPar` does, is not among them. The constants are known when it is compiled, and its caller, who knows the closures, computes the sum. Through a budget, where the body is unknown, every closure passed is assumed to be called. For this to be exact, a closure must be able to appear only once on any path. So a suspending function type may not itself have a parameter of a suspending `nonescaping` function type; a named function or a protocol requirement may.

- **Budgets** are written only where the body is unknown: on a protocol requirement, `@stack(max: 512) func user(_ id: Int) using Suspend throws(DbError | Cancelled) -> User`, before an `fn` type, or on a function whose body users in another image cannot see (§13.1). A conformance, function or closure whose constants exceed it is a compile error showing the chain responsible. A conforming method does not write one, except as §13.1 says, and a direct call to it within its image uses its computed need, except in a replaceable library (§13.5). The need of closures passed in is the caller's and is not counted, so `@stack(max: 256) func run(_ cb: nonescaping () using Suspend -> Unit) using Suspend` is checked without knowing `cb`. A budget is part of a function type: a smaller one fits where a larger one is expected.
- **Rows that turn out to suspend.** Whether a function type or requirement needs a budget, and whether a function type may have a certain parameter, is judged once every row in it is known, also through `using C` and a pinned `using Env`. An `fn` type or requirement whose row is abstract may carry `@stack` for the case that it suspends; without one, filling in a row that contains `Suspend` is an error.
- **Recursion** among suspending functions is an error, since the need would have no bound. That includes recursion through a closure: `rec` may not call `trampoline({ rec() })` if `trampoline` calls what it is given. Through a budget it is caught as well: a method that calls back into its own requirement needs the budget plus its own frame. A recursive algorithm starts a new fiber at each level, whose stack does not count toward its parent's: `walk` may call `zipPar(room, { walk(left) }, { walk(right) })`.
- **When it is known.** Frame sizes exist only after code generation. Errors about budgets and recursion may therefore be reported at link time, and a need is never visible to `comptime`.
- **Build profiles.** Frames are larger in an unoptimized build. The manifest may give a profile a whole-number factor by which every budget is multiplied, so that one written for the release build does not fail a debug one.

**Values tied to a thread.** A fiber may continue on another thread, and everything on its stack goes with it. For most values that are not `Sendable` this is harmless: a reference count without atomics, or a view of an `Arena`, is unsafe to *share* between two threads, and here all its users move together, because the body that started the fiber was `Sendable` and so brought none in from outside. The exception is a value whose meaning depends on *which* thread holds it: an operating-system lock guard, a pointer to per-core data, a `Block` token.

- Such a type is declared `@threadbound`. The property spreads as §5.8 says, through type arguments too (so `Box[Guard, A]` has it), and a type that has it is neither `Sendable` nor `Shareable`, nor can it be asserted to be.
- **No `@threadbound` value may be live across a suspending call**, whether as a local, a parameter, a temporary, a capture or a capability bound by `with`, nor may a suspending function borrow one from its caller across such a call. An argument of the call, and whatever a view in an argument has as a source, is live until the call returns. A value that has a `deinit`, or holds one that has, is live to the end of its scope, since a `deinit` runs there and never earlier; a capability bound by `with` is live to the end of the block; any other is live until its last use. A value also counts as live while any live view has it as a source, whatever the type of the view. So a thread-bound lock guard with a `deinit` cannot share a block with a later suspension; give it a block of its own. Where the type is abstract, the check is made at each instantiation.
- Marking the type is the duty of the library that defines it, like the rest of its `RawMemory`, `Asm` or `Extern` contract (§15). `vestra audit --unsafe` lists the types that wrap such code, are not `Sendable`, and are not marked. A type wraps such code if one of its methods, its `deinit` included, or a function of its module whose result holds it, discharges `RawMemory`, `Asm` or `Extern` or contains an `asm` block.

**Operations.** `Fiber` is a compiler-known `linear` type, one word wide, that is neither `Sendable` nor `Shareable`.

| Operation | Needs | Effect |
|---|---|---|
| `stackSize(of: f) -> Int` | | The bytes a stack must have to run `f`, including its captures, the reserve, the compiler's own record, any adapter that `start` or `startBorrowed` forms for `f`, and what it takes to align a capture or local to more than 16. `f` is a place holding a suspending function value, which is only borrowed |
| `Fiber.start(p, f) -> Fiber` | `RawMemory` | Moves `f` onto the stack at `p: MutPtr[UInt8]`. `f` is a `sink F` with `F: linear () using Suspend -> Unit`. Runs nothing yet |
| `Fiber.startBorrowed(p, f) -> Fiber` | `RawMemory` | The same for a `nonescaping linear () using Suspend -> Unit`. Counts as the one call `f` must receive |
| `fiber.resume() -> Fiber?` | `RawMemory` | A `sink` method. Runs the fiber until it pauses, and returns it; or until its body returns, and returns `nil` |
| `Fiber.pause()` | `Suspend` | Stops the current fiber; `resume` returns to its caller. Returns when the fiber is next resumed |
| `Fiber.stackAddress() -> UInt` | `Suspend` | The address the current fiber was started with |

`pause` and `resume` are not `@nofp` (§12.3), since a switch saves floating-point registers and `resume` runs a body that may use them. The other four operations are. Under a build-wide `nofp`, all six are.

`resume` is an ordinary call that never stays on a fiber's stack, not even within the reserve. It records in the fiber where the worker's stack then stands, below any red zone, so resuming nests: a scheduler that is itself on a fiber may resume another, which then uses the same worker's stack below it. `startBorrowed` and `stackSize` need a place to refer to, and a `nonescaping` closure literal cannot be bound to a local, so a library passes the literal to a helper with a `sink nonescaping linear` parameter. An ordinary closure given where a suspending `nonescaping` one is expected gets an adapter (§8.2), whose stack need is the adapter's own.

Since `resume` takes the fiber and gives it back only if it is unfinished, a fiber can be neither resumed after its end nor forgotten in the middle, where it would strand linear values.

Whoever starts and resumes fibers owes, beside the obligations of §12.1:

1. The stack is the bytes from `p` upward, at least `stackSize(of: f)` of them, with `p` aligned to 16, and nothing else touches it until `resume` returns `nil`. It needs no guard region.
2. If a fiber is resumed by a thread other than the one that started it, its body is `Sendable`, and each `resume` happens before the next (§12.2).
3. A fiber from `startBorrowed` finishes before the borrows of `f` end, that is, before the return of the call whose argument the closure literal was. Functions that pass `f` on in between may return earlier.
4. No interrupt, exception or signal handler runs on a fiber's stack, those for page faults and breakpoints included. Where the processor would push a frame onto the current stack, handlers are given a stack of their own. Under a hosted system this binds foreign code too: a library that installs a signal handler without asking for the alternate stack (`SA_ONSTACK`) breaks it, and nothing in Vestra detects that. On a processor that always pushes onto the current stack, the target's reserve has room for that frame, and the handler changes stacks at once.
5. The resuming thread's own stack has its guard region (§9.1).
6. On a target with a hardware shadow stack, the runtime gives each fiber one and switches it with the fiber.

---

## 13. Modules, packages, ABI, and tooling

- **Modules & packages:** A module (`module kernel.ipc`) is the namespace and compilation unit. A package is a set of modules with one manifest (§13.2), which lists each module's files (§6.1), the package's dependencies, targets, `cfg` features and options, and its capability bans, and says what is built from it. The name of a module begins with that of its package. Declarations in a module may appear in any order. An imported module is named by the last part of its name, or in full. If two imports end in the same part, using that part alone is an error that names both.
- **What the compiler assumes of a freestanding machine.** On aarch64 and riscv64 it makes no unaligned access of its own, `loadUnaligned` and `storeUnaligned` included, since one may fault before the page tables are set up. It may use floating-point and vector registers in any code that is not `@nofp` (§12.3), for copies too. So the program's own start-up code enables them before it runs such code; the compiler does not.
- **What a freestanding program must supply:** a `@panic_handler`, its own or the manifest's (§9), unless it is loaded with a system's image that has one (§13.3); and `memcpy`, `memmove`, `memset` and `memcmp`, with their C meaning and C ABI, because the compiler calls them for copies and comparisons it does not expand. A target may add a short list of arithmetic helpers, such as 128-bit division, and `x86_64-uefi` adds `__chkstk`, with which a large frame touches the stack. Each has the convention its target gives it. The toolchain offers an implementation of them all, linked weakly, and `vestra build --runtime-symbols` prints the exact list for a target. The compiler inserts no other call to a symbol the program does not name, except in the start function (§13.1) and to reach a `@thread_local` of another image (§13.1).
- **C libraries.** A program may use dynamic libraries through their C interface, and may be built as one.
  - **Used by a program.** The manifest names each library a program needs. All of them are found, and every symbol is bound, before the program's first instruction; there are no lazy stubs, so a first call costs what every other does. If a library or a symbol is missing, the program does not start, except that a `@weak` `static` may be missing (§4.3); `@weak` on a foreign function is an error. A symbol is looked for only in the libraries the manifest names, in that order, and never replaces one that the program defines, where the target's loader can be told so. A C library may run code of its own when it is loaded.
  - **Opened while the program runs.** This is an ordinary library over the system's loader. It opens a file, looks a name up as a `Ptr[UInt8]?`, and the caller uses `asFunction` (§12.3). It offers no way to close one again: an `fn` is taken to last for ever, and none says where it came from.
  - **Built from Vestra.** The manifest may ask for a dynamic library with a C interface. It exports its `public` functions that name a C convention, unless they are `@visibility(.hidden)`, and nothing else; the runtime symbols above are hidden too. It has its own `@panic_handler` (§9), and a panic never returns to the C caller, as nothing unwinds. No package linked into it may declare a `@thread_local`, since it may be loaded when threads run already. Its functions may be called from any thread that C likes, which their documentation has to restrict where it matters. Every such thread has a guard region of the target's guard size (§9.1).
  - Several such libraries in one process are separate programs. They share no `static`, and nothing checks one against another (§7.3).
- **ABI:** **Tier C** for `@extern("C")` and `@repr(C)` items. **Tier V** for native Vestra items:
  - marker capabilities and zero-sized struct capabilities are erased; other capabilities pass as hidden parameters (§8.1), `Suspend` as one word that locates the running fiber's record;
  - `throws(E)` returns `Result[T, E]`;
  - `inout` passes by pointer, except that a parameter declared `inout dyn P`, which cannot be reassigned (§7.3), is passed as its two words unless the function's result or error type may be `nonescaping`. The two words of a protocol capability are passed in the same way, in either mode. `read` passes by value a parameter whose declared type is `Primitive`, a pointer, `StrConst`, `fn`, `Span`, `Str` or `dyn P`, and a `MutSpan` or any other implicitly copyable value of at most two machine words by value unless the function's result or error type may be `nonescaping` (a returned view must not point at the callee's copy, §5.4); every other `read` parameter passes by pointer, with compile-time-only lifetimes. Where an argument or receiver is copied out (§5.6) and passes by pointer, the caller passes the address of a copy made when it was evaluated, unless no access that §5.6 excuses can reach its place; the copy is a temporary of the caller (§12.7). Whether a result or error type may be `nonescaping` is judged after instantiation;
  - how `sink` parameters, function values and results are passed, and in what order hidden parameters come, is the compiler's choice. It may depend only on the type of the function after instantiation, with rows and error sets taken as sets, so that a direct call and one through a function value or witness table agree. The rules for `read` and for `inout dyn P` look at the parameter as declared, before instantiation (§5.4). Where that gives another convention than the type of the function value or requirement, as for an `f[T](_ x: T)` used as `fn(Int) -> Unit`, the compiler puts a static adapter in between. The frame of an adapter for a suspending function counts toward the stack need (§12.7).

  So a typestate or capability layer over raw register access adds no instructions.
- **Tooling (`vestra`):** `build`, `check`, `test`, `fmt`, `audit`. `audit --capabilities` lists each function's row; `--unsafe` lists every discharge with its `// Safety:` comment; `--asm` lists every `asm` block with its template, so system-register writes stay reviewable now that `Sysreg` is a library; `--linkage` lists every linkage attribute; `--stack` lists frame sizes and worst-case depths (§9.1).

### 13.1 Dynamic libraries with a Vestra interface

An **image** is what one link step makes: an executable or a dynamic library. A program may consist of several, loaded together before `main` runs (§13.2). Between images of Vestra, signatures keep everything they say: modes, bounds, rows, errors and promises. The aim is one sentence: **a set of images that loads behaves as one program linked from the same sources would.** Code in an image is trusted like any other code of the program. These rules find an honest library that does not fit, not a hostile one.

**What a library exports.** The manifest of a library says which packages it **exports**. The interface of an exported package is every `public` item, every conformance whose type and protocol are both in interfaces, and whatever the bodies below reach. There is no attribute for it: what other packages may not use is not `public`.

**Source and opaque bodies.** A user compiles these bodies itself, under the features, options and profile of the package that wrote them:

- a function that has a generic parameter of any kind or a `some` parameter, or stands in a type or extension that has one, and the destruction of a generic type;
- `comptime func`s, default arguments, `@inline(.always)` functions, and the default members of a protocol, for the conformances that the user declares.

Such a body keeps the names and conformances it was resolved to in its own package, and may use items that are not `public`; these become part of the interface, though no other package can name them. A package that such a body reaches must be exported or copied by the same library. Every other body is **opaque**: it is compiled once, in its image, and nothing is inferred from it. That includes the destruction of a type that is not generic, and its conformances, with derived and default members. For an opaque function in the interface, `public` or not:

- its signature names only types that are in the interface of an exported package, in a copied package (below), or known to the compiler;
- if it suspends, it declares a budget, `@stack(max: N)`, and a caller in another image counts that (§12.7). A conforming method may leave it to the requirement's budget, if there is one. `@stack` may also be written on such a function when no library exports its package, and is checked there too. An ordinary function in another image runs on the worker's stack when a fiber calls it;
- a `some` result has its hidden type in the interface: its name and complete definition with the layout, or for a closure the function it is written in, its place there and the types of its captures in order; and whether that type is `@threadbound`. Otherwise the type checker still knows only the bounds that are written.

**The interface file.** The build writes one for each exported package, with a **hash** over it. A user's compiler reads this file and nothing else of the image. It holds each declaration as resolved, private fields included, the layouts and markers the compiler computed, the promises of every opaque body and destruction, the bodies that users compile, the package's configuration, and the values of `const`s. It also names the exact compiler, the target with its fiber reserve and baseline CPU features, the stack factor of the profile (§12.7), and settings for a whole build such as `@nofp`; a user that differs in one of these is refused. It names the image that is the package's home, and a program that reads it is loaded with that image. What the file lacks is a compile error in the user, never a silent difference:

- A type reached only through a pointer or view, and used by no body in the file, is there by name only. `Type.of` of it gives its name, and asking for more is an error.
- The value of a `static` is not in it. Another image reads it at run time.

An image records the hash of every interface its compiler read. All must be equal to those of the images loaded, or the program does not start. There are no compatible changes: adding a `public` function changes the hash. A program has one stack factor. An image takes it from the interfaces it reads, and a different `stack-factor` in its own manifest is an error. So a debug build that uses the libraries of a release build keeps their factor.

**One home for each package.** A package is in exactly one image, its home, with its `static`s; others import it from there. §13.4 has the one exception, for images opened while the program runs. An image lists the packages it contains, and a second home is refused by the build and by the loader. Two copies of a `static` that guards a device would give it two owners.

**Copied packages.** A package may be copied into several images instead if it declares no `static` of any kind, no module-level `asm`, and no `@symbol` or `@section` item. It is then copied wherever it is contained, and has no home. All copies must be the same build, with equal hashes over their source, configuration, profile, compiler and the interfaces they were compiled against. An image records the hash of each. The types of copies are the same types.

**Conformances.** An image lists every conformance it contains, except one declared in the package that owns both its type and its protocol. Two entries for the same type constructor and protocol are refused, unless they come from copies of one build of one package. So §7.3's rule holds for the whole program.

**Loading.**

- All images are found, checked and bound before `main` runs. If anything is missing or does not fit, the program does not start, and the message names the package. The check is made by the start function in the program (below), after the target's loader has bound the images and before `main`.
- There are no lazy stubs, and no code of a Vestra image runs while it loads. A pointer into another image, in a `static` or a witness table, is filled in by the loader or by the start function. On a system of §13.3 it is always the loader, which may make constant data read-only before the start function runs: that writes only to variables.
- A symbol carries the name of its package, and one of the same name elsewhere is never used instead. `@weak` has no effect between images, and the runtime symbols of §13 are hidden in each. Images may import from each other in a circle.
- One image has the `@panic_handler`: the system's if the target names one (§13.3), else the executable. The others use it.
- A `@thread_local` whose home is another image is reached through a function of that image, which the compiler calls.
- A function of a copied package, or one whose body its users compile, may have a different address in each image. Every other function and every `static` has one, except in an image that was opened while the program runs (§13.4) and in a library that was replaced (§13.5).
- An image is never unloaded. `StrConst`, `fn` values and witness tables may point into it for ever.

**Records.** Every image has a record, written by the compiler. Its first bytes are a mark and the identity of the compiler, in a form that never changes. It holds:

- the kind of the image, its target, fiber reserve, baseline processor, stack factor and settings for a whole build;
- the packages it contains, the conformances listed above, and the hashes of the interfaces it was compiled against and of its copied packages;
- the address of each item of an interface that it exports;
- the way to the record of each image it was built against, and of the system's image if the target names one (§13.3);
- for a `loadable` image, what §13.4 adds.

**The start function.** In every `program` with a `main` the compiler puts a function `vestra_start`, with the C convention, no parameters and an `Int32` result. It starts from its own record and follows it to all others, so nobody has to tell it which images there are, and makes the checks of this section. If they pass, it runs `main` and returns its status, 0 for `Unit`. If not, `main` has not run, it returns -1, and the variable `vestra_start_error`, a `Ptr[UInt8]?` that is otherwise `nil`, points to the reason, a text that ends in a zero byte. Whether it refused is told by `vestra_start_error` and not by the -1, which `main` may return too. Until the checks have passed it calls nothing in another image and uses no thread-local.

`vestra audit` reads the interfaces and audit records of all images of a program. A program that consists of one image has nothing to check, and no other rule of this section affects it.

### 13.2 The package manifest

Each package has one file, `Vestra.toml`, at its root, written in TOML 1.0. Paths in it are relative to the root, use `/`, and stay inside it, except those of dependencies, a `system` and a `host`. It describes and does not compute: it has no conditions, patterns or environment variables, and **a build runs no code of a package** beyond `comptime` (§10). An unknown key is an error.

**One file without a manifest** can be built too, as a program for an operating system that the compiler knows. It starts at the file's only `main`, which is declared as under `main` below, and its `panic` is `"abort"` unless the file has a `@panic_handler` or the tool is told otherwise. Its module may have any name, and it may import the packages that come with the toolchain. In a panic the file is given by its name alone (§9).

**Program arguments.** `main` has no parameters. The module `std.process`, which comes with the toolchain, has what the program was started with:

```vestra
public enum CommandLine {
    public static func arguments() -> Arguments
}
public struct Arguments {                              // Copyable
    public let count: Int                              // the program's name is the first
    public func bytes(_ index: Int) -> Span[UInt8]     // traps unless 0 <= index < count
}
```

`bytes(i)` is the argument without its zero byte, and its bound is the `Arguments` value (§5.4). An argument is bytes, which no system promises to be UTF-8: text is made with `Str.from(utf8:)` (§4.3). Arguments never change, so every thread and fiber reads the same ones, and any function that imports the module may read them. In a `comptime` evaluation `arguments()` is an error. The `main` that the compiler writes for the system keeps what it is passed, before any Vestra code runs, and every image of the program reads that. In a `c-library` image the program's `main` is not the compiler's, and `count` is 0. `std.process` is not declared where `cfg.os` is `freestanding` or `uefi`, or is one the compiler does not know.

**Facts about the package** hold wherever it is used:

```toml
[package]
name = "codec"
targets = ["vectraos-aarch64", "x86_64-linux"]     # in the order that §10 uses
features = ["simd", "trace"]
forbid = ["Mmio", "Asm"]
comptime-steps = 4_000_000

[[option]]
name = "tables"
values = ["small", "fast"]                         # the first is the default

[modules]
"codec" = ["src/codec.vst"]
"codec.huffman" = ["src/huffman/decode.vst", "src/huffman/tables.vst"]

[dependencies]
std = { toolchain = true }
platform = { path = "../platform" }
bits = { path = "../bits", features = ["wide"], options = { order = "msb" } }
```

- **`name`** is one identifier, and the first part of the name of each of its modules. So an `import` shows which package it reaches.
- **`[modules]`** lists every file of every module. A `.vst` file below the root that is not listed is an error, unless it belongs to a package nested there, which has a manifest of its own. So is a file that is listed twice, that belongs to a nested package, or whose `module` line does not agree.
- **`features`** are off unless a user turns them on. **An option** has one of its values, which are strings. For the package being built, both are given to `vestra build`. `cfg.has(name) -> Bool` and `cfg.option(name) -> StrConst` see those of their own package. Naming one it does not declare is an error, and so is comparing an option with a value it does not have.
- An entry that is repeated in `targets`, `features` or the `values` of an option is an error.
- **`forbid`** adds to what each module's header forbids (§8.4). **`comptime-steps`** is the budget of evaluations written in the package.
- **`[dependencies]`** names the packages that its modules may import: `path` is the folder of one, `toolchain = true` takes one that comes with the compiler, and `interface` names the folder with the interface files, one for each target, of one that was built elsewhere (§13.1). The interfaces it refers to are in the same folder, and its library is loaded without being named in `uses`. Packages may not depend on each other in a circle. What a dependency depends on cannot be imported through it. There are no version numbers.
- **`[[target]]`** defines a target: a `name`, a `base` that is known already, and optionally another `os`, `cpu` (the baseline processor), `guard-size` and `thread-local`, a `system` (§13.3), and `replaceable-libraries` (§13.5). The compiler knows some by name, such as `aarch64-macos`, `x86_64-linux`, `riscv64-freestanding` and `x86_64-uefi`. The baseline of the `riscv64` ones is RV64GC, with the `lp64d` calling convention. A target fixes `arch`, `os`, `endian`, `pointerBits`, the baseline processor, the guard size (§9.1) and the fiber reserve (§12.7). The definition may be used by every package that depends on this one, directly or not. Two definitions of one name in a program, or of a name the compiler knows, are an error. An `os` that `cfg.os` is compared with is that of a target the compiler knows or the package lists. `targets` orders §10 and says what `vestra build` makes; a package may be built for others, so a `match` on `cfg.os` needs a `default`.

**A program contains one build of each package.** Two packages of one name are an error. A package's features are those that any of its users asks for, so a feature should only add. Two users that ask for different values of an option are an error, unless the package being built lists that dependency itself and so decides. A package that comes from a library has the features and options it was built with, and a user that asks for others is an error.

**Build choices** count only in the package that is being built, and are ignored in a dependency. The exception is an image of a dependency that `uses` names: it is built as its own manifest says, with the profile and `[build]` of the package being built. In the manifest of a package `player`:

```toml
[[image]]
name = "player"
kind = "program"
main = "player.run"
uses = ["system"]
c-libraries = ["vulkan"]
panic = "abort"

[profile.debug]
stack-factor = 4
```

| Key of `[[image]]` | Meaning |
|---|---|
| `name`, `targets` | the name, and the targets it is built for if not all of the package's. Two images may share a name if they share no target |
| `kind` | `"program"`, `"library"` with a Vestra interface (§13.1), `"c-library"` (§13), or `"loadable"` (§13.4) |
| `main` | for a program under an operating system, the function it starts with, in the package being built. It has no parameters, no row and no `throws`, and returns `Unit` or `Int32`, the exit status |
| `entry` | for a freestanding program, the image of a system or a program that stands alone beside one (§13.3), instead of `main`: the symbol where it starts |
| `exports` | for a `library`, the image of a system (§13.3) or a program that opens images (§13.4), the packages whose interface it offers |
| `host`, `entries` | for a `loadable` image, the program that opens it, and the packages whose functions can be found (§13.4) |
| `copies` | packages without a `static` that are copied into the image instead of having one home. An image that uses this one and links the same package gets a copy too |
| `replaceable` | for a `library`, whether running programs can take a new build of it (§13.5) |
| `uses` | for a `program` or `library`, the Vestra libraries it is loaded with: images of this manifest or of a dependency's. A package that one of them exports, or the system's image (§13.3), comes from there, and every other one is linked in |
| `c-libraries` | the C libraries it is loaded with |
| `objects`, `linker-script` | object files made by other tools, and a script for the target's linker |
| `pie` | `true` for an image with an `entry` that can be loaded at any address. `false` if not given |
| `panic` | `"abort"`, `"hang"` or `"reset"`: a `@panic_handler` from the toolchain (§9), for a `program` or `c-library` |

- **A system the compiler does not know.** Where a target's `os` is none that the compiler knows, or it is freestanding or `uefi`, the toolchain cannot tell how a program starts, ends or loads a library. There `panic = "abort"` is an error. Unless the target names a `system`, so are `main`, `uses`, `c-libraries`, the kinds `library`, `c-library` and `loadable`, and `interface` dependencies: a program has an `entry`, and everything is linked in. §13.3 says what a `system` is.
- **A position-independent image** (`pie = true`). Every package linked into it is compiled position independent, as part of an executable: a `@thread_local` is still at a fixed offset from the thread pointer, and no call the program does not name is added (§13). Its `objects` are position independent too, and so is what its `asm` templates assemble to; a reference that is not is a link error. It is linked as a static position-independent executable, at address 0, which a `linker-script` does not change.
  - **Relocations.** They are records of the 64-bit ELF `Rela` form, of the target's relative type and no other, not packed, in one run from `__vestra_rela_start` to `__vestra_rela_end`. `__vestra_image_start` is the first address of the image, so its address is the load bias. Each record says: the word at `offset` plus the bias becomes `addend` plus the bias. The toolchain defines the three symbols; a `linker-script` defines them itself and places `.rela.dyn` between the first two. `vestra build --relocations` lists the records.
  - **The program applies them**, before it reads a `static`, or views a `const` in place (§5.4), whose value holds an address at any depth: a `StrConst`, an `fn`, an `@interrupt fn`, a `Ptr`, a `MutPtr` or a `dyn` value, or an optional of one. Until then such a `static` or `const` holds an unspecified value, which may be `nil` or invalid for its type, and reading it is outside §15. The compiler does not apply them and does not check this.
  - **The compiler makes no other word that needs relocating.** Its tables for `dyn` values and for a `match`, and what it uses to reach a `static`, a function or an `@extern` item, hold no address: each is reached relative to the program counter. So code that reads no such `static` or `const` runs correctly before the relocations are applied, `dyn` calls included.
  - `@weak` on an `@extern` item is an error, since whether it is there could not be known without a relocation. `pie` is an error on an image without an `entry`, on a target that is not 64-bit, and on a `uefi` target.
  - **The image of a system** (§13.3) may be one, with `exports`, and so may a program that stands alone beside it. All of this holds for them. The system's image has a table of dynamic symbols besides, with what it exports. What a system loads is never a `pie` image: it is a shared object, which the system relocates.
- **UEFI applications.** The `os` of `aarch64-uefi` and `x86_64-uefi` is `uefi`, so `cfg.os == .uefi` selects code for them, and `cfg.os == .freestanding` does not. Whatever this specification says of a freestanding target, or of one without a system, holds for them too, except as said here. Boot-service and runtime drivers are not covered.
  - **The image** is a `program` with an `entry`, written as PE32+ and linked with all it uses. Its code reaches its own items relative to the program counter. The only base relocations are of whole 64-bit addresses, which the firmware applies; any other is a build error. A `[[target]]` whose base is one of these keeps its `os` and names no `system`.
  - **The entry.** The firmware calls the function at `entry` with the image handle and the system table, so it is declared `@extern("efiapi")`, takes two pointers and returns the status as a `UInt`.
  - **Calls.** The C ABI of the target is that of UEFI: on `x86_64`, `@extern("C")` is `win64`; on `aarch64` it is AAPCS64, for variadic functions too. There is no red zone. On `aarch64` the compiler does not use `x18`.
  - **Stacks.** The guard size is 4096. The stack the firmware calls `entry` on has no guard region that this specification can rely on: until the program runs on a stack of its own with one (§9.1), running out of stack is outside §15.
  - **Fibers.** Until the program has left boot services and handles interrupts on stacks of its own, whoever resumes a fiber owes that no interrupt is taken while it runs (§12.7, obligation 4).
  - **No thread-local storage.** `thread-local` is `false` and cannot be set, so `@thread_local` is an error (§4.3).
  - **Object files.** `objects` are COFF, `linker-script` is an error, and module-level `asm` is as COFF has it. A section name is at most 8 bytes before any `$`, and a longer one is an error. One `@weak` definition of a symbol may stand beside one that is not weak, which is used; two `@weak` ones are a link error. The toolchain's runtime symbols are defined once for the image.
- `[profile.debug]` and `[profile.release]` are the two values of `cfg.profile`. Each may set `optimize` (`"none"`, `"size"` or `"speed"`), `debug-info` and `stack-factor` (§12.7, 1 if not given).
- `[build]` holds what is equal for everything linked together: `nofp = true` (§12.3).

### 13.3 Systems the compiler does not know

```toml
[[target]]
name = "vectraos-aarch64"
base = "aarch64-freestanding"
os = "vectraos"
guard-size = 16384
system = { path = "../root", image = "root" }
```

**`system`** names an image, in the manifest of the package at `path`. It is a `program` that has an `entry`, and may have `exports`, as a library has. Every other image for the target is loaded with it, except a program that has an `entry` too. That one **stands alone**, as on a freestanding target: everything is linked in, and it has a `@panic_handler` of its own. Neither it nor the system's image may have `uses`, `c-libraries` or an `interface` dependency. The package is no dependency of the one that defines the target, and other packages list it to import from it. Which threads, files, clocks and heap there are is for its packages to say.

**What the system owes** is a condition of §15:

1. It calls the program's `vestra_start` (§13.1) once, on a stack with a guard region of `guard-size` bytes, after every image is mapped, relocated and bound. It runs no code of the program or of a Vestra library before that, and never unmaps an image while the program runs.
2. It loads ELF shared objects: the program, its libraries and `loadable` images are all of that form. It applies the relocations that `vestra build --relocations` lists for the target. Vestra images have no copy relocations, indirect functions, lazy binding or initializers. What one of them imports from another is defined by exactly one image, so the order of lookup does not matter, and references within an image are bound when it is linked. §13.5 has exceptions for replaceable libraries. `vestra_start` and `vestra_start_error` are in the program's table of dynamic symbols. A library `ui` is the file `libui.so`, and says so in its `DT_SONAME`. Every image names the libraries it was built against in `DT_NEEDED`, but not the system's image, which is there already. Two libraries that a program is loaded with, of either kind, may not have one name. Where the system looks for a file is its own business. Initializers of a C library are the system's business.
3. Before Vestra code runs on a thread, that thread has the thread-local block of every image loaded with the program, at a fixed offset from the thread pointer. The block of the system's image is the first: it lies where the ELF convention of the architecture puts that of the executable. The others follow in any order. `thread-local` in the target is `true` if not given. If it is `false`, the system owes nothing, and `@thread_local` is an error (§4.3).
4. Its image has the `@panic_handler`, its own or its manifest's. In a program or library that is loaded with it, a `@panic_handler` and the manifest key `panic` are errors. A `c-library` keeps its own (§13).
5. It says what becomes of other threads when `vestra_start` has returned.

For systems it knows, the toolchain supplies all this.

### 13.4 Loading while the program runs

A program can open an image of kind `loadable` while it runs, and call functions in it. This serves extensions, and hot reload during development: the host opens a new build beside the old one and calls that from then on.

```toml
[[image]]
name = "game-code"
kind = "loadable"
host = { path = "../playerdev", image = "player-dev" }
entries = ["gamecode"]
```

**The host** is the `program` that opens the image. Naming it makes its package no dependency: nothing can be imported from it by that, and it joins no features. The host is built first, by itself, and the image is compiled against the interface files (§13.1) of the packages that the host or an image loaded with it exports. Those packages, and copied packages that the host's images contain, have the features, options, profile and `[build]` they were built with there; asking for others is an error. So is importing a package that those images contain and neither export nor copy. Every other package in the image is its **own**.

**Restrictions,** checked when the image is built. Several builds of one image may be open at once, and each has its own packages, an exception to §13.1's rule of one home. So:

1. **No state.** An own package has no `static` that is or holds, at any depth, an `Atomic` or a `RawCell`, and none that is `@thread_local`, `@noinit` or `@extern`. It has no module-level `asm`, no `@panic_handler`, and no `@symbol` or `@section` item. The image has no `objects`, `linker-script`, `c-libraries` or `panic`. An `@extern` function that it declares is one of a C library loaded with the host. State belongs to the host, which passes it in.
2. **No conformance that could clash.** In each conformance an own package declares, the type constructor or the protocol is from an own package.
3. **Nobody builds against it.** No interface file is written, and no `uses` or `host` names it.

**Entry points** are the `public` functions, and `public static` methods of `public` types, in the packages that `entries` lists, that are not generic nor in a generic type, have no `some` in their signature and, if they suspend, declare a budget (§12.7). `entries` lists own packages only. The build warns of a `public` function there that is none. The record of the image holds its own packages, its entry points with their types, the C functions it declares, and a digest of the file.

**The package `image`** comes with the toolchain. It has a `static`, and so one home: when its checks have passed, the start function stores there where the program's record is, in whichever image that home is. Until then, the functions below refuse every image.

```vestra
public capability struct Load { ... }          // private field
extension Load {
    public static func trusted() using Extern -> Load
}

public struct Image { ... }                    // private field; Trivial, Sendable, Shareable
extension Image {
    public static func open(_ path: Str) using Load throws(LoadError) -> Image
    public func find[F](_ name: Str) throws(LoadError) -> F
    public static func check(_ file: Span[UInt8]) throws(LoadError)
    public static func adopt(at base: Ptr[UInt8]) using Load, Extern throws(LoadError) -> Image
}
```

- **`open`** loads a copy of the file, so a later build may replace the file, and opening it again gives another image. It exists on systems that the compiler knows; elsewhere a package of the system's offers what suits it, written with the next two.
- **`check`** makes the checks below on the bytes of a file. A loader calls it before it maps anything, since a system's own loader may run code of a file that does not fit.
- **`adopt`** makes them again on an image in memory, except for the digest, and binds what it takes from the program's Vestra images, by their records (§13.1) and never by the name of a symbol. Whoever discharges `Extern` for it promises that `base` is where a file that `check` accepted, unchanged since, has been mapped and relocated, with its C functions bound and the data that `adopt` fills in still writable; that every processor can run it, that every thread sees it complete before it can get an `fn` from it, and that it is never unmapped once `adopt` has returned an `Image`.
- **`LoadError`** is `Discardable` and `Escapable`. It says which check failed, and holds the name of the package itself, not a view of the file.

**The checks.** "The program" here means the images loaded before `main` ran, not others that were opened since. An image is refused unless:

- its record says that it is `loadable`;
- its compiler, target, fiber reserve, baseline processor, stack factor and settings for a whole build are the program's;
- every interface it was compiled against, and every copied package it shares with the program, is in the program with an equal hash;
- none of its own packages is in the program, in any image, exported or not;
- the C functions it declares are in C libraries loaded with the program; for `adopt`, its caller sees to that;
- the digest in its record is that of the file.

Opening runs no code of the image and changes nothing that the program can see. An image that was refused leaves nothing behind.

**`find`** gives the entry point of that name: its module, the type for a `static` method, and its own name, as in `"gamecode.update"`. The compiler knows `find`. At each call `F` is an `fn` type, written or inferred and not a type parameter there, and the compiler passes a description of it, which is compared with the one in the record. It must **equal** the type that `addr` gives for the function (§12.3): parameters with their modes, result, row, errors, convention, budget and promises. A type that would only fit is refused, since nothing could adapt it. A type from an own package equals no type in any other image, nor one in another build of the same image.

```vestra
// in the image, in the package `gamecode`
public func update(_ state: inout State, _ events: Span[Event]) { ... }

// in the host, which exports the package of `State` and `Event`
func reload(_ path: Str) using Load throws(LoadError) -> fn(inout State, Span[Event]) -> Unit {
    let code = try Image.open(path)
    return try code.find("gamecode.update")
}
```

An `fn` found this way is like any other: it can be stored, sent to another thread, and called for as long as the program runs. A fiber that is suspended in an older build finishes there. An image with many entry points can have one that returns a struct of `fn`s, whose type the host exports.

**Authority.** Code that is loaded is trusted with the whole process, and the checks find an honest mistake, not an attack. A module that must not load code forbids `Load` (§8.4). It can still call `find` on an `Image` that it was given.

**Identity.** A function or `static` of an own package has another address in each build, and two types in two builds may have one name. So neither an address nor `Type.of(T).name` identifies one across images.

A package may be own in a `loadable` image and linked into another program as usual, so a release needs no loading: its program depends on `gamecode` directly.

### 13.5 Replacing a library while programs run

A system can let an edit to a library reach programs that are running. It loads a new build, a **generation**, beside the old one and leads calls to it. The new build may differ in the bodies of opaque functions, in the values of immutable `static`s, and by private items that are new. Any other change needs a restart. State stays where it is.

**This is outside the guarantees of §15,** unless the author of the change can vouch for the following. No check can.

> Every property of the `static`s of the libraries replaced, and of live values of their types, that any code relies on for §15 is kept by every generation, with old and new bodies running in any mixture, also of generations of different libraries. That includes safe code that makes a `capability struct`, a `unique` or a `linear` value.

For example, `static taken: Atomic[UInt8]` guards the one token of a device, and an edit swaps the meaning of 0 and 1. The new build is correct by itself and has no unsafe code. In a running program it makes a second token.

**Which libraries.** `replaceable = true` on a `library` image allows it, and `replaceable-libraries = true` on a target makes that the default for its libraries. Otherwise it is `false`. Both are errors on a target that names no `system` (§13.3). A replaceable library has no `objects` and no `linker-script`. Its interface files say that it is replaceable.

**How it is compiled.** An image reaches items through its **import table**: a word for each, filled in by a relocation that names the item's symbol. For a replaceable library:

- Its own code, too, calls the opaque functions of its interface through its table. Within the library such a function is as opaque as from outside: nothing is inferred from its body, its declared budget counts, and one that does not suspend runs on the worker's stack when a fiber calls it.
- Its **lasting** `static`s are those that are or hold an `Atomic` or a `RawCell`, or are `@noinit`. All images, itself included, reach them through their tables, and a constant that holds the address of one is filled in by its symbol. The place of a `@thread_local` comes from the table of the library too. Other images reach its immutable `static`s and its witness tables so as well.
- Nothing may lead to a lasting `static` past the table. It takes no `@section`, `@symbol`, `@visibility` or `@weak`, and no `sym:` operand names it. The library has no module-level `asm`. The linker leaves the words of the table alone, also where the item is in the same image.
- An `fn` value, or an entry of a witness table, that the library makes is the address in its own generation.
- Each call, and each use of a `static` as a place, reads the word once, as a relaxed atomic load. A borrow keeps that address until it ends. Two reads could mix the length of one generation with the pointer of another.
- The compiler concludes nothing about a `static` or a field that is not `public` from the code that writes it, since another generation may write something else.

**The description.** The record (§13.1) of a replaceable library also holds a digest of the file, and describes every package in it, `private` and local items included:

- **each type and protocol,** by a hash of its definition as resolved: fields or cases, attributes, whether there is a `deinit` and what it promises, the requirements of a protocol, and the layout and markers the compiler computed. For a generic type, whose layout is not computed yet, the `comptime func`s that its definition calls belong to it, with all they use. No other body does. A local type is named by its function, its name, and its place among those of that name;
- **each conformance,** by its type constructor and protocol, whichever package declares it, and a hash of the types, rows and error sets it binds, with what those use;
- **each closure** whose type a `some` result hides, as in the interface (§13.1);
- **each lasting or `@thread_local` `static`,** by its type, its attributes and a hash of its initial value, in which an address counts as the name of what it points at.

Comments and positions in the source are in no hash, here or in §13.1.

**The table in the record.** The record of every image of a program that uses a replaceable library, and of a `loadable` image, lists the words of its table that lead to one: the item, and whether the word **stays** with the first generation that has the item, as for lasting and `@thread_local` `static`s, or **follows** the newest, as for opaque functions, immutable `static`s and witness tables.

**The comparison.** Three functions of the package `image` (§13.4) serve the system, the first two also tools:

```vestra
extension Image {
    public static func describe(_ file: Span[UInt8]) throws(LoadError) -> Span[UInt8]
    public static func compare(_ old: Span[UInt8], with new: Span[UInt8]) throws(LoadError)
    public static func replaced(by base: Ptr[UInt8]) using Load, Extern throws(LoadError)
}
```

`describe` gives the description in a file, after checking the file's digest. `replaced` tells the package that the image mapped at `base` is the newest generation of its library from now on. `compare` takes two descriptions. It throws, and names what differs, unless:

1. both are of a replaceable library of one name, and compiler, target, settings, features, options, the packages contained, and the Vestra and C libraries used are equal;
2. the hashes of all interfaces, those exported and those compiled against, and of all copied packages are equal;
3. every type, protocol, conformance and closure that both have is equal. A conformance that only the new one has is for a type or protocol that is in no interface, or its package owns both;
4. every lasting `static` of the old one is in the new one, with equal type, attributes and initial value. The new one may have more. The `@thread_local`s of both are the same.

So a renamed flag, which would start again as free, is refused as a missing one. A lasting `static` that is no longer used stays in the source until programs restart.

**What the system owes,** beside §13.3:

1. A new generation is compared with **every** earlier one in the process, not only with the last, since values of all of them may be alive.
2. It is mapped and relocated beside them. So several images define one symbol, which §13.3 otherwise excludes, and a library imports symbols of its own, `private` ones included; the compiler gives each a name that no other has, and the same in every generation. A name that stays is bound to the first generation that has it, any other to the newest. A new generation gets no thread-local block of its own.
3. When the code and data of the new images are final, every processor that runs the program is made to see them, instructions included, before the first word is changed. Then the words that follow are changed in every image, older generations and `loadable` images included, each by one atomic store. They stay writable for that, or are made so. Nothing but the words of tables is changed: a constant that holds an `fn` or the address of an immutable `static` keeps it.
4. Several libraries may be replaced as one set. No order among them is promised.
5. `adopt` (§13.4) binds a `loadable` image as point 2 says, and does not run while words are being changed. The system calls `replaced` for each new generation after its words are changed.
6. It takes a new generation only with the authority to load code, `Load` (§13.4), and only where it has reason to accept the author's word. How that is given is its policy. `vestra audit` lists what matters for it: the unsafe code in a library and its `capability struct`s.

While words are being changed, and as long as a function of an older generation is running, one operation may use old and new bodies. With the author's word it stays within §15, but it may give a wrong answer or panic.

**Addresses.** A function or an immutable `static` of a replaced library has an address in each generation. An `fn` that was stored goes on calling the generation it came from.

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
BYTE        ::= (* any printable ASCII byte except '\' and the quote that ends the literal *)
NEWLINE     ::= (* a line end that separates, per §3 *)
sep         ::= NEWLINE | ';'
IDENT       ::= LETTER (LETTER | DIGIT | '_')*
              | '_' (LETTER | DIGIT | '_')+          (* bare '_' is reserved, never an IDENT *)
INT         ::= DIGIT (DIGIT | '_')*
              | '0x' HEX (HEX|'_')* | '0o' OCT (OCT|'_')* | '0b' BIN (BIN|'_')*
FLOAT       ::= DIGIT (DIGIT|'_')* '.' DIGIT (DIGIT|'_')* EXP?
              | DIGIT (DIGIT|'_')* EXP
ESCAPE      ::= '\' ('n' | 'r' | 't' | '0' | '\' | '"' | "'" | 'x' HEX HEX | 'u{' HEX+ '}')
STRING      ::= '"'  ( CHAR | ESCAPE )* '"'
              | '"""' NEWLINE ( CHAR | ESCAPE | NEWLINE )* NEWLINE '"""'     (* §4.4 *)
BYTESTRING  ::= 'b"' ( BYTE | ESCAPE )* '"'
BYTECHAR    ::= "b'" ( BYTE | ESCAPE ) "'"
COMMENT     ::= '//' (* any scalars up to the line end *)
              | '/*' (* any scalars, with nested comments *) '*/'
              (* trivia: removed before parsing; a line end after or inside one still counts *)

(* Keywords (56) *)
(* module import forbid func struct enum protocol extension typealias deinit
   let var const static return if else match case default
   for in while break continue do catch defer throw throws with using where
   comptime copy inout sink nonescaping some dyn linear unique capability fn
   try as derive true false nil self Self
   private internal package public *)
(* Contextual, reserved only where the grammar names them: read type asm addr volatile out lateout sym options clobbers *)

(* Compilation unit *)
file        ::= sep* module sep+ ((forbid-decl | import) sep+)*
                (declaration (sep+ declaration)*)? sep*
module      ::= attribute* 'module' dotted                 (* only @when, §10 *)
forbid-decl ::= 'forbid' type (',' type)*
import      ::= attribute* 'import' dotted                 (* only @when *)
dotted      ::= IDENT ('.' IDENT)*

declaration ::= attribute* visibility? ( func | struct | enum | protocol
                                       | extension | typealias | const | static | derive )
              | attribute* 'comptime' block           (* module-scope assertion; only @when *)
              | attribute* asm-stmt                   (* module-level assembly; only @when; '()' may be omitted *)
attribute   ::= '@' IDENT ('(' args? ')')?
type-attr   ::= '@' IDENT ('(' (STRING | IDENT ':' INT | type (',' type)*) ')')?
                                  (* @sendable, @shareable, @nopanic, @nofp, @without(Cap), @interrupt, @extern("C"), @stack(max: N) *)
visibility  ::= 'private' | 'internal' | 'package' | 'public'

func        ::= 'comptime'? 'static'? recv-mode? 'func' IDENT generics? params
                effects? ('->' type)? where? block?
recv-mode   ::= 'inout' | 'sink'
generics    ::= '[' gparam (',' gparam)* ']'
gparam      ::= IDENT (':' bound)?          (* type parameter *)
              | 'const' IDENT ':' type      (* constant parameter *)
              | 'using' IDENT (':' bound)?  (* capability-row parameter *)
              | 'throws' IDENT (':' bound)? (* error-set parameter *)
gargs       ::= '[' garg (',' garg)* ']'
garg        ::= type | const-expr | IDENT '=' type   (* type or constant: decided by name resolution *)
              | err-set                     (* only as the error argument of Result *)
              | row-arg | set-arg
              | 'using' IDENT '=' row-list | 'throws' IDENT '=' set-list   (* pinned associated row or set *)
row-arg     ::= 'using' row-list             (* argument for a capability-row parameter *)
set-arg     ::= 'throws' set-list            (* argument for an error-set parameter *)
row-list    ::= '(' (row-item (',' row-item)*)? ')'
set-list    ::= '(' err-set? ')'
err-set     ::= type ('|' type)*
row-item    ::= 'inout'? type
const-expr  ::= expr                         (* must be comptime-evaluable, §10 *)
params      ::= '(' (param (',' param)*)? ')'      (* ', ...' may end those of an @extern("C") declaration *)
param       ::= (IDENT | '_')? IDENT ':' pmode? type ('=' expr)?
pmode       ::= 'read' | 'inout' | 'sink'
effects     ::= ('using' row-item (',' row-item)*)? ('throws' '(' err-set ')')?
where       ::= 'where' constraint (',' constraint)*
constraint  ::= type ':' bound                        (* type bound *)
              | type '==' type                        (* same-type constraint *)
              | expr                                  (* comptime const-generic predicate *)

struct      ::= ('linear'? 'capability' | 'linear' | 'unique')? 'nonescaping'? 'struct'
                IDENT generics? where?
                '{' sep* (s-member (sep+ s-member)*)? sep* '}'
s-member    ::= attribute* visibility? ( ('var' | 'let') IDENT ':' type
                                       | const
                                       | 'deinit' block
                                       | func )
enum        ::= ('linear' | 'unique')? 'nonescaping'? 'enum' IDENT generics? (':' type)? where?
                '{' sep* (e-member (sep+ e-member)*)? sep* '}'
e-member    ::= 'case' variant (',' variant)*
              | attribute* visibility? (const | 'deinit' block | func)
variant     ::= IDENT ('(' (payload (',' payload)*)? ')' | '=' const-expr)?
payload     ::= (IDENT ':')? type

protocol    ::= 'protocol' IDENT generics? (':' type (',' type)*)? where?
                '{' sep* (p-member (sep+ p-member)*)? sep* '}'
p-member    ::= ('type' | 'using' | 'throws') IDENT (':' bound)?
              | attribute* 'static'? recv-mode? 'func' IDENT generics? params effects? ('->' type)? where?
              | attribute* 'comptime' 'static'? recv-mode? 'func' IDENT generics? params
                effects? ('->' type)? where? block    (* reflective default *)
              | 'comptime' block                      (* conformance requirement *)
extension   ::= 'extension' generics? type (':' type (',' type)*)? where?
                '{' sep* (ext-member (sep+ ext-member)*)? sep* '}'
                                                      (* leading @asserted on declaration for Sendable/Shareable only *)
ext-member  ::= 'type' IDENT '=' type
              | 'using' IDENT '=' row-list | 'throws' IDENT '=' set-list
              | attribute* visibility? (const | func)

typealias   ::= 'typealias' IDENT generics? '=' type
const       ::= 'const'  IDENT (':' type)? '=' expr
static      ::= 'static' IDENT ':' type ('=' expr)?       (* '=' omitted only with @noinit or @extern *)
derive      ::= 'derive' generics? '(' type (',' type)* ')' 'for' type where?

(* Types *)
type        ::= dotted gargs? | 'Self'
              | '[' const-expr ']' type
              | type '?'
              | type-attr* ('nonescaping' 'linear'? brands? | 'linear')?
                '(' (fn-param (',' fn-param)*)? ')' effects? '->' type
                                  (* '[' directly after 'nonescaping' / 'linear' opens a brand list *)
              | type-attr* 'fn' ('(' (fn-param (',' fn-param)*)? ')' effects? '->' type)?
                                  (* bare '@interrupt fn' is the non-callable handler code pointer *)
                                  (* a function type without 'nonescaping' or 'fn' is only a bound, §7.2 *)
              | '(' type ')'                          (* grouping *)
              | '(' type (',' type)+ ')'
              | 'some' bound | 'dyn' bound
brands      ::= '[' IDENT (',' IDENT)* ']'
fn-param    ::= pmode? type
bound       ::= type ('&' type)*             (* a function type beside '&' is parenthesized *)

(* Statements *)
block       ::= '{' sep* (statement (sep+ statement)*)? sep* '}'
statement   ::= ('let' | 'var') (pattern (':' type)? '=' expr | IDENT ':' type)
              | expr
              | '_' '=' expr
              | 'return' expr?
              | 'break' IDENT? | 'continue' IDENT?
              | (IDENT ':')? 'for'   ('inout' pattern 'in' expr | pattern 'in' 'sink'? expr) block
              | (IDENT ':')? 'while' (binding | expr) block
              | 'do' block ('catch' pattern? block)+
              | 'defer' block
              | lvalue assign-op expr
asm-stmt    ::= 'asm' ('(' (asm-arg (',' asm-arg)*)? ')')? '{' sep* STRING (sep* STRING)* sep* '}'
asm-arg     ::= 'volatile' ':' ('true' | 'false')
              | 'options' ':' '[' (IDENT (',' IDENT)*)? ']'
              | ('in' | 'out' | 'lateout' | 'inout' | 'const' | 'sym') ':' '[' (asm-opnd (',' asm-opnd)*)? ']'
              | 'clobbers' ':' '[' (STRING (',' STRING)*)? ']'
asm-opnd    ::= (IDENT | STRING) ':' '&'? expr
w-bind      ::= type ('=' '&'? expr)?
assign-op   ::= '=' | '+=' | '-=' | '*=' | '/=' | '%=' | '&=' | '|=' | '^=' | '<<=' | '>>=' | '&+=' | '&-=' | '&*='
lvalue      ::= IDENT | 'self' | lvalue '.' IDENT | lvalue '[' args ']'
scrutinee   ::= ('inout' | 'sink')? expr     (* of a match *)
binding     ::= 'let' pattern '=' 'sink'? expr | 'inout' pattern '=' expr

(* Expressions *)
expr        ::= literal | path
              | expr '(' args? ')'
              | expr '[' bracket-arg (',' bracket-arg)* ']'   (* index or instantiation: §3 *)
              | expr '.' IDENT | expr '?.' IDENT
              | expr '!'                              (* force-unwrap; same line as expr *)
              | unop expr | expr binop expr
              | expr 'as' type
              | if-expr
              | match-expr
              | 'comptime' (if-expr | match-expr)     (* conditional compilation branch, §10 *)
              | 'with' w-bind (',' w-bind)* block
              | '{' closure-head? sep* (statement (sep+ statement)*)? sep* '}'
                  (* where a block could also begin, '{' opens a block: parenthesize the closure *)
              | 'comptime' (block | expr)
              | ('try' | 'try?' | 'try!') expr        (* covers the whole expr to its right *)
              | 'do' block ('catch' pattern? block)+
              | 'copy' expr | 'throw' expr
              | asm-stmt                              (* Unit, or Never with 'noreturn' *)
              | 'addr' '(' path ('[' expr ']')? ')'
              | '[' (expr (',' expr)* ','? | expr ';' const-expr)? ']'
              | '(' expr (',' expr)* ')'
if-expr     ::= 'if' (binding | expr) block ('else' (if-expr | block))?
match-expr  ::= 'match' scrutinee '{' sep* arm (sep+ arm)* sep* '}'
closure-head ::= brands? ('using' row-list ','?)? (c-param (',' c-param)*)? '=>'     (* row-list: captured row, §8.2 *)
c-param     ::= (IDENT | '_') (':' pmode? type)?
bracket-arg ::= arg | type | err-set | row-arg | set-arg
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
pattern     ::= '_' | '-'? (INT | FLOAT) | STRING | BYTECHAR | 'true' | 'false' | 'nil'
              | ('let' | 'inout') IDENT
              | dotted                                (* one IDENT binds in 'let', 'var' and 'for'; else a const or a case, §6.2 *)
              | '.' IDENT ('(' (pattern (',' pattern)*)? ')')?
              | dotted '(' (field-pat (',' field-pat)*)? (','? '..')? ')'
              | dotted gargs? '(' pattern ')'         (* a member of an error set, §9 *)
              | pattern '?'                           (* an Optional that holds a match, §9 *)
              | '(' pattern (',' pattern)+ ')'
field-pat   ::= IDENT ':' pattern
```

Construction `Point(x: 1, y: 2)` and conversion `UInt64(1)` are calls whose head names a type; `[4]UInt8` is not constructible by call (use a literal).

In a type, postfix `?` binds tighter than `[N]`, `some`, `dyn`, and `->`: `[3]T?` is three optionals, `A -> B?` returns `B?`, and `dyn P?` is not valid (write `(dyn P)?`, `([3]T)?`, `((A) -> B)?`).

**Operator precedence (tightest first):**
postfix `()  []  .  ?.  !` → `copy  -unary  !  ~` → `as` → `* / % &*` → `+ - &+ &-` → `<< >>` → `&` → `^` → `|` → `.. ..<` → `== != < <= > >=` → `&&` → `||` → `??` → `try  try?  try!  throw`.

Binary operators are left-associative, except that comparisons and ranges do not chain (`a < b < c` is an error). The right operand of `??` may be a `throw` or `try` expression without parentheses, and takes everything to its right: `slot ?? throw e` is `slot ?? (throw e)`.

---

## 15. Soundness guarantees

These are the properties the rules are **designed** to give. None has been proved for the whole language. A model of the view and linearity rules is proved in part (§16), and reviews have found and closed holes in earlier drafts (§16).

For every well-formed Vestra program (outside discharged `RawMemory`/`Mmio`/`Asm`/`Extern` blocks, and assuming that the library types that contain such blocks uphold their own contracts, that every stack has its guard region, §9.1, that fiber runtimes meet the obligations of §12.7, that foreign code keeps what §12.3 asks of it, that the system does what §13.3 asks of it, that a position-independent image applies its relocations before it reads a `static` that holds an address, that a program for a `uefi` target keeps what §13.2 asks of it for stacks and fibers, and that the interface files and hashes of all images are what their compiler wrote and were checked as §13.1 and §13.4 say, and that no library was replaced in the running program without what §13.5 asks), a conforming implementation guarantees:

1. **Memory safety:** No use-after-free, no uninitialized reads, no out-of-bounds accesses, no null dereferences, no dangling `nonescaping` views, no invalid values produced by `as`.
2. **No use-after-move:** Consumed affine bindings (including moved struct fields and `.take()`n slots) are rejected statically.
3. **Transitive exclusivity:** No aliasing mutable accesses; `read` views cannot mutate through nested `MutSpan` fields; `MutSpan` cannot be duplicated. `RawCell` contents are the one exception and are reachable only under `RawMemory` or `Mmio`.
4. **No leaked linear resources:** Every `linear` value is consumed on every non-panicking control-flow path, including through everything a type holds (§5.8) and through generic and opaque types; there is no implicit drop. The one exception is what a `RawCell` in a `static` holds (§4.3): it is kept, and need never be consumed.
5. **Data-race freedom** (as §12.2 defines a data race): Only `Atomic[T]` may be mutated across threads/cores in safe code; every `static` is `Shareable` and every value a library hands across threads is `Sendable` (moving it, never aliasing it); `RawCell[T]` is not `Shareable` and raw pointers are neither `Sendable` nor `Shareable` unless their package asserts it, audit-visibly.
6. **Capability & boundary safety:** A function obtains authority only through its `using` row, the values passed to it, and what it can itself name and bind (§8.1); `@without(Cap)` rules `Cap` out for a whole call (§8.5); `capability struct`s cannot be stored in `static` or `const`; modules declaring `forbid Cap` can neither discharge `Cap` nor receive it; no file outside a module's manifest list reaches its `private` or `internal` members.
7. **Deterministic destruction, evaluation & reproducible `comptime`:** Live bindings run `deinit` in reverse declaration order at scope exit; evaluation is left to right; `comptime` evaluation is pure, bounded, and independent of the host.

---

## 16. Open questions

**Feature freeze (2026-12-26).** No feature is added until the text has been reviewed again and `conformance/effects/` has been checked against it. Corrections and removals continue. Two exceptions were made on 2026-12-27, after five kernel spikes had no safe way to write either: repeat literals of values that are not copied (§11), and `dividingChecked` and `remainderChecked` (§4.1). The pattern `p?` followed the same day (§9), then a declaration for `shuffle` (§11) and doubled braces in `asm` templates (§12.3). Dynamic linking is not frozen: it must be added (below). On 2026-12-28, after the VectraOS spikes, a further exception was made for `slice` and `Span.split(at:)` (§5.3), since safe code could not take part of a span. It has not been independently reviewed, and it is not in the models of `proofs/`. A warning was also removed (§8.1). On the same day the owner added multi-line string literals (§4.4), so that a block of assembly needs no quotes on each line. A further one followed, for `linear` values in a `RawCell` in a `static` (§4.3): without it a kernel table needs raw memory. It weakens what `linear` promises for what is kept there. A review by a second model the same day found routes that moved values out of a `static` or out of a temporary view, and a lock in the samples that let a view escape; these were closed, and the rule was narrowed to cells. It is not in the models of `proofs/`.

**Open.** Each needs a decision, and those marked † wait for the core calculus below.

- **A core calculus for §5.3–§5.5.** Started (`docs/05-core-calculus.md`): an executable model of places, bounds and linearity, tested by search. Proved so far (`proofs/`): calls, signatures, structs, optionals, stores through views, branches, loops, early exits, `nonescaping` closures, errors (`throws`, `try`, `catch`), and arrays and spans of a fixed number of elements, together. Proved in part: a callee that rearranges the views behind its parameter (only the slots directly behind it). It lacks escaping closures, `dyn`, generics, fibers and `deinit`. `docs/06-model-coverage.md` lists, rule by rule, what each model covers and what neither does. No person has reviewed it. Until that is done, those sections take corrections only: no new way to make, store or widen a view.
- **† Bounds finer than one per value.** Reading a view field yields the bound of the whole struct, so a parser that holds an input and an arena cannot return a token tied to the input alone. The candidate is to let `@bounded` name a field path (`through: self.input`). It is sound only if a callee that takes the struct `inout` cannot move a view from one field to another, which §5.4's store rule now allows.
- **† Heap containers of views.** `Vec[Str]` and `HashMap[Str, V]` are rejected, since no view may be written through a pointer. Offsets into the source are the present answer.
- **† Forked fibers that borrow.** A closure given to `scope.fork` must own what it uses, because an ordinary borrow ends with the call. The candidate is a parameter tied to a scope's brand, whose closure may borrow places and capabilities declared outside the scope until the scope ends.
- **Destroying a value of abstract type** in `@nopanic` and `@without` code (§8.5, §9.1). Only a type known `Trivial` qualifies, so generic code of that kind cannot drop a `unique` handle that has no `deinit`, or an `Atomic`. The candidates are a derived marker for "destroying it runs no code", or judging it at each instantiation, as `@threadbound` is. Related: a combinator needs one version for each promise.
- **Dynamic linking.** All of it is specified (§13 to §13.5), and all but §13.5 is built. The reasons are in `docs/07-dynamic-linking.md`.
- **Built-in names.** Only the six of the standard protocols are reserved (§7.3). A module may declare a `Span` or a `Suspend` of its own, and the text does not say what built-in rules then mean.
- **Operands of `asm`:** which types they may have, which class of register each gets, and what an `out` value of type `Bool`, an enum or a pointer must satisfy (§12.3).
- **Defining C variadic functions,** and checking a layout against C headers.
- **Front-end definitions:** the rest of name qualification, and inference of constant arguments.
- **Packages:** fetching them, version numbers, and how a test is written.

**Decided (2026-12-04), recorded here because each reverses or extends an earlier position:**

- *Accepted (2026-12-27), tested by search, not reviewed by a person:* a function value is a source of a call's result only if the result could hold it, or a view of something `nonescaping` (§5.4). It is the default list that changes, and any list is safe (`proofs/`). Before that, the result of a search that takes a predicate could not be used in the next statement.
- *Accepted (2026-12-27), from writing five spikes of kernel code, not yet independently reviewed:*
  - A value too wide for a `@bits(N)` field traps (§6.3, §9.1). The text did not say, and could be read as cutting it off.
  - Contradictions: `as` may give a `@bits(1)` `Bool` or an enum without gaps (§4.2), an `asm` `sym:` operand may name an `@interrupt` handler (§12.3), and `asm` is an expression (§14).
  - Gaps filled: conversions that cannot fail in `@nopanic` code (§9.1), the signatures of `Atomic` (§12.2), combinations of `@repr` (§6.3), `@naked` functions and pinned operands (§12.3), dotted constants in patterns (§6.2), shift amounts (§4.1), and unused type parameters (§7.2).
  - `addr` is a contextual word and no longer a keyword (§3), since it is a common name in kernel code.
- *Accepted (2026-12-27), from comparing the compiler with the model, not independently reviewed:* a block may not bind one name twice (§4.3).
- *Accepted (2026-12-27), from an audit of the compiler's checker, not independently reviewed:* what makes a place known to be `nil`, and a struct whose linear fields are all `nil` (§5.5, §5.7; the second is in the model and proved); one conformance for a type constructor and a protocol, and the visibility of conforming methods (§7.3); `==` on an `enum` needs a conformance (§7.3); equal last parts of imports (§13); constant indexes and shift amounts for each lane (§11); float literals too large for their type (§4.1); `sink` and `Extern` in C signatures (§12.3); arms that can never be taken (§6.2), `nil` without a context (§9), and the depth of `comptime` calls (§10).
- *Corrected (2026-12-31) after an independent review, which found each of these unsound:* a `match` scrutinee is borrowed while guards run (§5.6); what holds a suspending `nonescaping` function value is never replaced (§7.4); a requirement called at compile time runs the type's own method (§10); and an enum in a `@bits(N)` field has exactly the cases `0..<2^N` (§6.3). The wording is not independently reviewed.
- *Accepted (2026-12-31):* `?.` does not wrap a field that is an Optional a second time, `try` does not apply through `?.` (§9), and no `deinit` runs at compile time (§10). The wording is not independently reviewed.
- *Accepted and built (2027-01-01), RFD 10, an exception to the freeze:* a call that does not return ends its path (§5.7) and is an exit for `linear` values (§5.5). It is not in the core calculus or in `proofs/`, and the wording is not independently reviewed.
- *Accepted (2027-01-01), RFD 11, an exception to the freeze:* `pie` for the image of a system and for a program that stands alone beside one (§13.2), and four things a loader has to know (§13.1, §13.3). Built. The wording is not independently reviewed.
- *Accepted and built (2027-01-02), an exception to the freeze:* the closure given to `Self.make` may give a field what a captured view views (§5.4, §10), so that a type that holds views can be built by a derived default. An independent review found the rule sound, and holes in how the compiler checked it, which are closed. It is not in the core calculus or in `proofs/`.
- *Accepted (2027-01-01):* two definitions of one external name are refused unless one is `@weak` (§12.3), and the bits of a `NaN` made at compile time are fixed (§10). The wording is not independently reviewed.
- *Accepted (2026-12-29), RFDs 1 to 5 (`docs/rfd/`), exceptions to the freeze; the reference compiler has them. The wording was independently reviewed twice; the corrections from the second pass are not reviewed again:* an argument that is copied out conflicts with less (§5.6); `&+=`, `&-=` and `&*=` (§4.1), which were declined on 2026-12-26; counts of bits, `byteSwapped` and saturating lanes (§4.1, §11); `Str.from(utf8:)` (§4.4); and `@when` on a file (§10).
- *Changed (2026-12-29):* a `Span` of a `const` or a byte-string literal views static data, one copy that lasts as long as the program, and not the fresh value that another use of it gets (§4.3, §5.4). The checker had accepted such spans as if this were so while the compiler made a temporary.
- *Accepted and built (2026-12-29), RFD 9:* `std.process` with `CommandLine.arguments()`, as in Swift; `main` keeps no parameters (§13.2). The wording is not independently reviewed.
- *Accepted and built (2026-12-29), RFD 8:* `pie` on an image, with the program applying its own relocations, and the targets `aarch64-uefi` and `x86_64-uefi` (§13.2). The wording was independently reviewed once; the corrections are not reviewed again.
- *Accepted (2026-12-29), RFDs 6 and 7, exceptions to the freeze; the reference compiler has them. The wording is not independently reviewed:* a `do` catches `throw` as well as `try` (§9), and an `asm` block in a function defines numbered labels only (§12.3).
- *Accepted (2026-12-27):* replacing a library while programs run (§13.5), off by default and outside §15 unless the author vouches for the change. An independent review of the wording found two holes, a changed type behind a `some` result and ways past the import table, which are closed. The corrected wording has not been reviewed again, and no compiler has it.
- *Corrected (2026-12-27) after an independent review of §13.3 and §13.4:* the checks find the program from any image, look at the kind of an image and always include the system's; the system unmaps nothing and runs nothing before the check; what a record holds; what the caller of `adopt` promises; programs that stand alone beside a system. The corrected wording has not been reviewed again.
- *Accepted (2026-12-27):* loading images while the program runs (§13.4). The design and this wording were independently reviewed. Built 2027-01-02.
- *Accepted (2026-12-27):* systems the compiler does not know, the start function and the records of images (§13.1, §13.3). The design and this wording were independently reviewed. Built 2027-01-01.
- *Accepted (2026-12-27), from implementing the manifest, not independently reviewed:* which checks an inactive branch gets (§10); `cfg.option` gives a `StrConst`; repeated entries and unknown option values are errors (§13.2).
- *Corrected (2026-12-27) after an independent review of §12.3, §13, §13.1 and §13.2:* a budget in another image leaves out no closure (§12.7); every conformance that could clash is listed (§13.1); a function pointer that comes from C has `Extern` in its row (§12.3); one stack factor for a program (§13.1); no `main` or dynamic library on a system the compiler does not know, unless the target names one (§13.2, §13.3). The corrected wording has not been reviewed again.
- *Accepted (2026-12-27), not yet independently reviewed:* the format of the package manifest (§13.2), with where a program under an operating system starts, and a panic handler chosen in the manifest (§9). The reference compiler has it.
- *Accepted (2026-12-27):* dynamic libraries with a Vestra interface that load with the program (§13.1). An independent review attacked the design twice, but has not seen this wording. Built 2027-01-01, and its thread-locals and audit 2027-01-02.
- *Accepted (2026-12-27), not yet independently reviewed:* dynamic libraries with a C interface (§13). The types an `@extern` signature may hold are listed, nothing unwinds through Vestra, and `asFunction` turns an address into a foreign function (§12.3).
- *Accepted (2026-12-27), from a compiler author's questions, not yet independently reviewed:*
  - A view of a capability bound to a place is a view of the place (§8.2).
  - What a `where` constraint may name, and what the header of an extension may look like (§7.2); a method with a receiver has no `addr`, and braces in an `asm` template are doubled (§12.3); `shuffle` has a declaration (§11).
  - The pins of `dyn P` and of `P` in a row include what `P` inherits (§7.3). Without that, an inherited method returned a value of unknown type.
  - A binding declared without a value gets its first one whole, a `let` once on each path (§5.7); a scrutinee is held while a binding from it is live, and bare names under `inout` bind `inout` at any depth (§5.6); members of a protocol have different names (§7.3).
  - An exception to the freeze: the pattern `p?` for an `Optional` that holds something (§9). `match` was promised over optionals, with no way to reach the value.
  - The value of a foreign function has `Extern` in its row (§7.3). Without that, a pointer to it could be called with no capability.
  - A `deinit` has `self` as `inout` (§6.1); an integer literal may adopt a float type that holds it exactly (§4.1), and waits for the other arguments when a type argument is inferred (§7.2); moving every linear field out consumes a struct that is not itself declared `linear` (§5.5); a conformance's labels match (§7.3).
  - Details: quotes in byte literals, `as` at a line break, negative float patterns, `@when` on module-level blocks, constant orderings, arrays without `derive`, and the panic handler's signature.
- *Accepted (2026-12-27), from starting on code generation; corrected after an independent review, which has not seen the corrections:*
  - When temporaries are destroyed, and that the parts of a value go in reverse order (§5.5); an index is checked at the store, and what `p op= e` means (§5.6).
  - What the compiler may choose about calls (§13), `nil` in unused bit patterns (§9), and inlining and temporaries in a stack need (§12.7).
  - The variable of a `for` over a `MutChunks` may be written through (§7.5). Before that, every such loop needed a second variable.
  - What covers a `Bool`, and repeated alternatives (§6.2); type arguments from literals, a limit on instantiation, and `some P` as a parameter (§7.2, §7.3); how a reflective default is checked, and what it may call (§10).
- *Accepted (2026-12-27), from designing the backend, not yet independently reviewed:* `put` uses the old value of its slot (§5.5); an escaping closure captures only the place it names (§7.4); the file name a panic reports (§9); where a field's offset is measured from (§10); how `inout dyn P` is passed (§13); and building one file without a manifest (§13.2).
- *Accepted (2026-12-27), from an open point of that design, not yet independently reviewed:* the two kinds of `derive`, what the four provided protocols do, and the two forms of a walk (§10). A second review found this and the two entries around it wanting in detail, and unsafe twice: a view could outlive the two words of an `inout dyn P` (§13), and an early exit destroyed the temporaries around a block before its `defer`s ran (§5.5). Both are corrected. Before that, the text asked every field to conform to a protocol whose default never needs it, and denied enums the defaults that they have.
- *Accepted (2026-12-27), a gap left by the entry above, not yet independently reviewed:* declarations for `Eq`, `Ord`, `Hash` and `Clone`, with `Ordering` and `Hasher`; which built-in types conform; and what a hasher is fed (§7.3, §10). `hash` is generic over the hasher, so that it costs no indirect calls. A third review found that a view could outlive the two words of a protocol capability (§8.2), that a whole build under `nofp` could not use generic `==`, and gaps around `nil`, constants in patterns and built-in types. All are corrected; the corrections are not reviewed again.
- *Accepted (2026-12-28), from generating code, not yet independently reviewed:* a written value for every case of an enum with a raw type (§6.2), and reductions and `select` on lanes (§11).
- *Accepted (2026-12-27), after a fourth review, which was the first of §12.7 as a whole; the corrections are not reviewed again:* what a `@thread_local` may hold (§4.3), where a suspending `nonescaping` function value may be kept (§7.4), and the rest of the corrections to fibers (§12.7). Before them a thread-local could lead to a data race, and a closure in a field to a stack that overflows. The rule for by-value parameters covers receivers (§5.4), and `@nofp` code does not call `memcpy` (§12.3).
- *Accepted (2026-12-27), from generating code, not yet independently reviewed:* the standard protocols at compile time and what may not leave a `comptime` block (§10), which types `audit --unsafe` lists (§12.7), which fiber operations are `@nofp` (§12.7), how a named `asm` operand prints (§12.3), the initializer of a `@repr(union)` struct (§6.3), the riscv64 baseline (§13.2), and what is assumed of a freestanding machine (§13).
- *Accepted (2026-12-27), from implementing the compiler:* an unknown attribute is a compile error (§3); the order in which type arguments are inferred (§7.2); a variable live across a suspension counts toward the stack need as written (§12.7); and how long a `@threadbound` value is live (§12.7).
- *Accepted (2026-12-26), from comparing the text with the models rule by rule (`docs/06-model-coverage.md`), not yet reviewed by a person:* three bounds in §5.4 that were too small. A view made through a `Span` has the bound of that `Span`; a temporary `MutSpan` is a source where the result may view it; and a function value is bounded by what it captures, so a callee may keep it in what it returns and its borrows then last as long (§7.4).
- *Accepted (2026-12-26), from adding closures to the core calculus, not yet independently reviewed:* a `nonescaping` function value that is not `@shareable` cannot be copied (§5.2) or used through a `read` borrow of what holds it (§7.4), and a closure that may run again knows nothing of its captured slots (§5.7). The first two let a closure run inside itself; the third lost a `linear` value.
- *Accepted (2026-12-26), from joining the proofs, tested by search, not yet independently reviewed:* a callee may not store one part of an argument behind another part (§5.4). The caller could not see that its slot then held a view of something else, and the view could be used after its source had changed.
- *Accepted (2026-12-26), from joining the proofs, proved for the core calculus, not yet independently reviewed:* a `@disjoint` result holds its sources as the arguments held them, and not all of them `read` (§5.4). A result that reached a `MutSpan` could be used after a read of what it views.
- *Accepted (2026-12-26), from the core calculus, tested by search, not yet independently reviewed:* a function whose result can write needs a source that can write, or `@disjoint` (§5.4). This replaces the rule that two writable views of one source take turns (§5.3 rule 6), which was unsound: a callee given an object and a view minted from it could not see that they overlap. The distinction between anchors and ordinary sources goes with it, and the author of a mint may no longer rely on the caller's exclusivity (§12.1).
- *Accepted (2026-12-26), from a third external review, fixes not yet re-reviewed:*
  - Holes: a `@thread_local` accessor cannot hand back a view (§4.3), and `@threadbound` spreads through type arguments (§5.8).
  - Contradictions: an atomic pointer is neither `Sendable` nor `Shareable` (§7.3), and the two rules for the body of a `@disjoint` function agree (§5.4; the special one has since been removed).
  - `as` needs a layout this specification fixes, and no longer needs equal alignment (§4.2).
  - Gaps filled: `==` on pointers (§12.1), repeat literals (§11), capability names as values (§8.1), whose manifest and which files `cfg` branches are checked against (§10), and where a budget is written (§12.7).
  - Declined under the freeze: wrapping compound assignment (`&+=`) and `addr` of a field inside an array element.
- *Accepted (2026-12-26), not yet independently reviewed:* room for fibers is reserved in a separate step that can fail, before any closure is given (§12.6). An error from `zipPar` or `fork` itself is impossible, because they own `linear` closures.
- *Accepted (2026-12-26), from a second external review, not yet re-reviewed:*
  - `as` rejects unions as a source (§4.2). `try` is an operator on a `Result`, as its precedence always said (§9). `Sendable` is judged by how each capture is made (§7.3). `through:` cannot strip `@threadbound` (§5.4).
  - Forming a suspending closure no longer counts toward the stack, so recursion through new fibers is legal (§12.7).
  - A `catch` may name a concrete error on an abstract set, and a call that fixes its set as empty needs no `try` (§9).
  - New for systems work: external data symbols and thread-local statics (§4.3); `loadAs` (§4.2); 128-bit integers (§4.1); `packed(N)` and bit order (§6.3); `embedBytes` (§10); `asm` constants, symbols, options and module-level blocks, `@cpu`, `@nofp`, UEFI and variadic calls (§12.3); the runtime symbols (§13).
- *Accepted (2026-12-26), from an external review of the text, fixes not yet re-reviewed:*
  - A function type without `nonescaping` is only a bound; the erased, 32-byte form drafted earlier the same day is removed (§7.2, §7.4).
  - An escaping closure that is not `linear` cannot change its captures, and using a `nonescaping` function value is an exclusive access (§7.4). Re-entering a closure could alias a capture.
  - `@threadbound` values cannot be held across a suspension; budgets exclude the closures passed in; a fixed reserve makes budgets independent of inlining (§12.7).
  - Error-set patterns work for sets of any size, and what may be done with a set value is stated (§9).
  - `@nopanic` counts every destruction, and a conformance may promise more than its requirement (§7.3, §9.1).
  - Pointers are derived without going through an integer (§12.1); nullable and double-word atomics (§12.2); two forms of interrupt handler (§12.3); zero-sized types (§6.3); reflection of `Fiber`, error sets and bit fields (§10).
- *Accepted (2026-12-26), not yet independently reviewed:* `Suspend` and `Fiber` are compiler-known, and only suspending functions use a fiber's stack, whose exact size is computed (§12.7). This replaces the guarded stack for each fiber drafted earlier the same day. A small prototype (`experiments/fibers/`) supports the cost: 360 bytes for a sleeping fiber against 16 KB. It has no `dyn` budgets, borrowed closures, interruption or second worker.
- *Accepted (2026-12-26), to support effect-oriented programs in the style of ZIO, not yet independently reviewed, and not yet tried in a library:*
  - Function types are bounds, and a closure checked against one keeps its own type and size (§7.2, §7.4).
  - `throws` takes a set of errors, `try` widens into a larger set, and `[throws E]` abstracts over one (§9). This reverses "no implicit error widening".
  - Protocols may have associated rows and error sets (§7.3).
  - Rows may be bounded by `Shareable`, and a `nonescaping` closure may capture a row (§8.2).
  - Scheduling, structured concurrency and interruption are library code (§12.6).
- *Accepted (2026-12-26), from a language-design review, not yet independently reviewed:*
  - The organizing rule no longer claims that unsigned behaviour cannot occur; `@without(Cap)` gives that guarantee where it is wanted (§2, §8.5).
  - `==` on arrays yields `Bool`, and lane-wise comparisons have their own names; array layout and fused multiply-add are fixed (§11).
  - An erased representation for escaping function values (§7.4), since removed.
  - The C++20 memory model is adopted and `atomicFence` added (§12.2). Stack exhaustion is a guarded fault (§9.1).
  - Potentially misaligned packed fields cannot be borrowed (§6.3); `Span.of` and `MutSpan.of` view a single place (§5.3).
  - `defer` (§5.5), and ending a value without its `deinit` by destructuring it in its defining file (§5.7).
  - Saturating arithmetic, `.toChecked`, unaligned raw access, named calling conventions, and a fixed choice of configuration for inactive `cfg` branches (§4.1, §12.1, §12.3, §10).
- Arithmetic overflow and out-of-range shifts trap in every profile (§4.1). The prototypes wrapped in release (decision of 2026-12-01).
- `unique struct` declares a move-only type (§5.2). Without it a token struct is `Trivial` and copies silently.
- `as` checks visibility at every depth and refuses type parameters and brands (§4.2); tuples are transitively `linear` and `nonescaping` (§5.4, §5.5); `derive` requires every field visible (§10). The first two close holes found by porting the conformance cases.
- *Accepted, not yet independently reviewed:* a `Sendable` closure changes none of its captures (§7.3); for `Sendable` and struct capabilities, generic types and pointers hold their type arguments (§5.8); an `@interrupt` function cannot be called (§12.3); unions cannot be derived (§10).
- *Accepted, reviewed once and corrected since:* a `@bounded` attribute narrows view bounds, replacing the earlier deferral (§5.4); only the compiler's own `split` and `chunks` yield simultaneous mutable pieces of one view (§5.3); an `Mmio` discharge carries the obligations of a `RawMemory` one (§12.1); a type may be both `linear` and `nonescaping` (§5.4); no `static` holds a struct capability at any depth (§8.3).
- *Accepted, not yet independently reviewed:* statics are initialized at compile time and defined once (§4.3); storage behind a pointer is reached through raw views and four whole-value operations, with a closed list of obligations, and `Atomic[T]` has a promised layout (§12.1); volatile ordering and the memory effect of `asm` are defined, and device barriers stay library code (§12.2, §12.3).
- *Accepted (2026-12-23), not yet independently reviewed:* a closure's row is inferred where a row parameter is undetermined, and row arguments can be written (§8.2); a smaller row fits a larger one where no allocation can be needed (§8.2); `linear` closures run exactly once and may capture `linear` values (§7.4).
- *Accepted (2026-12-23), not yet independently reviewed:* the results of a `@disjoint` function may be used side by side (§5.3, §5.4). This extends the exception made for `split` and `chunks`. The body is checked, and the promise of disjointness belongs to the `RawMemory` discharge that mints the view.
- *Accepted (2026-12-26), from senior PL review, not yet independently reviewed:*
  - Distinct writable fields/elements of a single struct, tuple, or array (including after destructuring) do not suspend each other (§5.3 rule 6, §5.4); mutual suspension applied to views obtained from separate expressions sharing an ordinary source, and has since been removed.
  - Struct capabilities are declared explicitly with `capability struct` (implying `unique`, barred from `static`/`const` modularly), and capabilities support `using inout Cap` / `with Cap = &place` so stateful capabilities can be written without `RawMemory` (§8.1–§8.3).
  - `Sendable` (safe to move across cores) and `Shareable` (safe to read concurrently across cores, required for `static`) are distinct derived markers: `RawCell[T]` is `Sendable` when `T: Sendable` and not `Shareable`; `Ptr[T]`/`MutPtr[T]` are neither; both may be `@asserted` (§4.3, §7.3, §15).
  - `match inout` / `if inout` / `while inout` and `for inout` allow in-place mutation of enum payloads and elements without moving (§5.6, §7.5).
  - `nonescaping linear` closures combine non-escaping borrows with once-only execution and `linear` capture consumption (§7.4).
  - Implicit-copy 64-byte threshold uses canonical 64-bit layout so type-checking is target-independent, and generic `T: Trivial` requires explicit `copy` (§5.2).
  - Function pointers `fn(...) -> ...` (and non-callable `@interrupt fn`) are distinct from capturing closure types (§7.3, §12.3, §14).
  - Closed spec and grammar gaps: generic `extension`/`derive` and full `where` constraints (§7.2, §10), `dyn`-compatibility rules (§7.3), `for`/range iteration (§7.5), `typealias` and `let`/`var` field rules (§6.1), `unique enum`/`enum` `deinit`/no `deinit` on `linear` (§5.5, §6.2), `const` type restrictions (§4.3), `throws` without `try` and exhaustive multi-`catch` (§9), `@nopanic` `deinit`, constant-safe ops, and `withElement`/`withMutElement` (§9.1), integer SIMD `.shiftedWrapping` consistency (§11), `Float.toSaturating` and `MIN % -1` (§4.1), and grammar fixes (`IDENT` vs `_`, `comptime if`/`match`, closure param types, `with` as expression, `?.`/`->` newlines, `?` precedence) (§3, §14).
- Every view has a bound, checked where a function returns one and wherever one is stored; only a `read` argument declared `Primitive`, pointer or `StrConst` fails to bound a result (§5.4).
- A `dyn P` is a borrowed view and owns nothing (§7.3); a `some P` result is linear and `nonescaping` unless its bounds say otherwise.
- `Escapable` is a derived marker (§7.3). `RawCell[T]` holds its `T` and has a consuming `unwrap` (§12.4).
- Initialization state, partial moves and known-`nil` are flow-sensitive rules (§5.7).
- Reflection lists every field but reads and builds values only inside a `derive`d default (§10).
- `Sendable` is a derived marker (§7.3). The prototypes omitted `Send`/`Sync` while `spawn` was in the language; with concurrency in libraries the compiler no longer sees the thread boundary.
- `nonescaping` closures capture by borrow (§7.4).
- `@nopanic` is a checked attribute, required on the panic handler (§9.1).
- `@kernel_init`, the barrier audit and compiler-emitted vector tables are library idioms, not language features (§12.5).
