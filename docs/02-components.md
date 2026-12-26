# 2. High-Level Component Design

This document details the internal design, data structures, algorithms, and contracts of each subsystem in `vestrac`.

---

## 2.1 Driver, Manifest & Module Loader (`VestraDriver`)

### Responsibilities
- Parse CLI invocations (`check`, `build`, `audit`, `dump-ast`, `dump-vil`, `dump-ir`).
- Load package manifests (`Vestra.toml`) or ad-hoc `--lib <file.vst>` inputs (for `conformance/run.py`).
- Enforce **closed modules** (§6.1, A8): every module's file set is fixed by the manifest (or by the `--lib` list in single-file check mode). If a file outside a module's declared file list writes `module foo.bar`, emit `error[closed-module]`.
- Construct `TargetConfig` (triple, pointer width, endianness, alignment table, atomic widths) and `CfgEnv` (`arch`, `os`, `endian`, `pointerBits`, `profile`, manifest features/options).
- Propagate package-level `forbid` declarations to every module in the package, merged with each file's `forbid` headers.

### Audit Mode (`vestrac audit`)
Because the front-end already resolves every capability discharge, linkage attribute, and `asm` block, `audit` is a pure read-only visitor over the checked AST/Sema tables:
- `--unsafe`: emits every `with RawMemory | Mmio | Asm | Extern` block and every `@asserted extension T: Sendable`, paired with its attached `// Safety:` comment (and errors if the comment is absent, §12.1).
- `--capabilities`: prints each function's resolved `using` row.
- `--asm`: prints every `asm(...) { ... }` block with file, line, operands, clobbers, and template text.
- `--linkage`: prints every `@section`, `@symbol`, `@weak`, `@visibility`, `@naked`, `@panic_handler`, and `@extern` item.

---

## 2.2 Core Infrastructure & Diagnostics (`VestraCore`, `VestraDiagnostics`)

### Key Data Structures
- **`SourceFile` & `SourceManager`**: Holds immutable `ContiguousArray<UInt8>` UTF-8 buffers and precomputed newline byte-offset tables for O(log N) `(line, column)` lookup.
- **`SourceSpan`**: `{ fileID: FileID, start: UInt32, end: UInt32 }` (12 bytes, `Sendable`, `Hashable`).
- **`StringInterner`**: Deduplicates identifiers and literals into `SymNameID(UInt32)`.
- **`Diagnostic`**:
  - `severity`: `.error`, `.warning`, `.note`
  - `tag`: `DiagnosticTag` (maps 1:1 to conformance tags such as `.useAfterMove`, `.linearNotConsumed`, `.notVisible`, `.forbiddenCapability`, `.exclusivity`, `.movedWhileBorrowed`, `.invalidCast`, `.copyOfMoveOnly`, `.closedModule`, `.interruptRow`, `.comptimeAssert`, `.typeMismatch`, `.noMember`, `.noPanicViolation`, `.syntax`)
  - `primarySpan: SourceSpan`, `message: String`
  - `labels: [DiagnosticLabel]` (e.g., move site vs. use site, borrow start vs. conflicting mutation, `forbid` declaration vs. offending discharge)

---

## 2.3 Lexer & Parser (`VestraSyntax`)

### Lexer
- Operates directly on UTF-8 bytes (`UnsafeBufferPointer<UInt8>` / `[UInt8]`) for zero-copy scanning.
- **Nesting block comments:** Tracks nesting depth for `/* ... */` (§3).
- **Safety comment capture:** Records leading `// Safety:` comment trivia with each token's offset so the capability checker can verify mandatory safety justifications on `with` discharges and `@asserted Sendable` without re-lexing.
- **Keywords vs. contextual words:** The 53 reserved keywords (§14) produce dedicated `TokenKind`s. `read`, `type`, and `asm` lex as `.ident` and are recognized contextually by the parser (parameter mode, protocol/extension associated type, and `asm(` statement).
- **Literals:** Decimal/hex/octal/binary integers with `_` separators (stored as raw lexemes/arbitrary-precision `BigInt` or `UInt128` until bidirectional type checking determines the concrete width), floats, UTF-8 string literals `"..."`, byte-strings `b"..."`, and byte-chars `b'x'`.

### Newline Statement Termination (§3)
Rather than inserting synthetic semicolons in the lexer (which can misclassify declaration headers), the lexer sets a `hasLeadingNewline: Bool` flag on each token. The parser implements §3's four exact continuation rules:
1. Inside `(...)` or `[...]`, newlines are ignored.
2. After a line ending with a binary operator, `.`, `,`, `=`, or `:`, the statement continues.
3. Before a line starting with `.` or a binary operator that has no prefix form (every binary operator except `-` and `&`), the statement continues.
4. In a declaration header, before a line starting with `using`, `throws`, `->`, or `where`, the header continues.
5. Otherwise, `hasLeadingNewline == true` terminates the current statement — so a newline followed by `(`, `[`, `-`, or `&` always starts a new statement.

### Parser
- **Recursive descent** for items, statements, types, and patterns; **Pratt (top-down operator precedence)** parser for expressions using §14's exact 15-level precedence table, with non-associativity enforced on comparisons (`== != < <= > >=`) and ranges (`.. ..<`).
- **Context-free disambiguation:**
  - `e[args]` always parses as `Expr.bracketApply(base, args)` (§3). Name resolution later classifies it as `genericInstantiate` or `index`.
  - In `if`, `while`, `for`, and `match` heads, `{` always opens the body (tracked via a `noTrailingClosureInHead` parser flag).
  - In type syntax, postfix `?` binds tighter than prefix `[N]`: `[3]T?` parses as `TypeExpr.array(count: 3, element: .optional(T))`, while `([3]T)?` parses as `.optional(.array(3, T))` (§14).
  - `expr!` (force-unwrap) requires `!` to be on the **same line** (`!token.hasLeadingNewline`).
  - `try` / `try?` / `try!` / `throw` parse at the lowest expression precedence so they cover the entire expression to their right (§9).
- **Error recovery:** Synchronizes at `;`, statement-starting keywords (`func`, `struct`, `enum`, `let`, `var`, `return`), and closing `}` to emit multiple diagnostics per file without cascading noise.

---

## 2.4 Name Resolution & Visibility (`VestraSema`)

### Two-Pass Module Resolution
Because declarations within a module may appear in any order (§13):
1. **Pass 1 (Collection):** Collect all top-level `struct`, `enum`, `protocol`, `func`, `const`, `static`, `extension`, and `derive` declarations across all files belonging to a module, recording their defining `FileID`, `ModuleID`, `PackageID`, visibility (`private`, `internal`, `package`, `public`), and `@when` predicate. Reject duplicate member names on any single type (no overloading, §6.1).
2. **Pass 2 (Body & Type Resolution):** Resolve all type references, `import` paths, qualified accesses (`model.Grants`), `e[...]` bracket applications (generic vs. index), and pattern identifiers (distinguishing `const`/enum-case equality checks from `let x` bindings in `match` arms vs. binding identifiers in `let`/`var`/`for` patterns, §6.2).

### Visibility & Memberwise Initializer Rules (§6.1)
- `private`: accessible only if `useSite.fileID == decl.fileID`. Extensions in other files gain no extra access.
- `internal`: accessible only if `useSite.moduleID == decl.moduleID`.
- `package`: accessible only if `useSite.packageID == decl.packageID`.
- `public`: accessible everywhere.
- **Synthesized memberwise initializer:** Computed for every `struct` with visibility equal to `min(visibility of all stored fields)`. If any field is `private`, the initializer is `private` (blocking E01 / A10 forgery).
- **Struct destructuring patterns:** `StructName(f1: p1, ...)` is allowed only where **every** field of `StructName` is visible at the pattern site (§6.2), ensuring a `linear` struct with a `private` field (like `Loan`) can only be destructured in its defining file (§5.5).

---

## 2.5 Type System, Protocols & Generative Branding (`VestraSema`)

### Interned Type Representation
All canonical semantic types are interned into `TypeTable` and referenced by `TypeID`:
- Primitives (`Int8..64`, `UInt8..64`, `Int`, `UInt`, `Float32`, `Float64`, `Bool`, `Unit`, `Never`)
- Built-in generics (`Optional[T]`, `Result[T, E]`, `Ptr[T]`, `MutPtr[T]`, `Span[T]`, `MutSpan[T]`, `RawCell[T]`, `Atomic[T]`)
- `Str`, `StrConst`, `Type`, `Field` (compile-time only)
- Fixed array/vector `[N]T` (where `N` is a `ConstValue` or `ConstParamID`)
- Tuple `(T1, T2, ...)`
- Nominal `struct` / `enum` instantiations (`NominalID` + `[GenericArg]`)
- Function types (`params: [(ParamMode, TypeID)]`, `brands: [BrandParamID]`, `effects: EffectRow`, `returnType: TypeID`, `isNonescaping`, `isSendable`, `isNoPanic`)
- `TypeParam(ParamID)` and **Skolemized Brand** `BrandSkolem(scopeID: ExprID, paramID: BrandParamID)`
- `Opaque(some Bounds)` and `Existential(dyn Bounds)`

### Bidirectional Type Checking
- **Typed literals (§4.1):** Unannotated integer and float literals carry a `LiteralKind` and adopt their expected type top-down (across binary ops, shifts, `if`/`match` arms, call arguments, and `let` annotations). Unconstrained literals default to `Int` / `Float64`. Out-of-range literals for the adopted type are immediate compile errors.
- **Optional promotion (§9):** The single implicit conversion `T` → `T?` is applied when the expected type is `Optional[T]` and the expression has type `T`.
- **Function values (§7.4):** a `nonescaping` one that is not `@shareable` is move-only, and using one held in a field, element or payload needs an `inout` borrow of that place. The body of a closure that is not `linear` starts with no captured place known to be `nil` (§5.7).
- **Closure capture classification (§7.4):** Determined purely by the expected function type:
  - Expected `nonescaping` function parameter → borrow captures (`read` if only read; `inout` if assigned, passed `&`, or `inout` method receiver).
  - Otherwise → escaping closure, capturing by value (copying implicitly copyable values, moving others; rejecting `nonescaping` captures, and `linear` ones unless the expected type is a `linear` function type).

### "Holds By Value" Relation & Marker Derivation (§5.8, §7.3)
A single recursive helper `holdsByValue(_ type: TypeID)` traverses:
- struct fields, enum payloads, `Optional[T]`, both sides of `Result[T, E]`, `[N]T` elements, tuple elements, and `RawCell[T]` contents.
- It does **not** traverse through `Ptr`, `MutPtr`, `Span`, `MutSpan`, `Str`, or `dyn P`.
- Cycle detection on `holdsByValue` rejects recursive by-value types (§6.1).

All six compiler-known marker protocols are derived directly from `holdsByValue`:
- `Primitive`: numeric primitives and `Bool`.
- `Trivial`: primitives, `Ptr`/`MutPtr`, `StrConst`, or aggregates holding only `Trivial` types, with no `deinit`, not `unique`, not `linear`, not `nonescaping`, and no `Atomic`/`RawCell`.
- `Copyable`: no `deinit`, not `unique`, not `linear`, not `MutSpan`/`Atomic`/`RawCell`, and all held types are `Copyable`. (Implicit copy additionally requires `Trivial && size <= 64`, or `Span`/`Str`/`dyn P`.)
- `Discardable`: holds nothing `linear`.
- `Escapable`: holds nothing `nonescaping`.
- `Sendable`: holds only `Sendable` types (`RawCell[T]` is **not** `Sendable` unless wrapped in a type with `@asserted extension T: Sendable` in its defining package).

### Byte Reinterpretation `as` (§4.2)
`x as T` runs six explicit checks in order (emitting `error[invalid-cast]` on failure):
1. Both `src` and `dst` are `Trivial`.
2. Neither `src` nor `dst` mentions any `TypeParam` or `BrandSkolem`.
3. `layout(src).size == layout(dst).size`, and both layouts are fixed by the spec: no tuple of two or more elements, enum without a raw type, or multi-field struct without `@repr(C)`/`@repr(packed)`, at any depth. *(The spec dropped equal alignment on 2026-12-26; the compiler still checks it.)*
4. Every bit pattern of `src` is valid for `dst` (rejects `Bool`, `enum`, `Optional`, `Ptr`, `MutPtr`, `StrConst` anywhere in `dst`).
5. `src` has zero padding bytes (`layout(src).hasPadding == false`).
6. For every `struct` reachable via `holdsByValue` in `src` or `dst`, **every** field is visible at the call site (blocking A1 and A12).

### Protocols, Coherence & `some` / `dyn` (§7.3)
- **Coherence:** At most one conformance of `(NominalType, Protocol)` per program. Orphan rule: conformance must live in the package defining the type or the protocol, unless annotated `@retroactive` — which is rejected if either the type or protocol is `@sealed` (blocking A8).
- **`some P`:** Checked as an opaque concrete type in return position; caller sees only the written bounds (so `some P` without `Discardable`/`Escapable` is treated as linear and `nonescaping`).
- **`dyn P`:** Always a `nonescaping` borrowed view (2 words: data pointer + witness table). Rejects `sink` method calls; allows `inout` methods only on `inout dyn P` parameters.

### Rank-2 Generative Branding (§7.4, E17)
When checking a call to a function expecting `nonescaping [Brand](...) -> R`:
1. The type checker mints a fresh **skolem type** `BrandSkolem(callSiteID, Brand)` that is unequal to every other type and every other skolem (even from another call to the same function).
2. Inside the closure body, `Device[BrandSkolem_1]` and `Queue[BrandSkolem_1]` unify, while `Queue[BrandSkolem_2]` fails with `error[type-mismatch]`.
3. **Escape check:** The closure's return type, every captured outer `var` written inside the closure, and any value erased to `dyn P` are checked to ensure `BrandSkolem` does not appear free in their types.

---

## 2.6 Capability & Effect Checker (`VestraSema`)

### Capability Row Representation
```swift
struct CapabilityRow: Hashable {
    var concrete: Set<TypeID>      // Built-in markers, struct caps, protocol caps
    var rowParams: Set<RowParamID> // Polymorphic `[using C]` parameters
}
```

### Rules Enforced
1. **Call satisfaction (§8.2):** Every capability in the callee's substituted row must be present in the caller's lexical capability environment (`func`'s `using` row ∪ enclosing `with` blocks).
2. **`with` scoping (§8.1, §8.2):**
   - Built-in markers (`RawMemory`, `Mmio`, `Asm`, `Extern`): `with Cap { ... }` requires a leading `// Safety:` comment (§12.1).
   - Struct/protocol capabilities: `with Cap = expr { ... }` type-checks `expr` against `Cap`. If `expr` is a named place, it borrows the place `read` for the block (tracked in VIL); if it is a temporary, the block owns it (and rejects `linear` temporaries).
   - Shadowing: nested `with Cap = ...` shadows the outer binding cleanly.
3. **`forbid Cap` (§8.4, E18, A3, A7, A11):** In any module forbidding `Cap`:
   - Reject `with Cap` discharges (and `@asserted Sendable` if `RawMemory` is forbidden).
   - Reject `Cap` in any declared `using` row (functions, closures, function types).
   - Reject instantiating any generic `[using C]` row parameter with a row containing `Cap`.
   - If `Extern` is forbidden: reject `@extern` and all linkage attributes except `@inline`.
   - If `Asm` is forbidden: reject `asm(...)` and `@naked`.
   - Emit `error[forbidden-capability]`.
4. **`@interrupt` (§8.2, X1):** Function must return `Unit`, have no `throws`, have an empty `using` row, and its body may discharge **only** `RawMemory`, `Mmio`, and `Asm` (emitting `error[interrupt-row]` for any struct/protocol capability).
5. **Stored authority (§8.3):** Reject any `static` or `const` whose type holds a struct or protocol capability type.
6. **Errors (`throws(E)`):** Every `try`/`try?`/`try!` checks that its operand is a `throws(E)` call or `Result[T, E]`; `try` verifies `E` matches the enclosing `do` block or function's `throws(E)`; `try?` requires `E: Discardable` (§5.5).

---

## 2.7 Target Layout Engine & `comptime` Interpreter (`VestraComptime`)

### Target Layout Engine
Computes deterministic `TypeLayout(size, alignment, fieldOffsets, hasPadding, bitFields)` using `TargetConfig` (and cross-checked against `LLVMTargetDataRef` in `VestraLLVM`):
- Default structs: reorder fields by descending alignment to minimize padding (§6.3).
- `@repr(C)`: preserve declaration order with C alignment/tail padding.
- `@repr(packed)`: alignment 1, zero padding; supports `@bits(N)` bit-field packing.
- `@repr(align(N))`: raises minimum alignment to power-of-two `N`.
- `@repr(union)`: size = max field size, alignment = max field alignment; all fields must be `Trivial`.
- `Ptr[T]?` / `MutPtr[T]?`: guaranteed 1-word niche representation (null = `.none`, §9).

### Sandboxed `comptime` Interpreter (§10)
- **Execution model:** Tree-walking or compact register-bytecode interpreter over typed AST/VIL expressions, with:
  - **No host I/O, clock, or unsafe capabilities** (`comptime func` always has an empty capability row).
  - **Target-width integers:** Uses a `TargetInt` value type parameterized by bit width and signedness, implementing exact trapping overflow/shift semantics (overflow/bad shift = compile error).
  - **Software IEEE-754 floats:** Deterministic `Float32`/`Float64` arithmetic independent of host rounding modes/FMA contractions.
  - **Step budget:** Decrements a counter on every loop back-edge and call; default 1,000,000 steps (configurable in manifest). Exceeding the budget emits a compile error naming the top-level evaluation.
- **Reflection values (`Type`, `Field`, `Case`):**
  - `Type.of(T)` produces a `ComptimeValue.typeRef(TypeID)` exposing `.kind` (the closed 12-case enum in §10), `.name`, `.size`, `.alignment`, `.fields`, `.cases`, `.element`, and `.count`.
  - Lists all fields (including `private` ones) so checks like E14 (`isPlain`) cannot be evaded.
- **`assert(cond, msg)`:** Failure aborts evaluation and emits `error[comptime-assert]` with `msg` and the generic instantiation stack.
- **`derive(P1, P2) for T`:**
  1. Verifies every field of `T` is visible at the `derive` site and every field/payload conforms to `P` (§10).
  2. Rejects `derive(Clone)` on `unique` or `linear` types.
  3. Evaluates the protocol's `comptime` reflective default (enabling `self[f]` and `Self.make({ f => ... })` strictly inside this expansion) to synthesize the concrete conformance methods.

---

## 2.8 VIL (Vestra Intermediate Language) & Ownership/Safety Passes (`VestraVIL`)

### VIL Representation
Each function body is lowered from `TypedAST` into a `VILFunction` consisting of basic blocks (`BasicBlock`) in CFG form:
- **Places (`Place`):** A root (`LocalID` or `ParamID`) plus a chain of projections (`.field(index)`, `.constIndex(i)`, `.dynIndex(val)`, `.unwrapPayload`).
- **Instructions:**
  - Storage & moves: `alloc_local`, `init_place`, `assign_place`, `read_place`, `move_place`, `copy_place`, `destructure_struct`, `destructure_enum`
  - Borrows & views: `begin_borrow(place, mode: .read | .inout)`, `end_borrow(borrowID)`, `mint_view(result, sources: [BorrowID])`, `split_mutspan`
  - Control flow terminators: `br`, `cond_br`, `switch_enum`, `return`, `throw_err`, `unreachable`, `panic(reason)`
  - Calls & effects: `call`, `call_indirect`, `try_extract` (branches to normal block + error block), `with_enter`, `with_exit`
  - Operations: `checked_arith`, `wrapping_arith`, `checked_cast`, `bitcast_as`, `bounds_check`, `atomic_op`, `volatile_op`, `inline_asm`, `deinit_call`

### The Five VIL Verification Passes

#### Pass 1: Definite Initialization, Partial Moves & Known-`nil` (§5.7)
- **Dataflow domain:** Maps every tracked `Place` (at field and constant-array-element granularity) to:
  - `InitState`: `.uninit`, `.init`, `.maybeInit` (moved on some paths), `.moved(at: SourceSpan)`
  - `NilState` (for `Optional` places): `.knownNil`, `.unknown`
- **Rules:**
  - Reading/borrowing/moving a `.uninit` or `.moved(span)` place emits `error[use-after-move]` pointing to both the move site and the use site (E02, E03, E08, E16).
  - Moving a field out of a struct marks only that field `.moved` and the parent `.partiallyMoved`; reassigning that field on a `var` restores `.init` (W1, W2).
  - Partial moves out of a type with `deinit`, a `read` parameter, a borrowed capture, a `static`, or a dynamically indexed element are rejected.
  - Loop heads enforce fixed-point invariants: every place live at the loop head must have the same init state on back edges and `continue` edges.
  - `NilState.knownNil` is set on `= nil`, `.take()`, inside `if x == nil`, after diverging `if x != nil`, and on the failing branch of `if let p = sink x`; cleared on non-`nil` assignment, `.put`, `.replace`, or `&` borrow (W4, X3).

#### Pass 2: Linear Resource Consumption (§5.5)
- Runs over every place whose type is `!Discardable` (including unconstrained generic `T` and `some P` without `Discardable`).
- **On every non-panicking exit edge** (`return`, `break`, `continue`, `throw`, `try` error edge, scope end):
  - If a linear place is `.init` or `.maybeInit` (and not an `Optional` with `NilState.knownNil`), emit `error[linear-not-consumed]` (E07, A4, A5, A13, A14).
- **On assignment:** Assigning over a linear place that is not `.uninit` and not `.knownNil` emits `error[linear-not-consumed]`.
- **On consuming loops (`for x in sink table`):** Verifies the body consumes `x` on every path and forbids `break`, `return`, `throw`, or `try` escaping the loop early (W4).
- **On temporaries:** Any linear temporary not bound, transferred to `sink`, returned, or destructured is rejected.

#### Pass 3: Transitive Law of Exclusivity (§5.3, §5.6)
- Tracks the active borrow set `{ (Place, Mode: read|inout, Span) }` at every instruction.
- **Left-to-right call arguments:** Each argument's `begin_borrow` is emitted when the argument is evaluated and its `end_borrow` is emitted *after* the `call` instruction. Conflicting overlapping borrows (e.g., `f(&x, x)`, `f(x, eat(x))`, or a borrowing closure conflicting with a sibling argument) emit `error[exclusivity]` (A6).
- **Path disjointness:** Two places conflict iff one is a prefix of the other, or both index the same array with at least one dynamic index. Distinct struct fields and distinct constant indices are disjoint.
- **Transitive `MutSpan` downgrade:** Accessing a `MutSpan` field through a `read` place yields a `Span` (read-only) in VIL.
- **Disjoint splits:** `MutSpan.split(at:)` and `MutSpan.chunks(n)` consume/reborrow the parent `MutSpan` and yield disjoint child `MutSpan` values.
- **Results that can write (§5.4):** A signature whose result or error holds a `MutSpan` needs an `inout` source or a `sink` one that can write, or `@disjoint`; otherwise `error[needs-disjoint]`. This is checked on the declaration, before any body.
- **`RawCell` & `Atomic`:** Exempt from exclusivity conflicts; only their own methods touch their contents.

#### Pass 4: Non-Escaping View Bounds & Clean Release (§5.4)
- Computes the **source set** (set of parent places/borrows) for every `nonescaping` value:
  - Returned from a call: union of all non-implicitly-copyable `read`/`inout` argument places and any `sink` `nonescaping` argument's source sets.
  - Constructed locally via initializer: bounded by the enclosing lexical scope.
  - Minted from `StrConst` / `static`: empty source set (unbounded).
  - Minted under `with RawMemory` / `with Mmio`: bounded by that `with` block.
- **Backward liveness analysis** finds the exact last use of every `nonescaping` value and inserts `end_borrow` for its source places immediately after its last use.
  - Moving or mutating a source place while a derived `nonescaping` view is still live emits `error[moved-while-borrowed]` (E06).
  - Once the view is dead (past last use or scope exit), the source is cleanly released (W8).
- **Escape check:** Rejects returning a `nonescaping` value whose source set contains a local, storing it in a `static` or escaping closure, or writing it into an outer place whose lifetime exceeds any source.

#### Pass 5: `@nopanic` Verification & Reverse-Order `deinit` Lowering (§9.1, §5.5)
- **`@nopanic` check:** For every `@nopanic` function (including `@panic_handler`), scans all VIL instructions and rejects any `checked_arith`, `checked_cast`, `bounds_check`, `panic`, `put` on `Optional`, non-constant `atomic_op` ordering, or call to a non-`@nopanic` function/closure/protocol method.
- **`deinit` & drop-flag synthesis:**
  - For every local with `deinit`, walks all exit paths in **reverse declaration order** and inserts `deinit_call`.
  - If Pass 1 marked the local `.maybeInit` at an exit, synthesizes a stack `Bool` drop flag initialized to `true` on init and cleared on move, guarding the `deinit_call`.
  - No `deinit` is emitted on `panic` paths (§5.5).

---

## 2.9 Monomorphization & LLVM IR Backend (`VestraLLVM`)

### Monomorphization
- Starts from root symbols (entry points, `@extern`/`@symbol` exports, `@interrupt` handlers, `@panic_handler`, `static` initializers) and transitively collects concrete instantiations `(FunctionID, [ConcreteType], [ConstValue], ConcreteRow)`.
- Evaluates any `comptime { assert(...) }` attached to each instantiated generic function or type (§10).
- Generates deterministic, collision-free mangled names (respecting `@symbol("...")` and `@extern("C")` overrides).

### ABI Lowering (§13)

| Construct | Tier V (Native Vestra) | Tier C (`@extern("C")` / `@repr(C)`) |
|---|---|---|
| Marker caps (`RawMemory`, `Mmio`, `Asm`, `Extern`) | Erased (0 args) | N/A |
| Zero-sized struct capabilities | Erased (0 args) | N/A |
| Non-ZST struct capabilities | Hidden `ptr` (`read`) arg | N/A |
| Protocol capabilities (`using Alloc`) | Hidden `{ ptr, ptr }` (`dyn P`) arg | N/A |
| `read` parameter | By value if implicitly copyable & `<= 2 * wordSize`; else `ptr` (`readonly noalias`) | Platform C ABI |
| `inout` parameter | `ptr` (`noalias` where safe) | Platform C ABI |
| `sink` parameter | By value (small) or `ptr` (sret/byval) | Platform C ABI |
| `throws(E) -> T` | Returns `Result[T, E]` tagged struct | N/A |
| `Ptr[T]?` / `MutPtr[T]?` | Single LLVM `ptr` (null = `.none`) | Matches C `T*` |

### LLVM IR Codegen Details
- **Trapping arithmetic (§4.1, §9.1):** Lowers `+`, `-`, `*` to `llvm.sadd.with.overflow` / `uadd` / `ssub` / `smul` etc.; branches on overflow bit to a cold trap block calling `@panic_handler` (or `llvm.trap` / configured panic behavior). Division checks divisor `== 0` (and `MIN / -1` for signed); shifts check `amount < 0 || amount >= bitWidth`.
- **Bounds checks:** Array and `Span` indexing compares unsigned index `< len`, branching to the cold trap block on failure.
- **SIMD `[N]T` (§11):** Lowers numeric `[N]T` lane operations directly to LLVM vector instructions (`<N x i32>`, `add`, `fadd`, `icmp`, `select`, `llvm.vector.reduce.add/smin/smax`, `shufflevector`).
- **Atomics & Volatile (§12.2):**
  - `Atomic[T]` lowers to `load atomic`, `store atomic`, `atomicrmw`, `cmpxchg`, and `fence` with exact LLVM `LLVMAtomicOrdering`. Verifies lock-free target support for the requested bit width at compile time.
  - `volatileLoad` / `volatileStore` emit `LLVMSetVolatile(inst, 1)` with exact width `sizeof(T)` and no coalescing.
- **Bare-metal & Linkage (§12.3):**
  - `@section`, `@symbol`, `@weak`, `@visibility` map directly to `LLVMSetSection`, symbol name, `LLVMWeakAnyLinkage`, and `LLVMSetVisibility`.
  - `@noinit static` emits a global in `.bss` with `LLVMGetUndef` / `zeroinitializer` and `addr(decl)` yields its `ptr`.
  - `@naked` adds the LLVM `naked` function attribute.
  - `@interrupt` applies target-appropriate calling convention / interrupt attribute (`aarch64` / `riscv` / `x86`).
  - Inline `asm` lowers via `LLVMGetInlineAsm` with `hasSideEffects = volatile`, exact constraint string, and clobbers.
- **Optimization & Emission:** Runs LLVM 23's new pass manager (`LLVMRunPasses` with `default<O0>` through `default<O3>` / `default<Oz>`), optionally runs `LLVMVerifyModule` in debug builds, and emits `.o`, `.s`, `.bc`, or `.ll` via `LLVMTargetMachineEmitToFile` / `LLVMPrintModuleToFile`.
