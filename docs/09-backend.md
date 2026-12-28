# 9. Code generation (Phases 6 and 7)

This is the design that the backend is built from. It is to be reviewed before MIR or LLVM lowering is written. "§n" is a section of [SPEC.md](../SPEC.md). Dynamic linking (§13.1, §13.3–§13.5) is not in scope.

## 9.1 The pipeline, and why there is a second IR

```text
Sema ──► TypedProgram ──► comptime ──► VIL + passes      (all checks; unchanged)
                  │
                  └──► MIR lowering (monomorphizing) ──► MIR verifier ──► LLVM ──► object ──► link
```

MIR lowering runs only if every check passed. VIL stays the checking IR: its instructions are about ownership (loans, known-`nil`, loop heads), its operands are not values, and rewriting it would put two audited passes at risk. MIR is the executable IR.

The cost is two lowerings that can disagree about evaluation order, temporary lifetimes or when a value is moved. Two things hold them together: the MIR verifier (§9.9) and the event comparison (§9.10).

- A new target `VestraMIR` holds the MIR types, lowering, verifier and printer. It depends on `VestraSema` and `VestraComptime`, not on `VestraVIL`.
- `VestraLLVM` depends on `VestraMIR` instead of `VestraVIL`. No LLVM type leaves it.
- A construct that lowering does not handle yet is a diagnostic `[unimplemented]`, never wrong code.

## 9.2 Monomorphization (§7.2)

Lowering works from a list of instances, starting at the roots: `main` or `entry`, `@panic_handler`, `@interrupt`, `@symbol`, `@section` and `@extern` definitions, and whatever a `static` initializer takes the address of.

```swift
struct InstanceKey: Hashable {
    enum Body: Hashable {
        case function(SymbolID)                 // functions and methods
        case deinitBody(SymbolID)
        case closure(SymbolID, FileID, ExprID)  // the enclosing function and the literal
        case dropGlue(TypeID)
        case adapter(Adapter)                   // §9.7
        case synthesized(Operation, TypeID)     // Eq, Hash, Clone, Ord of arrays, tuples and primitives (§10)
    }
    let body: Body
    let arguments: [SymbolID: TypeArg]          // type, const, row and error-set parameters, owner's included
}
```

In an instance, every type read from a side table is put through `SemaRules.substitute` with `arguments`; associated types, rows and sets are resolved through the conformance, and `some P` results through the hidden type. A call of a requirement through a bound resolves to the method of the conformance for the now concrete `Self`. Rows and error sets are sets (§8.2, §9), so they are keyed in canonical order. The limits on endless instantiation are already Sema's (§7.2), and `comptime` assertions are already run per instantiation (§10).

## 9.3 MIR

```swift
struct MIRProgram {
    var functions: [MIRFunction]
    var statics: [MIRStatic]          // bytes and relocations from comptime (§4.3)
    var witnessTables: [MIRWitnessTable]
}

struct MIRFunction {
    let id: InstanceID
    let symbolName: String
    var signature: MIRSignature       // the Tier V or Tier C classification (§9.7)
    var locals: [MIRLocal]
    var blocks: [MIRBlock]            // block 0 is the entry
    var promises: Promises             // nopanic, nofp, without
    var linkage: Linkage              // §12.3: section, symbol, weak, visibility, naked, interrupt, inline
}

struct MIRLocal {
    let type: TypeID                  // concrete
    enum Kind { case parameter(Int), result, binding(String), temporary, closureEnvironment }
    let kind: Kind
    let span: SourceSpan
}

struct MIRPlace {
    enum Base { case local(LocalID), pointee(LocalID), static(StaticID) }
    var base: Base
    var path: [Projection]
}
enum Projection {
    case field(Int)                   // declaration index
    case tupleElement(Int)
    case payload(case: Int, field: Int)
    case some                         // the wrapped value of an Optional
    case index(LocalID)               // checked beforehand
    case constantIndex(Int)
    case bits(field: Int)             // a `@bits` field (§6.3)
}

enum Operand { case copy(MIRPlace), move(MIRPlace), constant(Constant) }

enum Rvalue {
    case use(Operand)
    case unary(UnaryOp, Operand)
    case binary(BinaryOp, Operand, Operand, mode: ArithMode)   // .wrapping, .saturating, .plain (cannot trap)
    case checked(BinaryOp, Operand, Operand)                   // (value, Bool)
    case convert(Operand, ConvertKind)                         // .to (pre-checked), .toWrapping, .toSaturating
    case reinterpret(Operand, TypeID)                          // `as` (§4.2)
    case aggregate(TypeID, case: Int?, [Operand])              // written order evaluated, then assembled
    case repeatElement(Operand, count: Int)
    case addressOf(MIRPlace)                                   // borrows, views, `addr`
    case makeView(data: Operand, count: Operand)
    case makeDyn(data: Operand, table: WitnessID)
    case makeFunction(InstanceID, environment: Operand?, stackNeed: Operand?)
    case discriminant(MIRPlace)
    case length(MIRPlace)
}

enum Statement {
    case assign(MIRPlace, Rvalue)        // into storage holding no live value; never destroys
    case call(Call, destination: MIRPlace)
    case drop(MIRPlace)                  // destroy if initialized (§9.4)
    case forget(MIRPlace)                // a `linear` place the checker proved consumed (nil, or field by field)
    case setDiscriminant(MIRPlace, Int)
    case scopeEnd([LocalID])
    case volatileLoad(...), volatileStore(...), atomic(...), fence(...), asm(...)   // §12.2, §12.3
}

enum Terminator {
    case goto(BlockID)
    case branch(Operand, then: BlockID, else: BlockID)
    case switchInt(Operand, [(Int128, BlockID)], otherwise: BlockID)
    case check(Operand, expected: Bool, TrapKind, then: BlockID)   // a trap of §9.1
    case panic(PanicSite)                                          // `panic(...)`
    case returnNormally                                            // the result place is filled
    case unreachable
}
```

Every statement and terminator carries a `SourceSpan`. A call that can fail returns a `Result` value (§9); `try` is a `switchInt` on its discriminant, so there are no unwinding edges. Everything is `nounwind` (§9: "no unwinding").

## 9.4 Places, initialization and destruction

**What is destroyed.** A type *needs drop* if it has a `deinit`, or holds by value (§5.8) something that does. `RawCell[T]` drops its contents (§12.4); `Ptr`, views and `dyn P` drop nothing. `dropGlue(T)`:

| `T` | Order (§5.5 "parts go in reverse") |
|---|---|
| struct or enum with a `deinit` | the `deinit`, with `self` as `inout`, then its parts as below (§6.1) |
| struct | fields, last declared first, whatever the layout order (§6.3) |
| tuple, fixed array | last element first |
| enum, `Result`, error set, Optional | the payload of the live case, last first |
| closure value | captures, the one the body names first destroyed last |

A `linear` type has no glue of its own (§5.5); one that needs a drop for a part is consumed by parts, never dropped whole.

**Drop flags.** A *move path* is a local, or a field path of one, that some statement moves from. Each move path of a type that needs drop has a flag in the LLVM lowering: set by `assign` and as a call's destination, cleared by `move` and `drop`, tested by `drop`. Parameters (including the pointee of `inout`) start set. LLVM removes the constant ones. MIR does not spell flags out; `drop` means "if initialized". A flag never affects what may be read: initialization is static (§5.7).

**Temporaries** (§5.5). Lowering keeps a stack of the temporaries of the statement it is in, in creation order. Destruction is newest first:

| Temporary created in | Destroyed |
|---|---|
| an ordinary statement | at its end |
| the condition of `if`, `while`, or a guard | before the body, the `else`, or what follows |
| the header of `match`, `for`, `with`, `if let`/`inout`, `while let`/`inout` | when that construct ends; for `while`, at the end of the round |
| the final expression of a block | after the value is in its destination, before the block's locals |
| what `_` or `..` leaves unbound | at the end of the statement or `match` |

A value already moved into a call or initializer that is not complete is still a temporary; so every argument and element is first evaluated into its own temporary, and `aggregate` or `call` moves them all at once.

**Scopes and exits** (§5.5). Lowering keeps a stack of frames: a block's locals and `defer`s in the order declared, a construct's header temporaries, a consuming loop's array and cursor. An exit (`return`, `break`, `continue`, `throw`, `try`'s error edge, normal end) emits, in this order:

1. the value of `return`, `throw` or the block, moved into its destination first;
2. the temporaries of the abandoned expressions, newest first;
3. for each frame left, innermost outwards: locals dropped and `defer` bodies run, each `defer` after the locals declared below it and before those above; then the header temporaries the block belongs to. `continue` ends the header temporaries of a `while`, not of a `for`;
4. for a left `for x in sink arr`, after the body's locals, the elements not reached, last first;
5. at function level: all locals, then `sink` parameters last first (`self` is the first parameter), then the captures a `linear` closure owns (§5.5).

A `defer` body is lowered anew at each exit, with the names and capabilities of where it was written.

**Assignment** (§5.6, §5.7). `p = e`: evaluate the subexpressions of `p` into locals, then `e` into a temporary; then find the place (bounds check), `drop` the old value, move the temporary in; statement temporaries after that. `p op= e`: subexpressions once; check and read the old value; evaluate `e`; apply; check again and store.

**Evaluation order** (§5.6, §7.1). Callee and receiver, then arguments as written. An omitted default is evaluated at its parameter's position, in the caller's scope and capability row. `&&`, `||` and `??` are control flow. An operand too large to copy implicitly is borrowed until the operator is applied.

**Matching** (§5.6). `match e` over a place binds addresses of its parts; `match inout` likewise, writable; `match sink` and a temporary scrutinee move the value into a hidden local, from which the arm's bindings are moved. A failed guard leaves ownership with the scrutinee, so bindings are moved only after the guard. A pattern that takes apart a value with a `deinit` whole ends it without running it (§5.7).

## 9.5 Traps and panic (§9, §9.1)

| `TrapKind` | Emitted as |
|---|---|
| `overflow` | `llvm.{s,u}{add,sub,mul}.with.overflow`; `MIN / -1`, `MIN % -1`, unary `-` compared before |
| `divideByZero` | compare before `sdiv`/`udiv`/`srem`/`urem` |
| `shiftRange` | compare the amount before `shl`/`lshr`/`ashr` |
| `conversion` | range and NaN tests before `.to[T]()` |
| `bitsRange` | `@bits(N)` store (§6.3) |
| `bounds`, `splitRange` | index, `split(at:)`, `chunks(n)` |
| `forceNil`, `tryForce`, `occupiedPut` | `!`, `try!`, `put` |
| `atomicOrder` | an ordering held in a variable (§12.2) |

This list is closed: nothing else may emit a `check`. No LLVM operation is emitted where it would be poison or undefined: no `nsw`/`nuw`, no `inbounds` unless the index was checked, no `noalias` or `readonly` attributes at first (§12.4 exempts cells from `read`), no fast-math or `contract` flags (§11: never fused).

Each failed `check` branches to a cold block that calls the panic handler with the file and the line, then `unreachable`. Panic runs no `deinit` and no `defer` (§5.5, §9). The handler is emitted under the fixed name `__vestra_panic` besides its own, so that none is an undefined symbol and two are a duplicate (§9: a link error). A manifest `panic` choice, or for loose files `vestrac build --panic abort|hang|reset`, adds the toolchain's handler; there is no default.

**Stack exhaustion** (§9.1). Every function whose frame exceeds the target's guard size touches it in order: the LLVM function attributes `"probe-stack"="inline-asm"` and `"stack-probe-size"`. No probe helper symbol may be called (§13). Step 1 verifies this by disassembly on each target; where LLVM has no inline probing for a target, the backend emits the loop itself. `@naked` functions get none.

## 9.6 Layout and LLVM types (§6.3, §9, §10)

The only source of sizes and offsets is `TargetLayout`, which also answers `Type.of`. LLVM never lays out a Vestra type: an alloca or global is `[size x i8]` with explicit alignment, a field is a byte `getelementptr` and a typed load or store with explicit alignment. `TargetLayout` gains:

```swift
struct SumLayout {
    enum Tag { case field(offset: Int, size: Int), nullPointer }
    let tag: Tag
    let cases: [[FieldLayout]]   // offsets from the start of the whole value
}
func sumLayout(of: TypeID) -> SumLayout?
```

- Function values: `fn`, `@interrupt fn` and a named function are one word. A `nonescaping` value is code and environment, plus the stack need if its row holds `Suspend` (§7.4, §12.7). A closure value is laid out as a struct of its captures.
- `Fiber` is one word (§12.7). `Str` and `StrConst` are two.
- An error set of two or more is a tagged union of its members; its layout is unspecified (§9) and ours. `Result[T, Never]` is `T` (§9).
- `Optional`: one word for `Ptr`, `MutPtr`, `fn` and `@interrupt fn` (§9, guaranteed). No other niche for now; adding one changes `Type.of` and nothing else.
- Tags are case indexes in declaration order; a raw-value enum is its raw value. Error-set tags are in the order of the members' qualified names, so that they do not depend on the order of checking.

## 9.7 Tier V ABI (§13)

The convention is a function of the function's type after instantiation, with rows and error sets as sets, and, for `read` only, of the parameter as declared.

**A parameter** of declared type `D` and instantiated type `T`:

| Mode | Condition, first that holds | Passed |
|---|---|---|
| `inout` | | pointer |
| `read` | `D` is a function type that is `nonescaping` | the value's words (our choice: "function values") |
| `read` | `D` is, as written, a `Primitive`, `Ptr`, `MutPtr`, `StrConst`, `fn`, `Span`, `Str` or `dyn P` | value |
| `read` | `D` mentions no type parameter, associated type or `some`; `T` is `MutSpan`, or implicitly copyable (§5.2) with size ≤ 2 words; and the result and error types cannot be `nonescaping` | value |
| `read` | otherwise | pointer |
| `sink` | size ≤ 2 words | value |
| `sink` | otherwise | pointer to storage the caller gives up; the callee destroys |

A zero-sized value passed by value is not passed. One passed by pointer gets a non-null, aligned address (§12.3). By value, a primitive or pointer is its LLVM scalar, and anything else is a sequence of integers covering exactly its size.

**Result.** The return type `R`, or `Result[R, E]` where the signature has `throws(E)` (§9). Size 0: `void`. `Never`: `void` and `noreturn`. Size ≤ 2 words: returned in registers as integers (a primitive as itself). Otherwise a first, hidden result pointer.

**Order** (our choice): result pointer; closure environment (in the code of a function value only); receiver; declared parameters; capabilities, in the order of their qualified names; `Suspend`.

**Capabilities** (§8.1). Markers and zero-sized capability structs are erased. A capability struct is a pointer (`read` or `inout`). A protocol capability is the two words of a `dyn P`, in either mode, since it cannot be reassigned. `Suspend` is one word. Lowering keeps the lexical map from capability type to local that `with` builds (§8.2); a call reads its row's entries from it. A temporary bound by `with` lives to the end of the block.

**Function values** (§7.4). A `nonescaping` value's code takes the environment first. For a closure, the environment is the address of its captures: in the caller's frame for a literal passed to a `nonescaping` parameter (borrowed captures are pointers, moved ones are stored there), or the closure value itself for an escaping closure. A `linear` closure's code moves or destroys what it owns. A non-capturing closure converts to `fn`.

**`dyn P`** is data pointer and witness table pointer. The table holds the methods of the superprotocols, then `P`'s own, each group in name order. The data pointer is the receiver.

**Adapters.** Each is static code; where it needs the original value, its environment is in the caller's frame, so no conversion allocates (§8.2).

| Where | Does |
|---|---|
| a function declared over a parameter used as a function value, or as a witness for a concrete signature (§13) | changes `read` by pointer to by value |
| a smaller row where a larger is expected (§8.2) | drops the extra hidden parameters |
| a smaller error set (§9) | rebuilds the `Result` |
| `fn` or a named function where `nonescaping` is expected | ignores or uses the environment |
| a closure or function that is not `linear` where `linear` is expected (§7.4) | calls, then destroys the value |

**Tier C** (`@extern`, `@repr(C)` items; §12.3, §13) has its own classifier per convention (`aapcs64`, `sysv64`, `win64`, `riscv64`), written here: LLVM does not classify aggregates for a front end. Scalars and pointers come in step 1; aggregates and variadics in step 4. `vestra_start` (§13.1) is emitted for every program with a `main`; with one image it has no checks to make.

## 9.8 What `TypedProgram` must export

All tables are per file, keyed by the file's own expression or pattern numbers, and written in terms of the generic parameters in scope.

```swift
public enum NameResolution: Hashable, Sendable {
    case local(String)
    case constParameter(SymbolID)
    case typeParameter(SymbolID)
    case symbol(SymbolID)             // function, static, const, type, alias or protocol
    case module(ModuleID)
    case primitiveType(PrimitiveKind)
    case capability(TypeID)           // a capability in scope, used as its value
}
public enum MemberResolution: Hashable, Sendable {
    case field(owner: SymbolID, index: Int)
    case method(SymbolID)             // instance method or requirement
    case staticMethod(SymbolID)
    case enumCase(SymbolID, index: Int)
    case constant(SymbolID)           // associated or module constant
    case moduleMember(SymbolID)
    case builtin(String)            // count, rawValue, to, span, take, atomic and pointer operations, ...
}
public struct CallInfo: Sendable {
    public enum Callee: Sendable {
        case function(SymbolID), method(SymbolID), enumCase(SymbolID, index: Int)
        case construction(TypeID), value(TypeID), builtin(String)
    }
    public enum Argument: Sendable { case written(Int), defaulted, omitted }   // omitted: an empty `...`
    public let callee: Callee
    public let substitution: [SymbolID: TypeArg]   // owner's and own parameters, rows and error sets too
    public let parameters: [Argument]              // one for each parameter or field, in order
    public let variadic: [Int]                     // written arguments beyond the parameters
    public let signature: TypeID                   // the instantiated function type
}
public struct Coercion: Sendable {
    public enum Step: Sendable { case wrapOptional, formDyn, viewMutSpanAsSpan, functionValue }
    public let source: TypeID, target: TypeID
    public let steps: [Step]                       // innermost first
    // A literal's source has no width: it takes what is left of target under the steps.
}
public struct PatternBinding: Sendable {
    public let type: TypeID
    public let isMutable: Bool, isOwned: Bool, inInoutPattern: Bool
}
public enum PatternReference: Sendable { case enumCase(SymbolID, index: Int), constant(SymbolID) }
public struct Capture: Sendable {                  // in the order the body first names them (§5.5)
    public let name: String
    public let type: TypeID
    public let isMutated: Bool, isMoved: Bool
}

// All of them are in `TypedProgram.lowering`, a `LoweringTables`.
public let names: [FileID: [ExprID: NameResolution]]
public let members: [FileID: [ExprID: MemberResolution]]
public let calls: [FileID: [ExprID: CallInfo]]          // keyed by the callee expression
public let conversions: [FileID: [ExprID: Coercion]]
public let patternBindings: [FileID: [PatternID: PatternBinding]]
public let patternReferences: [FileID: [PatternID: PatternReference]]
public let closureCaptures: [FileID: [ExprID: [Capture]]]
public let instantiations: [FileID: [ExprID: [SymbolID: TypeArg]]]  // generic functions named or bracketed
public let capturedRows: [FileID: [ExprID: [TypeID]]]               // `using (...)` of a closure head
```

Already exported and used as they are: `exprTypes`, `declaredTypes`, `constantNames`, `staticNames`, `iteratorLoops`, `catchTypes`, `calleeFuncSymbols`, `boundCapabilities`, `trappingStores`, `symbols.conformances`.

Capability sources are not exported: lowering finds them from the lexical scope (§9.7). `try` sources and targets are the `Result`'s error type and the enclosing function's or `do`'s set, which lowering can form. Still to be added, each in the step that needs it:

- the values of non-integer `const`s, and of `static` initializers (§4.3), from the `comptime` evaluator;
- **tables for adopted reflective defaults** (§10). Such a body is checked once for each field type, and each check overwrites the last. It needs tables keyed by (adopting type, expression), needed in step 2;
- a public `conformance(of:to:)` that also answers for conditional conformances and derived ones.

## 9.9 The MIR verifier

It runs on every instance after monomorphization. A failure is a compiler bug, reported as an internal error.

1. Every type is concrete: no parameter, associated type, `some`, literal type or error type.
2. Every statement is well typed, against the layouts of §9.6 and the signatures of §9.7.
3. Every block ends in one terminator, and every target exists.
4. A place is read, moved, borrowed or switched on only where it is initialized on every path (§5.7). Moving a field leaves the whole unusable until reassigned.
5. `assign` and a call's destination are not to a place that may hold a value needing drop (that needs a `drop` first).
6. No leak: at `scopeEnd` and `returnNormally`, no path of the ended locals may hold a value that needs drop or is `linear`. The pointee of an `inout` parameter and the result place must be initialized.
7. `drop` is never of a `linear` value; `forget` only of one (§5.5).
8. In a `nopanic` instance: no `check`, no `panic`, no call of an instance that is not `nopanic`, and no `drop` whose glue is not (§9.1).
9. Steps 5 and 6 add: nothing `@threadbound` live across a suspending call, and every live local and temporary counted in the frame (§12.7).

## 9.10 The event comparison

For each function that is not generic, and each closure in it, both IRs are reduced to the events

```swift
struct Event: Hashable { enum Kind { case move, copy, drop, scopeExit, tempEnd }
    let kind: Kind; let subject: Subject; let span: SourceSpan }
enum Subject: Hashable { case binding(name: String, path: [String]), temporary(SourceSpan) }
```

A temporary is named by the expression that made it. Events of temporaries that exist in one IR only (VIL's loan temporaries, MIR's argument temporaries) are removed, as are events of values that need no drop and are not `linear`. The two CFGs need not have the same blocks, so what is compared is, for each acyclic path from entry to each exit (loops taken at most once, at most 4096 paths), the sequence of events. A difference fails the test and is triaged as a bug in one of the two, with no silent allow list. It runs in tests over the run-tests and every accepted conformance and audit program.

## 9.11 Steps, and what finishes each

**Run tests** are `compiler/RunTests/<name>.vst`, run by a script that builds each for the host, runs it and compares what the header says:

```text
// exit: 0
// stdout: 3 2 1
// trap: overflow 12        (exit by abort, with the line on stderr)
```

Output is through `@extern("C") putchar`/`write`. Every run test is also compiled for `aarch64-none-elf` and its object may have no undefined symbol beyond those the program declares and the §13 list. Every step keeps `swift test`, the conformance suite, the verifier and the event comparison green.

| Step | Content | Exit criterion |
|---|---|---|
| 0 | this document reviewed; `TargetLayout` fixes; side tables; MIR types, printer, verifier; event comparison | unit tests for each verifier rule with a failing MIR; layout tests |
| 1 | `vestrac build`/`run`; integers, floats, `Bool`, functions, control flow, structs, enums, `match`; `deinit`, temporaries, `defer`, drop flags; all traps reachable with these; the whole parameter and result ABI; scalar `@extern("C")`; `--panic`; stack probes | run tests for every row of §9.4 and §9.5's scalar traps show order in their output; a 1 MiB frame faults in the guard |
| 2 | monomorphization; protocols and static dispatch; `derive`, reflective defaults | generic and `derive` run tests; every accepted conformance program without step 3+ features lowers |
| 3 | arrays, spans, strings, `Optional`, `throws`, error sets, `linear` | bounds, `try` and consuming-loop run tests |
| 4 | `static`, `const`, Tier C aggregates and variadics, volatile, atomics, `asm`, linkage attributes, `@interrupt`, `@naked`; freestanding aarch64 and riscv64 | a C program calls and is called; a fixture boots in QEMU |
| 5 | closures, `dyn P`, capabilities, adapters | a test for each adapter of §9.7; `effects/` programs without fibers run |
| 6 | SIMD, `vestrac audit`, frame sizes, stack budgets, fibers (§12.7) | `effects/` programs run; a budget exceeded is a link-time error |

## 9.12 Open points

SPEC.md leaves these open. Each names what this design does meanwhile.

| # | Point | Meanwhile |
|---|---|---|
| 1 | §13 `read`: is a declared type that only mentions a parameter, as `Pair[T]` or `[4]T`, one of the "implicitly copyable values"? A parameter declared `T: Primitive` is called `Primitive` by §7.3 but is a type parameter to §5.4, which makes it a source by place | by pointer, in both cases |
| 2 | §13: which result and error types "may be `nonescaping`" when abstract | unless known `Escapable` (§5.5), judged on the instantiated signature |
| 3 | §9: what the handler's `file` string is (absolute, relative to the package root) | the path relative to the package root, or as given |
| 4 | §9: a loose file has no manifest, so no `panic` choice | a `--panic` option of `vestrac build` |
| 5 | §13.2: which function a loose-file build starts in | `main` of the last file's module, or `--main` |
| 6 | §10: what `Field.offset` of an enum case's field is measured from | from the start of the payload, as now |
| 7 | §5.5: the order of `with` temporaries against the block's locals | after them, as header temporaries |
| 8 | §13: whether an `inout dyn P` parameter is a pointer to the pair or the pair | the pair, since it cannot be reassigned (§7.3); no program can tell, but two compilers must agree once libraries link |
