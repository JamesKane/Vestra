# 9. Code generation (Phases 6 and 7)

This is the design that the backend is built from. "§n" is a section of [SPEC.md](../SPEC.md). Dynamic linking (§13.1, §13.3–§13.5) is not in scope; its plan is [17](17-vectraos-libraries.md).

## 9.1 The pipeline, and why there is a second IR

```text
Sema ──► TypedProgram ──► comptime ──► VIL + passes      (all checks; unchanged)
                  │
                  └──► MIR lowering (monomorphizing) ──► MIR verifier ──► drop elaboration ──► LLVM ──► object ──► link
```

MIR lowering runs only if every check passed. VIL stays the checking IR: its instructions are about ownership (loans, known-`nil`, loop heads), its operands are not values, and rewriting it would put two audited passes at risk. MIR is the executable IR.

The cost is two lowerings that can disagree about evaluation order, temporary lifetimes or when a value is moved. Two things hold them together: the MIR verifier (§9.9) and the event comparison (§9.10).

- A new target `VestraMIR` holds the MIR types, lowering, verifier and printer. It depends on `VestraSema` and `VestraComptime`, not on `VestraVIL`.
- `VestraLLVM` depends on `VestraMIR` instead of `VestraVIL`. No LLVM type leaves it.
- A construct that lowering does not handle yet is a diagnostic `[unimplemented]`, never wrong code.

**Optimization.** A debug build runs no LLVM IR pass. A release build runs `default<O2>`; `-O0` to `-O3` and `-Oz`, or the profile's `optimize`, choose another (LLVM 23 has no `default<Oz>`: `-Oz` is `O2` with `optsize`, and `optsize` is left off without an operating system if the program holds a float remainder, which it makes a call of `trunc`, a C function that the program may not name). A suspending function is `noinline` in every build. Where a pipeline runs it is `optnone` during it and then has a few passes of its own (docs/10 §13). Its frame, and with it the stack a budget must cover, is **not** the same in debug and release. A build for no operating system, and `@nofp` code, is `no-builtins`. `--emit-llvm`, `--emit-asm`, `--emit-bitcode` and `--emit-object` write what the backend makes.

## 9.2 Monomorphization (§7.2)

Lowering works from a list of instances, starting at the roots:

- `main` under an operating system, with the `vestra_start` that calls it (§13.1, §13.2); a freestanding program has an `entry` symbol instead, which is one of the next kind;
- `@panic_handler`, `@interrupt`, `@symbol`, `@section` and `@extern` definitions;
- for a `c-library`, its exported `public` functions that name a C convention (§13);
- what a module-level `asm` names in a `sym` operand (§12.3);
- whatever a `static` initializer takes the address of.

Until step 4, every function without generic parameters in a file that is built is also a root, so that unused code is compiled and checked.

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

### Derived conformances (§10)

A derived conformance has no source body, so lowering writes its instances, in step 2. There are two kinds.

**`Eq`, `Hash`, `Clone` and `Ord`**, for structs and enums, are written directly in MIR. Parts are the fields or the case's payloads, in the order declared, and each is handled by the part type's own conformance. Arrays and tuples get the same three but `Ord` with no `derive`.

| Method | Body |
|---|---|
| `==` | for an enum, `false` if the cases differ; then each part in turn, returning `false` at the first that differs; else `true` |
| `<` and its relatives | for an enum, if the cases differ, decide by rank: the raw value if there is one, else the order declared; otherwise the first part of which one side is less than the other decides; if none does, the values are equal |
| `Hash` | the case first, as its raw value or else its position from 0, then each part |
| `Clone` | each part cloned in order into the same field or case |

**Any other protocol**, for structs only, is derived from its reflective defaults. The body is lowered once per adopting type. A walk, `for f in Type.of(Self).fields` or the closure of `Self.make`, is unrolled: one copy of its body for each field in the order declared, `self[f]` and `other[f]` being that field's place, and a `comptime if` or `comptime match` on the field's type keeping only its branch. In a `for`, `continue` jumps to the next copy, `break` past the last and `return` returns. `Self.make` initializes the result field by field; what is already built is dropped if a later copy returns early, as for any partly initialized local (§9.4). Each copy is typed differently, which is why it needs its own side tables (§9.8).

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

enum MIRType: Hashable {
    case value(TypeID)                   // concrete
    case address(TypeID, writable: Bool) // where a value of that type is
}

struct MIRLocal {
    let type: MIRType
    enum Kind { case parameter(Int), result, binding(String), temporary, flag, closureEnvironment }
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
```

`pointee(l)` needs `l` to have an `address` type. An `inout` parameter, a `read` parameter passed by pointer and a borrowed pattern binding are such locals. A `Ptr` value is not: `p.load()` and the volatile operations are statements of their own. A span or `Str` is indexed by taking its data pointer as an address, `a = spanData(s)` with `a: address(Element, writable)`, after which the element is `pointee(a)[index(i)]`.

```swift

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
    case spanData(MIRPlace)                                    // an address
    case makeView(data: Operand, count: Operand)
    case makeDyn(data: Operand, table: WitnessID)
    case makeFunction(InstanceID, environment: Operand?, stackNeed: Operand?)
    case discriminant(MIRPlace)
    case length(MIRPlace)
}

enum Statement {
    case assign(MIRPlace, Rvalue)        // into storage holding no live value; never destroys
    case call(Call, destination: MIRPlace?)
    case drop(MIRPlace)                  // destroy what is initialized there (§9.4)
    case dissolve(MIRPlace)              // end a value without its `deinit`; its parts live on (§5.7)
    case forget(MIRPlace)                // a `linear` place the checker proved consumed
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

A constant can be `stackNeed(InstanceID)`: its value is a symbol that is resolved when the image is linked (§12.7), not a number known here.

Every statement and terminator carries a `SourceSpan`. A call that can fail returns a `Result` value (§9); `try` is a `switchInt` on its discriminant, so there are no unwinding edges. Everything is `nounwind` (§9: "no unwinding").

## 9.4 Places, initialization and destruction

**What is destroyed.** A type *needs drop* if it has a `deinit`, or holds by value (§5.8) something that does. `RawCell[T]` drops its contents (§12.4); `Ptr`, views and `dyn P` drop nothing. `dropGlue(T)`:

| `T` | Order (§5.5 "parts go in reverse") | Step |
|---|---|---|
| struct or enum with a `deinit` | the `deinit`, with `self` as `inout`, then its parts as below (§6.1) | 1 |
| struct | fields, last declared first, whatever the layout order (§6.3) | 1 |
| tuple | last element first | 1 |
| enum | the payload of the live case, last first | 1 |
| fixed array | last element first | 3 |
| `Result`, error set, Optional | the payload of the live case | 3 |
| closure value | captures, the one the body names first destroyed last | 5 |

A `linear` type has no glue of its own (§5.5); one that needs a drop for a part is consumed by parts, never dropped whole.

**Which drops happen** is decided from the flow of initialization (§5.7), not from whether something is moved. Lowering writes `drop(place)` wherever a value may end, meaning "destroy what is initialized here". A MIR-to-MIR pass, *drop elaboration*, runs after the verifier and before LLVM:

- A *move path* is a local, or a field, tuple element, enum payload field or `some` part of a move path.
- A forward dataflow finds for each path whether it may be initialized and may be uninitialized. Assigning a path, or a call's result to it, initializes it and every path below it; a `move` out of it or a `drop` of it uninitializes them.
- At each `drop`: a path that is definitely uninitialized loses the drop; one definitely initialized, with everything below it, is dropped unconditionally; one with parts that were moved is split into drops of its parts, in the order of §5.5; one that is only *maybe* initialized gets a `Bool` local as a flag, set and cleared where the path is, and the drop is made under it.

So conditional initialization is covered, as in `let a: File; if c { return }; a = File.open()` (no drop on the early exit, one at the end) and `quick() || check(File.open())` (a flag on the temporary). Parameters, including `sink` ones, start initialized.

**Ending without `deinit`** (§5.7). `let File(fd: fd, name: _) = self` in a `sink` method, and `match sink` on an enum that has a `deinit`, end the value and keep its parts. Lowering writes `dissolve(p)` once the pattern is certain to be taken (after its guard), then moves the parts out: to the bindings, and to hidden temporaries for what `_` and `..` cover, which are dropped at the end of the statement or `match` (§5.5). After `dissolve(p)` a `drop(p)` runs no `deinit`, and parts may be moved out of `p`. Without it, nothing is moved out of a value whose type has a `deinit`.

**Temporaries** (§5.5). Lowering keeps a stack of the temporaries of the statement it is in, in creation order. Destruction is newest first:

| Temporary created in | Destroyed | Step |
|---|---|---|
| an ordinary statement | at its end | 1 |
| the condition of `if`, `while`, or a guard | before the body, the `else`, or what follows | 1 |
| the header of `match` or of `for` over a range | when that construct ends | 1 |
| the header of another `for`, `if let`/`inout`, `while let`/`inout` | when that construct ends; for `while`, at the end of the round | 3 |
| the header of `with` | when the `with` ends | 5 |
| the final expression of a block | after the value is in its destination, before the block's locals | 1 |
| what `_` or `..` leaves unbound | at the end of the statement or `match`, or of the round in a loop's pattern; on an early exit, with the header temporaries | 1, 3 |

A value already moved into a call or initializer that is not complete is still a temporary; so every argument and element is first evaluated into its own temporary, and `aggregate` or `call` moves them all at once.

**Scopes and exits** (§5.5). Lowering keeps a stack of frames: a block's locals and `defer`s in the order declared, a construct's header temporaries, a consuming loop's array and cursor. An exit (`return`, `break`, `continue`, `throw`, `try`'s error edge, normal end) emits, in this order:

1. the value of `return`, `throw` or the block, moved into its destination first;
2. one cleanup stack is unwound strictly newest first: the temporaries of the innermost statement; then that block's locals and `defer` bodies, each `defer` after the locals declared below it and before those above; then the header temporaries the block belongs to; then the temporaries of the statement that contains the block, and so outwards, block by block. So on the normal exit and on an early one the locals go before the temporaries of a `with` (§5.5). `continue` ends the header temporaries of a `while`, not of a `for`. The temporaries of a `return` or `throw` go once its value is formed, before any local;
3. for a left `for x in sink arr`, after the body's locals, the elements not reached, last first (step 3);
4. at function level: all locals, then `sink` parameters last first (`self` is the first parameter), then the captures a `linear` closure owns (§5.5, step 5).

The exits of `throw` and `try` are step 3.

A `defer` body is lowered anew at each exit, with the names and capabilities of where it was written.

**Assignment** (§5.6, §5.7). `p = e`: evaluate the subexpressions of `p` into locals, then `e` into a temporary; then find the place (bounds check), `drop` the old value, move the temporary in; statement temporaries after that. `p op= e`: subexpressions once; check and read the old value; evaluate `e`; apply; check again and store.

**Evaluation order** (§5.6, §7.1). Callee and receiver, then arguments as written. An omitted default is evaluated at its parameter's position, in the caller's scope and capability row. `&&`, `||` and `??` are control flow. An operand too large to copy implicitly is borrowed until the operator is applied.

**Matching** (§5.6). `match e` over a place binds addresses of its parts; `match inout` likewise, writable; `match sink` and a temporary scrutinee move the value into a hidden local, from which the arm's bindings are moved. A failed guard leaves ownership with the scrutinee, so bindings are moved only after the guard. A pattern that takes apart a value with a `deinit` whole dissolves it (above).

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

This list is closed: nothing else may emit a `check`.

**Forms that cannot trap** (§9.1) get no `check`, in every function, so that `@nopanic` needs no special case. Which forms those are is said once, in `VestraSema.TrapRules`: constant indexes into fixed arrays, division and shift by suitable constants, lossless `.to`, and stores seen to fit a `@bits` field. `VILBuilder` and MIR lowering both ask it.

No LLVM operation is emitted where it would be poison or undefined: no `nsw`/`nuw`, no `inbounds` unless the index was checked, no `noalias` or `readonly` attributes at first (§12.4 exempts cells from `read`), no fast-math or `contract` flags (§11: never fused).

Each failed `check` branches to a cold block that calls the panic handler with the file and the line, then `unreachable`. Panic runs no `deinit` and no `defer` (§5.5, §9). The handler is emitted under the fixed name `__vestra_panic` besides its own, so that none is an undefined symbol and two are a duplicate (§9: a link error). A manifest's `panic` choice adds the toolchain's handler. A single file built without a manifest is a hosted program that starts at its only `main`; its `panic` is `"abort"` unless it declares a `@panic_handler` or `--panic` says otherwise (§13.2). The file name a handler receives is the package name, `/`, and the path within the package with `/` on every host, or the file name alone without a manifest (§9).

**Stack exhaustion** (§9.1). Frames are touched in order, in steps no larger than the guard size: each function has the LLVM attributes `"probe-stack"="inline-asm"` and `"stack-probe-size"`, set to half the target's guard size, so that what a frame holds beyond its probed part cannot step over the guard. No probe helper symbol may be called (§13). A probe cannot be written in LLVM IR, since the frame is allocated before any of it runs; a target for which LLVM has no inline probing reports `[unimplemented]` for a large frame. Step 1 checks the disassembly of a large frame. `@naked` functions get none.

**Target features.** A `@nofp` function, and all of a `[build] nofp` program, is compiled with the target's floating-point and SIMD features off (`-fp-armv8,-neon` on aarch64, `-sse,-mmx,-x87,+soft-float` on x86_64), so that LLVM does not use those registers for copies (§12.3).

## 9.6 Layout and LLVM types (§6.3, §9, §10)

The only source of sizes and offsets is `TargetLayout`, which also answers `Type.of`. LLVM never lays out a Vestra type: an alloca or global is `[size x i8]` with explicit alignment, a field is a byte `getelementptr` and a typed load or store with explicit alignment. A word that holds an address is always loaded, stored, copied and passed as `ptr`, never as an integer, so that provenance is kept. `TargetLayout` gains:

```swift
struct SumLayout {
    enum Tag { case none, field(offset: Int, size: Int), nullPointer }   // none: one case or zero
    let tag: Tag
    let cases: [[FieldLayout]]   // offsets from the start of the whole value
}
func sumLayout(of: TypeID) -> SumLayout?
```

- Function values: `fn`, `@interrupt fn` and a named function are one word. A `nonescaping` value is code and environment, plus the stack need if its row holds `Suspend` (§7.4, §12.7). A closure value is laid out as a struct of its captures.
- `Fiber` is one word (§12.7). `Str` and `StrConst` are two.
- An error set of two or more is a tagged union of its members; its layout is unspecified (§9) and ours. `Result[T, Never]` is `T` (§9).
- `Optional`: one word for `Ptr`, `MutPtr`, `fn` and `@interrupt fn` (§9, guaranteed). §9 allows a niche in any bits that a valid payload determines, never in padding; no other is used for now; adding one changes `Type.of` and nothing else.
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

A zero-sized value passed by value is not passed. One passed by pointer gets a non-null, aligned address (§12.3). By value, a primitive or pointer is its LLVM scalar, and anything else is a sequence of words covering exactly its size, each `ptr` where the type holds an address there and an integer elsewhere.

"The result or error type may be `nonescaping`" is judged on the signature after instantiation (§13). An abstract type that is still in it, a type parameter, an associated type or a `some P` result, may be `nonescaping` unless it is known `Escapable`, and so may anything that holds one by value (§5.5, §5.8). The declared parameter is what `read` judges, so a `T` (also with `T: Primitive`), a `Pair[T]` and a `[4]T` pass by pointer, while `Span[T]` and `Ptr[T]` pass by value. A parameter declared `inout dyn P` is passed as the pair's two words, unless the result or error type may be `nonescaping`, when it is a pointer to the caller's pair, so that a view of it (`Span.of(d)`) is not of the callee's frame (§13). `inout`, like `read`, judges the parameter as declared: an `inout T` with `T = dyn P` is a pointer, and an adapter stands between it and a `dyn P` convention.

**Result.** The return type `R`, or `Result[R, E]` where the signature has `throws(E)` (§9). Size 0: `void`. `Never`: `void` and `noreturn`. Size ≤ 2 words: returned in registers as integers (a primitive as itself). Otherwise a first, hidden result pointer. The result pointer aliases nothing the callee can reach, and a function of this ABI may write there at any time until it returns (docs/14-large-values.md).

**Order** (our choice): result pointer; closure environment (in the code of a function value only); receiver; declared parameters; capabilities, in the order of their qualified names and then of their arguments as canonically printed, which is total; `Suspend`.

**Capabilities** (§8.1). Markers and zero-sized capability structs are erased, and a `with` of one only runs its block; this much is step 1, since calling a foreign function needs `with Extern`. A capability struct is a pointer (`read` or `inout`). A protocol capability is passed as an `inout dyn P` is, in either mode (above). `Suspend` is one word. Lowering keeps the lexical map from capability type to local that `with` builds (§8.2); a call reads its row's entries from it. A temporary bound by `with` lives to the end of the block.

**Function values** (§7.4). A `nonescaping` value's code takes the environment first. For a closure, the environment is the address of its captures: in the caller's frame for a literal passed to a `nonescaping` parameter (borrowed captures are pointers, moved ones are stored there), or the closure value itself for an escaping closure. A `linear` closure's code moves or destroys what it owns. A non-capturing closure converts to `fn`.

**`dyn P`** is data pointer and witness table pointer. The table holds the methods of the superprotocols, then `P`'s own, each group in name order. The data pointer is the receiver.

**Adapters.** Each is static code; where it needs the original value, its environment is in the caller's frame, so no conversion allocates (§8.2).

| Where | Does |
|---|---|
| a function declared over a parameter used as a function value, or as a witness for a concrete signature (§13) | changes `read` by pointer to by value |
| a method in a witness table whose receiver passes by value | the table holds a thunk that loads the receiver from the data pointer |
| a smaller row where a larger is expected (§8.2) | drops the extra hidden parameters |
| a smaller error set (§9) | rebuilds the `Result` |
| `fn` or a named function where `nonescaping` is expected | ignores or uses the environment |
| a closure or function that is not `linear` where `linear` is expected (§7.4) | calls, then destroys the value |

An adapter for a suspending function has a frame that counts toward the stack need (§12.7, §13).

**Tier C** (`@extern`, `@repr(C)` items; §12.3, §13) has its own classifier per convention (`aapcs64`, `sysv64`, `win64`, `riscv64`), written here: LLVM does not classify aggregates for a front end. Scalars and pointers come in step 1, with `signext` or `zeroext` on narrow integers as the convention asks; aggregates and variadics in step 4. `vestra_start` (§13.1) is emitted for every program with a `main`; with one image it has no checks to make.

## 9.8 What `TypedProgram` must export

All tables are per file, keyed by the file's own expression or pattern numbers, and written in terms of the generic parameters in scope.

```swift
public enum NameResolution: Hashable, Sendable {
    case local(BindingID)         // the pattern, statement or parameter that declares it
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
    case builtin(BuiltinMember)     // a closed enum: count, rawValue, to, span, take, atomic and pointer operations, ...
}
public struct CallInfo: Sendable {
    public enum Callee: Sendable {
        case function(SymbolID), method(SymbolID), enumCase(SymbolID, index: Int)
        case construction(TypeID), value(TypeID), builtin(BuiltinMember)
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
    public let root: BindingID
    public let name: String
    // Step 5 adds the path. A closure captures the place it names, as `a.r` or
    // `a[0]`, widened to the whole array only for an index that is not constant (§7.4).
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

No entry is a fallback: a test checks, over every accepted conformance program, that each name, member and call in a checked body has one.

Already exported and used as they are: `exprTypes`, `declaredTypes`, `constantNames`, `staticNames`, `iteratorLoops`, `catchTypes`, `calleeFuncSymbols`, `boundCapabilities`, `trappingStores`, `symbols.conformances`.

Capability sources are not exported: lowering finds them from the lexical scope (§9.7). `try` sources and targets are the `Result`'s error type and the enclosing function's or `do`'s set, which lowering can form. Still to be added, each in the step that needs it:

- the values of non-integer `const`s, and of `static` initializers (§4.3), from the `comptime` evaluator;
- **tables for adopted reflective defaults** (§10). Such a body is checked once for each field type, and each check overwrites the last. It needs tables keyed by (adopting type, expression), needed in step 2;
- a public `conformance(of:to:)` that also answers for conditional conformances and derived ones.

## 9.9 The MIR verifier

It runs on every instance after monomorphization, before drop elaboration. A failure is a compiler bug, reported as an internal error. Initialization can be decided only for locals and their parts; what is reached by `pointee`, `static`, an index held in a local or a raw pointer is **assumed initialized**, and the checker's passes are what guarantee it.

1. Every type is concrete: no parameter, associated type, `some`, literal type or error type.
2. Every statement is well typed, against the layouts of §9.6 and the signatures of §9.7; `pointee` is of a local with an address type.
3. Every block ends in one terminator, and every target exists.
4. A path of a local is read, moved, borrowed or switched on only where it is initialized on every path (§5.7). Moving a field leaves the whole unusable until reassigned, and is allowed out of a value with a `deinit` only after `dissolve`.
5. `assign` and a call's destination are not to a local path that may hold a value needing drop (that needs a `drop` first).
6. No leak: at `scopeEnd` and `returnNormally`, no path of the ended locals may hold a value that needs drop or is `linear`. An `Optional` itself is exempt, since a `nil` one may be left and the analysis does not see which it is; its parts, once taken out, are not. The result place must be initialized.
7. `drop` is never of a `linear` value, and `forget` only of one (§5.5). That a forgotten place really is consumed is **trusted**: it can rest on what is known to be `nil` (§5.7), which only `VestraVIL` works out.
8. In a `nopanic` instance: no `check`, no `panic`, no call of an instance that is not `nopanic`, and no `drop` whose glue is not (§9.1).
9. Steps 5 and 6 add: nothing `@threadbound` live across a suspending call, and every live local and temporary counted in the frame (§12.7).
10. Nothing is read after its storage has ended, and no `static` is moved out of.
11. A call's destination is nothing the call is given can reach: not an operand, the callee value or a consumed one, nor a local whose address, view or environment any of those holds. A callee builds its result there (§9.7).

## 9.10 The event comparison

Each function, and each closure in it, is reduced in both IRs to events: `move`, `copy` or `drop` of a binding (by name and field path), or `drop` of a temporary (by the span of the expression that made it). An instance's MIR is compared with the generic function's VIL, matched by spans.

| Event | From VIL | From MIR (before elaboration) |
|---|---|---|
| `move`, `copy` | `movePlace`, `copyPlace`, a `sink` argument | `Operand.move`, `Operand.copy` of a binding |
| `drop` of a binding | `scopeExit` for a local that holds a value on this path; `assignPlace` over one that does | `drop` |
| `drop` of a temporary | `tempEnd`, `discardValue` | `drop` |

VIL has no drop instruction, so its drops are what these give once the state along the path is applied. Only values that need drop or are `linear` count, temporaries that exist in one IR alone (VIL's loans, MIR's argument temporaries) are left out, and a drop of what is not initialized on the path at hand is removed, which makes conditional drops comparable. What is compared is, for each acyclic path from entry to a normal exit (loops taken at most once), the sequence of events; paths that end in a trap or `panic` are excluded. More than 4096 paths is a failure of the comparison, not a truncation. A difference fails the test and is triaged as a bug in one of the two, with no silent allow list. The paths are compared as sets of sequences. A temporary that a pattern takes apart is left out, since VIL ends it whole. A branch on a constant is followed one way in MIR and both in VIL, so a test should not rest on one. A call that returns `Never` ends a path as a trap does. A move out of a place that is filled again at once (`take`, `replace`) is not counted, since VIL has its own instructions for those. It runs in tests over the run-tests and every accepted conformance and audit program.

## 9.11 Steps, and what finishes each

**Run tests** are `compiler/RunTests/<name>.vst`, run by `compiler/RunTests/run.py`, which builds each for the host as one file without a manifest, runs it and compares what the header says:

```text
// exit: 3
// stdout: 55              one header for each line
// trap: 12                exit by abort; the line reported is checked
// probes: large           this function's frame is touched in steps
```

Output is through `@extern("C") putchar`. Every run test is also compiled for `aarch64-freestanding` as a package, where a program has an `entry` and not a `main` (`main` and `panic = "abort"` are errors there, §13.2, so the manifest made for it has `panic = "hang"` and names as `entry` a `_start` added to the program, which calls its `main`; without a real entry an optimized build keeps next to nothing), and its object may have no undefined symbol beyond those the program declares and the §13 list. Every step keeps `swift test`, the conformance suite, the verifier and the event comparison green.

| Step | Content | Exit criterion |
|---|---|---|
| 0 | this document; `TargetLayout` fixes; side tables; MIR types, printer, verifier; event comparison | unit tests for each verifier rule with a failing MIR; layout tests; the coverage test of §9.8 |
| 1 | `vestrac build`/`run`; integers, floats, `Bool`, functions, control flow, structs, tuples, enums, `match`; `deinit`, `dissolve`, temporaries, `defer`, drop elaboration; all traps reachable with these; the whole parameter and result ABI for these types; scalar `@extern("C")`; erased capability rows and `with <marker>`; stack probes | run tests show in their output the order for every row of §9.4 marked 1, and each scalar trap of §9.5; a large frame is probed |
| 2 | monomorphization; protocols and static dispatch; `derive`, reflective defaults | generic and `derive` run tests; every accepted conformance program lowers, or reports only `[unimplemented]` |
| 3 | arrays, spans, strings, `Optional`, `throws`, error sets, `linear` | bounds, `try` and consuming-loop run tests |
| 4 | `static`, `const`, Tier C aggregates and variadics, volatile, atomics, `asm`, linkage attributes, `@interrupt`, `@naked`; freestanding aarch64 and riscv64 | a C program calls and is called; a fixture boots in QEMU |
| 5 | closures, `dyn P`, capabilities, adapters | a test for each adapter of §9.7; `effects/` programs without fibers run |
| 6 | SIMD, `vestrac audit`, frame sizes, stack budgets, fibers (§12.7) | `effects/` programs run; a budget exceeded is a link-time error |

## 9.12 State

Built and covered by run tests (debug and release): steps 0 to 6 above, lane-wise SIMD and the numeric methods, `@bits` fields with their overflow trap, `loadAs`, `RawCell` of a value with a `deinit`, double-word atomics on aarch64, a target's `cpu`, `some P` parameters, and a freestanding aarch64 kernel (`RunTests/kernel/`) that takes timer interrupts, whose drivers forbid `RawMemory`, `Mmio`, `Asm` and `Extern`, and whose typestate and capability wrappers compile in a release build to the same instructions as the code without them.

**RFDs 1 to 5 (built 2026-12-29).** A copied argument (§5.6) is told apart in the loan analysis: a hold records the call that formed it, and a view made past one is judged when that call begins. Code generation copies an argument that goes by pointer where the call may write what it was read from. That also fixed a comparison such as `p == change(&p)`, which saw the changed `p`. `Str.from(utf8:)` is checked by code written out where it is asked, and the 128-bit bit counts call nothing, so §13's list of symbols is as it was. `comptime` gained `.span()` of an array, `.bytes()`, `.str()` and `.count` of text, which are what make a `Str` there; it has no other views.

**Runtime symbols (§13).** A freestanding image is linked with weak, hidden definitions of everything `vestrac build --runtime-symbols` lists: the four memory routines; `__divti3`, `__modti3`, `__udivti3` and `__umodti3`; the `__fix…ti` and `__float…ti…` conversions between 128-bit integers and floats; `fmod` and `fmodf`; and on `x86_64`, whose baseline has no such instruction, `fma` and `fmaf` for `mulAdd`. Under `[build] nofp` the float ones are left out. The arithmetic ones are written as LLVM IR (`RuntimeHelpers.swift`) and linked into the module. `RunTests/wide.vst` checks them against exact arithmetic on the host, and `boot/` runs the same checks with these definitions on both QEMU machines. A run test compiled without a system may leave undefined only what it declares and what is on the list.

**`x86_64` and Linux.** Every run test but two (`aarch64` assembly, and a double-word atomic) is also built and run for `x86_64-macos`, fibers and the `effects/` drivers included, where the host can run it. The fiber routines keep six registers and the return address (56 bytes); a frame counts the 8 bytes a call pushes, and `-no-x86-call-frame-opt` stops LLVM pushing arguments, which its frame report leaves out. A program for `x86_64-linux` or `aarch64-linux` is linked by `zig cc -target <arch>-linux-gnu`, if `zig` is on the `PATH`, against glibc with every symbol bound at load; `--emit-object` writes the object instead. `RunTests/run.py` sees only that they link and are ELF files for the machine; `RunTests/linux_bundle.py` builds the run tests to be run on Linux, and they passed on both architectures on 2026-12-31. `vestrac` itself has run on `x86_64` and `aarch64` Linux, where it links with `/usr/bin/cc`. `c-libraries` are passed to the linker, on macOS and Linux.

What remains:

- **Stack budgets in debug.** Release builds optimize suspending functions (docs/10 §13), and `conformance/effects` F1–F8 and R5's accepted variant build with the budgets as written (`stack-factor` 1). On `aarch64-macos`, `FakeDb.user` and `FakeHttp.posts` of F2 need 272 bytes each, 336 through `user`'s adapter, of 512; R5's `Disk.save` needs exactly its 256. A debug build still needs a factor: F2's need 544 and 592 bytes, R5's 448. `RunTests/effects` gives 4 to the debug profile only.
- **Targets.** Linking Linux programs needs `zig`: the specification names no linker or C library for them. `riscv64-linux`, Windows, `arm` and `wasm32` are not built. `x86_64` without a system has no boot test.
- **`c-library` images** (§13) are built for macOS and Linux only.
- **`pie` and UEFI** (§13.2) are built and boot under QEMU, not on hardware. In a
  `pie` image method tables hold 32-bit distances, no `match` becomes a table,
  and `@extern` items are reached directly; `VestraDriver/PIEImage.swift` holds
  the linked image to the relative relocations. UEFI is COFF linked by
  `lld-link`. `--emit-object` cannot join two objects for it.
- **`@interrupt` entered by the hardware** works on `riscv64` only, and is refused elsewhere, as §12.3 allows.
- **Dynamic linking** (§13.1, §13.3–§13.5) is built, all five stages of [17](17-vectraos-libraries.md) §6: systems' images, libraries, the programs that use them, the records that the start function checks, thread-locals and audits across images, and images opened while a program runs (§13.4). Not built: an opaque function in an interface that has a `some` result, a conforming method there that suspends and leaves the budget to its requirement, and replacing (§13.5).
- **Compile-time floats** use the host's arithmetic, not a software IEEE one (§10).
- **Open in the specification:** what `.min()` and `.max()` of float lanes give for NaN and signed zero (built as IEEE 754 `minimum` and `maximum`), and of `[0]T` (refused); and `select` is declared for any `T` but lowered only for numbers and `Bool`.

- A 128-bit enum raw value that is negative or above 2^63-1 is reported unimplemented.
