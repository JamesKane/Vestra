# Vellum IR

A function is in static single assignment form: each value has one definition. Where control flow joins, a block has **parameters** and each branch passes arguments; there are no φ-nodes. A function's parameters are those of its entry block.

The IR has a textual form that is written and read back without loss, for tests. Its grammar is written with the printer.

## Ids and pools

Each kind of thing lives in a `List` and is named by its index. An id is a struct of its own, so that one kind cannot be passed for another.

```vestra
typealias List[T: Escapable & Discardable] = vec.Vec[T, heap.Heap]

// ---- ids

public struct ValueId { public let index: UInt32 }
public struct InstId { public let index: UInt32 }
public struct BlockId { public let index: UInt32 }
public struct FuncId { public let index: UInt32 }
public struct GlobalId { public let index: UInt32 }
public struct SignatureId { public let index: UInt32 }
public struct SymbolId { public let index: UInt32 }
public struct AsmId { public let index: UInt32 }
derive(Eq, Hash) for ValueId
derive(Eq, Hash) for InstId
derive(Eq, Hash) for BlockId

/// A run of entries in one of a function's pools.
public struct Range32 {
    public let start: UInt32
    public let count: UInt32
}
```

Lists of varying length (operands, switch cases, branch targets, words of wide constants) are **runs in a pool** of the function, named by a `Range32`. So an instruction is `Trivial`, is at most 32 bytes, and is copied without a thought.

## Types

```vestra
public enum FloatKind { case f16, f32, f64, f80, f128 }

public enum Lane {
    case int(UInt16)
    case float(FloatKind)
    case pointer
}

public enum Type {
    case int(UInt16)
    case float(FloatKind)
    case pointer(space: UInt8)
    case vector(Lane, count: UInt16)
}
```

These are all the types. There are no struct or array types: memory is bytes, an address is computed by offset, and a value in a register is a scalar or a vector. A value with several parts is several values, and an instruction or call may have several results. A type is a small `Trivial` value that is compared directly, so there is no type table.

`int(w)` has any width from 1 up, which C's `_BitInt` needs. `f80` is C's `long double` on `x86_64`.

## Values

```vestra
public enum SymbolRef {
    case function(FuncId)
    case global(GlobalId)
}

public enum Constant {
    case int(low: UInt64, high: UInt64)
    case wide(words: Range32)
    case float(low: UInt64, high: UInt16)
    case null
    case undefined
    case address(SymbolRef, offset: Int64)
    case difference(SymbolRef, minus: SymbolRef, addend: Int32)
    case blockAddress(BlockId)
}

public enum ValueDef {
    case constant(Constant)
    case result(InstId, index: UInt16)
    case parameter(BlockId, index: UInt16)
}

public struct Value {
    public let type: Type
    public let def: ValueDef
}
```

`difference` is what a `pie` image's method tables and relative jump tables hold.

## Instructions

```vestra
public enum IntOp { case add, sub, mul, udiv, sdiv, urem, srem, and, or, xor, shl, lshr, ashr }
public enum FloatOp { case add, sub, mul, div, rem }
public enum IntCompare { case eq, ne, ult, ule, ugt, uge, slt, sle, sgt, sge }
public enum FloatCompare { case oeq, ogt, oge, olt, ole, one, ord, ueq, ugt, uge, ult, ule, une, uno }
public enum Cast {
    case truncate, zeroExtend, signExtend, floatTruncate, floatExtend
    case floatToUnsigned, floatToSigned, unsignedToFloat, signedToFloat
    case pointerToInt, intToPointer, bitcast
}
public enum MemoryOrder { case notAtomic, relaxed, acquire, release, acquireRelease, sequential }
public enum RmwOp { case exchange, add, sub, and, or, xor, max, min, umax, umin }

public struct Access {
    public let alignLog2: UInt8
    public let ordering: MemoryOrder
    public let isVolatile: Bool
}

public enum Intrinsic {
    case memcpy, memcpyInline, memmove, memset, memsetInline
    case fma, sqrt, fabs, fmin, fmax
    case popcount, leadingZeros, trailingZeros, byteSwap, bitReverse
    case signedAddOverflow, unsignedAddOverflow, signedSubOverflow, unsignedSubOverflow
    case signedMulOverflow, unsignedMulOverflow
    case expect, assume, trap, debugTrap
    case vaStart, vaArg, vaCopy, vaEnd
    case returnAddress, frameAddress, stackSave, stackRestore
    case target(UInt32)
}

public enum Callee {
    case direct(FuncId)
    case indirect(ValueId, SignatureId)
}

public enum Instruction {
    case stackSlot(size: UInt64, alignLog2: UInt8)
    case stackAllocate(size: ValueId, alignLog2: UInt8)
    case load(Type, from: ValueId, Access)
    case store(ValueId, to: ValueId, Access)
    case address(base: ValueId, index: ValueId?, scale: UInt32, offset: Int64)
    case atomicRmw(RmwOp, pointer: ValueId, operand: ValueId, MemoryOrder)
    case compareExchange(pointer: ValueId, expected: ValueId, new: ValueId,
                         success: MemoryOrder, failure: MemoryOrder, weak: Bool)
    case fence(MemoryOrder, singleThread: Bool)
    case intBinary(IntOp, ValueId, ValueId)
    case floatBinary(FloatOp, ValueId, ValueId)
    case intCompare(IntCompare, ValueId, ValueId)
    case floatCompare(FloatCompare, ValueId, ValueId)
    case cast(Cast, ValueId, to: Type)
    case select(ValueId, then: ValueId, otherwise: ValueId)
    case freeze(ValueId)
    case extractLane(ValueId, lane: ValueId)
    case insertLane(ValueId, ValueId, lane: ValueId)
    case shuffle(ValueId, ValueId, mask: Range32)
    case call(Callee, arguments: Range32)
    case intrinsic(Intrinsic, arguments: Range32)
    case assembly(AsmId, arguments: Range32)
}
```

- `address` is the only address arithmetic: `base + index * scale + offset`, in bytes. It never promises to stay within an object.
- `load` and `store` state their alignment, ordering and volatility. A volatile or atomic access is never split, merged, added or removed.
- `compareExchange` and the overflow intrinsics have two results.
- Integer arithmetic wraps. A check that traps is a comparison and a branch, written by the frontend (docs/09 §9.5).
- Division by zero and a shift by the width or more are the frontend's to exclude. The IR gives them no meaning.
- `memcpyInline` and `memsetInline` call nothing (docs/10 §4).

## Terminators

```vestra
/// A branch target with the values it passes.
public struct Edge {
    public let block: BlockId
    public let arguments: Range32
}

public struct SwitchCase {
    public let key: UInt64
    public let edge: Edge
}

public enum Terminator {
    case returnValues(Range32)
    case jump(Edge)
    case branch(ValueId, then: Edge, otherwise: Edge)
    case switchOn(ValueId, cases: Range32, otherwise: Edge)
    case jumpIndirect(ValueId, candidates: Range32)
    case tailCall(Callee, arguments: Range32)
    case unreachable
}
```

`switchOn` keys are unique and as wide as the value; wider switches are compare chains. `jumpIndirect` lists every block whose address is taken, for C's computed `goto`. `tailCall` is a tail call that must be one; a call not written so may still become one unless its function is suspending.

## Function bodies

```vestra
public struct Block {
    public var parameters: Range32
    public var terminator: Terminator
    /// The first and last instruction, in execution order.
    public var first: InstId?
    public var last: InstId?
}

public struct InstNode {
    public var instruction: Instruction
    public var previous: InstId?
    public var next: InstId?
    public var results: Range32
}

public unique struct Body {
    public var instructions: List[InstNode]
    public var blocks: List[Block]
    public var blockOrder: List[BlockId]
    public var values: List[Value]
    public var operands: List[ValueId]
    public var cases: List[SwitchCase]
    public var targets: List[BlockId]
    public var words: List[UInt64]
}
```

Storage and order are separate. An instruction stays where it was made; `previous`, `next` and `Block.first` give the order, so that insertion, removal and motion are cheap. What is removed stays in the list until renumbering ([passes.md](passes.md)).

## The module

```vestra
// ---- module

public enum Extension { case none, sign, zero }

public struct ParameterAttributes {
    public let extend: Extension
    /// Copied onto the stack for the callee: its size and alignment.
    public let byValueSize: UInt64
    public let byValueAlignLog2: UInt8
    public let isResultPointer: Bool
    public let noAlias: Bool
}

public struct Parameter {
    public let type: Type
    public let attributes: ParameterAttributes
}

public enum CallingConvention {
    case c, vestra, sysv64, win64, aapcs64, interrupt
}

public unique struct Signature {
    public var parameters: List[Parameter]
    public var results: List[Parameter]
    public var convention: CallingConvention
    public var isVariadic: Bool
}

public enum Linkage { case exported, weak, local }
public enum Visibility { case normal, hidden, protected }
public enum TlsModel { case none, localExec, initialExec, dynamic }

public struct SymbolInfo {
    public let name: SymbolId
    public let linkage: Linkage
    public let visibility: Visibility
    public let section: SymbolId?
    public let retain: Bool
}

public struct FunctionAttributes {
    public let noReturn: Bool
    public let naked: Bool
    public let noInline: Bool
    public let alwaysInline: Bool
    public let noRedZone: Bool
    public let noFloatingPoint: Bool
    public let returnsTwice: Bool
    public let stackProbe: Bool
    /// Fibers: see codegen.md.
    public let suspending: Bool
    public let contractFloats: Bool
}

public unique struct Function {
    public var symbol: SymbolInfo
    public var signature: SignatureId
    public var attributes: FunctionAttributes
    public var features: Range32
    /// `nil` for a declaration.
    public var body: Body?
}

/// A relocation in the initial bytes of a global.
public struct Fixup {
    public let offset: UInt64
    public let width: UInt8
    public let value: Constant
}

public unique struct Global {
    public var symbol: SymbolInfo
    public var size: UInt64
    public var alignLog2: UInt8
    public var isConstant: Bool
    public var threadLocal: TlsModel
    /// `nil` for a declaration. Empty for all zeros.
    public var bytes: List[UInt8]?
    public var fixups: List[Fixup]
}

public struct Alias {
    public let symbol: SymbolInfo
    public let target: SymbolRef
}

public struct Initializer {
    public let priority: UInt16
    public let function: FuncId
}
```

A frontend sets `ParameterAttributes` after classifying the ABI, so that `Signature` says exactly what is passed. The same value type with another extension is another ABI, which is why a signature is not a type.

A global is its bytes and the places in them that need relocation. This is what a Vestra `static` already is in MIR, and what a C initializer reduces to.
