import CLLVM
import VestraMIR
import VestraSema

// How C passes a value: the Tier C classifier of docs/09-backend.md §9.6, one
// for each convention. LLVM lays nothing out; each is told the registers.

/// One value crossing a foreign call.
struct ForeignValue {
    /// The LLVM values it becomes, and where in the value each is read from.
    var parts: [(offset: Int, type: LLVMTypeRef)] = []
    /// Passed as the address of a copy instead; on System V, on the stack.
    var indirect = false
    var onStack = false
}

/// What is at one place in an aggregate.
private enum Leaf: Equatable {
    case integer(Int)
    case float
    case double
    case pointer

    var size: Int {
        switch self {
        case .integer(let size): return size
        case .float: return 4
        case .double, .pointer: return 8
        }
    }
    var isFloat: Bool { self == .float || self == .double }
}

extension CodeGenerator {
    /// The one register C holds a value of the type in, or `nil` for an
    /// aggregate: an optional pointer and a raw-value enum are one too (§12.3).
    func foreignScalar(_ type: TypeID) -> LLVMTypeRef? {
        if let single = scalar(type) { return single }
        switch types[type] {
        case .optional(let inner):
            return properties.size(type) == properties.size(inner) ? foreignScalar(inner) : nil
        case .nominal(let sym, _):
            guard case .enum(let e) = symbols[sym], e.rawType != nil else { return nil }
            return intType(properties.size(type) * 8)
        default:
            return nil
        }
    }

    private func isSigned(rawOf type: TypeID) -> Bool {
        var type = type
        if case .nominal(let sym, _) = types[type], case .enum(let e) = symbols[sym], let raw = e.rawType { type = raw }
        if case .primitive(let p) = types[type] { return p.rawValue.hasPrefix("Int") }
        return false
    }

    /// Who widens a narrow integer, and how.
    func extensionName(_ type: TypeID, _ abi: MIRFunction.ForeignConvention) -> String? {
        // Microsoft, and AAPCS64 but for Apple's, leave the upper bits unsaid.
        if abi == .win64 || abi == .aapcs64 && !target.triple.contains("apple") { return nil }
        guard let single = foreignScalar(type), LLVMGetTypeKind(single) == LLVMIntegerTypeKind else { return nil }
        let size = properties.size(type)
        // `riscv64` sign-extends a 32-bit value whatever its sign.
        if size == 4 && abi == .riscv64 { return "signext" }
        return size < 4 ? (isSigned(rawOf: type) ? "signext" : "zeroext") : nil
    }

    private func leaves(_ type: TypeID, at base: Int, into out: inout [(offset: Int, leaf: Leaf)], union: inout Bool) {
        if let single = foreignScalar(type) {
            let kind = LLVMGetTypeKind(single)
            let leaf: Leaf = kind == LLVMFloatTypeKind ? .float : kind == LLVMDoubleTypeKind ? .double
                : kind == LLVMPointerTypeKind ? .pointer : .integer(properties.size(type))
            out.append((base, leaf))
            return
        }
        if let (element, count) = properties.array(type) {
            for i in 0..<count { leaves(element, at: base + i * properties.stride(element), into: &out, union: &union) }
            return
        }
        guard let layout = properties.layout.layout(of: type) else { return }
        if layout.isUnion { union = true }
        for field in layout.fields { leaves(field.type, at: base + field.offset, into: &out, union: &union) }
    }

    /// How a value of `type` is passed, given the registers still free.
    func classify(
        _ type: TypeID, _ abi: MIRFunction.ForeignConvention, integers: inout Int, floats: inout Int, isResult: Bool
    ) -> ForeignValue {
        if let single = foreignScalar(type) {
            let kind = LLVMGetTypeKind(single)
            if kind == LLVMFloatTypeKind || kind == LLVMDoubleTypeKind { floats -= 1 } else { integers -= 1 }
            return ForeignValue(parts: [(0, single)])
        }
        let size = properties.size(type), alignment = alignment(type)
        var found: [(offset: Int, leaf: Leaf)] = []
        var isUnion = false
        leaves(type, at: 0, into: &found, union: &isUnion)
        var i64 = intType(64)
        /// Whole registers, as the integer conventions pass a small aggregate.
        func words() -> ForeignValue {
            let count = (size + 7) / 8
            integers -= count
            if alignment == 16 { return ForeignValue(parts: [(0, intType(128))]) }
            return ForeignValue(parts: [(0, count == 1 ? i64 : LLVMArrayType2(i64, UInt64(count)))])
        }
        switch abi {
        case .aapcs64:
            // Up to four of one floating type go in that many registers.
            if let first = found.first?.leaf, first.isFloat, found.allSatisfy({ $0.leaf == first }),
               size % first.size == 0, size / first.size <= 4 {
                let count = size / first.size
                let element = first == .float ? LLVMFloatTypeInContext(context)! : LLVMDoubleTypeInContext(context)!
                floats -= count
                return ForeignValue(parts: [(0, LLVMArrayType2(element, UInt64(count)))])
            }
            return size <= 16 ? words() : ForeignValue(indirect: true)
        case .riscv64:
            // One or two floating fields, or one and an integer, go in their
            // own registers where there are some.
            if !isUnion && found.count <= 2 && found.contains(where: { $0.leaf.isFloat }) {
                let wantedFloats = found.filter { $0.leaf.isFloat }.count
                if wantedFloats <= floats && found.count - wantedFloats <= integers {
                    floats -= wantedFloats
                    integers -= found.count - wantedFloats
                    return ForeignValue(parts: found.map { ($0.offset, llvmType($0.leaf)) })
                }
            }
            return size <= 16 ? words() : ForeignValue(indirect: true)
        case .win64:
            if [1, 2, 4, 8].contains(size) {
                integers -= 1
                return ForeignValue(parts: [(0, intType(size * 8))])
            }
            return ForeignValue(indirect: true)
        case .sysv64:
            let inMemory = ForeignValue(indirect: true, onStack: true)
            if size > 16 || found.contains(where: { $0.offset % $0.leaf.size != 0 }) { return inMemory }
            var parts: [(offset: Int, type: LLVMTypeRef)] = []
            var wantedIntegers = 0, wantedFloats = 0
            for start in stride(from: 0, to: size, by: 8) {
                let inside = found.filter { $0.offset >= start && $0.offset < start + 8 }
                if inside.isEmpty { continue }
                if inside.allSatisfy({ $0.leaf.isFloat }) {
                    wantedFloats += 1
                    if inside.contains(where: { $0.leaf == .double }) {
                        parts.append((start, LLVMDoubleTypeInContext(context)))
                    } else if inside.contains(where: { $0.offset == start + 4 }) {
                        parts.append((start, LLVMVectorType(LLVMFloatTypeInContext(context), 2)))
                    } else {
                        parts.append((start, LLVMFloatTypeInContext(context)))
                    }
                } else {
                    wantedIntegers += 1
                    parts.append((start, intType(min(8, size - start) * 8)))
                }
            }
            if !isResult && (wantedIntegers > integers || wantedFloats > floats) { return inMemory }
            integers -= wantedIntegers
            floats -= wantedFloats
            return ForeignValue(parts: parts)
        }
    }

    private func llvmType(_ leaf: Leaf) -> LLVMTypeRef {
        switch leaf {
        case .integer(let size): return intType(size * 8)
        case .float: return LLVMFloatTypeInContext(context)
        case .double: return LLVMDoubleTypeInContext(context)
        case .pointer: return pointerType
        }
    }

    /// The result and parameters of a foreign signature, in that order.
    func foreignValues(of f: MIRFunction) -> (result: ForeignValue?, parameters: [ForeignValue]) {
        let abi = f.foreign!
        var integers: Int, floats: Int
        switch abi {
        case .aapcs64, .riscv64: (integers, floats) = (8, 8)
        case .sysv64: (integers, floats) = (6, 8)
        case .win64: (integers, floats) = (4, 4)
        }
        var result: ForeignValue? = nil
        if !f.returnsNever && properties.size(f.result) > 0 {
            var a = 2, b = abi == .aapcs64 ? 4 : 2
            let made = classify(f.result, abi, integers: &a, floats: &b, isResult: true)
            // The address of the result takes the first integer register,
            // except on AAPCS64.
            if made.indirect && abi != .aapcs64 { integers -= 1 }
            result = made
        }
        let parameters = f.parameters.map { parameter -> ForeignValue in
            if parameter.byPointer {
                integers -= 1
                return ForeignValue(parts: [(0, pointerType)])
            }
            return classify(
                f.locals[parameter.local].type.type, abi, integers: &integers, floats: &floats, isResult: false)
        }
        return (result, parameters)
    }

    /// Room for a value that is read or written in whole registers.
    func padded(_ type: TypeID) -> LLVMValueRef {
        alloca((properties.size(type) + 15) / 16 * 16, max(16, alignment(type)))
    }

    func copyBytes(_ source: LLVMValueRef, _ destination: LLVMValueRef, _ type: TypeID) {
        let align = UInt32(alignment(type))
        LLVMBuildMemCpy(builder, destination, align, source, align, constant(wordType, UInt64(properties.size(type))))
    }

    func typeAttribute(_ name: String, _ type: TypeID) -> LLVMAttributeRef {
        let kind = LLVMGetEnumAttributeKindForName(name, name.utf8.count)
        return LLVMCreateTypeAttribute(context, kind, LLVMArrayType2(byteType, UInt64(properties.size(type))))
    }

    /// `byval` and `sret`, on a declaration or on a call of it.
    func markForeign(_ target: LLVMValueRef, _ f: MIRFunction, isCall: Bool) {
        func add(_ index: Int, _ attribute: LLVMAttributeRef) {
            if isCall {
                LLVMAddCallSiteAttribute(target, LLVMAttributeIndex(index), attribute)
            } else {
                LLVMAddAttributeAtIndex(target, LLVMAttributeIndex(index), attribute)
            }
        }
        let (result, parameters) = foreignValues(of: f)
        var index = 1
        if result?.indirect == true {
            add(index, typeAttribute("sret", f.result))
            index += 1
        }
        for (position, value) in parameters.enumerated() {
            if value.indirect {
                if value.onStack { add(index, typeAttribute("byval", f.locals[f.parameters[position].local].type.type)) }
                index += 1
            } else {
                index += value.parts.count
            }
        }
        // The convention of one platform, named on another (§12.3).
        if f.isNamedConvention && (f.foreign == .sysv64 || f.foreign == .win64) {
            let code = UInt32((f.foreign == .sysv64 ? LLVMX8664SysVCallConv : LLVMWin64CallConv).rawValue)
            if isCall { LLVMSetInstructionCallConv(target, code) } else { LLVMSetFunctionCallConv(target, code) }
        }
    }
}
