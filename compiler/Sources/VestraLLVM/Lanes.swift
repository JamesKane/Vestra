import CLLVM
import VestraMIR
import VestraSema

// §11: `[N]T` in memory is `N` contiguous lanes; an operation loads them as
// LLVM vectors, a piece at a time where there are many.
extension CodeGenerator {
    /// The most lanes that one vector instruction is asked for.
    private static var piece: Int { 64 }

    func lanes(_ op: LaneOp, _ arguments: [Operand], into destination: LLVMValueRef, _ type: TypeID, _ frame: Frame) {
        let first = self.type(of: arguments[op == .select ? 1 : 0], frame)
        var lane = first
        var count: Int? = nil
        if case .array(let element, let length) = types[first] { (lane, count) = (element, length.asInt!) }
        let element = scalar(lane)!
        let bytes = properties.size(lane)
        let float = types.isFloat(lane), signed = isSigned(lane)
        // A wider vector than 16 bytes, spilled, would realign the stack of a
        // suspending function (§12.7).
        let most = inSuspending ? max(1, 16 / max(1, bytes)) : Self.piece

        /// Where each operand is, if it is an array.
        let places: [LLVMValueRef?] = arguments.map { argument in
            guard count != nil else { return nil }
            return location(argument, frame)
        }
        func vector(_ scalar: LLVMTypeRef, _ width: Int) -> LLVMTypeRef {
            count == nil ? scalar : LLVMVectorType(scalar, UInt32(width))
        }
        /// The lanes from `from` on of argument `index`, whose lanes are `of`.
        func read(_ index: Int, _ from: Int, _ width: Int, _ of: TypeID? = nil) -> LLVMValueRef {
            let of = of ?? lane
            guard let place = places[index] else { return value(arguments[index], frame) }
            let size = properties.size(of)
            return load(vector(scalar(of)!, width), gep(place, from * size), alignment(of))
        }
        func write(_ made: LLVMValueRef, _ from: Int, _ of: TypeID? = nil) {
            let of = of ?? lane
            store(made, gep(destination, from * properties.size(of)), alignment(of))
        }
        /// Each piece of the lanes; a single value is one piece of one.
        func pieces(_ body: (_ from: Int, _ width: Int) -> Void) {
            guard let count else { return body(0, 1) }
            var from = 0
            while from < count {
                let width = min(most, count - from)
                body(from, width)
                from += width
            }
        }
        func splat(_ of: LLVMTypeRef, _ bits: UInt64, _ width: Int) -> LLVMValueRef {
            let one = constant(of, bits)
            guard count != nil else { return one }
            var all: [LLVMValueRef?] = Array(repeating: one, count: width)
            return LLVMConstVector(&all, UInt32(width))
        }
        /// Whether any bit of a vector of `i1` is set.
        func any(_ bits: LLVMValueRef) -> LLVMValueRef {
            count == nil ? bits : intrinsic("llvm.vector.reduce.or", [LLVMTypeOf(bits)], [bits])
        }

        switch op {
        case .binary(let binary):
            pieces { from, width in
                let a = read(0, from, width), b = read(1, from, width)
                let made: LLVMValueRef
                switch binary {
                case .add, .wrapAdd: made = float ? LLVMBuildFAdd(builder, a, b, "") : LLVMBuildAdd(builder, a, b, "")
                case .sub, .wrapSub: made = float ? LLVMBuildFSub(builder, a, b, "") : LLVMBuildSub(builder, a, b, "")
                case .mul, .wrapMul: made = float ? LLVMBuildFMul(builder, a, b, "") : LLVMBuildMul(builder, a, b, "")
                case .div:
                    made = float ? LLVMBuildFDiv(builder, a, b, "")
                        : signed ? LLVMBuildSDiv(builder, a, b, "") : LLVMBuildUDiv(builder, a, b, "")
                case .rem: made = signed ? LLVMBuildSRem(builder, a, b, "") : LLVMBuildURem(builder, a, b, "")
                case .bitAnd: made = LLVMBuildAnd(builder, a, b, "")
                case .bitOr: made = LLVMBuildOr(builder, a, b, "")
                case .bitXor: made = LLVMBuildXor(builder, a, b, "")
                default: fatalError("no lane-wise \(binary.rawValue)")
                }
                write(made, from)
            }
        case .compare(let comparison):
            pieces { from, width in
                let a = read(0, from, width), b = read(1, from, width)
                let bit: LLVMValueRef
                if float {
                    let predicate: LLVMRealPredicate
                    switch comparison {
                    case .eq: predicate = LLVMRealOEQ
                    case .neq: predicate = LLVMRealUNE
                    case .lt: predicate = LLVMRealOLT
                    case .lte: predicate = LLVMRealOLE
                    case .gt: predicate = LLVMRealOGT
                    default: predicate = LLVMRealOGE
                    }
                    bit = LLVMBuildFCmp(builder, predicate, a, b, "")
                } else {
                    let predicate: LLVMIntPredicate
                    switch comparison {
                    case .eq: predicate = LLVMIntEQ
                    case .neq: predicate = LLVMIntNE
                    case .lt: predicate = signed ? LLVMIntSLT : LLVMIntULT
                    case .lte: predicate = signed ? LLVMIntSLE : LLVMIntULE
                    case .gt: predicate = signed ? LLVMIntSGT : LLVMIntUGT
                    default: predicate = signed ? LLVMIntSGE : LLVMIntUGE
                    }
                    bit = LLVMBuildICmp(builder, predicate, a, b, "")
                }
                // A `Bool` is a byte.
                write(LLVMBuildZExt(builder, bit, vector(byteType, width), ""), from, types.boolType)
            }
        case .shiftWrapping(let left):
            var amount = self.type(of: arguments[1], frame)
            if case .array(let element, _) = types[amount] { amount = element }
            let given = properties.size(amount) * 8, wanted = bytes * 8
            pieces { from, width in
                let a = read(0, from, width)
                var n = read(1, from, width, amount)
                let wide = vector(element, width)
                if given > wanted { n = LLVMBuildTrunc(builder, n, wide, "") }
                if given < wanted {
                    n = isSigned(amount) ? LLVMBuildSExt(builder, n, wide, "") : LLVMBuildZExt(builder, n, wide, "")
                }
                n = LLVMBuildAnd(builder, n, splat(element, UInt64(wanted - 1), width), "")
                let made: LLVMValueRef = left ? LLVMBuildShl(builder, a, n, "")
                    : signed ? LLVMBuildAShr(builder, a, n, "") : LLVMBuildLShr(builder, a, n, "")
                write(made, from)
            }
        case .select:
            pieces { from, width in
                let mask = read(0, from, width, types.boolType)
                let bit = LLVMBuildTrunc(builder, mask, vector(LLVMInt1TypeInContext(context), width), "")
                write(LLVMBuildSelect(builder, bit, read(1, from, width), read(2, from, width), ""), from)
            }
        case .mulAdd:
            pieces { from, width in
                let a = read(0, from, width), b = read(1, from, width), c = read(2, from, width)
                write(intrinsic("llvm.fma", [vector(element, width)], [a, b, c]), from)
            }
        case .sum:
            // Floats are added in lane order, each rounding as written.
            var total: LLVMValueRef = float ? LLVMConstReal(element, count == 0 ? 0.0 : -0.0)! : constant(element, 0)
            pieces { from, width in
                let a = read(0, from, width)
                if float {
                    total = intrinsic("llvm.vector.reduce.fadd", [LLVMTypeOf(a)], [total, a])
                } else {
                    total = LLVMBuildAdd(builder, total, intrinsic("llvm.vector.reduce.add", [LLVMTypeOf(a)], [a]), "")
                }
            }
            store(total, destination, alignment(type))
        case .min, .max:
            // A NaN lane makes the result NaN, and -0.0 is below 0.0.
            let which = op == .min ? "min" : "max"
            let name = float ? "f\(which)imum" : "\(signed ? "s" : "u")\(which)"
            var best: LLVMValueRef? = nil
            pieces { from, width in
                let a = read(0, from, width)
                let one = intrinsic("llvm.vector.reduce.\(name)", [LLVMTypeOf(a)], [a])
                if let before = best {
                    best = intrinsic(float ? "llvm.\(which)imum" : "llvm.\(name)", [element], [before, one])
                } else {
                    best = one
                }
            }
            store(best!, destination, alignment(type))
        case .shuffle(let positions):
            // All are read before any is written: the two may be one place.
            let chosen = positions.map { load(element, gep(places[0]!, $0 * bytes), alignment(lane)) }
            for (index, one) in chosen.enumerated() { write(one, index) }
        case .anyZeroDivisor, .anyDivisionOverflow:
            var found = constant(LLVMInt1TypeInContext(context), 0)
            pieces { from, width in
                let wide = vector(element, width)
                let bit: LLVMValueRef
                if op == .anyZeroDivisor {
                    bit = LLVMBuildICmp(builder, LLVMIntEQ, read(0, from, width), LLVMConstNull(wide), "")
                } else {
                    let a = read(0, from, width), b = read(1, from, width)
                    let least: LLVMValueRef = LLVMBuildShl(
                        builder, splat(element, 1, width), splat(element, UInt64(bytes * 8 - 1), width), "")
                    let isLeast: LLVMValueRef = LLVMBuildICmp(builder, LLVMIntEQ, a, least, "")
                    let isMinusOne: LLVMValueRef = LLVMBuildICmp(builder, LLVMIntEQ, b, LLVMConstAllOnes(wide), "")
                    bit = LLVMBuildAnd(builder, isLeast, isMinusOne, "")
                }
                found = LLVMBuildOr(builder, found, any(bit), "")
            }
            store(boolean(found), destination, alignment(type))
        case .saturating(let binary):
            let name = "llvm.\(signed ? "s" : "u")\(binary == .add ? "add" : "sub").sat"
            pieces { from, width in
                let a = read(0, from, width), b = read(1, from, width)
                write(intrinsic(name, [LLVMTypeOf(a)], [a, b]), from)
            }
        case .countOnes, .leadingZeros, .trailingZeros, .byteSwapped:
            // Of one integer alone. A count is an `Int`, whatever it counts.
            let a = read(0, 0, 1)
            var made: LLVMValueRef
            switch op {
            case .byteSwapped: made = intrinsic("llvm.bswap", [element], [a])
            case .countOnes: made = intrinsic("llvm.ctpop", [element], [a])
            default:
                // Zero has as many as the type has bits.
                let defined = LLVMConstInt(LLVMInt1TypeInContext(context), 0, 0)!
                made = intrinsic(op == .leadingZeros ? "llvm.ctlz" : "llvm.cttz", [element], [a, defined])
            }
            if op != .byteSwapped {
                let word = scalar(type)!
                let given = bytes, wanted = properties.size(type)
                if given > wanted { made = LLVMBuildTrunc(builder, made, word, "") }
                if given < wanted { made = LLVMBuildZExt(builder, made, word, "") }
            }
            store(made, destination, alignment(type))
        case .anyDiffers:
            var found = constant(LLVMInt1TypeInContext(context), 0)
            pieces { from, width in
                let a = read(0, from, width), b = read(1, from, width)
                let bit: LLVMValueRef = float ? LLVMBuildFCmp(builder, LLVMRealUNE, a, b, "")
                    : LLVMBuildICmp(builder, LLVMIntNE, a, b, "")
                found = LLVMBuildOr(builder, found, any(bit), "")
            }
            store(boolean(found), destination, alignment(type))
        }
    }
}
