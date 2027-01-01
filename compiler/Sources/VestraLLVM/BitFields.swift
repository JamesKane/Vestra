import CLLVM
import VestraMIR
import VestraSema

// §6.3: a `@bits(N)` field has no address of its own. It is read into a slot of
// its type, and stored from one: the value must fit, or the program panics
// (§9.1), and only its own bits are written.
extension CodeGenerator {
    /// Room for a field of 128 bits that starts at any bit of a byte.
    private var gatheredBits: Int { 136 }

    struct BitField {
        /// Where the field's first byte is in the struct.
        let offset: Int
        let shift: Int
        let width: Int
        let type: TypeID
        var bytes: Int { (shift + width + 7) / 8 }
    }

    /// Field `index` of `type`, if it is a `@bits` one.
    func bitField(_ index: Int, of type: TypeID) -> BitField? {
        guard case .nominal(let symbol, _) = types[type], case .struct = symbols[symbol],
              let field = properties.layout.layout(of: type)?.fields.first(where: { $0.declIndex == index }),
              let shift = field.bitOffset, let width = field.bitWidth else { return nil }
        return BitField(offset: field.offset, shift: shift, width: width, type: properties.fields(of: type)[index])
    }

    /// The struct and the field, if `place` is a `@bits` field.
    func bitFieldPlace(_ place: MIRPlace, _ frame: Frame) -> (parent: MIRPlace, field: BitField)? {
        guard case .field(let index)? = place.path.last else { return nil }
        var parent = place
        parent.path.removeLast()
        guard let field = bitField(index, of: properties.type(of: parent, in: frame.function)) else { return nil }
        return (parent, field)
    }

    /// Only an integer declared signed is extended with its sign: an enum in a
    /// field has a case for each value from zero up.
    private func extendsSign(_ type: TypeID) -> Bool {
        if case .primitive = types[type] { return isSigned(type) }
        return false
    }

    /// The field's value, from the struct at `whole`, into `destination`.
    func loadBits(_ field: BitField, from whole: LLVMValueRef, into destination: LLVMValueRef) {
        let gathered = intType(gatheredBits)
        var all: LLVMValueRef = constant(gathered, 0)
        for byte in 0..<field.bytes {
            let one = load(byteType, gep(whole, field.offset + byte), 1)
            let wide: LLVMValueRef = LLVMBuildZExt(builder, one, gathered, "")
            all = LLVMBuildOr(builder, all, LLVMBuildShl(builder, wide, constant(gathered, UInt64(byte * 8)), ""), "")
        }
        all = LLVMBuildLShr(builder, all, constant(gathered, UInt64(field.shift)), "")
        let own = LLVMBuildTrunc(builder, all, intType(field.width), "")!
        let stored = intType(size(field.type) * 8)
        let value: LLVMValueRef = field.width == size(field.type) * 8 ? own
            : extendsSign(field.type) ? LLVMBuildSExt(builder, own, stored, "") : LLVMBuildZExt(builder, own, stored, "")
        store(value, destination, alignment(field.type))
    }

    /// Stores the value at `source` into the field of the struct at `whole`.
    func storeBits(_ field: BitField, from source: LLVMValueRef, into whole: LLVMValueRef, _ frame: Frame) {
        let stored = intType(size(field.type) * 8)
        let value = load(stored, source, alignment(field.type))
        if field.width < size(field.type) * 8 {
            let own = LLVMBuildTrunc(builder, value, intType(field.width), "")!
            let back: LLVMValueRef = extendsSign(field.type)
                ? LLVMBuildSExt(builder, own, stored, "") : LLVMBuildZExt(builder, own, stored, "")
            let fits = LLVMBuildICmp(builder, LLVMIntEQ, back, value, "")
            let failed = LLVMAppendBasicBlockInContext(context, LLVMGetBasicBlockParent(LLVMGetInsertBlock(builder)), "trap")!
            let next = LLVMAppendBasicBlockInContext(context, LLVMGetBasicBlockParent(LLVMGetInsertBlock(builder)), "stored")!
            LLVMBuildCondBr(builder, fits, next, failed)
            LLVMPositionBuilderAtEnd(builder, failed)
            callPanic(currentSpan)
            LLVMPositionBuilderAtEnd(builder, next)
        }
        let gathered = intType(gatheredBits)
        let shift = constant(gathered, UInt64(field.shift))
        let narrow: LLVMValueRef = LLVMBuildTrunc(builder, value, intType(field.width), "")
        let moved: LLVMValueRef = LLVMBuildShl(builder, LLVMBuildZExt(builder, narrow, gathered, ""), shift, "")
        for byte in 0..<field.bytes {
            // The bits of this byte that are the field's.
            let low = max(0, field.shift - byte * 8), high = min(8, field.shift + field.width - byte * 8)
            let mask = UInt64((1 << (high - low)) - 1) << UInt64(low)
            let part: LLVMValueRef = LLVMBuildTrunc(
                builder, LLVMBuildLShr(builder, moved, constant(gathered, UInt64(byte * 8)), ""), byteType, "")
            let at = gep(whole, field.offset + byte)
            if mask == 0xff {
                store(part, at, 1)
                continue
            }
            let kept: LLVMValueRef = LLVMBuildAnd(builder, load(byteType, at, 1), constant(byteType, ~mask), "")
            store(LLVMBuildOr(builder, kept, part, ""), at, 1)
        }
    }

    /// The places that a statement writes.
    func written(by statement: Statement) -> [MIRPlace] {
        switch statement {
        case .assign(let place, _), .volatileStore(let place, _), .storeUnaligned(let place, _): return [place]
        case .call(_, let result): return result.map { [$0] } ?? []
        case .atomic(let op): return op.destination.map { [$0] } ?? []
        case .asm(let block): return block.outputs
        case .drop, .dissolve, .forget, .scopeEnd, .fence: return []
        }
    }
}
