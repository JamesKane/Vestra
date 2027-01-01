import VestraCore
import VestraSema
import VestraSyntax

// The comparisons of structs, enums and tuples, which no source writes (§10,
// docs/09-backend.md §9.2): `==` and each of `<` and its relatives. Two values
// are compared part by part, in the order declared: `==` stops at the first part
// that differs, and the others at the first of which one side is less. A part
// whose type writes its own `eq` or `compare` is compared by that (§7.3).
extension MIRLowering {
    /// The function that answers `a op b` for two values of `type`.
    func comparison(_ op: BinaryOp, _ type: TypeID, span: SourceSpan) -> InstanceID {
        instance(.comparison(op, type), span: span)
    }

    /// Whether `op` can be answered for the type by this file.
    func isCompound(_ type: TypeID) -> Bool {
        switch program.types[type] {
        case .tuple, .array, .optional: return true
        case .primitive(let p): return p == .str || p == .strConst || type == program.types.unitType
        case .nominal(let sym, _):
            guard sym != program.symbols.ptrSym, sym != program.symbols.mutPtrSym else { return false }
            switch program.symbols[sym] {
            case .struct, .enum: return true
            default: return false
            }
        default: return false
        }
    }

    func lowerComparison(_ op: BinaryOp, _ type: TypeID, _ id: InstanceID) throws {
        var f = out.functions[id]
        let span = f.span
        let boolType = program.types.boolType
        let a = MIRPlace(.pointee(1)), b = MIRPlace(.pointee(2))
        var current = 0
        f.blocks = [MIRBlock(span: span)]
        func block() -> BlockID {
            f.blocks.append(MIRBlock(span: span))
            return f.blocks.count - 1
        }
        func local(_ type: TypeID) -> LocalID {
            f.locals.append(MIRLocal(type: .value(type), kind: .temporary, span: span))
            return f.locals.count - 1
        }
        func emit(_ statement: Statement) { f.blocks[current].statements.append((statement, span)) }
        /// Ends the function with `value`.
        func answer(_ value: Operand) {
            emit(.assign(.local(0), .use(value)))
            f.blocks[current].terminator = .returnNormally
        }
        /// A method that the type writes, called on the two.
        if let found = writtenMethod(op == .eq ? "eq" : "compare", type) {
            let callee = instance(.function(found.symbol, found.arguments), span: span)
            let header = out.functions[callee]
            var operands: [Operand] = []
            for (index, address) in [1, 2].enumerated() {
                operands.append(header.parameters[index].byPointer ? .copy(.local(address)) : .copy(MIRPlace(.pointee(address))))
            }
            let call = Call(callee: callee, arguments: operands)
            if op == .eq {
                emit(.call(call, destination: .local(0)))
            } else {
                // `<` and its relatives follow from what `compare` gives (§7.3).
                let ordering = local(header.result), tag = local(program.types.intType)
                emit(.call(call, destination: .local(ordering)))
                emit(.assign(.local(tag), .discriminant(.local(ordering))))
                let tags = properties.tags(of: header.result)
                let wanted: (index: Int, holds: Bool) = op == .lt ? (0, true) : op == .gt ? (2, true)
                    : op == .lte ? (2, false) : (0, false)
                let same = block(), other = block()
                f.blocks[current].terminator = .switchInt(.copy(.local(tag)), [(tags[wanted.index], same)], otherwise: other)
                current = same
                answer(.constant(.bool(wanted.holds)))
                current = other
                answer(.constant(.bool(!wanted.holds)))
                out.functions[id] = f
                return
            }
            f.blocks[current].terminator = .returnNormally
            out.functions[id] = f
            return
        }
        if case .primitive(let p) = program.types[type], p == .str || p == .strConst {
            let order = local(program.types.intType), result = local(boolType)
            emit(.assign(.local(order), .textOrder(a, b)))
            emit(.assign(.local(result), .binary(op, .copy(.local(order)), .constant(.int(0, program.types.intType)), mode: .wrapping)))
            answer(.copy(.local(result)))
            out.functions[id] = f
            return
        }
        // What is a single word is compared as the operator compares it.
        var isScalar = false
        switch program.types[type] {
        case .primitive(let p): isScalar = p != .str && p != .strConst && type != program.types.unitType
        case .nominal(let sym, _): isScalar = sym == program.symbols.ptrSym || sym == program.symbols.mutPtrSym
        default: break
        }
        if isScalar {
            let result = local(boolType)
            emit(.assign(.local(result), .binary(op, .copy(a), .copy(b), mode: .wrapping)))
            answer(.copy(.local(result)))
            out.functions[id] = f
            return
        }
        guard type == program.types.unitType || isCompound(type) else {
            throw Unlowered(span: span, what: "comparing values of this type")
        }
        /// Goes on only if the two parts decide nothing, and answers if they do.
        func part(_ x: MIRPlace, _ y: MIRPlace, _ partType: TypeID) throws {
            if properties.size(partType) == 0 { return }
            let scalar: Bool
            switch program.types[partType] {
            case .primitive(let p) where p != .str && p != .strConst: scalar = true
            case .function: scalar = false
            case .nominal(let sym, _) where sym == program.symbols.ptrSym || sym == program.symbols.mutPtrSym: scalar = true
            default: scalar = false
            }
            if !scalar && !isCompound(partType) { throw Unlowered(span: span, what: "comparing parts of this type") }
            func compare(_ op: BinaryOp, _ x: MIRPlace, _ y: MIRPlace) -> Operand {
                let result = local(boolType)
                if scalar {
                    emit(.assign(.local(result), .binary(op, .copy(x), .copy(y), mode: .wrapping)))
                } else {
                    var addresses: [Operand] = []
                    for place in [x, y] {
                        f.locals.append(MIRLocal(type: .address(partType, writable: false), kind: .temporary, span: span))
                        let address = f.locals.count - 1
                        emit(.assign(.local(address), .addressOf(place)))
                        addresses.append(.copy(.local(address)))
                    }
                    let call = Call(callee: comparison(op, partType, span: span), arguments: addresses)
                    emit(.call(call, destination: .local(result)))
                }
                return .copy(.local(result))
            }
            if op == .eq {
                let same = compare(.eq, x, y)
                let differs = block(), next = block()
                f.blocks[current].terminator = .branch(same, then: next, else: differs)
                current = differs
                answer(.constant(.bool(false)))
                current = next
                return
            }
            // Decided only if one side is less than the other (§10).
            for (left, right, holds) in [(x, y, op == .lt || op == .lte), (y, x, op == .gt || op == .gte)] {
                let less = compare(.lt, left, right)
                let decided = block(), next = block()
                f.blocks[current].terminator = .branch(less, then: decided, else: next)
                current = decided
                answer(.constant(.bool(holds)))
                current = next
            }
        }
        /// What holds of two values with no part that differs.
        let ifEqual = Operand.constant(.bool(op == .eq || op == .lte || op == .gte))

        var rawType: TypeID? = nil, isEnum = false
        if case .nominal(let sym, _) = program.types[type], case .enum(let e) = program.symbols[sym] {
            (rawType, isEnum) = (e.rawType, true)
        }
        if case .optional = program.types[type] { isEnum = true }
        if isEnum, let cases = properties.cases(of: type) {
            // A tag is a word; an unsigned raw value is compared as one.
            var tagType = program.types.intType
            if let raw = rawType, case .primitive(let p) = program.types[raw], p.rawValue.hasPrefix("UInt") {
                tagType = program.types.intern(.primitive(.uint64))
            }
            if let raw = rawType, properties.isWide(raw) { tagType = raw }
            let tagA = local(tagType), tagB = local(tagType), same = local(boolType)
            emit(.assign(.local(tagA), .discriminant(a)))
            emit(.assign(.local(tagB), .discriminant(b)))
            emit(.assign(.local(same), .binary(.eq, .copy(.local(tagA)), .copy(.local(tagB)), mode: .wrapping)))
            let differ = block(), alike = block()
            f.blocks[current].terminator = .branch(.copy(.local(same)), then: alike, else: differ)
            current = differ
            if op == .eq {
                answer(.constant(.bool(false)))
            } else {
                // By raw value, or else the order declared.
                let ranked = local(boolType)
                emit(.assign(.local(ranked), .binary(op, .copy(.local(tagA)), .copy(.local(tagB)), mode: .wrapping)))
                answer(.copy(.local(ranked)))
            }
            current = alike
            var targets: [(Tag, BlockID)] = []
            let equal = block()
            for (index, payloads) in cases.enumerated() where !payloads.isEmpty {
                let start = block()
                targets.append((properties.tags(of: type)[index], start))
                current = start
                for (i, partType) in payloads.enumerated() {
                    try part(a.appending(.payload(case: index, field: i)), b.appending(.payload(case: index, field: i)), partType)
                }
                f.blocks[current].terminator = .goto(equal)
            }
            f.blocks[alike].terminator = targets.isEmpty
                ? .goto(equal) : .switchInt(.copy(.local(tagA)), targets, otherwise: equal)
            current = equal
        } else if let (element, count) = properties.array(type) {
            // Arrays have `==` and no order (§11).
            guard op == .eq else { throw Unlowered(span: span, what: "ordering arrays") }
            // A few numbers are compared all at once.
            if case .primitive(let p) = program.types[element], p != .str, p != .strConst,
               element != program.types.unitType, count > 0, count <= 64, properties.size(type) <= 64 {
                let differs = local(boolType), same = local(boolType)
                emit(.assign(.local(differs), .lanes(.anyDiffers, [.copy(a), .copy(b)])))
                emit(.assign(.local(same), .binary(.eq, .copy(.local(differs)), .constant(.bool(false)), mode: .wrapping)))
                answer(.copy(.local(same)))
                out.functions[id] = f
                return
            }
            let word = program.types.intern(.primitive(.uint64))
            let index = local(word), more = local(boolType)
            emit(.assign(.local(index), .use(.constant(.int(0, word)))))
            let head = block(), inside = block(), done = block()
            f.blocks[current].terminator = .goto(head)
            current = head
            emit(.assign(.local(more), .binary(.lt, .copy(.local(index)), .constant(.int(UInt64(count), word)), mode: .wrapping)))
            f.blocks[current].terminator = .branch(.copy(.local(more)), then: inside, else: done)
            current = inside
            try part(a.appending(.index(index)), b.appending(.index(index)), element)
            emit(.assign(.local(index), .binary(.add, .copy(.local(index)), .constant(.int(1, word)), mode: .wrapping)))
            f.blocks[current].terminator = .goto(head)
            current = done
        } else {
            let isTuple: Bool
            if case .tuple = program.types[type] { isTuple = true } else { isTuple = false }
            for (i, partType) in properties.fields(of: type).enumerated() {
                let step: Projection = isTuple ? .tupleElement(i) : .field(i)
                try part(a.appending(step), b.appending(step), partType)
            }
        }
        answer(ifEqual)
        out.functions[id] = f
    }
}
