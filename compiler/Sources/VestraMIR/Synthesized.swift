import VestraCore
import VestraSema
import VestraSyntax

// The comparisons of structs, enums and tuples, which no source writes (§10,
// docs/09-backend.md §9.2): `==` and each of `<` and its relatives. Two values
// are compared part by part, in the order declared: `==` stops at the first part
// that differs, and the others at the first of which one side is less. `Hash` and `Clone` have no method a program can name yet.
extension MIRLowering {
    /// The function that answers `a op b` for two values of `type`.
    func comparison(_ op: BinaryOp, _ type: TypeID, span: SourceSpan) -> InstanceID {
        instance(.comparison(op, type), span: span)
    }

    /// Whether `op` can be answered for the type by this file.
    func isCompound(_ type: TypeID) -> Bool {
        switch program.types[type] {
        case .tuple, .array: return true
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
        /// Goes on only if the two parts decide nothing, and answers if they do.
        func part(_ x: MIRPlace, _ y: MIRPlace, _ partType: TypeID) throws {
            if properties.size(partType) == 0 { return }
            let scalar: Bool
            switch program.types[partType] {
            case .primitive(let p) where p != .str && p != .strConst: scalar = true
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

        if let cases = properties.cases(of: type), case .nominal(let sym, _) = program.types[type],
           case .enum(let e) = program.symbols[sym] {
            // A tag is a word; an unsigned raw value is compared as one.
            var tagType = program.types.intType
            if let raw = e.rawType, case .primitive(let p) = program.types[raw], p.rawValue.hasPrefix("UInt") {
                tagType = program.types.intern(.primitive(.uint64))
            }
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
            var targets: [(UInt64, BlockID)] = []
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
