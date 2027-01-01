import VestraCore
import VestraSema
import VestraSyntax

// Fixed arrays and spans (§7.5, §11, §12.1): indexing, their operations, and
// the loops over them.
extension FunctionBuilder {
    /// A place found where it is used: its subexpressions are evaluated already,
    /// and its checks are made each time it is asked for (§5.6).
    typealias LazyPlace = (inout FunctionBuilder) throws -> MIRPlace

    /// The word that indexes and counts are computed in.
    var indexType: TypeID { types.intern(.primitive(.uint64)) }

    /// An integer expression as an index. A negative one is a large one.
    mutating func indexValue(_ expr: ExprID) throws -> LocalID {
        let span = ast.arena[expr].span
        let source = type(of: expr)
        guard types.isInteger(source), properties.size(source) <= 8 else { throw Unlowered(span: span, what: "this index") }
        let value = try operand(expr)
        let local = scratch(indexType, span)
        emit(.assign(.local(local), .convert(value, indexType, saturating: false)), span)
        return local
    }

    /// Traps unless `a op b`, both index words.
    mutating func require(_ op: BinaryOp, _ a: Operand, _ b: Operand, _ kind: TrapKind, _ span: SourceSpan) throws {
        try check(.binary(op, a, b, mode: .wrapping), expected: true, kind, span)
    }

    mutating func count(of view: MIRPlace, _ span: SourceSpan) -> Operand {
        let local = scratch(indexType, span)
        emit(.assign(.local(local), .length(view)), span)
        return .copy(.local(local))
    }

    /// The elements of a span, reached through its data pointer.
    mutating func data(of view: MIRPlace, element: TypeID, _ span: SourceSpan) -> MIRPlace {
        let local = newLocal(.address(element, writable: true), .temporary, span)
        emit(.assign(.local(local), .spanData(view)), span)
        return MIRPlace(.pointee(local))
    }

    /// `base[index]`, where that names an element.
    mutating func element(_ base: ExprID, _ args: [BracketArg], _ span: SourceSpan) throws -> LazyPlace? {
        guard args.count == 1, case .arg(let argument) = args[0].kind else { return nil }
        let whole = type(of: base)
        guard properties.array(whole) != nil || properties.span(whole) != nil else { return nil }
        let safe = trapRules.indexCannotTrap(of: whole, args)
        let found: LazyPlace
        if let lazy = try lazyPlace(base) {
            found = lazy
        } else {
            let place = try materialize(base)
            found = { _ in place }
        }
        let index = try indexValue(argument.expr)
        if let array = properties.array(whole) {
            return { b in
                let place = try found(&b)
                if !safe { try b.require(.lt, .copy(.local(index)), .constant(.int(UInt64(array.count), b.indexType)), .bounds, span) }
                return place.appending(.index(index))
            }
        }
        let element = properties.span(whole)!.element
        return { b in
            let view = try found(&b)
            try b.require(.lt, .copy(.local(index)), b.count(of: view, span), .bounds, span)
            return b.data(of: view, element: element, span).appending(.element(index))
        }
    }

    // MARK: - Operations

    /// `count` of an array, a span or a string.
    mutating func lowerCount(_ base: ExprID, into destination: MIRPlace?, _ span: SourceSpan) throws -> Bool {
        let source = type(of: base)
        var isText = false
        if case .primitive(let p) = types[source] { isText = p == .str || p == .strConst }
        guard isText || properties.array(source) != nil || properties.span(source) != nil else { return false }
        let view = try materialize(base)
        let value: Rvalue
        if let array = properties.array(source) {
            value = .use(.constant(.int(UInt64(array.count), types.intType)))
        } else {
            value = .length(view)
        }
        if let destination { emit(.assign(destination, value), span) }
        return true
    }

    /// The operations that make or cut a view. `false` if `member` is none.
    mutating func lowerViewBuiltin(
        _ member: BuiltinMember, _ expr: ExprID, base: ExprID, args: [CallArg], into destination: MIRPlace?
    ) throws -> Bool {
        let span = ast.arena[expr].span
        let target = type(of: expr)
        let result = destination ?? .local(temporary(target, span))
        func constant(_ value: Int) -> Operand { .constant(.int(UInt64(value), indexType)) }
        switch member {
        case .of:
            guard properties.span(target) != nil, args.count == 1 else { return false }
            let place = try viewed(args[0].expr, mutably: isMutSpan(target))
            emit(.assign(result, .makeView(data: place, count: constant(1))), span)
        case .span, .mutSpan:
            guard let array = properties.array(type(of: base)) else { return false }
            let place = try viewed(base, mutably: member == .mutSpan)
            emit(.assign(result, .makeView(data: place, count: constant(array.count))), span)
        case .loadAs:
            // `nil` unless all of the value's bytes are in the span (§4.2).
            guard let view = properties.span(type(of: base)), args.count == 1,
                  case .optional(let wanted) = types[target] else { return false }
            let place = try materialize(base)
            let index = try indexValue(args[0].expr)
            let size = constant(properties.size(wanted))
            let length = count(of: place, span)
            let holds = scratch(types.boolType, span), last = scratch(indexType, span), inside = scratch(types.boolType, span)
            let some = newBlock(span), none = newBlock(span), after = newBlock(span), room = newBlock(span)
            emit(.assign(.local(holds), .binary(.gte, length, size, mode: .wrapping)), span)
            terminate(.branch(.copy(.local(holds)), then: room, else: none))
            current = room
            emit(.assign(.local(last), .binary(.sub, length, size, mode: .wrapping)), span)
            emit(.assign(.local(inside), .binary(.lte, .copy(.local(index)), .copy(.local(last)), mode: .wrapping)), span)
            terminate(.branch(.copy(.local(inside)), then: some, else: none))
            current = some
            let bytes = data(of: place, element: view.element, span)
            let found = newLocal(.address(wanted, writable: false), .temporary, span)
            let value = scratch(wanted, span)
            let first = newLocal(.address(view.element, writable: false), .temporary, span)
            emit(.assign(.local(first), .addressOf(bytes.appending(.element(index)))), span)
            emit(.assign(.local(found), .reinterpret(.copy(.local(first)), wanted)), span)
            emit(.assign(.local(value), .loadUnaligned(MIRPlace(.pointee(found)))), span)
            emit(.assign(result, .aggregate(target, case: 1, [.copy(.local(value))])), span)
            go(to: after)
            current = none
            emit(.assign(result, .aggregate(target, case: 0, [])), span)
            go(to: after)
            current = after
        case .str, .bytes:
            let value = try operand(base)
            emit(.assign(result, .reinterpret(value, target)), span)
        case .get:
            guard let view = properties.span(type(of: base)), args.count == 1 else { return false }
            guard properties.isCopyable(view.element), !properties.needsDrop(view.element) else {
                throw Unlowered(span: span, what: "`get` of this element")
            }
            let place = try materialize(base)
            let index = try indexValue(args[0].expr)
            let inside = scratch(types.boolType, span)
            emit(.assign(.local(inside), .binary(.lt, .copy(.local(index)), count(of: place, span), mode: .wrapping)), span)
            let some = newBlock(span), none = newBlock(span), after = newBlock(span)
            terminate(.branch(.copy(.local(inside)), then: some, else: none))
            current = some
            let found = data(of: place, element: view.element, span).appending(.element(index))
            emit(.assign(result, .aggregate(target, case: 1, [.copy(found)])), span)
            terminate(.goto(after))
            current = none
            emit(.assign(result, .aggregate(target, case: 0, [])), span)
            go(to: after)
        case .slice:
            // `nil` unless `from <= to <= count`; a negative bound compares high.
            let whole = type(of: base)
            guard let view = properties.span(whole), args.count == 2,
                  case .optional(let piece) = types[target] else { return false }
            let place = try materialize(base)
            let from = try indexValue(args[0].expr)
            let to = try indexValue(args[1].expr)
            let length = count(of: place, span)
            let ends = scratch(types.boolType, span), ordered = scratch(types.boolType, span)
            let some = newBlock(span), none = newBlock(span), after = newBlock(span), inside = newBlock(span)
            emit(.assign(.local(ends), .binary(.lte, .copy(.local(to)), length, mode: .wrapping)), span)
            terminate(.branch(.copy(.local(ends)), then: inside, else: none))
            current = inside
            emit(.assign(.local(ordered), .binary(.lte, .copy(.local(from)), .copy(.local(to)), mode: .wrapping)), span)
            terminate(.branch(.copy(.local(ordered)), then: some, else: none))
            current = some
            let elements = data(of: place, element: view.element, span)
            let size = scratch(indexType, span), part = scratch(piece, span)
            emit(.assign(.local(size), .binary(.sub, .copy(.local(to)), .copy(.local(from)), mode: .wrapping)), span)
            emit(.assign(.local(part), .makeView(data: elements.appending(.element(from)), count: .copy(.local(size)))), span)
            emit(.assign(result, .aggregate(target, case: 1, [.copy(.local(part))])), span)
            go(to: after)
            current = none
            emit(.assign(result, .aggregate(target, case: 0, [])), span)
            go(to: after)
            current = after
        case .split:
            let whole = type(of: base)
            guard let view = properties.span(whole), args.count == 1 else { return false }
            let place = try materialize(base)
            let at = try indexValue(args[0].expr)
            let length = count(of: place, span)
            try require(.lte, .copy(.local(at)), length, .splitRange, span)
            let elements = data(of: place, element: view.element, span)
            let rest = scratch(indexType, span)
            emit(.assign(.local(rest), .binary(.sub, length, .copy(.local(at)), mode: .wrapping)), span)
            let first = scratch(whole, span), second = scratch(whole, span)
            emit(.assign(.local(first), .makeView(data: elements, count: .copy(.local(at)))), span)
            emit(.assign(.local(second), .makeView(data: elements.appending(.element(at)), count: .copy(.local(rest)))), span)
            emit(.assign(result, .aggregate(target, case: nil, [.copy(.local(first)), .copy(.local(second))])), span)
        case .chunks:
            let whole = type(of: base)
            guard let view = properties.span(whole), args.count == 1 else { return false }
            let place = try materialize(base)
            let size = try indexValue(args[0].expr)
            try require(.gt, .copy(.local(size)), constant(0), .splitRange, span)
            let pointer = types.intern(.nominal(symbols.mutPtrSym, [.type(view.element)]))
            let elements = addressTemporary(data(of: place, element: view.element, span), writable: true, span)
            let data = scratch(pointer, span), length = scratch(indexType, span)
            emit(.assign(.local(data), .reinterpret(.copy(.local(elements)), pointer)), span)
            emit(.assign(.local(length), .length(place)), span)
            let parts = chunksParts(view.element)
            let made = scratch(parts, span)
            emit(.assign(.local(made), .aggregate(parts, case: nil, [.copy(.local(data)), .copy(.local(length)), .copy(.local(size))])), span)
            emit(.assign(result, .reinterpret(.copy(.local(made)), target)), span)
        case .next:
            guard let element = chunksElement(type(of: base)) else { return false }
            guard let chunks = try self.place(of: base) else { throw Unlowered(span: span, what: "`next` of this") }
            try nextChunk(chunks, element: element, target, into: result, span)
        default:
            return false
        }
        return true
    }

    /// The element of a `MutChunks[T]`.
    func chunksElement(_ type: TypeID) -> TypeID? {
        guard case .nominal(let sym, let args) = types[type], sym == symbols.mutChunksSym,
              case .type(let element)? = args.first else { return nil }
        return element
    }

    /// What a `MutChunks` holds: where what is left begins, how much that is,
    /// and the size of a piece.
    private func chunksParts(_ element: TypeID) -> TypeID {
        let pointer = types.intern(.nominal(symbols.mutPtrSym, [.type(element)]))
        return types.intern(.tuple([pointer, indexType, indexType]))
    }

    /// The next piece of `chunks`, or `nil`, put in `result` of type `target`.
    private mutating func nextChunk(
        _ chunks: MIRPlace, element: TypeID, _ target: TypeID, into result: MIRPlace, _ span: SourceSpan
    ) throws {
        let parts = chunksParts(element)
        let whole = addressTemporary(chunks, writable: true, span)
        let held = newLocal(.address(parts, writable: true), .temporary, span)
        emit(.assign(.local(held), .reinterpret(.copy(.local(whole)), parts)), span)
        let data = MIRPlace(.pointee(held), [.tupleElement(0)]), rest = MIRPlace(.pointee(held), [.tupleElement(1)])
        let size = MIRPlace(.pointee(held), [.tupleElement(2)])
        let more = scratch(types.boolType, span)
        emit(.assign(.local(more), .binary(.gt, .copy(rest), .constant(.int(0, indexType)), mode: .wrapping)), span)
        let some = newBlock(span), none = newBlock(span), after = newBlock(span)
        terminate(.branch(.copy(.local(more)), then: some, else: none))
        current = some
        let count = scratch(indexType, span), short = scratch(types.boolType, span)
        emit(.assign(.local(count), .use(.copy(size))), span)
        emit(.assign(.local(short), .binary(.lt, .copy(rest), .copy(size), mode: .wrapping)), span)
        let last = newBlock(span), taken = newBlock(span)
        terminate(.branch(.copy(.local(short)), then: last, else: taken))
        current = last
        emit(.assign(.local(count), .use(.copy(rest))), span)
        go(to: taken)
        let elements = newLocal(.address(element, writable: true), .temporary, span)
        emit(.assign(.local(elements), .reinterpret(.copy(data), element)), span)
        let piece = types.intern(.nominal(symbols.mutSpanSym, [.type(element)]))
        let view = scratch(piece, span)
        emit(.assign(.local(view), .makeView(data: MIRPlace(.pointee(elements)), count: .copy(.local(count)))), span)
        let following = addressTemporary(MIRPlace(.pointee(elements), [.element(count)]), writable: true, span)
        emit(.assign(data, .reinterpret(.copy(.local(following)), properties.type(of: data, in: f))), span)
        let left = scratch(indexType, span)
        emit(.assign(.local(left), .binary(.sub, .copy(rest), .copy(.local(count)), mode: .wrapping)), span)
        emit(.assign(rest, .use(.copy(.local(left)))), span)
        emit(.assign(result, .aggregate(target, case: 1, [.copy(.local(view))])), span)
        terminate(.goto(after))
        current = none
        emit(.assign(result, .aggregate(target, case: 0, [])), span)
        go(to: after)
    }

    /// `for` over what has a `next`: each value is the loop's to keep (§7.5).
    private mutating func lowerNextLoop(
        label: String?, pattern: PatternID, iterable: ExprID, body: Block, span: SourceSpan
    ) throws {
        let whole = type(of: iterable)
        let source = try materialize(iterable)
        let item: TypeID
        var method: (id: InstanceID, header: MIRFunction)? = nil
        if let element = chunksElement(whole) {
            item = types.intern(.nominal(symbols.mutSpanSym, [.type(element)]))
        } else {
            guard case .protocol(let iterator) = symbols[symbols.iteratorProtoSym],
                  let requirement = iterator.methods["next"], case .func(let next) = symbols[requirement] else {
                throw Unlowered(span: span, what: "`for` over this")
            }
            let target = try lowering.implementation(
                of: requirement, next, protocol: symbols.iteratorProtoSym, for: whole, [:], span)
            let id = lowering.instance(.function(target.symbol, target.arguments), span: span)
            let header = lowering.out.functions[id]
            guard case .optional(let inner) = types[header.result], header.parameters.count == 1,
                  header.parameters[0].byPointer else { throw Unlowered(span: span, what: "`for` over this iterator") }
            item = inner
            method = (id, header)
        }
        let optional = types.optional(item)
        let header = frames.count - 1
        let head = newBlock(span), inside = newBlock(span), after = newBlock(span)
        go(to: head)
        // What a round leaves unbound goes with it, and its bindings are a block.
        frames.append(Frame(isBlock: false))
        let found = newLocal(.value(optional), .temporary, span)
        if let method {
            let address = addressTemporary(source, writable: true, span)
            emit(.call(Call(callee: method.id, arguments: [.copy(.local(address))]), destination: .local(found)), span)
        } else {
            try nextChunk(source, element: chunksElement(whole)!, optional, into: .local(found), span)
        }
        let tag = scratch(types.intType, span), some = scratch(types.boolType, span)
        emit(.assign(.local(tag), .discriminant(.local(found))), span)
        emit(.assign(.local(some), .binary(.neq, .copy(.local(tag)), .constant(.int(0, types.intType)), mode: .wrapping)), span)
        let ended = newBlock(span)
        terminate(.branch(.copy(.local(some)), then: inside, else: ended))
        current = ended
        // `nil` ends without running anything.
        emit(.dissolve(.local(found)), span)
        try leave(to: header + 1, span)
        terminate(.goto(after))
        current = inside
        let taken = temporary(item, span)
        emit(.assign(.local(taken), .use(consumption(MIRPlace.local(found).appending(.payload(case: 1, field: 0))))), span)
        emit(.dissolve(.local(found)), span)
        frames.append(Frame(isBlock: true))
        try bind(pattern, .local(taken), .owned)
        loops.append(Loop(label: label, continueTo: head, breakTo: after, breakDepth: header + 1, continueDepth: header + 1))
        try lowerBlock(body, into: nil)
        loops.removeLast()
        try leave(to: header + 1, span)
        frames.removeLast(2)
        terminate(.goto(head))
        current = after
    }

    /// The place a view is made of. A constant that is only read is viewed in
    /// static storage, so that the view may go anywhere (§5.4).
    private mutating func viewed(_ expr: ExprID, mutably: Bool) throws -> MIRPlace {
        guard !mutably, program.isConstantData(expr, in: file) else { return try materialize(expr) }
        let saved = viewingConstant
        viewingConstant = true
        defer { viewingConstant = saved }
        return try materialize(expr)
    }

    private func isMutSpan(_ type: TypeID) -> Bool {
        if case .nominal(let symbol, _) = types[type] { return symbol == program.symbols.mutSpanSym }
        return false
    }

    // MARK: - Loops over elements (§7.5)

    mutating func lowerElementLoop(
        label: String?, pattern: PatternID, isSink: Bool, iterable: ExprID, body: Block, span: SourceSpan
    ) throws {
        let whole = type(of: iterable)
        let array = properties.array(whole), view = properties.span(whole)
        if array == nil && view == nil && !isSink {
            try lowerNextLoop(label: label, pattern: pattern, iterable: iterable, body: body, span: span)
            return
        }
        guard array != nil || view != nil && !isSink else { throw Unlowered(span: span, what: "`for` over this") }
        let cursor = scratch(indexType, span), end = scratch(indexType, span)
        emit(.assign(.local(cursor), .use(.constant(.int(0, indexType)))), span)
        var place: MIRPlace
        if isSink {
            // The loop owns the array, and what it does not reach it destroys.
            let hidden = newLocal(.value(whole), .temporary, span)
            try lower(iterable, into: .local(hidden))
            place = .local(hidden)
            frames[frames.count - 1].items.append(.remaining(hidden, cursor))
        } else {
            place = try materialize(iterable)
        }
        if let array {
            emit(.assign(.local(end), .use(.constant(.int(UInt64(array.count), indexType)))), span)
        } else {
            emit(.assign(.local(end), .length(place)), span)
            place = data(of: place, element: view!.element, span)
        }
        let header = frames.count - 1
        let head = newBlock(span), inside = newBlock(span), after = newBlock(span)
        go(to: head)
        let more = scratch(types.boolType, span)
        emit(.assign(.local(more), .binary(.lt, .copy(.local(cursor)), .copy(.local(end)), mode: .wrapping)), span)
        terminate(.branch(.copy(.local(more)), then: inside, else: after))
        current = inside
        let index = scratch(indexType, span)
        emit(.assign(.local(index), .use(.copy(.local(cursor)))), span)
        emit(.assign(.local(cursor), .binary(.add, .copy(.local(cursor)), .constant(.int(1, indexType)), mode: .wrapping)), span)
        let element = place.appending(array != nil ? .index(index) : .element(index))
        // What a round leaves unbound goes with it, and its bindings are a block.
        frames.append(Frame(isBlock: false))
        if isSink {
            let taken = temporary(array!.element, span)
            emit(.assign(.local(taken), .use(consumption(element))), span)
            frames.append(Frame(isBlock: true))
            try bind(pattern, .local(taken), .owned)
        } else {
            frames.append(Frame(isBlock: true))
            try bind(pattern, element, .borrow)
        }
        loops.append(Loop(label: label, continueTo: head, breakTo: after, breakDepth: header + 1, continueDepth: header + 1))
        try lowerBlock(body, into: nil)
        loops.removeLast()
        try leave(to: header + 1, span)
        frames.removeLast(2)
        terminate(.goto(head))
        current = after
    }

    /// Destroys, last first, the elements from `cursor` on, and ends the array.
    mutating func dropRemaining(_ array: LocalID, from cursor: LocalID, _ span: SourceSpan) throws {
        let (element, count) = properties.array(f.locals[array].type.type)!
        if properties.needsDrop(element) {
            let next = scratch(indexType, span), more = scratch(types.boolType, span)
            emit(.assign(.local(next), .use(.constant(.int(UInt64(count), indexType)))), span)
            let head = newBlock(span), inside = newBlock(span), after = newBlock(span)
            go(to: head)
            emit(.assign(.local(more), .binary(.gt, .copy(.local(next)), .copy(.local(cursor)), mode: .wrapping)), span)
            terminate(.branch(.copy(.local(more)), then: inside, else: after))
            current = inside
            emit(.assign(.local(next), .binary(.sub, .copy(.local(next)), .constant(.int(1, indexType)), mode: .wrapping)), span)
            try drop(MIRPlace.local(array).appending(.index(next)), span)
            terminate(.goto(head))
            current = after
        }
        emit(.dissolve(.local(array)), span)
    }

    /// Destroys the elements of `array` below `cursor`, the last made first.
    mutating func dropBuilt(_ array: LocalID, below cursor: LocalID, _ span: SourceSpan) throws {
        let (element, _) = properties.array(f.locals[array].type.type)!
        if properties.needsDrop(element) {
            let next = scratch(indexType, span), more = scratch(types.boolType, span)
            emit(.assign(.local(next), .use(.copy(.local(cursor)))), span)
            let head = newBlock(span), inside = newBlock(span), after = newBlock(span)
            go(to: head)
            emit(.assign(.local(more), .binary(.gt, .copy(.local(next)), .constant(.int(0, indexType)), mode: .wrapping)), span)
            terminate(.branch(.copy(.local(more)), then: inside, else: after))
            current = inside
            emit(.assign(.local(next), .binary(.sub, .copy(.local(next)), .constant(.int(1, indexType)), mode: .wrapping)), span)
            try drop(MIRPlace.local(array).appending(.index(next)), span)
            terminate(.goto(head))
            current = after
        }
        emit(.dissolve(.local(array)), span)
    }
}
