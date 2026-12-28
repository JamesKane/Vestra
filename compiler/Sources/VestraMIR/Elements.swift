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
            let place = try materialize(args[0].expr)
            emit(.assign(result, .makeView(data: place, count: constant(1))), span)
        case .span, .mutSpan:
            guard let array = properties.array(type(of: base)) else { return false }
            let place = try materialize(base)
            emit(.assign(result, .makeView(data: place, count: constant(array.count))), span)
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
        default:
            return false
        }
        return true
    }

    // MARK: - Loops over elements (§7.5)

    mutating func lowerElementLoop(
        label: String?, pattern: PatternID, isSink: Bool, iterable: ExprID, body: Block, span: SourceSpan
    ) throws {
        let whole = type(of: iterable)
        let array = properties.array(whole), view = properties.span(whole)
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
}
