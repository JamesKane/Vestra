import VestraCore
import VestraSema
import VestraSyntax

/// Builds one function: statements, scopes and the order of destruction.
struct FunctionBuilder {
    struct Frame {
        enum Item {
            case local(LocalID)
            /// With the capabilities in scope where it was written, and the
            /// walks it is in with the tables that go with them.
            case deferred(Block, [TypeID: Binding], Reflection?, FileID)
            /// The elements a consuming loop has not reached (§5.5).
            case remaining(LocalID, LocalID)
            /// The elements a repeat literal has made so far (§11).
            case built(LocalID, LocalID)
        }
        /// A block's locals outlive the statements in it; the rest end with one.
        let isBlock: Bool
        var items: [Item] = []
        /// What was made here, whose storage ends when it is left (§12.7).
        var locals: [LocalID] = []
    }
    struct Loop {
        let label: String?
        let continueTo: BlockID
        let breakTo: BlockID
        /// How many frames remain after leaving it, and after going round.
        let breakDepth: Int
        let continueDepth: Int
    }
    struct Binding {
        let local: LocalID
        let isAddress: Bool
    }

    unowned let lowering: MIRLowering
    var f: MIRFunction
    var file: FileID
    var current: BlockID = 0
    var frames: [Frame] = []
    var loops: [Loop] = []
    var doStack: [DoContext] = []
    /// The two sides of the `Result` this function returns, if it throws.
    var throwing: (ok: TypeID, error: TypeID)? = nil
    var names: [BindingID: Binding] = [:]
    var receiver: Binding? = nil
    /// A view of a constant is being made, so its place is in static storage.
    var viewingConstant = false
    /// Where each capability in scope is (§8.1).
    var capabilities: [TypeID: Binding] = [:]
    /// The places an escaping closure holds of a variable it does not hold whole.
    var capturedParts: [BindingID: [(path: [CaptureStep], binding: Binding)]] = [:]
    /// What the generic parameters in scope are here.
    var arguments: MIRLowering.Arguments

    /// The function type the parameter has that an argument is given to, which
    /// says more than the checker's record where the callee is generic.
    var expectedTypes: [ExprID: TypeID] = [:]
    /// Inside a call through `?.`: the receiver's expression stands for what its
    /// Optional holds, and the call's for what it gives when there is one.
    var chainedReceivers: [ExprID: (place: MIRPlace, type: TypeID)] = [:]
    var chainedCalls: [ExprID: TypeID] = [:]
    /// The type of `self` where the closure being lowered is written.
    var outerReceiverType: TypeID = TypeID(0)
    /// Set in an adopted reflective default.
    var reflection: Reflection? = nil
    var closureReturn: ClosureReturn? = nil
    /// Whether the arguments now being lowered that go by pointer are copied
    /// where they are evaluated (§5.6, §13).
    var copiesArguments = false

    init(lowering: MIRLowering, function: MIRFunction, file: FileID, arguments: MIRLowering.Arguments) {
        self.lowering = lowering
        self.f = function
        self.file = file
        self.arguments = arguments
    }

    /// A type read from the checker's tables, in this instance.
    func concrete(_ type: TypeID) -> TypeID { lowering.concrete(type, arguments) }

    var program: TypedProgram { lowering.program }
    var types: TypeTable { program.types }
    var symbols: SymbolTable { program.symbols }
    var properties: TypeProperties { lowering.properties }
    var ast: SourceFileAST { program.asts[file]! }
    var trapRules: TrapRules { TrapRules(program: program, file: file, ast: ast) }

    // MARK: - Blocks, locals, statements

    mutating func newBlock(_ span: SourceSpan) -> BlockID {
        f.blocks.append(MIRBlock(span: span))
        return f.blocks.count - 1
    }

    mutating func emit(_ statement: Statement, _ span: SourceSpan) {
        f.blocks[current].statements.append((statement, span))
    }

    mutating func terminate(_ terminator: Terminator, _ span: SourceSpan? = nil) {
        f.blocks[current].terminator = terminator
        // The place a panic names.
        if let span { f.blocks[current].span = span }
    }

    /// Ends the block with a jump and goes on in the target.
    mutating func go(to block: BlockID) {
        terminate(.goto(block))
        current = block
    }

    /// What follows cannot be reached.
    mutating func cut(_ terminator: Terminator, _ span: SourceSpan) {
        terminate(terminator, span)
        current = newBlock(span)
    }

    mutating func newLocal(_ type: MIRType, _ kind: MIRLocal.Kind, _ span: SourceSpan) -> LocalID {
        f.locals.append(MIRLocal(type: type, kind: kind, span: span))
        let local = f.locals.count - 1
        if !frames.isEmpty { frames[frames.count - 1].locals.append(local) }
        return local
    }

    /// Makes a local last as long as the frame at `index`.
    mutating func keep(_ local: LocalID, in index: Int) {
        for i in frames.indices { frames[i].locals.removeAll { $0 == local } }
        frames[index].locals.append(local)
    }

    /// A temporary of the innermost frame, which destroys it if nothing takes it.
    mutating func temporary(_ type: TypeID, _ span: SourceSpan) -> LocalID {
        let local = newLocal(.value(type), .temporary, span)
        if properties.needsDrop(type) { frames[frames.count - 1].items.append(.local(local)) }
        return local
    }

    /// A value only copied from, which destroys nothing.
    mutating func scratch(_ type: TypeID, _ span: SourceSpan) -> LocalID {
        newLocal(.value(type), .temporary, span)
    }

    mutating func addressTemporary(_ place: MIRPlace, writable: Bool, _ span: SourceSpan) -> LocalID {
        var place = place
        // A field that no pointer could use is borrowed as a copy (§6.3).
        if !writable && isMisplaced(place) {
            let copy = scratch(properties.type(of: place, in: f), span)
            emit(.assign(.local(copy), .use(.copy(place))), span)
            place = .local(copy)
        }
        let local = newLocal(.address(properties.type(of: place, in: f), writable: writable), .temporary, span)
        emit(.assign(.local(local), .addressOf(place)), span)
        return local
    }

    /// Whether `place` is under a `@repr(packed)` struct and needs more
    /// alignment than such a place is sure to have.
    private func isMisplaced(_ place: MIRPlace) -> Bool {
        var type = f.locals[place.localID].type.type
        var packed = false
        for step in place.path {
            if case .field = step, case .nominal(let symbol, _) = types[type], case .struct(let s) = symbols[symbol], s.isPacked {
                packed = true
            }
            type = properties.type(of: step, in: type)
        }
        return packed && (properties.layout.layout(of: type)?.alignment ?? 1) > 1
    }

    /// Puts a local under the block it is declared in.
    mutating func declare(_ local: LocalID) {
        let index = frames.lastIndex { $0.isBlock }!
        keep(local, in: index)
        frames[index].items.append(.local(local))
    }

    mutating func drop(_ place: MIRPlace, _ span: SourceSpan) throws {
        let type = properties.type(of: place, in: f)
        // A `linear` value is consumed, never destroyed: what is left to
        // destroy is what its parts hold besides (§5.5).
        if properties.isLinear(type) {
            let parts = properties.cases(of: type) == nil ? properties.fields(of: type) : []
            if parts.isEmpty {
                emit(.forget(place), span)
                return
            }
            let isTuple: Bool
            if case .tuple = types[type] { isTuple = true } else { isTuple = false }
            for index in parts.indices.reversed() {
                try drop(place.appending(isTuple ? .tupleElement(index) : .field(index)), span)
            }
            return
        }
        guard properties.needsDrop(type) else { return }
        _ = lowering.glue(type, span: span)
        emit(.drop(place), span)
    }

    // MARK: - Scopes and exits (§5.5)

    /// Runs `body` in a new frame, and leaves it.
    mutating func scoped<T>(block: Bool, _ span: SourceSpan, _ body: (inout FunctionBuilder) throws -> T) throws -> T {
        frames.append(Frame(isBlock: block))
        let depth = frames.count - 1
        let result = try body(&self)
        try leave(to: depth, span)
        frames.removeLast(frames.count - depth)
        return result
    }

    /// Destroys what the frames above `depth` hold, innermost first. The frames
    /// stay: an exit is one path of several.
    mutating func leave(to depth: Int, _ span: SourceSpan) throws {
        var index = frames.count - 1
        while index >= depth {
            for (position, item) in frames[index].items.enumerated().reversed() {
                switch item {
                case .local(let local):
                    if case .value = f.locals[local].type { try drop(.local(local), span) }
                case .remaining(let array, let cursor):
                    try dropRemaining(array, from: cursor, span)
                case .built(let array, let cursor):
                    try dropBuilt(array, below: cursor, span)
                case .deferred(let block, let written, let walks, let tables):
                    // As if written here, with what was declared before it.
                    let saved = frames, inScope = (capabilities, reflection, file)
                    (capabilities, reflection, file) = (written, walks, tables)
                    defer { (capabilities, reflection, file) = inScope }
                    frames = Array(frames[0...index])
                    frames[index].items = Array(frames[index].items[0..<position])
                    try lowerBlock(block, into: nil)
                    frames = saved
                }
            }
            if !frames[index].locals.isEmpty { emit(.scopeEnd(frames[index].locals), span) }
            index -= 1
        }
    }

    // MARK: - Functions

    mutating func open(_ span: SourceSpan) {
        current = newBlock(span)
        let body = newBlock(span)
        go(to: body)
        frames = [Frame(isBlock: true)]
    }

    mutating func lower(body: Block, symbol: FuncSymbol) throws -> MIRFunction {
        let span = body.span
        open(span)
        if symbol.throwsType != nil { throwing = properties.result(f.result) }
        let row = lowering.passed(lowering.substitutedRow(symbol.capabilities, arguments))
        var parameters = f.parameters.dropLast(row.count)
        for (entry, parameter) in zip(row, f.parameters.suffix(row.count)) { capabilities[entry.cap] = bind(parameter) }
        if lowering.receiver(of: symbol) != nil {
            let parameter = parameters.removeFirst()
            receiver = bind(parameter)
            if symbol.receiverMode == .sink { declare(parameter.local) }
        }
        for (index, parameter) in parameters.enumerated() {
            names[.parameter(index)] = bind(parameter)
            if symbol.params[index].mode == .sink { declare(parameter.local) }
        }
        try finish(body, span)
        return f
    }

    mutating func lowerDeinit(body: Block, span: SourceSpan) throws -> MIRFunction {
        open(span)
        receiver = bind(f.parameters[0])
        try finish(body, span)
        return f
    }

    func bind(_ parameter: MIRParameter) -> Binding {
        if case .address = f.locals[parameter.local].type { return Binding(local: parameter.local, isAddress: true) }
        return Binding(local: parameter.local, isAddress: false)
    }

    mutating func finish(_ body: Block, _ span: SourceSpan) throws {
        if let throwing {
            // The value of the body is what `.ok` holds.
            let ok = newLocal(.value(throwing.ok), .temporary, span)
            let wanted = throwing.ok != types.unitType && throwing.ok != types.neverType
            try lowerBlock(body, into: wanted ? .local(ok) : nil)
            if throwing.ok != types.neverType {
                emit(.assign(.local(0), .aggregate(f.result, case: 0, [wanted ? consumption(.local(ok)) : .constant(.unit)])), span)
            }
            try leave(to: 0, span)
            terminate(throwing.ok == types.neverType ? .unreachable : .returnNormally)
            return
        }
        let result = types.unitType == f.result || f.returnsNever ? nil : MIRPlace.local(0)
        try lowerBlock(body, into: result)
        if f.returnsNever {
            terminate(.unreachable)
        } else {
            try leave(to: 0, span)
            terminate(.returnNormally)
        }
    }

    // MARK: - Blocks and statements

    /// The value of the last expression goes to `destination`.
    mutating func lowerBlock(_ block: Block, into destination: MIRPlace?) throws {
        try scoped(block: true, block.span) { b in
            for (index, id) in block.statements.enumerated() {
                let node = b.ast.arena.stmts[Int(id.rawValue)]
                if let destination, index == block.statements.count - 1, case .expr(let value) = node.kind,
                   b.type(of: value) != b.types.neverType {
                    // Its temporaries end before the block's locals.
                    try b.scoped(block: false, node.span) { try $0.lower(value, into: destination) }
                } else if let destination, index == block.statements.count - 1, case .with(let bindings, let body, _) = node.kind {
                    // A `with` block at the end gives the block its value.
                    try b.lowerWith(bindings, body, into: destination, node.span)
                } else {
                    try b.lowerStatement(id)
                }
            }
        }
    }

    mutating func lowerStatement(_ id: StmtID) throws {
        let node = ast.arena.stmts[Int(id.rawValue)]
        let span = node.span
        switch node.kind {
        case .binding(_, let pattern, _, let value):
            try scoped(block: false, span) { try $0.lowerBinding(pattern, value, span) }

        case .declare(_, _, _):
            guard let written = program.declaredTypes[file]?[id] else { throw Unlowered(span: span, what: "this declaration") }
            let type = concrete(written)
            let local = newLocal(.value(type), .binding(""), span)
            if case .declare(_, let name, _) = node.kind { f.locals[local] = MIRLocal(type: .value(type), kind: .binding(name), span: span) }
            names[.declaration(id)] = Binding(local: local, isAddress: false)
            declare(local)

        case .discard(let value):
            try scoped(block: false, span) { b in
                let local = b.temporary(b.type(of: value), span)
                try b.lower(value, into: .local(local))
            }

        case .expr(let value):
            try scoped(block: false, span) { b in
                let type = b.type(of: value)
                if type == b.types.neverType || type == b.types.unitType {
                    try b.lower(value, into: nil)
                } else {
                    let local = b.temporary(type, span)
                    try b.lower(value, into: .local(local))
                }
            }

        case .assign(let target, let op, let value):
            try scoped(block: false, span) { try $0.lowerAssign(target, op, value, span) }

        case .return(let value):
            try scoped(block: false, span) { b in
                if let inside = b.closureReturn {
                    if let value { try b.lower(value, into: inside.destination) }
                    try b.leave(to: inside.depth, span)
                    b.cut(.goto(inside.exit), span)
                    return
                }
                try b.lowerReturn(value, span)
                try b.leave(to: 0, span)
                b.cut(.returnNormally, span)
            }

        case .break(let label), .continue(let label):
            let isBreak: Bool
            if case .break = node.kind { isBreak = true } else { isBreak = false }
            guard let loop = loops.last(where: { label == nil || $0.label == label }) else {
                throw Unlowered(span: span, what: "this jump")
            }
            try leave(to: isBreak ? loop.breakDepth : loop.continueDepth, span)
            cut(.goto(isBreak ? loop.breakTo : loop.continueTo), span)

        case .while(let label, let condition, let body):
            guard case .expr(let test) = condition else {
                if case .let(let pattern, let isSink, let scrutinee) = condition {
                    try lowerWhileLet(label: label, pattern, isSink: isSink, scrutinee, body: body, span)
                }
                return
            }
            let head = newBlock(span), inside = newBlock(span), after = newBlock(span)
            go(to: head)
            // `while true` is left only by a `break`, so it has no other way out.
            if case .boolLiteral(true) = ast.arena[test].kind {
                terminate(.goto(inside))
            } else {
                let value = try lowerCondition(test)
                terminate(.branch(value, then: inside, else: after))
            }
            current = inside
            loops.append(Loop(label: label, continueTo: head, breakTo: after, breakDepth: frames.count, continueDepth: frames.count))
            try lowerBlock(body, into: nil)
            loops.removeLast()
            terminate(.goto(head))
            current = after

        case .for(let label, let pattern, let isSink, let iterable, let body):
            if try lowerWalk(label: label, pattern: pattern, iterable: iterable, body: body, span) { return }
            guard !isSink, case .binary(let op, let low, let high) = ast.arena[iterable].kind,
                  op == .rangeHalfOpen || op == .rangeClosed else {
                try scoped(block: false, span) {
                    try $0.lowerElementLoop(label: label, pattern: pattern, isSink: isSink, iterable: iterable, body: body, span: span)
                }
                return
            }
            try scoped(block: false, span) {
                try $0.lowerRangeLoop(label: label, pattern: pattern, closed: op == .rangeClosed, low: low, high: high, body: body, span: span)
            }

        case .with(let bindings, let body, _):
            try lowerWith(bindings, body, into: nil, span)

        case .defer(let block):
            let index = frames.lastIndex { $0.isBlock }!
            frames[index].items.append(.deferred(block, capabilities, reflection, file))

        case .asm(let args, let templates):
            try scoped(block: false, span) { try $0.lowerAsm(args, templates: templates, span) }
        }
    }

    /// What `with` binds is in scope for its block, and a temporary it binds
    /// lives to the block's end (§8.2).
    mutating func lowerWith(_ bindings: [WithBinding], _ body: Block, into destination: MIRPlace?, _ span: SourceSpan) throws {
        let outer = capabilities
        defer { capabilities = outer }
        try scoped(block: false, span) { b in
            for binding in bindings {
                guard let named = b.program.boundCapabilities[binding.span] else {
                    throw Unlowered(span: binding.span, what: "this capability")
                }
                let capability = b.concrete(named)
                guard let value = binding.value else {
                    if b.lowering.isErased(capability) { continue }
                    throw Unlowered(span: binding.span, what: "this capability")
                }
                // A capability of no size is not kept, though its value is made.
                b.capabilities[capability] = try b.lowerCapability(capability, value, isInout: binding.isInout, binding.span)
            }
            try b.lowerBlock(body, into: destination)
        }
    }

    private mutating func lowerCapability(_ capability: TypeID, _ value: ExprID, isInout: Bool, _ span: SourceSpan) throws -> Binding {
        let type = self.type(of: value)
        var source: MIRPlace
        if let place = try place(of: value) {
            source = place
        } else {
            let local = temporary(type, span)
            try lower(value, into: .local(local))
            source = .local(local)
        }
        if lowering.protocolOf(capability) == nil {
            return Binding(local: addressTemporary(source, writable: true, span), isAddress: true)
        }
        let dynType = lowering.capabilityValueType(capability)
        let pair = scratch(dynType, span)
        if case .dynBound = types[type] {
            if type == dynType {
                emit(.assign(.local(pair), .use(.copy(source))), span)
            } else {
                try otherView(of: source, type, as: dynType, into: .local(pair), span)
            }
        } else {
            emit(.assign(.local(pair), .makeDyn(data: source, table: try lowering.table(type, dynType, span: span))), span)
        }
        return Binding(local: pair, isAddress: false)
    }

    /// A condition's temporaries end before what it chooses (§5.5).
    mutating func lowerCondition(_ expr: ExprID) throws -> Operand {
        let result = scratch(types.boolType, ast.arena[expr].span)
        try scoped(block: false, ast.arena[expr].span) { try $0.lower(expr, into: .local(result)) }
        return .copy(.local(result))
    }

    /// Opens what `if let` or `while let` looks into, and branches to `fail`
    /// unless the pattern matches. The bindings go in a new block frame.
    private mutating func open(
        _ pattern: PatternID, isSink: Bool, _ scrutinee: ExprID, else fail: BlockID, _ span: SourceSpan
    ) throws {
        var place: MIRPlace
        var mode = BindingMode.borrow
        if !isSink, let found = try self.place(of: scrutinee) {
            place = found
        } else {
            // A temporary, and what `sink` takes, is owned.
            let local = temporary(type(of: scrutinee), span)
            try lower(scrutinee, into: .local(local))
            place = .local(local)
            mode = .owned
        }
        let whole = properties.type(of: place, in: f)
        var optional: MIRPlace? = nil
        if case .optional = types[whole] {
            let branch = branchOnNil(place, span)
            current = branch.none
            terminate(.goto(fail))
            current = branch.some
            optional = place
            place = place.appending(.payload(case: 1, field: 0))
        }
        try test(pattern, place, else: fail)
        if let optional, mode == .owned, properties.needsDrop(whole) { emit(.dissolve(optional), span) }
        frames.append(Frame(isBlock: true))
        try bind(pattern, place, mode)
    }

    mutating func lowerIfLet(
        _ pattern: PatternID, isSink: Bool, _ scrutinee: ExprID, then: Block, else other: ElseBranch?,
        into destination: MIRPlace?, _ span: SourceSpan
    ) throws {
        // What the header makes lasts to the end of the construct, `else` included (§5.5).
        try scoped(block: false, span) { builder in
            let fail = builder.newBlock(span), after = builder.newBlock(span)
            let depth = builder.frames.count
            try builder.open(pattern, isSink: isSink, scrutinee, else: fail, span)
            try builder.lowerBlock(then, into: other == nil ? nil : destination)
            try builder.leave(to: depth, span)
            builder.frames.removeLast()
            builder.terminate(.goto(after))
            builder.current = fail
            switch other {
            case .block(let block): try builder.lowerBlock(block, into: destination)
            case .expr(let expr): try builder.lower(expr, into: destination)
            case nil: break
            }
            builder.go(to: after)
        }
    }

    private mutating func lowerWhileLet(
        label: String?, _ pattern: PatternID, isSink: Bool, _ scrutinee: ExprID, body: Block, _ span: SourceSpan
    ) throws {
        let head = newBlock(span), fail = newBlock(span), after = newBlock(span)
        go(to: head)
        // The header's temporaries last one round.
        let depth = frames.count
        frames.append(Frame(isBlock: false))
        try open(pattern, isSink: isSink, scrutinee, else: fail, span)
        loops.append(Loop(label: label, continueTo: head, breakTo: after, breakDepth: depth, continueDepth: depth))
        try lowerBlock(body, into: nil)
        loops.removeLast()
        try leave(to: depth, span)
        terminate(.goto(head))
        current = fail
        frames.removeLast(frames.count - depth - 1)
        try leave(to: depth, span)
        frames.removeLast()
        terminate(.goto(after))
        current = after
    }

    private mutating func lowerRangeLoop(
        label: String?, pattern: PatternID, closed: Bool, low: ExprID, high: ExprID, body: Block, span: SourceSpan
    ) throws {
        let binding = program.lowering.patternBindings[file]?[pattern]
        let type = binding.map { concrete($0.type) } ?? self.type(of: low)
        let cursor = scratch(type, span), end = scratch(type, span)
        try lower(low, into: .local(cursor))
        try lower(high, into: .local(end))
        let head = newBlock(span), inside = newBlock(span), step = newBlock(span), after = newBlock(span)
        let test = scratch(types.boolType, span)
        go(to: head)
        emit(.assign(.local(test), .binary(closed ? .lte : .lt, .copy(.local(cursor)), .copy(.local(end)), mode: .wrapping)), span)
        terminate(.branch(.copy(.local(test)), then: inside, else: after))
        current = inside
        if binding != nil {
            let local = newLocal(.value(type), .binding(""), span)
            emit(.assign(.local(local), .use(.copy(.local(cursor)))), span)
            names[.pattern(pattern)] = Binding(local: local, isAddress: false)
        }
        loops.append(Loop(label: label, continueTo: step, breakTo: after, breakDepth: frames.count - 1, continueDepth: frames.count))
        try lowerBlock(body, into: nil)
        loops.removeLast()
        go(to: step)
        // A closed range may end at the type's largest value.
        if closed {
            let last = scratch(types.boolType, span)
            emit(.assign(.local(last), .binary(.eq, .copy(.local(cursor)), .copy(.local(end)), mode: .wrapping)), span)
            let advance = newBlock(span)
            terminate(.branch(.copy(.local(last)), then: after, else: advance))
            current = advance
        }
        emit(.assign(.local(cursor), .binary(.add, .copy(.local(cursor)), .constant(.int(1, type)), mode: .wrapping)), span)
        terminate(.goto(head))
        current = after
    }

    private mutating func lowerBinding(_ pattern: PatternID, _ value: ExprID, _ span: SourceSpan) throws {
        var node = ast.arena.patterns[Int(pattern.rawValue)]
        if case .inoutBinding(let inner) = node.kind { node = ast.arena.patterns[Int(inner.rawValue)] }
        if let binding = program.lowering.patternBindings[file]?[pattern] {
            let name: String
            switch node.kind {
            case .ident(let n), .letBinding(let n): name = n
            default: name = ""
            }
            let local = newLocal(.value(concrete(binding.type)), .binding(name), node.span)
            try lower(value, into: .local(local))
            names[.pattern(pattern)] = Binding(local: local, isAddress: false)
            declare(local)
        } else {
            let type = self.type(of: value)
            let local = temporary(type, span)
            try lower(value, into: .local(local))
            try bind(pattern, .local(local), .owned)
        }
    }

    // MARK: - Assignment (§5.6, §5.7)

    private mutating func lowerAssign(_ target: ExprID, _ op: AssignOp, _ value: ExprID, _ span: SourceSpan) throws {
        if case .ident("_") = ast.arena[target].kind { throw Unlowered(span: span, what: "this assignment") }
        guard let found = try lazyPlace(target) else { throw Unlowered(span: span, what: "this assignment target") }
        let type = self.type(of: target)
        if op == .assign {
            if try lowerConstantAssign(value, of: type, to: found, span) { return }
            let local = temporary(type, span)
            try lower(value, into: .local(local))
            // The place is found at the store (§5.6).
            let place = try found(&self)
            try drop(place, span)
            emit(.assign(place, .use(consumption(.local(local)))), span)
            return
        }
        let binary: BinaryOp
        switch op {
        case .addAssign: binary = .add
        case .subAssign: binary = .sub
        case .mulAssign: binary = .mul
        case .divAssign: binary = .div
        case .remAssign: binary = .rem
        case .bitAndAssign: binary = .bitAnd
        case .bitOrAssign: binary = .bitOr
        case .bitXorAssign: binary = .bitXor
        case .shlAssign: binary = .shl
        case .shrAssign: binary = .shr
        case .wrapAddAssign: binary = .wrapAdd
        case .wrapSubAssign: binary = .wrapSub
        case .wrapMulAssign: binary = .wrapMul
        case .assign: return
        }
        let old = scratch(type, span)
        let read = try found(&self)
        emit(.assign(.local(old), .use(.copy(read))), span)
        let right = try operand(value)
        let result = scratch(type, span)
        try arithmetic(binary, .copy(.local(old)), right, operand: value, type: type, into: .local(result), span)
        // Checked again, for what evaluating the right side changed.
        let place = try found(&self)
        emit(.assign(place, .use(.copy(.local(result)))), span)
    }

    /// The value of a place, taken: moved where it cannot be copied.
    func consumption(_ place: MIRPlace) -> Operand {
        let type = properties.type(of: place, in: f)
        return properties.needsDrop(type) || !properties.isCopyable(type) ? .move(place) : .copy(place)
    }
}
