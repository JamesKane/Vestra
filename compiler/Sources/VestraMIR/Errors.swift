import VestraCore
import VestraSema
import VestraSyntax

// `throw`, `try` and its variants, and `do`/`catch` (§9). A call that can fail
// returns a `Result`, so these are switches on it and there is no unwinding.
extension FunctionBuilder {
    /// The `do` whose clauses catch the `try`s being lowered.
    struct DoContext {
        /// How many frames remain after leaving its body.
        let depth: Int
        /// Where each `try` and `throw` ends up, and the error it holds there.
        var sites: [(block: BlockID, error: LocalID, type: TypeID)] = []
    }

    func resultType(_ ok: TypeID, _ error: TypeID) -> TypeID {
        types.intern(.nominal(symbols.resultSym, [.type(ok), .type(error)]))
    }

    /// Writes `.ok(value)` or `.err(value)`.
    private mutating func wrap(_ value: Operand, case index: Int, into destination: MIRPlace, _ type: TypeID, _ span: SourceSpan) {
        emit(.assign(destination, .aggregate(type, case: index, [value])), span)
    }

    /// The error at `source`, of a set or a single type, as one of `target`,
    /// which holds every member that can be there.
    mutating func convertError(_ source: LocalID, to target: TypeID, into destination: MIRPlace, _ span: SourceSpan) {
        let from = f.locals[source].type.type
        if from == target {
            emit(.assign(destination, .use(consumption(.local(source)))), span)
            return
        }
        let wanted = properties.members(target)
        guard case .errorSet = types[from] else {
            // One member, put into a larger set.
            guard let index = wanted.firstIndex(of: from) else { cut(.unreachable, span); return }
            wrap(consumption(.local(source)), case: index, into: destination, target, span)
            return
        }
        let had = properties.members(from)
        let tag = scratch(types.intType, span)
        emit(.assign(.local(tag), .discriminant(.local(source))), span)
        let after = newBlock(span), impossible = newBlock(span)
        var targets: [(UInt64, BlockID)] = []
        let entry = current
        for (index, member) in had.enumerated() where wanted.contains(member) {
            let block = newBlock(span)
            targets.append((UInt64(index), block))
            current = block
            // The set ends and what it held is taken.
            if properties.needsDrop(from) || properties.isLinear(from) { emit(.dissolve(.local(source)), span) }
            let part = MIRPlace.local(source).appending(.payload(case: index, field: 0))
            if case .errorSet = types[target] {
                wrap(consumption(part), case: wanted.firstIndex(of: member)!, into: destination, target, span)
            } else {
                emit(.assign(destination, .use(consumption(part))), span)
            }
            terminate(.goto(after))
        }
        current = entry
        terminate(.switchInt(.copy(.local(tag)), targets, otherwise: impossible))
        current = after
    }

    /// Leaves the function with `error` (§9).
    private mutating func fail(_ error: LocalID, _ span: SourceSpan) throws {
        guard let throwing else { throw Unlowered(span: span, what: "`throw` here") }
        // Nothing has the type `Never`, so there is no path here.
        if f.locals[error].type.type == types.neverType { cut(.unreachable, span); return }
        if throwing.error == types.neverType { cut(.unreachable, span); return }
        let converted = newLocal(.value(throwing.error), .temporary, span)
        convertError(error, to: throwing.error, into: .local(converted), span)
        wrap(consumption(.local(converted)), case: 1, into: .local(0), f.result, span)
        try leave(to: 0, span)
        cut(.returnNormally, span)
    }

    mutating func lowerThrow(_ value: ExprID, _ span: SourceSpan) throws {
        let taken = newLocal(.value(type(of: value)), .temporary, span)
        try lower(value, into: .local(taken))
        try raise(taken, type(of: value), span)
    }

    /// Sends the error `taken` to the clauses of the `do` around, or else to the
    /// caller (§9).
    mutating func raise(_ taken: LocalID, _ type: TypeID, _ span: SourceSpan) throws {
        guard let context = doStack.last else { return try fail(taken, span) }
        // The error outlives what is left on the way to the `catch`.
        keep(taken, in: context.depth - 1)
        try leave(to: context.depth, span)
        let landing = newBlock(span)
        cut(.goto(landing), span)
        doStack[doStack.count - 1].sites.append((landing, taken, type))
    }

    /// Returns `value`, which a function that throws wraps in `.ok`.
    mutating func lowerReturn(_ value: ExprID?, _ span: SourceSpan) throws {
        guard let throwing else {
            if let value { try lower(value, into: types.unitType == f.result ? nil : .local(0)) }
            return
        }
        guard let value else {
            wrap(.constant(.unit), case: 0, into: .local(0), f.result, span)
            return
        }
        if type(of: value) == f.result {
            try lower(value, into: .local(0))
            return
        }
        if type(of: value) == types.neverType {
            try lower(value, into: nil)
            return
        }
        let ok = newLocal(.value(throwing.ok), .temporary, span)
        try lower(value, into: throwing.ok == types.unitType ? nil : .local(ok))
        wrap(throwing.ok == types.unitType ? .constant(.unit) : consumption(.local(ok)), case: 0, into: .local(0), f.result, span)
    }

    mutating func lowerTry(_ kind: TryKind, _ expr: ExprID, _ operand: ExprID, into destination: MIRPlace?, _ span: SourceSpan) throws {
        let whole = type(of: operand)
        guard let parts = properties.result(whole) else { throw Unlowered(span: span, what: "this `try`") }
        let result = temporary(whole, span)
        try lower(operand, into: .local(result))
        let tag = scratch(types.intType, span)
        emit(.assign(.local(tag), .discriminant(.local(result))), span)
        let ok = MIRPlace.local(result).appending(.payload(case: 0, field: 0))
        let error = MIRPlace.local(result).appending(.payload(case: 1, field: 0))
        /// The value, taken out of the `Result`, which ends.
        func succeed(into place: MIRPlace?, _ b: inout FunctionBuilder) {
            if b.properties.needsDrop(whole) || b.properties.isLinear(whole) { b.emit(.dissolve(.local(result)), span) }
            if parts.ok == b.types.neverType { return }
            if parts.ok == b.types.unitType {
                if let place { b.emit(.assign(place, .use(.constant(.unit))), span) }
                return
            }
            let target = place ?? .local(b.temporary(parts.ok, span))
            b.emit(.assign(target, .use(b.consumption(ok))), span)
        }
        switch kind {
        case .force:
            let good = scratch(types.boolType, span)
            emit(.assign(.local(good), .binary(.eq, .copy(.local(tag)), .constant(.int(0, types.intType)), mode: .wrapping)), span)
            try check(.use(.copy(.local(good))), expected: true, .tryForce, span)
            succeed(into: destination, &self)
        case .propagate:
            let bad = newBlock(span), good = newBlock(span)
            terminate(.switchInt(.copy(.local(tag)), [(1 as UInt64, bad)], otherwise: good))
            current = bad
            if parts.error == types.neverType {
                terminate(.unreachable)
            } else {
                if properties.needsDrop(whole) || properties.isLinear(whole) { emit(.dissolve(.local(result)), span) }
                let taken = newLocal(.value(parts.error), .temporary, span)
                emit(.assign(.local(taken), .use(consumption(error))), span)
                try raise(taken, parts.error, span)
            }
            current = good
            succeed(into: destination, &self)
        case .optional:
            let wanted = self.type(of: expr)
            let target = destination ?? .local(temporary(wanted, span))
            let bad = newBlock(span), good = newBlock(span), after = newBlock(span)
            terminate(.switchInt(.copy(.local(tag)), [(1 as UInt64, bad)], otherwise: good))
            current = good
            if properties.needsDrop(whole) || properties.isLinear(whole) { emit(.dissolve(.local(result)), span) }
            let value: Operand
            if parts.ok == types.unitType {
                value = .constant(.unit)
            } else {
                let taken = newLocal(.value(parts.ok), .temporary, span)
                emit(.assign(.local(taken), .use(consumption(ok))), span)
                value = consumption(.local(taken))
            }
            emit(.assign(target, .aggregate(wanted, case: 1, [value])), span)
            terminate(.goto(after))
            current = bad
            // A `linear` `Result` is not destroyed with its temporary. It ends
            // here, and an error that has something to destroy goes on its own.
            if properties.isLinear(whole) {
                emit(.dissolve(.local(result)), span)
                if properties.needsDrop(parts.error) {
                    let taken = temporary(parts.error, span)
                    emit(.assign(.local(taken), .use(consumption(error))), span)
                }
            }
            emit(.assign(target, .aggregate(wanted, case: 0, [])), span)
            go(to: after)
        }
    }

    mutating func lowerDo(_ body: Block, _ catches: [CatchClause], into destination: MIRPlace?, _ span: SourceSpan) throws {
        // The error caught lasts to the end of the construct.
        try scoped(block: false, span) { b in
            let after = b.newBlock(span)
            b.doStack.append(DoContext(depth: b.frames.count))
            try b.lowerBlock(body, into: destination)
            let context = b.doStack.removeLast()
            b.terminate(.goto(after))
            if !context.sites.isEmpty {
                try b.lowerCatches(catches, context, into: destination, after: after, span)
            }
            b.current = after
        }
    }

    private mutating func lowerCatches(
        _ catches: [CatchClause], _ context: DoContext, into destination: MIRPlace?, after: BlockID, _ span: SourceSpan
    ) throws {
        guard let raised = types.errorSet(context.sites.map(\.type)) else { return }
        let error = newLocal(.value(raised), .temporary, span)
        let dispatch = newBlock(span)
        for site in context.sites {
            current = site.block
            convertError(site.error, to: raised, into: .local(error), span)
            terminate(.goto(dispatch))
        }
        current = dispatch
        if properties.needsDrop(raised) { frames[frames.count - 1].items.append(.local(error)) }
        let members = properties.members(raised)
        for clause in catches {
            let next = newBlock(clause.span)
            frames.append(Frame(isBlock: true))
            let depth = frames.count - 1
            var taken = true
            if let pattern = clause.pattern {
                let node = ast.arena.patterns[Int(pattern.rawValue)]
                let bound = program.catchTypes[file]?[pattern].map { concrete($0) }
                switch node.kind {
                case .wildcard:
                    break
                case .letBinding, .ident:
                    // What the clauses above leave.
                    if let bound, bound != types.neverType {
                        let narrowed = newLocal(.value(bound), .temporary, node.span)
                        convertError(error, to: bound, into: .local(narrowed), node.span)
                        try bind(pattern, .local(narrowed), .owned)
                    } else {
                        taken = false
                    }
                case .typedMember(_, _, let sub):
                    if let bound, let index = members.firstIndex(of: bound) {
                        var place = MIRPlace.local(error)
                        if case .errorSet = types[raised] {
                            try testCase(index, place, else: next, node.span)
                            place = place.appending(.payload(case: index, field: 0))
                        }
                        try test(sub, place, else: next)
                        if place.path.count > 0 && properties.needsDrop(raised) { emit(.dissolve(.local(error)), node.span) }
                        try bind(sub, place, .owned)
                    } else {
                        taken = false
                    }
                default:
                    try test(pattern, .local(error), else: next)
                    try bind(pattern, .local(error), .owned)
                }
            }
            if taken {
                try lowerBlock(clause.body, into: destination)
                try leave(to: depth, clause.span)
                terminate(.goto(after))
            } else {
                terminate(.goto(next))
            }
            let made = frames[depth].locals
            frames.removeLast(frames.count - depth)
            current = next
            if !made.isEmpty { emit(.scopeEnd(made), clause.span) }
        }
        terminate(.unreachable)
    }
}
