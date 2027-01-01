import VestraCore
import VestraSema
import VestraSyntax

// Matching (§5.6, §6.2): test a pattern, then bind it.
extension FunctionBuilder {
    enum BindingMode {
        /// Views of the parts, read or `inout`.
        case borrow
        /// The value ends and its parts are taken.
        case owned
    }

    mutating func lowerMatch(
        _ expr: ExprID, isSink: Bool, scrutinee: ExprID, arms: [MatchArm], into destination: MIRPlace?, span: SourceSpan
    ) throws {
        let isInout = ast.arena.inoutMatches.contains(expr)
        let place: MIRPlace
        var mode = BindingMode.borrow
        if !isSink, let found = try self.place(of: scrutinee) {
            place = found
        } else {
            // A temporary, and what `match sink` takes, is owned.
            let local = temporary(type(of: scrutinee), span)
            try lower(scrutinee, into: .local(local))
            place = .local(local)
            if !isInout { mode = .owned }
        }
        let after = newBlock(span)
        for arm in arms {
            let body = newBlock(arm.span), next = newBlock(arm.span)
            // Every alternative binds the same names, to the same locals.
            var shared: [String: LocalID] = [:]
            frames.append(Frame(isBlock: true))
            let depth = frames.count - 1
            let alternatives: [PatternID?] = arm.isDefault || arm.patterns.isEmpty ? [nil] : arm.patterns.map { $0 }
            for pattern in alternatives {
                let other = newBlock(arm.span)
                if let pattern { try test(pattern, place, else: other) }
                if let guardExpr = arm.guardExpr {
                    // The guard sees views; ownership passes when the arm is taken.
                    var unused: [String: LocalID] = [:]
                    if let pattern { try bind(pattern, place, .borrow, shared: &unused) }
                    let value = try lowerCondition(guardExpr)
                    let taken = newBlock(arm.span)
                    terminate(.branch(value, then: taken, else: next))
                    current = taken
                }
                if let pattern { try bind(pattern, place, mode, shared: &shared) }
                terminate(.goto(body))
                current = other
            }
            // No alternative matched: the next arm.
            go(to: next)
            current = body
            // Lowering of the body happens once, with the arm's bindings.
            switch arm.body {
            case .block(let block): try lowerBlock(block, into: destination)
            case .stmt(let id):
                let node = ast.arena.stmts[Int(id.rawValue)]
                if let destination, case .expr(let value) = node.kind, type(of: value) != types.neverType {
                    try scoped(block: false, node.span) { try $0.lower(value, into: destination) }
                } else {
                    try lowerStatement(id)
                }
            }
            try leave(to: depth, arm.span)
            let made = frames[depth].locals
            frames.removeLast(frames.count - depth)
            terminate(.goto(after))
            current = next
            // What was made while the arm was tried ends where it is passed over.
            if !made.isEmpty { emit(.scopeEnd(made), arm.span) }
        }
        terminate(.unreachable)
        current = after
    }

    private func patternNode(_ pattern: PatternID) -> PatternNode { ast.arena.patterns[Int(pattern.rawValue)] }

    /// Branches to `fail` unless `place` matches.
    mutating func test(_ pattern: PatternID, _ place: MIRPlace, else fail: BlockID) throws {
        let node = patternNode(pattern)
        let span = node.span
        let type = properties.type(of: place, in: f)
        func require(_ condition: Operand, _ builder: inout FunctionBuilder) {
            let next = builder.newBlock(span)
            builder.terminate(.branch(condition, then: next, else: fail))
            builder.current = next
        }
        func equals(_ constant: Constant, _ builder: inout FunctionBuilder) {
            let flag = builder.scratch(builder.types.boolType, span)
            builder.emit(.assign(.local(flag), .binary(.eq, .copy(place), .constant(constant), mode: .wrapping)), span)
            require(.copy(.local(flag)), &builder)
        }
        if let reference = program.lowering.patternReferences[file]?[pattern] {
            switch reference {
            case .enumCase(_, let index):
                try testCase(index, place, else: fail, span)
            case .constant(let symbol):
                // The constant is compared as `==` compares it (§6.2).
                guard case .const = symbols[symbol], let value = lowering.evaluator.evaluateConst(symID: symbol) else {
                    throw Unlowered(span: span, what: "this constant")
                }
                let held = scratch(type, span)
                try store(value, of: type, as: symbol, into: .local(held), span)
                try matches(place, .local(held), type, require: { require($0, &$1) }, &self, span)
            }
            return
        }
        switch node.kind {
        case .wildcard, .letBinding, .ident:
            return
        case .inoutBinding(let inner):
            try test(inner, place, else: fail)
        case .intLiteral(let text, let isNegative) where properties.isWide(type):
            guard let written = WideLiteral(digits: text, negative: isNegative) else {
                throw Unlowered(span: span, what: "this literal")
            }
            equals(.wide(written.tag, type), &self)
        case .intLiteral(let text, let isNegative):
            let digits = text.filter { $0 != "_" }
            var value: UInt64? = nil
            for (prefix, radix) in [("0x", 16), ("0o", 8), ("0b", 2)] where digits.hasPrefix(prefix) {
                value = UInt64(digits.dropFirst(2), radix: radix)
            }
            guard let found = value ?? UInt64(digits), carried(found, type, negated: isNegative) else {
                throw Unlowered(span: span, what: "integers of more than 64 bits")
            }
            equals(.int(isNegative ? 0 &- found : found, type), &self)
        case .boolLiteral(let value):
            equals(.bool(value), &self)
        case .floatLiteral(let text):
            guard let value = floatValue(text.filter { $0 != " " }, primitive(type)) else { throw Unlowered(span: span, what: "this literal") }
            equals(.float(value, type), &self)
        case .byteCharLiteral(let text):
            guard let byte = literalBytes(of: text, quote: "'").first else { throw Unlowered(span: span, what: "this literal") }
            equals(.int(UInt64(byte), type), &self)
        case .stringLiteral(let text):
            let held = scratch(type, span)
            emit(.assign(.local(held), .use(.constant(.string(literalBytes(of: text, quote: "\""), type)))), span)
            try matches(place, .local(held), type, require: { require($0, &$1) }, &self, span)
        case .nilLiteral:
            try testCase(0, place, else: fail, span)
        case .optionalSome(let inner):
            try testCase(1, place, else: fail, span)
            try test(inner, place.appending(.payload(case: 1, field: 0)), else: fail)
        case .enumCase(let name, let subpatterns):
            guard case .nominal(let sym, _) = types[type], case .enum(let e) = symbols[sym],
                  let index = e.cases.firstIndex(where: { $0.name == name }) else { throw Unlowered(span: span, what: "this pattern") }
            try testCase(index, place, else: fail, span)
            for (i, sub) in subpatterns.enumerated() { try test(sub, place.appending(.payload(case: index, field: i)), else: fail) }
        case .structPattern(_, let fields, _):
            for field in fields { try test(field.pattern, place.appending(.field(try fieldIndex(field.name, type, span))), else: fail) }
        case .tuple(let elements):
            for (i, sub) in elements.enumerated() { try test(sub, place.appending(.tupleElement(i)), else: fail) }
        case .typedMember(let path, _, let sub):
            // `T(p)` takes an error of the member type `T` (§9).
            if let found = member(of: type, named: path) {
                if case .errorSet = types[type] {
                    try testCase(found, place, else: fail, span)
                    try test(sub, place.appending(.payload(case: found, field: 0)), else: fail)
                } else {
                    try test(sub, place, else: fail)
                }
            } else {
                terminate(.goto(fail))
                current = newBlock(span)
            }
        default:
            throw Unlowered(span: span, what: "this pattern")
        }
    }

    /// Goes to `fail` unless the value at `place` equals the one at `other`.
    private func matches(
        _ place: MIRPlace, _ other: MIRPlace, _ type: TypeID,
        require: (Operand, inout FunctionBuilder) -> Void, _ builder: inout FunctionBuilder, _ span: SourceSpan
    ) throws {
        let flag = builder.scratch(builder.types.boolType, span)
        if case .primitive(let p) = builder.types[type], p == .str || p == .strConst {
            let order = builder.scratch(builder.types.intType, span)
            builder.emit(.assign(.local(order), .textOrder(place, other)), span)
            builder.emit(.assign(.local(flag), .binary(
                .eq, .copy(.local(order)), .constant(.int(0, builder.types.intType)), mode: .wrapping)), span)
        } else if builder.lowering.isCompound(type) {
            let a = builder.addressTemporary(place, writable: false, span)
            let b = builder.addressTemporary(other, writable: false, span)
            let id = builder.lowering.comparison(.eq, type, span: span)
            builder.emit(.call(Call(callee: id, arguments: [.copy(.local(a)), .copy(.local(b))]), destination: .local(flag)), span)
        } else {
            builder.emit(.assign(.local(flag), .binary(.eq, .copy(place), .copy(other), mode: .wrapping)), span)
        }
        require(.copy(.local(flag)), &builder)
    }

    mutating func testCase(_ index: Int, _ place: MIRPlace, else fail: BlockID, _ span: SourceSpan) throws {
        let type = properties.type(of: place, in: f)
        guard let cases = properties.cases(of: type) else { throw Unlowered(span: span, what: "this pattern") }
        if cases.count == 1 { return }
        let tag = scratch(properties.tagWord(of: type), span)
        emit(.assign(.local(tag), .discriminant(place)), span)
        let next = newBlock(span)
        terminate(.switchInt(.copy(.local(tag)), [(properties.tags(of: type)[index], next)], otherwise: fail))
        current = next
    }

    /// The member of an error set that a name picks out.
    private func member(of type: TypeID, named path: DottedName) -> Int? {
        properties.members(type).firstIndex {
            switch types[$0] {
            case .nominal(let sym, _): return symbols.name(of: sym) == path.parts.last
            case .primitive(let p): return p.rawValue == path.parts.last
            default: return false
            }
        }
    }

    private func fieldIndex(_ name: String, _ type: TypeID, _ span: SourceSpan) throws -> Int {
        guard case .nominal(let sym, _) = types[type], case .struct(let s) = symbols[sym],
              let index = s.fields.firstIndex(where: { $0.name == name }) else { throw Unlowered(span: span, what: "this pattern") }
        return index
    }

    mutating func bind(_ pattern: PatternID, _ place: MIRPlace, _ mode: BindingMode) throws {
        var shared: [String: LocalID] = [:]
        try bind(pattern, place, mode, shared: &shared)
    }

    /// Takes what no name takes, to destroy it at the end of the statement.
    private mutating func discard(_ place: MIRPlace, _ span: SourceSpan) {
        let type = properties.type(of: place, in: f)
        guard properties.needsDrop(type) else { return }
        let local = newLocal(.value(type), .temporary, span)
        // The statement's frame; in a match arm, which is a block, the match's.
        let statement = frames.lastIndex { !$0.isBlock } ?? frames.count - 1
        keep(local, in: statement)
        frames[statement].items.append(.local(local))
        emit(.assign(.local(local), .use(.move(place))), span)
    }

    mutating func bind(_ pattern: PatternID, _ place: MIRPlace, _ mode: BindingMode, shared: inout [String: LocalID]) throws {
        let node = patternNode(pattern)
        let span = node.span
        if program.lowering.patternReferences[file]?[pattern] != nil {
            if mode == .owned { discard(place, span) }
            return
        }
        if let binding = program.lowering.patternBindings[file]?[pattern] {
            let name: String
            switch node.kind {
            case .ident(let n), .letBinding(let n): name = n
            default: name = ""
            }
            if mode == .owned && !binding.inInoutPattern {
                let local = shared[name] ?? newLocal(.value(concrete(binding.type)), .binding(name), span)
                if shared[name] == nil { declare(local) }
                shared[name] = local
                emit(.assign(.local(local), .use(consumption(place))), span)
                names[.pattern(pattern)] = Binding(local: local, isAddress: false)
            } else {
                let writable = binding.isMutable || binding.inInoutPattern
                let local = shared[name] ?? newLocal(.address(concrete(binding.type), writable: writable), .binding(name), span)
                if shared[name] == nil { declare(local) }
                shared[name] = local
                emit(.assign(.local(local), .addressOf(place)), span)
                names[.pattern(pattern)] = Binding(local: local, isAddress: true)
            }
            return
        }
        let type = properties.type(of: place, in: f)
        let takes = mode == .owned && properties.needsDrop(type)
        // A value taken apart ends, though ending it may run no code (§5.7).
        let ends = takes || mode == .owned && properties.isLinear(type)
        switch node.kind {
        case .wildcard:
            if takes { discard(place, span) }
        case .inoutBinding(let inner):
            try bind(inner, place, mode, shared: &shared)
        case .optionalSome(let inner):
            if ends { emit(.dissolve(place), span) }
            try bind(inner, place.appending(.payload(case: 1, field: 0)), mode, shared: &shared)
        case .enumCase(let name, let subpatterns):
            guard case .nominal(let sym, _) = types[type], case .enum(let e) = symbols[sym],
                  let index = e.cases.firstIndex(where: { $0.name == name }) else { throw Unlowered(span: span, what: "this pattern") }
            if ends { emit(.dissolve(place), span) }
            for i in e.cases[index].payloads.indices {
                let part = place.appending(.payload(case: index, field: i))
                if i < subpatterns.count {
                    try bind(subpatterns[i], part, mode, shared: &shared)
                } else if mode == .owned {
                    discard(part, span)
                }
            }
        case .structPattern(_, let fields, _):
            if ends { emit(.dissolve(place), span) }
            var bound: Set<Int> = []
            for field in fields {
                let index = try fieldIndex(field.name, type, span)
                bound.insert(index)
                try bind(field.pattern, place.appending(.field(index)), mode, shared: &shared)
            }
            if mode == .owned {
                for index in properties.fields(of: type).indices where !bound.contains(index) {
                    discard(place.appending(.field(index)), span)
                }
            }
        case .tuple(let elements):
            for (i, sub) in elements.enumerated() { try bind(sub, place.appending(.tupleElement(i)), mode, shared: &shared) }
        case .typedMember(let path, _, let sub):
            guard let found = member(of: type, named: path) else { return }
            if case .errorSet = types[type] {
                if ends { emit(.dissolve(place), span) }
                try bind(sub, place.appending(.payload(case: found, field: 0)), mode, shared: &shared)
            } else {
                try bind(sub, place, mode, shared: &shared)
            }
        case .ident, .letBinding:
            if mode == .owned { discard(place, span) }
        default:
            break
        }
    }
}
