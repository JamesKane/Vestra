import VestraCore
import VestraDiagnostics
import VestraSyntax

// §7.2: what a `where` clause adds to the parameters of its declaration.
extension TypeChecker {
    /// Adds the bounds to their parameters and returns the `const` predicates,
    /// which are checked at each instantiation. What a clause says of a parameter of
    /// an enclosing declaration, or of the target of an extension, goes to `enclosing`.
    func applyWhere(
        _ clauses: [WhereConstraint], to params: inout [GenericParamInfo], enclosing: inout EnclosingConstraints,
        at span: SourceSpan
    ) -> [ExprID] {
        var predicates: [ExprID] = []
        let savedScope = genericScope
        defer { genericScope = savedScope }
        for param in params {
            genericScope[param.name] = param.symbol
            if case .type(let bounds) = param.kind, !bounds.isEmpty { typeParamBounds[param.symbol] = bounds }
        }
        func add(_ bounds: [TypeID], to root: SymbolID) {
            typeParamBounds[root, default: []] += bounds
            guard let index = params.firstIndex(where: { $0.symbol == root }) else {
                enclosing.bounds[root, default: []] += bounds
                return
            }
            let kind: GenericParamInfo.Kind
            switch params[index].kind {
            case .type(let had): kind = .type(bounds: had + bounds)
            case .capabilityRow(let had): kind = .capabilityRow(bounds: had + bounds)
            case .errorSet(let had): kind = .errorSet(bounds: had + bounds)
            case .constant: return
            }
            params[index] = GenericParamInfo(symbol: params[index].symbol, name: params[index].name, kind: kind)
        }
        func record(_ requirement: WhereRequirement, of root: SymbolID) {
            if params.contains(where: { $0.symbol == root }) {
                whereRequirements[root, default: []].append(requirement)
            } else {
                enclosing.requirements.append(requirement)
            }
        }
        for clause in clauses {
            switch clause {
            case .predicate(let expr):
                predicates.append(expr)
            case .bound(let subject, let bound):
                guard let (root, names) = constraintSubject(subject) else { continue }
                let bounds = resolveBounds(bound)
                if names.isEmpty {
                    add(bounds, to: root)
                    assumeRequirements(of: root)
                    continue
                }
                guard let (type, kind) = projectionChain(root, names, at: currentAST.arena[subject].span) else { continue }
                if kind == .errorSet {
                    for one in bounds {
                        if case .nominal(let sym, _) = types[one], case .protocol(let marker) = symbols[sym], !marker.isBuiltin {
                            diagnostics.error(.typeMismatch, "an error set is bounded only by markers (§9)", at: currentAST.arena[subject].span)
                        }
                    }
                }
                rules.projectionBounds[type, default: []] += bounds
                record(WhereRequirement(subject: type, kind: kind, bounds: bounds), of: root)
            case .sameType(let subject, let value):
                let at = currentAST.arena[subject].span
                guard let (root, names) = constraintSubject(subject) else { continue }
                if names.isEmpty {
                    diagnostics.error(.typeMismatch, "a parameter is not fixed by `==`: write the type in its place (§7.2)", at: at)
                    continue
                }
                guard let (type, kind) = projectionChain(root, names, at: at) else { continue }
                if kind != .type {
                    diagnostics.error(.typeMismatch, "a row or an error set is pinned in brackets, not with `==` (§7.3)", at: at)
                    continue
                }
                let wanted = resolveType(value)
                // One step is a pin on the parameter's bound, as `I: P[A = T]` is.
                if names.count == 1, case .assocType(_, let protoSym, let name) = types[type] {
                    add([types.intern(.nominal(protoSym, [.pin(name, .type(wanted))]))], to: root)
                } else if wanted != type {
                    rules.projectionPins[type] = wanted
                    record(WhereRequirement(subject: type, kind: .type, bounds: [], equals: wanted), of: root)
                }
            }
        }
        return predicates
    }

    /// The left side of a constraint: a parameter, then any associated members (§7.2).
    private func constraintSubject(_ subject: TypeExprID) -> (SymbolID, [String])? {
        guard case .named(let path, let args) = currentAST.arena[subject].kind, args.isEmpty,
              let root = genericScope[path.parts[0]] else {
            diagnostics.error(
                .typeMismatch, "a constraint is about a parameter or an associated type of one (§7.2)",
                at: currentAST.arena[subject].span)
            return nil
        }
        return (root, Array(path.parts.dropFirst()))
    }

    /// `root.A.B`, with the kind of its last member.
    func projectionChain(_ root: SymbolID, _ names: [String], at span: SourceSpan) -> (TypeID, WhereRequirement.Kind)? {
        var base = types.intern(.typeParam(root))
        var bounds = typeParamBounds[root] ?? []
        var kind = WhereRequirement.Kind.type
        for name in names {
            guard let declaring = protocolDeclaring(name, in: bounds), case .protocol(let p) = symbols[declaring] else {
                diagnostics.error(.noMember, "`\(types.format(base, symbols: symbols))` has no associated type `\(name)`", at: span)
                return nil
            }
            kind = p.assocRows[name] != nil ? .row : p.assocSets[name] != nil ? .errorSet : .type
            let savedRow = allowsRowProjection, savedSet = allowsErrorSetParam
            allowsRowProjection = true
            allowsErrorSetParam = true
            base = projection(of: base, protocolSym: declaring, name: name, at: span)
            allowsRowProjection = savedRow
            allowsErrorSetParam = savedSet
            bounds = (p.assocTypes[name] ?? []) + (rules.projectionBounds[base] ?? [])
        }
        return (base, kind)
    }

    /// What the protocols bounding a parameter promise of members further down, by
    /// their own `where` clauses.
    func assumeRequirements(of parameter: SymbolID) {
        var seen: Set<SymbolID> = []
        var work = typeParamBounds[parameter] ?? []
        while !work.isEmpty {
            guard case .nominal(let sym, let args) = types[work.removeFirst()], seen.insert(sym).inserted,
                  case .protocol(let p) = symbols[sym] else { continue }
            work += p.superProtocols
            // What the protocol asks of its own parameters holds of the arguments.
            for (param, argument) in zip(p.genericParams, args) {
                guard case .type(let type) = argument, case .typeParam(let given) = types[type],
                      case .type(let bounds) = param.kind else { continue }
                for bound in bounds where !(typeParamBounds[given]?.contains(bound) ?? false) {
                    typeParamBounds[given, default: []].append(bound)
                }
            }
            for requirement in p.whereRequirements {
                var type = types.intern(.typeParam(parameter))
                for step in requirement.steps {
                    type = types.intern(.assocType(base: type, protocolSym: step.protocolSym, name: step.name))
                }
                for bound in requirement.bounds where !(rules.projectionBounds[type]?.contains(bound) ?? false) {
                    rules.projectionBounds[type, default: []].append(bound)
                }
                if let wanted = requirement.equals { rules.projectionPins[type] = wanted }
            }
        }
    }

    /// Proves one constraint for one instantiation.
    func checkRequirement(_ requirement: WhereRequirement, subst: [SymbolID: TypeArg], at span: SourceSpan) {
        let what = types.format(requirement.subject, symbols: symbols)
        if requirement.kind == .row {
            let row = rules.substituteRow([CapEntry(cap: requirement.subject, isInout: false)], with: subst)
            checkRow(row, against: requirement.bounds, named: "row `\(what)`", at: span)
            return
        }
        let found = rules.substitute(requirement.subject, with: subst)
        if let equals = requirement.equals {
            let wanted = rules.substitute(equals, with: subst)
            if found != wanted && found != requirement.subject {
                diagnostics.error(
                    .typeMismatch,
                    "`where` asks `\(what)` to be `\(types.format(wanted, symbols: symbols))`, not `\(types.format(found, symbols: symbols))`",
                    at: span)
            }
        }
        for member in requirement.kind == .errorSet ? types.errorMembers(found) : [found] {
            for bound in requirement.bounds {
                guard case .nominal(let protoSym, _) = types[bound],
                      !rules.conforms(member, to: protoSym, typeParamBounds: typeParamBounds) else { continue }
                diagnostics.error(
                    .typeMismatch,
                    "`\(types.format(member, symbols: symbols))` does not conform to protocol `\(symbols.name(of: protoSym))`, as `where` asks of `\(what)`",
                    at: span)
            }
        }
    }

    /// Proves the constraints on one parameter's members for one instantiation.
    func checkWhereRequirements(of parameter: SymbolID, subst: [SymbolID: TypeArg], at span: SourceSpan) {
        for requirement in whereRequirements[parameter] ?? [] { checkRequirement(requirement, subst: subst, at: span) }
    }

    /// The `where` clause of a `protocol`: of its parameters, and of its associated
    /// members and theirs, inherited ones included.
    func applyProtocolWhere(_ clauses: [WhereConstraint], to sym: inout ProtocolSymbol, symID: SymbolID) {
        let selfBounds = [types.intern(.nominal(symID, []))]
        for clause in clauses {
            let subject: TypeExprID
            var bounds: [TypeID] = []
            var equals: TypeID?
            switch clause {
            case .predicate(let expr):
                sym.wherePredicates.append(expr)
                continue
            case .bound(let s, let bound):
                subject = s
                bounds = resolveBounds(bound)
            case .sameType(let s, let value):
                subject = s
                equals = resolveType(value)
            }
            let at = currentAST.arena[subject].span
            guard case .named(let path, let args) = currentAST.arena[subject].kind, args.isEmpty else {
                diagnostics.error(.typeMismatch, "a constraint is about a parameter or an associated type (§7.2)", at: at)
                continue
            }
            if path.parts.count == 1, let index = sym.genericParams.firstIndex(where: { $0.name == path.parts[0] }),
               case .type(let had) = sym.genericParams[index].kind, equals == nil {
                let param = sym.genericParams[index]
                sym.genericParams[index] = GenericParamInfo(symbol: param.symbol, name: param.name, kind: .type(bounds: had + bounds))
                continue
            }
            var steps: [(protocolSym: SymbolID, name: String)] = []
            var within = selfBounds
            for name in path.parts {
                guard let declaring = protocolDeclaring(name, in: within), case .protocol(let p) = symbols[declaring] else { break }
                steps.append((declaring, name))
                within = p.assocTypes[name] ?? []
            }
            guard steps.count == path.parts.count, equals == nil || steps.count > 1 else {
                diagnostics.error(.typeMismatch, "a constraint is about a parameter or an associated type (§7.2)", at: at)
                continue
            }
            // A bare member of its own adds to what it is declared with.
            let name = path.parts[0]
            if steps.count == 1 && steps[0].protocolSym == symID {
                if sym.assocTypes[name] != nil { sym.assocTypes[name]! += bounds }
                if sym.assocRows[name] != nil { sym.assocRows[name]! += bounds }
                if sym.assocSets[name] != nil { sym.assocSets[name]! += bounds }
            } else {
                sym.whereRequirements.append(ProtocolWhereRequirement(steps: steps, bounds: bounds, equals: equals))
            }
            symbols.updateSymbol(symID) { $0 = .protocol(sym) }
        }
    }

    /// Every conformance meets what the protocol's `where` asks (§7.2).
    func checkProtocolRequirements(
        of proto: ProtocolSymbol, target: TypeID, bindings: [String: TypeID], at span: SourceSpan
    ) {
        for requirement in proto.whereRequirements {
            var type = target
            var known = true
            for (index, step) in requirement.steps.enumerated() {
                if index == 0, let bound = bindings[step.name] {
                    type = bound
                } else if let next = rules.resolveAssocType(on: type, protocolSym: step.protocolSym, name: step.name) {
                    type = next
                } else {
                    known = false
                    break
                }
            }
            let what = requirement.steps.map(\.name).joined(separator: ".")
            guard known else { continue }
            if let wanted = requirement.equals, wanted != type {
                diagnostics.error(.typeMismatch, "`\(proto.name)` asks `\(what)` to be `\(types.format(wanted, symbols: symbols))`", at: span)
            }
            for bound in requirement.bounds {
                if case .nominal(let protoSym, _) = types[bound],
                   !rules.conforms(type, to: protoSym, typeParamBounds: typeParamBounds) {
                    diagnostics.error(
                        .typeMismatch,
                        "`\(what)` = `\(types.format(type, symbols: symbols))` does not conform to `\(symbols.name(of: protoSym))`, as `\(proto.name)` asks",
                        at: span)
                }
            }
        }
    }

    /// `where T: P`, for a parameter named by itself.
    func whereBounds(_ clauses: [WhereConstraint]) -> [(name: String, bound: TypeExprID)] {
        clauses.compactMap { clause in
            guard case .bound(let subject, let bound) = clause,
                  case .named(let path, let args) = currentAST.arena[subject].kind, args.isEmpty, path.parts.count == 1
            else { return nil }
            return (path.parts[0], bound)
        }
    }

    /// A predicate is a `Bool` over the `const` parameters, evaluated like the
    /// inside of a `comptime` block.
    func checkPredicateTypes(_ predicates: [ExprID]) {
        let saved = isInComptimeContext
        isInComptimeContext = true
        defer { isInComptimeContext = saved }
        for predicate in predicates {
            let within = currentAST.arena[predicate].span
            for node in currentAST.arena.exprs {
                guard case .typeOf(let named) = node.kind, node.span.fileID == within.fileID,
                      within.start <= node.span.start, node.span.end <= within.end,
                      !rules.isFixed(.type(resolveType(named))) else { continue }
                diagnostics.error(.typeMismatch, "a `where` predicate is over `const` parameters (§7.2)", at: node.span)
            }
            checkAssignable(
                from: checkExpr(predicate, expected: types.boolType), to: types.boolType, at: currentAST.arena[predicate].span)
        }
    }

    /// A predicate of a conditional conformance. One sema cannot fold is left to
    /// the evaluator, and one about an unfixed parameter is not shown to hold.
    func conformancePredicateHolds(_ predicate: ExprID, in file: FileID, values: [SymbolID: ConstArgValue]) -> Bool {
        guard let ast = allASTs[file] else { return true }
        if values.values.contains(where: \.isSymbolic) { return false }
        switch foldPredicate(predicate, in: file, ast: ast, values: values) {
        case .bool(let holds): return holds
        default:
            predicateObligations.append(PredicateObligation(predicate: predicate, file: file, values: values, span: ast.arena[predicate].span))
            return true
        }
    }

    private func foldPredicate(_ predicate: ExprID, in file: FileID, ast: SourceFileAST, values: [SymbolID: ConstArgValue]) -> ConstArgValue? {
        let savedFile = currentFile, savedAST = currentAST, savedScope = genericScope, savedValues = constBindings
        defer {
            currentFile = savedFile
            currentAST = savedAST
            genericScope = savedScope
            constBindings = savedValues
        }
        currentFile = file
        currentAST = ast
        for symbol in values.keys { genericScope[symbols.name(of: symbol)] = symbol }
        constBindings = values
        return evalConstExpr(predicate)
    }

    /// Checks `where N > 0` for the arguments of one instantiation.
    func checkPredicates(
        _ predicates: [ExprID], in file: FileID, params: [GenericParamInfo], subst: [SymbolID: TypeArg], at span: SourceSpan,
        deferring: Bool = true
    ) {
        guard !predicates.isEmpty, let ast = allASTs[file] else { return }
        var values: [SymbolID: ConstArgValue] = [:]
        for param in params {
            guard case .constant = param.kind else { continue }
            // An argument that is itself a parameter is checked where it is fixed.
            guard case .const(let value) = subst[param.symbol] else { return }
            if value.isSymbolic { return }
        }
        for (symbol, argument) in subst {
            guard case .const(let value) = argument else { continue }
            if value.isSymbolic { return }
            values[symbol] = value
        }
        let savedFile = currentFile, savedAST = currentAST, savedScope = genericScope, savedValues = constBindings
        defer {
            currentFile = savedFile
            currentAST = savedAST
            genericScope = savedScope
            constBindings = savedValues
        }
        currentFile = file
        currentAST = ast
        for symbol in values.keys { genericScope[symbols.name(of: symbol)] = symbol }
        constBindings = values
        for predicate in predicates {
            switch evalConstExpr(predicate) {
            case .bool(true):
                break
            case .bool(false):
                diagnostics.error(.typeMismatch, "these arguments do not satisfy the `where` clause (§7.2)", at: span)
            default:
                // A call, or anything else sema does not fold: the evaluator's,
                // which finds the types of the program for itself.
                guard deferring else { continue }
                predicateObligations.append(PredicateObligation(predicate: predicate, file: file, values: values, span: span))
            }
        }
    }
}

struct WhereRequirement {
    enum Kind { case type, row, errorSet }
    let subject: TypeID
    let kind: Kind
    let bounds: [TypeID]
    var equals: TypeID? = nil
}

/// A predicate to be evaluated for one instantiation.
public struct PredicateObligation: Sendable {
    public let predicate: ExprID
    public let file: FileID
    public let values: [SymbolID: ConstArgValue]
    public let span: SourceSpan
}

/// What a `where` clause says of parameters declared further out.
struct EnclosingConstraints {
    var predicates: [ExprID] = []
    var bounds: [SymbolID: [TypeID]] = [:]
    var requirements: [WhereRequirement] = []
    /// The arguments an extension writes outright, as `Int` in `Box[Int]`, by the
    /// parameter of the target each stands for.
    var arguments: [SymbolID: TypeID] = [:]
}
