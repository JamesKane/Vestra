import VestraCore
import VestraDiagnostics
import VestraSyntax

// §7.3: the associated types, rows and error sets of a protocol.
extension TypeChecker {
    /// A type written as an item of a `using` row.
    func resolveCapability(_ expr: TypeExprID) -> TypeID {
        let saved = allowsRowProjection
        allowsRowProjection = true
        defer { allowsRowProjection = saved }
        return resolveType(expr)
    }

    /// The protocol, among `bounds` and their superprotocols, that declares the member.
    func protocolDeclaring(_ name: String, in bounds: [TypeID]) -> SymbolID? {
        var seen: Set<SymbolID> = []
        var work = bounds
        while !work.isEmpty {
            guard case .nominal(let sym, _) = types[work.removeFirst()], seen.insert(sym).inserted,
                  case .protocol(let p) = symbols[sym] else { continue }
            if p.assocTypes[name] != nil || p.assocRows[name] != nil || p.assocSets[name] != nil { return sym }
            work.append(contentsOf: p.superProtocols)
        }
        return nil
    }

    /// What a `for` over a value of `type` binds, if it is an `Iterator` (§7.5).
    func iteratorElement(_ type: TypeID, at span: SourceSpan) -> TypeID? {
        let iterator = symbols.iteratorProtoSym
        switch types[type] {
        case .typeParam(let param):
            guard protocolDeclaring("Element", in: typeParamBounds[param] ?? []) == iterator else { return nil }
            return projection(of: type, protocolSym: iterator, name: "Element", at: span)
        case .someBound(let bounds, _), .dynBound(let bounds):
            guard protocolDeclaring("Element", in: bounds) == iterator else { return nil }
            return rules.resolveAssocType(on: type, protocolSym: iterator, name: "Element")
                ?? types.intern(.assocType(base: type, protocolSym: iterator, name: "Element"))
        default:
            guard rules.conforms(type, to: iterator, typeParamBounds: typeParamBounds) else { return nil }
            return rules.resolveAssocType(on: type, protocolSym: iterator, name: "Element")
        }
    }

    /// The type that names a member of `base`, where its kind is allowed to be written.
    func projection(of base: TypeID, protocolSym: SymbolID, name: String, at span: SourceSpan) -> TypeID {
        if case .protocol(let p) = symbols[protocolSym] {
            if p.assocRows[name] != nil, !allowsRowProjection {
                diagnostics.error(.typeMismatch, "`\(name)` is an associated row, which may be written only in `using` (§7.3)", at: span)
                return types.errorType
            }
            if p.assocSets[name] != nil, !allowsErrorSetParam {
                diagnostics.error(.typeMismatch, "`\(name)` is an associated error set, which may be written only where an error set is expected (§7.3)", at: span)
                return types.errorType
            }
        }
        switch pinnedMember(of: base, protocolSym: protocolSym, name: name) {
        case .type(let pinned):
            return pinned
        case .errors(let members):
            return types.errorSet(members) ?? types.neverType
        default:
            // A pinned row is spliced by the row that holds it.
            let still = types.intern(.assocType(base: base, protocolSym: protocolSym, name: name))
            return rules.projectionPins[still] ?? still
        }
    }

    /// `row`, with each pinned associated row written out.
    func splicingPins(_ row: [CapEntry]) -> [CapEntry] {
        row.flatMap { entry -> [CapEntry] in
            guard case .assocType(let base, let protocolSym, let name) = types[entry.cap],
                  case .row(let pinned) = pinnedMember(of: base, protocolSym: protocolSym, name: name) else { return [entry] }
            return pinned
        }
    }

    /// A conformance binds every associated row and error set, within its bound.
    func checkAssocBindings(
        of proto: ProtocolSymbol, rows: [String: [CapEntry]], sets: [String: [TypeID]], at span: SourceSpan
    ) {
        for (name, bounds) in proto.assocRows.sorted(by: { $0.key < $1.key }) {
            guard let row = rows[name] else {
                diagnostics.error(.typeMismatch, "the conformance to `\(proto.name)` is missing `using \(name) = (...)`", at: span)
                continue
            }
            checkRow(row, against: bounds, named: "associated row `\(name)`", at: span)
        }
        for (name, bounds) in proto.assocSets.sorted(by: { $0.key < $1.key }) {
            guard let members = sets[name] else {
                diagnostics.error(.typeMismatch, "the conformance to `\(proto.name)` is missing `throws \(name) = (...)`", at: span)
                continue
            }
            for bound in bounds {
                guard case .nominal(let boundSym, _) = types[bound] else { continue }
                for member in members where !rules.conforms(member, to: boundSym, typeParamBounds: typeParamBounds) {
                    diagnostics.error(
                        .typeMismatch,
                        "`\(types.format(member, symbols: symbols))` in `\(name)` does not conform to `\(symbols.name(of: boundSym))`",
                        at: span
                    )
                }
            }
        }
    }

    /// Whether a row entry or error type stands for something not yet known.
    func isAbstractMember(_ type: TypeID) -> Bool {
        switch types[type] {
        case .typeParam, .assocType: return true
        default: return false
        }
    }
}

// MARK: - Pins (`P[Value = T, using Env = (C), throws Failure = (E)]`)

extension TypeChecker {
    /// Reads a pin in the brackets of a protocol.
    func resolvePin(_ arg: GenericArg, of proto: ProtocolSymbol, protocolSym: SymbolID) -> TypeArg? {
        let name: String
        let value: TypeArg
        let bounds: [TypeID]?
        // Inherited members are pinned by name like the protocol's own (§7.3).
        func declaring(_ member: String) -> ProtocolSymbol {
            guard let sym = protocolDeclaring(member, in: [types.intern(.nominal(protocolSym, []))]),
                  case .protocol(let found) = symbols[sym] else { return proto }
            return found
        }
        switch arg.kind {
        case .assocBinding(let n, let t):
            name = n
            value = .type(resolveType(t))
            bounds = declaring(n).assocTypes[n]
        case .assocRow(let n, let items):
            name = n
            let row = resolveRowItems(items)
            for entry in row { requireCapability(entry.cap, at: arg.span) }
            value = .row(row)
            bounds = declaring(n).assocRows[n]
        case .assocSet(let n, let members):
            name = n
            value = .errors(resolveErrorMembers(members))
            bounds = declaring(n).assocSets[n]
        default:
            return nil
        }
        guard let bounds else {
            diagnostics.error(.noMember, "`\(proto.name)` has no such associated member `\(name)` to pin (§7.3)", at: arg.span)
            return nil
        }
        switch value {
        case .row(let row):
            checkRow(row, against: bounds, named: "associated row `\(name)`", at: arg.span)
        case .type(let type):
            checkPinned([type], meets: bounds, name: name, at: arg.span)
        case .errors(let members):
            checkPinned(members, meets: bounds, name: name, at: arg.span)
        default:
            break
        }
        return .pin(name, value)
    }

    private func checkPinned(_ found: [TypeID], meets bounds: [TypeID], name: String, at span: SourceSpan) {
        for bound in bounds {
            guard case .nominal(let sym, _) = types[bound] else { continue }
            for type in found where !rules.conforms(type, to: sym, typeParamBounds: typeParamBounds) {
                diagnostics.error(.typeMismatch, "`\(types.format(type, symbols: symbols))` in `\(name)` does not conform to `\(symbols.name(of: sym))`", at: span)
            }
        }
    }

    /// What the bounds of `base` pin the member to.
    func pinnedMember(of base: TypeID, protocolSym: SymbolID, name: String) -> TypeArg? {
        if case .typeParam(let param) = types[base] {
            return rules.pin(name, of: protocolSym, in: typeParamBounds[param] ?? [])
        }
        return rules.pin(name, of: protocolSym, on: base)
    }

    /// A value that fills `dyn P[...]` or `some P[...]` has what the brackets pin.
    func checkPins(of argument: TypeID, against bound: TypeID, at span: SourceSpan) {
        guard case .nominal(let protoSym, let args) = types[bound] else { return }
        if argument == types.errorType { return }
        for case .pin(let name, let wanted) in args {
            let protoSym = protocolDeclaring(name, in: [bound]) ?? protoSym
            let found: TypeArg?
            if case .type = wanted {
                found = (rules.resolveAssocType(on: argument, protocolSym: protoSym, name: name)).map { .type($0) }
                    ?? pinnedMember(of: argument, protocolSym: protoSym, name: name)
            } else if let row = rules.resolveAssocRow(on: argument, protocolSym: protoSym, name: name) {
                found = .row(row)
            } else if let members = rules.resolveAssocSet(on: argument, protocolSym: protoSym, name: name) {
                found = .errors(types.errorMembers(types.errorSet(members)))
            } else {
                found = pinnedMember(of: argument, protocolSym: protoSym, name: name)
            }
            if found != wanted {
                diagnostics.error(.typeMismatch, "`\(types.format(argument, symbols: symbols))` does not have `\(name)` as pinned here (§7.3)", at: span)
            }
        }
    }
}
