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
        return types.intern(.assocType(base: base, protocolSym: protocolSym, name: name))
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
