import VestraCore
import VestraDiagnostics
import VestraSyntax

// Rules of declarations that need every declaration resolved first.
extension TypeChecker {
    func checkDeclarationRules(in ast: SourceFileAST) {
        currentFile = ast.fileID
        currentModule = fileModules[ast.fileID]!
        currentAST = ast
        for declID in ast.declarations {
            switch ast.arena[declID].kind {
            case .struct(let s):
                var members: [(String, SourceSpan)] = []
                for member in s.members {
                    switch member {
                    case .field(let f): members.append((f.name, f.span))
                    case .decl(let id): if let named = memberName(id) { members.append(named) }
                    case .deinit: break
                    }
                }
                checkUnique(members, "member", of: s.name)
                if let sym = declSymbols[ast.fileID]?[declID] { checkFinite(sym, s.name, at: s.span) }
            case .enum(let e):
                checkEnum(e, symbol: declSymbols[ast.fileID]?[declID])
            default:
                break
            }
        }
    }

    /// §5.5: what has a `deinit` holds nothing `linear`. `self` is only read there.
    func checkDeinitBody(_ body: Block, owner: String, at span: SourceSpan) {
        if let selfType = currentSelfType,
           !rules.conforms(selfType, to: symbols.discardableProtoSym, typeParamBounds: typeParamBounds) {
            diagnostics.error(.linearNotConsumed, "`\(owner)` holds a `linear` value, so it may not declare a `deinit` (§5.5)", at: span)
        }
        let savedMode = currentReceiverMode
        currentReceiverMode = .read
        checkBlockInFreshScope(body, expected: types.unitType)
        currentReceiverMode = savedMode
    }

    /// The name of a member, unless `@when` chooses among declarations of it.
    private func memberName(_ id: DeclID) -> (String, SourceSpan)? {
        switch currentAST.arena[id].kind {
        case .function(let f) where !f.attributes.contains { $0.name == "when" }: return (f.name, f.span)
        case .const(let c) where !c.attributes.contains { $0.name == "when" }: return (c.name, c.span)
        default: return nil
        }
    }

    private func checkUnique(_ names: [(String, SourceSpan)], _ what: String, of type: String) {
        var seen: Set<String> = []
        for (name, span) in names where !seen.insert(name).inserted {
            diagnostics.error(.typeMismatch, "`\(type)` has two \(what)s named `\(name)`: there is no overloading", at: span)
        }
    }

    private func checkEnum(_ e: EnumDecl, symbol: SymbolID?) {
        var cases: [(String, SourceSpan)] = [], others: [(String, SourceSpan)] = []
        for member in e.members {
            switch member {
            case .case(let c): cases.append((c.name, c.span))
            case .decl(let id): if let named = memberName(id) { others.append(named) }
            case .deinit: break
            }
        }
        checkUnique(cases, "case", of: e.name)
        checkUnique(others, "member", of: e.name)
        guard let symbol, case .enum(let sym) = symbols[symbol] else { return }
        checkFinite(symbol, e.name, at: e.span)
        guard let raw = sym.rawType else {
            for c in sym.cases where c.rawValue != nil {
                diagnostics.error(.typeMismatch, "`\(c.name)` has a raw value, but `\(e.name)` states no raw type", at: c.span)
            }
            return
        }
        guard case .primitive(let p) = types[raw], types.isInteger(raw) else {
            diagnostics.error(.typeMismatch, "the raw type of an enum is an integer type", at: e.span)
            return
        }
        let name = p.rawValue
        let width = name.hasSuffix("8") ? 8 : name.hasSuffix("16") ? 16 : name.hasSuffix("32") ? 32 : 64
        let isSigned = !name.hasPrefix("UInt")
        var next: Int64 = 0
        var used: Set<Int64> = []
        for c in sym.cases {
            if !c.payloads.isEmpty {
                diagnostics.error(.typeMismatch, "a case of an enum with a raw type carries no payload", at: c.span)
            }
            var value = next
            switch c.rawValue {
            case .int(let v): value = v
            case .uint(let v): value = Int64(truncatingIfNeeded: v)
            default: break
            }
            let low: Int64 = isSigned ? (width == 64 ? .min : -(1 << (width - 1))) : 0
            let high: Int64 = isSigned ? (width == 64 ? .max : (1 << (width - 1)) - 1) : (width == 64 ? .max : (1 << width) - 1)
            if value < low || value > high {
                diagnostics.error(.typeMismatch, "the raw value of `\(c.name)` does not fit `\(name)`", at: c.span)
            }
            if !used.insert(value).inserted {
                diagnostics.error(.typeMismatch, "two cases of `\(e.name)` have the raw value \(value)", at: c.span)
            }
            next = value &+ 1
        }
    }

    /// A type that holds itself by value has no size.
    private func checkFinite(_ symbol: SymbolID, _ name: String, at span: SourceSpan) {
        var pending = rules.directHeldTypes(of: nominalSelfType(symID: symbol, genericParams: genericParams(of: symbol)))
        var seen: Set<TypeID> = []
        while let type = pending.popLast(), seen.count < 500 {
            guard seen.insert(type).inserted else { continue }
            if case .nominal(symbol, _) = types[type] {
                diagnostics.error(.typeMismatch, "`\(name)` holds itself by value, so it has no size: hold it behind a `Box` or a pointer", at: span)
                return
            }
            pending += rules.directHeldTypes(of: type)
        }
    }

    private func genericParams(of symbol: SymbolID) -> [GenericParamInfo] {
        switch symbols[symbol] {
        case .struct(let s): return s.genericParams
        case .enum(let e): return e.genericParams
        default: return []
        }
    }
}
