import VestraCore
import VestraDiagnostics
import VestraSyntax

// §12.3: a `@nofp` function uses no floating-point register.
extension TypeChecker {
    /// Whether a value of `type` holds a float anywhere.
    func holdsFloat(_ type: TypeID) -> Bool {
        let keeps = canKeepFacts()
        if keeps, let known = facts.holdsFloat[type] { return known }
        let found = holdsFloat(type, seen: [])
        if keeps { facts.holdsFloat[type] = found }
        return found
    }

    private func holdsFloat(_ type: TypeID, seen: Set<TypeID>) -> Bool {
        if seen.contains(type) { return false }
        let next = seen.union([type])
        switch types[type] {
        case .primitive(let p):
            return p == .float32 || p == .float64
        case .floatLiteral:
            return true
        default:
            return rules.directHeldTypes(of: type).contains { holdsFloat($0, seen: next) }
        }
    }

    func requireNoFloat(_ type: TypeID, at span: SourceSpan) {
        guard isInNoFloatFunction, !reportedFloat, holdsFloat(type) else { return }
        reportedFloat = true
        diagnostics.error(.typeMismatch, "a `@nofp` function may not use `\(types.format(type, symbols: symbols))` (§12.3)", at: span)
    }

    /// Lanes are operated on in vector registers.
    func requireNoLanes(at span: SourceSpan) {
        guard isInNoFloatFunction, !reportedFloat else { return }
        reportedFloat = true
        diagnostics.error(.typeMismatch, "a `@nofp` function may not use lane-wise operations (§12.3)", at: span)
    }

    /// It calls only `@nofp` functions, directly or through a function type or
    /// requirement so marked.
    func requireNoFloatCallee(_ calleeExpr: ExprID, type: TypeID, at span: SourceSpan) {
        // Where the whole build is `@nofp`, every function it calls is.
        guard isInNoFloatFunction && !build.noFloat else { return }
        let marked: Bool
        if standardCallees[currentFile]?[calleeExpr] != nil,
           case .function(let traits, _, _, _, _, _, _, _) = types[type] {
            marked = traits.contains(.nofp)
        } else if let symbol = calleeFuncSymbol[calleeExpr], case .func(let f) = symbols[symbol] {
            // A switch of fibers saves the floating-point registers, and
            // `resume` runs a body that may use them (§12.7).
            let switches = f.isBuiltin && (f.name == "pause" || f.name == "resume")
                && f.ownerType.map { symbols.name(of: $0) } == "Fiber"
            marked = (f.isBuiltin && !switches) || f.attributes.contains { $0.name == "nofp" }
        } else if case .ident(let name) = currentAST.arena[calleeExpr].kind, lookupLocal(name) != nil,
                  case .function(let traits, _, _, _, _, _, _, _) = types[type] {
            marked = traits.contains(.nofp)
        } else {
            return
        }
        if !marked {
            diagnostics.error(.typeMismatch, "a `@nofp` function calls only `@nofp` functions (§12.3)", at: span)
        }
    }
}
