import VestraCore
import VestraDiagnostics
import VestraSyntax

// §7.4 and §12.7: what a function type may be, and where a suspending
// `nonescaping` function value may be, once the rows in them are known.
extension TypeChecker {
    /// Whether a row suspends: surely, or only for some instantiations.
    private enum Suspends: Int, Comparable {
        case no, maybe, yes
        static func < (a: Suspends, b: Suspends) -> Bool { a.rawValue < b.rawValue }
    }

    /// Whether `type` is itself a `nonescaping` function value that suspends.
    private func keptDirectly(_ type: TypeID) -> Suspends {
        guard case .function(_, _, true, _, _, let row, _, _) = types[type] else { return .no }
        if row.contains(where: { isSuspend($0.cap) }) { return .yes }
        return row.contains(where: { isAbstractMember($0.cap) }) ? .maybe : .no
    }

    /// Whether a field, element or payload of `type`, at any depth, is one.
    private func keptWithin(_ type: TypeID, _ seen: Set<TypeID> = []) -> Suspends {
        if seen.contains(type) || seen.count > 32 { return .no }
        // What a closure captures it borrows where it is.
        if case .closure = types[type] { return .no }
        let next = seen.union([type])
        return rules.directHeldTypes(of: type).reduce(.no) { max($0, keptDirectly($1), keptWithin($1, next)) }
    }

    private func keptAnywhereWithin(_ type: TypeID) -> Suspends {
        let keeps = canKeepFacts()
        if keeps, let known = facts.keptWithin[type].flatMap(Suspends.init(rawValue:)) { return known }
        let found = keptWithin(type)
        if keeps { facts.keptWithin[type] = found.rawValue }
        return found
    }

    /// An expression whose value holds one, or a call that gives one back (§7.4).
    func requireKeptInPlace(_ type: TypeID, isCall: Bool, at span: SourceSpan) {
        let found = max(keptAnywhereWithin(type), isCall ? keptDirectly(type) : .no)
        switch found {
        case .no: break
        case .yes: reportKept(at: span)
        // Judged at each call that fills the row in, as an `asm` block is.
        case .maybe: if let node = currentNode { conditionalHolds[node] = span }
        }
    }

    /// §12.7: what a place holds is what its caller counts the need of, so a
    /// place holding one is never assigned again or lent with `&`.
    func requireNotReplaced(_ type: TypeID, at span: SourceSpan) {
        switch keptDirectly(type) {
        case .no: break
        case .yes: reportReplaced(at: span)
        case .maybe: if let node = currentNode { conditionalHolds[node] = span }
        }
    }

    private func reportReplaced(at span: SourceSpan) {
        guard reportedKept.insert(span).inserted else { return }
        diagnostics.error(
            .typeMismatch,
            "a suspending `nonescaping` function value is not replaced: it is never assigned again or passed `inout`, since its stack need would be lost (§7.4)",
            at: span)
    }

    private func reportKept(at span: SourceSpan) {
        guard reportedKept.insert(span).inserted else { return }
        diagnostics.error(
            .typeMismatch,
            "a suspending `nonescaping` function value is held only by a parameter or a local, since its stack need would be lost (§7.4)",
            at: span)
    }

    /// The same of what the declarations say.
    func checkSuspendingHolders() {
        defer { checkDeclaredRows() }
        for symbol in symbols.symbols {
            switch symbol {
            case .struct(let s):
                for field in s.fields where max(keptDirectly(field.type), keptWithin(field.type)) == .yes { reportKept(at: field.span) }
            case .enum(let e):
                for c in e.cases where c.payloads.contains(where: { max(keptDirectly($0.type), keptWithin($0.type)) == .yes }) {
                    reportKept(at: c.span)
                }
            case .func(let f) where !f.isBuiltin:
                if f.params.contains(where: { $0.mode == .inout && keptDirectly($0.type) == .yes }) { reportReplaced(at: f.span) }
                if f.params.contains(where: { keptWithin($0.type) == .yes })
                    || max(keptDirectly(f.returnType), keptWithin(f.returnType)) == .yes {
                    reportKept(at: f.span)
                }
            default:
                break
            }
        }
    }

    /// What a declaration names with its rows written out.
    private func checkDeclaredRows() {
        for symbol in symbols.symbols {
            switch symbol {
            case .struct(let s): for field in s.fields { requireWellFormedRows(field.type, at: field.span) }
            case .func(let f) where !f.isBuiltin:
                for type in f.params.map(\.type) + [f.returnType] { requireWellFormedRows(type, at: f.span) }
            default: break
            }
        }
    }

    /// An `fn` that suspends has a budget, and a suspending function type takes no
    /// suspending `nonescaping` function, also where a row was filled in (§12.7).
    func requireWellFormedRows(_ type: TypeID, at span: SourceSpan) {
        let keeps = canKeepFacts()
        if keeps && facts.soundRows.contains(type) { return }
        let before = rowProblems
        checkRows(type, at: span, [])
        if keeps && rowProblems == before { facts.soundRows.insert(type) }
    }

    private func checkRows(_ type: TypeID, at span: SourceSpan, _ seen: Set<TypeID>) {
        if seen.contains(type) || seen.count > 32 { return }
        let next = seen.union([type])
        guard case .function(let traits, _, _, _, let params, let row, _, let result) = types[type] else {
            if case .closure = types[type] { return }
            for held in rules.directHeldTypes(of: type) { checkRows(held, at: span, next) }
            return
        }
        if row.contains(where: { isSuspend($0.cap) }) {
            if traits.contains(.pointer) && traits.budget == nil && !traits.contains(.named) {
                rowProblems += 1
                if reportedKept.insert(span).inserted {
                    diagnostics.error(.stackBudget, "this fills `Suspend` into an `fn` type that states no `@stack(max: N)` (§12.7)", at: span)
                }
            }
            if params.contains(where: { keptDirectly($0.type) == .yes }) {
                rowProblems += 1
                if reportedKept.insert(span).inserted { diagnostics.error(.typeMismatch, "a suspending function type may not take a suspending `nonescaping` function (§12.7)", at: span) }
            }
        }
        for p in params { checkRows(p.type, at: span, next) }
        checkRows(result, at: span, next)
    }
}
