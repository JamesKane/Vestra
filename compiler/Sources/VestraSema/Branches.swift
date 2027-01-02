import VestraCore
import VestraSyntax

/// Code that `cfg` chooses: a gated declaration, or an arm of a `comptime if` or
/// `comptime match` (§10).
public struct CfgBranch: Sendable {
    public enum Term: Sendable {
        case gate(ExprID, expected: Bool)
        /// The arm is taken: the scrutinee matches `patterns` and none of `earlier`.
        case arm(scrutinee: ExprID, patterns: [PatternID]?, earlier: [PatternID])
    }

    public var span: SourceSpan
    /// Its own guard, then those of everything around it.
    public var terms: [Term]

    /// Every branch of a file.
    public static func collect(_ ast: SourceFileAST) -> [CfgBranch] {
        let arena = ast.arena
        var own: [(SourceSpan, [Term])] = []

        func gates(of decl: DeclID) -> [Term] {
            ((arena.gates[decl] ?? []) + arena[decl].kind.attributes.filter { $0.name == "when" })
                .filter { $0.args.count == 1 }.map { .gate($0.args[0].expr, expected: true) }
        }
        // A gated file is a branch of its own, and what is in it nests in it.
        if let span = ast.gatedSpan {
            own.append((span, ast.fileGates.filter { $0.args.count == 1 }.map { .gate($0.args[0].expr, expected: true) }))
        }
        for index in arena.decls.indices {
            let id = DeclID(UInt32(index))
            let terms = gates(of: id)
            if !terms.isEmpty { own.append((arena[id].span, terms)) }
        }

        for imported in ast.imports {
            let terms: [Term] = imported.attributes.filter { $0.name == "when" && $0.args.count == 1 }
                .map { .gate($0.args[0].expr, expected: true) }
            if !terms.isEmpty { own.append((imported.span, terms)) }
        }

        func namesConfiguration(_ expr: ExprID) -> Bool {
            let within = arena[expr].span
            return arena.exprs.contains { node in
                if case .ident("cfg") = node.kind { return within.start <= node.span.start && node.span.end <= within.end }
                return false
            }
        }
        for node in arena.exprs {
            guard case .comptimeExpr(let inner) = node.kind else { continue }
            var next: ExprID? = inner
            var before: [Term] = []
            while let current = next {
                next = nil
                switch arena[current].kind {
                case .if(.expr(let condition), let then, let otherwise):
                    guard namesConfiguration(condition) else {
                        if case .expr(let chained) = otherwise { next = chained }
                        break
                    }
                    own.append((then.span, before + [.gate(condition, expected: true)]))
                    before.append(.gate(condition, expected: false))
                    switch otherwise {
                    case .block(let block): own.append((block.span, before))
                    case .expr(let chained): next = chained
                    case nil: break
                    }
                case .match(_, let scrutinee, let arms):
                    guard namesConfiguration(scrutinee) else { break }
                    var earlier: [PatternID] = []
                    for arm in arms {
                        own.append((arm.span, [.arm(scrutinee: scrutinee, patterns: arm.isDefault ? nil : arm.patterns, earlier: earlier)]))
                        earlier += arm.patterns
                    }
                default:
                    break
                }
            }
        }

        return own.map { span, terms in
            var all = terms
            for (outer, more) in own where outer != span && outer.start <= span.start && span.end <= outer.end { all += more }
            return CfgBranch(span: span, terms: all)
        }
    }

    public func contains(_ other: SourceSpan) -> Bool {
        other.fileID == span.fileID && span.start <= other.start && other.end <= span.end
    }
}

extension TypeChecker {
    /// Whether the branch is taken under the configuration of this checker.
    public func takes(_ branch: CfgBranch, in ast: SourceFileAST) -> Bool {
        currentFile = ast.fileID
        currentModule = symbols.coreModuleID
        currentAST = ast
        return branch.terms.allSatisfy { term in
            switch term {
            case .gate(let expr, let expected):
                return evalGate(expr).map { $0 == expected } ?? true
            case .arm(let scrutinee, let patterns, let earlier):
                guard let value = configurationValue(scrutinee) else { return true }
                if earlier.contains(where: { matches($0, value) }) { return false }
                return patterns.map { $0.contains { matches($0, value) } } ?? true
            }
        }
    }

    /// The arm of a `comptime match` over `cfg` that the configuration takes, if
    /// the patterns up to it are all of the kinds that are compared here.
    func activeArm(of scrutinee: ExprID, _ arms: [MatchArm]) -> Int? {
        guard let value = configurationValue(scrutinee) else { return nil }
        for (index, arm) in arms.enumerated() {
            if arm.guardExpr != nil { return nil }
            if arm.isDefault { return index }
            for pattern in arm.patterns {
                switch currentAST.arena[pattern].kind {
                case .enumCase(_, let parts) where !parts.isEmpty: return nil
                case .wildcard, .enumCase, .stringLiteral, .intLiteral, .boolLiteral, .nilLiteral:
                    if matches(pattern, value) { return index }
                default: return nil
                }
            }
        }
        return nil
    }

    /// The scrutinee of a `comptime match` over `cfg`: a case's name, a string, or `nil`.
    private func configurationValue(_ expr: ExprID) -> String?? {
        if case .call(let callee, let args) = currentAST.arena[expr].kind, args.count == 1,
           case .member(_, "option") = currentAST.arena[callee].kind,
           case .stringLiteral(let raw) = currentAST.arena[args[0].expr].kind {
            return .some(build.option(unquoted(raw), in: currentFile))
        }
        if case .member(let base, let name) = currentAST.arena[expr].kind,
           case .ident("cfg") = currentAST.arena[base].kind {
            switch name {
            case "arch": return .some(target.archName)
            case "os": return .some(target.osName)
            case "endian": return .some(target.endianness.rawValue)
            case "profile": return .some(build.profile(in: currentFile))
            case "pointerBits": return .some(String(target.pointerBits))
            default: return nil
            }
        }
        return evalGate(expr).map { .some(String($0)) }
    }

    private func matches(_ pattern: PatternID, _ value: String?) -> Bool {
        switch currentAST.arena[pattern].kind {
        case .wildcard: return true
        case .enumCase(let name, _): return value == name
        case .stringLiteral(let raw): return value == unquoted(raw)
        case .intLiteral(let raw, _): return value == raw
        case .boolLiteral(let b): return value == String(b)
        case .nilLiteral: return value == nil
        default: return false
        }
    }
}
