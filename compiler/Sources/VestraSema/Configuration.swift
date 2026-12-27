import Foundation
import VestraCore
import VestraDiagnostics
import VestraSyntax

// §10: `cfg`, the guards of `@when`, and `embedBytes`, which reads a build input.
extension TypeChecker {
    /// The value of a guard under the configuration being built, if it has one.
    func evalGate(_ expr: ExprID) -> Bool? {
        switch currentAST.arena[expr].kind {
        case .unary(.logicalNot, let inner):
            return evalGate(inner).map { !$0 }
        case .binary(.logicalAnd, let lhs, let rhs):
            guard let l = evalGate(lhs), let r = evalGate(rhs) else { return nil }
            return l && r
        case .binary(.logicalOr, let lhs, let rhs):
            guard let l = evalGate(lhs), let r = evalGate(rhs) else { return nil }
            return l || r
        case .binary(let op, let lhs, let rhs) where (op == .eq || op == .neq) && evalGate(lhs) != nil && evalGate(rhs) != nil:
            return (evalGate(lhs) == evalGate(rhs)) == (op == .eq)
        case .binary(let op, let lhs, let rhs) where op == .eq || op == .neq:
            if let same = sameConfiguration(lhs, rhs) ?? sameConfiguration(rhs, lhs) { return op == .eq ? same : !same }
            fallthrough
        case .call:
            if let (member, key) = cfgCall(expr), member == "has" { return build.features(in: currentFile).contains(key) }
            fallthrough
        default:
            if case .bool(let value) = evalConstExpr(expr) { return value }
            return nil
        }
    }

    /// Whether `cfg.field` or `cfg.option("key")` is what `other` names.
    private func sameConfiguration(_ field: ExprID, _ other: ExprID) -> Bool? {
        if let (member, key) = cfgCall(field), member == "option" {
            switch currentAST.arena[other].kind {
            case .nilLiteral: return build.option(key, in: currentFile) == nil
            case .stringLiteral(let raw): return build.option(key, in: currentFile) == unquoted(raw)
            default: return nil
            }
        }
        guard case .member(let base, let name) = currentAST.arena[field].kind,
              case .ident("cfg") = currentAST.arena[base].kind,
              case .implicitMember(let wanted) = currentAST.arena[other].kind else { return nil }
        switch name {
        case "arch": return target.archName == wanted
        case "os": return target.osName == wanted
        case "endian": return target.endianness.rawValue == wanted
        case "profile": return build.profile == wanted
        default: return nil
        }
    }

    private func cfgCall(_ expr: ExprID) -> (member: String, key: String)? {
        guard case .call(let callee, let args) = currentAST.arena[expr].kind, args.count == 1,
              case .member(let base, let member) = currentAST.arena[callee].kind,
              case .ident("cfg") = currentAST.arena[base].kind,
              case .stringLiteral(let raw) = currentAST.arena[args[0].expr].kind else { return nil }
        return (member, unquoted(raw))
    }

    func unquoted(_ raw: String) -> String {
        raw.count >= 2 && raw.hasPrefix("\"") && raw.hasSuffix("\"") ? String(raw.dropFirst().dropLast()) : raw
    }

    /// Reads every file that `embedBytes` or `embedSize` names, in inactive branches
    /// too: it is part of the source.
    func readEmbeddedFiles(_ ast: SourceFileAST) {
        let declared = Set(ast.arena.decls.compactMap { node -> String? in
            if case .function(let fn) = node.kind { return fn.name }
            return nil
        })
        for node in ast.arena.exprs {
            guard case .call(let callee, let args) = node.kind,
                  case .ident(let name) = ast.arena[callee].kind, name == "embedBytes" || name == "embedSize", !declared.contains(name) else { continue }
            guard args.count == 1, case .stringLiteral(let raw) = ast.arena[args[0].expr].kind else {
                diagnostics.error(.typeMismatch, "`\(name)` takes the path as a literal (§10)", at: node.span)
                continue
            }
            let path = unquoted(raw)
            let key = "\(ast.fileID.rawValue):\(path)"
            if embedded[key] != nil { continue }
            guard let root = build.root(of: ast.fileID) else {
                diagnostics.error(.ioError, "`\(name)` needs a package root", at: node.span)
                continue
            }
            let base = URL(fileURLWithPath: root).resolvingSymlinksInPath().standardizedFileURL.path
            let file = URL(fileURLWithPath: base).appendingPathComponent(path).resolvingSymlinksInPath().standardizedFileURL
            guard !path.hasPrefix("/"), file.path.hasPrefix(base + "/") else {
                diagnostics.error(.typeMismatch, "`\(path)` is not a path within the package root (§10)", at: node.span)
                continue
            }
            guard let data = try? Data(contentsOf: file) else {
                diagnostics.error(.ioError, "cannot read `\(path)` under the package root", at: node.span)
                continue
            }
            embedded[key] = [UInt8](data)
        }
    }

    /// How many bytes the call embeds, if it is one of the two.
    func embeddedSize(_ args: [CallArg]) -> Int? {
        guard args.count == 1, case .stringLiteral(let raw) = currentAST.arena[args[0].expr].kind else { return nil }
        return embedded["\(currentFile.rawValue):\(unquoted(raw))"]?.count
    }
}
