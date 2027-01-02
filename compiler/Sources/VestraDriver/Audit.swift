import VestraCore
import VestraSema
import VestraSyntax

/// What `vestrac audit` can report (SPEC §12, docs/02 §2.1).
public enum AuditReport: String, CaseIterable, Sendable {
    case unsafe
    case capabilities
    case asm
    case linkage
    /// Reported only where asked for: it needs the code of the whole program.
    case stack

    /// What `audit` reports when nothing is named.
    static var unnamed: [AuditReport] { [.unsafe, .capabilities, .asm, .linkage] }
}

/// A read-only walk over a program that has passed the check. It reads the syntax
/// as parsed, so without a `--target` what `cfg` leaves out of this build is listed too.
struct Audit {
    let asts: [SourceFileAST]
    let sources: SourceManager
    let typed: TypedProgram
    /// When auditing for an explicit `--target`, leave out what `@when`, `comptime if`
    /// and `comptime match` leave out of it.
    var targetOnly: Bool = false
    /// What to call a file, if not by its path.
    var names: [FileID: String] = [:]

    private func isPruned(_ span: SourceSpan) -> Bool {
        guard targetOnly else { return false }
        return ((typed.prunedDecls[span.fileID] ?? []) + (typed.untakenBranches[span.fileID] ?? [])).contains { contains($0, span) }
    }

    private static let unsafeMarkers: Set<String> = ["RawMemory", "Mmio", "Asm", "Extern"]
    /// `@inline` changes neither what a symbol is nor where it lives (§12.3).
    private static let linkageAttributes: Set<String> = [
        "section", "symbol", "weak", "visibility", "naked", "panic_handler", "extern",
    ]

    /// One `with` that discharges an unsafe marker.
    private struct Discharge {
        let span: SourceSpan
        let markers: [String]
        let comment: String?
    }

    /// The reports asked for, and what is wrong with them: an unsafe site without
    /// its `// Safety:` comment.
    func render(_ reports: [AuditReport], with others: OtherImages = .init()) -> (text: String, problems: [String]) {
        var out: [String] = []
        var problems: [String] = []
        for report in AuditReport.allCases where reports.contains(report) {
            // `Build` writes it, from the code.
            if report == .stack { continue }
            var lines = lines(of: report, &problems)
            // A package that several images have a copy of is listed once.
            var seen: Set<String> = []
            for other in others.found {
                let found = other.lines.filter { $0.report == report && !seen.contains($0.package) && !isHere($0.package) }.map(\.text)
                if !found.isEmpty { lines += ["(in the image `\(other.image)`)"] + found }
                if report == .unsafe { problems += other.problems.filter { !seen.contains($0.package) && !isHere($0.package) }.map(\.text) }
                seen.formUnion(other.packages.keys)
            }
            out.append("== \(report.rawValue) ==")
            out += lines.isEmpty ? ["(none)"] : lines
        }
        return (out.joined(separator: "\n") + "\n", problems + others.problems)
    }

    func lines(of report: AuditReport, _ problems: inout [String]) -> [String] {
        switch report {
        case .unsafe: return unsafeReport(&problems)
        case .capabilities: return capabilityReport()
        case .asm: return asmReport()
        case .linkage: return linkageReport()
        case .stack: return []
        }
    }

    /// The packages whose sources are walked.
    var packages: Set<String> = []
    private func isHere(_ package: String) -> Bool { packages.contains(package) }

    // MARK: - Source text

    private func text(_ span: SourceSpan) -> String {
        let file = sources.file(for: span.fileID)
        return String(decoding: file.bytes[Int(span.start)..<Int(span.end)], as: UTF8.self)
    }

    private func place(_ span: SourceSpan) -> String {
        let file = sources.file(for: span.fileID)
        return "\(names[span.fileID] ?? file.path):\(file.lineColumn(for: span.start).line)"
    }

    /// The comment that starts at the line holding `first`, above `span`, with
    /// the comment lines that continue it.
    private func comment(_ first: String, above span: SourceSpan) -> String {
        let file = sources.file(for: span.fileID)
        var line = file.lineColumn(for: span.start).line
        while line > 0 && !file.lineText(line: line).contains(first) { line -= 1 }
        if line == 0 { return first }
        var parts = [first]
        var next = line + 1
        while case let text = file.lineText(line: next).drop(while: { $0 == " " || $0 == "\t" }), text.hasPrefix("//") {
            parts.append(String(text.drop(while: { $0 == "/" || $0 == " " })))
            next += 1
        }
        return parts.joined(separator: " ")
    }

    /// The `// Safety:` comment among the comment and attribute lines right above `span`.
    private func commentAbove(_ span: SourceSpan) -> String? {
        let file = sources.file(for: span.fileID)
        var line = file.lineColumn(for: span.start).line - 1
        while line > 0 {
            let text = file.lineText(line: line).drop(while: { $0 == " " || $0 == "\t" })
            guard text.hasPrefix("//") || text.hasPrefix("@") else { return nil }
            let body = text.drop(while: { $0 == "/" || $0 == " " })
            if body.hasPrefix("Safety:") { return comment(String(body), above: span) }
            line -= 1
        }
        return nil
    }

    // MARK: - Names

    private func contains(_ outer: SourceSpan, _ inner: SourceSpan) -> Bool {
        outer.fileID == inner.fileID && outer.start <= inner.start && inner.end <= outer.end
    }

    /// The type a declaration belongs to, as written.
    private func owner(of span: SourceSpan, in ast: SourceFileAST) -> String? {
        var best: (name: String, size: UInt32)? = nil
        for decl in ast.arena.decls where decl.span != span && contains(decl.span, span) {
            let name: String
            switch decl.kind {
            case .struct(let s): name = s.name
            case .enum(let e): name = e.name
            case .protocol(let p): name = p.name
            case .extension(let x): name = text(ast.arena[x.targetType].span)
            default: continue
            }
            let size = decl.span.end - decl.span.start
            if best.map({ size < $0.size }) ?? true { best = (name, size) }
        }
        return best?.name
    }

    private func functionName(_ function: FuncDecl, at span: SourceSpan, in ast: SourceFileAST) -> String {
        owner(of: span, in: ast).map { "\($0).\(function.name)" } ?? function.name
    }

    /// The innermost function around `span`.
    private func function(around span: SourceSpan, in ast: SourceFileAST) -> String {
        var best: (FuncDecl, SourceSpan)? = nil
        for decl in ast.arena.decls where contains(decl.span, span) {
            guard case .function(let f) = decl.kind else { continue }
            if best.map({ decl.span.end - decl.span.start < $0.1.end - $0.1.start }) ?? true { best = (f, decl.span) }
        }
        if let best { return functionName(best.0, at: best.1, in: ast) }
        return destructor(around: span, in: ast) ?? "(module level)"
    }

    /// A `deinit` is a member of its type, not a declaration of its own.
    private func destructor(around span: SourceSpan, in ast: SourceFileAST) -> String? {
        for decl in ast.arena.decls where contains(decl.span, span) {
            switch decl.kind {
            case .struct(let s):
                for case .deinit(_, _, _, let body) in s.members where contains(body, span) { return "\(s.name).deinit" }
            case .enum(let e):
                for case .deinit(_, _, _, let body) in e.members where contains(body, span) { return "\(e.name).deinit" }
            default:
                continue
            }
        }
        return nil
    }

    // MARK: - `--unsafe`

    private func discharges(in ast: SourceFileAST) -> [Discharge] {
        var found: [Discharge] = []
        var seen: Set<SourceSpan> = []
        for stmt in ast.arena.stmts {
            guard case .with(let bindings, _, let safety) = stmt.kind, !isPruned(stmt.span) else { continue }
            let markers: [String] = bindings.compactMap { binding in
                guard binding.value == nil else { return nil }
                // What the checker resolved, which sees through an alias.
                let name = typed.boundCapabilities[binding.span].map { typed.types.format($0, symbols: typed.symbols) }
                    ?? text(ast.arena[binding.capability].span)
                let last = String(name.split(separator: ".").last ?? "")
                return Self.unsafeMarkers.contains(last) ? last : nil
            }
            if !markers.isEmpty && seen.insert(stmt.span).inserted {
                found.append(Discharge(span: stmt.span, markers: markers, comment: safety.map { comment($0, above: stmt.span) }))
            }
        }
        return found.sorted { $0.span.start < $1.span.start }
    }

    private func unsafeReport(_ problems: inout [String]) -> [String] {
        var lines: [String] = []
        for ast in asts {
            var sites: [(UInt32, [String])] = []
            for site in discharges(in: ast) {
                if site.comment == nil {
                    problems.append("\(place(site.span)): a `with` of an unsafe capability has no `// Safety:` comment (§12.1)")
                }
                sites.append((site.span.start, [
                    "\(place(site.span)): with \(site.markers.joined(separator: ", ")) in \(function(around: site.span, in: ast))",
                    "    \(site.comment ?? "(no Safety comment)")",
                ]))
            }
            for decl in ast.arena.decls {
                guard case .extension(let x) = decl.kind, !isPruned(decl.span), x.attributes.contains(where: { $0.name == "asserted" }) else { continue }
                if x.safetyComment == nil {
                    problems.append("\(place(x.span)): an `@asserted` conformance has no `// Safety:` comment (§7.3)")
                }
                let markers = x.conformances.map { text(ast.arena[$0].span) }.joined(separator: ", ")
                sites.append((x.span.start, [
                    "\(place(x.span)): @asserted \(text(ast.arena[x.targetType].span)): \(markers)",
                    "    \(x.safetyComment.map { comment($0, above: x.span) } ?? "(no Safety comment)")",
                ]))
            }
            lines += sites.sorted { $0.0 < $1.0 }.flatMap { $0.1 }
        }
        lines += unmarkedWrappers()
        return lines
    }

    /// Types that wrap unsafe code and are neither `Sendable` nor `@threadbound`:
    /// §12.7 asks their authors whether one should be. A method, a `deinit`
    /// included, or a function of the type's module whose result holds it, wraps.
    private func unmarkedWrappers() -> [String] {
        var sites: [SourceSpan] = []
        for ast in asts {
            sites += discharges(in: ast).filter { $0.markers != ["Mmio"] }.map(\.span)
            for stmt in ast.arena.stmts {
                if case .asm = stmt.kind, !isPruned(stmt.span) { sites.append(stmt.span) }
            }
        }
        func wraps(_ span: SourceSpan) -> Bool { sites.contains { contains(span, $0) } }
        /// The structs and enums that a value of `type` holds, itself among them.
        func held(_ type: TypeID, _ seen: inout Set<TypeID>) -> [SymbolID] {
            guard seen.insert(type).inserted, seen.count < 64 else { return [] }
            var found: [SymbolID] = []
            if case .nominal(let symbol, _) = typed.types[type] { found.append(symbol) }
            for part in typed.rules.directHeldTypes(of: type) { found += held(part, &seen) }
            return found
        }
        var owners: Set<SymbolID> = []
        for symbol in typed.symbols.symbols {
            guard case .func(let f) = symbol, wraps(f.span) else { continue }
            if let owner = f.ownerType { owners.insert(owner) }
            var seen: Set<TypeID> = []
            for made in held(f.returnType, &seen) {
                switch typed.symbols[made] {
                case .struct(let s) where s.declModuleID == f.declModuleID: owners.insert(made)
                case .enum(let e) where e.declModuleID == f.declModuleID: owners.insert(made)
                default: break
                }
            }
        }
        // A `deinit` is no symbol of its own.
        for ast in asts {
            for (decl, symbol) in typed.declSymbols[ast.fileID] ?? [:] {
                let deinits: [SourceSpan]
                switch ast.arena[decl].kind {
                case .struct(let s): deinits = s.members.compactMap { if case .deinit(_, _, _, let span) = $0 { return span }; return nil }
                case .enum(let e): deinits = e.members.compactMap { if case .deinit(_, _, _, let span) = $0 { return span }; return nil }
                default: continue
                }
                if deinits.contains(where: wraps) { owners.insert(symbol) }
            }
        }
        var found: [(String, SourceSpan)] = []
        for owner in owners {
            let span: SourceSpan
            switch typed.symbols[owner] {
            case .struct(let s):
                if s.isAssertedSendable { continue }
                span = s.span
            case .enum(let e):
                if e.isAssertedSendable { continue }
                span = e.span
            default:
                continue
            }
            let type = typed.types.intern(.nominal(owner, []))
            if typed.rules.isSendable(type) || typed.rules.isThreadbound(type) { continue }
            found.append((typed.symbols.name(of: owner), span))
        }
        return found.sorted { place($0.1) < place($1.1) }.map {
            "\(place($0.1)): \($0.0) wraps unsafe code, is not `Sendable` and is not `@threadbound`"
        }
    }

    // MARK: - `--capabilities`

    private func capabilityReport() -> [String] {
        var lines: [String] = []
        for ast in asts {
            var found: [(UInt32, String)] = []
            for decl in ast.arena.decls {
                if isPruned(decl.span) { continue }
                switch decl.kind {
                case .function(let f):
                    let row = zip(f.effects.capabilities, f.effects.inoutCapabilities).map { type, isInout in
                        (isInout ? "inout " : "") + text(ast.arena[type].span)
                    }
                    var line = "\(place(decl.span)): \(functionName(f, at: decl.span, in: ast)) using (\(row.joined(separator: ", ")))"
                    for attribute in f.attributes where attribute.name == "without" { line += " \(text(attribute.span))" }
                    found.append((decl.span.start, line))
                case .struct(let s) where s.modifiers.contains(.capability):
                    found.append((decl.span.start, "\(place(decl.span)): capability struct \(s.name)"))
                default:
                    continue
                }
            }
            lines += found.sorted { $0.0 < $1.0 }.map(\.1)
        }
        return lines
    }

    // MARK: - `--asm`

    private func asmReport() -> [String] {
        var lines: [String] = []
        for ast in asts {
            var moduleLevel: [SourceSpan: SourceSpan] = [:]
            for decl in ast.arena.decls {
                if case .moduleAsm(let stmt) = decl.kind { moduleLevel[ast.arena[stmt].span] = decl.span }
            }
            var seen: Set<SourceSpan> = []
            let blocks = ast.arena.stmts.filter { stmt in
                if case .asm = stmt.kind, !isPruned(stmt.span) { return seen.insert(stmt.span).inserted }
                return false
            }
            for stmt in blocks.sorted(by: { $0.span.start < $1.span.start }) {
                let isModule = moduleLevel[stmt.span] != nil
                lines.append("\(place(stmt.span)): \(isModule ? "module-level asm" : "asm in \(function(around: stmt.span, in: ast))")")
                if isModule { lines.append("    \(commentAbove(stmt.span) ?? "(no Safety comment)")") }
                // The block as written: template, operands, clobbers and options.
                lines += text(stmt.span).split(separator: "\n", omittingEmptySubsequences: false).map { "  | \($0)" }
            }
        }
        return lines
    }

    // MARK: - `--linkage`

    private func linkageReport() -> [String] {
        var lines: [String] = []
        for ast in asts {
            var declared: [SourceSpan: String] = [:]
            for decl in ast.arena.decls {
                if isPruned(decl.span) { continue }
                let name: String
                switch decl.kind {
                case .function(let f): name = functionName(f, at: decl.span, in: ast)
                case .static(let s): name = owner(of: decl.span, in: ast).map { "\($0).\(s.name)" } ?? s.name
                case .struct(let s): name = s.name
                case .enum(let e): name = e.name
                case .const(let c): name = c.name
                default: continue
                }
                for attribute in decl.kind.attributes { declared[attribute.span] = name }
            }
            var seen: Set<SourceSpan> = []
            for attribute in ast.allAttributes.sorted(by: { $0.span.start < $1.span.start })
            where Self.linkageAttributes.contains(attribute.name) && !isPruned(attribute.span) && seen.insert(attribute.span).inserted {
                let target = declared[attribute.span].map { " on \($0)" } ?? ""
                lines.append("\(place(attribute.span)): \(text(attribute.span))\(target)")
            }
        }
        return lines
    }
}
