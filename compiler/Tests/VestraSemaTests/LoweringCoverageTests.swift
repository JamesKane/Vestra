import Foundation
import Testing
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax

/// No name, member or call of an accepted program is left without an entry.
@Suite("Coverage of the tables code generation reads")
struct LoweringCoverageTests {
    private var root: URL {
        URL(fileURLWithPath: #filePath)
            .deletingLastPathComponent().deletingLastPathComponent()
            .deletingLastPathComponent().deletingLastPathComponent()
            .appendingPathComponent("conformance")
    }

    @Test("every accepted conformance program has an entry for each")
    func coverage() throws {
        let rows = try String(contentsOf: root.appendingPathComponent("expect.tsv"), encoding: .utf8)
            .split(separator: "\n").dropFirst().map { $0.split(separator: "\t", omittingEmptySubsequences: false) }
        var missing: [String] = []
        var checked = 0
        for row in rows where row[2] == "accept" {
            let file = String(row[1])
            let libraries = file.hasPrefix("effects/") ? ["effects/lib/fx.vst"] : ["model/model.vst", "model/wire.vst"]
            let sources = SourceManager()
            let diagnostics = DiagnosticEngine()
            let parsed = try (libraries + [file]).map { path in
                let id = try sources.loadFile(at: root.appendingPathComponent(path).path)
                return Parser.parse(file: sources.file(for: id), diagnostics: diagnostics)
            }
            let program = TypeChecker(diagnostics: diagnostics)
                .check(libFiles: Array(parsed.dropLast()), sourceFiles: [parsed.last!])
            guard !diagnostics.hasErrors else { continue }
            checked += 1
            let tables = program.lowering
            for ast in parsed {
                let types = program.exprTypes[ast.fileID] ?? [:]
                for (index, node) in ast.arena.exprs.enumerated() {
                    let id = ExprID(UInt32(index))
                    guard let type = types[id], type != program.types.errorType else { continue }
                    var found = true
                    switch node.kind {
                    case .ident:
                        found = tables.names[ast.fileID]?[id] != nil
                    case .member, .optionalMember, .implicitMember:
                        found = tables.members[ast.fileID]?[id] != nil || tables.names[ast.fileID]?[id] != nil
                    case .call(let callee, _):
                        if case .ident("panic") = ast.arena[callee].kind { continue }
                        found = tables.calls[ast.fileID]?[callee] != nil
                    default:
                        continue
                    }
                    if !found {
                        let text = String(decoding: sources.file(for: ast.fileID).bytes[Int(node.span.start)..<Int(node.span.end)], as: UTF8.self)
                        missing.append("\(row[1]): \(text.prefix(60))")
                    }
                }
            }
        }
        #expect(checked > 30)
        #expect(missing.isEmpty, "\(Set(missing).count) missing:\n\(Set(missing).sorted().prefix(80).joined(separator: "\n"))")
    }
}
