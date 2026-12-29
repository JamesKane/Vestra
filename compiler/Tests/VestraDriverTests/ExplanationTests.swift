import Foundation
import Testing
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
import VestraVIL

@Suite("Explanations of diagnostic codes")
struct ExplanationTests {
    private func found(_ source: String) -> [Diagnostic] {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let fileID = sources.addFile(path: "test.vst", content: "module m\n" + source + "\n")
        let ast = Parser.parse(file: sources.file(for: fileID), diagnostics: diagnostics)
        if !diagnostics.hasErrors {
            let typed = checkProgram(libFiles: [], sourceFiles: [ast], diagnostics: diagnostics)
            if !diagnostics.hasErrors { _ = ComptimeEvaluator(program: typed, diagnostics: diagnostics).runAll() }
            if !diagnostics.hasErrors {
                let functions = VILBuilder(program: typed, diagnostics: diagnostics).buildAll()
                VILVerifier(program: typed, diagnostics: diagnostics).verifyAll(functions)
            }
            diagnostics.flushDeferred()
        }
        return diagnostics.diagnostics
    }

    static let shown = DiagnosticTag.allCases.filter { $0.explanation.wrong != nil }

    @Test("The wrong program gets its code and no other; the right one gets nothing", arguments: shown)
    func examples(_ tag: DiagnosticTag) throws {
        let e = tag.explanation
        let wrong = found(try #require(e.wrong))
        #expect(!wrong.isEmpty && wrong.allSatisfy { $0.tag == tag }, "\(wrong.map { "\($0.tag.rawValue): \($0.message)" })")
        let right = found(try #require(e.right))
        #expect(right.isEmpty, "\(right.map { "\($0.tag.rawValue): \($0.message)" })")
    }

    @Test("docs/diagnostics.md is what the compiler now says")
    func pageIsCurrent() throws {
        var root = URL(fileURLWithPath: #filePath)
        for _ in 0..<4 { root.deleteLastPathComponent() }
        let page = try String(contentsOf: root.appendingPathComponent("docs/diagnostics.md"), encoding: .utf8)
        #expect(page == DiagnosticTag.explanationsPage, "run `vestrac explain --markdown > docs/diagnostics.md`")
    }
}
