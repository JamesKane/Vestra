import Testing
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
import VestraVIL
@testable import VestraDriver

/// A conversion through `?.` traps where the plain one does (SPEC §9.1). What
/// such a call gives is `RunTests/chaincalls.vst`.
@Suite("Calls through ?.")
struct ChainedCallTests {
    private func errors(_ program: String) -> [String] {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let file = sources.addFile(path: "test.vst", content: "module t\n" + program + "\nfunc main() {}\n")
        let ast = Parser.parse(file: sources.file(for: file), diagnostics: diagnostics)
        if !diagnostics.hasErrors {
            let typed = checkProgram(libFiles: [], sourceFiles: [ast], diagnostics: diagnostics)
            if !diagnostics.hasErrors {
                let functions = VILBuilder(program: typed, diagnostics: diagnostics).buildAll()
                VILVerifier(program: typed, diagnostics: diagnostics).verifyAll(functions)
            }
        }
        return diagnostics.diagnostics.filter { $0.severity == .error }.map { "\($0.tag.rawValue): \($0.message)" }
    }

    @Test("a narrowing `to` is refused in `@nopanic`")
    func narrowing() {
        let found = errors("@nopanic func f(_ x: UInt?) -> UInt8? { x?.to[UInt8]() }")
        #expect(found.contains { $0.contains("trapping `.to[T]()`") }, "\(found)")
    }

    @Test("a widening `to` is accepted there")
    func widening() {
        let found = errors("@nopanic func f(_ x: UInt8?) -> UInt? { x?.to[UInt]() }")
        #expect(found.isEmpty, "\(found)")
    }
}
