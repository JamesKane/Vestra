import Testing
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
@testable import VestraDriver

/// `@visibility(.default)` can be written (SPEC §12.3), and `check` refuses a
/// `static` whose initializer `build` could not write (§4.3). What a `pie` image
/// keeps visible is `RunTests/pie`.
@Suite("Visibility and static initializers")
struct VisibilityAndStaticTests {
    private func errors(_ program: String) -> [String] {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let file = sources.addFile(path: "test.vst", content: "module t\n" + program + "\nfunc main() {}\n")
        let ast = Parser.parse(file: sources.file(for: file), diagnostics: diagnostics)
        if !diagnostics.hasErrors {
            let typed = checkProgram(libFiles: [], sourceFiles: [ast], diagnostics: diagnostics)
            if !diagnostics.hasErrors { _ = ComptimeEvaluator(program: typed, diagnostics: diagnostics).runAll() }
        }
        return diagnostics.diagnostics.filter { $0.severity == .error }.map { "\($0.tag.rawValue): \($0.message)" }
    }

    @Test("every visibility is written", arguments: ["default", "hidden", "protected"])
    func visibility(_ name: String) {
        let found = errors("@visibility(.\(name)) @symbol(\"f\") func f() {}")
        #expect(found.isEmpty, "\(found)")
    }

    @Test("`default` is still no case name")
    func keyword() {
        let found = errors("enum E { case a }\nfunc f() -> E { .default }")
        #expect(found.contains { $0.contains("`default` is a keyword") }, "\(found)")
    }

    @Test("a function in a `static`")
    func functionInStatic() {
        let found = errors("func g() {}\nstruct Ops { let run: fn() -> Unit }\nstatic ops: Ops = Ops(run: g)")
        #expect(found.contains { $0.contains("cannot resolve `g`") }, "\(found)")
    }
}
