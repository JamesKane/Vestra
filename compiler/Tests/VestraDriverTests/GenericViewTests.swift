import Testing
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
import VestraVIL
@testable import VestraDriver

/// §5.4, §5.5: a type parameter that no bound makes `Escapable` may be a view,
/// and so may whatever holds one.
@Suite("Views in generic code")
struct GenericViewTests {
    private static let declarations = """
        module t
        protocol Mk: Discardable { static func make(_ a: [4]Int) -> Self; func at0() -> Int }
        struct Box[T] { let it: T }
        """

    private func errors(_ program: String) -> [String] {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let file = sources.addFile(path: "test.vst", content: Self.declarations + "\n" + program + "\nfunc main() {}\n")
        let ast = Parser.parse(file: sources.file(for: file), diagnostics: diagnostics)
        if !diagnostics.hasErrors {
            let typed = checkProgram(libFiles: [], sourceFiles: [ast], diagnostics: diagnostics)
            if !diagnostics.hasErrors { _ = ComptimeEvaluator(program: typed, diagnostics: diagnostics).runAll() }
            if !diagnostics.hasErrors {
                let functions = VILBuilder(program: typed, diagnostics: diagnostics).buildAll()
                VILVerifier(program: typed, diagnostics: diagnostics).verifyAll(functions)
            }
        }
        return diagnostics.diagnostics.filter { $0.severity == .error }.map { "\($0.tag.rawValue): \($0.message)" }
    }

    @Test("refused", arguments: [
        ("a write seen through an optional result", "func inner[T: Mk](_ a: [4]Int) -> T? { T.make(a) }\nfunc outer[T: Mk](_ a: inout [4]Int) -> Int {\n    let x: T? = inner(a)\n    a[0] = 99\n    if let v = x { v.at0() } else { 0 }\n}", "was changed while it was viewed"),
        ("a write seen through a struct result", "func inner[T: Mk](_ a: [4]Int) -> Box[T] { Box(it: T.make(a)) }\nfunc outer[T: Mk](_ a: inout [4]Int) -> Int {\n    let x: Box[T] = inner(a)\n    a[0] = 99\n    x.it.at0()\n}", "was changed while it was viewed"),
        ("a write seen through an array result", "func inner[T: Mk](_ a: [4]Int) -> [1]T { [T.make(a)] }\nfunc outer[T: Mk](_ a: inout [4]Int) -> Int {\n    let x: [1]T = inner(a)\n    a[0] = 99\n    x[0].at0()\n}", "was changed while it was viewed"),
        ("a view of a local returned", "func f[T: Mk]() -> T { let a = [10, 2, 3, 4]; return T.make(a) }", "cannot leave the function"),
        ("a view of a local returned in an optional", "func f[T: Mk]() -> T? { let a = [10, 2, 3, 4]; return T.make(a) }", "cannot leave the function"),
        ("a view of a local returned in a struct", "func f[T: Mk]() -> Box[T] { let a = [10, 2, 3, 4]; return Box(it: T.make(a)) }", "cannot leave the function"),
        ("a view of a local thrown", "func f[T: Mk](_ n: Int) throws(T) { let a = [10, 2, 3, 4]; throw T.make(a) }", "cannot leave the function"),
    ])
    func refused(_ name: String, _ program: String, _ said: String) {
        let found = errors(program)
        #expect(found.contains { $0.contains(said) }, "\(name): \(found)")
    }

    @Test("accepted", arguments: [
        ("a parameter handed back", "func f[T: Mk](_ x: sink T) -> T { x }\nfunc g[T: Mk](_ x: sink T) -> T? { f(x) }"),
        ("a view used where it is made", "func f[T: Mk](_ a: [4]Int) -> Int { let x = T.make(a); x.at0() }"),
        ("a local returned where the type holds no view", "protocol Own: Discardable, Escapable { static func make(_ a: [4]Int) -> Self }\nfunc f[T: Own]() -> T? { let a = [10, 2, 3, 4]; return T.make(a) }"),
    ])
    func accepted(_ name: String, _ program: String) {
        let found = errors(program)
        #expect(found.isEmpty, "\(name): \(found)")
    }
}
