import Testing
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
import VestraVIL
@testable import VestraDriver

/// What a `throw` to a clause may not do (SPEC §9), and which labels an `asm`
/// block may define (§12.3). What a caught `throw` does is `RunTests/throwdo.vst`.
@Suite("A throw inside do, and asm labels")
struct ThrowAndLabelTests {
    private static let declarations = """
        module t
        struct E { let c: Int }
        struct F { let c: Int }
        enum K { case bad }
        linear struct Token { let n: Int }
        func close(_ t: sink Token) { let Token(n: _) = t }
        nonescaping struct Bad { let at: Span[Int] }
        struct Big { var a: [16]Int }
        func take(_ b: sink Big) {}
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
        ("a view of what ends on the way", "func f() -> Int { do { let a = [1, 2]; throw Bad(at: a.span()) } catch let b { b.at[0] } }", "view"),
        ("a view written over in the clause", "func f() -> Int { var a = [1, 2]; do { throw Bad(at: a.span()) } catch let b { a[0] = 9; b.at[0] } }", "view"),
        ("a linear error dropped", "func f() { do { throw Token(n: 1) } catch {} }", "linear"),
        ("a linear value left behind", "func f(_ c: Bool) { do { let t = Token(n: 1); if c { throw E(c: 1) }; close(t) } catch {} }", "linear"),
        ("moved before the throw", "func f(_ b: sink Big) { do { take(b); throw E(c: 1) } catch { take(b) } }", "moved"),
        ("not set on the way", "func f(_ c: Bool) -> Int { let x: Int; do { if c { throw E(c: 1) }; x = 1 } catch {}; x }", "x"),
        ("a clause missing", "func f(_ c: Bool) { do { if c { throw E(c: 1) }; throw F(c: 1) } catch E(let e) { _ = e } }", "F"),
        ("an array thrown", "func f() { do { throw [1, 2] } catch {} }", "struct, enum or primitive"),
        ("an optional thrown", "func f(_ x: Int?) { do { throw x } catch {} }", "struct, enum or primitive"),
        ("a tuple thrown in a closure", "func run[throws E](_ g: nonescaping () throws(E) -> Unit) throws(E) { try g() }\nfunc f() { do { try run({ throw (1, 2) }) } catch {} }", "struct, enum or primitive"),
        ("no type to take", "func f() throws(K) { do { throw .bad } catch {} }", "write `T.bad`"),
        ("out of a defer", "func f() throws(E) { defer { throw E(c: 1) } }", "throw"),
        ("a label with a name", "func f() {\n// Safety: none.\nwith Asm { asm { \"here:\" } } }", "numbered labels"),
        ("a label with a name in a deinit after a naked function", "@naked @extern(\"C\") func n() -> Never {\n// Safety: none.\nwith Asm { asm(options: [noreturn]) { \"a:\" } } }\nstruct D { var x: Int; deinit {\n// Safety: none.\nwith Asm { asm { \"b:\" } } } }", "numbered labels"),
        ("a label with a name in a generic naked function", "@naked @extern(\"C\") func f[T](_ x: T) -> Never {\n// Safety: none.\nwith Asm { asm(options: [noreturn]) { \"here:\" } } }", "numbered labels"),
    ])
    func refused(_ name: String, _ program: String, _ said: String) {
        let found = errors(program)
        #expect(found.contains { $0.contains(said) }, "\(name): \(found)")
    }

    @Test("accepted", arguments: [
        ("a throw in a defer that is caught in it", "func f() { defer { do { throw E(c: 1) } catch {} } }"),
        ("a number", "func f() {\n// Safety: none.\nwith Asm { asm { \"2:\" } } }"),
        ("a name at module level after a function", "func f() {}\n// Safety: none.\nasm { \"here:\" }"),
        ("a name in a naked function", "@naked @extern(\"C\") func f() -> Never {\n// Safety: none.\nwith Asm { asm(options: [noreturn]) { \"here:\" } } }"),
    ])
    func accepted(_ name: String, _ program: String) {
        let found = errors(program)
        #expect(found.isEmpty, "\(name): \(found)")
    }
}
