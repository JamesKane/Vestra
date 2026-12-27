import Testing
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
import VestraVIL

/// Programs written against the specification to find where the ownership checks
/// disagreed with it.
@Suite("Ownership checks")
struct OwnershipAuditTests {
    private func accepted(_ body: String) -> Bool {
        let source = """
            module t
            linear struct L { var id: Int }
            unique struct U { var n: Int }
            struct E { let c: Int }
            func may() throws(E) {}
            func mk() -> L { L(id: 1) }
            func eat(_ x: sink L) { let L(id: _) = x }
            func eatU(_ x: sink U) {}
            \(body)
            """
        let sm = SourceManager()
        let diags = DiagnosticEngine()
        let fid = sm.addFile(path: "test.vst", content: source)
        let ast = Parser.parse(file: sm.file(for: fid), diagnostics: diags)
        let typed = TypeChecker(diagnostics: diags, target: .macOSArm64).check(libFiles: [], sourceFiles: [ast])
        if !diags.hasErrors {
            VILVerifier(program: typed, diagnostics: diags).verifyAll(VILBuilder(program: typed, diagnostics: diags).buildAll())
        }
        return !diags.hasErrors
    }

    @Test("Moves through `??`, implicit cases, `?.` and guards", arguments: [
        "func f(_ a: sink U?) { let b = a ?? U(n: 2); let c = a ?? U(n: 3); eatU(b); eatU(c) }",
        "enum En { case a(U) }\nfunc f() -> En { let x = U(n: 1); let e: En = .a(x); eatU(x); return e }",
        "struct W { var u: U }\nfunc f(_ w: W?) -> U? { w?.u }",
        "func take(_ x: sink L) -> Bool { eat(x); return false }\nfunc f(_ n: Int, _ a: sink L) { match n { case _ where take(a): (); default: eat(a) } }",
    ])
    func moves(_ program: String) {
        #expect(!accepted(program))
    }

    @Test("Linear values are not dropped", arguments: [
        "func o() -> L? { nil }\nfunc f() -> Int { o()!.id }",
        "func f() { for x in [mk()] {} }",
        "struct W { let a: L; let n: Int }\nfunc gi() throws(E) -> Int { 1 }\nfunc f(_ a: sink L) throws(E) -> W { W(a: a, n: try gi()) }",
        "func run(_ g: sink nonescaping linear () -> Unit) { g() }\nfunc f(_ a: sink L, _ c: Bool) { run({ if c { return }\n eat(a) }) }",
        "func run(_ g: sink nonescaping linear () -> Unit) { g() }\nfunc f() { var a: L? = nil; run({ a.put(mk()) }) }",
        "func f(_ m: inout [2]L?) { var i = 0; if m[i] == nil { i = 1; m[i] = mk() } }",
        "func o() -> L? { nil }\nfunc f() { match o() { case nil: (); default: () } }",
    ])
    func leaks(_ program: String) {
        #expect(!accepted(program))
    }

    @Test("Legal programs", arguments: [
        "func f(_ o: sink L?) { let v = o ?? mk(); eat(v) }",
        "enum En { case a(L) }\nfunc f(_ x: sink L) -> En { .a(x) }",
        "func f() -> Int { var x: Int; while true { x = 1; break }; return x }",
        "func f(_ a: sink L) -> Never { eat(a); while true {} }",
        "func f() { let o: L? = nil; let p = o }",
        "func look(_ x: L) -> Bool { true }\nfunc f(_ n: Int, _ a: sink L) { match n { case _ where look(a): eat(a); default: eat(a) } }",
        "func f(_ o: sink L?) { match sink o { case let x?: eat(x); default: () } }",
    ])
    func legal(_ program: String) {
        #expect(accepted(program))
    }
}
