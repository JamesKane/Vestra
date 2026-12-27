import Testing
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
import VestraVIL

/// Every diagnostic of a single-module program, in order.
private func diagnose(_ body: String) -> [String] {
    let sm = SourceManager()
    let diags = DiagnosticEngine()
    let fid = sm.addFile(path: "test.vst", content: "module t\n\(body)\n")
    let ast = Parser.parse(file: sm.file(for: fid), diagnostics: diags)
    let typed = TypeChecker(diagnostics: diags, target: .macOSArm64).check(libFiles: [], sourceFiles: [ast])
    if !diags.hasErrors {
        VILVerifier(program: typed, diagnostics: diags).verifyAll(VILBuilder(program: typed, diagnostics: diags).buildAll())
    }
    return diags.diagnostics.filter { $0.severity == .error }.map(\.message)
}

/// Programs written against the specification to find where generics and
/// protocols disagreed with it.
@Suite("Generics and protocols")
struct GenericsAuditTests {
    @Test("Type arguments of a generic type are inferred (§7.2)", arguments: [
        "struct B[T] { let v: T }\nfunc f() -> Int { let b = B(v: 1); return b.v }",
        "struct P[A, C] { let a: A; let c: C }\nfunc f() -> Bool { let p = P(a: 1, c: true); let n: Int = p.a; _ = n; return p.c }",
        "struct B[T] { let v: T\n static func of(_ x: sink T) -> B[T] { B(v: x) } }\nfunc f() -> Int { B.of(1).v }\nfunc g() { let b: B[UInt8] = B.of(1); _ = b }",
        "enum En[T] { case a(T), b }\nfunc f(_ x: Int) { let e = En.a(x); let g: En[UInt8] = En.a(1); let h: En[Int] = En.b; _ = e; _ = g; _ = h }",
        "struct H[T] { var v: T? }\nfunc f(_ x: Int) { let h = H(v: x); let i: H[Int] = H(v: nil); let n: Int? = h.v; _ = n; _ = i }",
        "struct Q[B] { private let x: Int }\nfunc dev(_ body: sink nonescaping linear [B](Q[B]) -> Unit) { body(Q(x: 1)) }\nstruct H[T: Discardable & Escapable] { var v: T? }\nfunc f() { dev({ [A] q => var h = H[Q[A]](v: nil)\n h.v = q }) }",
    ])
    func infers(_ program: String) {
        #expect(diagnose(program) == [])
    }

    @Test("An argument nothing determines is written (§7.2)", arguments: [
        "struct B[T] { private let n: Int }\nfunc f() { let b = B(n: 1); _ = b }",
        "enum En[T] { case a(T), b }\nfunc f() { let e = En.b; _ = e }",
    ])
    func undetermined(_ program: String) {
        #expect(diagnose(program).count == 1)
    }
}
