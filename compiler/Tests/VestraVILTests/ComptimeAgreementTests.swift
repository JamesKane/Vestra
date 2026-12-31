import Testing
import VestraComptime
import VestraDiagnostics
import VestraSema
import VestraSyntax
import VestraCore

/// What the compiler runs gives what the program would, or is an error (§10).
/// `RunTests/comptimevalues.vst` compares the values.
@Suite("`comptime` agrees with the program")
struct ComptimeAgreementTests {
    private func errors(_ source: String) -> [String] {
        let diags = DiagnosticEngine()
        let sm = SourceManager()
        let fid = sm.addFile(path: "test.vst", content: "module t\n" + source)
        let ast = Parser.parse(file: sm.file(for: fid), diagnostics: diags)
        let typed = TypeChecker(diagnostics: diags, target: .macOSArm64).check(libFiles: [], sourceFiles: [ast])
        if !diags.hasErrors { _ = ComptimeEvaluator(program: typed, diagnostics: diags).runAll() }
        return diags.diagnostics.map(\.message)
    }

    @Test("What cannot be evaluated faithfully is an error", arguments: [
        ("struct D { var n: Int; deinit {} }\ncomptime func f() -> Int { let d = D(n: 1)\n d.n }\nconst X: Int = f()",
         "would be destroyed at compile time"),
        ("struct D { var n: Int; deinit {} }\ncomptime func f() -> D { D(n: 1) }\nconst X: Int = f().n",
         "would be destroyed at compile time"),
        ("comptime func f() -> Int { let x: Int8? = 100\n var y = x!\n y += 100\n y.to[Int]() }\nconst X: Int = f()",
         "integer overflow"),
        ("comptime func f() -> Int { var a = [1, 2]\n var i = 2\n a[i] += 1\n i }\nconst X: Int = f()",
         "out of bounds"),
        ("comptime { assert(\"\u{e9}\" != \"e\u{301}\", \"compared by bytes\")\n assert(false, \"ran\") }", "ran"),
    ])
    func refused(_ source: String, _ message: String) {
        let found = errors(source)
        #expect(found.contains { $0.contains(message) }, "\(found)")
    }

    @Test("Nothing leaves a `comptime` block", arguments: [
        "comptime { while true { return } }",
        "comptime func f() -> Int { comptime { return 2 }\n 1 }",
        "func f() { var i = 0\n while i < 3 { i += 1\n comptime { break } } }",
    ])
    func sealed(_ source: String) {
        let found = errors(source)
        #expect(found.contains { $0.contains("cannot leave a `comptime` block") }, "\(found)")
    }

    @Test("What stays inside a `comptime` block may jump", arguments: [
        "func f() -> Int { comptime { var k = 0\n while true { k += 1\n if k > 3 { break } }\n k } }",
        "func f() -> Int { comptime { let g = { return 3 }\n g() } }",
        "struct E { let c: Int }\ncomptime func g(_ b: Bool) throws(E) -> Int { if b { throw E(c: 1) }\n 1 }\nconst X: Int = comptime { do { try g(true) } catch { 4 } }\ncomptime { assert(X == 4, \"caught\") }",
    ])
    func stays(_ source: String) {
        #expect(errors(source) == [])
    }

    @Test("`match inout` writes back, and a `throws` call may be held as a `Result`", arguments: [
        "comptime func f() -> Int { var a = 1\n match inout a { default: a = 2 }\n a }\ncomptime { assert(f() == 2, \"assigned\") }",
        "struct E { let c: Int }\ncomptime func g() throws(E) -> Int { throw E(c: 7) }\ncomptime func f() -> Int { let r = g()\n match r { case .ok(_): 0\n case .err(let e): e.c } }\ncomptime { assert(f() == 7, \"held\") }",
    ])
    func built(_ source: String) {
        #expect(errors(source) == [])
    }

    @Test("`Self` in the arguments of a requirement's types is the conforming type")
    func selfInArguments() {
        let source = """
        protocol P { func me() -> Span[Self]; func first(_ s: Span[Self]) -> Self? }
        struct S { var n: Int }
        extension S: P {
            func me() -> Span[Self] { Span.of(self) }
            func first(_ s: Span[S]) -> S? { nil }
        }
        """
        #expect(errors(source) == [])
    }
}
