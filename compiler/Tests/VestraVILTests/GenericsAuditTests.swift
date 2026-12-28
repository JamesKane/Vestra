import Testing
import VestraComptime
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
    if !diags.hasErrors { _ = ComptimeEvaluator(program: typed, diagnostics: diags).runAll() }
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

    @Test("A conformance written later is seen (§13)", arguments: [
        "protocol B {}\nprotocol P: B {}\nstruct S {}\nextension S: P {}\nextension S: B {}",
        "protocol Q {}\nprotocol P { type E: Q }\nstruct S {}\nstruct U {}\nextension S: P { type E = U }\nextension U: Q {}",
        "protocol Q {}\nprotocol P { type E: Q }\nstruct B[T] { let v: T }\nstruct S {}\nextension S: P { type E = B[Int] }\nextension[T] B[T]: Q {}",
        "protocol Q {}\nstruct W[T: Q] { let v: T }\nstruct H { let w: W[S] }\nstruct S {}\nextension S: Q {}",
        "struct A { let x: Int }\nderive(Eq) for H\nstruct H { let a: A }\nderive(Eq) for A",
    ])
    func conformanceOrder(_ program: String) {
        #expect(diagnose(program) == [])
    }

    @Test("A super-protocol conformance is still required", arguments: [
        "protocol B {}\nprotocol P: B {}\nprotocol R: B {}\nstruct S {}\nextension S: P {}\nextension S: R {}",
    ])
    func superProtocol(_ program: String) {
        #expect(diagnose(program).count == 2)
    }

    @Test("A protocol with type parameters is conformed to (§7.2)", arguments: [
        "protocol Store[T] { func get(_ i: Int) -> T }\nstruct A { let x: Int }\nextension A: Store[Int] { func get(_ i: Int) -> Int { self.x } }\nfunc f[S: Store[Int]](_ s: S) -> Int { s.get(0) }\nfunc g() { _ = f(A(x: 1)) }",
        "protocol Store[T] { func put(_ x: T) }\nstruct A[T] { let x: T }\nextension[T] A[T]: Store[T] { func put(_ x: T) {} }\nfunc f[S: Store[Int]](_ s: S) { s.put(1) }\nfunc g() { f(A(x: 1)) }",
        "protocol P { func g[T](_ x: T) }\nstruct S {}\nextension S: P { func g[T](_ x: T) {} }",
        "protocol P { func g[U: Eq](_ x: U) -> Bool }\nstruct S {}\nextension S: P { func g[V: Eq](_ x: V) -> Bool { x == x } }",
    ])
    func genericProtocol(_ program: String) {
        #expect(diagnose(program) == [])
    }

    @Test("A conformance fits its requirement (§7.3)", arguments: [
        "protocol Store[T] { func get() -> T }\nstruct A {}\nextension A: Store[Int] { func get() -> Int { 1 } }\nfunc f[S: Store[Bool]](_ s: S) {}\nfunc g() { f(A()) }",
        "struct B[T] { let v: T }\nprotocol P { func g() }\nextension[T] B[T]: P { func g() where T: Eq {} }",
        "protocol P { func g[T](_ x: T) }\nstruct S {}\nextension S: P { func g[T: Eq](_ x: T) {} }",
        "protocol P { func g[T](_ x: T) }\nstruct S {}\nextension S: P { func g(_ x: Int) {} }",
    ])
    func unfit(_ program: String) {
        #expect(diagnose(program).count == 1)
    }

    @Test("Constants written with calls and constructions have their types", arguments: [
        "comptime func dbl(_ n: Int) -> Int { n * 2 }\nfunc f() -> Int { X }\nconst X = dbl(2) + 1\nconst Y = X + 1",
        "comptime func two() -> Int { 2 }\nconst X = two()\nfunc f() -> Int { X }",
        "struct P { let a: Int }\nconst X = P(a: 1)\nfunc f() -> Int { X.a }",
    ])
    func constants(_ program: String) {
        #expect(diagnose(program) == [])
    }

    @Test("A constant defined by itself", arguments: [
        "comptime func f(_ a: Int) -> Int { a }\nconst A = f(B)\nconst B = f(A)",
    ])
    func cyclicConstant(_ program: String) {
        #expect(diagnose(program) == ["`A` is defined in terms of itself"])
    }

    @Test("Members reached through bounds and derivations", arguments: [
        "protocol P { static func z() -> Int }\nstruct S {}\nextension S: P { static func z() -> Int { 1 } }\nfunc f[T: P]() -> Int { T.z() }\nfunc g() { _ = f[S]() }",
        "protocol Show { comptime func count() -> Int { 2 } }\nstruct P { let a: Int }\nderive(Show) for P\nfunc f() -> Int { P(a: 1).count() }",
        "protocol Zero { comptime static func zero() -> Self { Self.make({ f => 0 }) } }\nstruct P { let a: Int }\nderive(Zero) for P\nfunc f() { let p: P = P.zero(); _ = p }",
        "protocol P {}\nstruct S { let x: Int }\nextension S: P {}\nfunc f() -> Int { let s: some P = S(x: 1); let n = s.x; let t = s; _ = t; return n }",
        "capability struct Db {}\nfunc run[using C, F: () using C -> Unit](_ f: sink F) using C { f() }\nfunc use() using Db {}\nfunc g() using Db { run({ use() }) }",
        "func a[T, F: (sink T) -> Unit](_ x: sink T, _ g: sink F) { g(x) }\nfunc b[T](_ x: sink T, _ g: sink some (sink T) -> Unit) { g(x) }",
        "struct W[F: () -> Unit] { let f: F }\nprotocol P { func go() }\nextension[F: () -> Unit] W[F]: P { func go() { self.f() } }",
    ])
    func members(_ program: String) {
        #expect(diagnose(program).filter { !$0.contains("never uses") } == [])
    }

    @Test("A comptime requirement runs for each instantiation of a generic conformance (§7.3)")
    func genericRequirement() {
        let program = """
            protocol Small { comptime { assert(Type.of(Self).size <= 4, "too big") } }
            struct R[T] { var a: T }
            extension[T] R[T]: Small {}
            func g(_ r: R[UInt64]) {}
            """
        #expect(diagnose(program).count == 1)
    }

    @Test("Arithmetic over const parameters is worked out per instantiation (§7.2)", arguments: [
        "func f[const N: Int]() where N > 0 {}\nfunc g[const M: Int]() where M > 4 { f[M - 4]() }\nfunc h() { g[8]() }",
        "func f[const N: Int]() -> [N * 2]UInt8 { [0; N * 2] }\nfunc h() { let a: [8]UInt8 = f[4](); _ = a }",
    ])
    func constArithmetic(_ program: String) {
        #expect(diagnose(program) == [])
    }

    @Test("Arithmetic over const parameters that fails", arguments: [
        "func f[const N: Int]() where N > 0 {}\nfunc g[const M: Int]() { f[M - 4]() }\nfunc h() { g[2]() }",
        "func f[const N: Int]() { comptime { assert(N > 3, \"small\") } }\nfunc g[const M: Int]() { f[M + 1]() }\nfunc h() { g[1]() }",
        "func f[const N: Int]() -> [N * 2]UInt8 { [0; N * 2] }\nfunc h() { let a: [7]UInt8 = f[4](); _ = a }",
        "func k[const N: Int]() { let x: [N - 4]UInt8 = [0; N - 4]; _ = x }\nfunc h() { k[2]() }",
    ])
    func constArithmeticFails(_ program: String) {
        #expect(diagnose(program).count == 1)
    }

    private static let opaque = "protocol P {}\nstruct S {}\nextension S: P {}\nstruct U {}\nextension U: P {}\n"

    @Test("`some P` is one concrete type that its function alone knows (§7.3)", arguments: [
        "func a() -> some P & Discardable & Escapable { S() }\nfunc b() -> some P & Discardable & Escapable { U() }\nfunc f() { var x = a(); x = b() }",
        "func a() -> some P & Discardable & Escapable { S() }\nfunc b() -> some P & Discardable & Escapable { S() }\nfunc two[T](_ x: T, _ y: T) {}\nfunc f() { two(a(), b()) }",
        "func a(_ c: Bool) -> some P & Discardable & Escapable { if c { S() } else { U() } }",
        "func a(_ c: Bool) -> some P & Discardable & Escapable { match c { case true: S()\n case false: U() } }",
        "func a(_ n: Int) -> some P & Discardable & Escapable { a(n - 1) }",
        "func w[T: P & Discardable & Escapable](_ x: sink T) -> some P & Discardable & Escapable { x }\nfunc two[T](_ x: T, _ y: T) {}\nfunc f() { two(w(S()), w(U())) }",
        "func w[T: P & Discardable & Escapable](_ x: sink T, _ n: Int) -> some P & Discardable & Escapable { if n == 0 { return x }\n return w(S(), n - 1) }",
    ])
    func opaqueResult(_ program: String) {
        #expect(diagnose(Self.opaque + program).count == 1)
    }

    @Test("`some P` results that are legal", arguments: [
        "func a(_ n: Int) -> some P & Discardable & Escapable { if n > 0 { a(n - 1) } else { S() } }",
        "func a() -> some P & Discardable & Escapable { S() }\nfunc two[T](_ x: T, _ y: T) {}\nfunc f() { two(a(), a()); var x = a(); x = a() }",
    ])
    func opaqueLegal(_ program: String) {
        #expect(diagnose(Self.opaque + program) == [])
    }

    @Test("Declarations the specification rejects, each reported once", arguments: [
        "struct B[T] { let v: T }\nfunc f(_ b: B) {}",
        "struct B[T] { let v: T }\nextension B { func g() {} }",
        "protocol P {}\nstruct S {}\n// Safety: x\n@asserted extension S: P {}",
        "struct Q { let a: Int }\nderive(Trivial) for Q",
        "struct Q { let a: Int }\nderive(Sendable) for Q",
        "func f() { let t = Type.of(Int); _ = t }",
        "func g() -> Bool { true }\n@when(g())\nfunc f() {}",
    ])
    func rejected(_ program: String) {
        #expect(diagnose(program).count == 1)
    }

    @Test("A mode that differs from the requirement's is named")
    func modeMismatch() {
        let found = diagnose("protocol P { func f(_ x: sink Int) }\nstruct S {}\nextension S: P { func f(_ x: Int) {} }")
        #expect(found == ["parameter `x` of `f` is `read`, but protocol `P` requires `sink` (§7.3)"])
    }

    @Test("A closure that may not cross threads is reported where it is written")
    func threadClosure() {
        let found = diagnose("func par(_ f: nonescaping @sendable () -> Unit) { f() }\nfunc g() { var n = 0\n par({ n += 1 })\n _ = n }")
        #expect(!found.contains { $0.contains("cannot assign") })
        #expect(!found.isEmpty)
    }

    @Test("A constant that recurses without end is an error, not a crash")
    func endlessRecursion() {
        let diags = DiagnosticEngine()
        let sm = SourceManager()
        let source = "module t\ncomptime func r(_ n: Int) -> Int { r(n + 1) }\nconst X = r(0)\n"
        let fid = sm.addFile(path: "test.vst", content: source)
        let ast = Parser.parse(file: sm.file(for: fid), diagnostics: diags)
        let typed = TypeChecker(diagnostics: diags, target: .macOSArm64).check(libFiles: [], sourceFiles: [ast])
        #expect(!diags.hasErrors)
        let comptime = ComptimeEvaluator(program: typed, diagnostics: diags)
        comptime.maxCallDepth = 5
        _ = comptime.runAll()
        #expect(diags.diagnostics.contains { $0.message.contains("nested more than 5 deep") })
    }

    @Test("A closure's row is inferred against a `some` bound (§8.2)")
    func someRow() {
        let found = diagnose("capability struct Db {}\nfunc run[using C](_ f: sink some () using C -> Unit) using C { f() }\nfunc use() using Db {}\nfunc g() using Db { run({ use() }) }")
        #expect(found == [])
    }
}
