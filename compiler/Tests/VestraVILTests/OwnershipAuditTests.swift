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

    @Test("The active branch of `comptime if` is checked with its function (§10)", arguments: [
        "func f() { let u = U(n: 1); comptime if cfg.os == .macos { eatU(u) }; eatU(u) }",
        "func f() { let u = U(n: 1); comptime match cfg.os { case .macos: eatU(u)\n default: () }; eatU(u) }",
        "func f[const N: Int]() { let u = U(n: 1); comptime if N > 0 { eatU(u) }; eatU(u) }",
        "func f() { comptime if cfg.os == .linux { eat(mk()) }; let x = mk() }",
        "@nopanic func f(_ a: Int) { comptime if cfg.os == .macos { _ = a + 1 } }",
        "func f() -> Int { comptime { return 1 } }",
        "func f() { while true { comptime { break } } }",
    ])
    func activeBranches(_ program: String) {
        #expect(!accepted(program))
    }

    @Test("A branch left out moves nothing", arguments: [
        "func f() { let u = U(n: 1); comptime if cfg.os == .linux { eatU(u) }; eatU(u) }",
        "func f() { var x: Int; comptime if cfg.os == .macos { x = 1 }; _ = x }",
    ])
    func inactiveBranches(_ program: String) {
        #expect(accepted(program))
    }

    @Test("`self` of an extension of a built-in type is checked like any other (§5.4)", arguments: [
        "extension[T] Span[T] { func me() -> Span[Span[T]] { Span.of(self) } }",
        "extension Span[Int] { func me() -> Span[Span[Int]] { Span.of(self) } }",
        "extension[T] Ptr[T] { func me() -> Span[Ptr[T]] { Span.of(self) } }",
        "extension Int { func me() -> Span[Int] { Span.of(self) } }",
        "extension Str { func me() -> Span[Str] { Span.of(self) } }",
    ])
    func builtinReceivers(_ program: String) {
        #expect(!accepted(program))
    }

    @Test("`p op= e` borrows an operand that is not copied until the operator is applied (§5.6)")
    func compoundOperand() {
        #expect(!accepted("func m(_ b: inout [9]Int) -> [9]Int { b[0] = 1; return [0; 9] }\nfunc f() { var b: [9]Int = [0; 9]; b ^= m(&b) }"))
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

    private static let views = """
        protocol Show { func show() }
        struct N { var n: Int }
        extension N: Show { func show() {} }
        func use(_ s: Span[Int]) {}

        """

    @Test("Views keep what they view", arguments: [
        "func f(_ c: Bool) { var a: [2]Int = [0; 2]; var b: [2]Int = [0; 2]; var s = b.span(); while c { s = a.span(); break }; a[0] = 1; use(s) }",
        "func f() -> dyn Show { var n = N(n: 1); return n }",
        "func f() { var n = N(n: 1); let d: dyn Show = n; n.n = 2; d.show() }",
        "func f(_ o: Span[Int]?) -> Span[Int] { var a: [2]Int = [0; 2]; return o ?? a.span() }",
        "func view[T](_ x: T) -> Span[T] { Span.of(x) }\nfunc f(_ n: Int) -> Span[Int] { view(n + 1) }",
        "func f() { var w: [2]Int = [0; 2]; var s = w.mutSpan(); var v = MutSpan.of(&s[0]); s[1] = 2; v[0] = 1 }",
    ])
    func escapes(_ program: String) {
        #expect(!accepted(Self.views + program))
    }

    @Test("Views that are legal", arguments: [
        "func f() { let n = N(n: 1); let d: dyn Show = n; d.show(); let m = n.n }",
        "func f() { var w: [2]Int = [0; 2]; var m = w.mutSpan(); let r: Span[Int] = m; use(r); m[0] = 1 }",
        "func f(_ c: Bool, _ a: sink L) { while c { break }; eat(a) }",
        "@nopanic func f(_ p: MutPtr[Int]) using RawMemory { p.store(p.load()) }",
        "func f() { var x: L? = L(id: 1); if let y = x.take() { eat(y) } }",
    ])
    func legalViews(_ program: String) {
        #expect(accepted(Self.views + program))
    }

    @Test("A default argument that suspends is a call made where it is left out")
    func suspendingDefault() {
        #expect(!accepted("func s(_ n: Int = f()) {}\nfunc f() using Suspend -> Int { s(); return 1 }"))
        #expect(accepted("func p() using Suspend -> Int { 1 }\nfunc s(_ n: Int = p()) {}\nfunc f() using Suspend { s() }"))
    }

    @Test("A reflective default is checked for the fields of the type that adopts it")
    func adoptedDefault() {
        let zero = "protocol Zero { comptime static func zero() -> Self { Self.make({ f => 0 }) } }\n"
        #expect(accepted(zero + "struct P { let a: Int; let n: UInt8 }\nderive(Zero) for P"))
        #expect(!accepted(zero + "struct P { let a: Int; let b: Bool }\nderive(Zero) for P"))
        let same = "protocol Same { comptime func same(_ o: Self) -> Bool { for f in Type.of(Self).fields { if self[f] != o[f] { return false } }\n true } }\n"
        #expect(accepted(same + "struct P { let a: Int; let b: Bool }\nderive(Same) for P"))
    }

    @Test("An arm the unguarded arms above it cover is rejected")
    func coveredArm() {
        func f(_ arms: String, _ type: String = "Int") -> Bool {
            accepted("func f(_ x: \(type), _ c: Bool) -> Int { match x {\n\(arms)\n} }")
        }
        #expect(f("case 1: 1\ncase 1 | 2: 2\ndefault: 0"))
        #expect(!f("case 1: 1\ncase 0x1: 2\ndefault: 0"))
        #expect(f("case 1 where c: 1\ncase 1: 2\ndefault: 0"))
        #expect(!f("case let y: y\ndefault: 0"))
        #expect(!f("case true: 1\ncase false: 2\ndefault: 0", "Bool"))
        #expect(!f("case (true, _): 1\ncase (false, _): 2\ncase (_, true): 3", "(Bool, Bool)"))
        #expect(f("case (true, _): 1\ncase (_, true): 2\ncase (false, false): 3", "(Bool, Bool)"))
    }

    @Test("A `Span` has no `chunks`, and the pieces of its `split` cannot be written")
    func spanPartitions() {
        #expect(!accepted("func w(_ a: [8]Int) { for c in a.span().chunks(2) { var d = c\n d[0] = 9 } }"))
        #expect(accepted("func r(_ a: [8]Int) { let p = a.span().split(at: 1)\n _ = p }"))
        #expect(!accepted("func w(_ a: [8]Int) { var (x, _) = a.span().split(at: 1)\n x[0] = 9 }"))
    }

    @Test("An abstract type has only the markers its bounds state")
    func abstractMarkers() {
        let need = "func need[T: Sendable](_ a: T) {}\n"
        #expect(!accepted(need + "func f[T: Trivial](_ a: T) { need(a) }"))
        #expect(accepted(need + "func f[T: Sendable](_ a: T) { need(a) }"))
        #expect(!accepted("struct B[T] { let v: T }\n" + need + "func f[T: Trivial](_ a: B[T]) { need(a) }"))
        #expect(accepted("protocol P {}\nstruct A {}\nextension A: P {}\nfunc m() -> some P & Copyable & Discardable { A() }\nfunc f() { let a = m()\n let b = copy a\n _ = a\n _ = b }"))
    }

    @Test("A `some` is one type that does not hold itself, and each parameter its own")
    func hiddenTypes() {
        let p = "protocol P {}\nstruct A {}\nextension A: P {}\nfunc t[T](_ a: T, _ b: T) {}\n"
        #expect(!accepted(p + "func g(_ a: some P, _ b: some P) { t(a, b) }"))
        #expect(accepted(p + "func g(_ a: some P) { t(a, a) }"))
        #expect(accepted(p + "func g(_ a: sink some P & Escapable & Discardable) -> some P & Escapable & Discardable { a }"))
        #expect(!accepted(p + "struct W[T] { let v: T }\nextension W[T]: P {}\nfunc m(_ n: Int) -> some P & Escapable & Discardable { W(v: m(n)) }"))
        #expect(accepted(p + "func m() -> (some P)? { A() }"))
        #expect(!accepted(p + "func m() -> (some P)? { A() }\nfunc f() { _ = m() }"))
    }

    @Test("Each `some` inside a result or a local's type is one type of its own (§7.3)")
    func nestedHiddenTypes() {
        let q = "some P & Discardable & Escapable"
        let p = "protocol P {}\nstruct A {}\nextension A: P {}\nstruct B {}\nextension B: P {}\nstruct W[T] { let v: T }\n"
        #expect(accepted(p + "func m(_ c: Bool) -> (\(q))? { if c { return A() }\n nil }"))
        #expect(accepted(p + "func m(_ c: Bool) -> (\(q))? { if c { A() } else { nil } }"))
        #expect(accepted(p + "func m() -> (\(q), \(q)) { (A(), B()) }\nfunc f() { var (x, y) = m()\n let (z, w) = m()\n x = z }"))
        #expect(accepted(p + "func m() -> W[\(q)] { W(v: A()) }"))
        #expect(accepted(p + "func m(_ n: Int) -> (\(q))? { if n == 0 { return A() }\n return m(n - 1) }"))
        #expect(accepted(p + "func f() { let x: (\(q))? = A() }"))
        #expect(!accepted(p + "func m() -> (\(q), \(q)) { (A(), A()) }\nfunc f() { var (x, y) = m()\n x = y }"))
        #expect(!accepted(p + "func m(_ c: Bool) -> (\(q))? { if c { return A() }\n return B() }"))
        #expect(!accepted(p + "func m() -> [2](\(q)) { [A(), B()] }"))
        #expect(!accepted(p + "func m(_ c: Bool) -> W[\(q)] { if c { return W(v: A()) }\n return W(v: B()) }"))
        #expect(!accepted(p + "func m() -> (\(q))? { nil }"))
        #expect(!accepted(p + "func m(_ n: Int) -> W[\(q)] { if n == 0 { return W(v: A()) }\n return W(v: m(n - 1)) }"))
        #expect(!accepted(p + "func m(_ n: Int) -> (\(q))? { var x = m(n - 1)\n x = B()\n if n == 0 { return A() }\n return x }"))
        #expect(!accepted(p + "func m(_ a: sink (\(q))?, _ b: sink (\(q))?, _ c: Bool) -> (\(q))? { if c { a } else { b } }"))
        #expect(!accepted(p + "func m() -> fn() -> \(q) { { A() } }"))
        #expect(!accepted(p + "func f() { var x: (\(q))? = A()\n x = B() }"))
        #expect(!accepted(p + "func f() { let x: [2](\(q)) = [A(), B()] }"))
        #expect(!accepted(p + "func f() { let x: (\(q))?\n x = A() }"))
    }

    @Test("A closure returns or throws a copy of a captured view of static data (§5.4)")
    func copiesOfCapturedViews() {
        let p = "struct V { let at: Span[Int] }\nstatic A: [2]Int = [1, 2]\nfunc call(_ f: nonescaping () throws(V) -> Int) throws(V) -> Int { try f() }\nfunc once(_ f: sink nonescaping linear () throws(V) -> Int) throws(V) -> Int { try f() }\n"
        func g(_ body: String) -> Bool { accepted(p + "func g() throws(V) -> Int {\n" + body + "\n}") }
        let fixed = "let w = V(at: A.span())\n"
        let local = "let x = [1, 2]\nlet w = V(at: x.span())\n"
        for use in ["try call({ => throw copy w })", "try call({ => throw V(at: w.at) })",
                    "try call({ => try call({ => throw copy w }) })", "try once({ => throw w })",
                    "try once({ => try call({ => throw copy w }) })"] {
            #expect(g(fixed + use))
            #expect(!g(local + use))
        }
        #expect(!g(local + "var z = V(at: A.span())\ntry call({ => z = w\nthrow copy z })"))
        #expect(!g("let x = [1, 2]\nvar w = V(at: A.span())\nif x[0] == 1 { w = V(at: x.span()) }\ntry call({ => throw copy w })"))
    }

    @Test("The standard protocols are declared, and their operators are calls (§7.3)")
    func standardProtocols() {
        let p = "struct D { let n: Int }\nderive(Eq) for D\nstruct W { let n: Int }\nextension W: Eq { func eq(_ o: W) -> Bool { true } }\n"
        #expect(accepted(p + "@nopanic func f(_ a: Int, _ d: D) -> Bool { a.compare(a) == Ordering.less && a.eq(a) && d.eq(d) && d == d }"))
        #expect(!accepted(p + "@nopanic func f(_ w: W) -> Bool { w == w }"))
        #expect(!accepted(p + "@nopanic func f(_ w: W?) -> Bool { w == w }"))
        #expect(!accepted(p + "@nopanic func f[T: Eq](_ a: T) -> Bool { a == a }"))
        #expect(!accepted("struct R { let n: Int }\nderive(Ord) for R"))
        #expect(accepted("struct R { let n: Int }\nderive(Ord) for R\nderive(Eq) for R"))
        #expect(!accepted("func f[T: Ord](_ a: T) {}\nfunc g(_ a: (Int, Int)) { f(a) }"))
        #expect(!accepted("func g(_ x: Float64) { _ = x.compare(x) }"))
    }

    @Test("Each `some` inside a parameter is a type of its own (§7.3)")
    func parameterHiddenTypes() {
        let q = "some P & Discardable & Escapable"
        let p = "protocol P {}\nstruct A {}\nextension A: P {}\nstruct B {}\nextension B: P {}\nstruct W[T] { let v: T }\n"
        #expect(!accepted(p + "func g(_ a: inout (\(q))?, _ b: sink (\(q))?) { a = b }"))
        #expect(!accepted(p + "func g(_ a: inout (\(q))?) { a = A() }"))
        #expect(!accepted(p + "func g(_ a: inout [2](\(q)), _ b: sink [2](\(q))) { a = b }"))
        #expect(!accepted(p + "func g(_ a: inout W[\(q)], _ b: sink W[\(q)]) { a = b }"))
        #expect(!accepted(p + "func g(_ a: inout (\(q))?) { var x: (\(q))? = A()\n a = x }"))
        #expect(!accepted(p + "func t[T](_ x: T, _ y: T) {}\nfunc g(_ a: (\(q))?, _ b: (\(q))?) { t(a, b) }"))
        #expect(!accepted(p + "func g(_ f: nonescaping ((\(q))?) -> Unit) {}"))
        #expect(accepted(p + "func g(_ a: inout (\(q))?, _ b: sink (\(q))?) {}\nfunc f() { var x: A? = A()\n var y: B? = B() }"))
        #expect(accepted(p + "func h(_ a: sink (\(q))?) {}\nfunc g(_ a: sink (\(q))?) { h(a) }\nfunc f(_ x: sink A?) { g(x) }"))
        #expect(accepted(p + "func h(_ a: sink [2](\(q))) {}\nfunc g(_ a: sink [2](\(q))) { h(a) }\nfunc f() { g([A(), A()]) }"))
        let id = p + "func id(_ x: sink \(q)) -> \(q) { x }\n"
        #expect(accepted(id + "func f() { var x = id(A())\n x = id(A()) }"))
        #expect(!accepted(id + "func f() { var x = id(A())\n x = id(B()) }"))
        #expect(!accepted(id + "func f() { let g = id\n var x = g(A())\n x = g(B()) }"))
        #expect(!accepted(p + "func r(_ x: sink \(q), _ n: Int) -> \(q) { if n == 0 { return x }\n return r(B(), n - 1) }"))
        #expect(accepted(p + "func r(_ x: sink \(q), _ n: Int) -> \(q) { if n == 0 { return A() }\n return r(B(), n - 1) }"))
    }

    @Test("Defaults inside closures and inside defaults count")
    func nestedDefaults() {
        let log = "struct Log {}\nfunc say() using Log -> Int { 1 }\nfunc a(_ x: Int = say()) using Log -> Int { x }\nfunc b(_ y: Int = a()) -> Int { y }\n"
        #expect(!accepted(log + "func f() { _ = b() }"))
        #expect(!accepted(log + "func each(_ g: nonescaping fn()) { g() }\nfunc f() { each({ _ = a() }) }"))
        #expect(!accepted("func r(_ x: Int = r()) -> Int { x }\nfunc f() { _ = r() }"))
    }

    @Test("A protocol's default body gets the flow checks of any body")
    func defaultBodyFlow() {
        #expect(!accepted("comptime func eat[T: Discardable](_ x: sink T) {}\nunique struct T { let x: Int }\nprotocol W { comptime func b() { let t = T(x: 1)\n eat[T](t)\n eat[T](t) } }"))
        #expect(!accepted("protocol W { comptime func b() -> Int { let x: Int\n x } }"))
    }

    @Test("A reflective default reads fields of `Self`, and moves or assigns none it may not")
    func reflectedFields() {
        let dup = "protocol Dup { comptime func dup() -> Self { Self.make({ f => self[f] }) } }\n"
        #expect(!accepted(dup + "unique struct T { let x: Int }\nstruct P { let t: T }\nderive(Dup) for P"))
        #expect(accepted(dup + "struct P { let a: Int }\nderive(Dup) for P"))
        #expect(!accepted("protocol W { comptime func b(_ o: Q) { for f in Type.of(Self).fields { let x = o[f] } } }\nstruct Q { let z: Bool }\nstruct P { let a: Int }\nderive(W) for P"))
        #expect(!accepted("protocol W { comptime inout func z() { for f in Type.of(Self).fields { self[f] = 0 } } }\nstruct P { let a: Int }\nderive(W) for P"))
    }

    @Test("A `derive` is checked wherever its type and protocol are written")
    func deriveOrder() {
        let zero = "protocol Zero { comptime static func zero() -> Self { Self.make({ f => 0 }) } }\n"
        #expect(!accepted(zero + "derive(Zero) for B\nstruct B { let x: Bool }"))
        #expect(!accepted("derive(Zero) for B\nstruct B { let x: Bool }\n" + zero))
    }

    @Test("`copy` works on a view struct with nothing move-only in it")
    func copyViewStruct() {
        #expect(accepted("nonescaping struct C { var r: Span[Int]; var n: Int }\nfunc f() { var x = 1\n let a = C(r: Span.of(x), n: 2)\n let b = copy a }"))
        #expect(!accepted("unique struct U { let n: Int }\nstruct C { let u: U }\nfunc f() { let a = C(u: U(n: 1))\n let b = copy a }"))
    }

    @Test("A view reached through a `Span` field is not tied to the struct")
    func throughSpanField() {
        #expect(accepted("nonescaping struct C { var r: Span[Int] }\nfunc f() -> Int { var x = 1\n var h = C(r: Span.of(x))\n let v = Span.of(h.r[0])\n var y = 2\n h.r = Span.of(y)\n v[0] }"))
    }

    @Test("A field is assigned while another has been moved out")
    func assignBesideMoved() {
        #expect(accepted("nonescaping struct X { var r: Span[Int]; var m: MutSpan[Int] }\nfunc take(_ m: sink MutSpan[Int]) {}\nfunc f() { var a = 1\n var b = 2\n var c = 3\n var x = X(r: Span.of(a), m: MutSpan.of(&b))\n take(x.m)\n x.r = Span.of(c) }"))
    }

    @Test("A branch that returns gives the other no expected type")
    func neverBranch() {
        #expect(accepted("func m() -> Bool { true }\nfunc f() {\n if m() { return } else {\n  if m() { } else { _ = 1 }\n }\n let v = 1\n _ = v\n}"))
    }

    @Test("`m[0] = m[0].take()` through a MutSpan is allowed")
    func takeThroughView() {
        #expect(accepted("func f(_ m: inout MutSpan[L?]) { m[0] = m[0].take() }"))
    }

    @Test("A block binds a name once", arguments: [
        "func f() { let a = 1\n var a = 2 }",
        "func f() { let (a, a) = (1, 2) }",
        "func f(_ n: Int) { let n = n }",
        "func f(_ o: Int?) { if let x = o { let x = 1 } }",
        "func f() { for i in 0..<3 { let i = 1 } }",
    ])
    func boundTwice(_ program: String) {
        #expect(!accepted(program))
    }

    @Test("An inner block may bind a name again, and `_` binds nothing", arguments: [
        "func f(_ n: Int, _ c: Bool) { if c { let n = 2 } }",
        "func f() { let _ = 1\n let _ = 2 }",
    ])
    func hidden(_ program: String) {
        #expect(accepted(program))
    }

    @Test("A field that holds no view is borrowed without what its struct views")
    func plainFieldBorrow() {
        #expect(accepted("nonescaping struct H { var own: Int; var rest: Span[Int] }\nfunc t(_ a: inout Int, _ b: inout Int) {}\nfunc f() { var x = 1\n var h = H(own: 2, rest: Span.of(x))\n t(&h.own, &x) }"))
    }

    @Test("Generic arguments are checked for kind, refinement and `nil`", arguments: [
        "protocol P[T] { func a() -> T }\nprotocol Q: P[Int] {}\nstruct A {}\nextension A: P[Bool] { func a() -> Bool { true } }\nextension A: Q {}",
        "func t[T](_ a: T) {}\nfunc g() { t(nil) }",
        "struct A[const N: Int] {}\nfunc g(_ a: A[true]) {}",
        "struct B[T] {}\nfunc g(_ a: B[3]) {}",
        "struct A[const N: UInt8] {}\nfunc g(_ a: A[300]) {}",
        "extension A { func p() -> Int { 1 } }\nstruct A { var p: Int }",
    ])
    func genericArguments(_ program: String) {
        #expect(!accepted(program))
    }

    @Test("An extension may be written before its type")
    func extensionFirst() {
        #expect(accepted("extension A { func p() -> Int { 1 } }\nstruct A {}\nfunc g() -> Int { A().p() }"))
    }

    @Test("Arguments are inferred from all of a constructor", arguments: [
        "enum Opt[T] { case has(T), empty }\nstruct Two[T] { var x: T; var y: T }\nfunc g(_ n: UInt8) { let o = Two(x: Opt.empty, y: Opt.has(n)) }",
        "protocol Log { func log() }\nstruct Job[using C] { let run: fn() using C -> Unit }\nfunc hello() using Log { Log.log() }\nfunc g() using Log { let j = Job(run: hello)\n j.run() }",
        "struct Job[using C] { let run: fn() using C -> Unit }\nfunc make[using C](_ r: fn() using C -> Unit) -> Job[using (C)] { Job(run: r) }",
        "protocol P[T] where T: Eq { func a() -> T }\nfunc g[T: Discardable, S: P[T]](_ s: S) -> Bool { s.a() == s.a() }",
    ])
    func constructorInference(_ program: String) {
        #expect(accepted(program))
    }

    @Test("Arms are compared by value, however written", arguments: [
        "func f(_ s: StrConst) { match s { case \"A\": () case \"\\x41\": () default: () } }",
        "func f(_ n: UInt8) { match n {\n case b'A': ()\n case 65: ()\n default: () } }",
        "func f(_ n: UInt128) { match n {\n case 0x1_0000_0000_0000_0000: ()\n case 18446744073709551616: ()\n default: () } }",
    ])
    func sameValue(_ program: String) {
        #expect(!accepted(program.replacingOccurrences(of: ": () case", with: ": ()\n case").replacingOccurrences(of: ": () default", with: ": ()\n default")))
    }

    @Test("Known `nil` goes with a value into and out of aggregates", arguments: [
        "struct S { var a: L? }\nstruct O { var s: S }\nfunc f() { var o = O(s: S(a: nil)) }",
        "struct S { var a: L? }\nfunc f() { var t: [2]S = [S(a: nil), S(a: nil)] }",
        "struct S { var a: L? }\nfunc f() { var t = (S(a: nil), 2) }",
        "struct S { var a: L? }\nfunc f() { let t = S(a: nil)\n let S(a: q) = t }",
        "linear struct T { var a: L?; var n: Int }\nfunc f() { let t = T(a: nil, n: 1)\n let T(a: a, n: _) = t }",
    ])
    func knownNilParts(_ program: String) {
        #expect(accepted(program))
    }

    @Test("A protocol's default calls what the protocol states", arguments: [
        "protocol W { comptime func a() -> Int { 1 }\n comptime func b() -> Int { self.a() + 1 } }\nstruct P {}\nderive(W) for P",
        "protocol W { comptime static func a() -> Int { 1 }\n comptime static func b() -> Int { Self.a() + 1 } }\nstruct P {}\nderive(W) for P",
    ])
    func selfInDefaults(_ program: String) {
        #expect(accepted(program))
    }

    @Test("A span being split is not read by the argument", arguments: [
        "s.split(at: s[0])", "s.chunks(s.count)",
    ])
    func splitArgument(_ call: String) {
        #expect(!accepted("func f(_ s: inout MutSpan[Int]) { var x = \(call) }"))
    }

    @Test("A threadbound value given to a `some` parameter that is held across a suspension")
    func threadboundSome() {
        let base = "protocol P { func get() -> Int }\n@threadbound unique struct G { private let seal: UInt8\n deinit {} }\nextension G: P { func get() -> Int { 1 } }\nstruct A { let v: Int }\nextension A: P { func get() -> Int { self.v } }\nfunc tick() using Suspend { Fiber.pause() }\nfunc hold(_ a: sink some P & Discardable & Escapable) using Suspend { tick() }\n"
        #expect(!accepted(base + "func f() using Suspend { hold(G(seal: 0)) }"))
        #expect(!accepted(base + "func mid(_ a: sink some P & Discardable & Escapable) using Suspend { hold(a) }\nfunc f() using Suspend { mid(G(seal: 0)) }"))
        #expect(accepted(base + "func f() using Suspend { hold(A(v: 1)) }"))
    }

    @Test("A suspending closure's frame counts where it is lent to a call")
    func closureStack() {
        let base = "func tick() using Suspend -> Int { Fiber.pause()\n 1 }\nfunc big() using Suspend -> Int { var a: [100000]UInt8 = [0; 100000]\n _ = tick()\n a.count }\nprotocol W { @stack(max: 64) func go() using Suspend -> Int }\nstruct Z {}\nfunc each(_ f: nonescaping () using Suspend -> Int) using Suspend -> Int { f() }\n"
        #expect(!accepted(base + "extension Z: W { func go() using Suspend -> Int { each({ big() }) } }"))
        #expect(accepted(base + "extension Z: W { func go() using Suspend -> Int { each({ tick() }) } }"))
    }

    @Test("`Self` in a protocol default is not discardable unless the protocol says so")
    func sinkSelfDefault() {
        #expect(!accepted("protocol W { comptime sink func close() { } }"))
        #expect(accepted("protocol W: Discardable { comptime sink func close() { } }"))
        #expect(accepted("protocol W { comptime func look() { } }"))
    }

    @Test("A named constant covers nothing, of whatever type (§6.2)")
    func constantArm() {
        let head = "const A: StrConst = \"a\"\nconst one: Int = 1\nstruct S { const K: Int = 3 }\n"
        #expect(accepted(head + "func f(_ s: StrConst) -> Int { match s {\ncase A: 1\ncase \"a\": 2\ndefault: 0 } }"))
        #expect(accepted(head + "func f(_ n: Int) { match n {\n case one: ()\n case 1: ()\n default: () } }"))
        #expect(accepted(head + "func f(_ n: Int) { match n {\n case S.K: ()\n case 3: ()\n default: () } }"))
    }

    @Test("Elements move between the pieces of a parameter, and nothing shorter goes in")
    func sortSplit() {
        #expect(accepted("func w(_ s: inout MutSpan[Str]) { var (l, r) = s.split(at: 1)\n r[0] = l[0] }"))
        #expect(!accepted("func w(_ s: inout MutSpan[Str], _ t: inout MutSpan[Str]) { var (l, r) = s.split(at: 1)\n r[0] = t[0] }"))
        #expect(!accepted("func w(_ s: inout MutSpan[Span[Int]]) { var a: [2]Int = [1, 2]\n var (l, r) = s.split(at: 1)\n r[0] = Span.of(a[0]) }"))
    }

    @Test("A protocol's bound may name its own parameter, and a `dyn` field copies")
    func selfBoundAndDyn() {
        #expect(accepted("protocol P[T: P[T]] { func f() -> Int }"))
        #expect(accepted("protocol P { func f() -> Int }\nnonescaping struct S { let d: dyn P }\nfunc g(_ s: S) { let t = copy s\n _ = t }"))
    }

    @Test("A conformance gives a protocol only arguments that meet its parameters' bounds")
    func protocolParameterBounds() {
        let base = "protocol P[T: Eq] { func get() -> Int }\nstruct B[X] {}\n"
        #expect(!accepted(base + "extension[X] B[X]: P[X] { func get() -> Int { 1 } }"))
        #expect(accepted(base + "extension[X: Eq] B[X]: P[X] { func get() -> Int { 1 } }"))
        #expect(accepted("protocol Q[X] {}\nstruct W[T, S: Q[T]] {}"))
    }

    @Test("No part of a value that was moved away can be assigned")
    func assignAfterMove() {
        #expect(!accepted("func f() { var v = L(id: 1)\n eat(v)\n v.id = 1 }"))
        #expect(!accepted("unique struct N { var a: Int }\nfunc take(_ n: sink N) {}\nfunc f() { var v = N(a: 1)\n take(v)\n v.a = 1 }"))
        #expect(accepted("func f() { var v = L(id: 1)\n eat(v)\n v = L(id: 2)\n v.id = 3\n eat(v) }"))
    }

    @Test("A consuming loop over elements that need no consuming may be left early")
    func leaveSinkLoop() {
        #expect(accepted("func f(_ a: sink [3]Int) { for x in sink a { if x == 1 { break } } }"))
        #expect(accepted("func f(_ a: sink [3]Int) { for x in sink a { if x == 1 { return } } }"))
        #expect(!accepted("func f(_ a: sink [3]L) { for x in sink a { eat(x)\n break } }"))
    }

    @Test("An error set written in an expression's brackets is one")
    func errorSetInExpression() {
        #expect(accepted("nonescaping struct V { var at: Span[Int] }\nfunc f() { let r: Result[Int, Int | V] = Result[Int, Int | V].ok(1)\n _ = r }"))
    }

    @Test("A view in an element of a `sink` array may be written through, one in a `let` may not")
    func sinkArrayOfViews() {
        #expect(accepted("func f(_ a: sink [3]MutSpan[Int]) { a[1][0] = 1 }"))
        #expect(!accepted("func f(_ a: [3]MutSpan[Int]) { a[1][0] = 1 }"))
        #expect(!accepted("func f(_ x: sink MutSpan[Int]) { let a: [1]MutSpan[Int] = [x]\n a[0][0] = 1 }"))
    }

    @Test("A `Result` over an error set copies when its parts do")
    func copyResultOfSet() {
        #expect(accepted("nonescaping struct V { var at: Span[Int] }\nfunc f(_ r: Result[Unit, Int | V]) { let s = copy r\n _ = s }"))
    }

    @Test("Read-only views nested in a `MutSpan` move between its elements")
    func nestedReadOnlyElements() {
        #expect(accepted("func f(_ a: inout MutSpan[Span[MutSpan[Span[Int]]]]) { a[0] = copy a[1] }"))
    }

    @Test("Writing one element of a view leaves a loan on another's field alone")
    func disjointElementWrite() {
        let base = "struct S { var a: Int; var b: Int }\n"
        #expect(accepted(base + "func f(_ s: sink MutSpan[S]) { var v = MutSpan.of(&s[0].a)\n s[1].b = 2\n v[0] = 1 }"))
        #expect(!accepted(base + "func f(_ s: sink MutSpan[S]) { var v = MutSpan.of(&s[0].a)\n s[1].a = 2\n v[0] = 1 }"))
    }

    @Test("An array assigned a literal of `nil`s holds nothing")
    func assignNilArray() {
        #expect(accepted("func f() { var a: [3]L? = [nil, nil, nil]\n a = [nil, nil, nil] }"))
        #expect(!accepted("func f() { var a: [2]L? = [nil, nil]\n a = [L(id: 1), nil] }"))
    }

    @Test("`try!` may panic on a `linear` error, which discards nothing")
    func forceLinearError() {
        #expect(accepted("func f() throws(L) {}\nfunc g() { try! f() }"))
        #expect(!accepted("func f() throws(L) {}\nfunc g() { _ = try? f() }"))
    }

    @Test("A member of an error set goes into a `Result` over the set")
    func memberIntoSet() {
        let base = "struct A {}\nstruct B {}\nfunc take(_ x: sink Result[Int, A | B]) {}\n"
        #expect(accepted(base + "func f() { take(.err(A()))\n let r: Result[Int, A | B] = .err(B())\n take(r) }"))
        #expect(!accepted(base + "func f() { take(.err(1)) }"))
    }

    @Test("An error that holds no view carries no loan out through `try`")
    func escapableErrorCarriesNothing() {
        let base = "nonescaping struct V { var at: Span[Int] }\nfunc f(_ m: sink MutSpan[Int]) throws(Int) -> Int { 1 }\n"
        #expect(accepted(base + "func g() throws(Int | V) { var y: [2]Int = [1, 2]\n let z = try f(y.mutSpan())\n _ = z }"))
    }

    @Test("A generic struct of a bounded parameter has the marker the bound states")
    func markerThroughStruct() {
        let base = "struct Box[T] { let v: T }\n"
        #expect(accepted(base + "func need[T: Trivial](_ x: T) {}\nfunc f[T: Trivial](_ x: T) { need(Box(v: copy x)) }"))
        #expect(accepted(base + "func need[T: Copyable & Discardable & Escapable](_ x: T) {}\nfunc f[T: Copyable & Discardable & Escapable](_ x: T) { need(Box(v: copy x)) }"))
        #expect(!accepted(base + "func need[T: Trivial](_ x: T) {}\nfunc f[T: Discardable & Escapable](_ x: sink T) { need(Box(v: x)) }"))
    }

    @Test("Only `true` and `false` cover a `Bool`, and a repeated alternative is unreachable")
    func boolCoverage() {
        let base = "const ON: Bool = true\nconst OFF: Bool = false\n"
        #expect(accepted(base + "func f(_ b: Bool) { match b {\n case true: {}\n case false: {} } }"))
        #expect(!accepted(base + "func f(_ b: Bool) { match b {\n case ON: {}\n case OFF: {} } }"))
        #expect(!accepted(base + "func f(_ b: Bool) { match b {\n case true: {}\n case false: {}\n case ON: {} } }"))
        #expect(!accepted("func f(_ n: Int) { match n {\n case 1 | 1: {}\n default: {} } }"))
        #expect(accepted("func f(_ n: Int) { match n {\n case 1 | 2: {}\n default: {} } }"))
    }

    @Test("A thrown error cannot view a temporary that the way out destroys")
    func errorViewsTemporary() {
        let base = "struct Table { let n: Int\n deinit {} }\nnonescaping struct Bad { let at: Span[Int] }\nfunc make() -> Table { Table(n: 1) }\nfunc parse(_ t: Table) throws(Bad) { throw Bad(at: Span.of(t.n)) }\nfunc log(_ x: Int) {}\n"
        #expect(!accepted(base + "func f() { do { try parse(make()) } catch let e { log(e.at[0]) } }"))
        #expect(!accepted(base + "func f() { do { try parse(make()) } catch Bad(let e) { log(e.at[0]) } }"))
        #expect(!accepted(base + "func f() throws(Bad) { try parse(make()) }"))
        #expect(!accepted(base + "func f() throws(Bad) { throw Bad(at: Span.of(make().n)) }"))
        #expect(accepted(base + "func f() { let t = make()\n do { try parse(t) } catch let e { log(e.at[0]) } }"))
    }

    @Test("A loop over chunks owns each, so it may write through it (§7.5)")
    func ownedLoopVariable() {
        #expect(accepted("func f(_ xs: inout MutSpan[Int]) { var parts = xs.chunks(4)\n for part in parts { part[0] = 0 }\n for part in xs.chunks(2) { part[0] = 1 } }"))
        #expect(!accepted("func f(_ xs: inout MutSpan[Int]) { for part in xs.chunks(2) { part = xs } }"))
        #expect(!accepted("func f(_ xs: sink MutChunks[Int]) { for part in xs { part[0] = 1 } }"))
    }

    @Test("Bounds no type can meet are refused, and `some` is not a field's type (§7.3)")
    func writtenBounds() {
        let base = "protocol Store[T] { func get() -> T }\nprotocol Flags: Store[Bool] {}\n"
        #expect(accepted(base + "func one[S: Flags & Store[Bool]](_ s: S) {}"))
        #expect(!accepted(base + "func two[S: Flags & Store[Int]](_ s: S) {}"))
        #expect(!accepted(base + "func two[S: Store[Int] & Store[Bool]](_ s: S) {}"))
        #expect(!accepted(base + "func two(_ s: some Store[Int] & Store[Bool]) {}"))
        #expect(!accepted("protocol Named { func id() -> Int }\nstruct Held { let v: some Named }"))
        #expect(!accepted("protocol Named { func id() -> Int }\nenum Held { case one(some Named) }"))
    }

    @Test("Instantiation without end is refused (§7.2)")
    func endlessInstantiation() {
        let base = "struct Box[T] { let v: T }\n"
        #expect(accepted(base + "func grow[T](_ n: Int) { if n > 0 { grow[T](n - 1) } }\nfunc f() { grow[Int](3) }"))
        #expect(!accepted(base + "func grow[T](_ n: Int) { if n > 0 { grow[Box[T]](n - 1) } }\nfunc f() { grow[Int](3) }"))
        #expect(!accepted("func grow[const N: Int](_ n: Int) { if n > 0 { grow[N + 1](n - 1) } }\nfunc f() { grow[1](3) }"))
    }

    @Test("A large operand is borrowed until the operator is applied (§5.6)")
    func largeOperand() {
        let base = "func change(_ b: inout [32]Int) -> [32]Int { b[0] = 2\n copy b }\n"
        #expect(accepted(base + "func f() { var a = [1; 32]\n let after = change(&a)\n _ = a == after }"))
        #expect(!accepted(base + "func f() { var a = [1; 32]\n _ = a == change(&a) }"))
    }

    @Test("Literals take the expected type first, and the same default in any order (§7.2)")
    func literalInference() {
        let base = "struct Box[T] { let v: T }\nfunc both[T: Copyable & Discardable & Escapable](_ a: T, _ b: T) -> T { copy a }\n"
        #expect(accepted(base + "func bytes() -> Box[Box[UInt8]] { Box(v: Box(v: 1)) }"))
        #expect(accepted(base + "func f() { let x = both(1, 2.5)\n let y = both(2.5, 1)\n let s: Float64 = x + y\n _ = s }"))
    }

    @Test("Elements of a local array of views may be copied among themselves (§5.4)")
    func copyAmongElements() {
        #expect(accepted("func f() { var a: [2]Str = [\"a\", \"b\"]\n var s = a.mutSpan()\n s[1] = s[0] }"))
        #expect(accepted("func f() { var x = 1\n var a: [2]Span[Int] = [Span.of(x), Span.of(x)]\n var (l, r) = a.mutSpan().split(at: 1)\n r[0] = l[0] }"))
        #expect(!accepted("struct H { var bytes: [4]Int\n var slots: [1]Span[Int] }\nfunc f(_ h: inout H) { var s = h.slots.mutSpan()\n s[0] = h.bytes.span() }"))
        #expect(!accepted("func f(_ out: inout Span[Int]) { var x = 1\n var a: [2]Span[Int] = [Span.of(x), Span.of(x)]\n var s = a.mutSpan()\n s[1] = s[0]\n out = a[1] }"))
        #expect(!accepted("func f() { var a: [2]Span[Int] = [[1].span(), [1].span()]\n var s = a.mutSpan()\n do { var y = 1\n s[0] = Span.of(y) }\n _ = s[0][0] }"))
    }

    @Test("A repeated `catch` clause is unreachable, and a literal is not a pattern of an Optional")
    func repeatedCatch() {
        let base = "enum Er { case a, b }\nfunc t() throws(Er) {}\n"
        #expect(accepted(base + "func f() { do { try t() } catch .a {} catch .b {} }"))
        #expect(!accepted(base + "func f() { do { try t() } catch .a {} catch .a {} catch .b {} }"))
        #expect(!accepted(base + "func f() { do { try t() } catch Er(.a) {} catch Er(.a) {} catch Er(.b) {} }"))
        #expect(!accepted(base + "func f() { do { try t() } catch Er(let x) {} catch Er(.a) {} }"))
        #expect(!accepted("func f(_ n: Int?) { match n {\n case 3: {}\n default: {} } }"))
        #expect(accepted("func f(_ n: Int?) { match n {\n case 3?: {}\n default: {} } }"))
    }

    @Test("A reflective default may call what is not `comptime` (§10)")
    func reflectiveCallsPlain() {
        let base = "func note() {}\nprotocol Show { comptime func show() { for f in Type.of(Self).fields { _ = self[f]\n note() } } }\nstruct P { let a: Int }\nderive(Show) for P\n"
        #expect(accepted(base + "func use() { let p = P(a: 1)\n p.show() }"))
        #expect(!accepted("func note() {}\ncomptime func g() { note() }"))
    }

    @Test("A temporary counts in a stack need (§12.7)")
    func temporaryStackNeed() {
        let base = "func tick() using Suspend -> Int { Fiber.pause()\n 1 }\nfunc take(_ a: [100000]UInt8, _ b: Int) {}\nprotocol W { @stack(max: 64) func go() using Suspend }\nstruct Z {}\n"
        #expect(!accepted(base + "extension Z: W { func go() using Suspend { take([0; 100000], tick()) } }"))
        #expect(accepted(base + "extension Z: W { func go() using Suspend { take([0; 100000], 1)\n _ = tick() } }"))
    }
}

extension OwnershipAuditTests {
    @Test("A closure cannot change what another of its captures views, in either order")
    func captureOfAViewAndItsSource() {
        let base = "func run(_ f: nonescaping () -> Unit) { f() }\nfunc say(_ x: Int) {}\nfunc f() { var x: [2]Int = [1, 2]\n var v = Span.of(x[0])\n "
        #expect(!accepted(base + "run({ say(v[0])\n x[0] = 9\n say(v[0]) }) }"))
        #expect(!accepted(base + "run({ x[0] = 9\n say(v[0]) }) }"))
        #expect(accepted(base + "run({ say(v[0])\n say(x[0]) })\n x[0] = 9 }"))
    }
}

extension OwnershipAuditTests {
    @Test("A lent closure stores into a captured view within that view's bound (§5.4)")
    func storeIntoACapturedView() {
        let base = "func run(_ f: nonescaping () -> Unit) { f() }\nfunc say(_ x: Int) {}\nfunc f() { var x: [2]Int = [1, 2]\n var y: [2]Int = [1, 2]\n var v = Span.of(x[0])\n "
        for body in [
            "run({ v = Span.of(x[0]) })\n say(v[0])",
            "var w = Span.of(x[0])\n run({ v = w })\n say(v[0])",
            "run({ run({ run({ v = Span.of(x[0]) }) }) })\n say(v[0])",
        ] {
            #expect(accepted(base + body + " }"), "\(body)")
        }
        for body in [
            "run({ v = Span.of(y[0]) })\n say(v[0])",
            "run({ var z: [2]Int = [1, 2]\n v = Span.of(z[0]) })\n say(v[0])",
            "var w = Span.of(y[0])\n run({ v = w })",
            "var w = Span.of(x[0])\n run({ w = Span.of(y[0])\n v = w })",
            "run({ v = Span.of(x[0]) })\n x[0] = 3\n say(v[0])",
            "run({ run({ v = Span.of(y[0]) }) })",
            "run({ v = Span.of(x[0])\n x[0] = 2 })",
        ] {
            #expect(!accepted(base + body + " }"), "\(body)")
        }
    }
}

extension OwnershipAuditTests {
    @Test("What a read loop binding reaches through its view outlives the binding")
    func viewThroughALoopBinding() {
        let base = "func say(_ x: Int) {}\nfunc f(_ a: inout [3]MutSpan[Span[Int]]) { var x: [1]Int = [1]\n var v = a[0][0]\n for e in a { v = Span.of(e[0][0]) }\n "
        #expect(accepted(base + "say(v[0]) }"))
        #expect(!accepted(base + "a[0][0] = Span.of(x[0])\n say(v[0]) }"))
        let local = "func say(_ x: Int) {}\nfunc f() { var y: [1]Int = [1]\n var v = Span.of(y[0])\n "
        let loop = "var x: [1]Int = [1]\n var a: [1]MutSpan[Int] = [MutSpan.of(&x[0])]\n for e in a { v = Span.of(e[0]) }\n "
        #expect(!accepted(local + loop + "a[0][0] = 4\n say(v[0]) }"))
        #expect(!accepted(local + "if true { " + loop + "}\n say(v[0]) }"))
    }
}

extension OwnershipAuditTests {
    @Test("A closure captures the place it names, not the whole variable (§7.4)")
    func capturedPlace() {
        let base = "nonescaping struct X { var r: Span[Int]\n var m: MutSpan[Span[Int]] }\nfunc say(_ x: Int) {}\nfunc run(_ x: sink X, _ f: nonescaping () -> Unit) { f() }\n"
        #expect(accepted(base + "func f(_ a: sink X, _ b: Span[Int]) { run(X(r: b, m: a.m), { say(a.r[0]) }) }"))
        #expect(!accepted(base + "func f(_ a: sink X, _ b: Span[Int]) { run(X(r: b, m: a.m), { say(a.m[0][0]) }) }"))
    }
}

extension OwnershipAuditTests {
    @Test("`put` looks at the slot, so it uses what the slot holds (§5.5)")
    func putUsesTheSlot() {
        let gone = "func f() { var v: Span[Int]? = nil\n if true { var x = 1\n v.put(Span.of(x)) }\n var y = 1\n "
        #expect(!accepted(gone + "v.put(Span.of(y)) }"))
        #expect(accepted(gone + "v = nil\n v.put(Span.of(y)) }"))
    }
}

extension OwnershipAuditTests {
    @Test("An escaping closure captures the place its body names (§7.4)")
    func escapingCapturedPlace() {
        let base = "struct P { var u: U\n var w: U }\nfunc see(_ u: U) {}\nfunc keep[F: () -> Unit](_ f: sink F) { f() }\n"
        #expect(accepted(base + "func f(_ p: sink P) { keep({ see(p.u) })\n eatU(p.w) }"))
        #expect(!accepted(base + "func f(_ p: sink P) { keep({ see(p.u) })\n see(p.u) }"))
        #expect(!accepted(base + "func f(_ p: P) { keep({ see(p.u) }) }"))
        #expect(!accepted("func keep[F: () -> Unit](_ f: sink F) { f() }\nfunc see(_ u: U) {}\nfunc f(_ i: Int) { var a: [2]U = [U(n: 1), U(n: 2)]\n keep({ see(a[i]) })\n see(a[0]) }"))
    }
}

extension OwnershipAuditTests {
    @Test("`put` into a slot beside a part that was moved (§5.7)")
    func putBesideAMovedPart() {
        let base = "unique struct Two { var l: U\n var r: U? }\n"
        #expect(accepted(base + "func f(_ s: sink Two) { var v = s\n eatU(v.l)\n v.r.put(U(n: 1)) }"))
        #expect(accepted(base + "func f(_ s: sink Two) { var v = s\n eatU(v.l)\n _ = v.r.replace(U(n: 1)) }"))
        #expect(!accepted(base + "func f(_ s: sink Two) { var v = s\n let w = v\n v.r.put(U(n: 1)) }"))
        #expect(!accepted(base + "func f(_ s: sink Two) { var v = s\n if let u = v.r { eatU(u) }\n v.r.put(U(n: 1)) }"))
    }
}
