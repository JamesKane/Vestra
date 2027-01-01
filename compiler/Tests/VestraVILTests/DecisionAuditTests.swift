import Testing
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
import VestraVIL

/// Every error of a program, each string of `files` being one file of it.
private func diagnose(files: [String]) -> [String] {
    let sm = SourceManager()
    let diags = DiagnosticEngine()
    let asts = files.enumerated().map { index, content in
        Parser.parse(file: sm.file(for: sm.addFile(path: "test\(index).vst", content: content)), diagnostics: diags)
    }
    let typed = checkProgram(libFiles: [], sourceFiles: asts, diagnostics: diags)
    if !diags.hasErrors { _ = ComptimeEvaluator(program: typed, diagnostics: diags).runAll() }
    if !diags.hasErrors {
        VILVerifier(program: typed, diagnostics: diags).verifyAll(VILBuilder(program: typed, diagnostics: diags).buildAll())
    }
    return diags.diagnostics.filter { $0.severity == .error }.map(\.message)
}

private func diagnose(_ body: String) -> [String] { diagnose(files: ["module t\n\(body)\n"]) }

private let linearL = "linear struct L { let v: Int }\nfunc use(_ x: sink L) { let L(v: _) = x }\n"

@Suite("Decisions on open audit questions")
struct DecisionAuditTests {
    @Test("A `case nil:` arm finds its place nil (§5.7)")
    func nilArm() {
        #expect(diagnose(linearL + "func f(x: sink L?) { var y = x\n match y { case nil: ()\n case _: use(y.take()!) } }") == [])
        #expect(diagnose(linearL + "func f(x: sink L?) { var y = x\n match y { case _: () } }").count == 1)
    }

    @Test("A struct linear by what it holds is consumed once each part is moved or nil (§5.5)")
    func emptied() {
        let holder = linearL + "struct H { var a: L?\n var b: L }\n"
        #expect(diagnose(holder + "func f(h: sink H) { var k = h\n if k.a == nil { use(k.b) } else { use(k.a.take()!)\n use(k.b) } }") == [])
        #expect(diagnose(linearL + "linear struct N { var a: L? }\nfunc f(h: sink N) { var k = h\n let x = k.a.take()\n use(x!) }").count == 1)
    }

    @Test("A short name that two imports share is ambiguous (§10)")
    func ambiguousImport() {
        let libs = ["module a.log\npublic func f() {}\n", "module b.log\npublic func f() {}\n"]
        let both = "module t\nimport a.log\nimport b.log\n"
        #expect(diagnose(files: libs + [both + "func g() { a.log.f()\n b.log.f() }\n"]) == [])
        let found = diagnose(files: libs + [both + "func g() { log.f() }\n"])
        #expect(found.count == 1 && found[0].contains("`a.log` or `b.log`"))
    }

    @Test("A constant index is inside the array (§4.1)")
    func constantIndex() {
        #expect(diagnose("func f(_ a: [4]Int) -> Int { a[3] }") == [])
        #expect(diagnose("const A: Int = 4\nfunc f(_ a: [4]Int) -> Int { a[A] }").count == 1)
        #expect(diagnose("func f(_ a: [4]Int) -> Int { a[-1] }").count == 1)
        #expect(diagnose("func f() -> Float32 { 1e100 }").count == 1)
    }

    @Test("A vector is shifted by one amount for each lane (§11)")
    func vectorShift() {
        #expect(diagnose("func f(_ a: [4]UInt32, _ n: [4]UInt8) -> [4]UInt32 { a.shiftedWrapping(left: n).shiftedWrapping(right: [1, 2, 3, 4]) }") == [])
        #expect(diagnose("func f(_ a: [4]UInt32, _ n: UInt32) -> [4]UInt32 { a.shiftedWrapping(left: n) }").count == 1)
        #expect(diagnose("func f(_ a: [4]UInt32, _ n: [2]UInt32) -> [4]UInt32 { a.shiftedWrapping(left: n) }").count == 1)
    }

    @Test("An enum with a raw type has `==` only by deriving it (§6.2)")
    func rawEnumEquality() {
        let e = "enum E: UInt8 { case a = 1, b = 2 }\n"
        #expect(diagnose(e + "func f(_ x: E) -> Bool { x == E.a }").count == 1)
        #expect(diagnose(e + "derive(Eq) for E\nfunc f(_ x: E) -> Bool { x == E.a }") == [])
        #expect(diagnose(e + "func f(_ x: E) -> Int { match x { case E.a: 1\n case .b: 2 } }") == [])
    }

    private static let chunked = "func take(_ a: inout MutSpan[Int], _ b: inout MutSpan[Int]) {}\nfunc f() { var x: [4]Int = [0; 4]\n var c = x.mutSpan().chunks(2)\n"

    @Test("Pieces of `chunks` stand beside each other while the array stays held (§5.3 rule 5)", arguments: [
        "var p = c.next()!\n var q = c.next()!\n take(&p, &q)\n p[0] = 1 }",
        "for piece in c { var d = piece\n d[0] = 1 }\n x[0] = 2 }",
        "var kept: MutSpan[Int]? = nil\n for piece in c { kept = piece }\n _ = kept.take() }",
    ])
    func chunkPieces(_ rest: String) {
        #expect(diagnose(Self.chunked + rest) == [])
    }

    @Test("The array is not used while a piece or the sequence is (§5.4)", arguments: [
        "var p = c.next()!\n x[0] = 1\n p[0] = 1 }",
        "x[0] = 1\n _ = c.next() }",
        "let d = x.mutSpan().chunks(2)\n _ = d.next() }",
    ])
    func chunksHoldTheArray(_ rest: String) {
        #expect(diagnose(Self.chunked + rest).count == 1)
    }

    @Test("An array length may take compile-time execution to find (§10, §11)", arguments: [
        "comptime func sq(_ x: Int) -> Int { x * x }\nconst N: Int = sq(2)\nstatic S: [N]Int = [1, 2, 3, 4]",
        "comptime func sq(_ x: Int) -> Int { x * x }\nfunc f(_ a: [sq(2)]Int) -> Int { let b: [4]Int = a\n b[0] }",
        "func f(_ a: [Int8.bitWidth]Int) -> Int { let b: [8]Int = a\n b[0] }",
        "struct S { const N: Int = 3\n var a: [S.N]UInt8 }\ncomptime { assert(Type.of(S).size == 3, \"s\") }",
        "enum E: Int8 { case a = -1, b = 0, c = 10, d = 11 }\ncomptime { assert(E.b.rawValue == 0, \"b\") }\ncomptime { assert(E.d.rawValue == 11, \"d\") }",
    ])
    func constantLengths(_ program: String) {
        #expect(diagnose(program) == [])
    }

    private static let boot = "module probe.boot\npublic capability struct Boot { private let token: Unit }\npublic func run(_ f: nonescaping () using Boot -> Unit) { with Boot = Boot(token: ()) { f() } }\n"

    @Test("A capability written with its module is its value, and cannot be moved (§8.1)", arguments: [
        "func stash() using boot.Boot -> boot.Boot { boot.Boot }",
        "func stash() using boot.Boot -> boot.Boot {\n let x = with boot.Boot = boot.Boot { boot.Boot }\n x }",
    ])
    func qualifiedCapability(_ program: String) {
        let found = diagnose(files: [Self.boot, "module t\nimport probe.boot\n" + program])
        #expect(found.count == 1 && found[0].contains("move"))
    }

    private static let sorted = "protocol Src { type Element; func get() -> Element }\nprotocol Sorted: Src where Element: Eq & Discardable & Escapable {}\n"

    @Test("Programs that were wrongly rejected", arguments: [
        "func g() -> Int { 1 }\nstatic f: fn() -> Int = { g() }",
        "func f() {\n // Safety: a test\n with RawMemory { let p: Ptr[UInt32] = Ptr.fromAddress(0x1000)\n _ = p.load() } }",
        sorted + "func f[C: Sorted](_ c: C) -> Bool { c.get() == c.get() }",
        sorted + "struct W[C: Sorted] { let c: C\n func f() -> Bool { self.c.get() == self.c.get() } }",
    ])
    func accepted(_ program: String) {
        #expect(diagnose(program) == [])
    }

    private static let errors = "struct DbError { var code: Int }\nstruct Timeout { var ms: Int }\nenum E { case a, b(Int) }\nfunc fe() throws(E) -> Int { 1 }\nfunc fd() throws(DbError | Timeout) -> Int { 1 }\n"

    @Test("Programs that were wrongly accepted", arguments: [
        errors + "func f() throws(E) -> Int { try fd().mapError({ e => E.a }) }",
        errors + "func f() -> Int { do { try fe() } catch { 0 } catch .a { 1 } }",
        errors + "func f() -> Int { do { 1 } catch { 0 } }",
        "func f() -> StrConst { \"\\xff\" }",
        // §7.4: what a closure that runs once borrows is still borrowed, and
        // what it moves out of is gone.
        "unique struct U { var n: Int; deinit {} }\nstruct P { var a: U; var b: U }\nfunc take(_ u: sink U) {}\nfunc run(_ f: sink nonescaping linear () -> Unit) { f() }\nfunc g() { var p = P(a: U(n: 1), b: U(n: 2))\n run({\n take(p.a)\n _ = p.b.n\n })\n _ = p.a.n }",
        "unique struct U { var n: Int; deinit {} }\nstruct P { var a: U; var b: U }\nfunc take(_ u: sink U) {}\nfunc run(_ f: sink nonescaping linear () -> Unit, _ u: inout U) { f() }\nfunc g() { var p = P(a: U(n: 1), b: U(n: 2))\n run({\n take(p.a)\n _ = p.b.n\n }, &p.b) }",
        "linear struct T { var n: Int }\nstruct P { var a: T; var b: T }\nfunc take(_ t: sink T) { let T(n: _) = t }\nfunc run(_ f: sink nonescaping linear () -> Unit) { f() }\nfunc g() { var p = P(a: T(n: 1), b: T(n: 2))\n run({\n take(p.a)\n _ = p.b.n\n }) }",
        "enum E: Int128 { case a = 170141183460469231731687303715884105727, b = 170141183460469231731687303715884105727 + 1 }",
        "enum E: UInt128 { case a = 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff, b = 0x1_0000_0000_0000_0000_0000_0000_0000_0000 }",
    ])
    func rejected(_ program: String) {
        #expect(diagnose(program).count == 1)
    }

    @Test("A struct pattern takes apart only a struct whose fields are all visible (§6.2)")
    func hiddenFieldPattern() {
        let lib = "module lib\npublic struct Handle { private var id: UInt32 }\n"
        let found = diagnose(files: [lib, "module t\nimport lib\nfunc f(_ h: lib.Handle) -> UInt32 { match h { case lib.Handle(..): 1 } }\n"])
        #expect(found.count == 1)
    }

    @Test("An attribute is written where its section says, with what it takes", arguments: [
        "@inline(.sometimes) func f() {}", "@visibility(.secret) func f() {}", "@inline(.always) static a: Int = 1",
        "@interrupt struct S {}", "@repr(C) enum E { case a }", "@section static a: Int = 1", "@section(3) static a: Int = 1",
        "struct S { @section(\"x\") var a: Int }", "@thread_local func f() {}", "@without func f() {}",
        "@repr(packed) static x: Int = 1", "@repr(align(Type.of(Int).size - 1)) static x: Int = 1",
    ])
    func misplacedAttribute(_ program: String) {
        #expect(diagnose(program).count == 1)
    }

    @Test("Handlers, pointer order and `if let` (§12.1, §12.3)", arguments: [
        "struct S { @interrupt func h() {} }",
        "struct F { var a: UInt }\n@interrupt func h(_ f: inout F) {}",
        "func f(_ p: MutPtr[Int], _ q: MutPtr[Int]) -> Bool { p < q }",
        "func f(_ a: Int) { if let b = a { _ = b } }",
        "func f(_ a: Int) { while let b = a { _ = b } }",
        "struct S { let f: @extern(\"pascal\") fn() -> Unit }",
        "@extern(\"C\") func g(_ a: sink Int)",
    ])
    func rejectedLowLevel(_ program: String) {
        #expect(diagnose(program).count == 1)
    }

    @Test("A large field of a packed struct takes `copy` where it is read (§6.3)")
    func packedCopy() {
        let head = "@repr(packed) struct R { var t: UInt8\n var a: [32]UInt32 }\nfunc g(_ x: [32]UInt32) {}\n"
        #expect(diagnose(head + "func f(_ r: R) { g(r.a) }").count == 1)
        #expect(diagnose(head + "func f(_ r: R) -> Int { g(copy r.a)\n for x in copy r.a { _ = x }\n r.a.count &+ r.a[1].to[Int]() }").isEmpty)
    }

    @Test("A default that suspends does so in the caller, with the earlier arguments held (§7.1, §12.7)")
    func suspendingDefault() {
        let head = "@threadbound unique struct G { let n: Int; deinit {} }\nfunc s() using Suspend -> Int { Fiber.pause()\n return 1 }\n"
        let held = head + "func g(_ a: sink G, _ n: Int = s()) {}\nfunc f() using Suspend { g(G(n: 1)) }"
        #expect(diagnose(held).count == 1)
        let later = head + "func g(_ n: Int = s(), a: sink G) {}\nfunc f() using Suspend { g(a: G(n: 1)) }"
        #expect(diagnose(later).isEmpty)
    }

    @Test("Messages name what was written", arguments: [
        ("@nopanic func f(_ g: nonescaping () -> Unit) { g() }", "`g`"),
        ("func f(_ b: Bool) { let x = if b { 1 } else { nil }\n _ = x }", "`nil`"),
        ("func f(_ b: Bool) { let x = match b { case true: 1\n case false: nil }\n _ = x }", "`nil`"),
        ("func f(_ n: Int) -> Bool { n.toChecked() == nil }", "names its target"),
    ])
    func wording(_ program: String, _ part: String) {
        let found = diagnose(program)
        #expect(found.count == 1 && found.allSatisfy { $0.contains(part) && !$0.contains("<error>") && !$0.contains("indirect") })
    }

    @Test("An `inout` argument has exactly the parameter's type, since it can be written back (§5.1)", arguments: [
        "func g(_ x: inout Int?) {}\nfunc f() { var a = 1\n g(&a) }",
        "struct S { inout func m(x: inout Int?) {} }\nfunc f(s: sink S) { var t = s\n var a = 1\n t.m(x: &a) }",
        "func g[T](_ t: T, _ x: inout T?) {}\nfunc f() { var a = 1\n g(2, &a) }",
        "func g(_ x: inout [2]Int?) {}\nfunc f() { var a = [1, 2]\n g(&a) }",
        "func g(_ x: inout (Int?, Int)) {}\nfunc f() { var a = (1, 2)\n g(&a) }",
        "func g(_ x: inout Span[Int]) {}\nfunc f() { var a = [1, 2]\n var s = a.mutSpan()\n g(&s) }",
        "func g(_ x: inout [4]Int) {}\nfunc f[const N: Int](_ y: inout [N]Int) { g(&y) }",
        "func f(_ g: nonescaping (inout Int?) -> Unit) { var a = 1\n g(&a) }",
        "func f() { var a = 1\n var s: MutSpan[Int?] = MutSpan.of(&a) }",
        "func f() { var a = [1, 2]\n var s: MutSpan[Int?] = a.mutSpan() }",
        "func g(_ x: inout Int) {}\nfunc f() { let k: fn(inout Int?) -> Unit = g }",
        "func g(_ x: Int) {}\nfunc f() { let k: fn(Int?) -> Unit = g }",
        "func take(_ h: nonescaping (inout Int) -> Unit) {}\nfunc f() { take({ x: inout Int? => x = nil }) }",
    ])
    func inoutIsExact(_ program: String) {
        #expect(diagnose(program).count == 1)
    }

    @Test("An `inout` argument of the parameter's own type, a `dyn` view or a `some` is lent (§5.1, §7.3)", arguments: [
        "func g(_ x: inout Int?) {}\nfunc f(x: inout Int?) { g(&x)\n var a: Int? = 1\n g(&a) }",
        "protocol P { func p() }\nextension Int: P { func p() {} }\nfunc g(_ x: inout dyn P) { x.p() }\nfunc h(_ x: inout some P) {}\nfunc f() { var a = 1\n g(&a)\n h(&a) }",
        "func g[T](_ t: T, _ x: inout T) {}\nfunc f() { var a: Int? = 1\n let b = 3\n g(2, &a)\n g(b, &a) }",
        "func g[const K: Int](_ x: inout [K]Int) {}\nfunc f[const N: Int](_ y: inout [N]Int) { g(&y) }\nfunc h() { var a = [1, 2]\n f(&a) }",
        "func take(_ h: nonescaping (inout Int) -> Unit) {}\nfunc f() { take({ x: inout Int => x = 1 }) }",
    ])
    func inoutLent(_ program: String) {
        #expect(diagnose(program) == [])
    }

    private static let dynP = "protocol P { func p() }\nextension Int: P { func p() {} }\nextension Str: P { func p() {} }\n"

    @Test("A `read` parameter passed by value is no place for a result to view (§5.4, §13)", arguments: [
        "func f(_ s: Span[Int]) -> Span[Span[Int]] { Span.of(s) }",
        "func f(_ s: Str) -> Span[Str] { Span.of(s) }",
        "func f(_ s: dyn P) -> Span[dyn P] { Span.of(s) }",
        "func f(_ s: Str) -> dyn P { s }",
        "func g(_ d: dyn P) -> dyn P { d }\nfunc f(_ s: Str) -> dyn P { g(s) }",
        "extension Str { func v() -> Span[Str] { Span.of(self) } }",
        "@bounded(by: s) func f(_ s: Str) -> Span[Str] { Span.of(s) }",
        "func g[T](_ x: T) -> Span[T] { Span.of(x) }\nfunc f(_ s: Str) -> Span[Str] { g(s) }",
        "func f(_ k: fn() -> Int) -> Span[fn() -> Int] { Span.of(k) }",
    ])
    func copiedParameter(_ program: String) {
        #expect(diagnose(Self.dynP + program).count == 1)
    }

    @Test("What a by-value parameter views, and the place of an `inout` one, can leave (§5.4)", arguments: [
        "func f(_ s: Str) -> Span[UInt8] { s.bytes() }",
        "func f(_ s: Str) -> Span[UInt8] { let t = s\n t.bytes() }",
        "func f(_ s: Span[Int]) -> Span[Int] { Span.of(s[0]) }",
        "func f(_ s: Span[Span[Int]]) -> Span[Int] { for e in s { return e }\n s[0] }",
        "func f(_ s: inout Str) -> Span[Str] { Span.of(s) }",
        "func f(_ m: MutSpan[Int]) -> Span[MutSpan[Int]] { Span.of(m) }",
        "func g(_ d: dyn P) -> dyn P { d }\nfunc f(_ d: dyn P) -> dyn P { g(d) }",
    ])
    func viewsPassedOn(_ program: String) {
        #expect(diagnose(Self.dynP + program) == [])
    }

    @Test("A count named by a `const` parameter is no other count (§7.2)", arguments: [
        "func q(_ x: [4]Int) {}\nfunc r[const N: Int](_ x: [N]Int) { q(x) }",
        "struct B[const N: Int] { var a: [N]Int }\nfunc q(_ x: B[4]) {}\nfunc r[const N: Int](_ x: B[N]) { q(x) }",
        "func r[const N: Int, const M: Int](_ x: [N]Int) -> [M]Int { x }",
    ])
    func countsDiffer(_ program: String) {
        #expect(diagnose(program).count == 1)
    }

    @Test("What is a named function takes only a named function (§7.3)", arguments: [
        "func f() { var k = h\n k = { y => } }",
        "func f() { let g: fn(Int) -> Unit = h\n var k = h\n k = g }",
        "func f() { let a = [h, { y: Int => }] }",
        "func f(_ b: Bool) { let k = if b { h } else { { y: Int => } } }",
    ])
    func namedOnly(_ program: String) {
        #expect(diagnose("func h(_ x: Int) {}\n" + program).count == 1)
    }

    @Test("A conformance has exactly the types its requirement writes (§7.3)", arguments: [
        "protocol P { func f() -> Int? }\nextension Int: P { func f() -> Int { 1 } }",
        "protocol P { func f(_ x: Int) }\nextension Int: P { func f(_ x: Int?) {} }",
        "protocol P { func f() -> (Int?, Int) }\nextension Int: P { func f() -> (Int, Int) { (1, 2) } }",
    ])
    func conformanceIsExact(_ program: String) {
        #expect(diagnose(program).count == 1)
    }

    @Test("An array, tuple or Optional is not converted element by element (§9)", arguments: [
        "func f() { let t = (1, 2)\n let u: (Int?, Int) = t }",
        "func f() { let t = [1, 2]\n let u: [2]Int? = t }",
        "func g(_ x: (Int?, Int)) {}\nfunc f(_ t: (Int, Int)) { g(t) }",
    ])
    func noElementwise(_ program: String) {
        #expect(diagnose(program).count == 1)
    }

    @Test("A literal takes its parts' types from its context (§9)", arguments: [
        "func f(_ a: Int) { let x: ((Int8?, Int), Int)? = ((1, a), 2)\n let y: [2]Int?? = [a, nil]\n let z: [2]Int? = [a; 2] }",
        "func g[T](_ x: (T, Int?)) {}\nstruct S[T] { var p: (T, Int?) }\nfunc f(_ a: Int) -> (Int?, Int) { g((a, a))\n let s = S(p: (a, a))\n return (a, a) }",
    ])
    func literalsSettle(_ program: String) {
        #expect(diagnose(program) == [])
    }

    private static let held = "unique struct File { var fd: Int\n deinit {} }\nstruct Holder { var file: File\n var n: Int }\nfunc eat(_ f: sink File) {}\n"

    @Test("A field is moved out of what only holds a value with a `deinit` (§5.7)", arguments: [
        "func f(_ h: sink Holder) -> Int { eat(h.file)\n h.n }",
        "func f() -> Int { let h = Holder(file: File(fd: 1), n: 2)\n eat(h.file)\n h.n }",
        "struct O { var h: Holder }\nfunc f(_ o: sink O) { eat(o.h.file) }",
    ])
    func movedFromHolder(_ program: String) {
        #expect(diagnose(Self.held + program) == [])
    }

    @Test("Nothing is moved out of a value whose type declares `deinit` (§5.7)", arguments: [
        "struct Own { var file: File\n deinit {} }\nfunc f(_ o: sink Own) { eat(o.file) }",
        "struct Own { var file: File\n deinit {} }\nstruct O { var o: Own }\nfunc f(_ o: sink O) { eat(o.o.file) }",
        "struct I { var file: File }\nstruct Own { var i: I\n deinit {} }\nfunc f(_ o: sink Own) { eat(o.i.file) }",
    ])
    func movedFromDeinit(_ program: String) {
        #expect(diagnose(Self.held + program).count == 1)
    }

    private static let rng = """
    protocol Rng { func next() -> Int }
    struct Prng { let n: Int }
    extension Prng: Rng { func next() -> Int { self.n } }
    func whole() using Rng -> Span[dyn Rng] { Span.of(Rng) }

    """

    @Test("A view of a capability's words does not leave its `with` block (§8.2)", arguments: [
        "func f(_ p: Prng) -> Span[dyn Rng] { with Rng = p { whole() } }",
        "func f(_ p: Prng) -> Span[dyn Rng] { with Rng = p { Span.of(Rng) } }",
    ])
    func wordsStay(_ program: String) {
        #expect(!diagnose(Self.rng + program).isEmpty)
    }

    @Test("A view of a capability's words is used inside its `with` block (§8.2)")
    func wordsUsed() {
        #expect(diagnose(Self.rng + "func wrap() using Rng -> Span[dyn Rng] { whole() }\nfunc f(_ p: Prng) -> Int { with Rng = p { wrap()[0].next() } }") == [])
    }

    @Test("A union initializer names exactly one field (§6.3)")
    func unionInitializer() {
        let union = "@repr(union) struct U { var a: UInt32\n var b: UInt16 }\n"
        #expect(diagnose(union + "func f() { let u = U(b: 1) }") == [])
        #expect(diagnose(union + "func f() { let u = U(a: 1, b: 1) }").count == 1)
        #expect(diagnose(union + "func f() { let u = U() }").count == 1)
    }

    private static let hashed = "struct S { var t: UInt64 }\nextension S: Hasher { @nopanic inout func write(_ b: Span[UInt8]) {}\n func finish() -> UInt64 { 0 } }\nstruct K { var n: Int }\nextension K: Eq { func eq(_ o: K) -> Bool { true } }\n"

    @Test("A provided `hash` keeps what its parts and hasher promise (§7.3)", arguments: [
        "@nopanic func f(_ n: [2]Int, _ s: inout S) { n.hash(into: &s) }",
        "extension K: Hash { @nopanic func hash[H: Hasher](into h: inout H) {} }\nstruct W { var k: K }\nderive(Eq, Hash) for W\n@nopanic func g(_ w: W, _ s: inout S) { w.hash(into: &s) }",
    ])
    func hashPromises(_ program: String) {
        #expect(diagnose(Self.hashed + program) == [])
    }

    @Test("A provided `hash` promises no more than what it calls (§7.3)", arguments: [
        "@nopanic func f[H: Hasher](_ n: Int, _ s: inout H) { n.hash(into: &s) }",
        "extension K: Hash { func hash[H: Hasher](into h: inout H) {} }\nstruct W { var k: K }\nderive(Eq, Hash) for W\n@nopanic func g(_ w: W, _ s: inout S) { w.hash(into: &s) }",
    ])
    func hashUnpromised(_ program: String) {
        #expect(diagnose(Self.hashed + program).count == 1)
    }

    @Test("A standard name is not declared again (§7.3)", arguments: [
        "struct Ordering {}", "protocol Hasher {}", "func f[Eq](_ x: Eq) {}", "typealias Clone = Int",
    ])
    func reservedNames(_ program: String) {
        #expect(!diagnose(program).isEmpty)
    }

    @Test("A built-in type's standard conformances are fixed (§7.3)", arguments: [
        "@retroactive extension Float64: Ord { func compare(_ o: Float64) -> Ordering { .equal } }",
        "func f[T: Hash](_ x: T) {}\nfunc g(_ p: Ptr[Int]) { f(p) }",
        "func f[T: Eq](_ x: T) {}\nfunc h() {}\nfunc g() { let k: fn() -> Unit = h\n f(k) }",
    ])
    func fixedConformances(_ program: String) {
        #expect(!diagnose(program).isEmpty)
    }

    @Test("`Ordering` has all four, and `== nil` needs no conformance (§7.3)")
    func standardConformances() {
        #expect(diagnose("func f[T: Ord](_ x: T) {}\nfunc i[T: Hash](_ x: T) {}\nfunc j[T: Clone](_ x: T) {}\nfunc g() { f(Ordering.less)\n i(Ordering.less)\n j(Ordering.less) }\nstruct K {}\nfunc h(_ a: K?) -> Bool { a == nil || a != nil }") == [])
    }

    @Test("A constant pattern needs `Eq` (§6.2)")
    func constantPattern() {
        let program = "struct I { let n: Int }\nconst Z: I = I(n: 0)\nfunc f(_ i: I) -> Bool { match i { case Z: true\n case _: false } }"
        #expect(diagnose(program).count == 1)
        #expect(diagnose("derive(Eq) for I\n" + program) == [])
    }

    @Test("A `@nofp` function switches no fiber (§12.7)")
    func fiberSwitches() {
        let resume = "func f(_ fiber: sink Fiber) -> Fiber? {\n // Safety: the stack is the caller's.\n with RawMemory { fiber.resume() } }"
        #expect(diagnose(resume) == [])
        #expect(diagnose("@nofp " + resume).count == 1)
        #expect(diagnose("@nofp func g() using Suspend { Fiber.pause() }").count == 1)
        #expect(diagnose("@nofp func g() using Suspend -> UInt { Fiber.stackAddress() }") == [])
    }
}

@Suite("Constant expressions")
struct ConstantExpressionTests {
    private static let a = "const A: UInt8 = 200\n"

    @Test("A constant that overflows the type it computes in is an error (§4.1)", arguments: [
        "func f() -> Int { let x: [A + 100]UInt8 = [0; 300]\n x.count }",
        "func n[const N: Int]() -> Int { N }\nfunc f() -> Int { n[A + 100]() }",
        "struct B[const N: UInt8] {}\nfunc f(_ b: B[A + 100]) {}",
        "enum E: UInt8 { case a = A + 100 }",
        "enum E: UInt8 { case a = -1 }",
        "enum E: Int64 { case a = 9223372036854775807, b }",
        "const M: Int = -9223372036854775807 - 1\nfunc f() -> Int { comptime if M / -1 > 0 { 1 } else { 2 } }",
        "const K: Int8 = (100 &+ 100) / 40\nfunc f(_ x: Int8) -> Int8 { x << K }",
        "const Z: UInt8 = 16 &* 16\n@nopanic func f(_ x: UInt8) -> UInt8 { x / Z }",
    ])
    func rejected(_ program: String) {
        #expect(!diagnose(Self.a + program).isEmpty)
    }
}
