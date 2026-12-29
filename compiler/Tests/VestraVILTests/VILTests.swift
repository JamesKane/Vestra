import Testing
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
import VestraVIL

@Suite("VestraVIL Phase 5 Safety Passes Tests")
struct VILTests {
    fileprivate func checkVIL(
        _ source: String,
        target: TargetConfig = .macOSArm64
    ) -> ([VILFunction], TypedProgram, DiagnosticEngine) {
        let sm = SourceManager()
        let diags = DiagnosticEngine()
        let fid = sm.addFile(path: "test.vst", content: source)
        let ast = Parser.parse(file: sm.file(for: fid), diagnostics: diags)
        let checker = TypeChecker(diagnostics: diags, target: target)
        let typed = checker.check(libFiles: [], sourceFiles: [ast])
        let builder = VILBuilder(program: typed, diagnostics: diags)
        let fns = builder.buildAll()
        let verifier = VILVerifier(program: typed, diagnostics: diags)
        verifier.verifyAll(fns)
        return (fns, typed, diags)
    }

    @Test("A function value bounds a result only if the result could hold it")
    func functionValueAsASource() {
        func program(_ extra: String) -> String {
            """
            module fv
            func find(_ xs: Span[Int], _ wanted: nonescaping (Int) -> Bool) -> Span[Int] { xs }
            func use() {
                var xs: [3]Int = [1, 2, 3]
                let least = 1
                let hit = find(xs.span(), { x => x > least })
                \(extra)
                let first = hit[0]
            }
            """
        }
        let (_, _, fine) = checkVIL(program(""))
        #expect(!fine.hasErrors, "\(fine.diagnostics.map(\.message))")
        let (_, _, bad) = checkVIL(program("xs[0] = 5"))
        #expect(bad.hasErrors)
    }

    @Test("@nopanic covers destructors, @bits stores and borrows of packed fields")
    func noPanicDestructionAndPackedFields() {
        let prelude = """
        module np
        unique struct Loud { let n: Int
            deinit { if self.n == 0 { panic("zero") } } }
        @repr(packed) struct Wire { var tag: UInt8
            var length: UInt32
            @bits(4) var low: UInt8
            @bits(4) var high: UInt8 }
        func bump(_ n: inout UInt32) {}
        func forget[T: Discardable](_ x: sink T) {}

        """
        let good = [
            "@nopanic func f(_ v: sink Loud) -> Loud { let w = v\n w }",
            "@nopanic func f(_ w: inout Wire, _ v: UInt8) { w.low = v & 0xF\n w.high = v >> 4 }",
            "func f(_ w: Wire) -> UInt32 { w.length }",
        ]
        let bad: [(String, DiagnosticTag)] = [
            ("@nopanic func f(_ v: sink Loud) {}", .noPanicViolation),
            ("@nopanic func f(_ slot: inout Loud, _ v: sink Loud) { slot = v }", .noPanicViolation),
            ("@nopanic func f(_ w: inout Wire, _ v: UInt8) { w.low = v }", .noPanicViolation),
            ("func f(_ w: inout Wire) { w.low = 16 }", .typeMismatch),
            ("func f(_ w: inout Wire) { bump(&w.length) }", .misalignedBorrow),
        ]
        for body in good {
            let (_, _, diags) = checkVIL(prelude + body)
            #expect(!diags.hasErrors, "\(body): \(diags.diagnostics.map(\.message))")
        }
        for (body, tag) in bad {
            let (_, _, diags) = checkVIL(prelude + body)
            #expect(diags.diagnostics.contains { $0.tag == tag }, "\(body)")
        }
    }

    @Test("A stack budget rejects what no build could fit in it")
    func stackBudgetLowerBound() {
        let prelude = """
        module sb
        func tick() using Suspend { Fiber.pause() }
        protocol Store { @stack(max: 256) func save() using Suspend }
        struct D {}

        """
        func impl(_ body: String) -> String {
            "extension D: Store { func save() using Suspend { \(body) } }"
        }
        let good = [
            impl("tick()"),
            impl("var b: [4096]UInt8 = [0; 4096]\n _ = b[0]\n tick()"),
            impl("var b: [64]UInt8 = [0; 64]\n tick()\n _ = b[0]"),
        ]
        let bad = [
            impl("var b: [4096]UInt8 = [0; 4096]\n tick()\n _ = b[0]"),
            "func deep() using Suspend { var b: [300]UInt8 = [0; 300]\n tick()\n _ = b[0] }\n" + impl("deep()"),
        ]
        for body in good {
            let (_, _, diags) = checkVIL(prelude + body)
            #expect(!diags.hasErrors, "\(body): \(diags.diagnostics.map(\.message))")
        }
        for body in bad {
            let (_, _, diags) = checkVIL(prelude + body)
            #expect(diags.diagnostics.contains { $0.tag == .stackBudget }, "\(body)")
        }
    }

    @Test("No @threadbound value is live across a suspending call")
    func threadboundAcrossSuspension() {
        let prelude = """
        module tb
        @threadbound unique struct Guard { private let seal: UInt8
            deinit {} }
        @threadbound struct Core { let n: Int
            let bytes: [8]UInt8 }
        func lock() -> Guard { Guard(seal: 0) }
        func done(_ g: sink Guard) {}
        func tick() using Suspend { Fiber.pause() }
        func count(_ s: Span[UInt8]) -> Int { s.count }
        func hold[T](_ v: sink T) using Suspend -> T { tick()
            v }
        func mid[U](_ v: sink U) using Suspend -> U { hold(v) }

        """
        let good = [
            "func f() using Suspend { if true { let g = lock() }\n tick() }",
            "func f() using Suspend { let g = lock()\n done(g)\n tick() }",
            "func f(_ c: sink Core) using Suspend { let n = c.n\n tick()\n _ = n }",
            "func take(_ g: sink Guard) using Suspend { done(g)\n tick() }\nfunc f() using Suspend { take(lock()) }",
            "func f() using Suspend { _ = mid(1) }",
        ]
        let bad = [
            "func f() using Suspend { let g = lock()\n tick() }",
            "func f(_ c: sink Core) using Suspend -> Int { let s = c.bytes.span()\n tick()\n count(s) }",
            "func f(_ g: Guard) using Suspend { tick() }",
            "func f() using Suspend { done(mid(lock())) }",
        ]
        for body in good {
            let (_, _, diags) = checkVIL(prelude + body)
            #expect(!diags.hasErrors, "\(body): \(diags.diagnostics.map(\.message))")
        }
        for body in bad {
            let (_, _, diags) = checkVIL(prelude + body)
            #expect(diags.diagnostics.contains { $0.tag == .threadboundSuspend }, "\(body)")
        }
    }

    @Test("try yields the value, not the Result it took apart")
    func tryYieldsTheValue() {
        let (_, _, diags) = checkVIL("""
        module t
        struct Bad { let n: Int }
        linear struct Token { let n: Int }
        func nothing() throws(Bad) {}
        func token() throws(Bad) -> Token { Token(n: 1) }
        func spend(_ t: sink Token) { let Token(n: _) = t }
        func f() throws(Bad) {
            try nothing()
            let t = try token()
            spend(t)
        }
        """)
        #expect(!diags.hasErrors, "\(diags.diagnostics.map(\.message))")
    }

    @Test("A defer block runs at every exit after it")
    func deferRunsAtEveryExit() {
        let prelude = """
        module d
        linear struct Token { let n: Int }
        struct Bad { let n: Int }
        func spend(_ t: sink Token) { let Token(n: _) = t }
        func may() throws(Bad) -> Int { 1 }

        """
        let good = [
            "func f() throws(Bad) { let t = Token(n: 1)\n defer { spend(t) }\n let k = try may()\n _ = k }",
            "func f(c: Bool) { let t = Token(n: 1)\n defer { spend(t) }\n if c { return } }",
        ]
        let bad = [
            "func f() { let t = Token(n: 1)\n defer { spend(t) }\n spend(t) }",
            "func f() { defer { return } }",
            "func f() throws(Bad) { let t = Token(n: 1)\n let k = try may()\n _ = k\n defer { spend(t) } }",
        ]
        for body in good {
            let (_, _, diags) = checkVIL(prelude + body)
            #expect(!diags.hasErrors, "\(body)")
        }
        for body in bad {
            let (_, _, diags) = checkVIL(prelude + body)
            #expect(diags.hasErrors, "\(body)")
        }
    }

    @Test("A nonescaping linear closure owns what it moves out of")
    func onceClosureMoves() {
        let prelude = """
        module once
        linear struct Token { let n: Int }
        func spend(_ t: sink Token) { let Token(n: _) = t }
        func once(_ body: sink nonescaping linear () -> Unit) { body() }

        """
        let good = [
            "func f() { let t = Token(n: 1)\n once({ spend(t) }) }",
            "func f() { let t = Token(n: 1)\n once({ let k = t.n\n _ = k })\n spend(t) }",
        ]
        let bad = [
            "func f() { let t = Token(n: 1)\n once({ spend(t) })\n spend(t) }",
            "func f(c: Bool) { let t = Token(n: 1)\n once({ if c { spend(t) } }) }",
            "func g(_ body: sink nonescaping linear () -> Unit) { body()\n body() }",
        ]
        for body in good {
            let (_, _, diags) = checkVIL(prelude + body)
            #expect(!diags.hasErrors, "\(body)")
        }
        for body in bad {
            let (_, _, diags) = checkVIL(prelude + body)
            #expect(diags.hasErrors, "\(body)")
        }
    }

    @Test("Pass 1: Partial move, var re-initialization, and use-after-move")
    func partialMoveAndReinit() {
        let okSrc = """
        module p1_ok
        unique struct Token { let id: UInt32 }
        struct Pair { var a: Token; var b: Token }
        func consume(_ t: sink Token) {}
        func ok() {
            var p = Pair(a: Token(id: 1), b: Token(id: 2))
            consume(p.a)
            consume(p.b)
            p.a = Token(id: 3)
            p.b = Token(id: 4)
            let whole = p
            consume(whole.a)
        }
        """
        let (_, _, okDiags) = checkVIL(okSrc)
        #expect(!okDiags.hasErrors, "unexpected errors: \(okDiags.diagnostics)")

        let badSrc = """
        module p1_bad
        unique struct Token { let id: UInt32 }
        struct Pair { var a: Token; var b: Token }
        func consume(_ t: sink Token) {}
        func bad() {
            var p = Pair(a: Token(id: 1), b: Token(id: 2))
            consume(p.a)
            let whole = p
            _ = whole
        }
        """
        let (_, _, badDiags) = checkVIL(badSrc)
        #expect(badDiags.diagnostics.contains { $0.tag == .useAfterMove })
    }

    @Test("Pass 1 & 2: Optional[Linear] known-nil tracking and slot-not-empty")
    func knownNilAndLinearSlots() {
        let okSrc = """
        module nil_ok
        linear struct Guard { let id: UInt32 }
        func release(_ g: sink Guard) { let Guard(id: _) = g }
        func ok(_ cond: Bool) {
            var slot: Guard? = nil
            if cond {
                slot = Guard(id: 1)
            }
            if let g = slot.take() {
                release(g)
            }
        }
        """
        let (_, _, okDiags) = checkVIL(okSrc)
        #expect(!okDiags.hasErrors, "unexpected errors: \(okDiags.diagnostics)")

        let badSrc = """
        module nil_bad
        linear struct Guard { let id: UInt32 }
        func bad(_ cond: Bool) {
            var slot: Guard? = nil
            if cond {
                slot = Guard(id: 1)
            }
            slot = nil
        }
        """
        let (_, _, badDiags) = checkVIL(badSrc)
        #expect(badDiags.diagnostics.contains { $0.tag == .slotNotEmpty })
    }

    @Test("Pass 2: Linear consumption across early return and consuming loop break")
    func linearEarlyExits() {
        let badReturn = """
        module lin_ret
        linear struct Handle { let id: UInt32 }
        func close(_ h: sink Handle) { let Handle(id: _) = h }
        func bad(_ flag: Bool) {
            let h = Handle(id: 1)
            if flag { return }
            close(h)
        }
        """
        let (_, _, retDiags) = checkVIL(badReturn)
        #expect(retDiags.diagnostics.contains { $0.tag == .linearNotConsumed })

        let badBreak = """
        module lin_break
        linear struct Handle { let id: UInt32 }
        func close(_ h: sink Handle) { let Handle(id: _) = h }
        func bad() {
            let arr: [2]Handle = [Handle(id: 1), Handle(id: 2)]
            for h in sink arr {
                close(h)
                break
            }
        }
        """
        let (_, _, brkDiags) = checkVIL(badBreak)
        #expect(brkDiags.diagnostics.contains { $0.tag == .linearNotConsumed })
    }

    @Test("Pass 3: Left-to-right call exclusivity and MutSpan.split disjointness")
    func exclusivityAndSplit() {
        let badCall = """
        module excl_bad
        func two(_ a: inout UInt32, _ b: inout UInt32) {}
        func bad() {
            var x: UInt32 = 1
            two(&x, &x)
        }
        """
        let (_, _, badDiags) = checkVIL(badCall)
        #expect(badDiags.diagnostics.contains { $0.tag == .exclusivity })

        let okSplit = """
        module excl_split
        func ok() {
            var buf: [4]UInt8 = [0; 4]
            var view = buf.mutSpan()
            var (left, right) = view.split(at: 2)
            left[0] = 1
            right[0] = 2
        }
        """
        let (_, _, okDiags) = checkVIL(okSplit)
        #expect(!okDiags.hasErrors, "unexpected errors: \(okDiags.diagnostics)")
    }

    @Test("Pass 4: View last-use release vs moved-while-borrowed and @bounded(through:)")
    func viewLifetimesAndBounded() {
        let okRelease = """
        module view_ok
        unique struct Lease { let id: UInt32 }
        nonescaping struct View { let id: UInt32 }
        func makeView(_ l: Lease) -> View { View(id: l.id) }
        func end(_ l: sink Lease) {}
        func ok() {
            let l = Lease(id: 1)
            let v = makeView(l)
            let _ = v.id
            end(l)
        }
        """
        let (_, _, okDiags) = checkVIL(okRelease)
        #expect(!okDiags.hasErrors, "unexpected errors: \(okDiags.diagnostics)")

        let badBorrowed = """
        module view_bad
        unique struct Lease { let id: UInt32 }
        nonescaping struct View { let id: UInt32 }
        func makeView(_ l: Lease) -> View { View(id: l.id) }
        func end(_ l: sink Lease) {}
        func bad() -> UInt32 {
            let l = Lease(id: 1)
            let v = makeView(l)
            end(l)
            v.id
        }
        """
        let (_, _, badDiags) = checkVIL(badBorrowed)
        #expect(badDiags.diagnostics.contains { $0.tag == .movedWhileBorrowed })
    }

    @Test("Pass 5: @nopanic verification and reverse-order deinit with conditional drop flags")
    func noPanicAndDeinitLowering() throws {
        let badNoPanic = """
        module np_bad
        @nopanic func badAdd(_ a: UInt32, _ b: UInt32) -> UInt32 {
            a + b
        }
        @nopanic func okAdd(_ a: UInt32, _ b: UInt32) -> UInt32 {
            a &+ b
        }
        """
        let (_, _, npDiags) = checkVIL(badNoPanic)
        #expect(npDiags.diagnostics.count == 1)
        #expect(npDiags.diagnostics[0].tag == .noPanicViolation)

        let deinitSrc = """
        module deinit_test
        struct Res {
            let id: UInt32
            deinit {}
        }
        func consume(_ r: sink Res) {}
        func testOrder(_ flag: Bool) {
            let first = Res(id: 1)
            let second = Res(id: 2)
            if flag {
                consume(first)
            }
        }
        """
        let (fns, typed, dDiags) = checkVIL(deinitSrc)
        #expect(!dDiags.hasErrors, "unexpected errors: \(dDiags.diagnostics)")
        let fn = try #require(fns.first { $0.name == "testOrder" })
        let firstLocal = try #require(fn.locals.first { $0.name == "first" })
        let secondLocal = try #require(fn.locals.first { $0.name == "second" })
        let dump = VILPrinter.printFunction(fn, types: typed.types, symbols: typed.symbols)
        // `second` must be deinited unconditionally before `first`, and `first` must be guarded by a drop flag!
        #expect(dump.contains("deinit"))
        #expect(dump.contains("_drop_first"))
        let secondIdx = try #require(dump.range(of: "deinit \(secondLocal.id)")?.lowerBound)
        let firstIdx = try #require(dump.range(of: "deinit \(firstLocal.id) if")?.lowerBound)
        #expect(secondIdx < firstIdx, "deinit must run in reverse declaration order")
    }

    // The loan analysis: each mistake is rejected, and the program without it is accepted.
    @Test func loansAreHeldUntilLastUse() {
        let cases: [(bad: String, ok: String)] = [
            // a view of an inner block's local
            ("func f() { var a: [4]UInt8 = [0; 4]\n var s = a.span()\n if true { var b: [4]UInt8 = [0; 4]\n s = b.span() }\n let x = s[0] }",
             "func f() { var a: [4]UInt8 = [0; 4]\n var s = a.span()\n if true { var b: [4]UInt8 = [0; 4]\n s = b.span() }\n s = a.span()\n let x = s[0] }"),
            // the source changes while viewed
            ("func f() { var a: [4]UInt8 = [0; 4]\n let s = a.span()\n a[0] = 1\n let x = s[0] }",
             "func f() { var a: [4]UInt8 = [0; 4]\n let s = a.span()\n let x = s[0]\n a[0] = 1 }"),
            // a view that came out of a branch
            ("func f(c: Bool) { var a: [4]UInt8 = [0; 4]\n var b: [4]UInt8 = [0; 4]\n let s = if c { a.span() } else { b.span() }\n b[0] = 1\n let x = s[0] }",
             "func f(c: Bool) { var a: [4]UInt8 = [0; 4]\n var b: [4]UInt8 = [0; 4]\n let s = if c { a.span() } else { b.span() }\n let x = s[0]\n b[0] = 1 }"),
            // two writable views, one used in another block
            ("func f(c: Bool) { var a: [4]UInt8 = [0; 4]\n var s = a.mutSpan()\n var t = a.mutSpan()\n if c { t[0] = 1 }\n s[0] = 2 }",
             "func f(c: Bool) { var a: [4]UInt8 = [0; 4]\n var s = a.mutSpan()\n s[0] = 2\n var t = a.mutSpan()\n if c { t[0] = 1 } }"),
            // a loop holds its sequence
            ("func f() { var a: [4]UInt8 = [0; 4]\n for v in a { a[0] = v } }",
             "func f() { var a: [4]UInt8 = [0; 4]\n var n: UInt8 = 0\n for v in a { n = v }\n a[0] = n }"),
            // a view of a temporary ends with the statement
            ("func make() -> [4]UInt8 { [0; 4] }\nfunc f() { let s = make().span()\n let x = s[0] }",
             "func make() -> [4]UInt8 { [0; 4] }\nfunc f() { var a = make()\n let s = a.span()\n let x = s[0] }"),
            // a view of a local cannot be returned
            ("func f() -> Span[UInt8] { var a: [4]UInt8 = [0; 4]\n return a.span() }",
             "func f(a: read [4]UInt8) -> Span[UInt8] { a.span() }"),
        ]
        for (bad, ok) in cases {
            #expect(checkVIL("module loans\n" + bad).2.hasErrors, "accepted: \(bad)")
            let diagnostics = checkVIL("module loans\n" + ok).2
            #expect(!diagnostics.hasErrors, "rejected: \(ok) \(diagnostics.diagnostics)")
        }
    }

    @Test func aWithBindingBorrowsItsPlaceForTheBlock() {
        let head = """
        module m
        capability struct S { var n: Int }
        func both(_ x: inout S) using inout S {}
        func need() using S {}

        """
        #expect(!checkVIL(head + "func f() { var v = S(n: 1)\n with S = v { need() }\n v.n = 2 }").2.hasErrors)
        #expect(checkVIL(head + "func f() { var v = S(n: 1)\n with S = &v { both(&v) } }").2.hasErrors)
        #expect(checkVIL(head + "func f() { var v = S(n: 1)\n with S = v { v.n = 2\n need() } }").2.hasErrors)
    }

    @Test func aLinearValueIsNotLostInsideAnExpression() {
        let head = """
        module m
        linear struct L { let a: Int }
        func eat(_ l: sink L) -> Bool { let L(a: _) = l\n true }
        func mk() -> L { L(a: 1) }
        func peek(_ l: L) {}
        struct E {}
        func h() throws(E) -> Int { 1 }
        func two(_ l: sink L, _ n: Int) { _ = eat(l) }

        """
        #expect(!checkVIL(head + "func f() { _ = eat(mk()) }").2.hasErrors)
        for bad in [
            "func f() { peek(mk()) }",
            "func f() { let x = mk().a }",
            "func f(_ l: sink L) throws(E) { two(l, try h()) }",
            "func f(_ l: sink L, c: Bool) { _ = c && eat(l) }",
        ] {
            #expect(checkVIL(head + bad).2.hasErrors, "\(bad)")
        }
    }

    @Test func aViewDoesNotLeaveWhatItViews() {
        let head = """
        module m
        nonescaping struct V { var a: Int }
        func use_(_ v: V) {}

        """
        #expect(checkVIL(head + "func g() { var v = V(a: 0)\n if true { v = V(a: 1) }\n use_(v) }").2.hasErrors)
        #expect(checkVIL(head + "func h(_ x: inout Int) -> nonescaping () -> Unit { { x = 1 } }").2.hasErrors)
        #expect(!checkVIL(head + "func g() { let v = V(a: 0)\n use_(v) }").2.hasErrors)
    }

    @Test func deinitBodiesAreCheckedLikeAnyOther() {
        let head = "module m\nunique struct U {}\nfunc eat(_ u: sink U) {}\n"
        #expect(checkVIL(head + "struct D { deinit { let u = U()\n eat(u)\n eat(u) } }").2.hasErrors)
        #expect(checkVIL(head + "struct P { @nopanic deinit { panic(\"x\") } }").2.hasErrors)
    }

    @Test("@nopanic permits what cannot trap")
        func nopanicPermitsStaticallySafeOperations() {
        let ok = """
        module m
        const C = 3
        @nopanic func f(_ a: [4]Int) -> Int { a[C] }
        @nopanic func g(_ x: UInt32) -> UInt32 { x / 2 }
        @nopanic func h(_ x: UInt32) -> UInt32 { x >> C }
        @nopanic func j(_ x: Int) -> Int { x % 8 }
        """
        #expect(!checkVIL(ok).2.hasErrors, "\(checkVIL(ok).2.diagnostics.map(\.message))")
        for body in ["func f(_ a: [4]Int) -> Int { a[4] }", "func f(_ x: Int) -> Int { x / -1 }",
                     "func f(_ x: UInt32) -> UInt32 { x / 0 }", "func f(_ x: UInt32) -> UInt32 { x << 32 }"] {
            #expect(checkVIL("module m\n@nopanic " + body).2.hasErrors, "\(body)")
        }
    }
}

extension VILTests {
    @Test("A capability in scope is a value named by its type")
    func capabilityNamesAreValues() {
        let source = """
        module c
        capability struct S { var n: Int
         static func make() -> Int { 1 } }
        func set(_ s: inout S) { s.n = 1 }
        func get(_ s: S) -> Int { s.n }
        func f() using inout S { set(&S)
         S.n = 2
         _ = get(S) + S.make() + S.n }
        """
        let ok = checkVIL(source).2
        #expect(!ok.hasErrors, "\(ok.diagnostics.map(\.message))")
        for use in ["func g() using S { S.n = 2 }", "func h() using S { set(&S) }",
                    "func t(_ s: sink S) {}\nfunc i() using S { t(S) }", "func j() { _ = get(S) }"] {
            #expect(checkVIL(source + "\n" + use).2.hasErrors, "\(use)")
        }
    }
}

extension VILTests {
    @Test("A local declared without a value is assigned before it is used")
    func lateLocals() {
        let prelude = """
        module m
        func run(_ f: nonescaping () -> Unit) { f() }
        func use_(_ x: Int) {}

        """
        for body in ["let x: Int\n if c { x = 1 } else { x = 2 }\n use_(x)", "while c { let x: Int\n x = 1\n use_(x) }",
                     "var x: Int\n x = 1\n x = 2\n use_(x)", "let x: Int\n x = 1\n run({ use_(x) })"] {
            let diags = checkVIL(prelude + "func f(_ c: Bool) { \(body) }").2
            #expect(!diags.hasErrors, "\(body): \(diags.diagnostics.map(\.message))")
        }
        for body in ["let x: Int\n if c { x = 1 }\n use_(x)", "let x: Int\n while c { x = 1 }", "let x: Int\n x = 1\n x = 2",
                     "let x: Int\n run({ x = 1 })", "var x: Int\n run({ use_(x) })\n x = 1", "let x: Int\n x += 1"] {
            #expect(checkVIL(prelude + "func f(_ c: Bool) { \(body) }").2.hasErrors, "\(body)")
        }
    }
}

extension VILTests {
    @Test("inout pattern bindings borrow their place exclusively")
    func inoutPatternBindings() {
        let prelude = """
        module m
        enum E { case a(Int), b }
        unique struct U { let n: Int }
        enum W { case w(U), z }
        func t(_ u: sink U) {}

        """
        for body in ["var s = E.a(1)\n match inout s { case .a(inout n): n += 1\n case .b: () }",
                     "var o: Int? = 1\n if inout x = o { x += 1 }",
                     "var a: [3]Int = [1, 2, 3]\n for inout x in a { x += 1 }"] {
            let diags = checkVIL(prelude + "func f() { \(body) }").2
            #expect(!diags.hasErrors, "\(body): \(diags.diagnostics.map(\.message))")
        }
        for body in ["var s = E.a(1)\n match inout s { case .a(inout n): { s = .b\n n = 1 }\n case .b: () }",
                     "let s = E.a(1)\n match inout s { case .a(inout n): n = 1\n case .b: () }",
                     "var s = E.a(1)\n match s { case .a(inout n): n = 1\n case .b: () }",
                     "var a: [3]Int = [1, 2, 3]\n for inout x in a { a[0] = 1 }",
                     "var o: Int? = 1\n if inout x = o { o = nil\n x += 1 }",
                     "var s = W.w(U(n: 1))\n match inout s { case .w(inout u): t(u)\n case .z: () }"] {
            #expect(checkVIL(prelude + "func f() { \(body) }").2.hasErrors, "\(body)")
        }
    }
}

extension VILTests {
    @Test("asm writes its outputs, and stands alone at module level")
    func inlineAssembly() {
        let ok = checkVIL("""
        module m
        // Safety: a stub
        asm { "nop" }
        func f() -> UInt64 {
            // Safety: reads a register
            with Asm {
                var x: UInt64
                asm(out: [r: &x]) { "mrs {r}, cntvct_el0" }
                x
            }
        }
        """).2
        #expect(!ok.hasErrors, "\(ok.diagnostics.map(\.message))")
        for bad in ["module m\nasm { \"nop\" }",
                    "module m\n// Safety: x\nasm(in: [a: 1]) { \"nop\" }",
                    "module m\nfunc f() { // Safety: x\n with Asm { let x: UInt64 = 0\n asm(out: [r: &x]) { \"nop\" } } }"] {
            #expect(checkVIL(bad).2.hasErrors, "\(bad)")
        }
    }
}

extension VILTests {
    @Test func droppedTemporariesAndSinkParametersAreDestroyed() {
        let prelude = "module m\nstruct D { let n: Int\n deinit {} }\nstruct Box { let d: D }\n"
        for use in ["@nopanic func f() { let _ = D(n: 1) }", "@without(Alloc) func f(_ x: sink D) {}",
                    "@without(Alloc) func f() { let d = D(n: 1) }"] {
            #expect(checkVIL(prelude + use).2.hasErrors, "\(use)")
        }
        #expect(!checkVIL(prelude + "@nopanic func f() -> Box { Box(d: D(n: 1)) }").2.hasErrors)
    }
}

extension VILTests {
    @Test func primitiveParametersCopyImplicitly() {
        #expect(!checkVIL("module m\nfunc f[T: Primitive](_ x: T) -> (T, T) { (x, x) }").2.hasErrors)
    }
}

extension VILTests {
    @Test func conversionAndEnumBuiltins() {
        let source = """
        module m
        enum E: UInt8 { case a = 1 }
        func f(_ x: Int, _ e: E, _ s: StrConst, _ t: Str) -> Int {
            let _ = x.toChecked[UInt8]()
            let _ = x.toSaturating[UInt8]()
            let _ = e.rawValue
            let _ = E.from(raw: 1)
            let _ = t.bytes()
            compilerFence()
            atomicFence(.seqCst)
            return s.count + t.count
        }
        """
        let diagnostics = checkVIL(source).2
        #expect(!diagnostics.hasErrors)
        #expect(checkVIL("module m\nfunc f() { atomicFence(.relaxed) }").2.hasErrors)
    }
}

extension VILTests {
    @Test func arraysAreLaneWise() {
        let prelude = "module m\nfunc f(_ a: [4]Int32, _ x: [4]Float32) "
        #expect(!checkVIL(prelude + "{ let _ = a &+ a\n let _ = a / a\n let _ = x + x\n let _ = x.mulAdd(x, x) }").2.hasErrors)
        #expect(checkVIL(prelude + "{ let _ = a + a }").2.hasErrors)
    }
}

extension VILTests {
    @Test func unalignedAccessAndLoadAs() {
        let source = """
        module m
        func g() {}
        func f(_ p: MutPtr[UInt32], _ b: Span[UInt8]) using RawMemory -> UInt {
            let v = p.loadUnaligned()
            p.storeUnaligned(v)
            let _ = b.loadAs[UInt32](at: 0)
            let h: fn() -> Unit = g
            return h.address
        }
        """
        #expect(!checkVIL(source).2.hasErrors)
    }
}

extension VILTests {
    @Test func genericFunctionAsFunctionPointer() {
        let prelude = "module m\nfunc id[T: Primitive](_ x: T) -> T { x }\n"
        #expect(!checkVIL(prelude + "func f() -> Int { let g: fn(Int) -> Int = id\n return g(1) }").2.hasErrors)
        #expect(checkVIL(prelude + "struct S {}\nfunc f() { let g: fn(S) -> S = id }").2.hasErrors)
    }
}

extension VILTests {
    @Test func forGoesOverAnIterator() {
        let prelude = """
        module m
        struct C { var n: Int }
        extension C: Iterator { type Element = Int
         inout func next() -> Int? { nil } }

        """
        #expect(!checkVIL(prelude + "func f() { var c = C(n: 0)\n for x in c { let y: Int = x } }").2.hasErrors)
        #expect(checkVIL(prelude + "func f() { let c = C(n: 0)\n for x in c {} }").2.hasErrors)
    }
}

extension VILTests {
    @Test func elementAccessorsCarryTheClosuresRow() {
        let prelude = "module m\ncapability struct C {}\nfunc use() using C {}\n"
        #expect(!checkVIL(prelude + """
        @nopanic func f(_ s: Span[Int]) -> Int? { s.withElement(at: 0, { x => x &+ 1 }) }
        func g(_ s: Span[Int]) using C { _ = s.withElement(at: 0, { x => use() }) }
        """).2.hasErrors)
        #expect(checkVIL(prelude + "func h(_ s: Span[Int]) { _ = s.withElement(at: 0, { x => use() }) }").2.hasErrors)
        #expect(checkVIL(prelude + "@nopanic func f(_ s: Span[Int]) -> Int? { s.withElement(at: 0, { x => x + 1 }) }").2.hasErrors)
    }
}

extension VILTests {
    @Test func mapErrorReplacesTheError() {
        let prelude = "module m\nstruct E {}\nstruct F {}\nfunc g() throws(E) {}\n"
        #expect(!checkVIL(prelude + "func f() throws(F) { try g().mapError({ e => F() }) }").2.hasErrors)
        #expect(checkVIL(prelude + "func f() throws(E) { try g().mapError({ e => F() }) }").2.hasErrors)
    }
}

extension VILTests {
    @Test func noFloatFunctionsUseNoFloats() {
        let prelude = "module m\n@nofp func soft(_ x: Int) -> Int { x }\nfunc hard() {}\n"
        #expect(!checkVIL(prelude + "@nofp func f(_ g: @nofp () -> Unit) { _ = soft(1); g() }").2.hasErrors)
        #expect(checkVIL(prelude + "@nofp func f() { hard() }").2.hasErrors)
        #expect(checkVIL(prelude + "@nofp func f() { _ = 1.5 }").2.hasErrors)
        #expect(checkVIL(prelude + "@nofp func f(_ x: (Int, Float64)) {}").2.hasErrors)
        #expect(checkVIL(prelude + "@nofp func f(_ g: () -> Unit) { g() }").2.hasErrors)
    }
}

extension VILTests {
    @Test func functionTypesSayWhetherTheyCrossThreads() {
        let prelude = """
        module m
        func take(_ f: @shareable nonescaping () -> Unit) {}
        func spawn(_ f: @sendable nonescaping () -> Unit) {}

        """
        #expect(!checkVIL(prelude + "func f(_ g: @shareable nonescaping () -> Unit) { let h = copy g; g(); h() }\nfunc k(_ x: Int) { take({ _ = x }) }").2.hasErrors)
        #expect(checkVIL(prelude + "func f(_ x: inout Int) { take({ x = 1 }) }").2.hasErrors)
        #expect(checkVIL(prelude + "func f(_ h: nonescaping () -> Unit) { spawn(h) }").2.hasErrors)
        #expect(checkVIL(prelude + "func f(_ h: @sendable nonescaping () -> Unit) { take(h) }").2.hasErrors)
    }
}

extension VILTests {
    @Test func withoutIsPartOfAFunctionType() {
        let prelude = """
        module m
        capability struct Al {}
        @without(Al) func take(_ g: @without(Al) nonescaping () -> Unit) { g() }
        @without(Al) func kept() {}
        func plain() {}

        """
        #expect(!checkVIL(prelude + "func f() { take(kept); take({ kept() }) }").2.hasErrors)
        #expect(checkVIL(prelude + "func f() { take(plain) }").2.hasErrors)
        #expect(checkVIL(prelude + "func f() { take({ plain() }) }").2.hasErrors)
        #expect(checkVIL(prelude + "func f(_ g: nonescaping () -> Unit) { take(g) }").2.hasErrors)
    }
}

extension VILTests {
    @Test func whereBoundsOnAssociatedMembers() {
        let prelude = """
        module m
        protocol Item { type V }
        protocol Show { func show() -> Int }
        struct A {}
        extension A: Show { func show() -> Int { 1 } }
        struct B {}
        struct Has {}
        extension Has: Item { type V = A }
        struct Not {}
        extension Not: Item { type V = B }
        func f[T: Item](_ x: T, _ v: T.V) -> Int where T.V: Show { v.show() }

        """
        #expect(!checkVIL(prelude + "func g() -> Int { f(Has(), A()) }").2.hasErrors)
        #expect(checkVIL(prelude + "func g() -> Int { f(Not(), B()) }").2.hasErrors)
        #expect(checkVIL(prelude + "func g[T: Item](_ x: T, _ v: T.V) -> Int { f(x, v) }").2.hasErrors)
    }
}

extension VILTests {
    @Test func asmBehindARowIsCheckedWhereItSuspends() {
        let prelude = """
        module m
        func inner[using C](_ f: nonescaping () using C -> Unit) using C {
          // Safety: test
          with Asm { asm { "nop" } }
          f()
        }
        func outer[using C](_ f: nonescaping () using C -> Unit) using C { inner(f) }
        func wait() using Suspend {}

        """
        #expect(!checkVIL(prelude + "func plain() { outer({ }) }").2.hasErrors)
        #expect(checkVIL(prelude + "func bad() using Suspend { outer({ wait() }) }").2.hasErrors)
    }
}

extension VILTests {
    @Test func recursionBehindARowIsCheckedByInstantiation() {
        let prelude = """
        module m
        func rec[using C](_ n: Int, _ f: nonescaping () using C -> Unit) using C {
          f()
          if n > 0 { rec(n - 1, f) }
        }
        func wait() using Suspend {}

        """
        #expect(!checkVIL(prelude + "func plain() { rec(3, { }) }").2.hasErrors)
        #expect(checkVIL(prelude + "func bad() using Suspend { rec(3, { wait() }) }").2.hasErrors)
    }
}

extension VILTests {
    @Test func foreignFunctionTypesKeepTheirConvention() {
        let prelude = """
        module m
        func plain(_ x: Int32) -> Int32 { x }
        @extern("C") func cfn(_ x: Int32) -> Int32 { x }
        func take(_ f: @extern("C") fn(Int32) -> Int32) {}
        func keep(_ f: fn(Int32) -> Int32) {}

        """
        #expect(!checkVIL(prelude + "func f() { take(cfn); keep(plain); take({ x => x }) }").2.hasErrors)
        #expect(checkVIL(prelude + "func f() { take(plain) }").2.hasErrors)
        #expect(checkVIL(prelude + "func f() { keep(cfn) }").2.hasErrors)
        #expect(checkVIL(prelude + "func f(_ g: @extern(\"C\") fn(Int32) -> Int32) { keep(g) }").2.hasErrors)
    }
}

extension VILTests {
    @Test func viewsOfARowCapabilityAreTracked() {
        let prelude = """
        module m
        capability struct Pool {
          var store: [4]UInt8
          @bounded(by: self) func view() -> Span[UInt8] { self.store.span() }
        }
        func use() using inout Pool {}

        """
        #expect(!checkVIL(prelude + "func f() using inout Pool { let v = Pool.view()\n _ = v[0]\n use() }").2.hasErrors)
        #expect(checkVIL(prelude + "func f() using inout Pool -> UInt8 { let v = Pool.view()\n use()\n return v[0] }").2.hasErrors)
        #expect(checkVIL(prelude + "func f() -> Span[UInt8] { var p = Pool(store: [0; 4])\n with Pool = &p { return Pool.view() } }").2.hasErrors)
    }
}

extension VILTests {
    @Test func aViewOfACapabilityBoundToAPlaceViewsThePlace() {
        let pool = """
        module t
        capability struct Pool {
            var buf: [4]UInt8
            func view() -> Span[UInt8] { self.buf.span() }
        }

        """
        #expect(!checkVIL(pool + "func f(p: inout Pool) -> Span[UInt8] { with Pool = &p { return Pool.view() } }").2.hasErrors)
        #expect(checkVIL(pool + """
        func f(p: inout Pool) -> UInt8 {
            let s = with Pool = &p { Pool.view() }
            p.buf[0] = 1
            return s[0]
        }
        """).2.hasErrors)
        #expect(checkVIL(pool + """
        func f() -> Span[UInt8] {
            var p = Pool(buf: [0; 4])
            with Pool = &p { return Pool.view() }
        }
        """).2.hasErrors)
    }
}
