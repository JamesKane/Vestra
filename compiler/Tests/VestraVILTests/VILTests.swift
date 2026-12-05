import Testing
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
import VestraVIL

@Suite("VestraVIL Phase 5 Safety Passes Tests")
struct VILTests {
    private func checkVIL(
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
        func two(_ a: inout UInt32, _ b: UInt32) {}
        func bad() {
            var x: UInt32 = 1
            two(&x, x)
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
}
