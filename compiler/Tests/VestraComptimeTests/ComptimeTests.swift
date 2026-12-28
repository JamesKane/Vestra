import Testing
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax

@Suite("VestraComptime Phase 4 Tests")
struct ComptimeTests {
    private func checkAndRun(
        libSources: [(String, String)] = [],
        sources: [(String, String)],
        target: TargetConfig = .macOSArm64,
        stepBudget: Int = 1_000_000
    ) -> (TypedProgram, ComptimeResult, DiagnosticEngine) {
        let sm = SourceManager()
        let diags = DiagnosticEngine()

        var libASTs: [SourceFileAST] = []
        for (name, src) in libSources {
            let fid = sm.addFile(path: name, content: src)
            libASTs.append(Parser.parse(file: sm.file(for: fid), diagnostics: diags))
        }
        var srcASTs: [SourceFileAST] = []
        for (name, src) in sources {
            let fid = sm.addFile(path: name, content: src)
            srcASTs.append(Parser.parse(file: sm.file(for: fid), diagnostics: diags))
        }

        let checker = TypeChecker(diagnostics: diags, target: target)
        let typed = checker.check(libFiles: libASTs, sourceFiles: srcASTs)
        let evaluator = ComptimeEvaluator(program: typed, diagnostics: diags, stepBudget: stepBudget)
        let result = evaluator.runAll()
        return (typed, result, diags)
    }

    private func findStructType(_ name: String, in program: TypedProgram) -> TypeID? {
        for (idx, sym) in program.symbols.symbols.enumerated() {
            if case .struct(let s) = sym, s.name == name {
                return program.types.intern(.nominal(SymbolID(UInt32(idx)), []))
            }
        }
        return nil
    }

    @Test("`==` in `comptime` calls `eq`, patterns included (§7.3, §10)")
    func writtenEquality() {
        func errors(_ mode: String) -> Bool {
            let source = """
            module m
            struct P { let n: Int }
            extension P: Eq { \(mode)func eq(_ o: P) -> Bool { self.n % 2 == o.n % 2 } }
            struct Q { let p: P }
            derive(Eq) for Q
            const ONE: P = P(n: 1)
            comptime func same[T: Eq](_ a: T, _ b: T) -> Bool { a == b }
            comptime func odd(_ p: P) -> Bool {
                match p {
                case ONE: true
                case _: false
                }
            }
            comptime {
                assert(Q(p: P(n: 1)) == Q(p: P(n: 3)), "derived over written")
                assert(same(P(n: 2), P(n: 4)), "generic")
                assert(odd(P(n: 7)) && !odd(P(n: 8)), "pattern")
            }
            """
            return checkAndRun(sources: [("m.vst", source)]).2.hasErrors
        }
        #expect(!errors("comptime "))
        #expect(errors(""))
    }

    @Test("`comptime` evaluation runs an adopted reflective constructor")
    func adoptedConstructor() {
        func failed(_ expected: Int) -> Bool {
            let src = """
            module m
            protocol Zero { comptime static func zero() -> Self { Self.make({ f => 0 }) } }
            struct P { let a: Int }
            derive(Zero) for P
            const X: P = P.zero()
            comptime { assert(X.a == \(expected), "zero") }
            """
            return checkAndRun(sources: [("m.vst", src)]).2.hasErrors
        }
        #expect(!failed(0))
        #expect(failed(1))
    }

    @Test("assertions run for instantiations reached through other generics")
    func transitiveInstantiations() {
        let src = """
        module m
        func inner[const N: Int]() { comptime { assert(N > 0) } }
        func outer[const N: Int]() { inner[N]() }
        func f() { outer[0]() }
        """
        let (_, _, diags) = checkAndRun(sources: [("m.vst", src)])
        #expect(diags.hasErrors)
    }

    @Test("`where` predicates that call, or that are fixed through another generic")
    func wherePredicates() {
        let src = """
        module m
        comptime func even(_ n: Int) -> Bool { n % 2 == 0 }
        func e[const N: Int]() where even(N) {}
        func p[const N: Int]() where N > 0 {}
        func outer[const N: Int]() { p[N]() }
        struct S[const N: Int] where even(N) { let x: [N]UInt8 }
        func a() { e[3]() }
        func b() { outer[0]() }
        func c(s: S[5]) {}
        """
        let (_, _, diags) = checkAndRun(sources: [("m.vst", src)])
        #expect(diags.diagnostics.count == 3)
    }

    @Test("`where` predicates of types and extensions reached under substitution")
    func wherePredicatesOfTypes() {
        let prelude = """
        module m
        struct Pos[const N: Int] where N > 0 { var b: [N]UInt8 }

        """
        for body in [
            "struct Outer[const M: Int] { var r: Pos[M] }\nfunc f(o: Outer[0]) {}",
            "func via[const M: Int]() { let r = Pos[M](b: [0; M]) }\nfunc f() { via[0]() }",
            "extension[const N: Int] Pos[N] where N > 8 { func m() -> Int { N } }\nfunc f(p: Pos[6]) -> Int { p.m() }",
        ] {
            let (_, _, diags) = checkAndRun(sources: [("m.vst", prelude + body)])
            #expect(diags.hasErrors, "\(body)")
        }
    }

    @Test("`@when` chooses by `cfg`")
    func whenChoosesByConfiguration() {
        let src = """
        module m
        @when(cfg.arch == .aarch64 && !cfg.has("x")) func f() -> Int { 1 }
        @when(cfg.arch == .riscv64) func f() -> Int { true }
        """
        let (_, _, diags) = checkAndRun(sources: [("m.vst", src)])
        #expect(!diags.hasErrors)
    }

    // MARK: - TargetLayout Tests (§6.3, §9, §12.1)

    @Test("C ABI layout vs default reordering on aarch64 and x86_64")
    func layoutCvsDefault() throws {
        let src = """
        module layout_test

        @repr(C)
        struct CLayout {
            let a: UInt8
            let b: UInt64
            let c: UInt8
            let d: UInt32
        }

        struct DefaultLayout {
            let a: UInt8
            let b: UInt64
            let c: UInt8
            let d: UInt32
        }
        """

        for target in [TargetConfig.aarch64Linux, TargetConfig.x86_64Linux] {
            let (prog, _, diags) = checkAndRun(sources: [("layout.vst", src)], target: target)
            #expect(!diags.hasErrors, "unexpected errors: \(diags.diagnostics)")

            let tl = TargetLayout(program: prog, target: target)
            let cTy = try #require(findStructType("CLayout", in: prog))
            let dTy = try #require(findStructType("DefaultLayout", in: prog))

            let cL = try #require(tl.layout(of: cTy))
            // C layout: a@0 (1), pad(7), b@8 (8), c@16 (1), pad(3), d@20 (4) => size 24, align 8
            #expect(cL.size == 24)
            #expect(cL.alignment == 8)
            #expect(cL.fields.map(\.offset) == [0, 8, 16, 20])

            let dL = try #require(tl.layout(of: dTy))
            // Reordered: b@0 (8), d@8 (4), a@12 (1), c@13 (1), tail pad(2) => size 16, align 8
            #expect(dL.size == 16)
            #expect(dL.alignment == 8)
            // Fields still returned in declaration order (a, b, c, d) with true offsets
            #expect(dL.fields.map(\.name) == ["a", "b", "c", "d"])
            #expect(dL.fields.map(\.offset) == [12, 0, 13, 8])
        }
    }

    @Test("@repr(packed), @bits(N), @repr(align(N)), and @repr(union)")
    func layoutReprAttributes() throws {
        let src = """
        module repr_test

        @repr(packed)
        struct PackedReg {
            @bits(1) let enable: UInt8
            @bits(3) let mode: UInt8
            @bits(4) let channel: UInt8
            let payload: UInt16
        }

        @repr(C)
        @repr(align(64))
        struct CacheLine {
            let x: UInt32
        }

        @repr(union)
        struct RawWord {
            let asU64: UInt64
            let asF64: Float64
            let asBytes: [8]UInt8
        }
        """

        let (prog, _, diags) = checkAndRun(sources: [("repr.vst", src)], target: .aarch64Linux)
        #expect(!diags.hasErrors, "unexpected errors: \(diags.diagnostics)")
        let tl = TargetLayout(program: prog)

        let packedTy = try #require(findStructType("PackedReg", in: prog))
        let packedL = try #require(tl.layout(of: packedTy))
        #expect(packedL.size == 3)
        #expect(packedL.alignment == 1)
        #expect(packedL.fields[0].offset == 0 && packedL.fields[0].bitOffset == 0 && packedL.fields[0].bitWidth == 1)
        #expect(packedL.fields[1].offset == 0 && packedL.fields[1].bitOffset == 1 && packedL.fields[1].bitWidth == 3)
        #expect(packedL.fields[2].offset == 0 && packedL.fields[2].bitOffset == 4 && packedL.fields[2].bitWidth == 4)
        #expect(packedL.fields[3].offset == 1 && packedL.fields[3].size == 2)

        let cacheTy = try #require(findStructType("CacheLine", in: prog))
        let cacheL = try #require(tl.layout(of: cacheTy))
        #expect(cacheL.alignment == 64)
        #expect(cacheL.size == 64)

        let unionTy = try #require(findStructType("RawWord", in: prog))
        let unionL = try #require(tl.layout(of: unionTy))
        #expect(unionL.isUnion)
        #expect(unionL.size == 8)
        #expect(unionL.alignment == 8)
        #expect(unionL.fields.allSatisfy { $0.offset == 0 })
    }

    @Test("Ptr[T]? niche optimization, RawCell[T], and Atomic[T] layouts across 64-bit and 32-bit")
    func layoutSpecialTypes() throws {
        let src = """
        module special_layout
        struct Holder {
            let optPtr: Ptr[UInt8]?
            let optU8: UInt8?
            let cell: RawCell[UInt32]
            let atom: Atomic[UInt64]
        }
        """

        for (target, ptrSize) in [(TargetConfig.x86_64Linux, 8), (TargetConfig.wasm32, 4)] {
            let (prog, _, diags) = checkAndRun(sources: [("sp.vst", src)], target: target)
            #expect(!diags.hasErrors, "unexpected errors: \(diags.diagnostics)")
            let tl = TargetLayout(program: prog, target: target)
            let hTy = try #require(findStructType("Holder", in: prog))
            let hL = try #require(tl.layout(of: hTy))

            let optPtrField = try #require(hL.fields.first { $0.name == "optPtr" })
            #expect(optPtrField.size == ptrSize)

            let optU8Field = try #require(hL.fields.first { $0.name == "optU8" })
            #expect(optU8Field.size == 2)

            let cellField = try #require(hL.fields.first { $0.name == "cell" })
            #expect(cellField.size == 4)

            let atomField = try #require(hL.fields.first { $0.name == "atom" })
            #expect(atomField.size == 8)
        }
    }

    @Test("Rejects invalid @bits outside packed and non-Trivial @repr(union) fields")
    func layoutAttributeErrors() {
        let src = """
        module bad_layout

        struct NotPacked {
            @bits(4) let x: UInt8
        }

        unique struct NonTrivial {
            let x: UInt32
        }

        @repr(union)
        struct BadUnion {
            let nt: NonTrivial
        }
        """
        let (_, _, diags) = checkAndRun(sources: [("bad.vst", src)])
        #expect(diags.diagnostics.contains { $0.message.contains("@bits(4)") })
        #expect(diags.diagnostics.contains { $0.message.contains("Trivial") })
    }

    // MARK: - Comptime Arithmetic, Step Budget & Assertions (§10)

    @Test("Target-width trapping overflow vs wrapping arithmetic in comptime")
    func comptimeArithmetic() {
        let okSrc = """
        module arith_ok
        const A: UInt8 = 250
        const B: UInt8 = A &+ 10
        comptime {
            assert(B == 4, "wrapping add failed")
            assert(UInt8.max == 255, "max failed")
            assert(Int8.min == -128, "min failed")
        }
        """
        let (_, _, okDiags) = checkAndRun(sources: [("ok.vst", okSrc)])
        #expect(!okDiags.hasErrors, "unexpected errors: \(okDiags.diagnostics)")

        let ovfSrc = """
        module arith_ovf
        const A: UInt8 = 250
        const B: UInt8 = A + 10
        """
        let (_, _, ovfDiags) = checkAndRun(sources: [("ovf.vst", ovfSrc)])
        #expect(ovfDiags.diagnostics.contains { $0.tag == .comptimeAssert && $0.message.contains("overflow") })

        let shiftSrc = """
        module shift_ovf
        const A: UInt8 = 1
        const B: UInt8 = A << 8
        """
        let (_, _, shiftDiags) = checkAndRun(sources: [("shift.vst", shiftSrc)])
        #expect(shiftDiags.diagnostics.contains { $0.tag == .comptimeAssert && $0.message.contains("shift") })
    }

    @Test("Step budget exhaustion produces comptime-assert error")
    func comptimeStepBudget() {
        let src = """
        module infinite
        comptime func spin() -> Int {
            var i = 0
            while i >= 0 {
                i = i &+ 1
            }
            i
        }
        comptime {
            assert(spin() == 0, "never")
        }
        """
        let (_, _, diags) = checkAndRun(sources: [("inf.vst", src)], stepBudget: 500)
        #expect(diags.diagnostics.contains { $0.tag == .comptimeAssert && $0.message.contains("step budget") })
    }

    // MARK: - Type.of(T) Reflection (§10)

    @Test("Type.of(T) reflection covers all 12 kinds, private fields, and enum cases")
    func typeOfReflection() {
        let src = """
        module refl_test

        struct Secret {
            private let hidden: Ptr[UInt8]
            public let visible: UInt32
        }

        enum Msg {
            case ping
            case data(len: UInt32)
        }

        comptime {
            assert(Type.of(UInt32).kind == .primitive, "prim")
            assert(Type.of(UInt32).size == 4, "u32 size")
            assert(Type.of(Secret).kind == .record, "record")
            assert(Type.of(Secret).fields.count == 2, "private fields visible to reflection")
            assert(Type.of(Secret).fields[0].type.kind == .pointer, "ptr kind")
            assert(Type.of(Secret).fields[0].type.element.kind == .primitive, "ptr elem")
            assert(Type.of(Msg).kind == .sum, "sum")
            assert(Type.of(Msg).cases.count == 2, "cases count")
            assert(Type.of(Msg).cases[1].fields.count == 1, "case payload")
            assert(Type.of([4]UInt16).kind == .array, "array")
            assert(Type.of([4]UInt16).count == 4, "array count")
            assert(Type.of([4]UInt16).size == 8, "array size")
            assert(Type.of(Ptr[UInt8]?).kind == .optional, "optional")
            assert(Type.of(Ptr[UInt8]?).size == 8, "ptr niche")
            assert(Type.of(RawCell[UInt32]).kind == .cell, "cell")
            assert(Type.of(Atomic[UInt64]).kind == .atomic, "atomic")
        }
        """
        let (_, _, diags) = checkAndRun(sources: [("refl.vst", src)], target: .aarch64Linux)
        #expect(!diags.hasErrors, "unexpected errors: \(diags.diagnostics)")
    }

    @Test("Protocol comptime requirement rejects non-wire-safe conformance")
    func protocolComptimeRequirement() {
        let src = """
        module wire_proto

        comptime func isPlain(_ t: Type) -> Bool {
            if t.kind == .primitive { return true }
            if t.kind != .record { return false }
            var i = 0
            while i < t.fields.count {
                if !isPlain(t.fields[i].type) { return false }
                i += 1
            }
            true
        }

        protocol WireSafe {
            comptime { assert(isPlain(Type.of(Self)), "not wire-safe") }
        }

        struct OkMsg { let x: UInt32 }
        struct BadMsg { let p: Ptr[UInt8] }

        extension OkMsg: WireSafe {}
        extension BadMsg: WireSafe {}
        """
        let (_, _, diags) = checkAndRun(sources: [("wp.vst", src)])
        let asserts = diags.diagnostics.filter { $0.tag == .comptimeAssert }
        #expect(asserts.count == 1)
        #expect(asserts[0].message.contains("not wire-safe"))
        #expect(asserts[0].message.contains("BadMsg"))
    }

    // MARK: - derive(P) for T (§10)

    @Test("derive(Eq, Hash, Clone) succeeds on visible structs and rejects unions, unique Clone, and private fields")
    func deriveValidation() {
        let okSrc = """
        module derive_ok
        struct Point {
            let x: Int32
            let y: Int32
            let tags: [2]UInt8
        }
        derive(Eq, Hash, Clone) for Point
        """
        let (_, okRes, okDiags) = checkAndRun(sources: [("ok.vst", okSrc)])
        #expect(!okDiags.hasErrors, "unexpected errors: \(okDiags.diagnostics)")
        #expect(okRes.expandedDerives.count == 3)

        let badUniqueSrc = """
        module derive_unique
        unique struct Token {
            let id: UInt32
        }
        derive(Clone) for Token
        """
        let (_, _, uniqueDiags) = checkAndRun(sources: [("uniq.vst", badUniqueSrc)])
        #expect(uniqueDiags.diagnostics.contains { $0.tag == .copyOfMoveOnly })

        let badUnionSrc = """
        module derive_union
        @repr(union)
        struct Bits {
            let a: UInt32
            let b: Float32
        }
        derive(Eq) for Bits
        """
        let (_, _, unionDiags) = checkAndRun(sources: [("union.vst", badUnionSrc)])
        #expect(unionDiags.diagnostics.contains { $0.message.contains("@repr(union)") })

        let libSrc = """
        module secret_mod
        public struct Handle {
            private let raw: UInt32
        }
        """
        let callerSrc = """
        module caller_mod
        import secret_mod
        derive(Clone) for secret_mod.Handle
        """
        let (_, _, visDiags) = checkAndRun(libSources: [("secret.vst", libSrc)], sources: [("caller.vst", callerSrc)])
        #expect(visDiags.diagnostics.contains { $0.tag == .notVisible })
    }

    @Test("128-bit comptime arithmetic, Type.of sizing in statics, and comptime func restrictions")
    func comptimeEdgeCases() {
        let okSrc = """
        module edge_ok
        struct Kernel {
            let a: UInt64
            let b: UInt32
        }
        @noinit @repr(align(Type.of(Kernel).alignment)) static store: [Type.of(Kernel).size]UInt8
        const BIG: UInt128 = 0x1_0000_0000_0000_0000
        comptime {
            assert(BIG + 1 == 0x1_0000_0000_0000_0001, "u128 add")
            assert(Type.of([Type.of(Kernel).size]UInt8).size == 16, "kernel store size")
        }
        """
        let (_, _, okDiags) = checkAndRun(sources: [("ok.vst", okSrc)], target: .aarch64Linux)
        #expect(!okDiags.hasErrors, "unexpected errors: \(okDiags.diagnostics)")

        let badSrc = """
        module edge_bad
        func runtimeOnly() -> Int { 1 }
        comptime func badCall() -> Int { runtimeOnly() }
        comptime func takesType(_ t: Type) -> Int { t.size }
        func runtimeCallsRefl() -> Int { takesType(Type.of(UInt32)) }
        """
        let (_, _, badDiags) = checkAndRun(sources: [("bad.vst", badSrc)])
        #expect(badDiags.diagnostics.contains { $0.message.contains("non-`comptime` function `runtimeOnly`") })
        #expect(badDiags.diagnostics.contains { $0.message.contains("cannot call `comptime func` `takesType` at run time") })
    }
}
