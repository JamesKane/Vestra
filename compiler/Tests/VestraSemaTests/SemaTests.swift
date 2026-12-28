import Testing
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax

private func checkSources(libs: [(String, String)] = [], files: [(String, String)]) -> (TypedProgram, DiagnosticEngine, SourceManager) {
    let sm = SourceManager()
    let diag = DiagnosticEngine()
    let libASTs = libs.map { path, src -> SourceFileAST in
        let id = sm.addFile(path: path, content: src)
        return Parser.parse(file: sm.file(for: id), diagnostics: diag)
    }
    let fileASTs = files.map { path, src -> SourceFileAST in
        let id = sm.addFile(path: path, content: src)
        return Parser.parse(file: sm.file(for: id), diagnostics: diag)
    }
    let checker = TypeChecker(diagnostics: diag)
    let program = checker.check(libFiles: libASTs, sourceFiles: fileASTs)
    diag.flushDeferred()
    return (program, diag, sm)
}

@Test func closedModuleRejectsExternalDeclaration() {
    let (_, diag, _) = checkSources(
        libs: [("model.vst", "module probe.model\npublic struct S { public let x: Int }\n")],
        files: [("driver.vst", "module probe.model\npublic struct Forged { public let y: Int }\n")]
    )
    #expect(diag.diagnostics.contains { $0.tag == .closedModule })
}

@Test func visibilityMatrixPrivateFieldAndInternalFunc() {
    let lib = """
    module lib.secret
    func helper() -> Int { 1 }
    public struct Token {
        private let seal: UInt8
        public static func make() -> Token { Token(seal: 0) }
    }
    """
    let client = """
    module app
    import lib.secret
    func badInit() -> secret.Token { secret.Token(seal: 0) }
    func badHelper() -> Int { secret.helper() }
    func badDestruct(_ t: secret.Token) -> UInt8 {
        let secret.Token(seal: s) = t
        s
    }
    """
    let (_, diag, _) = checkSources(libs: [("secret.vst", lib)], files: [("app.vst", client)])
    let notVisCount = diag.diagnostics.filter { $0.tag == .notVisible }.count
    #expect(notVisCount >= 3)
}

@Test func bidirectionalLiteralsAndOptionalWrapping() {
    let (_, diag, sm) = checkSources(files: [("main.vst", """
    module main
    func f() -> UInt64? {
        let k: UInt64 = 1 << 32
        let opt: UInt64? = k
        let _ = opt
        k
    }
    """)])
    #expect(!diag.hasErrors, "\(diag.renderAll(using: sm))")
}

@Test func exhaustiveMatchRejectsMissingEnumCase() {
    let (_, diag, _) = checkSources(files: [("main.vst", """
    module main
    enum Color { case red, green, blue }
    func code(_ c: Color) -> Int {
        match c {
            case .red: 1
            case .green: 2
        }
    }
    """)])
    #expect(diag.diagnostics.contains { $0.tag == .nonExhaustive && $0.message.contains(".blue") })
}

@Test func bitCastSixRulesValidation() {
    let lib = """
    module lib.priv
    public struct Hidden {
        private let seal: UInt8
    }
    public unique struct UniqueByte {
        public let b: UInt8
    }
    public struct VisibleByte {
        public let b: UInt8
    }
    """
    let client = """
    module app
    import lib.priv

    func okCast() -> priv.VisibleByte {
        UInt8(7) as priv.VisibleByte
    }
    func badUnique() -> priv.UniqueByte {
        UInt8(0) as priv.UniqueByte
    }
    func badHiddenWrapped() -> [1]priv.Hidden {
        [UInt8(0)] as [1]priv.Hidden
    }
    func badBoolTarget() -> Bool {
        UInt8(1) as Bool
    }
    func badSizeMismatch() -> UInt32 {
        UInt8(1) as UInt32
    }
    func badGeneric[T](_ x: UInt8) -> T {
        x as T
    }
    """
    let (_, diag, _) = checkSources(libs: [("priv.vst", lib)], files: [("app.vst", client)])
    let invalidCasts = diag.diagnostics.filter { $0.tag == .invalidCast }
    #expect(invalidCasts.count == 5)
}

@Test func derivedMarkersAndAssertedSendable() {
    let (program, diag, sm) = checkSources(files: [("main.vst", """
    module main
    public struct Plain { public let x: UInt32 }
    public unique struct Owned { public let x: UInt32 }
    public linear struct MustUse { public let x: UInt32 }
    public struct CellWrap { public var c: RawCell[UInt32] }
    public struct SafeMutex { public var c: RawCell[UInt32] }
    // Safety: the cell is only reached under the lock.
    @asserted extension SafeMutex: Sendable {}
    """)])
    #expect(!diag.hasErrors, "\(diag.renderAll(using: sm))")

    let modID = program.symbols.findModule(fullName: "main")!
    func ty(_ name: String) -> TypeID {
        let sym = program.symbols[modID].members[name]!
        return program.types.intern(.nominal(sym, []))
    }

    #expect(program.rules.isTrivial(ty("Plain")) == true)
    #expect(program.rules.isTrivial(ty("Owned")) == false)
    #expect(program.rules.isDiscardable(ty("Owned")) == true)
    #expect(program.rules.isDiscardable(ty("MustUse")) == false)
    #expect(program.rules.isSendable(ty("CellWrap")) == true)
    #expect(program.rules.isShareable(ty("CellWrap")) == false)
    #expect(program.rules.isSendable(ty("SafeMutex")) == true)
}

@Test func throwsTryAndDoCatchValidation() {
    let (_, okDiag, okSm) = checkSources(files: [("ok.vst", """
    module ok
    enum Err { case io, eof }
    func readByte() throws(Err) -> UInt8 { throw .eof }
    func caller() throws(Err) -> UInt8 { try readByte() }
    func handler() -> UInt8 {
        do {
            try readByte()
        } catch .io {
            UInt8(1)
        } catch .eof {
            UInt8(2)
        }
    }
    """)])
    #expect(!okDiag.hasErrors, "\(okDiag.renderAll(using: okSm))")

    let (_, badMissingTry, _) = checkSources(files: [("b1.vst", """
    module b1
    enum Err { case io }
    func f() throws(Err) -> Int { 1 }
    func g() throws(Err) -> Int { f() }
    """)])
    #expect(badMissingTry.hasErrors)

    let (_, badPropagate, _) = checkSources(files: [("b2.vst", """
    module b2
    enum Err { case io }
    func f() throws(Err) -> Int { 1 }
    func g() -> Int { try f() }
    """)])
    #expect(badPropagate.hasErrors)
}

@Test func callArityLabelsInoutAndStructInitCompleteness() {
    let (_, diag, _) = checkSources(files: [("main.vst", """
    module main
    struct Pt { public var x: Int; public var y: Int }
    func add(to dst: inout Int, by delta: Int = 1) { dst += delta }
    func test() {
        var v = 0
        add(to: &v, by: 2)
        add(to: &v)
        add(to: v)
        add(wrong: &v)
        add(to: &v, by: 1, 2)
        let _ = Pt(x: 1)
        let _ = Pt(x: 1, x: 2)
    }
    """)])
    // Expected errors: missing `&`, wrong label, too many args, missing `y`, duplicate `x` (plus missing `y` on dup).
    #expect(diag.diagnostics.count >= 5)
}

@Test func mutabilityStaticSelfAndLoopBreakValidation() {
    let (_, diag, _) = checkSources(files: [("main.vst", """
    module main
    struct S {
        public let imm: Int
        public static func bad() -> Int { self.imm }
    }
    func test() {
        let x = 1
        x = 2
        var s = S(imm: 1)
        s.imm = 3
        break
    }
    """)])
    #expect(diag.diagnostics.count >= 4)
}

@Test func matchOptionalAndIntExhaustivenessAndPatternTypes() {
    let (_, diag, _) = checkSources(files: [("main.vst", """
    module main
    func badOpt(_ o: Int?) -> Int {
        match o {
            case nil: 0
        }
    }
    func badInt(_ n: Int) -> Int {
        match n {
            case "wrong": 1
        }
    }
    """)])
    // Missing non-nil arm on Optional, wrong literal pattern type on Int, non-exhaustive Int match.
    #expect(diag.diagnostics.count >= 3)
}

@Test func addrResolutionAndDecodedByteStringLength() {
    let (_, diag, sm) = checkSources(files: [("main.vst", """
    module main
    @noinit static BUF: [4]UInt32
    func f() -> MutPtr[UInt32] {
        let bytes: [2]UInt8 = b"\\x00\\n"
        let _ = bytes
        // Safety: BUF is a valid static buffer.
        with RawMemory {
            addr(BUF[0])
        }
    }
    """)])
    #expect(!diag.hasErrors, "\(diag.renderAll(using: sm))")
}

@Test func staticSendableDuplicateDeclAndOperatorValidation() {
    let (_, diag, _) = checkSources(files: [("main.vst", """
    module main
    static BAD_CELL: RawCell[UInt32] = RawCell(0)
    func dup() {}
    func dup() {}
    func badOps() {
        let _ = true + false
        let _ = 1 == "hello"
        let _ = UInt8(1.5)
        let _: dup = 0
    }
    """)])
    #expect(diag.diagnostics.count >= 6)
}

@Test func capabilitiesForbidSafetyCommentAndInterruptRow() {
    let (_, forbidDiag, _) = checkSources(files: [("driver.vst", """
    module driver
    forbid RawMemory, Mmio, Asm, Extern
    func badRow() using RawMemory {}
    func badWith() {
        // Safety: forbidden anyway
        with Asm {
            asm(volatile: true) { "nop" }
        }
    }
    @extern("C") func badExtern()
    """)])
    #expect(forbidDiag.diagnostics.filter { $0.tag == .forbiddenCapability }.count >= 3)

    let (_, missingSafety, _) = checkSources(files: [("unsafe.vst", """
    module unsafe_mod
    func noComment() {
        with RawMemory {}
    }
    """)])
    #expect(missingSafety.diagnostics.contains { $0.tag == .forbiddenCapability })

    let (_, irqDiag, _) = checkSources(files: [("irq.vst", """
    module irq
    public capability struct CanSleep { private let s: UInt8 }
    @interrupt func okIrq() {
        // Safety: register access inside IRQ
        with RawMemory, Mmio, Asm {}
    }
    @interrupt func badIrqRow() using RawMemory {}
    @interrupt func badIrqWith(_ s: CanSleep) {
        with CanSleep = s {}
    }
    """)])
    // The row, the `with`, and the parameter that is not a frame.
    #expect(irqDiag.diagnostics.filter { $0.tag == .interruptRow }.count == 3)
}

@Test func rank2BrandSkolemizationRejectsCrossBrandUse() {
    let (_, diag, _) = checkSources(files: [("brand.vst", """
    module brand
    struct Key[B] { public let id: Int }
    struct Lock[B] {
        public let id: Int
        public func open(_ k: Key[B]) {}
    }
    func withLock(_ body: nonescaping [B](Lock[B], Key[B]) -> Unit) {
        body(Lock(id: 0), Key(id: 0))
    }
    func test() {
        withLock({ [A] la, ka =>
            withLock({ [B] lb, kb =>
                la.open(ka)
                lb.open(kb)
                la.open(kb)
            })
        })
    }
    """)])
    #expect(diag.diagnostics.filter { $0.tag == .typeMismatch }.count == 1)
}

@Test func protocolConformancesSealedCoherenceAndAssocTypes() {
    let lib = """
    module lib.proto
    @sealed public protocol Sealed {
        func f() -> Int
    }
    public protocol Giver {
        type Item
        func give() -> Item
    }
    public struct Num { public let v: Int }
    """
    let client = """
    module app
    import lib.proto

    extension proto.Num: proto.Sealed {
        func f() -> Int { 1 }
    }
    extension proto.Num: proto.Giver {
        type Item = Int
        func give() -> Int { self.v }
    }
    @retroactive extension proto.Num: proto.Giver {
        type Item = Int
        func give() -> Int { self.v }
    }
    func forward[S: proto.Giver](_ s: S) -> S.Item { s.give() }
    """
    let (_, diag, _) = checkSources(libs: [("proto.vst", lib)], files: [("app.vst", client)])
    // Sealed violation + missing @retroactive on first Giver + duplicate conformance on second Giver.
    #expect(diag.diagnostics.filter { $0.tag == .typeMismatch }.count >= 3)
}

@Test func sendableClosureRejectsNonSendableCapture() {
    let (_, diag, _) = checkSources(files: [("send.vst", """
    module send
    struct CellHolder { public var c: RawCell[UInt32] }
    func spawn(_ f: @sendable nonescaping () -> Unit) { f() }
    func test() {
        let ok = 42
        spawn({ let _ = ok })
        let bad = CellHolder(c: RawCell(0))
        spawn({ let _ = bad })
    }
    """)])
    #expect(diag.diagnostics.filter { $0.tag == .notShareable }.count == 1)
}

@Test func latestSpecStoredAuthorityMatchStmtsAndMutSpanDowngrade() {
    let (_, okDiag, okSm) = checkSources(files: [("ok.vst", """
    module ok
    @noinit static BUF: [4]UInt32
    static READ_ONLY: UInt32 = 7
    func readOnly(_ s: Span[UInt8]) -> UInt { s.baseAddress }
    func test(_ b: Bool) -> Int {
        let p: Ptr[UInt32] = addr(READ_ONLY)
        let _ = p.address
        let mp: MutPtr[UInt32] = addr(BUF[0])
        let _ = mp.address
        var arr: [4]UInt8 = [0; 4]
        let _ = readOnly(arr.mutSpan())
        match b {
            case true: return 1
            case false: return 2
        }
    }
    """)])
    #expect(!okDiag.hasErrors, "\(okDiag.renderAll(using: okSm))")

    let (_, badCapDiag, _) = checkSources(files: [("bad_cap.vst", """
    module bad_cap
    capability struct Token { private let seal: UInt8 }
    func needs() using Token {}
    struct Wrap { let t: Token }
    static parked: Wrap = Wrap(t: Token(seal: 0))
    """)])
    #expect(badCapDiag.diagnostics.contains { $0.tag == .forbiddenCapability })
}

@Test func phase3AuditFixesWhenCfgGenericExtBoundsRowPolyAndBrandDyn() {
    let (_, okDiag, okSm) = checkSources(files: [("ok.vst", """
    module ok
    @when(cfg.arch == .aarch64)
    func barrier() {}
    @when(cfg.arch == .riscv64)
    func barrier() {}

    struct Box[T] { public let value: T }
    extension[T] Box[T] {
        public func get() -> T { self.value }
    }

    capability struct MyCap {
        private let s: UInt8
        public func ping() -> Int { 1 }
    }
    func useCap() using MyCap -> Int {
        MyCap.ping()
    }
    """)])
    #expect(!okDiag.hasErrors, "\(okDiag.renderAll(using: okSm))")

    let (_, badDiag, _) = checkSources(files: [("bad.vst", """
    module bad
    forbid RawMemory

    @when(123)
    func badWhen() {}

    func badFnType(_ f: () using RawMemory -> Unit) {}

    func badRowPoly[using C](_ p: Ptr[UInt32]) using C -> UInt32 {
        volatileLoad(p)
    }

    unique struct Owned { public let x: Int }
    struct CopyBox[T: Copyable] { public let v: T }
    func badExplicitGeneric(_ x: CopyBox[Owned]) {}

    protocol Base { func a() -> Int }
    protocol Sub: Base { func b() -> Int }
    struct S { public let x: Int }
    extension S: Sub {
        func b() -> Bool { true }
    }

    protocol Tag { func id() -> Int }
    struct Key[B] { public let n: Int }
    extension[B] Key[B]: Tag { func id() -> Int { self.n } }
    func withKey(_ f: nonescaping [B](Key[B]) -> Unit) { f(Key(n: 0)) }
    func badBrandDyn() {
        withKey({ [A] k =>
            let _: dyn Tag = k
        })
    }
    """)])
    // Expected: bad @when predicate, forbid RawMemory on fn type, row-poly missing Mmio,
    // CopyBox[Owned] bound failure, Sub missing Base + wrong return type on b(), and brand -> dyn Tag.
    #expect(badDiag.diagnostics.count >= 7)
}

@Test func builtInViewsPointersAndAtomics() {
    let (_, ok, okSm) = checkSources(files: [("ok.vst", """
    module ok
    struct Slot { let owner: Atomic[UInt64] }
    static one: Atomic[UInt32] = Atomic(0)
    @nopanic
    func quotient(_ a: UInt64, _ b: UInt64) -> UInt64 { a.dividingChecked(b) ?? 0 }
    func f() {
        let old = one.fetchAdd(1, order: .relaxed)
        let (done, found) = one.compareExchange(expected: old, desired: 2, success: .acqRel, failure: .acquire)
        var n: UInt8 = 0
        var w = MutSpan.of(&n)
        w[0] = 1
    }
    """)])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: okSm))")

    let (_, bad, _) = checkSources(files: [("bad.vst", """
    module bad
    static one: Atomic[UInt32] = Atomic(0)
    func f() {
        one.store(1, order: .acquire)
        let x = one.load(order: .release)
        let y = one.compareExchange(expected: 0, desired: 1, success: .relaxed, failure: .seqCst)
        let n: UInt8 = 0
        let w = MutSpan.of(&n)
        let s = Span.of(1)
    }
    """)])
    #expect(bad.diagnostics.count >= 5)
}

@Test func asNeedsAFixedLayoutButNotEqualAlignment() {
    let (_, ok, okSm) = checkSources(files: [("ok.vst", """
    module ok
    @repr(C) struct Pair { let a: UInt32; let b: UInt32 }
    func f(_ bytes: [8]UInt8) -> Pair { bytes as Pair }
    """)])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: okSm))")

    let (_, bad, _) = checkSources(files: [("bad.vst", """
    module bad
    struct Pair { let a: UInt32; let b: UInt32 }
    func f(_ bytes: [8]UInt8) -> Pair { bytes as Pair }
    """)])
    #expect(bad.diagnostics.contains { $0.tag == .invalidCast })
}

@Test func writableResultsNeedAWritableSource() {
    let bad = [
        "func f(_ a: read MutSpan[UInt8]) -> MutSpan[UInt8] { panic(\"x\") }",
        "@disjoint func f(_ a: inout [4]UInt8) -> MutSpan[UInt8] { a.mutSpan() }",
        "@disjoint func f(_ a: read [4]UInt8) -> Int { 0 }",
    ]
    for source in bad {
        let (_, diagnostics, _) = checkSources(files: [("bad.vst", "module bad\n" + source)])
        diagnostics.flushDeferred()
        #expect(diagnostics.hasErrors, "accepted: \(source)")
    }
    let ok = [
        "func f(_ a: inout [4]UInt8) -> MutSpan[UInt8] { a.mutSpan() }",
        "func f(_ a: sink MutSpan[UInt8]) -> MutSpan[UInt8] { a }",
        "@disjoint func f(_ a: read [4]UInt8) -> MutSpan[UInt8] { panic(\"x\") }",
    ]
    for source in ok {
        let (_, diagnostics, sources) = checkSources(files: [("ok.vst", "module ok\n" + source)])
        diagnostics.flushDeferred()
        #expect(!diagnostics.hasErrors, "\(diagnostics.renderAll(using: sources))")
    }
}

@Test func capabilityStructsAndRowModes() {
    let (_, ok, okSm) = checkSources(files: [("ok.vst", """
    module ok
    capability struct Clock { var ticks: Int
        inout func tick() { self.ticks += 1 }
    }
    func advance() using inout Clock { Clock.tick() }
    func run(_ start: sink Clock) {
        var c = start
        with Clock = &c { advance() }
    }
    """)])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: okSm))")

    let (_, bad, _) = checkSources(files: [("bad.vst", """
    module bad
    capability struct Clock { var ticks: Int
        inout func tick() { self.ticks += 1 }
    }
    func advance() using inout Clock { }
    func readOnly() using Clock {
        advance()
        Clock.tick()
    }
    struct Counter { var n: Int
        inout func bump() { self.n += 1 }
    }
    func f(_ c: Counter) { c.bump() }
    func twice(_ c: sink Clock) { let a = copy c }
    """)])
    #expect(bad.diagnostics.contains { $0.message.contains("inout Clock") })
    #expect(bad.diagnostics.contains { $0.message.contains("bound `read`") })
    #expect(bad.diagnostics.contains { $0.message.contains("cannot mutate") })
}

@Test func functionValuesKeepTheirRow() {
    let (_, bad, _) = checkSources(files: [("bad.vst", """
    module bad
    func needs() using RawMemory {}
    func run(_ f: nonescaping () -> Unit) { f() }
    func a() { run(needs) }
    func b() {
        // Safety: test
        with RawMemory { run({ needs() }) }
    }
    """)])
    #expect(bad.diagnostics.contains { $0.tag == .typeMismatch })
    #expect(bad.diagnostics.contains { $0.tag == .missingCapability })
}

private let errorTypes = """
struct DbError { let code: Int }
struct Timeout { let ms: Int }
enum NetError { case refused, reset }
func fetch() throws(DbError | Timeout) -> Int { 1 }
func dial() throws(NetError) -> Int { 1 }

"""

@Test func errorSetsWidenAndMustBeHandled() {
    let (_, ok, okSm) = checkSources(files: [("ok.vst", "module ok\n" + errorTypes + """
    func pass() throws(DbError | Timeout | NetError) -> Int { (try fetch()) + (try dial()) }
    func recover() throws(DbError) -> Int {
        do { try fetch() }
        catch Timeout(let t) { t.ms }
        catch let e { throw e }
    }
    func cases() -> Int {
        do { try dial() }
        catch .refused { 1 }
        catch .reset { 2 }
    }
    """)])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: okSm))")

    for bad in [
        "func f() throws(DbError) -> Int { try fetch() }",
        "func f() -> Int { do { try fetch() } catch Timeout(let t) { 0 } }",
        "func f() -> Int { do { try dial() } catch .refused { 1 } }",
        "func f() -> Int { do { try fetch() } catch NetError(let e) { 0 } catch { 1 } }",
        "func f() -> Int { do { throw DbError(code: 1) } catch { 1 } }",
        "func f(_ g: nonescaping () -> Int) {} func h() throws(DbError | Timeout) { f({ try fetch() }) }",
        "struct S { let e: DbError | Timeout }",
    ] {
        let (_, diag, _) = checkSources(files: [("bad.vst", "module bad\n" + errorTypes + bad)])
        #expect(diag.hasErrors, "\(bad)")
    }
}

private let effectfulHOFs = """
capability struct Db { private let t: Unit }
capability struct Log { private let t: Unit }
struct DbError {}
struct Timeout {}
func query() using Db throws(DbError) -> Int { 1 }
func note() using Log {}
capability struct Regs { private let c: RawCell[UInt32] }
func touch() using Regs {}
func wait() throws(Timeout) {}
func retry[using C, throws E](_ body: nonescaping () using C throws(E) -> Int) using C throws(E) -> Int { try body() }
func shared[using C: Shareable](_ body: nonescaping () using C -> Unit) using C { body() }

"""

@Test func rowsAndErrorSetsAreInferredFromClosures() {
    let (_, ok, okSm) = checkSources(files: [("ok.vst", "module ok\n" + effectfulHOFs + """
    func f() using Db, Log throws(DbError | Timeout) -> Int {
        try retry({
            note()
            try wait()
            return try query()
        })
    }
    func g() -> Int { retry({ 1 }) }
    func h() using Db throws(DbError) -> Int { try retry(query) }
    func i(_ d: sink Db) { with Db = d { _ = retry({ using (Db) => 1 }) } }
    """)])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: okSm))")

    for bad in [
        "func f() throws(DbError) -> Int { try retry({ try query() }) }",
        "func f() using Db -> Int { retry({ try query() }) }",
        "func f() using Db throws(Timeout) -> Int { try retry(query) }",
        "func f() -> Int { retry({ try wait()\n return 1 }) }",
        "func f() using Regs { shared({ touch() }) }",
        "func f() using Log { retry({ using (Db) => 1 }) }",
        "func f[throws E](_ e: E) {}",
    ] {
        let (_, diag, _) = checkSources(files: [("bad.vst", "module bad\n" + effectfulHOFs + bad)])
        #expect(diag.hasErrors, "\(bad)")
    }
}

private let closureFixture = """
capability struct Db { private let seal: UInt8 }
func find() using Db -> Int { 1 }
func one() -> Int { 1 }
linear struct Ticket { sink func redeem() {} }
func run[F: () -> Int](_ f: sink F) -> Int { f() }
func once[F: linear () -> Unit](_ f: sink F) { f() }
func threads[F: (() -> Unit) & Sendable](_ f: sink F) { f() }

"""

@Test func closuresHaveTheirOwnTypes() {
    let (_, ok, okSm) = checkSources(files: [("ok.vst", "module ok\n" + closureFixture + """
    struct Hold[F: () using Db -> Int] { let body: F }
    func make() -> some () -> Int { { 2 } }
    func f(_ t: sink Ticket) using Db {
        _ = Hold(body: { find() })
        _ = run(one)
        _ = make()
        once({ t.redeem() })
        let n = 3
        let g = { n + 1 }
        _ = g()
        threads({ _ = n })
        let p: fn() -> Int = one
        _ = run(p)
    }
    """)])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: okSm))")

    for bad in [
        "func f(_ g: () -> Int) {}",
        "struct S { let body: () -> Int }",
        "func f() using Db { _ = run({ find() }) }",
        "func f() { var n = 0\n let g = { n += 1 } }",
        "func f(_ s: Span[UInt8]) { let g = { s.count } }",
        "func f() { var n = 0\n let p: fn() -> Int = { n } }",
        "func f(_ p: fn() -> Int) { let q: fn() using Db -> Int = p }",
        "func f(_ c: sink RawCell[UInt32]) { threads({ let x = c.ptr() })\n let y = c }\nstruct W { let p: Ptr[UInt8] } func g(_ w: sink W) { threads({ let a = w.p }) }",
    ] {
        let (_, diag, _) = checkSources(files: [("bad.vst", "module bad\n" + closureFixture + bad)])
        #expect(diag.hasErrors, "\(bad)")
    }
}

private let withoutFixture = """
protocol Alloc { func grab() -> Int }
struct Arena { let n: Int }
extension Arena: Alloc { func grab() -> Int { 1 } }
func plain() {}
@without(Alloc) func quiet(_ n: Int) -> Int { n }
struct Guard { var n: Int
    deinit {} }

"""

@Test func withoutCoversTheWholeCall() {
    let (_, ok, okSm) = checkSources(files: [("ok.vst", "module ok\n" + withoutFixture + """
    @without(Alloc) func f(_ a: Int) -> Int { let (b, _) = a.addingChecked(1); return quiet(quiet(b)) }
    """)])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: okSm))")

    for bad in [
        "@without(Alloc) func f() { plain() }",
        "@without(Alloc) func f(_ a: Arena) -> Int { a.grab() }",
        "@without(Alloc) func f[A: Alloc](_ a: A) -> Int { a.grab() }",
        "@without(Alloc) func f(_ g: nonescaping () -> Unit) { g() }",
        "@without(Alloc) func f() using Alloc {}",
        "@without(Alloc) func f(_ a: sink Arena) { with Alloc = a {} }",
        "func f(_ g: nonescaping @without(Alloc) () -> Unit) {}",
    ] {
        let (_, diag, _) = checkSources(files: [("bad.vst", "module bad\n" + withoutFixture + bad)])
        #expect(diag.hasErrors, "\(bad)")
    }
}

@Test func unreachableStatementsAreErrors() {
    let bad = [
        "func f() { return\n let x = 1 }",
        "func f() { var n = 0\n while true { n = 1 }\n n = 2 }",
        "func f(c: Bool) -> Int { if c { return 1 } else { return 2 }\n return 3 }",
        "func f() { while true { break\n let x = 1 } }",
        "func f() { panic(\"x\")\n let x = 1 }",
    ]
    for source in bad {
        let (_, diagnostics, _) = checkSources(files: [("bad.vst", "module bad\n" + source)])
        #expect(diagnostics.diagnostics.contains { $0.tag == .unreachable }, "accepted: \(source)")
    }
    let ok = [
        "func f() { var n = 0\n while true { break }\n n = 2 }",
        "func f() { var n = 0\n outer: while true { while true { break outer } }\n n = 2 }",
        "func f(c: Bool) -> Int { if c { return 1 }\n return 3 }",
        "func f() -> Int { while true { } }",
    ]
    for source in ok {
        let (_, diagnostics, sources) = checkSources(files: [("ok.vst", "module ok\n" + source)])
        #expect(!diagnostics.hasErrors, "\(diagnostics.renderAll(using: sources))")
    }
}

@Test func tryIsAnOperatorOnAResult() {
    let prelude = """
    module m
    struct Bad { let code: Int }
    func may() throws(Bad) -> Int { 1 }
    func settle[T, throws E](_ slot: inout Result[T, E]?) throws(E) -> T {
        if let r = slot.take() { return try r }
        panic("none")
    }

    """
    let good = [
        "func f() throws(Bad) -> Int { let r = may()\n try r }",
        "func f(_ a: inout Result[Int, Bad]?) throws(Bad) -> Int { try settle(&a) }",
    ]
    let bad = [
        "func f() -> Int { may() }",
        "func f() throws(Bad) -> Int { let n = 1\n try n }",
    ]
    for body in good {
        let (_, diags, sm) = checkSources(files: [("m.vst", prelude + body)])
        #expect(!diags.hasErrors, "\(diags.renderAll(using: sm))")
    }
    for body in bad {
        let (_, diags, _) = checkSources(files: [("m.vst", prelude + body)])
        #expect(diags.hasErrors, "\(body)")
    }
}

@Test func aTypeParameterWrapsIntoAnOptional() {
    let (_, diags, sm) = checkSources(files: [("m.vst", "module m\nfunc wrapped[T](_ v: sink T) -> T? { v }")])
    #expect(!diags.hasErrors, "\(diags.renderAll(using: sm))")
}

@Test func aClosureIsCheckedWhileItsResultIsStillOpen() {
    let prelude = """
    module m
    func twice[A](_ body: nonescaping () -> A) -> A { body() }

    """
    let good = ["func f() -> Int { twice({ 7 }) }", "func f() -> UInt8 { twice({ 7 }) }"]
    for body in good {
        let (_, diags, sm) = checkSources(files: [("m.vst", prelude + body)])
        #expect(!diags.hasErrors, "\(diags.renderAll(using: sm))")
    }
    let (_, diags, _) = checkSources(files: [("m.vst", prelude + "func f() -> Bool { let n = twice({ 7 })\n n }")])
    #expect(diags.hasErrors)
}

@Test func aSendableLinearClosureMayChangeWhatItBorrows() {
    let prelude = """
    module m
    func once(_ body: sink @sendable nonescaping linear () -> Unit) { body() }
    func many(_ body: @sendable nonescaping () -> Unit) { body() }

    """
    let (_, diags, sm) = checkSources(files: [("m.vst", prelude + "func f() { var n = 0\n once({ n = 1 }) }")])
    // `nonescaping linear` is itself still reported as unimplemented.
    #expect(!diags.renderAll(using: sm).contains("cannot mutate"))
    let (_, bad, badSm) = checkSources(files: [("m.vst", prelude + "func f() { var n = 0\n many({ n = 1 }) }")])
    #expect(bad.renderAll(using: badSm).contains("cannot mutate"))
}

@Test func aWithBlockHasTheValueOfItsBody() {
    let prelude = "module m\nfunc id(_ n: Int) -> Int { n }\nfunc f() -> Int {\n// Safety: no memory is touched.\n"
    let (_, diags, sm) = checkSources(files: [("m.vst", prelude + "let n = with RawMemory { id(1) }\n n }")])
    #expect(!diags.hasErrors, "\(diags.renderAll(using: sm))")
    let (_, bad, _) = checkSources(files: [("m.vst", prelude + "let n: Bool = with RawMemory { id(1) }\n 1 }")])
    #expect(bad.hasErrors)
}

@Test func aCatchArmShowsWhatAnErrorSetContains() {
    let prelude = """
    module m
    struct Stop { let n: Int }
    struct Other { let n: Int }
    func retry[throws E: Discardable](_ body: nonescaping () throws(E) -> Int) throws(E) -> Int {

    """
    let (_, diags, sm) = checkSources(files: [("m.vst", prelude + "do { return try body() }\n catch Stop(let c) { throw c }\n catch { }\n try body() }")])
    #expect(!diags.hasErrors, "\(diags.renderAll(using: sm))")
    let (_, bad, _) = checkSources(files: [("m.vst", prelude + "do { return try body() }\n catch Stop(let c) { throw Other(n: 1) }\n catch { }\n try body() }")])
    #expect(bad.hasErrors)
}

@Test func anAssertedExtensionKeepsItsBounds() {
    let prelude = """
    module m
    struct Raw { let p: MutPtr[Int] }
    struct Box[T] { let p: MutPtr[Int]
        let v: T? }
    // Safety: nothing is ever read through `p`.
    @asserted extension[T: Shareable] Box[T]: Shareable {}
    func need[V: Shareable](_ v: V) {}

    """
    let (_, diags, sm) = checkSources(files: [("m.vst", prelude + "func f(_ b: Box[Int]) { need(b) }")])
    #expect(!diags.hasErrors, "\(diags.renderAll(using: sm))")
    let (_, bad, _) = checkSources(files: [("m.vst", prelude + "func f(_ b: Box[Raw]) { need(b) }")])
    #expect(bad.hasErrors)
}

@Test func onlyAFiberCanSuspend() {
    let ok = "module m\nfunc f() using Suspend { Fiber.pause() }"
    let (_, diags, sm) = checkSources(files: [("m.vst", ok)])
    #expect(!diags.hasErrors, "\(diags.renderAll(using: sm))")
    let bad = [
        "func f() { Fiber.pause() }",
        "func g() using Suspend {}\nfunc f() { with Suspend = 1 { g() } }",
        "func f() using inout Suspend {}",
    ]
    for body in bad {
        let (_, errors, _) = checkSources(files: [("m.vst", "module m\n" + body)])
        #expect(errors.hasErrors, "\(body)")
    }
}

@Test func aProtocolCapabilityCanBeBoundAndInferred() {
    let prelude = """
    module m
    protocol Db: Shareable { func user(_ id: Int) -> Int }
    struct Fake { let base: Int }
    extension Fake: Db { func user(_ id: Int) -> Int { self.base + id } }
    func run[using C](_ body: nonescaping () using C -> Int) using C -> Int { body() }
    func load() using Db -> Int { run({ Db.user(1) }) }

    """
    let (_, diags, sm) = checkSources(files: [("m.vst", prelude + "func demo() -> Int { with Db = Fake(base: 1) { load() } }")])
    #expect(!diags.hasErrors, "\(diags.renderAll(using: sm))")
    for body in ["func demo() -> Int { load() }", "func demo() -> Int { run({ Db.user(1) }) }"] {
        let (_, errors, _) = checkSources(files: [("m.vst", prelude + body)])
        #expect(errors.hasErrors, "\(body)")
    }
}

@Test func suspensionLimitsAsmProtocolsAndBudgets() {
    let prelude = """
    module s4
    public protocol Db: Shareable { @stack(max: 512) func user() using Suspend -> Int }
    public protocol Bad: Shareable { func user() using Suspend -> Int }
    func take(_ g: @stack(max: 512) fn() using Suspend -> Unit) {}

    """
    let asm = "// Safety: a no-op.\n with Asm { asm(options: [nomem]) { \"nop\" } }"
    let good = [
        "func f() {\n \(asm) }",
        "func f(_ d: dyn Db) {}",
        "func f[T: Bad](_ v: T) {}",
        "func f(_ g: @stack(max: 256) fn() using Suspend -> Unit) { take(g) }",
    ]
    let bad: [(String, DiagnosticTag)] = [
        ("func f() using Suspend {\n \(asm) }", .asmInSuspending),
        ("func f(_ d: dyn Bad) {}", .typeMismatch),
        ("func f() using Bad {}", .typeMismatch),
        ("func f(_ g: @stack(max: 1024) fn() using Suspend -> Unit) { take(g) }", .typeMismatch),
    ]
    for body in good {
        let (_, diags, sm) = checkSources(files: [("s4.vst", prelude + body)])
        #expect(!diags.hasErrors, "\(body): \(diags.renderAll(using: sm))")
    }
    for (body, tag) in bad {
        let (_, diags, _) = checkSources(files: [("s4.vst", prelude + body)])
        #expect(diags.diagnostics.contains { $0.tag == tag }, "\(body)")
    }
}

@Test func suspendingFunctionsMayNotRecurse() {
    let prelude = """
    module s5
    func tick() using Suspend { Fiber.pause() }
    func run(_ f: nonescaping () using Suspend -> Unit) using Suspend { f() }
    func pass(_ f: nonescaping () using Suspend -> Unit) using Suspend { run(f) }
    func drop(_ f: nonescaping () using Suspend -> Unit) using Suspend { tick() }

    """
    let good = [
        "func a(_ n: Int) { if n > 0 { a(n - 1) } }",
        "func a() using Suspend { run({ tick() }) }",
        "func a() using Suspend { drop({ a() }) }",
    ]
    let bad = [
        "func a() using Suspend { a() }",
        "func a() using Suspend { b() }\nfunc b() using Suspend { a() }",
        "func a() using Suspend { pass({ a() }) }",
        "func a() using Suspend { run(a) }",
        "func a() using Suspend { let g: nonescaping () using Suspend -> Unit = { a() }\n run(g) }",
    ]
    for body in good {
        let (_, diags, sm) = checkSources(files: [("s5.vst", prelude + body)])
        #expect(!diags.hasErrors, "\(body): \(diags.renderAll(using: sm))")
    }
    for body in bad {
        let (_, diags, _) = checkSources(files: [("s5.vst", prelude + body)])
        #expect(diags.diagnostics.contains { $0.tag == .suspendingRecursion }, "\(body)")
    }
}

@Test func closureResultsAndDroppedResultsAreChecked() {
    let head = "module m\nfunc run(_ f: nonescaping () -> Int) -> Int { f() }\nfunc two() -> Int { 2 }\n"
    let (_, ok, sm) = checkSources(files: [("ok.vst", head + """
    func f() -> StrConst { _ = run({ return 1 }); "" }
    @discardable func quiet() -> Int { 1 }
    func g() { quiet()
     _ = two() }
    """)])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: sm))")
    for bad in [
        "func f() { _ = run({ \"a\" }) }",
        "func f() -> StrConst { _ = run({ return \"s\" }); \"\" }",
        "func f() { _ = run({ a => 1 }) }",
        "func f() { two() }",
        "func f() { two()\n let x = 1 }",
    ] {
        let (_, diag, _) = checkSources(files: [("bad.vst", head + bad)])
        #expect(diag.hasErrors, "\(bad)")
    }
}

@Test func operatorsCapabilitiesAndConformancesAreChecked() {
    let head = "module m\ncapability struct A { private let t: Unit }\nstruct P { let x: Int }\n"
    for bad in [
        "func f(a: P, b: P) -> Bool { a == b }",
        "func f(a: [2]Int, b: [2]Int) -> Bool { a < b }",
        "func f(a: UInt8) -> UInt8 { -a }",
        "const X: Int = true",
        "func f() using P {}",
        "func f() using Int {}",
        "func f() { with A { } }",
        "protocol Q { func q() }\nextension P: Q { func q() using A {} }",
        "protocol Q { @nopanic func q() }\nextension P: Q { func q() {} }",
    ] {
        let (_, diag, _) = checkSources(files: [("bad.vst", head + bad)])
        #expect(diag.hasErrors, "\(bad)")
    }
}

@Test func matchCoverageFollowsNestedPatternsAndCaseNames() {
    let head = "module m\nenum E { case a(Bool), b }\nconst K: Int = 1\n"
    let (_, ok, sm) = checkSources(files: [("ok.vst", head + """
    func f(e: E) -> Int { match e { case .a(true): 1
     case .a(false): 2
     case b: 3 } }
    func g(n: Int) -> Int { match n { case K: 1
     default: 2 } }
    func h(p: (Bool, Bool)) -> Int { match p { case (true, _): 1
     case (false, true): 2
     case (false, false): 3 } }
    """)])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: sm))")
    for bad in [
        "func f(e: E) { match e { case .a(true): {}\n case .b: {} } }",
        "func f(n: Int) { match n { case zz: {}\n default: {} } }",
        "func f(e: E) { match e { case .a(let x) | .b: {} } }",
    ] {
        let (_, diag, _) = checkSources(files: [("bad.vst", head + bad)])
        #expect(diag.hasErrors, "\(bad)")
    }
}

@Test func declarationRulesAreChecked() {
    for bad in [
        "struct S { let a: Int\n let a: Int }",
        "struct S { var s: S? }",
        "enum E { case a, a }",
        "enum E: UInt8 { case a = 255, b }",
        "struct S {}\nextension S: Trivial {}",
        "struct S {}\nextension S { func f() {} }\nextension S { func f() {} }",
    ] {
        let (_, diag, _) = checkSources(files: [("bad.vst", "module bad\n" + bad)])
        #expect(diag.hasErrors, "\(bad)")
    }
}

@Test func viewsAreWrittenOnlyThroughMutablePlaces() {
    let head = "module m\nstruct R { var slots: MutSpan[Int] }\n"
    let (_, ok, sm) = checkSources(files: [("ok.vst", head + """
    func f(_ w: sink MutSpan[Int]) { w[0] = 1 }
    func g(_ d: inout MutSpan[Int]) { d[0] = 1 }
    func h() { var a = [1, 2]
     var s = a.mutSpan()
     s[0] = 2 }
    """)])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: sm))")
    for bad in [
        "func f(_ t: R) { t.slots[0] = 1 }",
        "func f() { var a = [1]\n let s = a.mutSpan()\n s[0] = 2 }",
        "func f() { let a = [1]\n var s = a.mutSpan() }",
        "func f(_ o: Int?) { _ = o.take() }",
        "func f(_ d: MutSpan[Int]) { d[0] = 1 }",
    ] {
        let (_, diag, _) = checkSources(files: [("bad.vst", head + bad)])
        #expect(diag.hasErrors, "\(bad)")
    }
}

@Test func constantsMemoryAndIterationAreChecked() {
    let head = "module m\n@repr(union) struct U { var a: UInt32\n var b: Float32 }\n"
    let (_, ok, sm) = checkSources(files: [("ok.vst", head + """
    func f() { let a: Int8 = -128
     var u = U(a: 1)
     u.a = 2 }
    """)])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: sm))")
    for bad in [
        "func f() { let x: UInt8 = 300 }",
        "func f() { let x: Int8 = 128 }",
        "func f(a: UInt8) -> UInt8 { a << 8 }",
        "func f(a: Int) -> Int { a / 0 }",
        "func f(u: U) -> UInt32 { u.a }",
        "@noinit static b: [4]UInt8\nfunc f() -> UInt8 { b[0] }",
        "const X: Atomic[Int] = Atomic(0)",
        "struct S { var a: Int }\nfunc f(x: Atomic[S]) {}",
        "struct S { var a: Int }\nfunc f(p: Ptr[S]) using Mmio { _ = volatileLoad(p) }",
        "func f(a: Int) { for i in a {} }",
    ] {
        let (_, diag, _) = checkSources(files: [("bad.vst", head + bad)])
        #expect(diag.hasErrors, "\(bad)")
    }
}

@Test func resultCasesAndOptionalCallsAreUsable() {
    let (_, ok, sm) = checkSources(files: [("ok.vst", """
    module ok
    enum E { case a, b }
    struct S { var n: Int
     func get() -> Int { self.n } }
    func f() throws(E) -> Int { 1 }
    func h() -> Int { match f() { case .ok(let v): v
     case .err(_): 0 } }
    func g() -> Result[Int, E] { .ok(1) }
    func m(_ o: S?) -> Int? { o?.get() }
    """)])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: sm))")
}

@Test func typeAliasesAreTransparent() {
    let (_, ok, sm) = checkSources(files: [("ok.vst", """
    module ok
    typealias Two[T] = (T, T)
    typealias P = Point
    struct Point { let x: Int }
    func f(_ b: Two[UInt8]) -> (UInt8, UInt8) { b }
    func g() -> Int { let p: P = P(x: 1)
     p.x }
    """)])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: sm))")
    let (_, bad, _) = checkSources(files: [("bad.vst", "module bad\ntypealias L = L\nfunc k(_ a: L) {}")])
    #expect(bad.hasErrors)
}

@Test func genericExtensionsAndDerivesHoldWhereTheirBoundsDo() {
    let source = """
    module m
    protocol Show { func show() -> Int }
    struct A {}
    extension A: Show { func show() -> Int { 1 } }
    struct B {}
    struct Box[T] { let value: T }
    extension[T: Show] Box[T]: Show {
        func show() -> Int { self.value.show() }
    }
    struct Pair[T] { let a: T
     let b: T }
    derive[T: Eq](Eq) for Pair[T]
    func use_[S: Show](_ s: S) -> Int { s.show() }
    """
    let (_, ok, sm) = checkSources(files: [("ok.vst", source + """

    func f(_ b: Box[A]) -> Int { use_(b) + b.show() }
    func g(a: Pair[Int], b: Pair[Int]) -> Bool { a == b }
    """)])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: sm))")
    for use in ["func f(_ b: Box[B]) -> Int { use_(b) }", "func f(_ b: Box[B]) -> Int { b.show() }",
                "func f(a: Pair[B], b: Pair[B]) -> Bool { a == b }"] {
        let (_, bad, _) = checkSources(files: [("bad.vst", source + "\n" + use)])
        #expect(bad.hasErrors, "\(use)")
    }
}

@Test func defaultedParametersMayBeSkippedByLabel() {
    let prelude = "module m\nfunc f(a: Int = 0, b: Int = 1, c: Int) -> Int { a + b + c }\n"
    let (_, ok, sm) = checkSources(files: [("ok.vst", prelude + "func g() -> Int { f(c: 3) + f(b: 1, c: 2) + f(a: 1, c: 2) }")])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: sm))")
    for use in ["f(b: 1)", "f(c: 1, b: 2)"] {
        let (_, bad, _) = checkSources(files: [("bad.vst", prelude + "func g() -> Int { \(use) }")])
        #expect(bad.hasErrors, "\(use)")
    }
}

@Test func matchTellsErrorSetMembersApart() {
    let prelude = """
    module m
    enum Db { case timeout, gone }
    struct Cancelled { let why: Int }
    func f() throws(Db | Cancelled) -> Int { 1 }

    """
    let (_, ok, sm) = checkSources(files: [("ok.vst", prelude + """
    func g() -> Int { match f() { case .ok(let v): v
     case .err(Db(.timeout)): 1
     case .err(Db(.gone)): 2
     case .err(Cancelled(Cancelled(why: let w))): w } }
    """)])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: sm))")
    let (_, bad, _) = checkSources(files: [("bad.vst", prelude + """
    func h() -> Int { match f() { case .ok(let v): v
     case .err(Db(.timeout)): 1
     case .err(Cancelled(_)): 2 } }
    """)])
    #expect(bad.hasErrors)
}

@Test func rulesThatWereNotChecked() {
    for source in ["func a(_ x: Int) -> Int { x ?? 0 }", "func b() { let x = Int\n _ = x }", "func c() { let x = RawMemory\n _ = x }",
                   "func f[T]() -> Int { 0 }\nfunc g() -> Int { f() }", "struct H[const K: Float64] {}",
                   "func k(_ x: inout Int = 1) {}", "func k(_ x: Int = true) {}", "func l() { for i in UInt8(0)..<Int16(4) { _ = i } }"] {
        let (_, bad, _) = checkSources(files: [("bad.vst", "module bad\n" + source)])
        #expect(bad.hasErrors, "\(source)")
    }
}

@Test func dynCompatibility() {
    for source in ["protocol A { func same(_ other: Self) -> Bool }\nfunc a(_ x: dyn A) {}",
                   "protocol B { func make[T](_ x: T) }\nfunc b() using B {}"] {
        let (_, bad, _) = checkSources(files: [("bad.vst", "module bad\n" + source)])
        #expect(bad.hasErrors, "\(source)")
    }
}

@Test func staticsAreInitializedAtCompileTime() {
    for source in ["func g() -> Int { 1 }\nstatic a: Int = g()", "static b: Int"] {
        let (_, bad, _) = checkSources(files: [("bad.vst", "module bad\n" + source)])
        #expect(bad.hasErrors, "\(source)")
    }
}

@Test func whereClausesAreChecked() {
    let prelude = """
    module m
    protocol Show { func show() -> Int }
    struct A {}
    func f[T](_ x: T) -> Int where T: Show { x.show() }
    func h[const N: Int]() where N > 0, N & (N - 1) == 0 {}
    struct R[const N: Int] where N > 0 { let a: [N]Int }

    """
    let (_, ok, sm) = checkSources(files: [("ok.vst", prelude + "func i() { h[4]() }\nfunc j(_ r: R[1]) {}")])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: sm))")
    for use in ["func g() -> Int { f(A()) }", "func i() { h[3]() }", "func j(_ r: R[0]) {}"] {
        let (_, bad, _) = checkSources(files: [("bad.vst", prelude + use)])
        #expect(bad.hasErrors, "\(use)")
    }
}

@Test func associatedRowsAndErrorSets() {
    let prelude = """
    module m
    struct DbError {}
    struct NetError {}
    capability struct Db {}
    capability struct Log {}
    capability struct Clock {}
    protocol Effect {
        using Env
        throws Failure
        sink func run() using Env throws(Failure)
    }
    struct Load {}

    """
    let conformance = """
    extension Load: Effect {
        using Env = (Db, Log)
        throws Failure = (DbError)
        sink func run() using Db, Log throws(DbError) {}
    }
    func timed[E: Effect & Discardable](_ e: sink E) using E.Env, Clock throws(E.Failure) { try e.run() }

    """
    let (_, ok, sm) = checkSources(files: [("ok.vst", prelude + conformance
        + "func good(_ l: sink Load) using Db, Log, Clock throws(DbError) { try timed(l) }")])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: sm))")
    for use in ["func f(_ l: sink Load) using Db, Clock throws(DbError) { try timed(l) }",
                "func f(_ l: sink Load) using Db, Log, Clock throws(NetError) { try timed(l) }",
                "func f[E: Effect & Discardable](_ e: sink E) throws(E.Failure) { try e.run() }",
                "func f[E: Effect](_ e: E.Env) {}"] {
        let (_, bad, _) = checkSources(files: [("bad.vst", prelude + conformance + use)])
        #expect(bad.hasErrors, "\(use)")
    }
    for extensionText in ["extension Load: Effect { using Env = (Db)\n sink func run() using Db {} }",
                          "extension Load: Effect { using Env = ()\n throws Failure = ()\n sink func run() using Db {} }",
                          "extension Load: Effect { using Env = ()\n throws Failure = (DbError)\n sink func run() throws(NetError) {} }"] {
        let (_, bad, _) = checkSources(files: [("bad.vst", prelude + extensionText)])
        #expect(bad.hasErrors, "\(extensionText)")
    }
}

@Test func pinnedAssociatedMembers() {
    let prelude = """
    module m
    struct DbError {}
    struct NetError {}
    capability struct Db {}
    capability struct Log {}
    protocol Effect {
        type Value
        using Env
        throws Failure
        sink func run() using Env throws(Failure) -> Value
    }
    struct Load {}
    extension Load: Effect {
        type Value = Bool
        using Env = (Db)
        throws Failure = (DbError)
        sink func run() using Db throws(DbError) -> Bool { true }
    }
    func pinned(_ e: sink some Effect[Value = Bool, using Env = (Db), throws Failure = (DbError)] & Discardable) using Db throws(DbError) -> Bool {
        try e.run()
    }
    func generic[E: Effect[Value = Bool, using Env = (Db), throws Failure = (DbError)] & Discardable](_ e: sink E) using Db throws(DbError) -> E.Value {
        try e.run()
    }

    """
    let (_, ok, sm) = checkSources(files: [("ok.vst", prelude
        + "func good(_ a: sink Load, _ b: sink Load) using Db throws(DbError) { _ = try pinned(a)\n _ = try generic(b) }")])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: sm))")
    for use in ["func f(_ l: sink some Effect[Value = Int, using Env = (Db), throws Failure = (DbError)] & Discardable) using Db throws(DbError) { _ = try pinned(l) }",
                "func f(_ l: sink Load) using Db throws(DbError) { _ = try f2(l) }\nfunc f2(_ e: sink some Effect[using Env = (Log)] & Discardable) {}",
                "func f(_ e: sink dyn Effect[Value = Bool]) {}",
                "func f(_ e: sink some Effect[using Other = (Db)]) {}"] {
        let (_, bad, _) = checkSources(files: [("bad.vst", prelude + use)])
        #expect(bad.hasErrors, "\(use)")
    }
}

@Test func whereOnExtensionsAndSameType() {
    let prelude = """
    module m
    protocol Show { func show() -> Int }
    struct A {}
    struct Box[T] { let v: T }
    extension[T] Box[T]: Show where T: Show { func show() -> Int { self.v.show() } }
    protocol It { type Element
     func get() -> Element }
    struct Ones {}
    extension Ones: It { type Element = Int
     func get() -> Int { 1 } }
    func use(_ s: some Show) {}
    func first[I: It](_ i: I) -> Int where I.Element == Int { i.get() }

    """
    let (_, ok, sm) = checkSources(files: [("ok.vst", prelude + "func f() -> Int { first(Ones()) }")])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: sm))")
    for use in ["func f(_ b: Box[A]) { use(b) }",
                "func g[I: It](_ i: I) -> Bool where I.Element == Bool { i.get() }\nfunc f() { _ = g(Ones()) }"] {
        let (_, bad, _) = checkSources(files: [("bad.vst", prelude + use)])
        #expect(bad.hasErrors, "\(use)")
    }
}

@Test func conformanceDoesNotWidenTheViewBound() {
    let prelude = "module m\nprotocol P { @bounded(by: self) func get(_ other: Str) -> Str }\nstruct S { let n: Int }\n"
    let (_, ok, _) = checkSources(files: [("ok.vst", prelude + "extension S: P { @bounded(by: self) func get(_ other: Str) -> Str { \"\" } }")])
    #expect(!ok.hasErrors)
    let (_, bad, _) = checkSources(files: [("bad.vst", prelude + "extension S: P { func get(_ other: Str) -> Str { other } }")])
    #expect(bad.hasErrors)
}

@Test func declaredShapeOfFunctions() {
    for use in ["@extern(\"fortran\") func f()", "func f()", "struct X {}\n@without(X) func f() {}",
                "@bounded() func f(_ s: Str) -> Str { s }", "func f(_ x: Float64) -> Int { x.toWrapping[Int]() }",
                "@naked func f(_ x: Int) -> Int { x }", "@interrupt func f(_ x: Int) {}"] {
        let (_, bad, _) = checkSources(files: [("bad.vst", "module bad\n" + use)])
        #expect(bad.hasErrors, "\(use)")
    }
}

@Test func omittedDefaultsNeedTheirRowAtTheCall() {
    let prelude = "module m\ncapability struct C {}\nfunc g() using C -> Int { 1 }\nfunc f(_ n: Int = g()) {}\n"
    let (_, ok, sm) = checkSources(files: [("ok.vst", prelude + "func h() using C { f() }\nfunc i() { f(2) }")])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: sm))")
    let (_, bad, _) = checkSources(files: [("bad.vst", prelude + "func h() { f() }")])
    #expect(bad.hasErrors)
}

@Test func inactiveDeclarationsAreNotThere() {
    let source = "module m\n@when(cfg.pointerBits == 32) func f() {}\n@when(cfg.pointerBits == 64) func f() {}\n"
    let (_, ok, sm) = checkSources(files: [("ok.vst", source + "func g() { f() }")])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: sm))")
    let (_, bad, _) = checkSources(files: [("bad.vst", "module m\n@when(cfg.pointerBits == 32) func f() {}\nfunc g() { f() }")])
    #expect(bad.hasErrors)
}

@Test func comptimeExpressionsDoNotReadRunTimeValues() {
    let (_, bad, _) = checkSources(files: [("bad.vst", "module bad\nfunc f(_ x: Int) -> Int { comptime (x + 1) }")])
    #expect(bad.hasErrors)
}

@Test func addrNamesStaticsWithinBounds() {
    for use in ["const C: Int = 1\nfunc f() { let p = addr(C) }", "static t: [4]Int = [0, 0, 0, 0]\nfunc f() { let p = addr(t[4]) }"] {
        let (_, bad, _) = checkSources(files: [("bad.vst", "module bad\n" + use)])
        #expect(bad.hasErrors, "\(use)")
    }
}

@Test func nakedBodiesAreOneAsmBlock() {
    let (_, bad, _) = checkSources(files: [("bad.vst", "module bad\n@naked func f() { let x = 1 }")])
    #expect(bad.hasErrors)
}

@Test func cpuFeatureFunctionsNeedAsm() {
    let prelude = "module m\n@cpu(\"avx2\") func wide() {}\n"
    let (_, ok, sm) = checkSources(files: [("ok.vst", prelude + "@cpu(\"avx2\") func f() { wide() }\nfunc g() {\n // Safety: checked at start-up\n with Asm { wide() } }")])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: sm))")
    let (_, bad, _) = checkSources(files: [("bad.vst", prelude + "func f() { wide() }")])
    #expect(bad.hasErrors)
}

@Test func inoutCapabilitiesHaveOneUser() {
    let prelude = "module m\ncapability struct R {}\nfunc one(_ a: inout R) using inout R {}\nfunc plain(_ a: inout R) {}\n"
    let (_, ok, sm) = checkSources(files: [("ok.vst", prelude + "func f() using inout R { plain(&R) }")])
    #expect(!ok.hasErrors, "\(ok.renderAll(using: sm))")
    let (_, bad, _) = checkSources(files: [("bad.vst", prelude + "func f() using inout R { one(&R) }")])
    #expect(bad.hasErrors)
}

@Test func asmOperandsAndOptionsAgree() {
    func block(_ text: String) -> Bool {
        let (_, diag, _) = checkSources(files: [("a.vst", "module m\nfunc f(_ x: UInt64) {\n// Safety: test\nwith Asm { \(text) }\n}")])
        return diag.hasErrors
    }
    #expect(!block("asm(in: [v: x], options: [nomem]) { \"nop {v}\" }"))
    #expect(block("asm(volatile: false, in: [v: x]) { \"nop {v}\" }"))
    #expect(block("asm(in: [v: x], options: [fast]) { \"nop {v}\" }"))
    #expect(block("asm(in: [v: x, v: x]) { \"nop {v}\" }"))
    #expect(block("asm(in: [\"x0\": x, \"x0\": x]) { \"nop\" }"))
}

@Test func whereClausesExtensionHeadersAndShuffle() {
    func errors(_ source: String) -> [String] {
        let (_, diag, _) = checkSources(files: [("t.vst", "module t\n" + source)])
        return diag.diagnostics.map { $0.tag.rawValue }
    }
    let prelude = """
    protocol Source { type Item
        func get() -> Item }
    struct Bytes { let b: UInt8 }
    extension Bytes: Source { type Item = UInt8
        func get() -> UInt8 { self.b } }
    struct Words { let w: UInt32 }
    extension Words: Source { type Item = UInt32
        func get() -> UInt32 { self.w } }
    protocol Nested where Outer.Item == UInt8 { type Outer: Source }
    struct Box[T] { let t: T }

    """
    #expect(errors(prelude + """
    struct Good { let x: Int }
    extension Good: Nested { type Outer = Bytes }
    func use[N: Nested](o: N.Outer) -> UInt8 { o.get() }
    extension[T: Source] Box[T] where T.Item == UInt8 { func low() -> Bool { self.t.get() < 16 } }
    func a(b: Box[Bytes]) -> Bool { b.low() }
    func s(v: [4]UInt32) -> [2]UInt32 { v.shuffle[[3, 0]]() }
    """) == [])
    #expect(errors(prelude + "struct Bad {}\nextension Bad: Nested { type Outer = Words }") == ["type-mismatch"])
    #expect(errors(prelude + "func f[I: Source](i: I) where I == Int {}") == ["type-mismatch"])
    #expect(errors(prelude + "extension Box[T] { func m() {} }") == ["type-mismatch"])
    #expect(errors("func s(v: [4]UInt32) -> [1]UInt32 { v.shuffle[[4]]() }") == ["comptime-assert"])
    #expect(errors("""
    struct C { let n: Int
        func get() -> Int { self.n } }
    func f() { let p = addr(C.get) }
    """).contains("type-mismatch"))
}

// MARK: - Audit findings

private func auditErrors(_ source: String) -> [String] {
    let (_, diag, _) = checkSources(files: [("audit.vst", "module probe.audit\n" + source)])
    return diag.diagnostics.map(\.message)
}

@Test(arguments: [
    ("func f(a: Int, a: Int) {}", "two parameters are named"),
    ("func f(_ t: (Int, Int)) -> Int { let (a, a) = t\n a }", "bound twice"),
    ("func f(_ t: Int?) -> Int { let v? = t\n v }", "may not match"),
    ("func f() { let x = nil\n _ = x }", "type of `nil`"),
    ("struct S { var x: Int\n var y: Int }\nfunc f() -> S { S(y: 1, x: 2) }", "out of order"),
    ("func f() throws([2]Int) {}", "named type"),
    ("unique struct T { var x: Int }\n@repr(packed) struct A { var a: T }", "packed struct is `Trivial`"),
    ("@repr(packed) struct R { var x: UInt8\n var a: UInt32 }\nfunc f(_ r: R) { _ = Span.of(r.a) }", "misaligned"),
    ("func f() -> UInt8 { 200 + 100 }", "does not fit"),
    ("func f() -> Int { Int.max + 1 }", "does not fit"),
    ("func f() -> Float32 { 1e100 }", "does not fit"),
    ("enum E { case a(src: Int), b }\nfunc f() -> E { E.a(1) }", "label mismatch"),
    ("enum E { case a(Int, Int), b }\nfunc f(_ e: E) -> Int { match e { case .a(let x): x; case .b: 0 } }", "the pattern takes 1"),
    ("nonescaping struct V { var s: Span[Int]\n deinit {} }", "has no `deinit`"),
    ("func die() -> Never { while true {} }\n@bounded(by: n) func f(_ n: Int) -> Span[Int] { die() }", "never a source"),
    ("protocol Show { inout func bump() }\nfunc f(_ d: dyn Show) { var e = d\n e.bump() }", "inout dyn"),
    ("func f() { assert(1 == 2, \"no\") }", "compile-time operation"),
    ("@without(Nothing) func f() {}", "names no capability"),
])
func auditRejected(source: String, expected: String) {
    let messages = auditErrors(source)
    #expect(messages.contains { $0.contains(expected) }, "\(messages)")
}

@Test(arguments: [
    "func g[T: Trivial](_ a: T) -> T { a }\nfunc f() -> UInt8 { let x: UInt8 = g(5)\n x }",
    "func f(_ a: [4]Float32) -> [4]Float32 { var x = a\n x += a\n x }",
    "func f(_ a: [4]Int32) -> [4]Int32 { var b = a\n b &= a\n b }",
    "func f(_ a: UInt32, _ n: UInt8) -> UInt32 { a.shiftedWrapping(right: n) }",
    "func f(_ a: Int8) -> Int8 { a.addingSaturating(1) }",
    "protocol Show { inout func bump() }\nfunc h(_ d: inout dyn Show) { d.bump() }",
])
func auditAccepted(source: String) {
    #expect(auditErrors(source).isEmpty, "\(auditErrors(source))")
}

@Test func anExtensionOfOneArgumentIsOfThatTypeAlone() {
    let prelude = """
    struct Box[T] { let v: T }
    protocol Shout { func shout() -> Int }
    extension Box[Int]: Shout {
        func shout() -> Int { self.v + 1 }
        static func make() -> Box[Int] { Box(v: 0) }
    }
    func use[S: Shout](_ s: S) -> Int { s.shout() }

    """
    func messages(_ body: String) -> [String] { auditErrors(prelude + body) }
    #expect(auditErrors("protocol P { func p() }\nextension UInt8: P { func p() {} }") == [])
    #expect(messages("func f() -> Int { let a = Box(v: 1)\n let d: dyn Shout = a\n a.shout() + use(a) + d.shout() }") == [])
    for body in [
        "func f(_ b: Box[Bool]) -> Int { b.shout() }",
        "func f(_ b: Box[Bool]) -> Int { use(b) }",
        "func f(_ b: Box[Bool]) { let d: dyn Shout = b }",
        "func f[T](_ b: Box[T]) -> Int { b.shout() }",
        "func f() -> Box[Int] { Box[Bool].make() }",
        "extension[T] Box[T] { func g() -> Int { self.shout() } }",
        "extension Box[Bool]: Shout { func loud() {} }",
        "@asserted\n// Safety: no.\nextension Box[Int]: Sendable {}",
        "protocol Base { func b() }\nprotocol Sub: Base {}\nstruct C[T] { let v: T }\nextension C[Int]: Base { func b() {} }\nextension C[Bool]: Sub {}",
    ] {
        #expect(!messages(body).isEmpty, "\(body)")
    }
}

@Test func reflectiveIndexingTakesTheFieldOfTheWalk() {
    func messages(_ body: String) -> [String] {
        auditErrors("""
        struct Q { let z: Int
            let y: Int }
        protocol W { comptime func b(_ o: Self) -> Self { \(body) } }
        struct P { let a: Int
            let c: Int }
        derive(W) for P
        """)
    }
    for body in [
        "for f in Type.of(Self).fields { if self[f] != o[f] { return o } }\n o",
        "Self.make({ f => self[f] })",
        "for f in Type.of(Self).fields { for i in 0..<2 { _ = self[f] + i } }\n o",
    ] {
        #expect(messages(body) == [], "\(body)")
    }
    for body in [
        "for f in Type.of(Q).fields { _ = self[f] }\n o",
        "_ = self[Type.of(Q).field(\"y\")]\n o",
        "_ = self[Type.of(Self).field(\"c\")]\n o",
        "for f in Type.of(Self).fields { let g = Type.of(Q).fields[1]\n _ = self[g] }\n o",
        "for f in Type.of(Self).fields { let f = Type.of(Q).fields[1]\n _ = self[f] }\n o",
        "for f in Type.of(Self).fields { for g in Type.of(Self).fields { if self[f] != self[g] { return o } } }\n o",
        "Self.make({ f => self[Type.of(Q).fields[0]] })",
    ] {
        #expect(!messages(body).isEmpty, "\(body)")
    }
}

@Test func aLiteralInASetOfErrorsIsAnInt() {
    let base = "struct V {}\n"
    #expect(auditErrors(base + "func f() -> Result[Int, Int | V] { .err(1) }") == [])
    #expect(auditErrors(base + "func f() -> Result[Int, Int | V] { .err(2 + -3) }") == [])
    #expect(auditErrors(base + "func f() -> Result[Int, Float64 | V] { .err(1.5) }") == [])
    #expect(!auditErrors(base + "func f() -> Result[Int, UInt8 | V] { .err(1) }").isEmpty)
}

@Test func aComptimeBranchOnAFieldsKindIsTakenForThatFieldAlone() {
    let base = """
    protocol Tally { comptime func plain() -> Int {
        var n = 0
        for f in Type.of(Self).fields { comptime if f.type.kind == .primitive { n += 1 } else { n += self[f].plain() } }
        n } }
    struct A { let x: Int }
    derive(Tally) for A
    struct No {}

    """
    #expect(auditErrors(base + "struct B { let a: A\n let k: Int }\nderive(Tally) for B") == [])
    #expect(!auditErrors(base + "struct B { let x: No }\nderive(Tally) for B").isEmpty)
}

@Test func aRepeatLiteralOfWhatIsNotCopiedTakesWhatCanBeEvaluatedAtCompileTime() {
    let base = """
    struct Slot { var lock: Atomic[UInt32] }
    extension Slot { static func made() -> Slot { Slot(lock: Atomic(0)) }
        comptime static func empty(_ n: UInt32) -> Slot { Slot(lock: Atomic(n)) } }
    const N: UInt32 = 3

    """
    for good in [
        "static s: [4]Slot = [Slot.empty(N); 4]",
        "func f() { _ = [Slot.empty(N + 1); 4] }",
        "func f() { _ = [(Slot(lock: Atomic(N)), 1); 4] }",
        "func f(n: Int) { _ = [n; 4] }",
    ] {
        #expect(auditErrors(base + good) == [], "\(good)")
    }
    for bad in [
        "func f() { _ = [Slot.made(); 4] }",
        "func f(n: UInt32) { _ = [Slot.empty(n); 4] }",
        "func f(n: UInt32) { _ = [Slot(lock: Atomic(n)); 4] }",
        "func f() { let x = Slot.empty(1)\n _ = [x; 4] }",
    ] {
        #expect(!auditErrors(base + bad).isEmpty, "\(bad)")
    }
}
