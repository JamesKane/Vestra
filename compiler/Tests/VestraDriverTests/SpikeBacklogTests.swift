import Foundation
import Testing
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
import VestraVIL
@testable import VestraDriver

/// Regression tests for the VectraOS spike backlog items (docs/11-spike-backlog.md).
@Suite("Spike backlog P0 & P1 fixes")
struct SpikeBacklogTests {
    private func check(_ source: String) -> (DiagnosticEngine, SourceManager) {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let fileID = sources.addFile(path: "test.vst", content: source)
        let ast = Parser.parse(file: sources.file(for: fileID), diagnostics: diagnostics)
        guard !diagnostics.hasErrors else { return (diagnostics, sources) }
        let typed = checkProgram(libFiles: [], sourceFiles: [ast], diagnostics: diagnostics)
        guard !diagnostics.hasErrors else { return (diagnostics, sources) }
        _ = ComptimeEvaluator(program: typed, diagnostics: diagnostics).runAll()
        guard !diagnostics.hasErrors else { return (diagnostics, sources) }
        let vilFns = VILBuilder(program: typed, diagnostics: diagnostics).buildAll()
        VILVerifier(program: typed, diagnostics: diagnostics).verifyAll(vilFns)
        return (diagnostics, sources)
    }

    private func makeTempPackage(manifest: String, files: [String: String]) throws -> URL {
        let dir = FileManager.default.temporaryDirectory
            .appendingPathComponent("vestra-spike-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
        try manifest.write(to: dir.appendingPathComponent("Vestra.toml"), atomically: true, encoding: .utf8)
        for (name, content) in files {
            let fileURL = dir.appendingPathComponent(name)
            try FileManager.default.createDirectory(at: fileURL.deletingLastPathComponent(), withIntermediateDirectories: true)
            try content.write(to: fileURL, atomically: true, encoding: .utf8)
        }
        return dir
    }

    // MARK: - P0 #3: Module-qualified capabilities (`using mod.Cap`)

    @Test("P0 #3: using mod.Cap builds and runs for read & inout, protocol & capability struct")
    func moduleQualifiedCapabilitiesBuildAndRun() throws {
        let dir = try makeTempPackage(
            manifest: """
            [package]
            name = "captest"

            [modules]
            "captest.caps" = ["caps.vst"]
            "captest.app" = ["app.vst"]

            [[image]]
            name = "app"
            kind = "program"
            main = "captest.app.main"
            panic = "abort"
            """,
            files: [
                "caps.vst": """
                module captest.caps

                public protocol Logger {
                    func readCount() -> Int
                    inout func log(_ x: Int)
                }

                public struct MemLog {
                    public var count: Int
                    public var sum: Int
                }

                extension MemLog: Logger {
                    public func readCount() -> Int { self.count }
                    public inout func log(_ x: Int) {
                        self.count += 1
                        self.sum += x
                    }
                }

                public capability struct Counter {
                    public var value: Int
                    public func get() -> Int { self.value }
                    public inout func add(_ d: Int) { self.value += d }
                }
                """,
                "app.vst": """
                module captest.app
                import captest.caps

                func peekProto() using caps.Logger -> Int { caps.Logger.readCount() }
                func bumpProto(_ x: Int) using inout caps.Logger { caps.Logger.log(x) }
                func peekStruct() using caps.Counter -> Int { caps.Counter.get() + caps.Counter.value }
                func bumpStruct(_ d: Int) using inout caps.Counter {
                    caps.Counter.add(d)
                    caps.Counter.value += 1
                }
                func takeInoutCounter(_ c: inout caps.Counter) { c.value += 2 }
                func forwardInout() using inout caps.Counter { takeInoutCounter(&caps.Counter) }

                public func main() -> Int32 {
                    var log = caps.MemLog(count: 0, sum: 0)
                    var ctr = caps.Counter(value: 10)
                    with caps.Logger = &log, caps.Counter = &ctr {
                        bumpProto(5)
                        bumpProto(7)
                        if peekProto() != 2 { return 1 }
                        bumpStruct(3)
                        forwardInout()
                        if peekStruct() != 32 { return 2 }
                    }
                    if log.count != 2 || log.sum != 12 { return 3 }
                    if ctr.value != 16 { return 4 }
                    return 0
                }
                """,
            ]
        )
        defer { try? FileManager.default.removeItem(at: dir) }
        #expect(DriverTestRunner.run(["check", "--package", dir.path]) == 0)
        #expect(DriverTestRunner.run(["run", "--package", dir.path]) == 0)
    }

    @Test("P0 #3 negative: mutating a read-only module-qualified capability is rejected")
    func moduleQualifiedReadCapabilityRejectsMutation() throws {
        let dir = try makeTempPackage(
            manifest: """
            [package]
            name = "capneg"

            [modules]
            "capneg.caps" = ["caps.vst"]
            "capneg.app" = ["app.vst"]
            """,
            files: [
                "caps.vst": """
                module capneg.caps
                public protocol Logger { inout func log(_ x: Int) }
                public capability struct Counter { public var value: Int; public inout func bump() { self.value += 1 } }
                """,
                "app.vst": """
                module capneg.app
                import capneg.caps
                func badProto() using caps.Logger { caps.Logger.log(1) }
                func badStructMethod() using caps.Counter { caps.Counter.bump() }
                func badStructField() using caps.Counter { caps.Counter.value = 2 }
                """,
            ]
        )
        defer { try? FileManager.default.removeItem(at: dir) }
        #expect(DriverTestRunner.run(["check", "--package", dir.path]) != 0)
    }

    // MARK: - What a `static` keeps

    private static let staticPrelude = """
    module m
    unique struct T { let n: Int
        sink func free() { let T(n: n) = self
            _ = n } }
    unique struct LO { var inner: T }
    unique enum E { case one(T), none }
    struct W { var opt: T?
        var arr: [2]T? }
    func eat(_ t: sink T) { t.free() }
    func look(_ t: T) -> Int { t.n }
    static ONE: T = T(n: 1)
    static OUT: LO = LO(inner: T(n: 2))
    static OPT: T? = T(n: 3)
    static DEEP: W = W(opt: T(n: 4), arr: [nil, nil])
    static EN: E = E.one(T(n: 5))

    """

    @Test("nothing is moved out of a `static`", arguments: [
        "eat(ONE)", "eat(OUT.inner)", "OUT.inner.free()", "let t = OUT.inner\n eat(t)", "eat(OPT!)",
        "if let t = OPT { t.free() }", "while let t = OPT { eat(t) }", "if let t = DEEP.opt { eat(t) }",
        "if let t = sink DEEP.arr[0] { eat(t) }", "if let t = DEEP.arr[0] { eat(t) }",
        "for x in DEEP.arr { if let t = sink x { eat(t) } }", "match OUT { case LO(inner: let t): eat(t) }",
        "match EN { case .one(let t): eat(t)\n case .none: {} }", "DEEP.opt = nil",
        "if let t = DEEP.opt.take() { eat(t) }", "defer { eat(OUT.inner) }",
    ])
    func staticKeepsWhatItHolds(_ body: String) {
        let (diags, _) = check(Self.staticPrelude + "func probe() {\n \(body)\n }\n")
        #expect(diags.hasErrors)
    }

    @Test("a `static` is read through", arguments: [
        "_ = look(ONE)", "_ = look(OUT.inner)", "_ = OUT.inner.n", "if let t = OPT { _ = look(t) }",
        "match OPT { case let t: _ = 1 }", "for x in DEEP.arr { _ = x == nil }",
        "match EN { case .one(let t): _ = look(t)\n case .none: {} }",
    ])
    func staticIsRead(_ body: String) {
        let (diags, _) = check(Self.staticPrelude + "func probe() {\n \(body)\n }\n")
        #expect(!diags.hasErrors)
    }

    @Test("a `static` holds a `linear` value only inside a `RawCell`", arguments: [
        ("static A: T = T(n: 1)", false), ("static A: T? = nil", false), ("static A: [2]T? = [nil, nil]", false),
        ("static A: RawCell[T] = RawCell(T(n: 1))", false), ("static A: B = B(cell: RawCell(nil))", true),
        ("@thread_local static A: B = B(cell: RawCell(nil))", false),
    ])
    func linearOnlyInCells(_ declaration: String, accepted: Bool) {
        let (diags, _) = check("""
        module m
        linear struct T { let n: Int }
        struct B { let cell: RawCell[T?] }
        // Safety: nothing reaches the cell.
        @asserted extension B: Shareable {}
        \(declaration)

        """)
        #expect(diags.hasErrors != accepted)
    }

    @Test("what is only lent is not moved out, by any route", arguments: [
        "func f(_ t: sink U = ONE) {}",
        "func f(_ t: sink U = OUT.inner) {}",
        "func f() { if let t = Span.of(OPT)[0] { eat(t) } }",
        "func f() { match Span.of(ONE)[0] { case let t: eat(t) } }",
        "func f() { eat(Span.of(ONE)[0]) }",
        "func f() { eat(Span.of(OUT)[0].inner) }",
        "func f(_ a: [2]U) { match a.span()[0] { case let t: eat(t) } }",
        "func f() { if let t = OO?.inner { eat(t) } }",
        "func f(_ s: Span[U]) { for x in sink s { eat(x) } }",
        "static TWO: U = ONE",
        "static PAIR: [2]U? = comptime { let t: U? = U(n: 1)\n [t, t] }",
    ])
    func lentIsNotMoved(_ declaration: String) {
        let (diags, _) = check("""
        module m
        unique struct U { let n: Int }
        unique struct Outer { let inner: U }
        func eat(_ t: sink U) {}
        static ONE: U = U(n: 1)
        static OPT: U? = U(n: 2)
        static OUT: Outer = Outer(inner: U(n: 3))
        static OO: Outer? = nil
        \(declaration)

        """)
        #expect(diags.hasErrors)
    }

    @Test("a literal on the left has to fit the type on the right", arguments: [
        "func f(_ v: UInt8) -> Bool { 300 < v }",
        "func f(_ v: UInt8) -> Int { (300 + v).to[Int]() }",
        "func f(_ v: UInt8) -> Int { (300 &+ v).to[Int]() }",
    ])
    func leftLiteralFits(_ declaration: String) {
        let (diags, _) = check("module m\n" + declaration + "\n")
        #expect(diags.hasErrors)
    }

    // MARK: - Messages that did not say what was wrong

    private func rendered(_ source: String) -> String {
        let (diags, sources) = check(source)
        return diags.renderAll(using: sources)
    }

    @Test("A keyword used as a name is reported once, and called a keyword", arguments: [
        ("copy", "struct S { let x: Int\n func copy() -> Int { self.x } }"),
        ("protocol", "func protocol(_ x: Int) -> Int { x }"),
        ("private", "func private() {}"),
    ])
    func keywordAsName(_ word: String, _ declaration: String) {
        let (diags, _) = check("module m\n" + declaration + "\n")
        #expect(diags.diagnostics.map(\.message) == ["`\(word)` is a keyword, so it cannot be a name"])
    }

    @Test("A line that starts with `.` is said to continue the one above")
    func leadingDotNoted() {
        let text = rendered("module m\nfunc f(_ x: Int?) -> Result[Int, Int] {\n    if let v = x { return .ok(v) }\n    .err(1)\n}\n")
        #expect(text.contains("note: line 4 starts with `.`"), "\(text)")
        let oneLine = rendered("module m\nfunc f() -> Int { 1.nothing }\n")
        #expect(!oneLine.contains("starts with `.`"), "\(oneLine)")
    }

    /// §5.6: what is not copied out conflicts, and is reported as the call's doing.
    @Test("Two arguments that need one value are named as such", arguments: [
        ("Span[Int]", "k.a.span()"), ("[16]Int", "k.big"),
    ])
    func argumentsThatConflict(_ type: String, _ argument: String) {
        let text = rendered("""
        module m
        struct K { var a: [4]Int; var big: [16]Int }
        func f(_ k: inout K, _ v: \(type)) {}
        func g() {
            var k = K(a: [0; 4], big: [0; 16])
            f(&k, \(argument))
        }
        """)
        #expect(text.contains("one argument of this call views `k` while another changes it"), "\(text)")
    }

    @Test("A `linear` value left at the end of a block is reported at its `}`")
    func unconsumedAtClosingBrace() {
        let text = rendered("""
        module m
        linear struct T { let x: Int }
        func f() {
            let t = T(x: 1)
            _ = 1
        }
        """)
        #expect(text.contains("test.vst:6:1"), "\(text)")
    }

    // MARK: - Views of what is lent

    private static let viewPrelude = """
    module m
    struct Big { var bytes: [8]UInt8
        func view() -> Span[UInt8] { self.bytes.span() } }
    struct W { var b: Big }
    func mkBig() -> Big { Big(bytes: [0; 8]) }
    func mkArr() -> [2]Big { [mkBig(), mkBig()] }
    func mkW() -> W? { W(b: mkBig()) }
    func opt(_ b: Big?) -> Span[Big?] { Span.of(b) }
    static BIGS: [2]Big = [Big(bytes: [0; 8]), Big(bytes: [0; 8])]

    """

    @Test("a view of a temporary element, or of what `?.` reaches, ends with it", arguments: [
        "func g() -> Span[UInt8] { mkArr()[1].view() }",
        "func g() -> Span[Big] { Span.of(mkArr()[1]) }",
        "func g() { let v = mkArr()[1].bytes.span()\n _ = v[0] }",
        "func g() -> Span[Big?] { let o: W? = mkW()\n return opt(o?.b) }",
        "func g(_ w: W?) -> Span[Big?] { opt(w?.b) }",
    ])
    func temporaryViewsEnd(_ body: String) {
        let (diags, _) = check(Self.viewPrelude + body + "\n")
        #expect(diags.hasErrors)
    }

    @Test("a view of a `static` outlives the function", arguments: [
        "func g() -> Span[UInt8] { BIGS[1].view() }",
        "func g() -> Span[Big] { BIGS.span() }",
        "func g() -> Span[Big] { Span.of(BIGS[0]) }",
    ])
    func staticViewsEscape(_ body: String) {
        let (diags, _) = check(Self.viewPrelude + body + "\n")
        #expect(!diags.hasErrors)
    }

    @Test("an initializer reads no `static`")
    func initializerReadsNoStatic() {
        let (diags, _) = check("module m\nstatic X: [2]Int = [1, 2]\nstatic Y: Int = X[0]\n")
        #expect(diags.hasErrors)
    }

    @Test("a `comptime` block may give a `linear` value, built and run")
    func comptimeGivesLinear() throws {
        let dir = try makeTempPackage(
            manifest: """
            [package]
            name = "ct"

            [modules]
            "ct" = ["main.vst"]

            [[image]]
            name = "app"
            kind = "program"
            main = "ct.main"
            panic = "abort"
            """,
            files: ["main.vst": """
            module ct
            linear struct T { let n: Int
                sink func free() { let T(n: n) = self
                    _ = n } }
            comptime func mkT() -> T { T(n: 8) }
            public func main() {
                let a: T = comptime { mkT() }
                a.free()
            }
            """]
        )
        defer { try? FileManager.default.removeItem(at: dir) }
        #expect(DriverTestRunner.run(["build", "--package", dir.path, "-o", dir.appendingPathComponent("app").path]) == 0)
    }

    // MARK: - Moving out of a `static`

    @Test("a `unique` value is not moved out of a `static` by any route", arguments: [
        "eat(OUT.inner)", "let t = OUT.inner\\n eat(t)", "if let t = OPT { eat(t) }",
        "while let t = OPT { eat(t) }", "match OPT { case let t: eatAll(t) }",
        "if let t = sink MANY[0] { eat(t) }", "for x in MANY { eatAll(x) }",
        "match OUT { case Outer(inner: let t): eat(t) }",
    ])
    func uniqueStaysInStatic(_ body: String) {
        let prelude = """
        module m
        unique struct U { let n: Int }
        unique struct Outer { let inner: U }
        func eat(_ t: sink U) {}
        func eatAll(_ t: sink U?) {}
        static OUT: Outer = Outer(inner: U(n: 1))
        static OPT: U? = U(n: 2)
        static MANY: [2]U? = [nil, nil]

        """
        let (diags, _) = check(prelude + "func probe() {\\n \\(body)\\n }\\n")
        #expect(diags.hasErrors)
    }

    // MARK: - Assembler errors

    @Test("an instruction that the assembler refuses fails the build", arguments: [
        "this_is_not_an_instruction",
        "mov x0, #0x12345678",
        // Found only when the code is laid out.
        "tbz x0, #0, 1f\\n.space 0x10000\\n1:",
    ])
    func assemblerErrorsFail(_ template: String) throws {
        let dir = try makeTempPackage(
            manifest: """
            [package]
            name = "badasm"

            [modules]
            "badasm" = ["main.vst"]

            [[image]]
            name = "app"
            kind = "program"
            main = "badasm.main"
            panic = "abort"
            """,
            files: ["main.vst": """
            module badasm
            public func main() {
                // Safety: never assembles.
                with Asm { asm { "\(template)" } }
            }
            """]
        )
        defer { try? FileManager.default.removeItem(at: dir) }
        let out = dir.appendingPathComponent("app.o")
        #expect(DriverTestRunner.run(["build", "--package", dir.path, "--emit-object", "-o", out.path]) != 0)
        #expect(!FileManager.default.fileExists(atPath: out.path))
    }

    // MARK: - Reproducible builds

    @Test("the same source gives the same object file")
    func buildsAreReproducible() throws {
        // Enough `static`s that an order taken from a dictionary would show.
        let statics = (0..<24).map { "static S\($0): Atomic[Int] = Atomic(\($0))" }.joined(separator: "\n")
        let sum = (0..<24).map { "S\($0).load()" }.joined(separator: " &+ ")
        let dir = try makeTempPackage(
            manifest: """
            [package]
            name = "same"

            [modules]
            "same" = ["main.vst"]

            [[image]]
            name = "app"
            kind = "program"
            main = "same.main"
            panic = "abort"
            """,
            files: ["main.vst": "module same\n\(statics)\npublic func main() -> Int32 { (\(sum)).toWrapping[Int32]() }\n"]
        )
        defer { try? FileManager.default.removeItem(at: dir) }
        let built = try (0..<3).map { turn in
            let out = dir.appendingPathComponent("app\(turn).o")
            #expect(DriverTestRunner.run(["build", "--package", dir.path, "--emit-object", "-o", out.path]) == 0)
            return try Data(contentsOf: out)
        }
        #expect(built[0] == built[1])
        #expect(built[0] == built[2])
    }

    // MARK: - `sym:` operands

    @Test("`sym:` takes the dotted names that `addr(...)` does", arguments: [
        ("lib.hook", true), ("lib.WORD", true), ("lib.T.make", true), ("symtest.lib.WORD", true),
        ("lib.HIDDEN", false), ("lib.nothing", false),
    ])
    func moduleQualifiedSymbolOperands(_ name: String, accepted: Bool) throws {
        let asmInsn: String
        switch (TargetConfig.host.archName, TargetConfig.host.osName) {
        case ("aarch64", "macos"): asmInsn = "adrp {r}, {f}@PAGE"
        case ("aarch64", _): asmInsn = "adrp {r}, {f}"
        default: asmInsn = "lea {r}, [rip + {f}]"
        }
        let dir = try makeTempPackage(
            manifest: """
            [package]
            name = "symtest"

            [modules]
            "symtest.lib" = ["lib.vst"]
            "symtest.app" = ["app.vst"]

            [[image]]
            name = "app"
            kind = "program"
            main = "symtest.app.main"
            panic = "abort"
            """,
            files: [
                "lib.vst": """
                module symtest.lib
                public static WORD: Atomic[Int] = Atomic(0)
                static HIDDEN: Atomic[Int] = Atomic(0)
                public struct T { public static func make() {} }
                @extern("C") public func hook() {}
                """,
                "app.vst": """
                module symtest.app
                import symtest.lib
                public func main() -> Int32 {
                    var a: UInt64 = 0
                    // Safety: computes an address.
                    with Asm { asm(out: [r: &a], sym: [f: \(name)]) { "\(asmInsn)" } }
                    0
                }
                """,
            ]
        )
        defer { try? FileManager.default.removeItem(at: dir) }
        let out = dir.appendingPathComponent("app").path
        #expect((DriverTestRunner.run(["build", "--package", dir.path, "-o", out]) == 0) == accepted)
    }

    // MARK: - P0 #6: Qualified constants as const generic arguments across modules

    @Test("P0 #6: W[lock.RANK_LEAF] and W[mod.T.Z] build and run across modules")
    func qualifiedConstGenericArgsAcrossModules() throws {
        let dir = try makeTempPackage(
            manifest: """
            [package]
            name = "constpkg"

            [modules]
            "constpkg.lock" = ["lock.vst"]
            "constpkg.app" = ["app.vst"]

            [[image]]
            name = "app"
            kind = "program"
            main = "constpkg.app.main"
            panic = "abort"
            """,
            files: [
                "lock.vst": """
                module constpkg.lock
                public const RANK_LEAF: Int = 3
                public struct T {
                    public const Z: Int = 5
                }
                public struct W[const R: Int] {
                    public var buf: [R]Int
                }
                """,
                "app.vst": """
                module constpkg.app
                import constpkg.lock

                func useLeaf(_ w: lock.W[lock.RANK_LEAF]) -> Int { w.buf[0] + w.buf[1] + w.buf[2] }
                func useAssoc(_ w: lock.W[lock.T.Z]) -> Int { w.buf.count }

                public func main() -> Int32 {
                    let a: lock.W[lock.RANK_LEAF] = lock.W[lock.RANK_LEAF](buf: [1, 2, 3])
                    let b: lock.W[lock.T.Z] = lock.W[lock.T.Z](buf: [9; lock.T.Z])
                    if useLeaf(a) != 6 { return 1 }
                    if useAssoc(b) != 5 { return 2 }
                    return 0
                }
                """,
            ]
        )
        defer { try? FileManager.default.removeItem(at: dir) }
        #expect(DriverTestRunner.run(["check", "--package", dir.path]) == 0)
        #expect(DriverTestRunner.run(["run", "--package", dir.path]) == 0)
    }

    @Test("P0 #6: a constant is found when the module that uses it is listed first")
    func constGenericArgsUsedBeforeTheirModule() throws {
        let dir = try makeTempPackage(
            manifest: """
            [package]
            name = "constpkg"

            [modules]
            "constpkg.app" = ["app.vst"]
            "constpkg.lock" = ["lock.vst"]

            [[image]]
            name = "app"
            kind = "program"
            main = "constpkg.app.main"
            panic = "abort"
            """,
            files: [
                "app.vst": """
                module constpkg.app
                import constpkg.lock

                struct Holder {
                    let a: lock.W[lock.RANK_LEAF]
                    let b: lock.W[lock.T.Z]
                    let c: lock.W[lock.DERIVED]
                    let d: lock.W[Later.Z]
                }
                struct Later { const Z: Int = Self.Y + 1
                    const Y: Int = 1
                }

                func count(_ w: lock.W[lock.RANK_LEAF]) -> Int { w.buf.count }

                public func main() -> Int32 {
                    let h = Holder(
                        a: lock.W[lock.RANK_LEAF](buf: [0; 3]),
                        b: lock.W[lock.T.Z](buf: [0; 5]),
                        c: lock.W[lock.DERIVED](buf: [0; 4]),
                        d: lock.W[Later.Z](buf: [0; 2]))
                    if count(h.a) != 3 { return 1 }
                    if h.b.buf.count != 5 { return 2 }
                    if h.c.buf.count != 4 { return 3 }
                    if h.d.buf.count != 2 { return 4 }
                    return 0
                }
                """,
                "lock.vst": """
                module constpkg.lock
                public const DERIVED: Int = RANK_LEAF + 1
                public const RANK_LEAF: Int = 3
                public struct T {
                    public const Z: Int = 5
                }
                public struct W[const R: Int] {
                    public var buf: [R]Int
                }
                """,
            ]
        )
        defer { try? FileManager.default.removeItem(at: dir) }
        #expect(DriverTestRunner.run(["check", "--package", dir.path]) == 0)
        #expect(DriverTestRunner.run(["run", "--package", dir.path]) == 0)
    }

    // MARK: - P0 #7 negative: method where clause rejects violated const constraint

    @Test("P0 #7 negative: violated method where clause over type and method const params is rejected")
    func methodWhereClauseRejectsInversion() {
        let (diags, _) = check("""
        module m
        struct Guard[const R: Int] {
            func acquire[const NEXT: Int]() -> Guard[NEXT] where NEXT > R { Guard[NEXT]() }
        }
        func bad() {
            let g = Guard[3]()
            let _ = g.acquire[2]()
        }
        """)
        #expect(diags.hasErrors)
    }

    // MARK: - P0 #10: Uncalled methods rejected in Sema

    @Test("P0 #10: t.str, instance methods, and built-in methods without a call are rejected in Sema")
    func uncalledMethodsRejected() {
        for snippet in [
            "module m\nfunc f(_ t: StrConst) { let _ = t.str }",
            "module m\nstruct S { func m() -> Int { 1 } }\nfunc f(_ s: S) { let _ = s.m }",
            "module m\nfunc f(_ x: Int) { let _ = x.to[UInt8] }",
            "module m\nfunc f(_ b: Span[UInt8]) { let _ = b.loadAs[UInt32] }",
        ] {
            let (diags, _) = check(snippet)
            #expect(diags.hasErrors, "Expected Sema error for uncalled method:\n\(snippet)")
        }

        // Valid function values remain accepted: free function, static method, function field.
        let (ok, sources) = check("""
        module m
        func six() -> Int { 6 }
        struct S {
            let cb: fn() -> Int
            static func seven() -> Int { 7 }
        }
        func f(_ s: S) -> Int {
            let a: fn() -> Int = six
            let b: fn() -> Int = S.seven
            let c: fn() -> Int = s.cb
            a() + b() + c()
        }
        """)
        #expect(!ok.hasErrors, "\(ok.renderAll(using: sources))")
    }

    // MARK: - P2 D1: `slice` and `Span.split(at:)`

    @Test("P2 D1: parts of a view cannot overlap, outlive the source or be taken from a read MutSpan", arguments: [
        """
        func f(_ m: inout MutSpan[Int]) {
            if let a = m.slice(from: 0, to: 2) {
                var x = a
                if let b = m.slice(from: 1, to: 3) {
                    var y = b
                    y[0] = 1
                    x[0] = 2
                }
            }
        }
        """,
        """
        func f() {
            var a: [3]Int = [1, 2, 3]
            if let s = a.mutSpan().slice(from: 0, to: 2) {
                var x = s
                a[0] = 9
                x[0] = 1
            }
        }
        """,
        "func f(_ m: MutSpan[Int]) { if let part = m.slice(from: 0, to: 1) { var x = part; x[0] = 1 } }",
        """
        func f() -> Span[Int]? {
            let a: [3]Int = [1, 2, 3]
            a.span().slice(from: 0, to: 1)
        }
        """,
        """
        func f() -> Span[Int] {
            let a: [3]Int = [1, 2, 3]
            let (x, _) = a.span().split(at: 1)
            x
        }
        """,
        "@nopanic func f(_ s: Span[Int]) { let _ = s.split(at: 0) }",
        "func f(_ s: Span[Int]) { let _ = s.slice(to: 2, from: 0) }",
        "func f(_ s: Span[Int]) { let _ = s.slice(0, 2) }",
    ])
    func partsOfViewsAreChecked(_ body: String) {
        let (diags, _) = check("module m\n" + body)
        #expect(diags.hasErrors)
    }

    // MARK: - P2 D4: proof-only capabilities

    @Test("P2 D4: an unused capability with nothing to use is not warned about", arguments: [
        ("capability struct C { private let marker: UInt8 }", false),
        ("capability struct C { private let token: Unit }", false),
        ("capability struct C { private let token: Unit\n func go() {} }", true),
        ("capability struct C { private var n: Int }", true),
        ("capability struct C { let n: Int }", true),
    ])
    func proofOnlyCapabilities(_ declaration: String, warns: Bool) {
        let (diags, _) = check("module m\n\(declaration)\nfunc f() using C {}\n")
        #expect(!diags.hasErrors)
        #expect(diags.diagnostics.contains(where: { $0.tag == .unusedCapability }) == warns)
    }

    // MARK: - Generic construction at compile time

    @Test("a written type argument gives a field its width in `comptime`")
    func comptimeGenericFieldWidth() {
        let (diags, _) = check("""
        module m
        struct Box[T] { let a: T }
        comptime {
            let small = Box[UInt8](a: 200)
            let _ = small.a + 100
        }
        """)
        #expect(diags.diagnostics.contains(where: { $0.message.contains("overflow") }))
    }

    // MARK: - Multi-line string literals

    @Test("a `\"\"\"` string is its lines less the closing delimiter's indentation", arguments: [
        ("\n    a\n      b\n    ", "a\\n  b"),
        ("\r\n    a\r\n\r\n    b\r\n    ", "a\\n\\nb"),
        ("\n\ta \"q\" \\t\n\t", "a \\\"q\\\" \\t"),
        ("\n    ", ""),
    ])
    func multilineStringText(_ body: String, expected: String) {
        let source = "module m\nconst S: StrConst = \"\"\"\(body)\"\"\"\n"
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let file = sources.addFile(path: "test.vst", content: source)
        let ast = Parser.parse(file: sources.file(for: file), diagnostics: diagnostics)
        #expect(!diagnostics.hasErrors)
        let found = ast.declarations.compactMap { id -> String? in
            guard case .const(let c) = ast.arena[id].kind,
                  case .stringLiteral(let text) = ast.arena[c.value].kind else { return nil }
            return text
        }
        #expect(found == ["\"\(expected)\""])
    }

    @Test("a badly laid out `\"\"\"` string is rejected", arguments: [
        "\"\"\"x\n\"\"\"",
        "\"\"\"\n  x\"\"\"",
        "\"\"\"\n  x\n    \"\"\"",
        "\"\"\"\n  x\n",
    ])
    func multilineStringLayout(_ literal: String) {
        let (diags, _) = check("module m\nconst S: StrConst = \(literal)\n")
        #expect(diags.hasErrors)
    }

    // MARK: - P1 #11: Exclusivity message distinguishes `inout` call from read

    @Test("P1 #11: exclusivity diagnostic says 'was changed' for an inout call while viewed")
    func exclusivityMessageSaysChangedForInoutCall() {
        let (diags, _) = check("""
        module m
        struct S {
            var x: Int
            inout func bump() { self.x += 1 }
            inout func view() -> MutSpan[Int] { MutSpan.of(&self.x) }
        }
        func bad() {
            var s = S(x: 1)
            let v = s.view()
            s.bump()
            _ = v.count
        }
        """)
        #expect(diags.hasErrors)
        let messages = diags.diagnostics.map(\.message)
        #expect(messages.contains { $0.contains("was changed") }, "Got: \(messages)")
        #expect(!messages.contains { $0.contains("was read") }, "Got: \(messages)")
    }

    // MARK: - P1 #12: Better messages for bare `{ ... }` and `do` without `catch`

    @Test("P1 #12: bare `{ ... }` and `do` without `catch` explain there is no standalone scope block")
    func bareBlockAndDoWithoutCatchMessages() {
        let (braceDiags, _) = check("""
        module m
        func f() {
            {
                let x = 1
                _ = x
            }
        }
        """)
        #expect(braceDiags.hasErrors)
        #expect(braceDiags.diagnostics.contains { $0.message.contains("uncalled closure literal, not a scope block") })

        let (doDiags, _) = check("""
        module m
        func f() {
            do {
                let x = 1
                _ = x
            }
        }
        """)
        #expect(doDiags.hasErrors)
        #expect(doDiags.diagnostics.contains { $0.message.contains("not a standalone scope") })
    }

    // MARK: - P1 #14: `audit --target` leaves out `@when`-removed declarations

    @Test("P1 #14: audit --target leaves out declarations pruned by @when for that target")
    func auditTargetLeavesOutPrunedDeclarations() throws {
        let file = FileManager.default.temporaryDirectory
            .appendingPathComponent("vestra-audit-target-\(UUID().uuidString).vst")
        defer { try? FileManager.default.removeItem(at: file) }
        let source = """
        module a
        @when(cfg.os == .linux)
        @section(".text.linux")
        func linuxOnly() {
            // Safety: linux only.
            with Mmio {}
            // Safety: linux only.
            with Asm { asm { "nop" } }
        }
        @when(cfg.os == .macos)
        func macOnly() {
            // Safety: macos only.
            with RawMemory {}
        }
        """
        try source.write(to: file, atomically: true, encoding: .utf8)

        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let asts = Driver.loadAndParse(paths: [file.path], sources: sources, diagnostics: diagnostics)
        let typed = checkProgram(libFiles: [], sourceFiles: asts, diagnostics: diagnostics, target: .macOSArm64)
        try #require(!diagnostics.hasErrors, "\(diagnostics.renderAll(using: sources))")

        let (allText, allProblems) = Audit(asts: asts, sources: sources, typed: typed, targetOnly: false)
            .render(AuditReport.unnamed)
        #expect(allProblems.isEmpty)
        #expect(allText.contains("linuxOnly"))
        #expect(allText.contains("macOnly"))

        let (targetText, targetProblems) = Audit(asts: asts, sources: sources, typed: typed, targetOnly: true)
            .render(AuditReport.unnamed)
        #expect(targetProblems.isEmpty)
        #expect(!targetText.contains("linuxOnly"))
        #expect(!targetText.contains(".text.linux"))
        #expect(!targetText.contains("with Mmio"))
        #expect(targetText.contains("macOnly"))
        #expect(targetText.contains("with RawMemory"))

        // Also test CLI invocation `vestrac audit --package <dir> --target aarch64-macos`.
        let pkg = try makeTempPackage(
            manifest: """
            [package]
            name = "auditpkg"
            targets = ["aarch64-macos", "x86_64-linux"]

            [modules]
            "auditpkg" = ["a.vst"]
            """,
            files: ["a.vst": source.replacingOccurrences(of: "module a", with: "module auditpkg")]
        )
        defer { try? FileManager.default.removeItem(at: pkg) }
        #expect(DriverTestRunner.run(["audit", "--package", pkg.path, "--target", "aarch64-macos"]) == 0)
    }

    @Test("An `@extern` thread-local may not be missing (§4.3)", arguments: [
        ("@weak @extern(\"C\") @thread_local static A: Int32", false), ("@extern(\"C\") @thread_local static A: Int32", true),
        ("@weak @symbol(\"a\") @thread_local static A: Int32 = 1", true), ("@weak @extern(\"C\") static A: Int32", true),
    ])
    func weakThreadLocal(_ declaration: String, accepted: Bool) {
        let (diags, _) = check("module m\n\(declaration)\n")
        #expect(diags.hasErrors != accepted)
    }

    @Test("A thread-local is named with its module, and the full name of a module means that (§4.3, §10)")
    func threadLocalOfAnotherModule() throws {
        let pkg = try makeTempPackage(
            manifest: """
            [package]
            name = "p"

            [modules]
            "p" = ["p.vst"]
            "p.n" = ["n.vst"]
            "p.n.N" = ["inner.vst"]
            """,
            files: [
                "n.vst": "module p.n\n@thread_local public static N: Int = 3\n",
                "inner.vst": "module p.n.N\npublic func other() -> Int { 1 }\n",
                "p.vst": "module p\nimport p.n\nimport p.n.N\nfunc both() -> Int { n.N.access({ a => a }) + p.n.N.other() }\n",
            ])
        defer { try? FileManager.default.removeItem(at: pkg) }
        #expect(DriverTestRunner.run(["check", "--package", pkg.path]) == 0)
    }

    @Test("audit --target leaves out the arms of a `comptime if` that `cfg` does not take")
    func auditTargetLeavesOutUntakenArms() throws {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let file = sources.addFile(path: "a.vst", content: """
        module a
        func f() {
            comptime if cfg.os == .linux {
                // Safety: linux only.
                with Mmio {}
            } else {
                // Safety: the others.
                with RawMemory {}
            }
        }
        """)
        let ast = Parser.parse(file: sources.file(for: file), diagnostics: diagnostics)
        let typed = checkProgram(libFiles: [], sourceFiles: [ast], diagnostics: diagnostics, target: .macOSArm64)
        try #require(!diagnostics.hasErrors, "\(diagnostics.renderAll(using: sources))")
        let all = Audit(asts: [ast], sources: sources, typed: typed, targetOnly: false).render([.unsafe]).text
        #expect(all.contains("with Mmio") && all.contains("with RawMemory"))
        let one = Audit(asts: [ast], sources: sources, typed: typed, targetOnly: true).render([.unsafe]).text
        #expect(!one.contains("with Mmio") && one.contains("with RawMemory"))
    }
}
