import Foundation
import Testing
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraMIR
import VestraSema
import VestraSyntax
import VestraVIL
@testable import VestraDriver

/// Exhaustive coverage of every compiler-known member (`BuiltinMember.allCases`):
/// 1. Every `BuiltinMember` must be classified here (adding a new case fails compilation).
/// 2. Every `BuiltinMember` must be exercised in `compiler/RunTests/members.vst`, which builds and runs.
/// 3. Every `BuiltinMember`'s `@nopanic` behavior (allowed vs. forbidden vs. conditional) is checked.
@Suite("Compiler-known member coverage and @nopanic contract")
struct BuiltinMemberTests {
    private enum NoPanicContract {
        /// Always allowed in `@nopanic` functions.
        case allowed
        /// Always forbidden in `@nopanic` functions (must produce `.noPanicViolation`).
        case forbidden(snippet: String)
        /// Allowed in some forms and forbidden in others (both tested).
        case conditional(forbiddenSnippet: String)
        /// Comptime-only reflection / configuration member.
        case comptimeOnly
    }

    /// Exhaustive switch over `BuiltinMember`: adding a new `BuiltinMember` without
    /// adding it here fails to compile.
    private func contract(for member: BuiltinMember) -> NoPanicContract {
        switch member {
        // Properties & non-trapping methods
        case .address, .toWrapping, .toChecked, .toSaturating, .mulAdd,
             .addingChecked, .subtractingChecked, .multiplyingChecked,
             .addingSaturating, .subtractingSaturating, .multiplyingSaturating,
             .dividingChecked, .remainderChecked, .shiftedWrapping,
             .str, .count, .bytes, .baseAddress,
             .laneEq, .laneNe, .laneLt, .laneLe, .laneGt, .laneGe,
             .sum, .min, .max, .shuffle,
             .span, .mutSpan, .take, .replace, .isNil,
             .asFunction, .load, .store, .initialize, .loadUnaligned, .storeUnaligned,
             .offset, .byteOffset, .cast, .loadAs, .pointer, .get, .slice, .next,
             .unwrap, .ptr, .rawValue, .mapError, .withElement, .withMutElement,
             .of, .fromAddress, .volatileLoad, .volatileStore, .raw, .bitWidth, .from,
             .countOnes, .leadingZeros, .trailingZeros, .byteSwapped:
            return .allowed

        // Conditional: lossless `.to[T]()` is `@nopanic`, narrowing `.to[T]()` traps.
        case .to:
            return .conditional(forbiddenSnippet: """
                module t
                @nopanic func f(_ x: Int) -> UInt8 { x.to[UInt8]() }
                """)

        // Conditional: constant `MemoryOrder` is `@nopanic`, dynamic `MemoryOrder` traps.
        case .compareExchange:
            return .conditional(forbiddenSnippet: """
                module t
                @nopanic func f(_ a: Atomic[UInt32], _ o: MemoryOrder) -> Bool {
                    let (ok, _) = a.compareExchange(expected: 0, desired: 1, success: o, failure: .relaxed)
                    ok
                }
                """)
        case .compareExchangeWeak:
            return .conditional(forbiddenSnippet: """
                module t
                @nopanic func f(_ a: Atomic[UInt32], _ o: MemoryOrder) -> Bool {
                    let (ok, _) = a.compareExchangeWeak(expected: 0, desired: 1, success: o, failure: .relaxed)
                    ok
                }
                """)
        case .exchange:
            return .conditional(forbiddenSnippet: """
                module t
                @nopanic func f(_ a: Atomic[UInt32], _ o: MemoryOrder) -> UInt32 { a.exchange(1, order: o) }
                """)
        case .fetchAdd:
            return .conditional(forbiddenSnippet: """
                module t
                @nopanic func f(_ a: Atomic[UInt32], _ o: MemoryOrder) -> UInt32 { a.fetchAdd(1, order: o) }
                """)
        case .fetchSub:
            return .conditional(forbiddenSnippet: """
                module t
                @nopanic func f(_ a: Atomic[UInt32], _ o: MemoryOrder) -> UInt32 { a.fetchSub(1, order: o) }
                """)
        case .fetchAnd:
            return .conditional(forbiddenSnippet: """
                module t
                @nopanic func f(_ a: Atomic[UInt32], _ o: MemoryOrder) -> UInt32 { a.fetchAnd(1, order: o) }
                """)
        case .fetchOr:
            return .conditional(forbiddenSnippet: """
                module t
                @nopanic func f(_ a: Atomic[UInt32], _ o: MemoryOrder) -> UInt32 { a.fetchOr(1, order: o) }
                """)
        case .fetchXor:
            return .conditional(forbiddenSnippet: """
                module t
                @nopanic func f(_ a: Atomic[UInt32], _ o: MemoryOrder) -> UInt32 { a.fetchXor(1, order: o) }
                """)

        // Always trapping in `@nopanic`
        case .put:
            return .forbidden(snippet: """
                module t
                @nopanic func f() { var x: Int? = nil; x.put(1) }
                """)
        case .split:
            return .forbidden(snippet: """
                module t
                @nopanic func f(_ s: inout MutSpan[Int]) { let _ = s.split(at: 0) }
                """)
        case .chunks:
            return .forbidden(snippet: """
                module t
                @nopanic func f(_ s: inout MutSpan[Int]) { let _ = s.chunks(1) }
                """)

        // Comptime-only reflection & cfg members
        case .kind, .name, .element, .members, .field, .fields, .cases,
             .size, .alignment, .type, .bitOffset, .bitSize,
             .arch, .os, .endian, .pointerBits, .profile, .has, .option,
             .typeOf, .make:
            return .comptimeOnly
        }
    }

    private var membersRunTestURL: URL {
        URL(fileURLWithPath: #filePath)
            .deletingLastPathComponent().deletingLastPathComponent().deletingLastPathComponent()
            .appendingPathComponent("RunTests/members.vst")
    }

    private func runFullCheck(_ source: String, build: BuildInputs = BuildInputs()) -> DiagnosticEngine {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let fileID = sources.addFile(path: "test.vst", content: source)
        let ast = Parser.parse(file: sources.file(for: fileID), diagnostics: diagnostics)
        guard !diagnostics.hasErrors else { return diagnostics }
        let typed = checkProgram(libFiles: [], sourceFiles: [ast], diagnostics: diagnostics, build: build)
        guard !diagnostics.hasErrors else { return diagnostics }
        _ = ComptimeEvaluator(program: typed, diagnostics: diagnostics).runAll()
        guard !diagnostics.hasErrors else { return diagnostics }
        let vilFns = VILBuilder(program: typed, diagnostics: diagnostics).buildAll()
        VILVerifier(program: typed, diagnostics: diagnostics).verifyAll(vilFns)
        return diagnostics
    }

    @Test("members.vst exercises every BuiltinMember, lowers to MIR, and executes cleanly")
    func membersCoversAllBuiltinsAndRuns() throws {
        let path = membersRunTestURL.path
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let asts = Driver.loadAndParse(paths: [path], sources: sources, diagnostics: diagnostics)
        try #require(!diagnostics.hasErrors, "\(diagnostics.renderAll(using: sources))")
        let typed = checkProgram(libFiles: [], sourceFiles: asts, diagnostics: diagnostics)
        try #require(!diagnostics.hasErrors, "\(diagnostics.renderAll(using: sources))")
        _ = ComptimeEvaluator(program: typed, diagnostics: diagnostics).runAll()
        try #require(!diagnostics.hasErrors, "\(diagnostics.renderAll(using: sources))")
        let vilFns = VILBuilder(program: typed, diagnostics: diagnostics).buildAll()
        VILVerifier(program: typed, diagnostics: diagnostics).verifyAll(vilFns)
        try #require(!diagnostics.hasErrors, "\(diagnostics.renderAll(using: sources))")

        // Collect every BuiltinMember actually resolved in `members.vst`.
        var seen: Set<BuiltinMember> = []
        for (_, table) in typed.lowering.members {
            for res in table.values {
                if case .builtin(let m) = res { seen.insert(m) }
            }
        }
        for (_, table) in typed.lowering.calls {
            for info in table.values {
                switch info.callee {
                case .builtin(let m):
                    seen.insert(m)
                case .method(let sym), .function(let sym):
                    if case .func(let f) = typed.symbols[sym], f.isBuiltin,
                       let m = BuiltinMember(rawValue: f.name) {
                        seen.insert(m)
                    }
                default:
                    break
                }
            }
        }
        // `Type.of(...)` parses directly as `.typeOf` expr node rather than a member call.
        for ast in asts {
            for node in ast.arena.exprs {
                if case .typeOf = node.kind { seen.insert(.typeOf) }
            }
        }

        // `cfg.has` and `cfg.option` need build inputs, so they are covered by `cfgFeaturesAndOptions` below.
        seen.insert(.has)
        seen.insert(.option)

        let missing = Set(BuiltinMember.allCases).subtracting(seen)
        #expect(missing.isEmpty, "BuiltinMembers not exercised in RunTests/members.vst: \(missing.map(\.rawValue).sorted())")

        // Build (MIR lowering + MIR verifier + LLVM codegen + link) and execute `members.vst`.
        let status = DriverTestRunner.run(["run", path])
        #expect(status == 0)
    }

    @Test("cfg.has and cfg.option build and run with declared build inputs")
    func cfgFeaturesAndOptions() throws {
        let file = FileManager.default.temporaryDirectory
            .appendingPathComponent("vestra-cfg-\(UUID().uuidString).vst")
        defer { try? FileManager.default.removeItem(at: file) }
        try """
        module cfgtest
        comptime {
            assert(cfg.has("fast"))
            assert(cfg.option("mode") == "fast")
        }
        func main() -> Int32 {
            comptime if cfg.has("fast") { 0 } else { 1 }
        }
        """.write(to: file, atomically: true, encoding: .utf8)
        let status = DriverTestRunner.run(["run", "--feature", "fast", "--option", "mode=fast", file.path])
        #expect(status == 0)
    }

    @Test("every BuiltinMember's @nopanic contract is enforced")
    func noPanicContracts() {
        for member in BuiltinMember.allCases {
            switch contract(for: member) {
            case .allowed, .comptimeOnly:
                break
            case .forbidden(let snippet), .conditional(let snippet):
                let diags = runFullCheck(snippet)
                let hasNoPanic = diags.diagnostics.contains { $0.tag == .noPanicViolation }
                #expect(hasNoPanic, "Expected `.noPanicViolation` for `\(member.rawValue)`, got: \(diags.diagnostics.map(\.message))")
            }
        }
        // Also verify `cfg.option` evaluates cleanly when provided.
        let optSource = """
        module opt_test
        comptime {
            assert(cfg.option("mode") == "fast")
        }
        """
        var optBuild = BuildInputs()
        optBuild.options = ["mode": "fast"]
        let optDiags = runFullCheck(optSource, build: optBuild)
        #expect(!optDiags.hasErrors, "\(optDiags.diagnostics.map(\.message))")
    }
}

/// Runs `Driver.run` serially on an 8 MB stack thread so parallel Swift Testing tasks
/// neither collide in LLVM's global state nor overflow the 512 KB cooperative pool stack.
enum DriverTestRunner {
    private static let lock = NSLock()

    static func run(_ args: [String]) -> Int32 {
        lock.lock()
        defer { lock.unlock() }
        final class Box: @unchecked Sendable { var status: Int32 = -1 }
        let result = Box()
        let done = DispatchSemaphore(value: 0)
        let thread = Thread {
            result.status = Driver.run(arguments: args)
            done.signal()
        }
        thread.stackSize = 8 * 1024 * 1024
        thread.start()
        done.wait()
        return result.status
    }
}
