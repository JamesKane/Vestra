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

/// The two lowerings agree (docs/09-backend.md §9.10) on every run test and
/// every accepted program of the conformance suite, as far as code generation
/// lowers them.
@Suite("Event comparison")
struct EventComparisonTests {
    private var compiler: URL {
        URL(fileURLWithPath: #filePath)
            .deletingLastPathComponent().deletingLastPathComponent().deletingLastPathComponent()
    }

    /// Lowering recurses as deep as expressions nest, and a test's thread has a
    /// much smaller stack than the compiler's own.
    private func compare(_ files: [URL]) throws -> [EventDifference] {
        nonisolated(unsafe) var result: Result<[EventDifference], Error> = .success([])
        let done = DispatchSemaphore(value: 0)
        let thread = Thread {
            result = Result { try compareHere(files) }
            done.signal()
        }
        thread.stackSize = 8 << 20
        thread.start()
        done.wait()
        return try result.get()
    }

    private func compareHere(_ files: [URL]) throws -> [EventDifference] {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let parsed = try files.map { file in
            let id = try sources.loadFile(at: file.path)
            return Parser.parse(file: sources.file(for: id), diagnostics: diagnostics)
        }
        let typed = checkProgram(
            libFiles: Array(parsed.dropLast()), sourceFiles: [parsed.last!], diagnostics: diagnostics)
        guard !diagnostics.hasErrors else { return [] }
        _ = ComptimeEvaluator(program: typed, diagnostics: diagnostics).runAll()
        let vil = VILBuilder(program: typed, diagnostics: diagnostics).buildAll()
        VILVerifier(program: typed, diagnostics: diagnostics).verifyAll(vil)
        guard !diagnostics.hasErrors else { return [] }
        let lowering = MIRLowering(program: typed, diagnostics: diagnostics)
        let mir = lowering.lower(files: parsed.map(\.fileID), main: nil)
        // What lowering cannot do yet it says, and nothing else goes wrong.
        for diagnostic in diagnostics.diagnostics where diagnostic.severity == .error && diagnostic.tag != .unimplemented {
            Issue.record("\(files.last!.lastPathComponent): \(diagnostic.message)")
        }
        for violation in MIRVerifier(properties: lowering.properties).verify(mir) {
            Issue.record("\(files.last!.lastPathComponent): \(violation)")
        }
        return EventComparison(properties: lowering.properties).compare(
            mir: mir, origins: lowering.origins, arguments: lowering.arguments, vil: vil)
    }

    @Test("on the run tests")
    func runTests() throws {
        let folder = compiler.appendingPathComponent("RunTests")
        let files = try FileManager.default.contentsOfDirectory(atPath: folder.path).filter { $0.hasSuffix(".vst") }
        var found: [String] = []
        for file in files.sorted() {
            found += try compare([folder.appendingPathComponent(file)]).map { "\(file): \($0)" }
        }
        #expect(found.isEmpty, "\(found.count) differ:\n\(found.joined(separator: "\n"))")
    }

    @Test("on the accepted conformance programs")
    func conformance() throws {
        let root = compiler.deletingLastPathComponent().appendingPathComponent("conformance")
        let rows = try String(contentsOf: root.appendingPathComponent("expect.tsv"), encoding: .utf8)
            .split(separator: "\n").dropFirst().map { $0.split(separator: "\t", omittingEmptySubsequences: false) }
        var found: [String] = []
        for row in rows where row[2] == "accept" {
            let file = String(row[1])
            let libraries = file.hasPrefix("effects/") ? ["effects/lib/fx.vst"] : ["model/model.vst", "model/wire.vst"]
            found += try compare((libraries + [file]).map { root.appendingPathComponent($0) }).map { "\(file): \($0)" }
        }
        #expect(found.isEmpty, "\(found.count) differ:\n\(found.prefix(60).joined(separator: "\n"))")
    }
}
