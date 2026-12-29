import Foundation
import Testing
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSyntax
@testable import VestraDriver

@Suite("Audit reports")
struct AuditTests {
    /// The report of a program that passes the check, without the folder of its file.
    private func audit(_ source: String, _ report: AuditReport) throws -> String {
        let file = FileManager.default.temporaryDirectory.appendingPathComponent("vestra-\(UUID().uuidString).vst")
        defer { try? FileManager.default.removeItem(at: file) }
        try ("module a\n" + source).write(to: file, atomically: true, encoding: .utf8)
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let asts = Driver.loadAndParse(paths: [file.path], sources: sources, diagnostics: diagnostics)
        let typed = checkProgram(libFiles: [], sourceFiles: asts, diagnostics: diagnostics)
        try #require(!diagnostics.hasErrors, "\(diagnostics.renderAll(using: sources))")
        let (text, problems) = Audit(asts: asts, sources: sources, typed: typed).render([report])
        #expect(problems.isEmpty)
        return text.replacingOccurrences(of: sources.file(for: asts[0].fileID).path, with: "a.vst")
    }

    @Test func unsafeListsEveryDischargeAndAssertionWithItsComment() throws {
        let source = """
        struct Cell {
            private let p: MutPtr[UInt8]?
            func peek() -> Int {
                // Safety: the pointer is nil,
                // so nothing is read.
                with RawMemory { 0 }
            }
        }
        struct Lock { private var c: RawCell[Int] }
        // Safety: only the holder touches it.
        @asserted extension Lock: Shareable {}
        @when(cfg.os == .linux) func other() {
            // Safety: left out of this build.
            with Mmio {}
        }
        """
        #expect(try audit(source, .unsafe) == """
        == unsafe ==
        a.vst:7: with RawMemory in Cell.peek
            Safety: the pointer is nil, so nothing is read.
        a.vst:12: @asserted Lock: Shareable
            Safety: only the holder touches it.
        a.vst:15: with Mmio in other
            Safety: left out of this build.
        a.vst:2: Cell wraps unsafe code, is not `Sendable` and is not `@threadbound`

        """)
    }

    @Test func aDischargeInADeinitNamesItsType() throws {
        let source = """
        @threadbound struct Held { private let n: Int
            deinit {
                // Safety: nothing.
                with RawMemory {}
            }
        }
        """
        #expect(try audit(source, .unsafe).contains("a.vst:5: with RawMemory in Held.deinit\n"))
    }

    @Test func aThreadboundWrapperIsMarked() throws {
        let source = """
        @threadbound struct Guard {
            private let id: Int
            func unlock() {
                // Safety: nothing.
                with RawMemory {}
            }
        }
        """
        #expect(try !audit(source, .unsafe).contains("wraps unsafe code"))
    }

    /// §12.7: a `deinit`, and a function of the module whose result holds the type.
    @Test func unsafeListsWrappersMadeByDeinitAndMaker() throws {
        let source = """
        struct Held { private let p: MutPtr[UInt8]?
            deinit {
                // Safety: nothing.
                with RawMemory {}
            }
        }
        struct Made { private let p: MutPtr[UInt8]? }
        struct Plain { private let p: MutPtr[UInt8]? }
        func make() -> Made? {
            // Safety: nothing.
            with Extern { nil }
        }
        func use(_ x: Plain) {
            // Safety: nothing.
            with Asm {}
        }
        """
        let report = try audit(source, .unsafe)
        #expect(report.contains("Held wraps unsafe code"))
        #expect(report.contains("Made wraps unsafe code"))
        #expect(!report.contains("Plain wraps unsafe code"))
    }

    @Test func capabilitiesListsEachRow() throws {
        let source = """
        capability struct Sleep { private let token: Unit }
        struct S { func nap() using inout Sleep {} }
        @without(Alloc) func pure() {}
        """
        #expect(try audit(source, .capabilities) == """
        == capabilities ==
        a.vst:2: capability struct Sleep
        a.vst:3: S.nap using (inout Sleep)
        a.vst:4: pure using () @without(Alloc)

        """)
    }

    @Test func asmListsEveryBlockAsWritten() throws {
        let source = """
        // Safety: a marker.
        asm { "nop" }
        func f() {
            // Safety: a no-op.
            with Asm {
                asm(clobbers: ["memory"]) { "nop" }
            }
        }
        """
        #expect(try audit(source, .asm) == """
        == asm ==
        a.vst:3: module-level asm
            Safety: a marker.
          | asm { "nop" }
        a.vst:7: asm in f
          | asm(clobbers: ["memory"]) { "nop" }

        """)
    }

    @Test func linkageListsEveryAttribute() throws {
        let source = """
        @section(".text.boot") @symbol("boot_entry") func boot() {}
        @inline(.never) func quiet() {}
        @extern("C") func puts(_ p: Ptr[UInt8]) -> Int32
        """
        #expect(try audit(source, .linkage) == """
        == linkage ==
        a.vst:2: @section(".text.boot") on boot
        a.vst:2: @symbol("boot_entry") on boot
        a.vst:4: @extern("C") on puts

        """)
    }

    @Test func theCommandFailsOnAProgramThatDoesNotCheck() throws {
        let file = FileManager.default.temporaryDirectory.appendingPathComponent("vestra-\(UUID().uuidString).vst")
        defer { try? FileManager.default.removeItem(at: file) }
        try "module a\nfunc f() { with RawMemory {} }".write(to: file, atomically: true, encoding: .utf8)
        #expect(Driver.run(arguments: ["audit", "--unsafe", file.path]) == 1)
    }
}

@Suite("Audit of the stack")
struct StackAuditTests {
    @Test("Suspending and ordinary functions are both listed from their code")
    func listsFrames() throws {
        let file = FileManager.default.temporaryDirectory.appendingPathComponent("vestra-\(UUID().uuidString).vst")
        defer { try? FileManager.default.removeItem(at: file) }
        try """
        module a
        func one() -> Int { 1 }
        func wait() using Suspend { Fiber.pause() }
        func main() {
            let body = { wait() }
            _ = stackSize(of: body) + one()
        }
        """.write(to: file, atomically: true, encoding: .utf8)
        #expect(Driver.run(arguments: ["audit", "--stack", file.path]) == 0)
    }
}
