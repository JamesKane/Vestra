import Foundation
import Testing
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
import VestraVIL
@testable import VestraDriver

/// What the kernel pilot of 2026-12-28 found.
@Suite("Kernel pilot findings")
struct KernelFindingsTests {
    private func package(_ files: [String: String]) throws -> URL {
        let root = FileManager.default.temporaryDirectory.appendingPathComponent("vestra-pilot-\(UUID().uuidString)")
        for (name, content) in files {
            let url = root.appendingPathComponent(name)
            try FileManager.default.createDirectory(at: url.deletingLastPathComponent(), withIntermediateDirectories: true)
            try content.write(to: url, atomically: true, encoding: .utf8)
        }
        return root
    }

    @Test("A definition is linked where a dependency declares the same symbol")
    func symbolDeclaredByADependency() throws {
        let root = try package([
            "lib/Vestra.toml": """
            [package]
            name = "rt"
            targets = ["aarch64-freestanding"]
            [modules]
            "rt" = ["rt.vst"]
            """,
            "lib/rt.vst": """
            module rt
            @extern("C") func app_main()
            @extern("C") @symbol("_start") public func start() -> Never {
                // Safety: the program defines it.
                with Extern { app_main() }
                while true {}
            }
            @panic_handler @nopanic func onPanic(_ f: StrConst, _ l: UInt32) -> Never { while true {} }
            """,
            "app/Vestra.toml": """
            [package]
            name = "app"
            targets = ["aarch64-freestanding"]
            [modules]
            "app" = ["main.vst"]
            [dependencies]
            rt = { path = "../lib" }
            [[image]]
            name = "app"
            kind = "program"
            entry = "_start"
            """,
            "app/main.vst": """
            module app
            import rt
            @extern("C") @symbol("app_main") public func appMain() {}
            """,
        ])
        defer { try? FileManager.default.removeItem(at: root) }
        let status = Driver.run(arguments: [
            "build", "--package", root.appendingPathComponent("app").path, "--target", "aarch64-freestanding",
            "-o", root.appendingPathComponent("out.elf").path,
        ])
        #expect(status == 0)
    }

    @Test("A constant argument of another kind is refused")
    func constantArgumentKinds() throws {
        for call in ["g[3]()", "f[\"x\"]()"] {
            let root = try package(["a.vst": """
            module a
            func f[const N: Int]() {}
            func g[const S: StrConst]() {}
            func h() { \(call) }
            """])
            defer { try? FileManager.default.removeItem(at: root) }
            #expect(Driver.run(arguments: ["check", root.appendingPathComponent("a.vst").path]) == 1, "\(call)")
        }
    }

    @Test("A `static` is made from another module's enum case")
    func comptimeImportedEnumCase() throws {
        let root = try package(["abi.vst": """
        module abi
        public enum Kind: UInt8 { case none = 0
            case one = 1 }
        """, "a.vst": """
        module a
        import abi
        struct Ref { var kind: abi.Kind }
        comptime func made() -> Ref { Ref(kind: abi.Kind.one) }
        static REF: Ref = made()
        func main() -> Int32 { match REF.kind { case .one: 0
            case .none: 1 } }
        """])
        defer { try? FileManager.default.removeItem(at: root) }
        let status = Driver.run(arguments: [
            "build", "--lib", root.appendingPathComponent("abi.vst").path, root.appendingPathComponent("a.vst").path,
            "-o", root.appendingPathComponent("out").path,
        ])
        #expect(status == 0)
    }

    @Test("Moving out of a borrowed pattern says to write `sink`")
    func borrowedPatternNamesSink() {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let file = sources.addFile(path: "a.vst", content: """
        module a
        linear struct Token { let n: Int }
        func spend(_ t: sink Token) { let Token(n: _) = t }
        func f(_ slot: sink Token?) {
            if let t = slot { spend(t) }
        }
        """)
        let ast = Parser.parse(file: sources.file(for: file), diagnostics: diagnostics)
        let typed = checkProgram(libFiles: [], sourceFiles: [ast], diagnostics: diagnostics)
        let functions = VILBuilder(program: typed, diagnostics: diagnostics).buildAll()
        VILVerifier(program: typed, diagnostics: diagnostics).verifyAll(functions)
        #expect(diagnostics.renderAll(using: sources).contains("write `sink` before it"))
    }
}
