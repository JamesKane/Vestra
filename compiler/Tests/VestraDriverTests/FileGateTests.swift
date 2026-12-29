import Foundation
import Testing
@testable import VestraDriver

/// §10: `@when` before the `module` line gates the whole file.
@Suite("A file's @when")
struct FileGateTests {
    private func package(_ x86: String, _ extra: String = "") throws -> URL {
        let dir = FileManager.default.temporaryDirectory.appendingPathComponent("vestra-gate-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
        let files = [
            "Vestra.toml": """
            [package]
            name = "k"
            targets = ["aarch64-freestanding", "x86_64-freestanding"]
            [modules]
            "k" = ["main.vst"]
            "k.x86" = ["x86.vst"]
            "k.caps" = ["caps.vst"]
            [[image]]
            name = "k"
            kind = "program"
            entry = "_start"
            panic = "hang"
            """,
            "main.vst": """
            module k
            import k.x86

            @when(cfg.arch == .x86_64) func size() -> Int { x86.page() }
            @when(cfg.arch == .aarch64) func size() -> Int { 2 }

            @symbol("_start") public func start() -> Never {
                _ = size()
                while true {}
            }
            \(extra)
            """,
            "x86.vst": x86,
            "caps.vst": """
            module k.caps
            public capability struct Load {}
            """,
        ]
        for (name, text) in files {
            try text.write(to: dir.appendingPathComponent(name), atomically: true, encoding: .utf8)
        }
        return dir
    }

    private func check(_ dir: URL, _ target: String) -> Int32 {
        Driver.run(arguments: ["check", "--package", dir.path, "--target", target])
    }

    /// The imports go with the file, and the `forbid` header, which covers the
    /// module on every target, still finds what it names through them.
    @Test func checksOnBothTargets() throws {
        let dir = try package("""
        @when(cfg.arch == .x86_64)
        module k.x86
        import k.caps
        forbid caps.Load

        public func page() -> Int { 4096 }
        """)
        defer { try? FileManager.default.removeItem(at: dir) }
        #expect(check(dir, "aarch64-freestanding") == 0)
        #expect(check(dir, "x86_64-freestanding") == 0)
    }

    /// A gated file is an inactive branch where it is left out, and is checked.
    @Test func isCheckedWhereItIsLeftOut() throws {
        let dir = try package("""
        @when(cfg.arch == .x86_64)
        module k.x86

        public func page() -> Int { "no" }
        """)
        defer { try? FileManager.default.removeItem(at: dir) }
        #expect(check(dir, "aarch64-freestanding") != 0)
    }

    @Test func declaresNothingWhereItIsLeftOut() throws {
        let dir = try package("""
        @when(cfg.arch == .x86_64)
        module k.x86

        public func page() -> Int { 4096 }
        """, "func bad() -> Int { x86.page() }")
        defer { try? FileManager.default.removeItem(at: dir) }
        #expect(check(dir, "aarch64-freestanding") != 0)
        #expect(check(dir, "x86_64-freestanding") == 0)
    }

    /// The guard is checked even where the file declares nothing.
    @Test func guardsAnEmptyFile() throws {
        let dir = try package("""
        @when(cfg.arch == .riscv64)
        module k.x86
        """, "")
        defer { try? FileManager.default.removeItem(at: dir) }
        #expect(check(dir, "x86_64-freestanding") != 0)
    }
}
