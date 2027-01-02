import Foundation
import Testing
@testable import VestraDriver

/// What the port of the VectraOS kernel found, 2027-01-01. What it found in the
/// output of the compiler is in `RunTests/run.py` (`bare_release`).
@Suite("Kernel port findings")
struct KernelPortTests {
    private func package(_ files: [String: String]) throws -> URL {
        let root = FileManager.default.temporaryDirectory.appendingPathComponent("vestra-port-\(UUID().uuidString)")
        for (name, content) in files {
            let url = root.appendingPathComponent(name)
            try FileManager.default.createDirectory(at: url.deletingLastPathComponent(), withIntermediateDirectories: true)
            try content.write(to: url, atomically: true, encoding: .utf8)
        }
        return root
    }

    private func manifest(_ name: String, _ module: String, _ dependencies: [String]) -> String {
        """
        [package]
        name = "\(name)"
        targets = ["aarch64-freestanding"]
        [modules]
        "\(module)" = ["main.vst"]
        [dependencies]
        \(dependencies.map { "\($0) = { path = \"../\($0)\" }" }.joined(separator: "\n"))
        """
    }

    @Test("A package is checked after those it depends on, whatever they are called", arguments: ["k", "z"])
    func packageOrder(_ middle: String) throws {
        let root = try package([
            "l/Vestra.toml": manifest("l", "l.at", []),
            "l/main.vst": """
            module l.at
            public protocol Word {
                using Env
                func get() using Env -> Int
            }
            """,
            "\(middle)/Vestra.toml": manifest(middle, "\(middle).g", ["l"]),
            "\(middle)/main.vst": """
            module \(middle).g
            import l.at
            public func g[W: at.Word](_ w: W) using W.Env -> Int { w.get() }
            """,
            "t/Vestra.toml": manifest("t", "t", [middle, "l"]),
            "t/main.vst": "module t\nimport \(middle).g\n",
        ])
        defer { try? FileManager.default.removeItem(at: root) }
        #expect(DriverTestRunner.run(["check", "--package", root.appendingPathComponent("t").path]) == 0)
    }

    private func check(_ body: String) throws -> Int32 {
        let root = try package(["a.vst": "module a\nstatic TABLE: [4]UInt64 = [0; 4]\n\(body)\n"])
        defer { try? FileManager.default.removeItem(at: root) }
        return DriverTestRunner.run(["check", root.appendingPathComponent("a.vst").path])
    }

    @Test("The index of an `addr` is held to `@nopanic` and to the rules of moves")
    func addrIndex() throws {
        #expect(try check("@nopanic func f() -> Ptr[UInt64] { addr(TABLE[3]) }") == 0)
        #expect(try check("func f(_ i: Int) -> Ptr[UInt64] { addr(TABLE[i]) }") == 0)
        #expect(try check("@nopanic func f(_ i: Int) -> Ptr[UInt64] { addr(TABLE[i]) }") == 1)
        #expect(try check("""
        unique struct Box { let at: Int }
        func eat(_ b: sink Box) {}
        func f(_ b: sink Box) -> Ptr[UInt64] { eat(b); addr(TABLE[b.at]) }
        """) == 1)
    }

    @Test("A shift amount that starts with a literal may be of another type")
    func shiftAmount() throws {
        #expect(try check("func f(_ x: UInt64, _ k: Int) -> UInt64 { x << (8 * k) | x >> (64 - 8 * (1 + k)) }") == 0)
        #expect(try check("func f(_ x: UInt64, _ k: UInt8) -> UInt64 { x << (1 << k) }") == 0)
        #expect(try check("func f(_ x: UInt64) -> UInt64 { x << (8 * 8) }") == 1)
        #expect(try check("func f(_ x: UInt64, _ k: Int, _ n: UInt8) -> UInt64 { x << (8 * k + n) }") == 1)
    }

    @Test("A `library` is built, with the interface of what it exports beside it")
    func libraryBuilt() throws {
        let root = try package([
            "l/Vestra.toml": """
            [package]
            name = "l"
            targets = ["aarch64-macos"]
            [modules]
            "l" = ["main.vst"]
            [[image]]
            name = "l"
            kind = "library"
            exports = ["l"]
            """,
            "l/main.vst": "module l\npublic func two() -> Int { 2 }\n",
        ])
        defer { try? FileManager.default.removeItem(at: root) }
        let folder = root.appendingPathComponent("l").path
        #expect(DriverTestRunner.run(["check", "--package", folder, "--target", "aarch64-macos"]) == 0)
        #if os(macOS)
        let made = root.appendingPathComponent("libl.dylib").path
        #expect(DriverTestRunner.run(["build", "--package", folder, "--target", "aarch64-macos", "-o", made]) == 0)
        #expect(FileManager.default.fileExists(atPath: made))
        #expect(FileManager.default.fileExists(atPath: root.appendingPathComponent("l.aarch64-macos.vsti").path))
        #endif
    }
}
