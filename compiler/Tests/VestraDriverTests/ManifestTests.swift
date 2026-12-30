import Foundation
import Testing
import VestraCore
import VestraDriver

@Suite("Package manifests")
struct ManifestTests {
    /// Writes a package and checks it, returning the exit status.
    private func check(_ files: [String: String], _ flags: [String] = []) throws -> Int32 {
        let root = FileManager.default.temporaryDirectory.appendingPathComponent("vestra-\(UUID().uuidString)")
        defer { try? FileManager.default.removeItem(at: root) }
        for (path, text) in files {
            let file = root.appendingPathComponent(path)
            try FileManager.default.createDirectory(at: file.deletingLastPathComponent(), withIntermediateDirectories: true)
            try text.write(to: file, atomically: true, encoding: .utf8)
        }
        return Driver.run(arguments: ["check", "--package", root.path] + flags)
    }

    private let manifest = """
    [package]
    name = "app"
    targets = ["aarch64-macos", "x86_64-linux"]
    features = ["trace"]

    [modules]
    "app" = ["src/main.vst"]
    """

    private func package(_ source: String, manifest: String? = nil) -> [String: String] {
        ["Vestra.toml": manifest ?? self.manifest, "src/main.vst": "module app\n" + source]
    }

    /// §10: a module's full name is a name in `comptime` code, and before the
    /// type arguments of an expression.
    @Test func aModuleIsNamedInFull() throws {
        let manifest = """
        [package]
        name = "app"

        [modules]
        "app" = ["src/main.vst"]
        "app.core" = ["src/core.vst"]
        """
        let core = """
        module app.core
        public struct S { public var n: Int
            public const K: Int = 3 }
        public struct Box[T] { public var n: Int
            public static func zero() -> Int { 0 } }
        public typealias Boxed[T] = Box[T]
        public const LIMIT: Int = 5
        """
        func files(_ source: String) -> [String: String] {
            ["Vestra.toml": manifest, "src/core.vst": core, "src/main.vst": "module app\nimport app.core\n" + source]
        }
        for name in ["core", "app.core"] {
            let good = """
            func main() {
                comptime {
                    assert(Type.of(\(name).S).size == 8, "size")
                    assert(\(name).LIMIT == 5 && \(name).S.K == 3, "constants")
                    let s: \(name).S = \(name).S(n: 2)
                    assert(s.n == 2, "a value")
                }
                _ = \(name).Boxed[Int].zero()
            }
            """
            #expect(try check(files(good)) == 0, "\(name)")
            let bad = "func main() { comptime { assert(\(name).LIMIT == 6, \"wrong\") } }"
            #expect(try check(files(bad)) == 1, "\(name)")
        }
    }

    @Test func branchesLeftOutAreCheckedUnderAConfigurationThatTakesThem() throws {
        let good = "@when(cfg.has(\"trace\")) func f() -> Int { 1 }\n@when(cfg.os == .linux) func g() -> Int { 2 }"
        #expect(try check(package(good)) == 0)
        #expect(try check(package(good), ["--all-targets"]) == 0)
        for bad in [
            "@when(cfg.has(\"trace\")) func f() -> Int { nosuch }",
            "@when(cfg.os == .linux) func f() -> Int { true }",
            "func f() { comptime if cfg.os == .linux { let x: Int = true } }",
            "@when(cfg.os == .linux && cfg.os == .macos) func f() {}",
            "@when(cfg.has(\"nope\")) func f() {}",
            "struct S {}\n@when(cfg.os == .linux) struct S {}",
            "func f(n: Int) { comptime if n == 1 {} else if cfg.os == .linux { let x: Int = true } }",
            "@when(cfg.os == .linux) const A: Int = boom(9)\ncomptime func boom(_ x: Int) -> Int { assert(x < 4)\n x }",
        ] {
            #expect(try check(package(bad)) == 1, "\(bad)")
        }
    }

    @Test func stackFactorMultipliesEveryBudget() throws {
        let source = """
        protocol Store { @stack(max: 8) func save() using Suspend }
        struct D {}
        func tick() using Suspend { Fiber.pause() }
        extension D: Store { func save() using Suspend { var b: [64]UInt8 = [0; 64]
         tick()
         _ = b[0] } }
        """
        #expect(try check(package(source)) == 1)
        let factor = manifest + "\n[profile.debug]\nstack-factor = 1024"
        #expect(try check(package(source, manifest: factor)) == 0)
        let release = manifest + "\n[profile.release]\nstack-factor = 1024"
        #expect(try check(package(source, manifest: release)) == 1)
        #expect(try check(package(source, manifest: release), ["--release"]) == 0)
    }

    @Test func theManifestIsChecked() throws {
        #expect(try check(package("", manifest: manifest + "\nextra = 1")) == 1)
        #expect(try check(package("", manifest: manifest.replacingOccurrences(of: "[\"trace\"]", with: "[\"trace\", \"trace\"]"))) == 1)
        let option = manifest + "\n[[option]]\nname = \"size\"\nvalues = [\"small\", \"big\"]"
        #expect(try check(package("func f() -> Bool { cfg.option(\"size\") == \"big\" }", manifest: option)) == 0)
        #expect(try check(package("func f() -> Bool { cfg.option(\"size\") == \"huge\" }", manifest: option)) == 1)
        #expect(try check(package("func f() -> Bool { cfg.option(\"size\") == nil }", manifest: option)) == 1)
        #expect(try check(package("", manifest: manifest.replacingOccurrences(of: "\"app\" = [\"src/main.vst\"]", with: ""))) == 1)
        let image = manifest + "\n[[image]]\nname = \"app\"\nkind = \"program\"\nmain = \"app.run\"\npanic = \"abort\""
        #expect(try check(package("public func run() {}", manifest: image)) == 0)
        #expect(try check(package("func run() {}", manifest: image)) == 0)
        #expect(try check(package("func run(x: Int) {}", manifest: image)) == 1)
    }

    @Test func cLibraryRules() throws {
        let library = manifest + "\n[[image]]\nname = \"app\"\nkind = \"c-library\"\npanic = \"abort\""
        #expect(try check(package("@extern(\"C\") public func f() {}", manifest: library)) == 0)
        #expect(try check(package("", manifest: library + "\nmain = \"app.f\"")) == 1)
        #expect(try check(package("@thread_local static t: Int = 0", manifest: library)) == 1)
    }

    @Test func toml() throws {
        let table = try TOML.parse("a.b = 1\n[c]\nd = [\"x\", 'y',\n]\ne = { f = true }\n[[g]]\nh = 0x1_F\n[[g]]\n")
        #expect(table.keys == ["a", "c", "g"])
        for bad in ["a = 1\na = 2", "[a]\n[a]", "a = 01", "a = \"x", "a = 1 b = 2"] {
            #expect(throws: TOMLError.self) { try TOML.parse(bad) }
        }
    }
}
