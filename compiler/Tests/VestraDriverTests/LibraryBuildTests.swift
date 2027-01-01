import Foundation
import Testing
@testable import VestraDriver

@Suite("Names in what is linked")
struct LibraryBuildTests {
    private func build(_ source: String, image: String, target: String? = nil, extra: [String] = []) throws -> Int32 {
        let dir = FileManager.default.temporaryDirectory.appendingPathComponent("vestra-names-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: dir) }
        try """
        [package]
        name = "a"
        [modules]
        "a" = ["a.vst"]
        [[image]]
        name = "a"
        \(image)
        """.write(to: dir.appendingPathComponent("Vestra.toml"), atomically: true, encoding: .utf8)
        try source.write(to: dir.appendingPathComponent("a.vst"), atomically: true, encoding: .utf8)
        var arguments = ["build", "--package", dir.path, "-o", dir.appendingPathComponent("out").path] + extra
        if let target { arguments += ["--target", target] }
        return Driver.run(arguments: arguments)
    }

    /// One of two definitions of a name would be renamed, and the other exported.
    @Test func twoDefinitionsOfOneNameAreRefused() throws {
        let source = """
        module a
        struct A {}
        struct B {}
        extension A { @extern("C") public static func make() -> Int32 { 1 } }
        extension B { @extern("C") public static func make() -> Int32 { 2 } }
        """
        #expect(try build(source, image: "kind = \"c-library\"\npanic = \"abort\"") == 1)
    }

    @Test func aNameALinkerReadsAsAPatternIsNotExported() throws {
        let source = """
        module a
        @extern("C") @symbol("star*") public func star() -> Int32 { 1 }
        """
        #expect(try build(source, image: "kind = \"c-library\"\npanic = \"abort\"") == 1)
    }

    /// §13: the object supplies the runtime symbols, but not one that the
    /// program writes in module-level `asm`.
    @Test func aRuntimeSymbolWrittenInAssemblyIsNotSuppliedAgain() throws {
        let source = """
        module a
        // Safety: a symbol of the program's own.
        asm {
            \".globl memset\\nmemset:\\n  ret\"
        }
        @extern("C") @symbol("_start") public func start() -> Never { while true {} }
        """
        let image = "kind = \"program\"\nentry = \"_start\"\npanic = \"hang\""
        #expect(try build(source, image: image, target: "aarch64-freestanding", extra: ["--emit-object"]) == 0)
    }
}
