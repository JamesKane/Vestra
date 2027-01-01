import Foundation
import Testing
@testable import VestraDriver

@Suite("Calling conventions")
struct ConventionTests {
    /// §12.3: `efiapi` is the platform's C convention. On `x86_64` without a
    /// system that is Microsoft's, whose first argument is in `rcx`, and not the
    /// one the target would use.
    @Test func efiapiTakesItsFirstArgumentWhereTheFirmwarePutsIt() throws {
        let dir = FileManager.default.temporaryDirectory.appendingPathComponent("vestra-efi-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: dir) }
        try """
        [package]
        name = "a"
        targets = ["x86_64-freestanding"]
        [modules]
        "a" = ["a.vst"]
        [[image]]
        name = "a"
        kind = "program"
        entry = "_start"
        panic = "hang"
        """.write(to: dir.appendingPathComponent("Vestra.toml"), atomically: true, encoding: .utf8)
        try """
        module a
        @extern("efiapi") @symbol("given") func given(_ a: UInt64) -> UInt64 { a }
        @extern("C") @symbol("_start") public func start() -> Never { while true {} }
        """.write(to: dir.appendingPathComponent("a.vst"), atomically: true, encoding: .utf8)

        let out = dir.appendingPathComponent("out")
        #expect(Driver.run(arguments: [
            "build", "--package", dir.path, "--target", "x86_64-freestanding",
            "--release", "--emit-object", "--emit-asm", "-o", out.path,
        ]) == 0)
        let asm = try String(contentsOfFile: out.path + ".s", encoding: .utf8)
        let start = try #require(asm.range(of: "\ngiven:"))
        let rest = asm[start.upperBound...]
        // `_start` follows it, and the runtime symbols the object supplies after that.
        let body = rest[..<(rest.range(of: "\n_start:")?.lowerBound ?? rest.endIndex)]
        #expect(body.contains("rcx"), "\(body)")
        #expect(!body.contains("rdi"), "\(body)")
    }
}
