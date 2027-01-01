import Foundation
import Testing
@testable import VestraDriver

/// An `Int128` literal is compiled as the number written, over its whole range
/// (`RunTests/rawwide.vst` checks the values).
@Suite("128-bit literals")
struct WideIntegerTests {
    private func exit(_ body: String) throws -> Int32 {
        let dir = FileManager.default.temporaryDirectory
            .appendingPathComponent("vestra-wide-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: dir) }
        let source = dir.appendingPathComponent("wide.vst")
        try "module wide\nfunc f(_ v: Int128) {}\nfunc main() {\n\(body)\n}\n"
            .write(to: source, atomically: true, encoding: .utf8)
        return Driver.run(arguments: ["build", source.path, "-o", dir.appendingPathComponent("out").path])
    }

    @Test func literalsInTheRangeOfAnInt64Build() throws {
        #expect(try exit("f(0x7fff_ffff_ffff_ffff)") == 0)
        #expect(try exit("f(-0x8000_0000_0000_0000)") == 0)
    }

    @Test func literalsPastItBuild() throws {
        #expect(try exit("f(0x8000_0000_0000_0000)") == 0)
        #expect(try exit("f(0xffff_ffff_ffff_ffff)") == 0)
        #expect(try exit("f(-0x8000_0000_0000_0001)") == 0)
    }
}
