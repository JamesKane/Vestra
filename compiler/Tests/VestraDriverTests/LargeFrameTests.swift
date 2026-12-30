import Foundation
import Testing
@testable import VestraDriver

@Suite("Large frames without a system")
struct LargeFrameTests {
    /// A callee's large array, once inlined, stays on the caller's stack while
    /// the caller calls others.
    @Test func aLargeBufferStaysInItsCalleeWhereThereIsNoSystem() throws {
        let dir = FileManager.default.temporaryDirectory
            .appendingPathComponent("vestra-frames-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: dir) }

        try """
        [package]
        name = "frames"
        targets = ["x86_64-freestanding", "x86_64-linux"]

        [modules]
        "frames" = ["frames.vst"]

        [[image]]
        name = "bare"
        kind = "program"
        targets = ["x86_64-freestanding"]
        entry = "frames.outer"

        [[image]]
        name = "hosted"
        kind = "program"
        targets = ["x86_64-linux"]
        main = "frames.main"
        panic = "abort"
        """.write(to: dir.appendingPathComponent("Vestra.toml"), atomically: true, encoding: .utf8)

        let src = dir.appendingPathComponent("frames.vst")
        try """
        module frames

        func fill(_ at: Int) -> UInt8 {
            var buf: [4096]UInt8 = [0; 4096]
            buf[at & 4095] = 1
            return buf[(at &* 7) & 4095]
        }

        @inline(.never)
        func other(_ n: Int) -> UInt8 { n.toWrapping[UInt8]() }

        @extern("C") @symbol("outer")
        public func outer(_ at: Int) -> UInt8 { fill(at) &+ other(at) }

        @when(cfg.os == .freestanding)
        @panic_handler @nopanic func onPanic(_ file: StrConst, _ line: UInt32) -> Never { while true {} }

        func main() { _ = outer(1) }
        """.write(to: src, atomically: true, encoding: .utf8)

        for (target, kept) in [("x86_64-freestanding", true), ("x86_64-linux", false)] {
            let out = dir.appendingPathComponent(target)
            #expect(Driver.run(arguments: ["build", "-O2", "--package", dir.path, "--target", target, "--emit-object", "--emit-asm", "-o", out.path]) == 0)
            let asm = try String(contentsOfFile: out.path + ".s", encoding: .utf8)
            #expect(asm.contains("fill") == kept, "\(target)")
        }
    }
}
