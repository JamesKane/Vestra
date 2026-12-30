import Foundation
import Testing
@testable import VestraDriver

@Suite("Backend CodeGenOptLevel forwarding")
struct CodeGenOptLevelTests {
    @Test func o3ForwardsAggressiveCodeGenOptLevel() throws {
        let dir = FileManager.default.temporaryDirectory
            .appendingPathComponent("vestra-optlevel-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: dir) }

        try """
        [package]
        name = "opt"

        [modules]
        "opt" = ["fib.vst"]

        [[image]]
        name = "opt"
        kind = "program"
        targets = ["aarch64-macos"]
        main = "opt.main"
        panic = "abort"
        """.write(to: dir.appendingPathComponent("Vestra.toml"), atomically: true, encoding: .utf8)

        let src = dir.appendingPathComponent("fib.vst")
        try """
        module opt

        @inline(.never)
        func fib(_ n: Int32) -> Int32 {
            if n < 2 { return n }
            return fib(n - 1) &+ fib(n - 2)
        }

        func main() -> Int32 {
            return fib(10)
        }
        """.write(to: src, atomically: true, encoding: .utf8)

        let outO2 = dir.appendingPathComponent("fib_o2")
        let outO3 = dir.appendingPathComponent("fib_o3")
        #expect(Driver.run(arguments: ["build", "-O2", "--package", dir.path, "--target", "aarch64-macos", "--emit-object", "--emit-asm", "-o", outO2.path]) == 0)
        #expect(Driver.run(arguments: ["build", "-O3", "--package", dir.path, "--target", "aarch64-macos", "--emit-object", "--emit-asm", "-o", outO3.path]) == 0)

        let asmO3 = try String(contentsOfFile: outO3.path + ".s", encoding: .utf8)
        // Extract `_Vopt.fib` function body and verify -O3 tail-duplicates the
        // base-case epilogue (requires LLVMCodeGenLevelAggressive on TargetMachine).
        guard let start = asmO3.range(of: "__Vopt.fib:") ?? asmO3.range(of: "_Vopt.fib:") else {
            Issue.record("Expected _Vopt.fib symbol in emitted assembly")
            return
        }
        let rest = asmO3[start.upperBound...]
        let end = rest.range(of: "-- End function")?.lowerBound ?? rest.endIndex
        let body = rest[..<end]
        let retCount = body.split(separator: "\n").filter { $0.trimmingCharacters(in: .whitespaces) == "ret" }.count
        #expect(retCount >= 2, "Expected -O3 backend codegen to tail-duplicate epilogue (found \(retCount) ret)")
    }

    @Test func allOptimizationFlagsEmitObjects() throws {
        let dir = FileManager.default.temporaryDirectory
            .appendingPathComponent("vestra-optflags-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: dir) }

        let src = dir.appendingPathComponent("trivial.vst")
        try """
        module trivial
        func main() -> Int32 { return 0 }
        """.write(to: src, atomically: true, encoding: .utf8)

        for flag in ["-O0", "-O1", "-O2", "-O3", "-Oz"] {
            let out = dir.appendingPathComponent("out_\(flag.dropFirst()).o")
            #expect(Driver.run(arguments: ["build", flag, "--emit-object", "-o", out.path, src.path]) == 0)
            #expect(FileManager.default.fileExists(atPath: out.path))
        }
    }
}
