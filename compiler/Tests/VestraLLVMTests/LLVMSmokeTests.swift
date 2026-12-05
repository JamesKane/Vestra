import Foundation
import Testing
import VestraCore
import VestraLLVM

@Test func llvmSmokeTestVerifyAndEmitArm64Object() throws {
    let moduleCtx = LLVMModuleContext(
        name: "phase0_smoke",
        targetTriple: TargetConfig.macOSArm64.triple
    )
    moduleCtx.buildTrivialMain(returnCode: 0)

    try moduleCtx.verify()

    let ir = moduleCtx.printIR()
    #expect(ir.contains("define i32 @main()"))
    #expect(ir.contains("ret i32 0"))

    let tempDir = FileManager.default.temporaryDirectory
        .appendingPathComponent("vestra-phase0-\(UUID().uuidString)")
    try FileManager.default.createDirectory(at: tempDir, withIntermediateDirectories: true)
    defer { try? FileManager.default.removeItem(at: tempDir) }

    let objPath = tempDir.appendingPathComponent("smoke.o").path
    try moduleCtx.emitObject(to: objPath, targetTriple: TargetConfig.macOSArm64.triple)

    let attrs = try FileManager.default.attributesOfItem(atPath: objPath)
    let fileSize = (attrs[.size] as? NSNumber)?.intValue ?? 0
    #expect(fileSize > 0)

    // Verify Mach-O 64-bit magic bytes (0xCF 0xFA 0xED 0xFE on little-endian arm64).
    let data = try Data(contentsOf: URL(fileURLWithPath: objPath))
    #expect(data.prefix(4) == Data([0xCF, 0xFA, 0xED, 0xFE]))
}
