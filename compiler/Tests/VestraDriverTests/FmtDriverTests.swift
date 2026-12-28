import Foundation
import Testing
import VestraDriver

@Test func driverFmtFormatsInPlaceAndCheckMode() throws {
    let dir = FileManager.default.temporaryDirectory
        .appendingPathComponent("vestra-fmt-test-\(UUID().uuidString)")
    try FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
    defer { try? FileManager.default.removeItem(at: dir) }

    let file = dir.appendingPathComponent("demo.vst")
    try "module demo\nfunc add(_ a:Int,_ b:Int)->Int{\na+b\n}\n".write(to: file, atomically: true, encoding: .utf8)

    // `--check` fails before formatting
    #expect(Driver.run(arguments: ["fmt", "--check", file.path]) == 1)

    // Default mode formats in-place
    #expect(Driver.run(arguments: ["fmt", file.path]) == 0)
    let formatted = try String(contentsOf: file, encoding: .utf8)
    #expect(formatted == "module demo\nfunc add(_ a: Int, _ b: Int) -> Int {\n    a + b\n}\n")

    // `--check` passes after formatting
    #expect(Driver.run(arguments: ["fmt", "--check", file.path]) == 0)

    // Syntax error returns non-zero without clobbering the file
    let broken = dir.appendingPathComponent("broken.vst")
    let brokenContent = "module broken\nfunc f( {\n"
    try brokenContent.write(to: broken, atomically: true, encoding: .utf8)
    #expect(Driver.run(arguments: ["fmt", broken.path]) == 1)
    #expect(try String(contentsOf: broken, encoding: .utf8) == brokenContent)
}
