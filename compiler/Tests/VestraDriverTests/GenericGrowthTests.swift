import Foundation
import Testing
@testable import VestraDriver

@Suite("Endless instances")
struct GenericGrowthTests {
    /// §7.2: six types whose tables each need the next one, twelve times as
    /// wide. No function comes round before the types are past naming.
    @Test func aLongRingThroughTablesIsRefused() throws {
        let bound = "Escapable & Discardable"
        let many = { (each: (Int) -> String) in (0..<12).map(each).joined(separator: ", ") }
        var source = """
        module ring
        protocol Go { func go(_ n: Int) }
        struct W[\(many { "A\($0): \(bound)" })] {
        \((0..<12).map { "    let a\($0): A\($0)?" }.joined(separator: "\n"))
        }

        """
        for i in 0..<6 {
            source += """
            struct S\(i)[T: \(bound)] { let v: T? }
            extension[T: \(bound)] S\(i)[T]: Go {
                func go(_ n: Int) {
                    let wide: W[\(many { _ in "T" })]? = nil
                    let next = S\((i + 1) % 6)(v: wide)
                    let d: dyn Go = next
                    if n > 0 { d.go(n - 1) }
                }
            }

            """
        }
        source += """
        func main() -> Int32 {
            let one: Int? = 1
            let first = S0(v: one)
            let d: dyn Go = first
            d.go(3)
            0
        }

        """
        let dir = FileManager.default.temporaryDirectory.appendingPathComponent("vestra-ring-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: dir) }
        let file = dir.appendingPathComponent("ring.vst")
        try source.write(to: file, atomically: true, encoding: .utf8)
        #expect(Driver.run(arguments: ["check", file.path]) == 1)
    }
}
