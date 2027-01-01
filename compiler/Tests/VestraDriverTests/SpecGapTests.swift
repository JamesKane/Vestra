import Foundation
import Testing
@testable import VestraDriver

/// Programs that SPEC.md refuses and that were once accepted.
@Suite("Refused by the specification")
struct SpecGapTests {
    static let refused: [(String, String)] = [
        ("a cast to a function pointer", """
        func main() { let x: UInt64 = 1
            let y = x as [1]fn() -> Unit }
        """),
        ("a cast from a union", """
        @repr(union) struct U { var a: UInt32
            var b: UInt32 }
        func main() { let x = U(a: 1)
            let y = x as UInt32 }
        """),
        ("a misaligned field bound `inout` by a struct pattern", """
        @repr(packed) struct P { var a: UInt8
            var b: UInt32 }
        func main() { var p = P(a: 1, b: 2)
            match inout p { case P(a: _, b: inout x): x = 7 } }
        """),
        ("a `@bits` field bound `inout` by a struct pattern", """
        @repr(packed) struct P { @bits(3) var a: UInt8
            @bits(5) var b: UInt8 }
        func main() { var p = P(a: 1, b: 2)
            if inout P(a: inout x, b: _) = p { x = 7 } }
        """),
        ("a case with the name of a method", """
        enum E { case a
            func a() {} }
        func main() {}
        """),
        ("`MIN % -1` as a constant", """
        func main() { let c = Int8.min % -1 }
        """),
        ("a 128-bit shift past the width", """
        func main() { let c = UInt128(1) << 128 }
        """),
        ("a wide constant that does not fit its bits", """
        @repr(packed) struct P { @bits(70) var a: UInt128 }
        func main() { let p = P(a: 1180591620717411303424) }
        """),
        ("a `some` parameter in a protocol used as `dyn`", """
        protocol P { func g(_ x: some Eq) -> Int }
        func f(_ p: dyn P) {}
        func main() {}
        """),
        ("a `@cpu` method that fulfils a requirement", """
        protocol P { func go() -> Int }
        struct S {}
        extension S: P { @cpu("sha3") func go() -> Int { 1 } }
        func main() {}
        """),
        ("lane-wise operations in `@nofp`", """
        @nofp func f(_ a: [4]Int32) { var b = a
            b &+= a }
        func main() {}
        """),
        ("a `dyn` view made from another one, whose table differs", """
        protocol Z { func a() -> Int }
        protocol A { func m() -> Int }
        protocol B: Z, A {}
        func useA(_ x: dyn A) -> Int { x.m() }
        func pass(_ y: dyn B) -> Int { useA(y) }
        func main() {}
        """),
        ("a `linear` value written over in a run-once closure that only borrows it", """
        linear struct T { var n: Int }
        struct Pair { var a: T
            var b: T }
        func use(_ t: sink T) -> Int { let T(n: n) = t
            n }
        func run(_ f: sink nonescaping linear () -> Int) -> Int { f() }
        func main() {
            var p = Pair(a: T(n: 1), b: T(n: 20))
            let r = run({ let x = use(p.a)
                p.b = T(n: 5)
                x })
            _ = r + use(p.b) }
        """),
    ]

    @Test(arguments: refused)
    func isRefused(_ what: String, _ body: String) throws {
        let dir = FileManager.default.temporaryDirectory.appendingPathComponent("vestra-refused-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: dir) }
        let file = dir.appendingPathComponent("refused.vst")
        try ("module refused\n" + body + "\n").write(to: file, atomically: true, encoding: .utf8)
        #expect(Driver.run(arguments: ["check", file.path]) == 1, "\(what)")
    }

    /// §12.3: what gives way to a definition can be read or called as it.
    @Test(arguments: [
        """
        @symbol("w") @weak static a: [64]Int64 = [1; 64]
        @symbol("w") static b: Int8 = 7
        func main() -> Int32 { a[41].to[Int32]() }
        """,
        """
        @symbol("f") @weak func a() -> Int64 { 4 }
        @symbol("f") func b(_ x: Int32) -> Int32 { x }
        func main() -> Int32 { a().to[Int32]() }
        """,
    ])
    func aWeakDefinitionOfAnotherTypeIsRefused(_ body: String) throws {
        let dir = FileManager.default.temporaryDirectory.appendingPathComponent("vestra-weak-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: dir) }
        let file = dir.appendingPathComponent("weak.vst")
        try ("module weak\n" + body + "\n").write(to: file, atomically: true, encoding: .utf8)
        #expect(Driver.run(arguments: ["build", file.path, "-o", dir.appendingPathComponent("out").path]) == 1)
    }

    /// §12.3: under a build-wide `nofp`, the `memcpy` and the like that the
    /// compiler makes use no vector register either.
    @Test func theRuntimeSymbolsOfANofpBuildUseNoVectorRegister() throws {
        let dir = FileManager.default.temporaryDirectory.appendingPathComponent("vestra-nofp-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: dir) }
        try "module k\n@extern(\"C\") func _start() -> Never { while true {} }\n"
            .write(to: dir.appendingPathComponent("k.vst"), atomically: true, encoding: .utf8)
        try """
        [package]
        name = "k"

        [modules]
        "k" = ["k.vst"]

        [build]
        nofp = true

        [[image]]
        name = "k"
        kind = "program"
        targets = ["x86_64-freestanding"]
        entry = "_start"
        panic = "hang"

        """.write(to: dir.appendingPathComponent("Vestra.toml"), atomically: true, encoding: .utf8)
        let output = dir.appendingPathComponent("k.s")
        #expect(Driver.run(arguments: [
            "build", "--release", "--package", dir.path, "--target", "x86_64-freestanding",
            "--emit-asm", "-o", output.path]) == 0)
        let found = try FileManager.default.contentsOfDirectory(atPath: dir.path).filter { $0.hasSuffix(".s") }
        let text = try found.map { String(decoding: try Data(contentsOf: dir.appendingPathComponent($0)), as: UTF8.self) }.joined()
        #expect(text.contains("memcpy:"))
        #expect(!text.contains("xmm"))
    }
}
