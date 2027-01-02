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
        ("a `dyn` view made into what refines it", """
        protocol Z { func a() -> Int }
        protocol A { func m() -> Int }
        protocol B: Z, A {}
        func pass(_ x: dyn A) -> dyn B { x }
        func main() {}
        """),
        ("a `dyn` view inside a tuple made into another", """
        protocol Z { func a() -> Int }
        protocol A { func m() -> Int }
        protocol B: Z, A {}
        func pass(_ p: (dyn B, Int)) -> (dyn A, Int) { p }
        func main() {}
        """),
        ("an optional `dyn` view made into another", """
        protocol Z { func a() -> Int }
        protocol A { func m() -> Int }
        protocol B: Z, A {}
        func pass(_ p: (dyn B)?) -> (dyn A)? { p }
        func main() {}
        """),
        ("one `dyn` view made into two protocols", """
        protocol Z { func a() -> Int }
        protocol A { func m() -> Int }
        protocol B: Z, A {}
        protocol L { func l() }
        func use(_ x: dyn A & L) {}
        func pass(_ y: dyn B) { use(y) }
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
        ("a constant too large for `Float32`", """
        const X: Float32 = 1.0e39.to[Float32]()
        func main() { _ = X }
        """),
        ("a conversion that can trap in `@nopanic`", """
        @nopanic func f(_ x: Float64) -> Float32 { x.to[Float32]() }
        func main() {}
        """),
        ("a result that views the pair made for a converted `&` argument", """
        protocol A { func m() -> Int }
        protocol B: A {}
        func take(_ x: inout dyn A) -> Span[dyn A] { Span.of(x) }
        func pass(_ y: inout dyn B) -> Span[dyn A] { take(&y) }
        func main() {}
        """),
        ("an extension of an optional", """
        protocol Made { func made() -> Int }
        extension[T] Optional[T]: Made { func made() -> Int { 1 } }
        """),
        ("the type of a field as a type argument", """
        func new[T]() -> T { while true {} }
        protocol All { comptime static func all() -> Self { Self.make({ f => new[f.type]() }) } }
        """),
        ("a local's view made for one field and returned for another", """
        forbid RawMemory, Mmio, Asm, Extern
        nonescaping struct Sp { let s: Span[UInt8] }
        protocol Look: Discardable { func look() -> Int }
        protocol Wire { @bounded(by: m) static func read(_ m: Span[UInt8]) -> Self }
        extension UInt32: Wire { @bounded(by: m) static func read(_ m: Span[UInt8]) -> UInt32 { m[0].to[UInt32]() } }
        nonescaping struct Bytes { let all: Span[UInt8] }
        extension Bytes: Wire { @bounded(by: m) static func read(_ m: Span[UInt8]) -> Bytes { Bytes(all: m) } }
        @bounded(by: m) func take[T: Wire](_ m: Span[UInt8]) -> T { T.read(m) }
        protocol Decode: Discardable {
          @bounded(by: m) comptime static func go(_ m: Span[UInt8]) -> Self {
            let own: [4]UInt8 = [5; 4]
            let v = own.span()
            let x: Self = Self.make({ f => take(v) })
            for f in Type.of(Self).fields { comptime if f.type.kind == .primitive { return x } else { } }
            Self.make({ f => take(m) })
          } }
        nonescaping struct P { let body: Bytes; let id: UInt32 }
        derive(Decode) for P
        func clobber(_ n: Int) -> Int { var a: [64]Int = [n; 64]; for i in 0..<64 { a[i] += i }; a[n] }
        func main() -> Int32 { let a: [4]UInt8 = [3; 4]; let p: P = P.go(a.span()); let q = clobber(7); p.body.all[0].to[Int32]() + (q - q).to[Int32]() }
        """),
        ("a source changed for one field while another's view of it lives", """
        forbid RawMemory, Mmio, Asm, Extern
        nonescaping struct Sp { let s: Span[UInt8] }
        protocol Look: Discardable { func look() -> Int }
        protocol Wire { @bounded(by: m) static func read(_ m: Span[UInt8]) -> Self }
        extension UInt32: Wire { @bounded(by: m) static func read(_ m: Span[UInt8]) -> UInt32 { m[0].to[UInt32]() } }
        nonescaping struct Bytes { let all: Span[UInt8] }
        extension Bytes: Wire { @bounded(by: m) static func read(_ m: Span[UInt8]) -> Bytes { Bytes(all: m) } }
        @bounded(by: m) func take[T: Wire](_ m: Span[UInt8]) -> T { T.read(m) }
        protocol Decode: Discardable { func look() -> Int
          comptime static func go() -> Int {
            var own: [4]UInt8 = [5; 4]
            let v = own.span()
            let x: Self = Self.make({ f => take(v) })
            var n = 0
            for f in Type.of(Self).fields { comptime if f.type.kind == .primitive { own[0] = 99; n = x.look() } else { } }
            n
          } }
        nonescaping struct P { let body: Bytes; let id: UInt32 }
        extension P { func look() -> Int { self.body.all[0].to[Int]() } }
        derive(Decode) for P
        func main() -> Int32 { P.go().to[Int32]() }
        """),
        ("a field's view kept in a walk while another field's turn changes it", """
        forbid RawMemory, Mmio, Asm, Extern
        struct Buf { var b: [100]UInt8 }
        extension Buf { func view() -> Span[UInt8] { self.b.span() } }
        extension UInt16 { func view() -> Span[UInt8] { "abc".bytes() } }
        protocol W {
          inout func reset()
          comptime inout func go() -> Int {
            var hold: Span[UInt8] = "zz".bytes()
            var n = 0
            for f in Type.of(Self).fields {
              comptime if f.type.kind == .optional { self.reset(); n = hold[0].to[Int]() }
              else { hold = self[f].view() }
            }
            n
          }
        }
        struct P { var a: Buf; var o: Int?; var b: UInt16 }
        extension P { inout func reset() { self.a.b[0] = 99 } }
        derive(W) for P
        func main() -> Int32 { var p = P(a: Buf(b: [5; 100]), o: nil, b: 2);  p.go().to[Int32]() }
        """),
        ("a value moved for one field and used for another", """
        @extern("C") func putchar(_ c: Int32) -> Int32
        // Safety: putchar
        func put(_ c: Int) { 
            // Safety: putchar only writes a byte.
            with Extern { _ = putchar(c.to[Int32]()) } }
        struct Noisy { var n: Int
          deinit { put(48 + self.n); put(10) } }
        extension UInt8 { func eat(_ x: sink Noisy) {} }
        extension UInt16 { func eat(_ x: Noisy) {} }
        protocol W {
          comptime func go() -> Int {
            let x = Noisy(n: 3)
            for f in Type.of(Self).fields {
              comptime if f.type.kind == .optional { } else { self[f].eat(x); break }
            }
            var n = 0
            for f in Type.of(Self).fields {
              comptime if f.type.kind == .optional { n += x.n } else { }
            }
            n
          }
        }
        struct P { let a: UInt8; let o: Int?; let b: UInt16 }
        derive(W) for P
        func main() -> Int32 { P(a: 1, o: nil, b: 2).go().to[Int32]() }
        """),
        ("`Self.make` in a walk", """
        forbid RawMemory, Mmio, Asm, Extern
        nonescaping struct Sp { let s: Span[UInt8] }
        protocol Look: Discardable { func look() -> Int }
        protocol Mk { static func new() -> Self }
        extension Int: Mk { static func new() -> Int { 1 } }
        struct R { let n: Int }
        extension R: Mk { static func new() -> R { R(n: 2) } }
        func new[T: Mk]() -> T { T.new() }
        protocol W: Discardable { func sum() -> Int
         comptime static func go() -> Int { var n = 0
          for f in Type.of(Self).fields { comptime if f.type.kind == .primitive { } else {
            let z: Self = Self.make({ g => new() })
            n += z.sum() } }
          n } }
        struct P { let a: R; let b: Int }
        extension P { func sum() -> Int { self.a.n * 10 + self.b } }
        derive(W) for P
        func main() -> Int32 { P.go().to[Int32]() }
        """),
    ]

    @Test(arguments: refused)
    func isRefused(_ what: String, _ body: String) throws {
        let dir = FileManager.default.temporaryDirectory.appendingPathComponent("vestra-refused-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: dir) }
        let file = dir.appendingPathComponent("refused.vst")
        try ("module refused\n" + body + "\n").write(to: file, atomically: true, encoding: .utf8)
        #expect(DriverTestRunner.run(["check", file.path]) == 1, "\(what)")
    }

    /// §4.1: a finite value too large for a float does not fit it.
    @Test(arguments: [
        "func make() -> Float64 { 1.0e39 }",
        "func make() -> UInt128 { UInt128.max }",
    ])
    func aValueTooLargeForAFloatTraps(_ make: String) throws {
        let dir = FileManager.default.temporaryDirectory.appendingPathComponent("vestra-trap-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: dir) }
        let file = dir.appendingPathComponent("trap.vst")
        let out = dir.appendingPathComponent("out")
        let main = "func main() -> Int32 { let y = make().to[Float32]()\n if y > 0.0 { return 0 }\n 1 }"
        try "module trap\n\(make)\n\(main)\n".write(to: file, atomically: true, encoding: .utf8)
        #expect(DriverTestRunner.run(["build", file.path, "-o", out.path]) == 0)
        let process = Process()
        process.executableURL = out
        try process.run()
        process.waitUntilExit()
        #expect(process.terminationReason == .uncaughtSignal)
    }

    /// §10: what only the compiler has, and what only the program knows.
    @Test(arguments: [
        "func n(_ f: Span[Field]) -> Int { f.count }\nfunc main() { _ = n(Type.of(R).fields) }",
        "func main() { var n = 0\n for f in Type.of(R).fields { n += f.offset }\n _ = n }",
        "func n(_ s: StrConst) -> Int { Type.of(R).field(s).offset }\nfunc main() { _ = n(\"x\") }",
        "func n(_ i: Int) -> Int { Type.of(R).fields[i].offset }\nfunc main() { _ = n(0) }",
        "func main() { _ = Type.of(R).field(\"none\").offset }",
    ])
    func reflectionThatCannotBeWorkedOutIsRefused(_ body: String) throws {
        let dir = FileManager.default.temporaryDirectory.appendingPathComponent("vestra-reflect-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: dir) }
        let file = dir.appendingPathComponent("reflect.vst")
        try "module reflect\nstruct R { var x: Int }\n\(body)\n".write(to: file, atomically: true, encoding: .utf8)
        #expect(DriverTestRunner.run(["build", file.path, "-o", dir.appendingPathComponent("out").path]) == 1)
    }

    /// §10, §12.3: a layout that has no answer is refused, not taken for 0.
    @Test(arguments: [
        "struct S { let z: UInt8; let a: [Type.of(S).size]UInt8 }\nfunc main() { _ = Type.of(S).size }",
        "// Safety: none.\nasm(const: [i: Type.of(R).field(\"none\").offset]) { \".equ x, {i}\" }\nfunc main() {}",
        """
        @repr(packed) struct B { @bits(3) var a: UInt8; @bits(5) var b: UInt8 }
        // Safety: none.
        asm(const: [i: Type.of(B).field("b").offset]) { ".equ x, {i}" }
        func main() {}
        """,
        """
        protocol P { comptime func p() { for f in Type.of(Self).fields { comptime { assert(f.offset > 0, "first") } } } }
        derive(P) for R
        func main() { R(x: 1).p() }
        """,
    ])
    func layoutsWithoutAnAnswerAreRefused(_ body: String) throws {
        let dir = FileManager.default.temporaryDirectory.appendingPathComponent("vestra-layout-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: dir) }
        let file = dir.appendingPathComponent("layout.vst")
        try "module layout\nstruct R { var x: Int }\n\(body)\n".write(to: file, atomically: true, encoding: .utf8)
        #expect(DriverTestRunner.run(["build", file.path, "-o", dir.appendingPathComponent("out").path]) == 1)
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
        #expect(DriverTestRunner.run(["build", file.path, "-o", dir.appendingPathComponent("out").path]) == 1)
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
        #expect(DriverTestRunner.run([
            "build", "--release", "--package", dir.path, "--target", "x86_64-freestanding",
            "--emit-asm", "-o", output.path]) == 0)
        let found = try FileManager.default.contentsOfDirectory(atPath: dir.path).filter { $0.hasSuffix(".s") }
        let text = try found.map { String(decoding: try Data(contentsOf: dir.appendingPathComponent($0)), as: UTF8.self) }.joined()
        #expect(text.contains("memcpy:"))
        #expect(!text.contains("xmm"))
    }
}
