import Testing
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
import VestraVIL
@testable import VestraDriver

/// What a copied-out argument no longer conflicts with, and what still does
/// (SPEC §5.6). The values the callee then sees are `RunTests/copiedargument.vst`.
@Suite("Copied-out arguments")
struct CopiedArgumentTests {
    private static let declarations = #"""
        module t
        struct Task { var id: Int }
        struct Big { var a: [16]Int }
        struct S { var current: Int; var table: [8]UInt64; var big: Big; var sum: Int
         inout func wake(_ i: Int) {}
         func next(after n: Int) -> Int { self.current + n }
         inout func takeNext() -> Int { self.current &+= 1; self.current }
         func load(_ s: Span[UInt64]) {}
         inout func load2(_ s: Span[UInt64]) {}
         inout func set(_ v: UInt64) {}
         inout func send(_ b: Big) {}
        }
        struct W { var a: Int; var b: Int }
        struct Holder { var s: Span[Int]; var n: Int }
        func g(_ t: inout W, _ n: Int) {}
        func h(_ n: Int, _ t: inout Int) {}
        func bump(_ x: inout Int) -> Int { x &+= 1; x }
        func add(_ a: Int, _ b: Int) -> Int { a &+ b }
        func two(_ a: Int, _ k: sink W) {}
        func twoB(_ a: Int, _ b: Int) {}
        func fill(_ s: MutSpan[Int], _ v: Int) {}
        func views(_ s: MutSpan[Int], _ v: Span[Int]) {}
        func ex(_ t: inout [4]Int, _ v: Span[Int]) {}
        func exr(_ v: Span[Int], _ t: inout [4]Int) {}
        func ident(_ s: Span[Int]) -> Span[Int] { s }
        func pick(_ s: sink MutSpan[Int]) -> MutSpan[Int] { s }
        func apply2(_ a: Int, _ f: nonescaping (Int) -> Unit) { f(a) }
        func apply3(_ f: nonescaping (Int) -> Unit, _ a: Int) { f(a) }
        func mm(_ t: inout [4]Int, _ n: Int) {}
        func hs(_ t: inout Holder, _ v: Span[Int]) {}
        func vb(_ t: inout Big, _ n: Int) {}
        func vbb(_ t: inout Big, _ n: Big) {}
        func id(_ n: Int) -> Int { n }
        capability struct Ctr { var arr: [4]Int; var n: Int }
        struct Oops { let code: Int }
        func fail(_ n: Int) throws(Oops) -> Int { throw Oops(code: n) }
        func tick() using inout Ctr { Ctr.arr[0] = 50 }
        """#

    private func errors(_ function: String) -> [String] {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let file = sources.addFile(path: "test.vst", content: Self.declarations + "\n" + function + "\nfunc main() {}\n")
        let ast = Parser.parse(file: sources.file(for: file), diagnostics: diagnostics)
        if !diagnostics.hasErrors {
            let typed = checkProgram(libFiles: [], sourceFiles: [ast], diagnostics: diagnostics)
            if !diagnostics.hasErrors { _ = ComptimeEvaluator(program: typed, diagnostics: diagnostics).runAll() }
            if !diagnostics.hasErrors {
                let functions = VILBuilder(program: typed, diagnostics: diagnostics).buildAll()
                VILVerifier(program: typed, diagnostics: diagnostics).verifyAll(functions)
            }
        }
        return diagnostics.diagnostics.map { "\($0.tag.rawValue): \($0.message)" }
    }

    @Test("accepted", arguments: [
        ("ok_wake", #"""
            func f(_ s: inout S) { s.wake(s.current) }
            """#),
        ("ok_field", #"""
            func f() { var t = W(a: 1, b: 2); g(&t, t.b) }
            """#),
        ("ok_hx", #"""
            func f() { var x = 1; h(x, &x) }
            """#),
        ("ok_nested", #"""
            func f(_ s: inout S) { s.wake(s.next(after: 1)) }
            """#),
        ("ok_add", #"""
            func f() { var x = 1; let y = add(x, bump(&x)); _ = y }
            """#),
        ("ok_add2", #"""
            func f() { var x = 1; let y = add(bump(&x), x); _ = y }
            """#),
        ("ok_fill", #"""
            func f() { var a = [1,2,3,4]; fill(a.mutSpan(), a[0]) }
            """#),
        ("ok_fillpick", #"""
            func f() { var a = [1,2,3,4]; fill(pick(a.mutSpan()), a[0]) }
            """#),
        ("ok_set", #"""
            func f(_ s: inout S) { s.set(s.table.span()[0]) }
            """#),
        ("ok_clos1", #"""
            func f() { var sum = 0; apply2(sum, { x => sum &+= x }) }
            """#),
        ("ok_clos2", #"""
            func f() { var sum = 0; apply3({ x => sum &+= x }, sum) }
            """#),
        ("ok_len", #"""
            func f() { var t = W(a: 1, b: 2); two(add(t.a, 0), t) }
            """#),
        ("ok_elem", #"""
            func f() { var a = [1,2,3,4]; mm(&a, a[2]) }
            """#),
        ("ok_chain", #"""
            func f() { var x = 1; var y = add(add(x, bump(&x)), add(bump(&x), x)); _ = y }
            """#),
        ("ok_loop", #"""
            func f() { var x = 1; for _ in 0..<3 { h(x, &x); _ = add(x, bump(&x)) } }
            """#),
        ("ok_after", #"""
            func f() { var x = 1; h(x, &x); x = 3; let a = [x]; _ = a }
            """#),
        ("ok_seq", #"""
            func f() { var a = [1,2,3,4]; twoB(mm0(&a), a.span()[0]) }
            func mm0(_ a: inout [4]Int) -> Int { 0 }
            """#),
        ("ok_unused", #"""
            func f() { var a = [1,2,3,4]; var m = a.mutSpan(); twoB(pickn2(&m), a[1]) }
            func pickn2(_ s: inout MutSpan[Int]) -> Int { 0 }
            """#),
        ("ok_elemspan", #"""
            func f(_ s: inout S) { s.set(s.table.span()[0] &+ 1) }
            """#),
        ("ok_recvcopy", #"""
            struct P { var v: Int }
            extension P { func plus(_ n: Int) -> Int { self.v &+ n } }
            func bw(_ w: inout P) -> Int { w.v = 9; 1 }
            func f() { var p = P(v: 1); _ = p.plus(bw(&p)) }
            """#),
        ("ok_seqview", #"""
            func sv(_ a: Int, _ b: Span[Int]) {}
            func mm0(_ a: inout [4]Int) -> Int { 0 }
            func f() { var a = [1,2,3,4]; sv(mm0(&a), a.span()) }
            """#),
        ("ok_copysink", #"""
            func f() { var t = W(a: 1, b: 2); two(t.a, t) }
            """#),
    ])
    func accepted(_ name: String, _ function: String) {
        let found = errors(function)
        #expect(found.isEmpty, "\(name): \(found)")
    }

    @Test("refused", arguments: [
        ("no_ret", #"""
            func vw(_ a: [4]Int) -> Span[Int] { a.span() }
            func f() { var a = [1,2,3,4]; ex(&a, vw(a)) }
            """#),
        ("no_view", #"""
            func f(_ s: inout S) { s.load2(s.table.span()) }
            """#),
        ("no_big", #"""
            func f(_ s: inout S) { s.send(s.big) }
            """#),
        ("no_big2", #"""
            func f() { var b = Big(a: [0; 16]); vbb(&b, b) }
            """#),
        ("no_move", #"""
            struct N { var a: Int; var big: [16]Int }
            func tk(_ a: Int, _ k: sink N) {}
            func f() { var t = N(a: 1, big: [0; 16]); tk(t.a, t) }
            """#),
        ("no_take", #"""
            func f(_ s: inout S) { s.wake(s.takeNext()) }
            """#),
        ("no_two", #"""
            func f() { var x = 1; h(bump(&x), &x); g2(&x, &x) }
            func g2(_ a: inout Int, _ b: inout Int) {}
            """#),
        ("no_named", #"""
            func f() { var a = [1,2,3,4]; var m = a.mutSpan(); fill(m, a[1]); m[0] = 1 }
            """#),
        ("no_named2", #"""
            func f() { var a = [1,2,3,4]; var m = a.mutSpan(); twoB(pickn(&m), a[1]); m[0] = 1 }
            func pickn(_ s: inout MutSpan[Int]) -> Int { 0 }
            """#),
        ("no_named3", #"""
            func w(_ s: inout MutSpan[Int], _ v: Int) {}
            func f() { var a = [1,2,3,4]; var m = a.mutSpan(); w(&m, a[1]) }
            """#),
        ("no_views", #"""
            func f() { var a = [1,2,3,4]; views(a.mutSpan(), a.span()) }
            """#),
        ("no_ex", #"""
            func f() { var a = [1,2,3,4]; ex(&a, a.span()) }
            """#),
        ("no_exr", #"""
            func f() { var a = [1,2,3,4]; exr(a.span(), &a) }
            """#),
        ("no_exid", #"""
            func f() { var a = [1,2,3,4]; ex(&a, ident(a.span())) }
            """#),
        ("no_slice", #"""
            func f() { var a = [1,2,3,4]; if let s = a.span().slice(from: 0, to: 2) { ex(&a, s) } }
            """#),
        ("no_slice2", #"""
            func f() { var a = [1,2,3,4]; ex(&a, a.span().slice(from: 0, to: 2) ?? a.span()) }
            """#),
        ("no_kept", #"""
            func f() { var a = [1,2,3,4]; var z = [0,0,0,0]; var kept = z.span(); mm(&a, if true { kept = a.span(); 0 } else { 0 }); _ = kept[0] }
            """#),
        ("no_write", #"""
            func f() { var x = 1; twoB(x, if true { x = 5; 1 } else { 2 }); g3(x) }
            func g3(_ a: Int) {}
            """#),
        ("no_holder", #"""
            func f() { var a = [1,2,3,4]; var t = Holder(s: a.span(), n: 0); hs(&t, t.s) }
            """#),
        ("no_inside", #"""
            func f() { var a = [1,2,3,4]; _ = id(if true { var (m, s) = (a.mutSpan(), a.span()); let before = s[0]; m[0] = 9; before &+ s[0] } else { 0 }) }
            """#),
        ("no_insideLoop", #"""
            func f() { var a = [1,2,3,4]; _ = id(if true { var t = 0; for inout e in a { e = 7; t = t &+ a[0] }; t } else { 0 }) }
            """#),
        ("no_afterCatch", #"""
            func f() -> Int { var a = [1,2,3,4]; do { _ = id(try fail(1)) } catch { var (m, s) = (a.mutSpan(), a.span()); let before = s[0]; m[0] = 9; return before &+ s[0] }; 0 }
            """#),
        ("no_afterBreak", #"""
            func f() { var a = [1,2,3,4]; while true { _ = id(if true { break } else { 1 }) }; var (m, s) = (a.mutSpan(), a.span()); let before = s[0]; m[0] = 9; _ = before &+ s[0] }
            """#),
        ("no_withBlock", #"""
            func f() { var k = Ctr(arr: [1,2,3,4], n: 0); _ = id(if true { with Ctr = &k { let s = k.arr.span(); let before = s[0]; tick(); before &+ s[0] } } else { 0 }) }
            """#),
        ("no_genericResult", #"""
            func mk[T](_ x: Int) -> T? { nil }
            func md(_ t: inout W) -> Int { 0 }
            func take[T](_ w: W, _ n: Int) -> T? { nil }
            func f[T](_ w: inout W) -> T? { take(w, md(&w)) }
            """#),
        ("no_genericLength", #"""
            func use[const N: Int](_ a: [N]Int, _ n: Int) {}
            func md[const N: Int](_ a: inout [N]Int) -> Int { 0 }
            func f[const N: Int](_ a: inout [N]Int) { use(a, md(&a)) }
            """#),
    ])
    func refused(_ name: String, _ function: String) {
        let found = errors(function)
        #expect(!found.isEmpty && found.allSatisfy { $0.hasPrefix("exclusivity") || $0.hasPrefix("move") || $0.hasPrefix("useAfter") },
                "\(name): \(found)")
    }
}
