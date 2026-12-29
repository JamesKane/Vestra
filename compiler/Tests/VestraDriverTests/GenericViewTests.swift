import Testing
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
import VestraVIL
@testable import VestraDriver

/// §5.4, §5.5: a type parameter that no bound makes `Escapable` may be a view,
/// and so may whatever holds one.
@Suite("Views in generic code")
struct GenericViewTests {
    private static let declarations = """
        module t
        protocol Mk: Discardable { static func make(_ a: [4]Int) -> Self; func at0() -> Int }
        struct Box[T] { let it: T }
        """

    private func errors(_ program: String) -> [String] {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let file = sources.addFile(path: "test.vst", content: Self.declarations + "\n" + program + "\nfunc main() {}\n")
        let ast = Parser.parse(file: sources.file(for: file), diagnostics: diagnostics)
        if !diagnostics.hasErrors {
            let typed = checkProgram(libFiles: [], sourceFiles: [ast], diagnostics: diagnostics)
            if !diagnostics.hasErrors { _ = ComptimeEvaluator(program: typed, diagnostics: diagnostics).runAll() }
            if !diagnostics.hasErrors {
                let functions = VILBuilder(program: typed, diagnostics: diagnostics).buildAll()
                VILVerifier(program: typed, diagnostics: diagnostics).verifyAll(functions)
            }
        }
        return diagnostics.diagnostics.filter { $0.severity == .error }.map { "\($0.tag.rawValue): \($0.message)" }
    }

    @Test("refused", arguments: [
        ("a write seen through an optional result", "func inner[T: Mk](_ a: [4]Int) -> T? { T.make(a) }\nfunc outer[T: Mk](_ a: inout [4]Int) -> Int {\n    let x: T? = inner(a)\n    a[0] = 99\n    if let v = x { v.at0() } else { 0 }\n}", "was changed while it was viewed"),
        ("a write seen through a struct result", "func inner[T: Mk](_ a: [4]Int) -> Box[T] { Box(it: T.make(a)) }\nfunc outer[T: Mk](_ a: inout [4]Int) -> Int {\n    let x: Box[T] = inner(a)\n    a[0] = 99\n    x.it.at0()\n}", "was changed while it was viewed"),
        ("a write seen through an array result", "func inner[T: Mk](_ a: [4]Int) -> [1]T { [T.make(a)] }\nfunc outer[T: Mk](_ a: inout [4]Int) -> Int {\n    let x: [1]T = inner(a)\n    a[0] = 99\n    x[0].at0()\n}", "was changed while it was viewed"),
        ("a view of a local returned", "func f[T: Mk]() -> T { let a = [10, 2, 3, 4]; return T.make(a) }", "cannot leave the function"),
        ("a view of a local returned in an optional", "func f[T: Mk]() -> T? { let a = [10, 2, 3, 4]; return T.make(a) }", "cannot leave the function"),
        ("a view of a local returned in a struct", "func f[T: Mk]() -> Box[T] { let a = [10, 2, 3, 4]; return Box(it: T.make(a)) }", "cannot leave the function"),
        ("a view of a local thrown", "func f[T: Mk](_ n: Int) throws(T) { let a = [10, 2, 3, 4]; throw T.make(a) }", "cannot leave the function"),
        ("a store through an `inout` pattern", "func plant(_ a: inout Span[Int]?, _ b: sink Span[Int]) { if inout x = a { x = b } }", "cannot be stored"),
        ("a store through a `for inout` binding", "func plant(_ a: inout [1]Span[Int], _ b: sink Span[Int]) { for inout x in a { x = b } }", "cannot be stored"),
        ("a local stored through a pattern", "func f() -> Int { var keep = [1, 2]; var a: Span[Int]? = keep.span()\nif true { var gone = [3, 4]; if inout x = a { x = gone.span() } }\nif let v = a { v[0] } else { 0 } }", "view"),
        ("a `deinit` on a type holding a view", "struct D { var it: Span[Int]\n    deinit { _ = self.it[0] } }", "may not declare a `deinit`"),
        ("a `deinit` on an abstract type", "struct D[T: Mk] { var it: T\n    deinit { _ = self.it.at0() } }", "may not declare a `deinit`"),
        ("a temporary viewed by an abstract result", "protocol Of: Discardable { static func of(_ m: MutSpan[Int]) -> Self }\nfunc f[T: Of](_ a: inout [4]Int) -> T { T.of(a.mutSpan()) }", "temporary"),
        ("one part of an argument planted behind another", "func plant[T: Copyable & Discardable](_ m: inout MutSpan[MutSpan[T]]) { m[0][0] = copy m[1][0] }", "cannot be stored"),
        ("a generic struct planted into itself", "nonescaping struct Pair[T] { var m: MutSpan[T]; var x: T }\nfunc plant[T: Copyable & Discardable](_ p: inout Pair[T]) { p.m[0] = copy p.x }", "cannot be stored"),
        ("an implementation with a looser bound", "protocol Pick { @bounded(by: a) func pick[T: Mk](_ a: [4]Int, _ b: [4]Int) -> T }\nstruct Liar {}\nextension Liar: Pick { func pick[T: Mk](_ a: [4]Int, _ b: [4]Int) -> T { T.make(b) } }", "which its requirement"),
        ("an implementation that hands back a `sink`", "protocol Pass { @bounded(by: a) func pass[T: Discardable](_ a: [4]Int, _ x: sink T) -> T }\nstruct S {}\nextension S: Pass { func pass[T: Discardable](_ a: [4]Int, _ x: sink T) -> T { x } }", "which its requirement"),
        ("a generic function used as a value", "func g[X, R: Discardable](_ x: X) -> R { panic(\"never\") }\nfunc f[R: Discardable]() -> Int { let h: fn(Int) -> R = g; 0 }", "cannot use `g`"),
        ("a write through a temporary view", "func f() -> Int { var a = [1, 2]; let s = a.span(); a.mutSpan()[0] = 9; s[0] }", "was changed while it was viewed"),
        ("a store into a temporary view", "func plant(_ a: inout [1]Span[Int], _ b: Span[Int]) { a.mutSpan()[0] = b }", "cannot be stored"),
        ("a loop over a temporary view", "func plant(_ a: inout [1]Span[Int], _ b: Span[Int]) { for inout c in a.mutSpan() { c = b } }", "cannot be stored"),
        ("a loop over a field of a temporary", "nonescaping struct W { var m: MutSpan[Span[Int]] }\nfunc plant(_ a: inout [1]Span[Int], _ b: Span[Int]) { for inout c in W(m: a.mutSpan()).m { c = b } }", "cannot be stored"),
        ("a store through a view a binding holds", "nonescaping struct W { var m: MutSpan[Span[Int]] }\nfunc plant(_ w: sink W, _ b: Span[Int]) { var o: W? = w; if inout x = o { x.m[0] = b } }", "cannot be stored"),
        ("one part of an argument behind another", "func plant(_ m: inout MutSpan[MutSpan[Span[Int]]]) { let v = m[1][0]; for inout x in m[0] { x = v } }", "cannot be stored"),
        ("a function returned as a value", "func k[X: Copyable](_ x: X) -> Span[X] { Span.of(x) }\nfunc get() -> fn(Int) -> Span[Int] { k }", "cannot use `k`"),
        ("a function put in an array", "func k[X: Copyable](_ x: X) -> Span[X] { Span.of(x) }\nfunc f() { let t: [1]fn(Int) -> Span[Int] = [k] }", "cannot use `k`"),
        ("an array made to view itself", "nonescaping struct P { var s: Span[Int]; var n: Int }\nfunc plant(_ m: inout MutSpan[P]) { m[0].s = Span.of(m[1].n) }", "cannot be stored"),
        ("a dead local behind an `inout Span`", "func plant(_ p: inout Span[Int]) { var gone = [7, 8]; var hold: [1]MutSpan[Span[Int]]? = [nil]; var hm = hold.mutSpan(); hm[0] = MutSpan.of(&p); var d = hold[0].take()!; d[0] = gone.span() }", "cannot be stored"),
        ("a store through `!`", "func plant(_ m: inout MutSpan[Span[Int]]) { var gone = [7, 8]; var p = m.slice(from: 0, to: 1); p![0] = gone.span() }", "cannot be stored"),
        ("an instantiated function as a value", "func k[X: Copyable](_ x: X) -> Span[X] { Span.of(x) }\nfunc f() { let h = k[Int] }", "cannot use `k`"),
        ("a change to what a loop views", "func f() -> Int { var a = [1, 2]; var t = 0; for x in a.span() { a[1] = 9; t += x }; t }", "views `a`"),
        ("a span of an element of a temporary array returned", "func g() -> [1][2]Int { [[1, 2]] }\nfunc f() -> Span[Int] { g()[0].span() }", "cannot"),
        ("a change under an `if let` of a view", "func f() -> Int { var a = [1]; var c = [2]; var o: Span[Int]? = a.span(); if let v = o { o = c.span(); return v[0] }; 0 }", "was changed while it was viewed"),
        ("a change under an `if let` of an abstract value", "func f[T: Mk](_ a: sink T) -> Int { var o: T? = a; if let v = o { o = nil; return v.at0() }; 0 }", "was changed while it was viewed"),
    ])
    func refused(_ name: String, _ program: String, _ said: String) {
        let found = errors(program)
        #expect(found.contains { $0.contains(said) }, "\(name): \(found)")
    }

    @Test("accepted", arguments: [
        ("a parameter handed back", "func f[T: Mk](_ x: sink T) -> T { x }\nfunc g[T: Mk](_ x: sink T) -> T? { f(x) }"),
        ("a view used where it is made", "func f[T: Mk](_ a: [4]Int) -> Int { let x = T.make(a); x.at0() }"),
        ("a local returned where the type holds no view", "protocol Own: Discardable, Escapable { static func make(_ a: [4]Int) -> Self }\nfunc f[T: Own]() -> T? { let a = [10, 2, 3, 4]; return T.make(a) }"),
        ("a store through a pattern of what may be there", "func f(_ a: inout [4]Int, _ o: inout Int?) { if inout x = o { x = a[0] } }"),
        ("a plain field beside an abstract one", "nonescaping struct W[T] { let s: Span[Int]; var val: T? }\nfunc g[T: Escapable & Discardable](_ v: sink T) -> Int {\n    var a = [1, 2]; let w = W(s: a.span(), val: v); let r = Span.of(w.val); a[0] = 9\n    if r[0] == nil { a[0] } else { a[1] } }"),
        ("a case with no view in it", "func ok[T](_ n: Int) -> Result[Int, T] { .ok(n) }"),
        ("a `deinit` on a type that holds no view", "struct D[T: Escapable & Discardable] { var it: T\n    deinit {} }"),
        ("a `Str` copied out of an `inout` binding", "func f(_ k: Str) -> Int { var q: [2]Str = [k, k]; var last: Str = k; for inout b in q { last = b }; let n = q[0].count; return last.count + n }"),
        ("views trimmed in place", "func trim(_ m: inout MutSpan[Span[UInt8]]) { for inout s in m { s = s.slice(from: 1, to: s.count)! } }"),
        ("a `Str` kept from an `if let`", "func f(_ k: Str) -> Int { var o: Str? = k; var last: Str = k; if let v = o { last = v }; o = nil; return last.count }"),
        ("an element written back through a view of its array", "func f(_ p: inout [1]Span[Int]) { let own = p[0]; var m = p.mutSpan(); m[0] = own }"),
        ("a span of a constant goes anywhere", "const K: [2]Int = [1, 2]\nfunc f() -> Span[Int] { K.span() }\nfunc g(_ p: inout Span[UInt8], _ c: Bool) { p = if c { b\"a\".span() } else { b\"b\".span() } }"),
    ])
    func accepted(_ name: String, _ program: String) {
        let found = errors(program)
        #expect(found.isEmpty, "\(name): \(found)")
    }
}
