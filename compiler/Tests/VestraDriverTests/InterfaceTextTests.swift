import Foundation
import Testing
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
@testable import VestraDriver

/// The interface of a package as text (§13.1): what is in it, what its hash is
/// over, and that a user is checked with it and nothing else.
@Suite("Interface text")
struct InterfaceTextTests {
    static let library = """
    module l

    /// Said of it.
    public struct Box[T] { let held: T; public func get() -> Int { helper(LIMIT) } }
    public struct Plain { let n: Int; var spare: Int
        public func double() -> Int { opaque(self.n) }
        func own() -> Int { 1 }
        deinit { count(2) } }
    struct Unseen { let n: Int }
    func helper(_ n: Int) -> Int { n + 1 }
    func opaque(_ n: Int) -> Int { deeper(n) }
    // Safety: this is said of a function that is not there.
    func quiet() -> Int {
        // Safety: and this within it.
        7
    }
    func deeper(_ n: Int) -> Int { n * 2 }
    func count(_ n: Int) { _ = TOTAL.fetchAdd(n) }
    const LIMIT: Int = twice(4)
    const UNUSED: Int = 9
    comptime func twice(_ n: Int) -> Int { n * 2 }
    static TOTAL: Atomic[Int] = Atomic(0)
    public static SEEN: Atomic[Int] = Atomic(5)
    public protocol Shape { func area() -> Int }
    extension Shape { public func name() -> Int { 3 } }
    extension Plain: Shape { func area() -> Int { deeper(self.n) } }
    extension Unseen: Shape { func area() -> Int { 0 } }
    protocol Inner { func depth() -> Int }
    protocol Deep { func ends() -> Int }
    extension Side: Inner, Deep { public func depth() -> Int { 3 }; func ends() -> Int { 4 } }
    public func make(_ n: Int) -> Plain { Plain(n: n, spare: 0) }
    public func generic[T](_ value: sink T) -> T { value }
    public enum Side { case left; case right; public func flip() -> Side { .left } }
    """

    private func check(_ text: String, interface: Bool, user: String? = nil) -> (program: TypedProgram, sources: SourceManager, ast: SourceFileAST, errors: [String]) {
        let sources = SourceManager(), found = DiagnosticEngine()
        let file = sources.addFile(path: "l/l.vst", content: text)
        let ast = Parser.parse(file: sources.file(for: file), diagnostics: found, interface: interface)
        var own: [SourceFileAST] = []
        if let user { own.append(Parser.parse(file: sources.file(for: sources.addFile(path: "u.vst", content: user)), diagnostics: found)) }
        let program = checkProgram(
            libFiles: user == nil ? [] : [ast], sourceFiles: user == nil ? [ast] : own, diagnostics: found, target: .host, build: BuildInputs())
        found.flushDeferred()
        return (program, sources, ast, found.diagnostics.filter { $0.severity == .error }.map(\.message))
    }

    private func interface(_ text: String) -> InterfaceText {
        let (program, sources, ast, errors) = check(text, interface: false)
        #expect(errors == [])
        return InterfaceText(of: [(ast, "l/l.vst")], in: program, sources: sources, diagnostics: DiagnosticEngine())
    }

    private func hash(_ text: String) -> String { SHA256.hash(interface(text).digested) }

    @Test func digest() {
        #expect(SHA256.hash([]) == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
        #expect(SHA256.hash(Array("abc".utf8)) == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
        #expect(SHA256.hash([UInt8](repeating: 97, count: 1000)) == "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3")
    }

    @Test("It has what a user needs, on the line where it was, and nothing else")
    func content() {
        let made = interface(Self.library).files[0].text
        if ProcessInfo.processInfo.environment["SHOW_INTERFACE"] != nil { print(made) }
        for there in ["helper(LIMIT)", "func helper(_ n: Int) -> Int", "const LIMIT: Int = twice(4)", "{ n * 2 }", "let held: T", "var spare: Int",
                      "func double() -> Int", "func name() -> Int { 3 }", "extension Plain: Shape", "extension Side {", "func depth() -> Int ...", "static SEEN: Atomic[Int]", "func flip() -> Side"] {
            #expect(made.contains(there), "\(there) is missing")
        }
        for gone in ["Unseen", "UNUSED", "deeper", "opaque", "TOTAL", "Atomic(5)", "n + 1", "own()", "count(", "Plain(n:", ".left }", "Said", "quiet", "within it", "Inner", "Deep", "ends"] {
            #expect(!made.contains(gone), "\(gone) is there")
        }
        let before = Self.library.split(separator: "\n", omittingEmptySubsequences: false).firstIndex { $0.contains("func helper") }
        let after = made.split(separator: "\n", omittingEmptySubsequences: false).firstIndex { $0.contains("func helper") }
        #expect(before == after)
    }

    @Test("What is compiled once does not change the hash", arguments: [
        ("n * 2 }\nfunc count", "n * 3 }\nfunc count"), ("{ opaque(self.n) }", "{\n  let a = 1\n  opaque(self.n + a) }"),
        ("Said of it", "Said otherwise"), ("UNUSED: Int = 9", "UNUSED: Int = 8"), ("Atomic(5)", "Atomic(6)"),
        ("struct Unseen { let n: Int }", "struct Unseen { let m: Int }"), ("deinit { count(2) }", "deinit { count(3) }"),
        ("func own() -> Int { 1 }", ""), ("n + 1 }", "n + 2 }"),
    ])
    func sameHash(_ old: String, _ new: String) {
        let edited = Self.library.replacingOccurrences(of: old, with: new)
        #expect(edited != Self.library)
        #expect(hash(edited) == hash(Self.library))
    }

    @Test("Whatever a user is compiled against changes the hash", arguments: [
        ("var spare: Int", "var spare: Int32"), ("let n: Int; var spare", "public let n: Int; var spare"),
        ("helper(LIMIT)", "helper(LIMIT + 1)"), ("twice(4)", "twice(5)"), ("Int { n * 2 }\nstatic", "Int { n * 3 }\nstatic"),
        ("{ 3 }", "{ 4 }"), ("case left; case right", "case right; case left"), ("make(_ n: Int) -> Plain { Plain(n: n,", "make(_ m: Int) -> Plain { Plain(n: m,"),
        ("public func generic", "public func added() {}\npublic func generic"), ("deinit { count(2) } }", "}"),
        ("public func flip()", "@nopanic public func flip()"),
    ])
    func otherHash(_ old: String, _ new: String) {
        let edited = Self.library.replacingOccurrences(of: old, with: new)
        #expect(edited != Self.library)
        #expect(hash(edited) != hash(Self.library))
    }

    @Test("A user is checked with the interface alone, and finds what it may not name")
    func user() {
        let text = interface(Self.library).files[0].text
        let user = """
        module u
        import l
        func main() -> Int32 {
            let p = l.make(2)
            let b = l.generic(p.double() + l.Side.left.flip().same())
            _ = l.SEEN.load()
            if b > 0 { 0 } else { 1 }
        }
        extension l.Side { func same() -> Int { 1 } }
        """
        #expect(check(text, interface: true, user: user).errors == [])
        let hidden = check(text, interface: true, user: "module u\nimport l\nfunc main() { _ = l.helper(1) }\n").errors
        #expect(!hidden.isEmpty)
        let gone = check(text, interface: true, user: "module u\nimport l\nfunc main() { l.Unseen(n: 1) }\n").errors
        #expect(!gone.isEmpty)
    }

    @Test("What a conformance uses is there, and what is left out is named")
    func witnesses() {
        let made = interface("""
        module l
        public protocol Count { func count() -> Int }
        public struct Foo { public let n: Int
            func count() -> Int { 900 }
            func other() -> Int { 1 } }
        extension Foo: Count {}
        protocol Walk { func steps() -> Int }
        extension Foo: Walk { func steps() -> Int { 4 } }
        @inline(.always) public func walk(_ f: Foo) -> Int { f.steps() }
        """)
        #expect(made.files[0].text.contains("func count() -> Int ..."))
        #expect(made.files[0].text.contains("extension Foo: Walk"))
        #expect(made.hidden == ["l.Foo other"])
    }

    @Test("A comment about safety does not take in what follows it")
    func comments() {
        let made = interface("""
        module l
        func gone() -> Int { 1 }
        /* of old
           // Safety: read where they lie. */ @repr(packed(1))
        public struct Wire { public let tag: UInt8; public let value: UInt64 }
        """)
        #expect(made.files[0].text.split(separator: "\n").contains { $0.trimmingCharacters(in: .whitespaces) == "@repr(packed(1))" })
    }
}
