import Testing
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
import VestraVIL

/// A habit from another language is reported once, with what Vestra writes, and
/// what the message tells the reader to write is accepted.
@Suite("Spellings from other languages")
struct ForeignSpellingTests {
    struct Habit: CustomTestStringConvertible, Sendable {
        let foreign: String
        let says: String
        let vestra: String?
        var testDescription: String { foreign }

        init(_ foreign: String, _ says: String, _ vestra: String?) {
            self.foreign = foreign
            self.says = says
            self.vestra = vestra
        }
    }

    private func errors(_ source: String) -> [String] {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let fileID = sources.addFile(path: "test.vst", content: "module m\n" + source + "\n")
        let ast = Parser.parse(file: sources.file(for: fileID), diagnostics: diagnostics)
        if !diagnostics.hasErrors {
            let typed = checkProgram(libFiles: [], sourceFiles: [ast], diagnostics: diagnostics)
            if !diagnostics.hasErrors { _ = ComptimeEvaluator(program: typed, diagnostics: diagnostics).runAll() }
            if !diagnostics.hasErrors {
                let functions = VILBuilder(program: typed, diagnostics: diagnostics).buildAll()
                VILVerifier(program: typed, diagnostics: diagnostics).verifyAll(functions)
            }
        }
        return diagnostics.diagnostics.filter { $0.severity == .error }.map(\.message)
    }

    static let habits: [Habit] = [
        Habit("func f(_ x: inout Int) { x &+= 1 }", "write `x = x &+ y`", "func f(_ x: inout Int) { x = x &+ 1 }"),
        Habit("func f(_ x: inout Int) { x &-= 1 }", "write `x = x &- y`", "func f(_ x: inout Int) { x = x &- 1 }"),
        Habit("func f(_ o: Int?) { if var x = o { x += 1 } }", "then `var y = x`", "func f(_ o: Int?) { if let x = o { var y = x; y += 1 } }"),
        Habit("func f(_ o: Int?) { while var x = o { x += 1 } }", "then `var y = x`", "func f() {}"),
        Habit("enum E { case a }\nfunc f(_ e: E) { if case .a = e {} }", "write `match v", "enum E { case a }\nfunc f(_ e: E) { match e { case .a: () } }"),
        Habit("func f() { let n = some + 1 }", "`some` is a keyword", "func f() { let other = 1; let n = other + 1 }"),
        Habit("fn f(x: Int) -> Int { x }", "write `func`", "func f(x: Int) -> Int { x }"),
        Habit("def f() {}", "write `func`", "func f() {}"),
        Habit("pub func f() {}", "write `public`", "public func f() {}"),
        Habit("struct S {\n    pub func f() {}\n}", "write `public`", "struct S {\n    public func f() {}\n}"),
        Habit("use std::io\nfunc f() {}", "write `import a.b`", nil),
        Habit("trait T { func a() }", "write `protocol`", "protocol T { func a() }"),
        Habit("class S { let x: Int }", "write `struct`", "struct S { let x: Int }"),
        Habit("struct S {}\nimpl S { func a() {} }", "write `extension Type`", "struct S {}\nextension S { func a() {} }"),
        Habit("protocol P { func a() }\nstruct S {}\nimpl P for S { func a() {} }", "write `extension Type`",
              "protocol P { func a() }\nstruct S {}\nextension S: P { func a() {} }"),
        Habit("struct S {\n    func a(&self) {}\n}", "without declaring it", "struct S {\n    func a() {}\n}"),
        Habit("struct S {\n    var n: Int\n    mutating func a() { self.n = 1 }\n}", "write `inout func`",
              "struct S {\n    var n: Int\n    inout func a() { self.n = 1 }\n}"),
        Habit("unsafe func f() {}", "what it needs", "func f() using RawMemory {}"),
        Habit("func f() { unsafe { } }", "write `with RawMemory", "func f() {\n    // Safety: none.\n    with RawMemory {}\n}"),
        Habit("func f() { let mut x = 1; x = 2 }", "write `var`", "func f() { var x = 1; x = 2 }"),
        Habit("func g(_ x: inout Int) {}\nfunc f() { var x = 1; g(&mut x) }", "write `&x`",
              "func g(_ x: inout Int) {}\nfunc f() { var x = 1; g(&x) }"),
        Habit("func g(_ x: &mut Int) {}", "write `inout T`", "func g(_ x: inout Int) {}"),
        Habit("func g(_ x: &Int) {}", "write `T`", "func g(_ x: Int) {}"),
        Habit("struct S { let x: &Int }", "a type has no `&`", "struct S { let x: Int }"),
        Habit("struct S { static func new() -> S { S() } }\nfunc f() { let s = S::new() }", "write `.`",
              "struct S { static func new() -> S { S() } }\nfunc f() { let s = S.new() }"),
        Habit("func f() { var i = 0; i++ }", "write `x += 1`", "func f() { var i = 0; i += 1 }"),
        Habit("func f() { var i = 0\n i--\n }", "write `x -= 1`", "func f() { var i = 0\n i -= 1\n }"),
        Habit("func f(_ a: Bool) -> Int { a ? 1 : 2 }", "if c { a } else { b }", "func f(_ a: Bool) -> Int { if a { 1 } else { 2 } }"),
        Habit("func f(_ a: Int) -> Int { let v = a > 0 ? a : 0\n v }", "if c { a } else { b }",
              "func f(_ a: Int) -> Int { let v = if a > 0 { a } else { 0 }\n v }"),
        Habit("func f() { for (var i = 0; i < 3; i++) {} }", "for i in 0..<n", "func f() { for i in 0..<3 {} }"),
        Habit("enum E { case a; case b }\nfunc f(_ e: E) {\n    match e {\n        .a => {}\n        _ => {}\n    }\n}", "case .name: body",
              "enum E { case a; case b }\nfunc f(_ e: E) {\n    match e {\n        case .a: {}\n        default: {}\n    }\n}"),
        Habit("enum E { case a }\nfunc f(_ e: E) {\n    match e {\n        case .a => {}\n    }\n}", "ends with `:`",
              "enum E { case a }\nfunc f(_ e: E) {\n    match e {\n        case .a: {}\n    }\n}"),
        Habit("enum E { case a; case b; case c }\nfunc f(_ e: E) {\n    match e {\n        case .a, .b, .c: {}\n    }\n}", "separated by `|`",
              "enum E { case a; case b; case c }\nfunc f(_ e: E) {\n    match e {\n        case .a | .b | .c: {}\n    }\n}"),
        Habit("enum E { case a; case b; case c }\nfunc f(_ e: E) {\n    var n = 0\n    match e {\n        case .a: n = 1\n            if n > 0 { n = 2 }\n            n += 1\n        case .b: n = 3\n        case .c: n = 4\n    }\n}", "takes braces",
              "enum E { case a; case b; case c }\nfunc f(_ e: E) {\n    var n = 0\n    match e {\n        case .a: {\n            n = 1\n            if n > 0 { n = 2 }\n            n += 1\n        }\n        case .b: n = 3\n        case .c: n = 4\n    }\n}"),
        Habit("func f(_ x: Int?) -> Int {\n    guard let v = x else { return 0 }\n    v\n}", "no `guard`",
              "func f(_ x: Int?) -> Int {\n    if let v = x { return v } else { return 0 }\n}"),
        Habit("func f(_ x: Int) -> Int {\n    guard x > 0 else { return 0 }\n    x\n}", "no `guard`",
              "func f(_ x: Int) -> Int {\n    if !(x > 0) { return 0 }\n    x\n}"),
        Habit("func f() -> Int? { return .some(1) }", "takes the value itself", "func f() -> Int? { return 1 }"),
        Habit("func f(_ x: Int?) -> Int {\n    match x {\n        case .some(let v): return v\n        case nil: return 0\n    }\n}", "`let v?` and `nil`",
              "func f(_ x: Int?) -> Int {\n    match x {\n        case let v?: return v\n        case nil: return 0\n    }\n}"),
        Habit("func f(_ x: i32) {}", "write `Int32`", "func f(_ x: Int32) {}"),
        Habit("func f(_ x: u8) {}", "write `UInt8`", "func f(_ x: UInt8) {}"),
        Habit("func f(_ x: usize) {}", "write `UInt`", "func f(_ x: UInt) {}"),
        Habit("func f(_ x: f64) {}", "write `Float64`", "func f(_ x: Float64) {}"),
        Habit("func f(_ x: bool) {}", "write `Bool`", "func f(_ x: Bool) {}"),
        Habit("func f(_ x: String) {}", "`StrConst`", "func f(_ x: Str) {}"),
        Habit("func f(_ x: Int) -> UInt32 { x as UInt32 }", "x.to[UInt32]()", "func f(_ x: Int) -> UInt32 { x.to[UInt32]() }"),
        Habit("func f() { let x = 0xFFFF_FFFF as UInt32 }", "its type where it is bound", "func f() { let x: UInt32 = 0xFFFF_FFFF }"),
        Habit("func f() -> Int? { None }", "write `nil`", "func f() -> Int? { nil }"),
        Habit("func f() -> Int? { null }", "write `nil`", "func f() -> Int? { nil }"),
        Habit("func f() -> Int? { Some(1) }", "takes the value itself", "func f() -> Int? { 1 }"),
        Habit("func f() { println(\"hi\") }", "putchar",
              "@extern(\"C\") func putchar(_ c: Int32) -> Int32\nfunc f() {\n    // Safety: writes one byte.\n    with Extern { _ = putchar(104) }\n}"),
    ]

    @Test("reported once, and the replacement is accepted", arguments: habits)
    func habit(_ habit: Habit) {
        let found = errors(habit.foreign)
        #expect(found.count == 1, "\(found)")
        #expect(found.first?.contains(habit.says) == true, "\(found)")
        if let vestra = habit.vestra {
            let remaining = errors(vestra)
            #expect(remaining.isEmpty, "\(remaining)")
        }
    }

    @Test("Two habits on one line are each named")
    func twoHabits() {
        #expect(errors("pub fn f() {}").count == 2)
    }

    @Test("Vestra that looks like a habit is left alone", arguments: [
        "func f() { let mut = 1; _ = mut }",
        "func f(mut x: Int) -> Int { x }",
        "func f(_ fn: Int) -> Int { fn }",
        "func f(_ class: Int, _ use: Int, _ unsafe: Int) -> Int { class + use + unsafe }",
        "func f(_ pub: Int) -> Int { pub }",
        "func f(_ a: Int) -> Int { a - -1 }",
        "func f(_ a: Int) -> Int { a + +1 }",
        "func f(_ g: fn(Int) -> Int) -> Int { g(1) }",
        "func f(_ guard: Int) -> Int { guard }",
        "func f(_ guard: Bool) -> Int { if guard { 1 } else { 2 } }",
    ])
    func notAHabit(_ source: String) {
        let found = errors(source)
        #expect(!found.contains { $0.contains("Vestra has no") }, "\(found)")
    }
}

@Suite("One-line diagnostics")
struct ShortFormatTests {
    @Test("A diagnostic and its notes are one line, led by their place")
    func oneLine() {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        diagnostics.format = .short
        let file = sources.addFile(path: "src/a.vst", content: "one\ntwo\nthree\n")
        let elsewhere = sources.addFile(path: "src/b.vst", content: "four\n")
        diagnostics.error(
            .typeMismatch, "first\nsecond", at: SourceSpan(fileID: file, start: 4, end: 7),
            labels: [DiagnosticLabel(span: SourceSpan(fileID: file, start: 8, end: 9), message: "here"),
                     DiagnosticLabel(span: SourceSpan(fileID: elsewhere, start: 0, end: 1), message: "there")])
        #expect(diagnostics.renderAll(using: sources)
            == "src/a.vst:2:1: error[type-mismatch]: first second | note 3:1: here | note src/b.vst:1:1: there")
    }
}
