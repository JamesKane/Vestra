import Foundation
import Testing
import VestraCore
import VestraDiagnostics
import VestraSyntax

private func parseSource(_ src: String) -> (SourceFileAST, DiagnosticEngine, SourceManager) {
    let sm = SourceManager()
    let id = sm.addFile(path: "test.vst", content: src)
    let diag = DiagnosticEngine()
    let ast = Parser.parse(file: sm.file(for: id), diagnostics: diag)
    return (ast, diag, sm)
}

@Test func lexNestedBlockCommentsAndSafetyTrivia() {
    let sm = SourceManager()
    let src = """
    module demo
    /* outer /* inner */ still comment */
    func f() {
        // Safety: proven valid
        with RawMemory {}
    }
    """
    let id = sm.addFile(path: "t.vst", content: src)
    let diag = DiagnosticEngine()
    var lexer = Lexer(file: sm.file(for: id), diagnostics: diag)
    let tokens = lexer.lexAll()

    #expect(!diag.hasErrors)
    let withTok = tokens.first { $0.kind == .kwWith }
    #expect(withTok != nil)
    #expect(withTok?.leadingSafetyComment == "Safety: proven valid")
}

@Test func parseArrayOptionalPrecedence() {
    let (ast, diag, sm) = parseSource("""
    module demo
    func f(_ a: [3]UInt8?, _ b: ([3]UInt8)?) {}
    """)
    #expect(!diag.hasErrors, "\(diag.renderAll(using: sm))")
    guard case .function(let fn) = ast.arena[ast.declarations[0]].kind else {
        Issue.record("expected function")
        return
    }
    // `[3]UInt8?` -> array of optional
    guard case .array(_, let elemA) = ast.arena[fn.params[0].type].kind,
          case .optional(_) = ast.arena[elemA].kind else {
        Issue.record("expected `[3]UInt8?` to parse as array of optional")
        return
    }
    // `([3]UInt8)?` -> optional of array
    guard case .optional(let innerB) = ast.arena[fn.params[1].type].kind,
          case .array(_, _) = ast.arena[innerB].kind else {
        Issue.record("expected `([3]UInt8)?` to parse as optional of array")
        return
    }
}

@Test func parseNewlineContinuationRules() {
    let (ast, diag, sm) = parseSource("""
    module demo
    func f(_ b: [8]UInt8) -> UInt32 {
        b[0].to[UInt32]()
            | (b[1].to[UInt32]() << 8)
            | (b[2].to[UInt32]() << 16)
    }
    """)
    #expect(!diag.hasErrors, "\(diag.renderAll(using: sm))")
    guard case .function(let fn) = ast.arena[ast.declarations[0]].kind else {
        Issue.record("expected function")
        return
    }
    #expect(fn.body?.statements.count == 1)
}

@Test func parseAllConformanceFilesBothVariants() throws {
    // Locate repository root relative to this test file:
    // .../Vestra2/compiler/Tests/VestraSyntaxTests/SyntaxTests.swift
    let testFileURL = URL(fileURLWithPath: #filePath)
    let repoRoot = testFileURL
        .deletingLastPathComponent() // VestraSyntaxTests
        .deletingLastPathComponent() // Tests
        .deletingLastPathComponent() // compiler
        .deletingLastPathComponent() // Vestra2
    let conformanceRoot = repoRoot.appendingPathComponent("conformance")

    let subdirs = ["model", "cases", "controls", "ways", "extra", "effects", "effects/lib"]
    var filesChecked = 0

    for sub in subdirs {
        let dir = conformanceRoot.appendingPathComponent(sub)
        let entries = try FileManager.default.contentsOfDirectory(
            at: dir,
            includingPropertiesForKeys: nil
        ).filter { $0.pathExtension == "vst" }.sorted { $0.lastPathComponent < $1.lastPathComponent }

        for url in entries {
            let raw = try String(contentsOf: url, encoding: .utf8)
            let lines = raw.split(omittingEmptySubsequences: false, whereSeparator: \.isNewline)

            // Test both `@ok` (drop `// @bad`) and `@bad` (drop `// @ok`) variants,
            // matching `conformance/run.py`.
            for (variantName, dropTag) in [("control", "// @bad"), ("bad", "// @ok")] {
                let filtered = lines
                    .filter { !$0.trimmingCharacters(in: .whitespaces).hasSuffix(dropTag) }
                    .joined(separator: "\n")
                let sm = SourceManager()
                let id = sm.addFile(path: "\(sub)/\(url.lastPathComponent)[\(variantName)]", content: filtered)
                let diag = DiagnosticEngine()
                _ = Parser.parse(file: sm.file(for: id), diagnostics: diag)
                #expect(
                    !diag.hasErrors,
                    "Syntax errors in \(sub)/\(url.lastPathComponent) [\(variantName)]:\n\(diag.renderAll(using: sm))"
                )
            }
            filesChecked += 1
        }
    }

    #expect(filesChecked >= 40)
}

@Test func lexRejectsMalformedNumbersAndEscapes() {
    let cases = [
        "module m\nconst a = 0x\n",
        "module m\nconst a = 0b2\n",
        "module m\nconst a = 0o8\n",
        "module m\nconst a = 1e+\n",
        "module m\nconst a = 123abc\n",
        "module m\nconst a = \"\\q\"\n",
        "module m\nconst a = \"\\x4\"\n",
        "module m\nconst a = \"\\u{}\"\n",
        "module m\nconst a = \"\\u{110000}\"\n",
        "module m\nconst a = b''\n",
        "module m\nconst a = b'ab'\n",
        "module m\nconst a = b\"\\u{1F600}\"\n",
    ]
    for src in cases {
        let (_, diag, _) = parseSource(src)
        #expect(diag.hasErrors, "expected lex error for:\n\(src)")
    }
}

@Test func lexAcceptsValidEscapesAndByteLiterals() {
    let (_, diag, sm) = parseSource("""
    module m
    const s = "hi\\n\\r\\t\\0\\\\\\\"\\'\\x41\\u{1F600}"
    const bs = b"ok\\x00\\n"
    const bc = b'\\x7F'
    const bc2 = b'A'
    """)
    #expect(!diag.hasErrors, "\(diag.renderAll(using: sm))")
}

@Test func parseAsmStatementStructuredGrammar() {
    let (ast, diag, sm) = parseSource("""
    module m
    func barrier(_ x: UInt64, _ outVal: inout UInt64) using Asm {
        asm(volatile: true, in: [r0: x], out: ["x1": &outVal], clobbers: ["memory"]) {
            "dmb sy"
            "mov %0, %1"
        }
    }
    """)
    #expect(!diag.hasErrors, "\(diag.renderAll(using: sm))")
    var printer = ASTPrinter(ast: ast)
    let dump = printer.printFile()
    #expect(dump.contains("(asm (volatile: true, in: [r0: x], out: [\"x1\": &outVal], clobbers: [\"memory\"]) \"dmb sy\" \"mov %0, %1\")"))
}

@Test func parseComplexBracketAndGenericTypeArgs() {
    let (ast, diag, sm) = parseSource("""
    module m
    func f(_ x: Box[(1 + 2)], _ y: Box[A.B + 1], _ z: Box[f(1)]) {
        let a = decode[[4]UInt8](x)
        let b = decode[UInt8?](x)
        let c = apply[() -> Unit](x)
        let d = map[some Copyable](x)
        let e = iter[Item = Int](x)
    }
    """)
    #expect(!diag.hasErrors, "\(diag.renderAll(using: sm))")
    var printer = ASTPrinter(ast: ast)
    let dump = printer.printFile()
    #expect(dump.contains("type:[4]UInt8"))
    #expect(dump.contains("type:UInt8?"))
    #expect(dump.contains("type:() -> Unit"))
    #expect(dump.contains("type:some Copyable"))
    #expect(dump.contains("Item = Int"))
}

@Test func parseClosureInsideCallRespectsNewlineSeparationRule1() {
    let (ast, diag, sm) = parseSource("""
    module m
    func f(_ b: Int) {
        run({
            let a = 1
            -b
        })
    }
    """)
    #expect(!diag.hasErrors, "\(diag.renderAll(using: sm))")
    var printer = ASTPrinter(ast: ast)
    let dump = printer.printFile()
    // `-b` must be a separate unary statement, NOT `1 - b`!
    #expect(dump.contains("(let a = 1) (expr (unary - b))"))
}

@Test func parseRejectsMissingSeparatorsAndInvalidDoAndModifiers() {
    let badCases = [
        "module m\nfunc f() { let a = 1 let b = 2 }\n",
        "module m\nfunc f() { do { let x = 1 } }\n",
        "module m\nlinear unique struct Bad { let x: Int }\n",
        "module m\nfunc f(_ a: Int, _ b: Int, _ c: Int) -> Bool { a < b < c }\n",
    ]
    for src in badCases {
        let (_, diag, _) = parseSource(src)
        #expect(diag.hasErrors, "expected syntax error for:\n\(src)")
    }
}

@Test func parseNonescapingFunctionParamStaysOnFunctionType() {
    let (ast, diag, sm) = parseSource("""
    module m
    func run(_ body: nonescaping [B](Int) -> Unit) {}
    """)
    #expect(!diag.hasErrors, "\(diag.renderAll(using: sm))")
    guard case .function(let fn) = ast.arena[ast.declarations[0]].kind,
          case .function(_, let isNonEsc, _, _, let brands, _, _, _) = ast.arena[fn.params[0].type].kind else {
        Issue.record("expected function parameter with nonescaping function type")
        return
    }
    #expect(isNonEsc == true)
    #expect(brands == ["B"])
}

@Test func parseCommaSeparatedEnumVariantsWithPayloadsAndRawValues() {
    let (ast, diag, sm) = parseSource("""
    module m
    enum E {
        case a(Int), b(x: UInt8), c
    }
    enum R: UInt8 {
        case x = 1, y = 2
    }
    """)
    #expect(!diag.hasErrors, "\(diag.renderAll(using: sm))")
    var printer = ASTPrinter(ast: ast)
    let dump = printer.printFile()
    #expect(dump.contains("(case a(Int))"))
    #expect(dump.contains("(case b(x: UInt8))"))
    #expect(dump.contains("(case x = 1)"))
    #expect(dump.contains("(case y = 2)"))
}

@Test func parseMalformedBodiesTerminateWithoutHanging() {
    // Regression test for infinite-loop recovery in protocol/extension/param/pattern loops.
    let malformed = [
        "module m\nprotocol P { 42 }\n",
        "module m\nextension T { 42 }\n",
        "module m\nfunc f(42) {}\n",
        "module m\nfunc f[42]() {}\n",
        "module m\nfunc f() { match x { case Foo(42 43): 1 } }\n",
    ]
    for src in malformed {
        let (_, diag, _) = parseSource(src)
        #expect(diag.hasErrors, "expected syntax error for malformed input:\n\(src)")
    }
}

@Test func parseEffectsSyntax() {
    let (ast, diag, sm) = parseSource("""
    module m
    typealias Cleanup = linear () using Suspend, inout Log -> Unit
    linear capability struct Token[using C: Readable, throws E] where C: Copyable { let id: Int }
    protocol P { using R
        throws E: Error }
    extension[T] Box[T]: P { using R = (inout Log, Clock)
        throws E = (IoError | Timeout) }
    func run[F: nonescaping [B](Int) using C throws(E) -> Unit, using C, throws E](
        _ body: sink F, h: @without(Suspend) @stack(max: 64) fn (Int) -> Unit)
        using C
        throws(E | Timeout) {
        defer { done() }
        var slot: Int
        let r: Result[Unit, IoError | Timeout] = with Clock = &clock { go() }
        f[using (inout Log), throws ()]({ using (Clock) x: inout Int, _ => x })
        for inout item in table { touch(item) }
        match inout state { case .idle: {}
            case IoError(let e): {} }
    }
    """)
    #expect(!diag.hasErrors, "\(diag.renderAll(using: sm))")
    #expect(ast.declarations.count == 5)
}

@Test func parseAddrIsContextual() {
    let (_, diag, sm) = parseSource("""
    module m
    func f(addr: UInt) { let a = addr + 1; let b = addr(table[2]); p.addr() }
    """)
    #expect(!diag.hasErrors, "\(diag.renderAll(using: sm))")
}

@Test func parseFollowsTheGrammarOfSection14() {
    let good = [
        "module m\nunique enum E { case a\ndeinit {} }\n",
        "module m\nfunc f(a: Int??) {}\n",
        "module m\nconst N: Int = 2\nfunc f(a: [N](Int, Int)) {}\n",
        "module m\nimport a\nforbid Extern\n@when(true) import b\n",
        "module m\n@extern(\"C\") func printf(_ f: Ptr[UInt8], ...) -> Int32\n",
    ]
    for src in good {
        let (_, diag, sm) = parseSource(src)
        #expect(!diag.hasErrors, "\(src)\(diag.renderAll(using: sm))")
    }
    let bad = [
        "module m\nfunc f(a: Int,) {}\n",
        "module m\nfunc f[]() {}\n",
        "module m\nfunc f() {} func g() {}\n",
        "module m\nfunc f() { var x = 1\n x\n = 5 }\n",
        "module m\npublic comptime { }\n",
        "module m\nprotocol P { func f() {} }\n",
        "module m\nnonescaping linear struct S {}\n",
        "module m\nfunc _() {}\n",
        "module m\nfunc f() -> () {}\n",
        "module m\nfunc f(n: Never) { match n {} }\n",
        "module m\nconst A: Int = 0X1F\n",
        "module m\nfunc f(x: Int, ...) {}\n",
    ]
    for src in bad {
        let (_, diag, _) = parseSource(src)
        #expect(diag.hasErrors, "expected syntax error for:\n\(src)")
    }
}
