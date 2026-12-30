import Foundation
import Testing
import VestraCore
import VestraDiagnostics
import VestraFormat
import VestraSyntax

private func expectFormatted(
    _ input: String,
    equals expected: String,
    options: FormatOptions = FormatOptions(),
    sourceLocation: SourceLocation = #_sourceLocation
) {
    switch VestraFormatter.format(input, options: options) {
    case .syntaxError(let diags):
        Issue.record("Unexpected syntax error: \(diags.map(\.message))", sourceLocation: sourceLocation)
    case .formatted(let actual):
        #expect(actual == expected, sourceLocation: sourceLocation)
        // Verify idempotence on every test case.
        if case .formatted(let second) = VestraFormatter.format(actual, options: options) {
            #expect(second == actual, "Formatter is not idempotent", sourceLocation: sourceLocation)
        } else {
            Issue.record("Formatted output failed to re-parse", sourceLocation: sourceLocation)
        }
    }
}

private func astDump(_ source: String) -> String? {
    let file = SourceFile(id: FileID(0), path: "<test>", content: source)
    let diags = DiagnosticEngine()
    let ast = Parser.parse(file: file, diagnostics: diags)
    guard !diags.hasErrors else { return nil }
    var printer = ASTPrinter(ast: ast)
    return printer.printFile()
}

@Test func formatsBasicIndentationAndSpacing() {
    let input = """
    module   app.math


    func   clamp(_ value:Int,min lo:Int,max hi:Int)->Int{
    if value<lo{
    lo
    }else if value>hi{
    hi
    }else{
    value
    }
    }
    """

    let expected = """
    module app.math

    func clamp(_ value: Int, min lo: Int, max hi: Int) -> Int {
        if value < lo {
            lo
        } else if value > hi {
            hi
        } else {
            value
        }
    }

    """

    expectFormatted(input, equals: expected)
}

@Test func preservesCommentsAndSafetyAnnotations() {
    let input = """
    // Leading header comment
    module demo

    // Safety: standard C putchar
    @extern("C")   func putchar(_ c:Int32)->Int32

    func put(_ c:Int){
    // Safety: putchar only writes one byte.
    with Extern{
    _ = putchar(c.to[Int32]()) // inline note
    }
    /* outer /* nested */ comment */
    }
    """

    let expected = """
    // Leading header comment
    module demo

    // Safety: standard C putchar
    @extern("C") func putchar(_ c: Int32) -> Int32

    func put(_ c: Int) {
        // Safety: putchar only writes one byte.
        with Extern {
            _ = putchar(c.to[Int32]()) // inline note
        }
        /* outer /* nested */ comment */
    }

    """

    expectFormatted(input, equals: expected)
}

@Test func formatsUnaryBinaryPostfixAndRanges() {
    let input = """
    module ops

    func test(_ p:inout Int, _ opt:Int?, _ nested:Int??)->Int{
    let a = -1
    let b = 0-a
    let c = !true
    let d = ~0
    let e = opt!+1
    let f = opt ?? 0
    for i in 0 ..< 10{
    _ = i
    }
    for j in 1 .. 5{
    _ = j
    }
    bump(& p)
    let arr:[4]UInt8 = [0;4]
    let x:Int?? = nested
    _ = (b, c, d, e, f, arr, x)
    0
    }
    func bump(_ p:inout Int){}
    """

    let expected = """
    module ops

    func test(_ p: inout Int, _ opt: Int?, _ nested: Int??) -> Int {
        let a = -1
        let b = 0 - a
        let c = !true
        let d = ~0
        let e = opt! + 1
        let f = opt ?? 0
        for i in 0..<10 {
            _ = i
        }
        for j in 1..5 {
            _ = j
        }
        bump(&p)
        let arr: [4]UInt8 = [0; 4]
        let x: Int?? = nested
        _ = (b, c, d, e, f, arr, x)
        0
    }
    func bump(_ p: inout Int) {}

    """

    expectFormatted(input, equals: expected)
}

@Test func formatsMatchCasesAndMultilineBodies() {
    let input = """
    module m

    enum Shape{
    case dot
    case square(Int)
    case rect(Int,Int)
    }

    func area(_ s:Shape)->Int{
    match s{
    // zero area
    case .dot:
    0
    case .square(let side) where side>100:
    return clamp(
    side,
    100
    )
    case .rect(let w,let h):{
    w*h
    }
    default:
    0
    }
    }
    """

    let expected = """
    module m

    enum Shape {
        case dot
        case square(Int)
        case rect(Int, Int)
    }

    func area(_ s: Shape) -> Int {
        match s {
            // zero area
            case .dot:
                0
            case .square(let side) where side > 100:
                return clamp(
                    side,
                    100
                )
            case .rect(let w, let h): {
                w * h
            }
            default:
                0
        }
    }

    """

    expectFormatted(input, equals: expected)
}

@Test func formatsNestedCallAndClosureDelimitersWithoutDoubleIndent() {
    let input = """
    module closures

    func demo(){
    runLater({
    work()
    })
    outer(
    inner({
    step1()
    step2()
    }),
    secondArg
    )
    }
    """

    let expected = """
    module closures

    func demo() {
        runLater({
            work()
        })
        outer(
            inner({
                step1()
                step2()
            }),
            secondArg
        )
    }

    """

    expectFormatted(input, equals: expected)
}

@Test func formatsVestraSpecificConstructs() {
    let input = """
    module special

    @extern("C") func snprintf(_ buf:MutPtr[UInt8],_ size:UInt,_ fmt:Ptr[UInt8],...)->Int32

    @inline(.always)
    public func f[T:Sendable&Escapable](_ a:read (Int,Int),_ b:read [4]UInt8,_ cb:nonescaping (T) using Log throws(Err)->Unit)
    using inout Log
    throws(Err|Other)
    where T:Eq {
    let x = try? mayFail()
    let y = try! mayFail()
    _ = (a, b, cb, x, y)
    }

    extension[T] Box[T]:Eq where T:Eq{
    func same()->Bool{true}
    }
    derive(Eq,Ord) for Point
    """

    let expected = """
    module special

    @extern("C") func snprintf(_ buf: MutPtr[UInt8], _ size: UInt, _ fmt: Ptr[UInt8], ...) -> Int32

    @inline(.always)
    public func f[T: Sendable & Escapable](_ a: read (Int, Int), _ b: read [4]UInt8, _ cb: nonescaping (T) using Log throws(Err) -> Unit)
        using inout Log
        throws(Err | Other)
        where T: Eq {
        let x = try? mayFail()
        let y = try! mayFail()
        _ = (a, b, cb, x, y)
    }

    extension[T] Box[T]: Eq where T: Eq {
        func same() -> Bool { true }
    }
    derive(Eq, Ord) for Point

    """

    expectFormatted(input, equals: expected)
}

@Test func formatsMethodChainsAndContinuationLines() {
    let input = """
    module chains

    func calc(_ b:[8]UInt8)->UInt32{
    let x = b[0].to[UInt32]()
    | (b[1].to[UInt32]() << 8)
    | (b[2].to[UInt32]() << 16)
    let y = items
    .filter({v=>v>0})
    .map({v=>v*2})
    _ = y
    x
    }
    """

    let expected = """
    module chains

    func calc(_ b: [8]UInt8) -> UInt32 {
        let x = b[0].to[UInt32]()
            | (b[1].to[UInt32]() << 8)
            | (b[2].to[UInt32]() << 16)
        let y = items
            .filter({ v => v > 0 })
            .map({ v => v * 2 })
        _ = y
        x
    }

    """

    expectFormatted(input, equals: expected)
}

@Test func indentsAClosureBodyOnceAfterItsArrow() {
    let source = """
    module bodies

    func f() {
        let n = apply({ a =>
            let x = a
            x + a
        })
    }

    """

    expectFormatted(source, equals: source)
}

@Test func formatsWithCustomTabAndIndentOptions() {
    let input = "module m\nfunc f(){\nlet x=1\n}\n"
    expectFormatted(
        input,
        equals: "module m\nfunc f() {\n  let x = 1\n}\n",
        options: FormatOptions(indentWidth: 2, useTabs: false)
    )
    expectFormatted(
        input,
        equals: "module m\nfunc f() {\n\tlet x = 1\n}\n",
        options: FormatOptions(indentWidth: 4, useTabs: true)
    )
}

@Test func refusesToFormatInvalidSyntax() {
    let broken = "module m\nfunc f( {\n"
    switch VestraFormatter.format(broken) {
    case .syntaxError(let diags):
        #expect(!diags.isEmpty)
    case .formatted:
        Issue.record("Expected syntaxError for broken input")
    }
}

@Test func preservesTrailingCommentAtEOF() {
    expectFormatted(
        "module m\nfunc f() {} // trailing",
        equals: "module m\nfunc f() {} // trailing\n"
    )
    expectFormatted(
        "module m\nfunc f() {}\n// trailing comment at eof",
        equals: "module m\nfunc f() {}\n// trailing comment at eof\n"
    )
}

@Test func formatsRangeOnlyTouchingSelectedLines() {
    let input = """
    module m
    func   unformattedFirst(){
    let a=1
    }
    func   targetFunc(){
    let b=2+3
    }
    """

    let edit = VestraFormatter.formatRange(input, startLine: 4, endLine: 6)
    #expect(edit != nil)
    #expect(edit?.startLine == 4)
    #expect(edit?.endLine == 6)
    #expect(edit?.newText == "func targetFunc() {\n    let b = 2 + 3\n}")
}

@Test func formatsEntireRepositoryCorpusPreservingASTAndIdempotence() throws {
    // Locate repository root relative to:
    // .../Vestra2/compiler/Tests/VestraFormatTests/FormatTests.swift
    let testFileURL = URL(fileURLWithPath: #filePath)
    let repoRoot = testFileURL
        .deletingLastPathComponent() // VestraFormatTests
        .deletingLastPathComponent() // Tests
        .deletingLastPathComponent() // compiler
        .deletingLastPathComponent() // Vestra2

    let dirs = [
        repoRoot.appendingPathComponent("compiler/RunTests"),
        repoRoot.appendingPathComponent("conformance"),
    ]

    var vstFiles: [URL] = []
    let fm = FileManager.default
    for dir in dirs {
        guard let enumerator = fm.enumerator(at: dir, includingPropertiesForKeys: nil) else { continue }
        for case let url as URL in enumerator where url.pathExtension == "vst" {
            vstFiles.append(url)
        }
    }
    vstFiles.sort { $0.path < $1.path }
    #expect(vstFiles.count > 100, "Expected to discover repository .vst corpus")

    var checkedCount = 0
    for url in vstFiles {
        let source = try String(contentsOf: url, encoding: .utf8)
        guard let origAST = astDump(source) else {
            // Skip negative syntax test files that intentionally do not parse.
            continue
        }
        checkedCount += 1

        let formatted: String
        switch VestraFormatter.format(source, path: url.path) {
        case .syntaxError(let diags):
            Issue.record("Formatter reported syntax error on valid file \(url.path): \(diags.map(\.message))")
            continue
        case .formatted(let out):
            formatted = out
        }

        // 1. Formatted source must parse cleanly and produce the exact same AST.
        guard let newAST = astDump(formatted) else {
            Issue.record("Formatted output failed to parse for \(url.path)")
            continue
        }
        #expect(newAST == origAST, "AST changed after formatting \(url.path)")

        // 2. Formatting must be idempotent.
        switch VestraFormatter.format(formatted, path: url.path) {
        case .syntaxError:
            Issue.record("Second format pass failed for \(url.path)")
        case .formatted(let second):
            #expect(second == formatted, "Formatter is not idempotent on \(url.path)")
        }
    }
    #expect(checkedCount > 100, "Expected >100 valid .vst files checked, got \(checkedCount)")
}
