import Testing
import VestraCore
import VestraDiagnostics

@Test func sourceManagerLineAndColumnLookup() {
    let sm = SourceManager()
    let id = sm.addFile(path: "driver.vst", content: "module demo\nlet x = 42\nreturn x\n")
    let file = sm.file(for: id)

    #expect(file.lineColumn(for: 0) == LineColumn(line: 1, column: 1))
    #expect(file.lineColumn(for: 12) == LineColumn(line: 2, column: 1))
    #expect(file.lineColumn(for: 16) == LineColumn(line: 2, column: 5))
    #expect(file.lineText(line: 2) == "let x = 42")
}

@Test func stringInternerDeduplicates() {
    let interner = StringInterner()
    let a = interner.intern("Lease")
    let b = interner.intern("Loan")
    let a2 = interner.intern("Lease")

    #expect(a == a2)
    #expect(a != b)
    #expect(interner.resolve(a) == "Lease")
    #expect(interner.resolve(b) == "Loan")
    #expect(interner.count == 2)
}

@Test func diagnosticRendersConformanceTag() {
    let sm = SourceManager()
    let id = sm.addFile(path: "driver.vst", content: "func f() {\n    give(g)\n}\n")
    let engine = DiagnosticEngine()
    let span = SourceSpan(fileID: id, start: 20, end: 21)
    engine.error(.useAfterMove, "use of moved value `g`", at: span)

    let rendered = engine.renderAll(using: sm)
    #expect(rendered.contains("[use-after-move]"))
    #expect(rendered.contains("driver.vst:2:10"))
    #expect(rendered.contains("give(g)"))
}

@Test func diagnosticClampsMultilineCaretsToFirstLine() {
    let sm = SourceManager()
    let src = "func f() {\n    let x = 1\n    let y = 2\n}\n"
    let id = sm.addFile(path: "multi.vst", content: src)
    let engine = DiagnosticEngine()
    // Span crosses lines 2 and 3 (24 bytes starting at "let x = 1")
    let span = SourceSpan(fileID: id, start: 15, end: 39)
    engine.error(.viewEscapes, "view escapes scope", at: span)

    let rendered = engine.renderAll(using: sm)
    #expect(rendered.contains("[view-escapes]"))
    // "let x = 1" is 9 characters, so carets must be clamped to 9, not 24.
    #expect(rendered.contains("    ^^^^^^^^^"))
    #expect(!rendered.contains("^^^^^^^^^^"))
}
