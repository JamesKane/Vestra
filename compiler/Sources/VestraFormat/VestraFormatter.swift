import VestraCore
import VestraDiagnostics
import VestraSyntax

/// Conservative, comment-preserving source formatter for Vestra (`.vst`).
///
/// The formatter preserves every comment, string/numeric literal, and intentional
/// single-line vs. multi-line structure while normalizing:
/// - indentation (4 spaces by default, configurable via `FormatOptions`)
/// - horizontal spacing around operators, delimiters, keywords, and comments
/// - line endings (`\n`), trailing whitespace, and consecutive blank lines (max 1)
public enum VestraFormatter {

    /// Formats a complete Vestra source string.
    ///
    /// Returns `.syntaxError` without modifying the input if lexing or parsing reports errors.
    public static func format(
        _ source: String,
        path: String = "<input>",
        options: FormatOptions = FormatOptions()
    ) -> FormatResult {
        if source.allSatisfy({ $0 == " " || $0 == "\t" || $0 == "\r" || $0 == "\n" }) {
            return .formatted("")
        }

        let file = SourceFile(id: FileID(0), path: path, content: source)
        let diagnostics = DiagnosticEngine()

        var lexer = Lexer(file: file, diagnostics: diagnostics)
        let tokens = lexer.lexAll()
        if diagnostics.hasErrors {
            return .syntaxError(diagnostics.diagnostics)
        }

        var parser = Parser(file: file, tokens: tokens, diagnostics: diagnostics)
        let ast = parser.parseFile()
        if diagnostics.hasErrors {
            return .syntaxError(diagnostics.diagnostics)
        }

        let roles = TokenRoles.analyze(ast: ast, file: file, tokens: tokens)
        let output = formatVerified(file: file, tokens: tokens, roles: roles, options: options)
        return .formatted(output.text)
    }

    /// Formats only the lines overlapping the 0-based inclusive line range `[startLine, endLine]`,
    /// computing indentation from the full file context.
    ///
    /// Returns `nil` if the file has syntax errors or if the selected lines are already formatted.
    public static func formatRange(
        _ source: String,
        startLine: Int,
        endLine: Int,
        path: String = "<input>",
        options: FormatOptions = FormatOptions()
    ) -> FormattedLineEdit? {
        guard startLine <= endLine else { return nil }
        if source.allSatisfy({ $0 == " " || $0 == "\t" || $0 == "\r" || $0 == "\n" }) {
            return nil
        }

        let file = SourceFile(id: FileID(0), path: path, content: source)
        let diagnostics = DiagnosticEngine()

        var lexer = Lexer(file: file, diagnostics: diagnostics)
        let tokens = lexer.lexAll()
        if diagnostics.hasErrors { return nil }

        var parser = Parser(file: file, tokens: tokens, diagnostics: diagnostics)
        let ast = parser.parseFile()
        if diagnostics.hasErrors { return nil }

        let roles = TokenRoles.analyze(ast: ast, file: file, tokens: tokens)
        let output = formatVerified(file: file, tokens: tokens, roles: roles, options: options)

        let origLines = splitSourceLines(source)
        guard !origLines.isEmpty else { return nil }

        let clampedStart = max(0, min(startLine, origLines.count - 1))
        let clampedEnd = max(clampedStart, min(endLine, origLines.count - 1))

        // Collect all formatted output lines whose source line span intersects [clampedStart, clampedEnd].
        var selectedFormatted: [String] = []
        var coveredOrigStart = clampedStart
        var coveredOrigEnd = clampedEnd

        for outLine in output.lines {
            if outLine.sourceEndLine >= clampedStart && outLine.sourceStartLine <= clampedEnd {
                selectedFormatted.append(outLine.text)
                coveredOrigStart = min(coveredOrigStart, outLine.sourceStartLine)
                coveredOrigEnd = max(coveredOrigEnd, outLine.sourceEndLine)
            }
        }

        // If the selection consists purely of trimmed leading/trailing blank lines outside formatted content:
        if selectedFormatted.isEmpty {
            let origSlice = origLines[clampedStart...clampedEnd].joined(separator: "\n")
            if origSlice.trimmingCharacters(in: .whitespacesAndNewlines).isEmpty {
                return nil
            }
            return nil
        }

        let replacement = selectedFormatted.joined(separator: "\n")
        let originalSlice = origLines[coveredOrigStart...coveredOrigEnd].joined(separator: "\n")
        if replacement == originalSlice {
            return nil
        }

        let endCol = origLines[coveredOrigEnd].utf8.count
        return FormattedLineEdit(
            startLine: coveredOrigStart,
            startByteColumn: 0,
            endLine: coveredOrigEnd,
            endByteColumn: endCol,
            newText: replacement
        )
    }

    /// Computes a single minimal line-aligned edit transforming `original` into `formatted`,
    /// or `nil` if they are identical.
    public static func minimalEdit(from original: String, to formatted: String) -> FormattedLineEdit? {
        if original == formatted { return nil }

        // If original contains CR (`\r`), replace the whole document so CRLF -> LF is exact.
        // Count lines using raw UTF-8 `0x0A` bytes (Swift `Character` treats `\r\n` as one grapheme).
        if original.utf8.contains(0x0D) {
            let utf8 = Array(original.utf8)
            var lastLine = 0
            var lastLineStart = 0
            for i in 0..<utf8.count where utf8[i] == 0x0A {
                lastLine += 1
                lastLineStart = i + 1
            }
            let lastCol = utf8.count - lastLineStart
            return FormattedLineEdit(
                startLine: 0,
                startByteColumn: 0,
                endLine: lastLine,
                endByteColumn: lastCol,
                newText: formatted
            )
        }

        let origLines = splitSourceLines(original)
        let fmtLines = splitSourceLines(formatted)

        // Check if only final newline differs or compute common prefix/suffix lines.
        let origEndsWithLF = original.hasSuffix("\n")
        let fmtEndsWithLF = formatted.hasSuffix("\n")

        // Represent each string as lines WITH trailing empty line element if it ends with '\n'.
        var o = origLines
        if origEndsWithLF { o.append("") }
        var f = fmtLines
        if fmtEndsWithLF { f.append("") }

        var prefix = 0
        while prefix < o.count && prefix < f.count && o[prefix] == f[prefix] {
            prefix += 1
        }

        var oEnd = o.count - 1
        var fEnd = f.count - 1
        while oEnd >= prefix && fEnd >= prefix && o[oEnd] == f[fEnd] {
            oEnd -= 1
            fEnd -= 1
        }

        // Handle pure insertion at line `prefix` (when oEnd < prefix).
        if oEnd < prefix {
            if prefix >= o.count {
                let lastLine = max(0, o.count - 1)
                let lastCol = o[lastLine].utf8.count
                let inserted = "\n" + f[prefix...fEnd].joined(separator: "\n")
                return FormattedLineEdit(
                    startLine: lastLine,
                    startByteColumn: lastCol,
                    endLine: lastLine,
                    endByteColumn: lastCol,
                    newText: inserted
                )
            }
            let inserted = f[prefix...fEnd].joined(separator: "\n") + "\n"
            return FormattedLineEdit(
                startLine: prefix,
                startByteColumn: 0,
                endLine: prefix,
                endByteColumn: 0,
                newText: inserted
            )
        }

        // Handle pure deletion of lines `prefix...oEnd` (when fEnd < prefix).
        if fEnd < prefix {
            if oEnd + 1 < o.count {
                return FormattedLineEdit(
                    startLine: prefix,
                    startByteColumn: 0,
                    endLine: oEnd + 1,
                    endByteColumn: 0,
                    newText: ""
                )
            } else if prefix > 0 {
                let startLine = prefix - 1
                let startCol = o[startLine].utf8.count
                return FormattedLineEdit(
                    startLine: startLine,
                    startByteColumn: startCol,
                    endLine: oEnd,
                    endByteColumn: o[oEnd].utf8.count,
                    newText: ""
                )
            } else {
                return FormattedLineEdit(
                    startLine: 0,
                    startByteColumn: 0,
                    endLine: oEnd,
                    endByteColumn: o[oEnd].utf8.count,
                    newText: ""
                )
            }
        }

        let newText = f[prefix...fEnd].joined(separator: "\n")
        let endByteCol = o[oEnd].utf8.count
        return FormattedLineEdit(
            startLine: prefix,
            startByteColumn: 0,
            endLine: oEnd,
            endByteColumn: endByteCol,
            newText: newText
        )
    }

    // MARK: - Internal Pipeline

    private struct OutputLine {
        let text: String
        let sourceStartLine: Int
        let sourceEndLine: Int
    }

    private struct FormatOutput {
        let text: String
        let lines: [OutputLine]
    }

    private enum LineItem {
        case token(Token, String)
        case lineComment(String)
        case blockComment(String, originalIndent: Int, isMultiLine: Bool)
    }

    private struct SourceLineGroup {
        var items: [LineItem] = []
        var sourceStartLine: Int
        var sourceEndLine: Int

        var isBlank: Bool { items.isEmpty }

        var tokens: [(Token, String)] {
            items.compactMap {
                if case .token(let t, let s) = $0 { return (t, s) }
                return nil
            }
        }

        var firstToken: Token? {
            for item in items {
                if case .token(let t, _) = item { return t }
            }
            return nil
        }

        var lastToken: Token? {
            for item in items.reversed() {
                if case .token(let t, _) = item { return t }
            }
            return nil
        }

        var isCommentOnly: Bool {
            !items.isEmpty && firstToken == nil
        }
    }

    private enum DelimKind {
        case brace
        case paren
        case bracket
    }

    private struct DelimFrame {
        let kind: DelimKind
        let outerIndent: Int
        let innerIndent: Int
        let isMatchBrace: Bool
        var inCaseBody: Bool
    }

    private static func formatVerified(
        file: SourceFile,
        tokens: [Token],
        roles: TokenRoles,
        options: FormatOptions
    ) -> FormatOutput {
        let rawLines = buildSourceLineGroups(file: file, tokens: tokens)
        let lines = normalizeBlankLines(rawLines, trimFinalNewlines: options.trimFinalNewlines)

        var stack: [DelimFrame] = []
        var outputLines: [OutputLine] = []
        outputLines.reserveCapacity(lines.count)

        // Track continuation state across non-comment code lines.
        var prevCodeLineLastToken: Token? = nil
        var prevCodeLineWasAttributeOnly = false
        var prevCodeLineBaseIndent = 0
        var prevCodeLineWasContinuation = false

        for lineIdx in 0..<lines.count {
            let group = lines[lineIdx]
            if group.isBlank {
                outputLines.append(OutputLine(
                    text: "",
                    sourceStartLine: group.sourceStartLine,
                    sourceEndLine: group.sourceEndLine
                ))
                continue
            }

            if group.isCommentOnly {
                let commentIndent = computeCommentIndent(
                    stack: stack,
                    lines: lines,
                    commentLineIndex: lineIdx,
                    prevCodeLineLastToken: prevCodeLineLastToken,
                    prevCodeLineWasAttributeOnly: prevCodeLineWasAttributeOnly,
                    prevCodeLineBaseIndent: prevCodeLineBaseIndent,
                    roles: roles
                )
                let rendered = renderItems(
                    group.items,
                    indentLevel: commentIndent,
                    roles: roles,
                    options: options
                )
                outputLines.append(OutputLine(
                    text: rendered,
                    sourceStartLine: group.sourceStartLine,
                    sourceEndLine: group.sourceEndLine
                ))
                continue
            }

            let lineTokens = group.tokens
            let firstTok = lineTokens[0].0
            let lastTok = lineTokens[lineTokens.count - 1].0

            // 1. Pop any leading closing delimiters (`}`, `)`, `]`) at the start of this line.
            var leadingCloserCount = 0
            var poppedOuterIndent: Int? = nil
            while leadingCloserCount < lineTokens.count,
                  let closeKind = closingDelimKind(lineTokens[leadingCloserCount].0.kind)
            {
                if let top = stack.last, top.kind == closeKind {
                    poppedOuterIndent = top.outerIndent
                    stack.removeLast()
                    leadingCloserCount += 1
                } else {
                    break
                }
            }

            // 2. Check if this line starts a new `case` or `default` inside a `match` block.
            let startsCaseOrDefault = (firstTok.kind == .kwCase || firstTok.kind == .kwDefault)
            if startsCaseOrDefault, !stack.isEmpty, stack[stack.count - 1].isMatchBrace {
                stack[stack.count - 1].inCaseBody = false
            }

            // 3. Determine base indent from the stack (or popped leading closer).
            let baseIndent: Int
            if let popped = poppedOuterIndent {
                baseIndent = popped
            } else if let top = stack.last {
                if top.isMatchBrace && top.inCaseBody && !startsCaseOrDefault {
                    baseIndent = top.innerIndent + 1
                } else {
                    baseIndent = top.innerIndent
                }
            } else {
                baseIndent = 0
            }

            // 4. Determine whether this line is a continuation of the previous code line.
            let isStandaloneOpenBrace = (lineTokens.count == 1 && firstTok.kind == .lBrace)
            let isDeclHeaderCont = isDeclHeaderContinuationStart(firstTok.kind)
            let isContinuation: Bool
            if poppedOuterIndent != nil || isStandaloneOpenBrace || startsCaseOrDefault {
                isContinuation = false
            } else if let top = stack.last, top.kind == .paren || top.kind == .bracket {
                // Inside `(...)` or `[...]`, the delimiter frame already indents elements.
                isContinuation = false
            } else if isLineContinuation(
                prevLastToken: prevCodeLineLastToken,
                prevWasAttributeOnly: prevCodeLineWasAttributeOnly,
                currFirstToken: firstTok,
                roles: roles
            ) {
                isContinuation = true
            } else {
                isContinuation = false
            }

            let effectiveBase = isContinuation && prevCodeLineWasContinuation
                ? prevCodeLineBaseIndent
                : baseIndent
            let lineIndent = isContinuation ? (effectiveBase + 1) : baseIndent

            // 5. Render the line with normalized horizontal spacing.
            let rendered = renderItems(
                group.items,
                indentLevel: lineIndent,
                roles: roles,
                options: options
            )
            outputLines.append(OutputLine(
                text: rendered,
                sourceStartLine: group.sourceStartLine,
                sourceEndLine: group.sourceEndLine
            ))

            // 6. Process all remaining delimiters on this line (after leading closers).
            //    Multiple unclosed openers on the same line (e.g. `runLater({`) share a single +1 inner indent.
            var openedOnThisLine = false
            for idx in leadingCloserCount..<lineTokens.count {
                let tok = lineTokens[idx].0
                if let openKind = openingDelimKind(tok.kind) {
                    let isMatch = (openKind == .brace && roles.matchBraceStarts.contains(tok.span.start))
                    let frameOuter: Int
                    if openKind == .brace && isDeclHeaderCont && isContinuation {
                        // `func foo()\n    where T: Eq {` — align closing `}` with `func`, not `where`.
                        frameOuter = effectiveBase
                    } else {
                        frameOuter = lineIndent
                    }
                    let frameInner = frameOuter + 1
                    stack.append(DelimFrame(
                        kind: openKind,
                        outerIndent: frameOuter,
                        innerIndent: frameInner,
                        isMatchBrace: isMatch,
                        inCaseBody: false
                    ))
                    openedOnThisLine = true
                } else if let closeKind = closingDelimKind(tok.kind) {
                    if let top = stack.last, top.kind == closeKind {
                        stack.removeLast()
                    }
                }
            }
            _ = openedOnThisLine

            // 7. If we are directly inside a `match` frame and this line ends with `:` (arm header),
            //    subsequent lines before the next `case`/`default`/`}` are indented inside the case body.
            var enteredMatchCaseBody = false
            if !stack.isEmpty, stack[stack.count - 1].isMatchBrace, !stack[stack.count - 1].inCaseBody {
                if lastTok.kind == .colon {
                    stack[stack.count - 1].inCaseBody = true
                    enteredMatchCaseBody = true
                }
            }

            // 8. Update continuation tracking for the next code line.
            if enteredMatchCaseBody {
                prevCodeLineLastToken = nil
                prevCodeLineWasAttributeOnly = false
                prevCodeLineBaseIndent = stack[stack.count - 1].innerIndent + 1
                prevCodeLineWasContinuation = false
            } else {
                prevCodeLineLastToken = lastTok
                prevCodeLineWasAttributeOnly = isAttributeOnlyLine(lineTokens)
                prevCodeLineBaseIndent = isContinuation ? effectiveBase : lineIndent
                prevCodeLineWasContinuation = isContinuation
            }
        }

        // Emit final joined text.
        var text = outputLines.map(\.text).joined(separator: "\n")
        if !text.isEmpty && options.insertFinalNewline {
            text += "\n"
        }
        return FormatOutput(text: text, lines: outputLines)
    }

    // MARK: - Trivia & Line Splitting

    private static func buildSourceLineGroups(file: SourceFile, tokens: [Token]) -> [SourceLineGroup] {
        let bytes = file.bytes
        var groups: [SourceLineGroup] = [SourceLineGroup(sourceStartLine: 0, sourceEndLine: 0)]
        var currentLine = 0
        var prevEnd = 0

        func startNewLine() {
            currentLine += 1
            groups.append(SourceLineGroup(sourceStartLine: currentLine, sourceEndLine: currentLine))
        }

        func appendTrivia(from start: Int, to end: Int) {
            var pos = start
            var colInLine = 0
            // Compute column of `start` on its line for multi-line block comment indent normalization.
            if start > 0 {
                var back = start
                while back > 0 && bytes[back - 1] != 0x0A {
                    back -= 1
                }
                colInLine = start - back
            }

            while pos < end {
                let b = bytes[pos]
                if b == 0x0D { // \r
                    if pos + 1 < end && bytes[pos + 1] == 0x0A {
                        pos += 2
                    } else {
                        pos += 1
                    }
                    startNewLine()
                    colInLine = 0
                } else if b == 0x0A { // \n
                    pos += 1
                    startNewLine()
                    colInLine = 0
                } else if b == 0x20 || b == 0x09 {
                    pos += 1
                    colInLine += 1
                } else if b == 0x2F && pos + 1 < end && bytes[pos + 1] == 0x2F {
                    // `//` line comment
                    let cStart = pos
                    pos += 2
                    while pos < end && bytes[pos] != 0x0A && bytes[pos] != 0x0D {
                        pos += 1
                    }
                    var cEnd = pos
                    while cEnd > cStart && (bytes[cEnd - 1] == 0x20 || bytes[cEnd - 1] == 0x09) {
                        cEnd -= 1
                    }
                    let comment = String(decoding: bytes[cStart..<cEnd], as: UTF8.self)
                    groups[groups.count - 1].items.append(.lineComment(comment))
                    colInLine += (pos - cStart)
                } else if b == 0x2F && pos + 1 < end && bytes[pos + 1] == 0x2A {
                    // `/* ... */` nesting block comment
                    let cStart = pos
                    let startCol = colInLine
                    let startSrcLine = currentLine
                    pos += 2
                    var depth = 1
                    var newlinesInside = 0
                    while pos < end && depth > 0 {
                        if bytes[pos] == 0x0A {
                            newlinesInside += 1
                            currentLine += 1
                            pos += 1
                        } else if bytes[pos] == 0x2F && pos + 1 < end && bytes[pos + 1] == 0x2A {
                            depth += 1
                            pos += 2
                        } else if bytes[pos] == 0x2A && pos + 1 < end && bytes[pos + 1] == 0x2F {
                            depth -= 1
                            pos += 2
                        } else {
                            pos += 1
                        }
                    }
                    let rawComment = String(decoding: bytes[cStart..<pos], as: UTF8.self)
                        .replacingOccurrences(of: "\r\n", with: "\n")
                        .replacingOccurrences(of: "\r", with: "\n")
                    groups[groups.count - 1].items.append(
                        .blockComment(rawComment, originalIndent: startCol, isMultiLine: newlinesInside > 0)
                    )
                    if newlinesInside > 0 {
                        groups[groups.count - 1].sourceEndLine = max(groups[groups.count - 1].sourceEndLine, startSrcLine + newlinesInside)
                    }
                } else {
                    pos += 1
                    colInLine += 1
                }
            }
        }

        for tok in tokens {
            let tokStart = Int(tok.span.start)
            let tokEnd = Int(tok.span.end)
            if tokStart > prevEnd {
                appendTrivia(from: prevEnd, to: tokStart)
                prevEnd = tokStart
            }
            if tok.kind == .eof {
                break
            }
            let lexeme = String(decoding: bytes[tokStart..<tokEnd], as: UTF8.self)
            groups[groups.count - 1].items.append(.token(tok, lexeme))
            prevEnd = tokEnd
        }

        if prevEnd < bytes.count {
            appendTrivia(from: prevEnd, to: bytes.count)
        }

        return groups
    }

    private static func normalizeBlankLines(
        _ groups: [SourceLineGroup],
        trimFinalNewlines: Bool
    ) -> [SourceLineGroup] {
        var result: [SourceLineGroup] = []
        result.reserveCapacity(groups.count)

        var sawNonBlank = false
        var consecutiveBlanks = 0

        for group in groups {
            if group.isBlank {
                if !sawNonBlank {
                    continue
                }
                consecutiveBlanks += 1
                if consecutiveBlanks <= 1 {
                    result.append(group)
                }
            } else {
                sawNonBlank = true
                consecutiveBlanks = 0
                result.append(group)
            }
        }

        if trimFinalNewlines {
            while let last = result.last, last.isBlank {
                result.removeLast()
            }
        }

        return result
    }

    // MARK: - Indentation Helpers

    private static func openingDelimKind(_ kind: TokenKind) -> DelimKind? {
        switch kind {
        case .lBrace: return .brace
        case .lParen: return .paren
        case .lBracket: return .bracket
        default: return nil
        }
    }

    private static func closingDelimKind(_ kind: TokenKind) -> DelimKind? {
        switch kind {
        case .rBrace: return .brace
        case .rParen: return .paren
        case .rBracket: return .bracket
        default: return nil
        }
    }

    private static func isDeclHeaderContinuationStart(_ kind: TokenKind) -> Bool {
        switch kind {
        case .kwUsing, .kwThrows, .arrow, .kwWhere:
            return true
        default:
            return false
        }
    }

    private static func isAttributeOnlyLine(_ lineTokens: [(Token, String)]) -> Bool {
        guard !lineTokens.isEmpty, lineTokens[0].0.kind == .at else { return false }
        var i = 0
        while i < lineTokens.count {
            guard lineTokens[i].0.kind == .at else { return false }
            i += 1
            guard i < lineTokens.count, lineTokens[i].0.kind == .ident else { return false }
            i += 1
            if i < lineTokens.count && lineTokens[i].0.kind == .lParen {
                var depth = 0
                while i < lineTokens.count {
                    if lineTokens[i].0.kind == .lParen { depth += 1 }
                    else if lineTokens[i].0.kind == .rParen {
                        depth -= 1
                        if depth == 0 {
                            i += 1
                            break
                        }
                    }
                    i += 1
                }
                if depth != 0 { return false }
            }
        }
        return true
    }

    private static func isLineContinuation(
        prevLastToken: Token?,
        prevWasAttributeOnly: Bool,
        currFirstToken: Token,
        roles: TokenRoles
    ) -> Bool {
        if prevWasAttributeOnly {
            return false
        }

        // SPEC §3 rule 4: declaration header clauses on their own line
        if isDeclHeaderContinuationStart(currFirstToken.kind) {
            return true
        }

        // SPEC §3 rule 3: line begins with `.`, `?.`, or a non-prefix binary operator
        if currFirstToken.kind == .questionDot || currFirstToken.kind.isNonPrefixBinaryOp {
            return true
        }
        if currFirstToken.kind == .dot && !roles.leadingDotStarts.contains(currFirstToken.span.start) {
            return true
        }

        // SPEC §3 rule 2: previous line ended with a continuation token
        if let prev = prevLastToken {
            if prev.kind == .comma || prev.kind == .colon {
                // Comma/colon outside `(`/`[` (e.g., `forbid A,\n    B` or `where A: X,\n    B: Y`)
                return true
            }
            // A closure's `=>` ends its head: the brace indents the body.
            if prev.kind.continuesLineAtEnd && prev.kind != .fatArrow {
                return true
            }
        }

        return false
    }

    private static func computeCommentIndent(
        stack: [DelimFrame],
        lines: [SourceLineGroup],
        commentLineIndex: Int,
        prevCodeLineLastToken: Token?,
        prevCodeLineWasAttributeOnly: Bool,
        prevCodeLineBaseIndent: Int,
        roles: TokenRoles
    ) -> Int {
        guard let top = stack.last else {
            return 0
        }

        // Inside a `match` block: comments directly preceding `case` / `default` align with `case`,
        // while comments inside a case body align with the body.
        if top.isMatchBrace && top.inCaseBody {
            var next = commentLineIndex + 1
            while next < lines.count && (lines[next].isBlank || lines[next].isCommentOnly) {
                next += 1
            }
            if next < lines.count, let nextFirst = lines[next].firstToken {
                if nextFirst.kind == .kwCase || nextFirst.kind == .kwDefault || nextFirst.kind == .rBrace {
                    return top.innerIndent
                }
            }
            return top.innerIndent + 1
        }

        // If the comment sits between continuation lines (e.g. inside a method chain), match next line.
        if top.kind == .brace {
            var next = commentLineIndex + 1
            while next < lines.count && (lines[next].isBlank || lines[next].isCommentOnly) {
                next += 1
            }
            if next < lines.count, let nextFirst = lines[next].firstToken {
                if isLineContinuation(
                    prevLastToken: prevCodeLineLastToken,
                    prevWasAttributeOnly: prevCodeLineWasAttributeOnly,
                    currFirstToken: nextFirst,
                    roles: roles
                ) {
                    return prevCodeLineBaseIndent + 1
                }
            }
        }

        return top.innerIndent
    }

    // MARK: - Horizontal Spacing & Rendering

    private static func renderItems(
        _ items: [LineItem],
        indentLevel: Int,
        roles: TokenRoles,
        options: FormatOptions
    ) -> String {
        let indent = options.indentString(level: indentLevel)
        var out = indent

        for i in 0..<items.count {
            let item = items[i]
            if i > 0 {
                let prev = items[i - 1]
                if needsSpace(between: prev, and: item, roles: roles) {
                    out.append(" ")
                }
            }
            switch item {
            case .token(_, let text):
                out.append(text)
            case .lineComment(let comment):
                out.append(comment)
            case .blockComment(let comment, let originalIndent, let isMultiLine):
                if isMultiLine && i == 0 {
                    out.append(reindentBlockComment(comment, originalIndent: originalIndent, targetIndent: indent, options: options))
                } else {
                    out.append(comment)
                }
            }
        }

        if options.trimTrailingWhitespace {
            while let last = out.last, last == " " || last == "\t" {
                out.removeLast()
            }
        }
        return out
    }

    private static func reindentBlockComment(
        _ comment: String,
        originalIndent: Int,
        targetIndent: String,
        options: FormatOptions
    ) -> String {
        let sublines = comment.split(separator: "\n", omittingEmptySubsequences: false).map(String.init)
        guard sublines.count > 1 else { return comment }

        var result: [String] = [sublines[0]]
        for idx in 1..<sublines.count {
            var line = sublines[idx]
            if options.trimTrailingWhitespace {
                while let last = line.last, last == " " || last == "\t" {
                    line.removeLast()
                }
            }
            if line.isEmpty {
                result.append("")
                continue
            }
            // Strip up to `originalIndent` leading columns and prepend `targetIndent`.
            var stripped = 0
            var cut = line.startIndex
            while cut < line.endIndex && stripped < originalIndent {
                if line[cut] == " " {
                    stripped += 1
                    cut = line.index(after: cut)
                } else if line[cut] == "\t" {
                    stripped += options.indentWidth
                    cut = line.index(after: cut)
                } else {
                    break
                }
            }
            result.append(targetIndent + line[cut...])
        }
        return result.joined(separator: "\n")
    }

    private static func needsSpace(
        between prev: LineItem,
        and curr: LineItem,
        roles: TokenRoles
    ) -> Bool {
        switch (prev, curr) {
        case (_, .lineComment):
            return true

        case (.blockComment, .blockComment):
            return true

        case (.token(let t, _), .blockComment):
            switch t.kind {
            case .lParen, .lBracket, .at:
                return false
            default:
                return true
            }

        case (.blockComment, .token(let t, _)):
            switch t.kind {
            case .rParen, .rBracket, .comma, .semicolon, .colon:
                return false
            default:
                return true
            }

        case (.lineComment, _):
            return true

        case (.token(let a, _), .token(let b, _)):
            return needsSpaceBetweenTokens(a, b, roles: roles)
        }
    }

    private static func needsSpaceBetweenTokens(
        _ a: Token,
        _ b: Token,
        roles: TokenRoles
    ) -> Bool {
        // 1. Always glued pairs
        if a.kind == .at { return false }
        if a.kind == .dotDot && b.kind == .dot { return false } // variadic `...`
        if a.kind == .kwTry && roles.tryModStarts.contains(b.span.start) { return false } // `try?`, `try!`

        // 2. Range operators `..` and `..<` have no spaces around them
        if roles.rangeOpStarts.contains(a.span.start) || roles.rangeOpStarts.contains(b.span.start) {
            return false
        }

        // 3. No space before punctuation/closers
        switch b.kind {
        case .comma, .semicolon, .colon, .rParen, .rBracket:
            return false
        default:
            break
        }

        // 4. Empty braces `{}`
        if a.kind == .lBrace && b.kind == .rBrace {
            return false
        }

        // 5. No space after `(` or `[`
        if a.kind == .lParen || a.kind == .lBracket {
            return false
        }

        // 6. Postfix `?`, `??` (optional), `!` (force unwrap)
        if roles.postfixStarts.contains(b.span.start) {
            return false
        }

        // 7. Prefix unary operators `-`, `!`, `~`, `&` have no space after them
        if roles.unaryOpStarts.contains(a.span.start) {
            return false
        }

        // 8. Member access `.` and `?.`
        if a.kind == .dot || a.kind == .questionDot {
            return false
        }
        if b.kind == .questionDot {
            return false
        }
        if b.kind == .dot {
            // Leading-dot shorthand (`.ok`, `.dot`) takes a space after keywords/operators/braces/etc.
            if roles.leadingDotStarts.contains(b.span.start) {
                return true
            }
            return false
        }

        // 9. Array type `[N]T`: no space between `]` and element type
        if a.kind == .rBracket && roles.arrayTypeRBracketStarts.contains(a.span.start) {
            return false
        }

        // 10. Before `(`
        if b.kind == .lParen {
            if roles.noArgAttributeNameStarts.contains(a.span.start) ||
               roles.contextualReadStarts.contains(a.span.start)
            {
                return true
            }
            switch a.kind {
            case .ident, .kwSelfLower, .kwSelfUpper,
                 .rParen, .rBracket, .rBrace,
                 .kwThrows, .kwFn, .kwDerive:
                return false
            case .bang, .question, .questionQuestion:
                // `opt!()`, `try? ()` -> `tryModStarts` needs space, postfix `!` does not
                if roles.tryModStarts.contains(a.span.start) {
                    return true
                }
                if roles.postfixStarts.contains(a.span.start) {
                    return false
                }
                return true
            default:
                return true
            }
        }

        // 11. Before `[`
        if b.kind == .lBracket {
            if roles.contextualReadStarts.contains(a.span.start) {
                return true
            }
            switch a.kind {
            case .ident, .kwSelfLower, .kwSelfUpper,
                 .rParen, .rBracket,
                 .kwExtension, .kwDerive:
                return false
            case .bang, .question, .questionQuestion:
                if roles.postfixStarts.contains(a.span.start) {
                    return false
                }
                return true
            default:
                return true
            }
        }

        // 12. Before `{`
        if b.kind == .lBrace {
            // Already handled `(` + `{` and `[` + `{` in rule 5.
            return true
        }

        // 13. Everything else gets a single space (including `{` + x, x + `}`, binary ops, keywords, etc.).
        return true
    }

    private static func splitSourceLines(_ source: String) -> [String] {
        let utf8 = Array(source.utf8)
        if utf8.isEmpty { return [] }
        var lines: [String] = []
        var lineStart = 0
        for i in 0..<utf8.count where utf8[i] == 0x0A {
            var lineEnd = i
            if lineEnd > lineStart && utf8[lineEnd - 1] == 0x0D {
                lineEnd -= 1
            }
            lines.append(String(decoding: utf8[lineStart..<lineEnd], as: UTF8.self))
            lineStart = i + 1
        }
        if lineStart < utf8.count {
            var lineEnd = utf8.count
            if lineEnd > lineStart && utf8[lineEnd - 1] == 0x0D {
                lineEnd -= 1
            }
            lines.append(String(decoding: utf8[lineStart..<lineEnd], as: UTF8.self))
        }
        return lines
    }
}
