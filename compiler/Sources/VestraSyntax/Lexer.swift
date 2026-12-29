import VestraCore
import VestraDiagnostics

/// UTF-8 byte-level lexer for Vestra (SPEC.md §3, §14).
public struct Lexer {
    private let file: SourceFile
    private let bytes: ContiguousArray<UInt8>
    private let diagnostics: DiagnosticEngine
    private var pos: Int = 0

    public init(file: SourceFile, diagnostics: DiagnosticEngine) {
        self.file = file
        self.bytes = file.bytes
        self.diagnostics = diagnostics
    }

    public mutating func lexAll() -> [Token] {
        var tokens: [Token] = []
        tokens.reserveCapacity(max(32, bytes.count / 6))
        while true {
            let tok = nextToken()
            tokens.append(tok)
            if tok.kind == .eof { break }
        }
        return tokens
    }

    private var isAtEnd: Bool { pos >= bytes.count }

    private func peek(_ offset: Int = 0) -> UInt8 {
        let idx = pos + offset
        return idx < bytes.count ? bytes[idx] : 0
    }

    @discardableResult
    private mutating func advance() -> UInt8 {
        let b = bytes[pos]
        pos += 1
        return b
    }

    private func span(from start: Int, to end: Int) -> SourceSpan {
        SourceSpan(fileID: file.id, start: UInt32(start), end: UInt32(end))
    }

    private func text(from start: Int, to end: Int) -> String {
        String(decoding: bytes[start..<end], as: UTF8.self)
    }

    private mutating func skipWhitespaceAndComments() -> (sawNewline: Bool, safetyComment: String?) {
        var sawNewline = false
        var safetyComment: String? = nil

        while !isAtEnd {
            let b = peek()
            switch b {
            case 0x20, 0x09, 0x0D: // space, tab, CR
                pos += 1
            case 0x0A: // LF
                sawNewline = true
                pos += 1
            case 0x2F: // '/'
                if peek(1) == 0x2F { // '//'
                    let commentStart = pos
                    pos += 2
                    while !isAtEnd && peek() != 0x0A {
                        pos += 1
                    }
                    let commentText = text(from: commentStart + 2, to: pos)
                    let trimmed = commentText.trimmingCharacters(in: .whitespaces)
                    if trimmed.hasPrefix("Safety:") {
                        safetyComment = trimmed
                    }
                } else if peek(1) == 0x2A { // '/*' nesting block comment
                    let startPos = pos
                    pos += 2
                    var depth = 1
                    while !isAtEnd && depth > 0 {
                        if peek() == 0x0A {
                            sawNewline = true
                            pos += 1
                        } else if peek() == 0x2F && peek(1) == 0x2A {
                            depth += 1
                            pos += 2
                        } else if peek() == 0x2A && peek(1) == 0x2F {
                            depth -= 1
                            pos += 2
                        } else {
                            pos += 1
                        }
                    }
                    if depth > 0 {
                        diagnostics.error(
                            .syntax,
                            "unterminated block comment",
                            at: span(from: startPos, to: pos)
                        )
                    }
                } else {
                    return (sawNewline, safetyComment)
                }
            default:
                return (sawNewline, safetyComment)
            }
        }
        return (sawNewline, safetyComment)
    }

    private mutating func nextToken() -> Token {
        while true {
            let (sawNewline, safetyComment) = skipWhitespaceAndComments()
            let start = pos

            if isAtEnd {
                return Token(
                    kind: .eof,
                    span: span(from: start, to: start),
                    hasLeadingNewline: sawNewline,
                    leadingSafetyComment: safetyComment
                )
            }

            let b = peek()

            // Byte-string b"..." or byte-char b'...'
            if b == 0x62 { // 'b'
                if peek(1) == 0x22 { // b"
                    pos += 2
                    lexQuotedString(start: start, quote: 0x22, isByte: true, isChar: false)
                    return Token(kind: .byteStringLiteral, span: span(from: start, to: pos), hasLeadingNewline: sawNewline, leadingSafetyComment: safetyComment)
                } else if peek(1) == 0x27 { // b'
                    pos += 2
                    lexQuotedString(start: start, quote: 0x27, isByte: true, isChar: true)
                    return Token(kind: .byteCharLiteral, span: span(from: start, to: pos), hasLeadingNewline: sawNewline, leadingSafetyComment: safetyComment)
                }
            }

            // Identifiers & Keywords
            if Self.isIdentStart(b) {
                pos += 1
                while !isAtEnd && Self.isIdentContinue(peek()) {
                    pos += 1
                }
                let lexeme = text(from: start, to: pos)
                let kind = TokenKind.keyword(for: lexeme) ?? .ident
                return Token(kind: kind, span: span(from: start, to: pos), hasLeadingNewline: sawNewline, leadingSafetyComment: safetyComment)
            }

            // Numeric literals
            if Self.isDigit(b) {
                let kind = lexNumber(start: start)
                return Token(kind: kind, span: span(from: start, to: pos), hasLeadingNewline: sawNewline, leadingSafetyComment: safetyComment)
            }

            // String literal
            if b == 0x22 { // '"'
                if peek(1) == 0x22 && peek(2) == 0x22 {
                    pos += 3
                    lexMultilineString(start: start)
                } else {
                    pos += 1
                    lexQuotedString(start: start, quote: 0x22, isByte: false, isChar: false)
                }
                return Token(kind: .stringLiteral, span: span(from: start, to: pos), hasLeadingNewline: sawNewline, leadingSafetyComment: safetyComment)
            }

            // Operators and punctuation
            pos += 1
            let kind: TokenKind
            switch b {
            case 0x28: kind = .lParen
            case 0x29: kind = .rParen
            case 0x5B: kind = .lBracket
            case 0x5D: kind = .rBracket
            case 0x7B: kind = .lBrace
            case 0x7D: kind = .rBrace
            case 0x2C: kind = .comma
            case 0x3A: kind = .colon
            case 0x3B: kind = .semicolon
            case 0x40: kind = .at
            case 0x7E: kind = .tilde

            case 0x2E: // '.'
                if peek() == 0x2E {
                    pos += 1
                    if peek() == 0x3C {
                        pos += 1
                        kind = .dotDotLt
                    } else {
                        kind = .dotDot
                    }
                } else {
                    kind = .dot
                }

            case 0x3F: // '?'
                if peek() == 0x2E {
                    pos += 1
                    kind = .questionDot
                } else if peek() == 0x3F {
                    pos += 1
                    kind = .questionQuestion
                } else {
                    kind = .question
                }

            case 0x2B: // '+'
                if peek() == 0x3D { pos += 1; kind = .plusEq } else { kind = .plus }
            case 0x2D: // '-'
                if peek() == 0x3E { pos += 1; kind = .arrow }
                else if peek() == 0x3D { pos += 1; kind = .minusEq }
                else { kind = .minus }
            case 0x2A: // '*'
                if peek() == 0x3D { pos += 1; kind = .starEq } else { kind = .star }
            case 0x2F: // '/'
                if peek() == 0x3D { pos += 1; kind = .slashEq } else { kind = .slash }
            case 0x25: // '%'
                if peek() == 0x3D { pos += 1; kind = .percentEq } else { kind = .percent }

            case 0x26: // '&'
                if peek() == 0x26 { pos += 1; kind = .ampAmp }
                else if peek() == 0x2B { pos += 1; if peek() == 0x3D { pos += 1; kind = .ampPlusEq } else { kind = .ampPlus } }
                else if peek() == 0x2D { pos += 1; if peek() == 0x3D { pos += 1; kind = .ampMinusEq } else { kind = .ampMinus } }
                else if peek() == 0x2A { pos += 1; if peek() == 0x3D { pos += 1; kind = .ampStarEq } else { kind = .ampStar } }
                else if peek() == 0x3D { pos += 1; kind = .ampEq }
                else { kind = .amp }

            case 0x7C: // '|'
                if peek() == 0x7C { pos += 1; kind = .pipePipe }
                else if peek() == 0x3D { pos += 1; kind = .pipeEq }
                else { kind = .pipe }

            case 0x5E: // '^'
                if peek() == 0x3D { pos += 1; kind = .caretEq } else { kind = .caret }

            case 0x21: // '!'
                if peek() == 0x3D { pos += 1; kind = .bangEq } else { kind = .bang }

            case 0x3D: // '='
                if peek() == 0x3D { pos += 1; kind = .eqEq }
                else if peek() == 0x3E { pos += 1; kind = .fatArrow }
                else { kind = .eq }

            case 0x3C: // '<'
                if peek() == 0x3C {
                    pos += 1
                    if peek() == 0x3D { pos += 1; kind = .ltLtEq } else { kind = .ltLt }
                } else if peek() == 0x3D {
                    pos += 1
                    kind = .ltEq
                } else {
                    kind = .lt
                }

            case 0x3E: // '>'
                if peek() == 0x3E {
                    pos += 1
                    if peek() == 0x3D { pos += 1; kind = .gtGtEq } else { kind = .gtGt }
                } else if peek() == 0x3D {
                    pos += 1
                    kind = .gtEq
                } else {
                    kind = .gt
                }

            default:
                diagnostics.error(
                    .syntax,
                    "unexpected character '\(text(from: start, to: pos))'",
                    at: span(from: start, to: pos)
                )
                continue
            }

            return Token(
                kind: kind,
                span: span(from: start, to: pos),
                hasLeadingNewline: sawNewline,
                leadingSafetyComment: safetyComment
            )
        }
    }

    private mutating func lexNumber(start: Int) -> TokenKind {
        // Hex / Oct / Bin
        if peek() == 0x30 { // '0'
            let next = peek(1)
            if next == 0x78 || next == 0x58 { // 0x
                if next != 0x78 {
                    diagnostics.error(.syntax, "a radix prefix is written in lowercase: `0x`", at: span(from: start, to: pos + 2))
                }
                pos += 2
                let hasDigit = Self.isHexDigit(peek())
                while !isAtEnd && (Self.isHexDigit(peek()) || peek() == 0x5F) { pos += 1 }
                if !hasDigit {
                    diagnostics.error(.syntax, "expected hexadecimal digit after '0x'", at: span(from: start, to: pos))
                }
                checkTrailingNumberSuffix(start: start)
                return .intLiteral
            }
            if next == 0x6F || next == 0x4F { // 0o
                if next != 0x6F {
                    diagnostics.error(.syntax, "a radix prefix is written in lowercase: `0o`", at: span(from: start, to: pos + 2))
                }
                pos += 2
                let hasDigit = Self.isOctDigit(peek())
                while !isAtEnd && (Self.isOctDigit(peek()) || peek() == 0x5F) { pos += 1 }
                if !hasDigit {
                    diagnostics.error(.syntax, "expected octal digit after '0o'", at: span(from: start, to: pos))
                }
                checkTrailingNumberSuffix(start: start)
                return .intLiteral
            }
            if next == 0x62 || next == 0x42 { // 0b
                if next != 0x62 {
                    diagnostics.error(.syntax, "a radix prefix is written in lowercase: `0b`", at: span(from: start, to: pos + 2))
                }
                pos += 2
                let hasDigit = Self.isBinDigit(peek())
                while !isAtEnd && (Self.isBinDigit(peek()) || peek() == 0x5F) { pos += 1 }
                if !hasDigit {
                    diagnostics.error(.syntax, "expected binary digit after '0b'", at: span(from: start, to: pos))
                }
                checkTrailingNumberSuffix(start: start)
                return .intLiteral
            }
        }

        while !isAtEnd && (Self.isDigit(peek()) || peek() == 0x5F) { pos += 1 }

        var isFloat = false
        // Fractional part: '.' followed by digit (avoid consuming '..' or method call '1.to()')
        if peek() == 0x2E && Self.isDigit(peek(1)) {
            isFloat = true
            pos += 1
            while !isAtEnd && (Self.isDigit(peek()) || peek() == 0x5F) { pos += 1 }
        }

        // Exponent part
        if peek() == 0x65 || peek() == 0x45 { // e / E
            isFloat = true
            pos += 1
            if peek() == 0x2B || peek() == 0x2D { pos += 1 }
            let expStart = pos
            while !isAtEnd && (Self.isDigit(peek()) || peek() == 0x5F) { pos += 1 }
            if pos == expStart || bytes[expStart..<pos].contains(0x5F) {
                diagnostics.error(.syntax, "expected digit in float exponent", at: span(from: start, to: pos))
            }
        }

        checkTrailingNumberSuffix(start: start)
        return isFloat ? .floatLiteral : .intLiteral
    }

    private mutating func checkTrailingNumberSuffix(start: Int) {
        if !isAtEnd && Self.isIdentContinue(peek()) {
            while !isAtEnd && Self.isIdentContinue(peek()) { pos += 1 }
            diagnostics.error(
                .syntax,
                "invalid digit or suffix in numeric literal '\(text(from: start, to: pos))'",
                at: span(from: start, to: pos)
            )
        }
    }

    private mutating func lexQuotedString(start: Int, quote: UInt8, isByte: Bool, isChar: Bool) {
        var unitCount = 0
        while !isAtEnd {
            let b = peek()
            if b == quote {
                pos += 1
                if isChar && unitCount != 1 {
                    diagnostics.error(
                        .syntax,
                        "byte-character literal must contain exactly one byte",
                        at: span(from: start, to: pos)
                    )
                }
                if !isByte { checkUTF8(start: start) }
                return
            }
            if b == 0x0A {
                diagnostics.error(
                    .syntax,
                    isChar ? "unterminated byte-character literal" : "unterminated string literal",
                    at: span(from: start, to: pos)
                )
                return
            }
            if b == 0x5C { // '\'
                lexEscapeSequence(isByte: isByte)
                unitCount += 1
            } else {
                if isByte && (b < 0x20 || b > 0x7E) {
                    let badStart = pos
                    pos += 1
                    diagnostics.error(
                        .syntax,
                        "non-printable or non-ASCII byte in byte literal; use an escape sequence",
                        at: span(from: badStart, to: pos)
                    )
                } else {
                    pos += 1
                }
                unitCount += 1
            }
        }
        diagnostics.error(
            .syntax,
            isChar ? "unterminated byte-character literal" : "unterminated string literal",
            at: span(from: start, to: pos)
        )
    }

    /// §4.4: `"""`, the lines of the string, and `"""` alone on its line.
    private mutating func lexMultilineString(start: Int) {
        while peek() == 0x20 || peek() == 0x09 || peek() == 0x0D { pos += 1 }
        if !isAtEnd && peek() != 0x0A {
            diagnostics.error(.syntax, "the text of a `\"\"\"` string starts on the next line", at: span(from: start, to: pos + 1))
        }
        while !isAtEnd {
            if peek() == 0x22 && peek(1) == 0x22 && peek(2) == 0x22 {
                pos += 3
                checkUTF8(start: start)
                if Self.singleLine(multiline: bytes[start..<pos]) == nil {
                    diagnostics.error(
                        .syntax,
                        "the closing `\"\"\"` stands alone on its line, and each line starts with the indentation before it",
                        at: span(from: start, to: pos))
                }
                return
            }
            if peek() == 0x5C { // '\'
                lexEscapeSequence(isByte: false)
            } else {
                pos += 1
            }
        }
        diagnostics.error(.syntax, "unterminated string literal", at: span(from: start, to: pos))
    }

    /// The ordinary literal that means what the `"""` literal `raw` does: its
    /// lines less the indentation of the closing delimiter, with a newline
    /// between each two. `nil` if it is not laid out as one.
    static func singleLine(multiline raw: ArraySlice<UInt8>) -> String? {
        var lines = raw.dropFirst(3).dropLast(3).split(separator: 0x0A, omittingEmptySubsequences: false)
        func isBlank(_ line: ArraySlice<UInt8>) -> Bool {
            line.allSatisfy { $0 == 0x20 || $0 == 0x09 || $0 == 0x0D }
        }
        guard lines.count >= 2, let opening = lines.first, isBlank(opening),
              let margin = lines.last, isBlank(margin) else { return nil }
        lines.removeFirst()
        lines.removeLast()
        var text: [UInt8] = [0x22]
        for (index, written) in lines.enumerated() {
            if index > 0 { text += [0x5C, 0x6E] } // \n
            // The `\r` of a CRLF line ending is not part of the line.
            let line = written.last == 0x0D ? written.dropLast() : written
            if isBlank(line) { continue }
            guard line.starts(with: margin) else { return nil }
            var escaped = false
            for byte in line.dropFirst(margin.count) {
                if byte == 0x22 && !escaped { text.append(0x5C) }
                escaped = !escaped && byte == 0x5C
                text.append(byte)
            }
        }
        text.append(0x22)
        return String(decoding: text, as: UTF8.self)
    }

    /// §4.4: a string literal is UTF-8, which `\x` escapes can break.
    private mutating func checkUTF8(start: Int) {
        var decoded: [UInt8] = []
        var i = start
        while i < pos {
            if bytes[i] == 0x5C && i + 1 < pos {
                if bytes[i + 1] == 0x78 && i + 3 < pos, let byte = UInt8(text(from: i + 2, to: i + 4), radix: 16) {
                    decoded.append(byte)
                    i += 4
                } else {
                    i += 2
                }
            } else {
                decoded.append(bytes[i])
                i += 1
            }
        }
        if Array(String(decoding: decoded, as: UTF8.self).utf8) != decoded {
            diagnostics.error(.syntax, "a string literal is UTF-8, and this one is not (§4.4)", at: span(from: start, to: pos))
        }
    }

    /// Parses and validates an escape sequence per SPEC §14:
    /// `\n`, `\r`, `\t`, `\0`, `\\`, `\"`, `\'`, `\xHH`, `\u{HEX+}`.
    private mutating func lexEscapeSequence(isByte: Bool) {
        let escStart = pos
        pos += 1 // consume '\'
        guard !isAtEnd else { return }
        let code = peek()
        switch code {
        case 0x6E, 0x72, 0x74, 0x30, 0x5C, 0x22, 0x27: // n r t 0 \ " '
            pos += 1
        case 0x78: // \xHH
            pos += 1
            if Self.isHexDigit(peek()) && Self.isHexDigit(peek(1)) {
                pos += 2
            } else {
                diagnostics.error(.syntax, "invalid hex escape sequence; expected two hex digits", at: span(from: escStart, to: pos))
            }
        case 0x75: // \u{HEX+}
            pos += 1
            if peek() != 0x7B { // '{'
                diagnostics.error(.syntax, "expected '{' after '\\u' in Unicode escape", at: span(from: escStart, to: pos))
                return
            }
            pos += 1 // '{'
            let digitsStart = pos
            while !isAtEnd && Self.isHexDigit(peek()) { pos += 1 }
            let digitsEnd = pos
            if peek() == 0x7D { // '}'
                pos += 1
            } else {
                diagnostics.error(.syntax, "unterminated Unicode escape sequence", at: span(from: escStart, to: pos))
                return
            }
            if digitsEnd == digitsStart {
                diagnostics.error(.syntax, "empty Unicode escape sequence", at: span(from: escStart, to: pos))
                return
            }
            let hexStr = text(from: digitsStart, to: digitsEnd)
            guard let scalar = UInt32(hexStr, radix: 16), Unicode.Scalar(scalar) != nil else {
                diagnostics.error(.syntax, "invalid Unicode scalar value '\\u{\(hexStr)}'", at: span(from: escStart, to: pos))
                return
            }
            if isByte && scalar > 0xFF {
                diagnostics.error(.syntax, "Unicode escape '\\u{\(hexStr)}' does not fit in a byte literal", at: span(from: escStart, to: pos))
            }
        default:
            pos += 1
            diagnostics.error(.syntax, "unknown escape sequence '\(text(from: escStart, to: pos))'", at: span(from: escStart, to: pos))
        }
    }

    private static func isIdentStart(_ b: UInt8) -> Bool {
        (b >= 0x41 && b <= 0x5A) || (b >= 0x61 && b <= 0x7A) || b == 0x5F
    }

    private static func isIdentContinue(_ b: UInt8) -> Bool {
        isIdentStart(b) || isDigit(b)
    }

    private static func isDigit(_ b: UInt8) -> Bool {
        b >= 0x30 && b <= 0x39
    }

    private static func isOctDigit(_ b: UInt8) -> Bool {
        b >= 0x30 && b <= 0x37
    }

    private static func isBinDigit(_ b: UInt8) -> Bool {
        b == 0x30 || b == 0x31
    }

    private static func isHexDigit(_ b: UInt8) -> Bool {
        isDigit(b) || (b >= 0x41 && b <= 0x46) || (b >= 0x61 && b <= 0x66)
    }
}
