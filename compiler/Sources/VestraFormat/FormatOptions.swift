import VestraDiagnostics

/// Configuration options controlling Vestra source formatting.
public struct FormatOptions: Equatable, Sendable {
    /// Number of spaces per indentation level when `useTabs` is `false`.
    public var indentWidth: Int
    /// Whether to indent using tab characters (`\t`) instead of spaces.
    public var useTabs: Bool
    /// Whether non-empty formatted output ends with a single trailing newline (`\n`).
    public var insertFinalNewline: Bool
    /// Whether to strip trailing horizontal whitespace on every line.
    public var trimTrailingWhitespace: Bool
    /// Whether to trim extra trailing blank lines at end of file.
    public var trimFinalNewlines: Bool

    public init(
        indentWidth: Int = 4,
        useTabs: Bool = false,
        insertFinalNewline: Bool = true,
        trimTrailingWhitespace: Bool = true,
        trimFinalNewlines: Bool = true
    ) {
        self.indentWidth = max(1, indentWidth)
        self.useTabs = useTabs
        self.insertFinalNewline = insertFinalNewline
        self.trimTrailingWhitespace = trimTrailingWhitespace
        self.trimFinalNewlines = trimFinalNewlines
    }

    public func indentString(level: Int) -> String {
        guard level > 0 else { return "" }
        if useTabs {
            return String(repeating: "\t", count: level)
        }
        return String(repeating: " ", count: level * indentWidth)
    }
}

/// Result of formatting a Vestra source buffer.
public enum FormatResult: Sendable {
    /// Formatting succeeded with the formatted source text.
    case formatted(String)
    /// The input had syntax errors and was left untouched.
    case syntaxError([Diagnostic])
}

/// A line-oriented text replacement produced by formatting a full document or line range.
public struct FormattedLineEdit: Equatable, Sendable {
    /// 0-based inclusive start line in the original document.
    public let startLine: Int
    /// 0-based start UTF-8 byte offset within `startLine` (typically 0).
    public let startByteColumn: Int
    /// 0-based inclusive end line in the original document.
    public let endLine: Int
    /// 0-based end UTF-8 byte offset within `endLine`.
    public let endByteColumn: Int
    /// Replacement text.
    public let newText: String

    public init(
        startLine: Int,
        startByteColumn: Int,
        endLine: Int,
        endByteColumn: Int,
        newText: String
    ) {
        self.startLine = startLine
        self.startByteColumn = startByteColumn
        self.endLine = endLine
        self.endByteColumn = endByteColumn
        self.newText = newText
    }
}
