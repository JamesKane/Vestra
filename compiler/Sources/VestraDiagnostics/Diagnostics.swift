import Foundation
import VestraCore

public enum DiagnosticSeverity: String, Sendable {
    case error
    case warning
    case note
}

/// Stable diagnostic tags matching `conformance/expect.tsv` and SPEC.md rules.
public enum DiagnosticTag: String, Sendable, CaseIterable {
    case syntax = "syntax"
    case ioError = "io-error"
    case closedModule = "closed-module"
    case notVisible = "not-visible"
    case noMember = "no-member"
    case typeMismatch = "type-mismatch"
    case invalidCast = "invalid-cast"
    case invalidOrdering = "invalid-ordering"
    case duplicateConformance = "duplicate-conformance"
    case useBeforeInit = "use-before-init"
    case duplicateMember = "duplicate-member"
    case unusedCapability = "unused-capability"
    case useAfterMove = "use-after-move"
    case copyOfMoveOnly = "copy-of-move-only"
    case movedWhileBorrowed = "moved-while-borrowed"
    case linearNotConsumed = "linear-not-consumed"
    case exclusivity = "exclusivity"
    case forbiddenCapability = "forbidden-capability"
    case interruptRow = "interrupt-row"
    case comptimeAssert = "comptime-assert"
    case noPanicViolation = "nopanic"
    case moveOutOfCapture = "move-out-of-capture"
    case moveOutOfBorrow = "move-out-of-borrow"
    case slotNotEmpty = "slot-not-empty"
    case viewEscapes = "view-escapes"
    case unimplemented = "unimplemented"
    case rowBound = "row-bound"
    case brandEscapes = "brand-escapes"
    case missingCapability = "missing-capability"
    case unreachable = "unreachable"
    case needsDisjoint = "needs-disjoint"
    case unusedResult = "unused-result"
    case deferredToCodegen = "deferred"
    case threadboundSuspend = "threadbound-suspend"
    case asmInSuspending = "asm-in-suspending"
    case suspendingRecursion = "suspending-recursion"
    case stackBudget = "stack-budget"
    case misalignedBorrow = "misaligned-borrow"
    case rowCapture = "row-capture"
    case notShareable = "not-shareable"
    case nonExhaustive = "non-exhaustive"
}

public struct DiagnosticLabel: Sendable, Hashable {
    public let span: SourceSpan
    public let message: String
    public let isPrimary: Bool

    public init(span: SourceSpan, message: String, isPrimary: Bool = false) {
        self.span = span
        self.message = message
        self.isPrimary = isPrimary
    }
}

public struct Diagnostic: Sendable, Hashable {
    public let severity: DiagnosticSeverity
    public let tag: DiagnosticTag
    public let message: String
    public let primarySpan: SourceSpan?
    public let labels: [DiagnosticLabel]

    public init(
        severity: DiagnosticSeverity,
        tag: DiagnosticTag,
        message: String,
        primarySpan: SourceSpan? = nil,
        labels: [DiagnosticLabel] = []
    ) {
        self.severity = severity
        self.tag = tag
        self.message = message
        self.primarySpan = primarySpan
        self.labels = labels
    }
}

/// Collects and renders structured diagnostics with stable `[<tag>]` codes.
public final class DiagnosticEngine {
    public private(set) var diagnostics: [Diagnostic] = []
    private var deferred: [Diagnostic] = []
    /// Set when code is generated next, which makes the checks that a
    /// `check` can only say it leaves for then.
    public var generatesCode = false

    /// An error that must not stop the passes that follow, so that a program's other
    /// mistakes are still found. `flushDeferred` adds these to `diagnostics`.
    public func deferError(_ tag: DiagnosticTag, _ message: String, at span: SourceSpan) {
        let count = diagnostics.count
        error(tag, message, at: span)
        if diagnostics.count > count { deferred.append(diagnostics.removeLast()) }
    }

    public func flushDeferred() {
        for diagnostic in deferred { emit(diagnostic) }
        deferred = []
    }

    public init() {}

    /// Takes what `other` has found, what it still defers included.
    public func absorb(_ other: DiagnosticEngine) {
        for diagnostic in other.diagnostics { emit(diagnostic) }
        deferred += other.deferred
    }

    /// Drops what was found from `count` on and says what something before it says.
    public func dropRepeats(from count: Int) {
        var seen = Set(diagnostics.prefix(count))
        let new = diagnostics.dropFirst(count).filter { seen.insert($0).inserted }
        truncate(to: count)
        diagnostics += new
    }

    public func removeAll(where unwanted: (Diagnostic) -> Bool) {
        diagnostics.removeAll(where: unwanted)
    }

    public func removeAll() {
        diagnostics = []
    }

    public func emit(_ diagnostic: Diagnostic) {
        if generatesCode && diagnostic.tag == .deferredToCodegen { return }
        // What is looked at twice is reported once.
        if diagnostics.contains(diagnostic) { return }
        diagnostics.append(diagnostic)
    }

    public func error(
        _ tag: DiagnosticTag,
        _ message: String,
        at span: SourceSpan? = nil,
        labels: [DiagnosticLabel] = []
    ) {
        emit(Diagnostic(
            severity: .error,
            tag: tag,
            message: message,
            primarySpan: span,
            labels: labels
        ))
    }

    public func warning(
        _ tag: DiagnosticTag,
        _ message: String,
        at span: SourceSpan? = nil,
        labels: [DiagnosticLabel] = []
    ) {
        emit(Diagnostic(
            severity: .warning,
            tag: tag,
            message: message,
            primarySpan: span,
            labels: labels
        ))
    }

    public var errorCount: Int { diagnostics.count { $0.severity == .error } }
    public var hasErrors: Bool {
        diagnostics.contains { $0.severity == .error }
    }

    /// Truncates recorded diagnostics back to `count` (used for speculative parsing rollback).
    public func truncate(to count: Int) {
        if count < diagnostics.count {
            diagnostics.removeSubrange(count..<diagnostics.count)
        }
    }

    /// How a diagnostic is written out: with its source line, or on one line,
    /// which costs a program that reads it less.
    public enum Format: String, Sendable { case long, short }
    public var format = Format(rawValue: ProcessInfo.processInfo.environment["VESTRAC_MESSAGE_FORMAT"] ?? "") ?? .long

    public func renderAll(using sources: SourceManager) -> String {
        // What is written out is what the run is remembered to have said.
        for diagnostic in diagnostics {
            let span = diagnostic.primarySpan
            let file = span.map { sources.file(for: $0.fileID) }
            RunLog.shared.found(
                severity: diagnostic.severity.rawValue, code: diagnostic.tag.rawValue, message: diagnostic.message,
                file: file?.path, line: span.map { file!.lineColumn(for: $0.start).line })
        }
        return diagnostics.map { render($0, using: sources) }.joined(separator: "\n")
    }

    public func render(_ diag: Diagnostic, using sources: SourceManager) -> String {
        let notes = notes(of: diag, using: sources)
        var out = "\(diag.severity.rawValue)[\(diag.tag.rawValue)]: \(diag.message)"
        if format == .short {
            // `file:line:col: severity[tag]: message | note line:col: message`
            var here = ""
            if let span = diag.primarySpan {
                let file = sources.file(for: span.fileID)
                let loc = file.lineColumn(for: span.start)
                here = file.path
                out = "\(here):\(loc.line):\(loc.column): \(out)"
            }
            for note in notes {
                let place = note.path == here ? "" : "\(note.path):"
                out += " | note \(place)\(note.line)\(note.column.map { ":\($0)" } ?? ""): \(note.message)"
            }
            return out.split(whereSeparator: \.isNewline).joined(separator: " ")
        }
        if let span = diag.primarySpan {
            let file = sources.file(for: span.fileID)
            let loc = file.lineColumn(for: span.start)
            let lineStr = file.lineText(line: loc.line)
            let lineNum = String(loc.line)
            let pad = String(repeating: " ", count: lineNum.count)
            let maxLineCarets = max(1, lineStr.utf8.count - max(0, loc.column - 1))
            let caretCount = max(1, min(Int(span.byteCount), maxLineCarets))
            let caretPad = String(repeating: " ", count: max(0, loc.column - 1))
            let carets = String(repeating: "^", count: caretCount)
            out += "\n\(pad) --> \(file.path):\(loc.line):\(loc.column)"
            out += "\n\(pad) |"
            out += "\n\(lineNum) | \(lineStr)"
            out += "\n\(pad) | \(caretPad)\(carets)"
        }
        for note in notes {
            out += "\n  note: \(note.message) (\(note.path):\(note.line)\(note.column.map { ":\($0)" } ?? ""))"
        }
        return out
    }

    private func notes(of diag: Diagnostic, using sources: SourceManager) -> [(message: String, path: String, line: Int, column: Int?)] {
        var notes: [(message: String, path: String, line: Int, column: Int?)] = []
        // A line that starts with `.` continues the one above (§3), which is
        // easy to miss when the member is not found.
        if diag.tag == .noMember, let span = diag.primarySpan {
            let file = sources.file(for: span.fileID)
            let first = file.lineColumn(for: span.start).line
            let last = file.lineColumn(for: max(span.start, span.end &- 1)).line
            let text = file.lineText(line: last).drop { $0 == " " || $0 == "\t" }
            if last > first && (text.hasPrefix(".") || text.hasPrefix("?.")) {
                notes.append(("line \(last) starts with `.`, so it continues the line above (§3); to begin a new statement there, put `;` before the `.`", file.path, last, nil))
            }
        }
        for label in diag.labels {
            let file = sources.file(for: label.span.fileID)
            let loc = file.lineColumn(for: label.span.start)
            notes.append((label.message, file.path, loc.line, loc.column))
        }
        return notes
    }
}
