import Foundation
import VestraCore

/// Character offset encoding negotiated with the LSP client.
public enum PositionEncoding: String, Equatable, Sendable {
    case utf16 = "utf-16"
    case utf8 = "utf-8"
}

/// 0-based line and character offset in an LSP document.
public struct LSPPosition: Equatable, Sendable {
    public let line: Int
    public let character: Int

    public init(line: Int, character: Int) {
        self.line = line
        self.character = character
    }

    public var json: JSONValue {
        .object([
            "line": .int(line),
            "character": .int(character),
        ])
    }

    public static func from(_ value: JSONValue?) -> LSPPosition? {
        guard let line = value?["line"]?.intValue,
              let character = value?["character"]?.intValue
        else { return nil }
        return LSPPosition(line: line, character: character)
    }
}

/// Half-open range `[start, end)` in an LSP document.
public struct LSPRange: Equatable, Sendable {
    public let start: LSPPosition
    public let end: LSPPosition

    public init(start: LSPPosition, end: LSPPosition) {
        self.start = start
        self.end = end
    }

    public var json: JSONValue {
        .object([
            "start": start.json,
            "end": end.json,
        ])
    }

    public static func from(_ value: JSONValue?) -> LSPRange? {
        guard let start = LSPPosition.from(value?["start"]),
              let end = LSPPosition.from(value?["end"])
        else { return nil }
        return LSPRange(start: start, end: end)
    }
}

/// Maps between UTF-8 byte offsets and LSP `(line, character)` coordinates (UTF-16 or UTF-8).
public struct DocumentIndex: Sendable {
    public let bytes: ContiguousArray<UInt8>
    /// Byte offset where each 0-based line begins.
    public let lineStarts: ContiguousArray<Int>

    public init(text: String) {
        let utf8 = ContiguousArray(text.utf8)
        self.bytes = utf8
        var starts: ContiguousArray<Int> = [0]
        starts.reserveCapacity(max(16, utf8.count / 40))
        for i in 0..<utf8.count where utf8[i] == 0x0A {
            starts.append(i + 1)
        }
        self.lineStarts = starts
    }

    public var lineCount: Int { lineStarts.count }

    /// Converts a UTF-8 byte offset into an LSP `LSPPosition`.
    public func position(forByteOffset byteOffset: Int, encoding: PositionEncoding) -> LSPPosition {
        let clamped = max(0, min(byteOffset, bytes.count))
        var lo = 0
        var hi = lineStarts.count - 1
        while lo < hi {
            let mid = (lo + hi + 1) / 2
            if lineStarts[mid] <= clamped {
                lo = mid
            } else {
                hi = mid - 1
            }
        }
        let lineStart = lineStarts[lo]
        let charOffset = characterOffset(fromByteStart: lineStart, toByteEnd: clamped, encoding: encoding)
        return LSPPosition(line: lo, character: charOffset)
    }

    /// Converts a `(0-based line, UTF-8 byte column within line)` pair to an `LSPPosition`.
    public func position(line: Int, byteColumn: Int, encoding: PositionEncoding) -> LSPPosition {
        guard !lineStarts.isEmpty else { return LSPPosition(line: 0, character: 0) }
        let clampedLine = max(0, min(line, lineStarts.count - 1))
        let lineStart = lineStarts[clampedLine]
        let lineEnd = lineEndByteOffset(line: clampedLine)
        let target = max(lineStart, min(lineStart + max(0, byteColumn), lineEnd))
        let charOffset = characterOffset(fromByteStart: lineStart, toByteEnd: target, encoding: encoding)
        return LSPPosition(line: clampedLine, character: charOffset)
    }

    /// Converts a `SourceSpan` to an `LSPRange`.
    public func range(for span: SourceSpan, encoding: PositionEncoding) -> LSPRange {
        let start = position(forByteOffset: Int(span.start), encoding: encoding)
        let end = position(forByteOffset: Int(span.end), encoding: encoding)
        return LSPRange(start: start, end: end)
    }

    /// Converts an `LSPPosition` into a UTF-8 byte offset within the document.
    public func byteOffset(for position: LSPPosition, encoding: PositionEncoding) -> Int {
        if position.line < 0 { return 0 }
        if position.line >= lineStarts.count { return bytes.count }

        let lineStart = lineStarts[position.line]
        let lineEnd = lineEndByteOffset(line: position.line)
        if position.character <= 0 { return lineStart }

        switch encoding {
        case .utf8:
            return min(lineStart + position.character, lineEnd)
        case .utf16:
            let slice = String(decoding: bytes[lineStart..<lineEnd], as: UTF8.self)
            var utf16Count = 0
            var utf8Count = 0
            for scalar in slice.unicodeScalars {
                let units = scalar.utf16.count
                if utf16Count + units > position.character {
                    break
                }
                utf16Count += units
                utf8Count += scalar.utf8.count
            }
            return min(lineStart + utf8Count, lineEnd)
        }
    }

    /// Applies an incremental or full LSP `TextDocumentContentChangeEvent` to `text`.
    public static func applyChange(
        to text: String,
        range: LSPRange?,
        newText: String,
        encoding: PositionEncoding
    ) -> String {
        guard let range else {
            return newText
        }
        let index = DocumentIndex(text: text)
        let startByte = index.byteOffset(for: range.start, encoding: encoding)
        let endByte = max(startByte, index.byteOffset(for: range.end, encoding: encoding))
        var updated = ContiguousArray<UInt8>()
        updated.reserveCapacity(index.bytes.count - (endByte - startByte) + newText.utf8.count)
        updated.append(contentsOf: index.bytes[0..<startByte])
        updated.append(contentsOf: newText.utf8)
        updated.append(contentsOf: index.bytes[endByte..<index.bytes.count])
        return String(decoding: updated, as: UTF8.self)
    }

    private func lineEndByteOffset(line: Int) -> Int {
        var end = (line + 1 < lineStarts.count) ? lineStarts[line + 1] : bytes.count
        if end > lineStarts[line] && bytes[end - 1] == 0x0A {
            end -= 1
        }
        if end > lineStarts[line] && bytes[end - 1] == 0x0D {
            end -= 1
        }
        return end
    }

    private func characterOffset(fromByteStart start: Int, toByteEnd end: Int, encoding: PositionEncoding) -> Int {
        if end <= start { return 0 }
        switch encoding {
        case .utf8:
            return end - start
        case .utf16:
            let slice = String(decoding: bytes[start..<end], as: UTF8.self)
            return slice.utf16.count
        }
    }
}

/// Converts a `file://` URI into a local filesystem path, or returns `nil` for non-file URIs.
public func filePath(fromURI uri: String) -> String? {
    guard let url = URL(string: uri), url.isFileURL else {
        return nil
    }
    return url.path
}
