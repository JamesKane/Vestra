import Foundation

/// Compact handle identifying a loaded source file in `SourceManager`.
public struct FileID: Hashable, Sendable, Comparable, CustomStringConvertible {
    public let rawValue: UInt32

    public init(_ rawValue: UInt32) {
        self.rawValue = rawValue
    }

    public static func < (lhs: FileID, rhs: FileID) -> Bool {
        lhs.rawValue < rhs.rawValue
    }

    public var description: String { "file#\(rawValue)" }
}

/// Half-open UTF-8 byte range `[start, end)` within a single source file.
public struct SourceSpan: Hashable, Sendable {
    public let fileID: FileID
    public let start: UInt32
    public let end: UInt32

    public init(fileID: FileID, start: UInt32, end: UInt32) {
        self.fileID = fileID
        self.start = start
        self.end = end
    }

    public static func point(fileID: FileID, offset: UInt32) -> SourceSpan {
        SourceSpan(fileID: fileID, start: offset, end: offset)
    }

    public func merged(with other: SourceSpan) -> SourceSpan {
        precondition(fileID == other.fileID, "Cannot merge spans from different files")
        return SourceSpan(
            fileID: fileID,
            start: min(start, other.start),
            end: max(end, other.end)
        )
    }

    public var byteCount: UInt32 {
        end >= start ? (end - start) : 0
    }
}

/// 1-based line and column location in a source file.
public struct LineColumn: Hashable, Sendable, CustomStringConvertible {
    public let line: Int
    public let column: Int

    public init(line: Int, column: Int) {
        self.line = line
        self.column = column
    }

    public var description: String { "\(line):\(column)" }
}

/// Immutable UTF-8 source buffer with precomputed line-start byte offsets.
public struct SourceFile: Sendable {
    public let id: FileID
    public let path: String
    public let bytes: ContiguousArray<UInt8>
    private let lineStarts: ContiguousArray<UInt32>

    public init(id: FileID, path: String, content: String) {
        self.id = id
        self.path = path
        let utf8 = ContiguousArray(content.utf8)
        self.bytes = utf8
        var starts: ContiguousArray<UInt32> = [0]
        starts.reserveCapacity(max(16, utf8.count / 40))
        for i in 0..<utf8.count where utf8[i] == 0x0A { // '\n'
            starts.append(UInt32(i + 1))
        }
        self.lineStarts = starts
    }

    /// Returns 1-based `(line, column)` for a UTF-8 byte offset using binary search.
    public func lineColumn(for byteOffset: UInt32) -> LineColumn {
        let clamped = min(byteOffset, UInt32(bytes.count))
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
        return LineColumn(line: lo + 1, column: Int(clamped - lineStart) + 1)
    }

    /// Returns the text of a 1-based line without its trailing newline.
    public func lineText(line oneBasedLine: Int) -> String {
        let index = oneBasedLine - 1
        guard index >= 0 && index < lineStarts.count else { return "" }
        let start = Int(lineStarts[index])
        var end = (index + 1 < lineStarts.count) ? Int(lineStarts[index + 1]) : bytes.count
        if end > start && bytes[end - 1] == 0x0A { end -= 1 }
        if end > start && bytes[end - 1] == 0x0D { end -= 1 }
        return String(decoding: bytes[start..<end], as: UTF8.self)
    }
}

/// Manages all loaded source files for a compilation session.
public final class SourceManager {
    private var files: ContiguousArray<SourceFile> = []
    private var pathToID: [String: FileID] = [:]

    public init() {}

    @discardableResult
    public func addFile(path: String, content: String) -> FileID {
        let id = FileID(UInt32(files.count))
        let file = SourceFile(id: id, path: path, content: content)
        files.append(file)
        pathToID[path] = id
        RunLog.shared.read(path)
        return id
    }

    @discardableResult
    public func loadFile(at path: String) throws -> FileID {
        let normalized = URL(fileURLWithPath: path).standardizedFileURL.path
        if let existing = pathToID[normalized] {
            return existing
        }
        let content = try String(contentsOfFile: normalized, encoding: .utf8)
        return addFile(path: normalized, content: content)
    }

    public func file(for id: FileID) -> SourceFile {
        files[Int(id.rawValue)]
    }

    public var count: Int { files.count }
}
