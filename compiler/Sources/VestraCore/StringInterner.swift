/// Compact handle for an interned identifier or string literal.
public struct SymNameID: Hashable, Sendable, Comparable, CustomStringConvertible {
    public let rawValue: UInt32

    public init(_ rawValue: UInt32) {
        self.rawValue = rawValue
    }

    public static func < (lhs: SymNameID, rhs: SymNameID) -> Bool {
        lhs.rawValue < rhs.rawValue
    }

    public var description: String { "sym#\(rawValue)" }
}

/// Deduplicates strings into dense `SymNameID` handles for O(1) comparison and hashing.
public final class StringInterner {
    private var strings: ContiguousArray<String> = []
    private var table: [String: SymNameID] = [:]

    public init() {}

    @discardableResult
    public func intern(_ string: String) -> SymNameID {
        if let existing = table[string] {
            return existing
        }
        let id = SymNameID(UInt32(strings.count))
        strings.append(string)
        table[string] = id
        return id
    }

    public func resolve(_ id: SymNameID) -> String {
        strings[Int(id.rawValue)]
    }

    public var count: Int { strings.count }
}
