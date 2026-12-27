/// A reader of TOML 1.0, for the package manifest (SPEC §13.2).
public struct TOMLValue: Sendable {
    public indirect enum Kind: Sendable {
        case string(String)
        case integer(Int64)
        case float(Double)
        case boolean(Bool)
        case datetime(String)
        case array([TOMLValue])
        case table(TOMLTable)
    }
    public var kind: Kind
    /// The offset in the document, in UTF-8 bytes, of what introduced the value.
    public var offset: Int
}

/// Keys in the order they were written.
public struct TOMLTable: Sendable {
    public private(set) var keys: [String] = []
    private var values: [String: TOMLValue] = [:]

    public init() {}

    public subscript(key: String) -> TOMLValue? {
        get { values[key] }
        set {
            if values[key] == nil && newValue != nil { keys.append(key) }
            values[key] = newValue
        }
    }
}

public struct TOMLError: Error, Sendable {
    public let message: String
    public let offset: Int
}

public enum TOML {
    public static func parse(_ text: String) throws -> TOMLTable {
        var parser = TOMLParser(bytes: Array(text.utf8))
        return try parser.document()
    }
}

/// A table while it is being read, which remembers how it came to be.
private final class Node {
    enum Origin { case implicit, header, dotted, inline }
    var keys: [String] = []
    var entries: [String: Entry] = [:]
    var origin: Origin
    let offset: Int
    init(_ origin: Origin, _ offset: Int) {
        self.origin = origin
        self.offset = offset
    }

    enum Entry {
        case value(TOMLValue)
        case table(Node)
        case tables([Node])
    }

    func add(_ key: String, _ entry: Entry) {
        if entries[key] == nil { keys.append(key) }
        entries[key] = entry
    }

    func frozen() -> TOMLTable {
        var table = TOMLTable()
        for key in keys {
            switch entries[key]! {
            case .value(let value): table[key] = value
            case .table(let node): table[key] = TOMLValue(kind: .table(node.frozen()), offset: node.offset)
            case .tables(let nodes):
                let each = nodes.map { TOMLValue(kind: .table($0.frozen()), offset: $0.offset) }
                table[key] = TOMLValue(kind: .array(each), offset: nodes[0].offset)
            }
        }
        return table
    }
}

private struct TOMLParser {
    let bytes: [UInt8]
    var index = 0
    var depth = 0

    var current: UInt8 { index < bytes.count ? bytes[index] : 0 }
    var atEnd: Bool { index >= bytes.count }
    func peek(_ ahead: Int) -> UInt8 { index + ahead < bytes.count ? bytes[index + ahead] : 0 }
    func fail(_ message: String) -> TOMLError { TOMLError(message: message, offset: min(index, max(bytes.count - 1, 0))) }

    mutating func eat(_ c: Character) -> Bool {
        guard !atEnd, current == c.asciiValue else { return false }
        index += 1
        return true
    }

    mutating func skipSpace() {
        while current == 32 || current == 9 { index += 1 }
    }

    mutating func skipComment() throws {
        guard current == 35 else { return }
        while !atEnd && current != 10 && !(current == 13 && peek(1) == 10) {
            if (current < 32 && current != 9) || current == 127 { throw fail("a control character in a comment") }
            index += 1
        }
    }

    /// Space, comments and newlines, as between the items of an array.
    mutating func skipBlank() throws {
        while true {
            skipSpace()
            try skipComment()
            if current == 10 || (current == 13 && peek(1) == 10) { index += current == 13 ? 2 : 1 } else { return }
        }
    }

    mutating func endLine() throws {
        skipSpace()
        try skipComment()
        if atEnd { return }
        if current == 10 { index += 1 } else if current == 13 && peek(1) == 10 { index += 2 } else { throw fail("expected the end of the line") }
    }

    mutating func document() throws -> TOMLTable {
        let root = Node(.header, 0)
        var table = root
        while true {
            try skipBlank()
            if atEnd { break }
            if current == 91 {
                let start = index
                index += 1
                let isArray = eat("[")
                let path = try key()
                guard eat("]"), !isArray || eat("]") else { throw fail("expected `]`") }
                table = try open(path, in: root, array: isArray, at: start)
            } else {
                try keyValue(into: table, at: index)
            }
            try endLine()
        }
        return root.frozen()
    }

    /// The table a header names.
    func open(_ path: [String], in root: Node, array: Bool, at offset: Int) throws -> Node {
        var node = root
        for part in path.dropLast() {
            switch node.entries[part] {
            case nil:
                let next = Node(.implicit, offset)
                node.add(part, .table(next))
                node = next
            case .table(let next) where next.origin != .inline: node = next
            case .tables(let all): node = all[all.count - 1]
            default: throw TOMLError(message: "`\(part)` is not a table that can be added to", offset: offset)
            }
        }
        let last = path[path.count - 1]
        let fresh = Node(.header, offset)
        switch node.entries[last] {
        case nil:
            node.add(last, array ? .tables([fresh]) : .table(fresh))
            return fresh
        case .tables(let all) where array:
            node.add(last, .tables(all + [fresh]))
            return fresh
        case .table(let had) where !array && had.origin == .implicit:
            had.origin = .header
            return had
        default:
            throw TOMLError(message: "`\(path.joined(separator: "."))` is defined twice", offset: offset)
        }
    }

    mutating func keyValue(into table: Node, at offset: Int) throws {
        let path = try key()
        guard eat("=") else { throw fail("expected `=`") }
        skipSpace()
        var node = table
        for part in path.dropLast() {
            switch node.entries[part] {
            case nil:
                let next = Node(.dotted, offset)
                node.add(part, .table(next))
                node = next
            case .table(let next) where next.origin == .dotted || next.origin == .implicit:
                next.origin = .dotted
                node = next
            default:
                throw TOMLError(message: "`\(part)` is not a table that can be added to", offset: offset)
            }
        }
        let last = path[path.count - 1]
        guard node.entries[last] == nil else {
            throw TOMLError(message: "`\(path.joined(separator: "."))` is defined twice", offset: offset)
        }
        node.add(last, .value(try value(at: offset)))
    }

    mutating func key() throws -> [String] {
        var parts: [String] = []
        repeat {
            skipSpace()
            if current == 34 || current == 39 {
                if peek(1) == current && peek(2) == current { throw fail("a key is not a multi-line string") }
                parts.append(try string())
            } else {
                let start = index
                while isBare(current) { index += 1 }
                if start == index { throw fail("expected a key") }
                parts.append(String(decoding: bytes[start..<index], as: UTF8.self))
            }
            skipSpace()
        } while eat(".")
        return parts
    }

    func isBare(_ c: UInt8) -> Bool {
        (c >= 65 && c <= 90) || (c >= 97 && c <= 122) || (c >= 48 && c <= 57) || c == 45 || c == 95
    }

    mutating func value(at offset: Int) throws -> TOMLValue {
        depth += 1
        defer { depth -= 1 }
        if depth > 100 { throw fail("nested too deeply") }
        switch current {
        case 34, 39:
            return TOMLValue(kind: .string(try string()), offset: offset)
        case 91:
            index += 1
            var items: [TOMLValue] = []
            while true {
                try skipBlank()
                if eat("]") { break }
                items.append(try value(at: index))
                try skipBlank()
                if eat("]") { break }
                guard eat(",") else { throw fail("expected `,` or `]`") }
            }
            return TOMLValue(kind: .array(items), offset: offset)
        case 123:
            index += 1
            let node = Node(.inline, offset)
            skipSpace()
            if !eat("}") {
                repeat {
                    skipSpace()
                    try keyValue(into: node, at: index)
                    skipSpace()
                } while eat(",")
                guard eat("}") else { throw fail("expected `,` or `}`") }
            }
            return TOMLValue(kind: .table(node.frozen()), offset: offset)
        default:
            return TOMLValue(kind: try scalar(), offset: offset)
        }
    }

    mutating func string() throws -> String {
        let quote = current
        let multiline = peek(1) == quote && peek(2) == quote
        index += multiline ? 3 : 1
        if multiline {
            if current == 10 { index += 1 } else if current == 13 && peek(1) == 10 { index += 2 }
        }
        var out: [UInt8] = []
        while true {
            if atEnd { throw fail("a string is not closed") }
            let c = current
            if c == quote {
                if !multiline { index += 1; break }
                var count = 0
                while current == quote && count < 5 { index += 1; count += 1 }
                if count >= 3 {
                    out += Array(repeating: quote, count: count - 3)
                    break
                }
                out += Array(repeating: quote, count: count)
                continue
            }
            if c == 92 && quote == 34 {
                index += 1
                try escape(into: &out, multiline: multiline)
                continue
            }
            if c == 10 || (c == 13 && peek(1) == 10) {
                if !multiline { throw fail("a string is not closed") }
            } else if (c < 32 && c != 9) || c == 127 {
                throw fail("a control character in a string")
            }
            out.append(c)
            index += 1
        }
        return String(decoding: out, as: UTF8.self)
    }

    mutating func escape(into out: inout [UInt8], multiline: Bool) throws {
        let c = current
        index += 1
        switch c {
        case 98: out.append(8)
        case 116: out.append(9)
        case 110: out.append(10)
        case 102: out.append(12)
        case 114: out.append(13)
        case 34: out.append(34)
        case 92: out.append(92)
        case 117, 85:
            let length = c == 117 ? 4 : 8
            guard index + length <= bytes.count, bytes[index..<index + length].allSatisfy({ Character(Unicode.Scalar($0)).isHexDigit }),
                  let code = UInt32(String(decoding: bytes[index..<index + length], as: UTF8.self), radix: 16),
                  let scalar = Unicode.Scalar(code) else { throw fail("not a Unicode scalar value") }
            index += length
            out += Array(String(Character(scalar)).utf8)
        case 32, 9, 10, 13:
            // A line-ending backslash trims the blanks that follow.
            guard multiline else { throw fail("an unknown escape") }
            index -= 1
            var sawNewline = false
            while current == 32 || current == 9 || current == 10 || current == 13 {
                if current == 10 { sawNewline = true }
                index += 1
            }
            guard sawNewline else { throw fail("an unknown escape") }
        default:
            throw fail("an unknown escape")
        }
    }

    mutating func scalar() throws -> TOMLValue.Kind {
        let start = index
        while !atEnd && ![32, 9, 10, 13, 35, 44, 93, 125].contains(current) { index += 1 }
        // A date and a time may be joined by a space.
        if index - start == 10 && current == 32 && peek(1) >= 48 && peek(1) <= 57 && bytes[start + 4] == 45 {
            index += 1
            while !atEnd && ![32, 9, 10, 13, 35, 44, 93, 125].contains(current) { index += 1 }
        }
        let word = String(decoding: bytes[start..<index], as: UTF8.self)
        if word == "true" { return .boolean(true) }
        if word == "false" { return .boolean(false) }
        if let n = integer(word) { return .integer(n) }
        if let x = float(word) { return .float(x) }
        if isDatetime(word) { return .datetime(word) }
        index = start
        throw fail("not a value")
    }

    /// `digits` with single underscores between them.
    func grouped(_ digits: Substring, radix: Int) -> String? {
        let groups = digits.split(separator: "_", omittingEmptySubsequences: false)
        guard groups.allSatisfy({ !$0.isEmpty && $0.allSatisfy { $0.hexDigitValue.map { $0 < radix } ?? false } }) else { return nil }
        return groups.joined()
    }

    func integer(_ word: String) -> Int64? {
        for (prefix, radix) in [("0x", 16), ("0o", 8), ("0b", 2)] where word.hasPrefix(prefix) {
            return grouped(word.dropFirst(2), radix: radix).flatMap { Int64($0, radix: radix) }
        }
        let signed = word.first == "+" || word.first == "-"
        guard let digits = grouped(word.dropFirst(signed ? 1 : 0), radix: 10), digits == "0" || digits.first != "0" else { return nil }
        return Int64((word.first == "-" ? "-" : "") + digits)
    }

    func float(_ word: String) -> Double? {
        var body = Substring(word)
        let negative = body.first == "-"
        if body.first == "+" || negative { body = body.dropFirst() }
        if body == "inf" { return negative ? -.infinity : .infinity }
        if body == "nan" { return .nan }
        let exponent = body.split(separator: "e", maxSplits: 1, omittingEmptySubsequences: false)
        let parts = exponent.count == 2 ? exponent : body.split(separator: "E", maxSplits: 1, omittingEmptySubsequences: false)
        let mantissa = parts[0].split(separator: ".", maxSplits: 1, omittingEmptySubsequences: false)
        guard parts.count == 2 || mantissa.count == 2,
              let whole = grouped(mantissa[0], radix: 10), whole == "0" || whole.first != "0",
              mantissa.count == 1 || grouped(mantissa[1], radix: 10) != nil else { return nil }
        if parts.count == 2 {
            var power = parts[1]
            if power.first == "+" || power.first == "-" { power = power.dropFirst() }
            guard grouped(power, radix: 10) != nil else { return nil }
        }
        return Double(word.filter { $0 != "_" })
    }

    func isDatetime(_ word: String) -> Bool {
        let date = #/\d{4}-(0[1-9]|1[0-2])-(0[1-9]|[12]\d|3[01])/#
        let time = #/([01]\d|2[0-3]):[0-5]\d:([0-5]\d|60)(\.\d+)?/#
        let zone = #/([Zz]|[+-]([01]\d|2[0-3]):[0-5]\d)/#
        if word.wholeMatch(of: date) != nil || word.wholeMatch(of: time) != nil { return true }
        guard let head = word.prefixMatch(of: date) else { return false }
        var rest = word[head.range.upperBound...]
        guard let separator = rest.first, "Tt ".contains(separator) else { return false }
        rest = rest.dropFirst()
        guard let at = rest.prefixMatch(of: time) else { return false }
        rest = rest[at.range.upperBound...]
        return rest.isEmpty || rest.wholeMatch(of: zone) != nil
    }
}
