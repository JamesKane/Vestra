/// The bytes of a literal as written, with its escapes.
public func literalBytes(of text: String, quote: Character) -> [UInt8] {
    var body = Substring(text)
    if body.first == "b" { body = body.dropFirst() }
    if body.first == quote { body = body.dropFirst() }
    if body.last == quote { body = body.dropLast() }
    var out: [UInt8] = []
    var rest = body.utf8[...]
    while let byte = rest.popFirst() {
        guard byte == UInt8(ascii: "\\"), let next = rest.popFirst() else { out.append(byte); continue }
        switch next {
        case UInt8(ascii: "n"): out.append(10)
        case UInt8(ascii: "t"): out.append(9)
        case UInt8(ascii: "r"): out.append(13)
        case UInt8(ascii: "0"): out.append(0)
        case UInt8(ascii: "x"):
            let hex = String(decoding: rest.prefix(2), as: UTF8.self)
            rest = rest.dropFirst(2)
            out.append(UInt8(hex, radix: 16) ?? 0)
        case UInt8(ascii: "u"):
            let hex = rest.dropFirst().prefix { $0 != UInt8(ascii: "}") }
            rest = rest.dropFirst(hex.count + 2)
            let scalar = UInt32(String(decoding: hex, as: UTF8.self), radix: 16).flatMap(Unicode.Scalar.init)
            // A byte literal holds the one byte; a string holds the UTF-8.
            if let scalar {
                if quote == "'" { out.append(UInt8(truncatingIfNeeded: scalar.value)) }
                else { out += Array(String(Character(scalar)).utf8) }
            }
        default: out.append(next)
        }
    }
    return out
}
