import Foundation

/// A linked ELF shared object, read for what §13.3 asks of it.
enum SharedObject {
    /// The symbols that another image has to define. What is weak may be missing.
    static func undefined(in path: String) throws -> [String] {
        let bytes = [UInt8](try Data(contentsOf: URL(fileURLWithPath: path)))
        let unread = PIEImage.Refused(message: "the linker did not write a 64-bit little-endian ELF image")
        func number(_ at: Int, _ size: Int) throws -> Int {
            guard at >= 0, at + size <= bytes.count else { throw unread }
            return Int(truncatingIfNeeded: (0..<size).reduce(UInt64(0)) { $0 | UInt64(bytes[at + $1]) << (8 * $1) })
        }
        guard bytes.starts(with: [0x7f, 0x45, 0x4c, 0x46, 2, 1]) else { throw unread }
        let table = try number(40, 8), entry = try number(58, 2)
        var found: [String] = []
        for index in 0..<(try number(60, 2)) {
            let section = table + index * entry
            // The table of dynamic symbols, and that of its names.
            guard try number(section + 4, 4) == 11 else { continue }
            let start = try number(section + 24, 8), size = try number(section + 32, 8)
            let names = try number(table + (try number(section + 40, 4)) * entry + 24, 8)
            for at in stride(from: start + 24, to: start + size, by: 24) where try number(at + 6, 2) == 0 && bytes[at + 4] >> 4 != 2 {
                let first = names + (try number(at, 4))
                guard first < bytes.count, let end = bytes[first...].firstIndex(of: 0) else { throw unread }
                found.append(String(decoding: bytes[first..<end], as: UTF8.self))
            }
        }
        return found.sorted()
    }
}
