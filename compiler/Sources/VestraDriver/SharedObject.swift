import Foundation

/// A linked ELF shared object, read for what §13.3 asks of it.
struct SharedObject {
    struct Relocation { var offset: Int, kind: String, symbol: String, addend: Int }

    private let bytes: [UInt8]
    private var sections: [(type: Int, offset: Int, size: Int, link: Int)] = []
    private let unread = PIEImage.Refused(message: "the linker did not write a 64-bit little-endian ELF image")

    init(path: String) throws {
        bytes = [UInt8](try Data(contentsOf: URL(fileURLWithPath: path)))
        guard bytes.starts(with: [0x7f, 0x45, 0x4c, 0x46, 2, 1]) else { throw unread }
        let table = try number(40, 8), entry = try number(58, 2)
        for index in 0..<(try number(60, 2)) {
            let at = table + index * entry
            sections.append((try number(at + 4, 4), try number(at + 24, 8), try number(at + 32, 8), try number(at + 40, 4)))
        }
    }

    private func number(_ at: Int, _ size: Int) throws -> Int {
        guard at >= 0, at + size <= bytes.count else { throw unread }
        return Int(truncatingIfNeeded: (0..<size).reduce(UInt64(0)) { $0 | UInt64(bytes[at + $1]) << (8 * $1) })
    }

    /// The name of the symbol at `at` in the table `section`.
    private func name(_ at: Int, _ section: (type: Int, offset: Int, size: Int, link: Int)) throws -> String {
        guard sections.indices.contains(section.link) else { throw unread }
        let first = sections[section.link].offset + (try number(at, 4))
        guard bytes.indices.contains(first), let end = bytes[first...].firstIndex(of: 0) else { throw unread }
        return String(decoding: bytes[first..<end], as: UTF8.self)
    }

    /// The symbols that another image has to define. What is weak may be missing.
    func undefined() throws -> [String] {
        var found: [String] = []
        for section in sections where section.type == 11 {
            for at in stride(from: section.offset + 24, to: section.offset + section.size, by: 24)
            where try number(at + 6, 2) == 0 && bytes[at + 4] >> 4 != 2 {
                found.append(try name(at, section))
            }
        }
        return found.sorted()
    }

    /// What the system has to apply, in the order of the file. Only these kinds
    /// are promised to it.
    func relocations() throws -> [Relocation] {
        let kinds: [Int: [Int: String]] = [
            62: [1: "64", 6: "GLOB_DAT", 7: "JUMP_SLOT", 8: "RELATIVE", 18: "TPOFF64"],
            183: [257: "ABS64", 1025: "GLOB_DAT", 1026: "JUMP_SLOT", 1027: "RELATIVE", 1030: "TLS_TPREL64"],
        ]
        guard let known = kinds[try number(18, 2)] else { throw PIEImage.Refused(message: "what a system loads is not built for this machine") }
        // `SHT_REL` and `SHT_RELR` are other forms, and 14 to 16 are initializers.
        if let bad = sections.first(where: { [9, 14, 15, 16, 19].contains($0.type) && $0.size > 0 }) {
            throw PIEImage.Refused(message: bad.type == 9 || bad.type == 19
                ? "the image has relocations that are not of the `Rela` form" : "the image has code that runs while it loads")
        }
        // The entry and the end that `_init` and `_fini` have, by their name alone.
        for section in sections where section.type == 6 {
            for at in stride(from: section.offset, to: section.offset + section.size, by: 16) where [12, 13].contains(try number(at, 8)) {
                throw PIEImage.Refused(message: "the image has code that runs while it loads")
            }
        }
        var found: [Relocation] = []
        for section in sections where section.type == 4 {
            for at in stride(from: section.offset, to: section.offset + section.size, by: 24) {
                let type = try number(at + 8, 4), index = try number(at + 12, 4)
                guard let kind = known[type] else {
                    throw PIEImage.Refused(message: "the image has a relocation of type \(type), which no system is asked to apply")
                }
                let table = sections.indices.contains(section.link) ? sections[section.link] : section
                found.append(.init(
                    offset: try number(at, 8), kind: kind, symbol: index == 0 ? "" : try name(table.offset + index * 24, table),
                    addend: try number(at + 16, 8)))
            }
        }
        return found
    }
}
