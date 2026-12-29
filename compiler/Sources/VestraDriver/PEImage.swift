import Foundation

/// A linked UEFI application, read to hold it to §13.2: the firmware applies
/// base relocations of whole 64-bit addresses and the image needs no other.
enum PEImage {
    struct Refused: Error { var message: String }

    static func check(path: String) throws {
        let bytes = [UInt8](try Data(contentsOf: URL(fileURLWithPath: path)))
        func number(_ at: Int, _ size: Int) throws -> Int {
            guard at >= 0, at + size <= bytes.count else { throw Refused(message: "the image cannot be read") }
            return (0..<size).reduce(0) { $0 | Int(bytes[at + $1]) << (8 * $1) }
        }
        let header = try number(0x3c, 4)
        guard try number(header, 4) == 0x4550, try number(header + 24, 2) == 0x20b else {
            throw Refused(message: "the linker did not write a PE32+ image")
        }
        let sections = try number(header + 6, 2), optional = try number(header + 20, 2)
        // The sixth data directory is that of the base relocations.
        let directory = header + 24 + 112 + 5 * 8
        let address = try number(directory, 4), size = try number(directory + 4, 4)
        if size == 0 { return }
        var found: Int? = nil
        for index in 0..<sections {
            let at = header + 24 + optional + index * 40
            let start = try number(at + 12, 4)
            let length = try number(at + 16, 4)
            if address >= start && address < start + length {
                found = try number(at + 20, 4) + address - start
            }
        }
        guard var block = found else { throw Refused(message: "the base relocations are in no section") }
        let end = block + size
        while block < end {
            let length = try number(block + 4, 4)
            guard length >= 8 else { throw Refused(message: "the base relocations cannot be read") }
            for at in stride(from: block + 8, to: block + length, by: 2) {
                // `ABSOLUTE`, which only pads, and `DIR64`.
                let kind = try number(at, 2) >> 12
                guard kind == 0 || kind == 10 else {
                    throw Refused(message: "the image has a base relocation of type \(kind), and only those of 64-bit addresses are applied")
                }
            }
            block += length
        }
    }
}
