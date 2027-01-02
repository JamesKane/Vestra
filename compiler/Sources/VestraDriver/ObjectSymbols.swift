import Foundation

/// The names that a 64-bit little-endian object file defines for others, other
/// than weakly.
struct ObjectSymbols {
    var shown: Set<String> = []
    /// Those that no other image can see.
    var hidden: Set<String> = []

    /// `nil` for a file that is not read here. An archive has no names of its own:
    /// one that it defines again is an error of the linker.
    static func defined(in path: String) -> ObjectSymbols? {
        guard let data = FileManager.default.contents(atPath: path) else { return nil }
        let bytes = [UInt8](data)
        func number(_ at: Int, _ size: Int) -> Int {
            guard at >= 0, size <= bytes.count, at <= bytes.count - size else { return 0 }
            return Int(truncatingIfNeeded: (0..<size).reduce(UInt64(0)) { $0 | UInt64(bytes[at + $1]) << (8 * $1) })
        }
        func text(_ at: Int) -> String? {
            guard bytes.indices.contains(at), let end = bytes[at...].firstIndex(of: 0) else { return nil }
            return String(decoding: bytes[at..<end], as: UTF8.self)
        }
        // An offset that a broken file gives may be anything, and `number` looks at it.
        var found = ObjectSymbols()
        if bytes.starts(with: Array("!<arch>\n".utf8)) { return found }
        if bytes.starts(with: [0x7f, 0x45, 0x4c, 0x46, 2, 1]) {
            let table = number(40, 8), entry = number(58, 2)
            // With more than fit, the first section has the number.
            let count = number(60, 2) == 0 ? number(table &+ 32, 8) : number(60, 2)
            guard count >= 0, count <= bytes.count / 64 else { return nil }
            for index in 0..<count {
                let at = table &+ index &* entry
                guard number(at &+ 4, 4) == 2 else { continue }
                let first = number(at &+ 24, 8), names = number(table &+ number(at &+ 40, 4) &* entry &+ 24, 8)
                for symbol in 0..<max(0, min(number(at &+ 32, 8), bytes.count)) / 24 {
                    let one = first &+ symbol &* 24
                    // `STB_GLOBAL`, and in a section or common.
                    if number(one &+ 4, 1) >> 4 == 1, number(one &+ 6, 2) != 0, let name = text(names &+ number(one, 4)) {
                        if [1, 2].contains(number(one &+ 5, 1) & 3) { found.hidden.insert(name) } else { found.shown.insert(name) }
                    }
                }
            }
        } else if number(0, 4) == 0xfeed_facf {
            var at = 32
            for _ in 0..<min(number(16, 4), bytes.count / 8) {
                if number(at, 4) == 2 {
                    let first = number(at + 8, 4), names = number(at + 16, 4)
                    for symbol in 0..<min(number(at + 12, 4), bytes.count / 16) {
                        let one = first + symbol * 16
                        let type = number(one + 4, 1)
                        // External, no debugging entry, and in a section, absolute or common; not `N_WEAK_DEF`.
                        let isDefined = type & 0x0e != 0 || number(one + 8, 8) != 0
                        if type & 0xe0 == 0, type & 1 == 1, isDefined, number(one + 6, 2) & 0x80 == 0,
                           let name = text(names + number(one, 4)), name.hasPrefix("_") {
                            if type & 0x10 != 0 { found.hidden.insert(String(name.dropFirst())) } else { found.shown.insert(String(name.dropFirst())) }
                        }
                    }
                }
                at += max(number(at + 4, 4), 8)
            }
        } else {
            return nil
        }
        return found
    }
}
