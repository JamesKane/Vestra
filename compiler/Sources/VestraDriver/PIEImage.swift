import Foundation

/// A linked position-independent image, read to hold it to §13.2.
struct PIEImage {
    struct Refused: Error { var message: String }
    var records: [(offset: UInt64, addend: UInt64)] = []

    /// Where no `linker-script` says otherwise. The records stand between the
    /// symbols the program reads them by.
    static let script = """
    SECTIONS
    {
        . = 0;
        __vestra_image_start = .;
        .text : { KEEP(*(.text.boot)) *(.text*) }
        .rodata : ALIGN(16) { *(.rodata*) }
        .rela.dyn : ALIGN(8) { __vestra_rela_start = .; *(.rela*) __vestra_rela_end = .; }
        .data : ALIGN(16) { *(.data.rel.ro*) *(.data*) }
        .got : ALIGN(8) { *(.got*) }
        .bss : ALIGN(16) { *(.bss*) *(COMMON) }
    }

    """

    /// The same for an image that a system maps, or that is the system: what has
    /// other rights begins on another page (§13.3). The alignment is between
    /// the sections, as an empty one is left out with its own.
    static let pagedScript = """
    SECTIONS
    {
        . = 0;
        __vestra_image_start = .;
        .text : { KEEP(*(.text.boot)) *(.text*) }
        . = ALIGN(4096);
        .rodata : { *(.rodata*) }
        .rela.dyn : ALIGN(8) { __vestra_rela_start = .; *(.rela*) __vestra_rela_end = .; }
        .dynsym : ALIGN(8) { *(.dynsym) }
        .hash : ALIGN(8) { *(.hash) }
        .dynstr : { *(.dynstr) }
        . = ALIGN(4096);
        .data : { *(.data.rel.ro*) *(.data*) }
        .tdata : ALIGN(16) { *(.tdata*) }
        .tbss : { *(.tbss*) }
        .dynamic : ALIGN(8) { *(.dynamic) }
        .got : ALIGN(8) { *(.got*) }
        .bss : ALIGN(16) { *(.bss*) *(COMMON) }
    }

    """

    init(path: String) throws {
        let bytes = [UInt8](try Data(contentsOf: URL(fileURLWithPath: path)))
        func number(_ at: Int, _ size: Int) throws -> UInt64 {
            guard at >= 0, at + size <= bytes.count else { throw Refused(message: "the image cannot be read") }
            return (0..<size).reduce(0) { $0 | UInt64(bytes[at + $1]) << (8 * $1) }
        }
        guard bytes.count > 64, bytes.starts(with: [0x7f, 0x45, 0x4c, 0x46, 2, 1]) else {
            throw Refused(message: "the linker did not write a 64-bit little-endian ELF image")
        }
        // R_X86_64_RELATIVE, R_AARCH64_RELATIVE and R_RISCV_RELATIVE.
        let relative: [UInt64: UInt64] = [62: 8, 183: 1027, 243: 3]
        guard let wanted = relative[try number(18, 2)] else { throw Refused(message: "`pie` is not built for this machine") }

        let segments = try number(32, 8), segmentSize = Int(try number(54, 2))
        var lowest = UInt64.max
        for index in 0..<Int(try number(56, 2)) {
            let at = Int(segments) + index * segmentSize
            if try number(at, 4) == 1 { lowest = min(lowest, try number(at + 16, 8)) }
        }
        let moved = "a `pie` image is linked at address 0, and its `linker-script` moves it"
        guard lowest == 0 else { throw Refused(message: moved) }

        let table = Int(try number(40, 8)), entrySize = Int(try number(58, 2)), count = Int(try number(60, 2))
        var sections: [(type: UInt64, address: UInt64, offset: Int, size: Int, link: Int)] = []
        for index in 0..<count {
            let at = table + index * entrySize
            sections.append((
                try number(at + 4, 4), try number(at + 16, 8), Int(try number(at + 24, 8)),
                Int(try number(at + 32, 8)), Int(try number(at + 40, 4))))
        }
        var symbols: [String: UInt64] = [:]
        for section in sections where section.type == 2 {
            let names = sections[section.link]
            for at in stride(from: section.offset, to: section.offset + section.size, by: 24) {
                var index = names.offset + Int(try number(at, 4))
                var name: [UInt8] = []
                while index < bytes.count && bytes[index] != 0 { name.append(bytes[index]); index += 1 }
                if try number(at + 6, 2) != 0 { symbols[String(decoding: name, as: UTF8.self)] = try number(at + 8, 8) }
            }
        }
        // `SHT_REL` and `SHT_RELR` are other forms.
        if sections.contains(where: { ($0.type == 9 || $0.type == 19) && $0.size > 0 }) {
            throw Refused(message: "the image has relocations that are not of the `Rela` form")
        }
        var runs: [(start: UInt64, end: UInt64)] = []
        for section in sections where section.type == 4 && section.size > 0 {
            runs.append((section.address, section.address + UInt64(section.size)))
            for at in stride(from: section.offset, to: section.offset + section.size, by: 24) {
                let kind = try number(at + 8, 8)
                guard kind == wanted else {
                    throw Refused(message: "the image has a relocation of type \(kind & 0xffff_ffff), and only relative ones can be applied")
                }
                records.append((try number(at, 8), try number(at + 16, 8)))
            }
        }
        guard let start = symbols["__vestra_rela_start"], let end = symbols["__vestra_rela_end"],
              let base = symbols["__vestra_image_start"] else {
            throw Refused(message: "the `linker-script` defines `__vestra_image_start`, `__vestra_rela_start` and `__vestra_rela_end`")
        }
        guard base == 0 else { throw Refused(message: moved) }
        runs.sort { $0.start < $1.start }
        var next = start
        for run in runs {
            guard run.start == next else { break }
            next = run.end
        }
        guard next == end, end - start == UInt64(records.count * 24) else {
            throw Refused(message: "the records are not one run from `__vestra_rela_start` to `__vestra_rela_end`")
        }
    }
}
