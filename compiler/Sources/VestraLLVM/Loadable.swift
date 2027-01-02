import CLLVM
import VestraCore
import VestraMIR

// An image that a program opens while it runs (SPEC §13.4). What it takes from the
// program's images is in a table of addresses, which the package `image` fills
// from their records. Nothing in it is found by the name of a symbol.
extension CodeGenerator {
    /// Gives each item of another image its place, and each function one of the
    /// same name that jumps to where the table says.
    func bindThroughSlots() {
        func place(_ name: String) {
            if slots[name] == nil { slots[name] = slots.count }
        }
        var called: [String] = []
        for (index, function) in program.functions.enumerated() where function.isImported && !function.isShape && slots[function.symbolName] == nil {
            place(function.symbolName)
            called.append(function.symbolName)
            LLVMSetVisibility(functions[index], LLVMHiddenVisibility)
        }
        if let panic, LLVMCountBasicBlocks(panic.0) == 0 {
            place("__vestra_panic")
            called.append("__vestra_panic")
            LLVMSetVisibility(panic.0, LLVMHiddenVisibility)
        }
        for one in program.statics where one.isImported { place(one.symbolName) }
        let type = LLVMArrayType2(wordType, UInt64(max(1, slots.count)))
        let table = LLVMAddGlobal(module.module, type, "_Vloadable.slots")!
        LLVMSetInitializer(table, LLVMConstNull(type))
        LLVMSetAlignment(table, 8)
        LLVMSetVisibility(table, LLVMHiddenVisibility)
        slotTable = table
        var text = called.isEmpty ? "" : ".text\n"
        for name in called { text += jump(name, slots[name]! * 8) }
        if !text.isEmpty { LLVMAppendModuleInlineAsm(module.module, text, text.utf8.count) }
    }

    /// It changes only a register that a linker's own code may change too.
    private func jump(_ name: String, _ offset: Int) -> String {
        let isMac = target.triple.contains("apple")
        let symbol = "\"\(isMac ? "_" : "")\(name)\"", table = "\"\(isMac ? "_" : "")_Vloadable.slots\"+\(offset)"
        var out = isMac ? ".globl \(symbol)\n.private_extern \(symbol)\n" : ".globl \(symbol)\n.hidden \(symbol)\n.type \(symbol), @function\n"
        switch target.archName {
        case "x86_64":
            out += ".att_syntax\n.p2align 4\n\(symbol):\n\tjmpq *\(table)(%rip)\n"
        default:
            out += ".p2align 2\n\(symbol):\n"
            out += isMac ? "\tadrp x16, \(table)@PAGE\n\tldr x16, [x16, \(table)@PAGEOFF]\n" : "\tadrp x16, \(table)\n\tldr x16, [x16, :lo12:\(table)]\n"
            out += "\tbr x16\n"
        }
        return isMac ? out : out + ".size \(symbol), .-\(symbol)\n"
    }

    /// The address of a `static` of another image.
    func boundAddress(_ name: String) -> LLVMValueRef { load(pointerType, gep(slotTable!, slots[name]! * 8), 8) }

    /// The record of a `loadable` image. It is read in the file and in memory, so
    /// it holds no address: a place is how far it is from the record's start,
    /// that of a function or a table from the start of the note. Its words:
    ///
    ///     0 mark, 8 compiler, 40 settings, 72 stack factor, 80 kind, 88 size,
    ///     96 digest, then pairs of a place and a count: 128 own packages,
    ///     144 interfaces, 160 copies, 176 entry points, 192 C names, 208 items;
    ///     224 the table of addresses
    ///
    /// Each entry has the place and the length of its name, then what it compares:
    /// the hash of the name for a package and an item, that of the build for an
    /// interface and a copy, and that of the type and the place for a function.
    func defineLoadableRecord(_ record: ImageRecord) -> LLVMValueRef {
        enum Word { case number(UInt64), bytes([UInt8]), place(LLVMValueRef) }
        var words: [Word] = [], texts: [UInt8] = []
        func size(_ words: [Word]) -> Int { words.reduce(0) { if case .bytes(let b) = $1 { return $0 + b.count }; return $0 + 8 } }
        typealias Entry = (name: String, rest: [Word])
        func hashed(_ one: ImageRecord.Entry) -> Entry {
            (one.key, [.bytes(ImageRecord.key(one.key)), .bytes(ImageRecord.bytes(one.hash))])
        }
        func function(_ symbol: String) -> LLVMValueRef {
            functions[program.functions.firstIndex { $0.symbolName == symbol && !$0.blocks.isEmpty }!]
        }
        let lists: [[Entry]] = [
            record.packages.map { ($0.key, [.bytes(ImageRecord.key($0.key))]) },
            record.reads.map(hashed), record.copies.map(hashed),
            record.entryPoints.map { ($0.name, [.bytes(ImageRecord.bytes($0.signature)), .place(function($0.symbol))]) },
            record.foreign.map { ($0, []) },
            slots.sorted { $0.value < $1.value }.map { ($0.key, [.bytes(ImageRecord.key($0.key))]) },
        ]
        let header = 232
        let lengths = lists.map { list in list.reduce(0) { $0 + 16 + size($1.rest) } }
        let textStart = header + lengths.reduce(0, +)
        var body: [Word] = [], directory: [Word] = [], at = header
        for (list, length) in zip(lists, lengths) {
            directory += [.number(UInt64(at)), .number(UInt64(list.count))]
            at += length
            for one in list {
                body += [.number(UInt64(textStart + texts.count)), .number(UInt64(one.name.utf8.count))] + one.rest
                texts += Array(one.name.utf8) + [0]
            }
        }
        while texts.count % 8 != 0 { texts.append(0) }
        let total = textStart + texts.count
        words = [
            .bytes(ImageRecord.mark), .bytes(ImageRecord.bytes(record.compiler)), .bytes(ImageRecord.key(record.settings)),
            .number(record.stackFactor), .number(record.kind.rawValue), .number(UInt64(total)), .bytes([UInt8](repeating: 0, count: 32)),
        ] + directory + [.place(slotTable!)] + body + [.bytes(texts)]

        var note = ImageRecord.noteHeader
        for i in 0..<4 { note[4 + i] = UInt8(truncatingIfNeeded: total >> (8 * i)) }
        words.insert(.bytes(note), at: 0)
        // Its type comes first, as its own address is part of what it holds.
        var layout: [LLVMTypeRef?] = words.map { if case .bytes(let b) = $0 { return LLVMArrayType2(byteType, UInt64(b.count)) }; return wordType }
        let type = LLVMStructTypeInContext(context, &layout, UInt32(layout.count), 1)!
        let made = LLVMAddGlobal(module.module, type, ImageRecord.loadableSymbol)!
        var values: [LLVMValueRef?] = words.map {
            switch $0 {
            case .number(let n): return constant(wordType, n)
            case .bytes(let bytes):
                var list: [LLVMValueRef?] = bytes.map { constant(byteType, UInt64($0)) }
                return LLVMConstArray2(byteType, &list, UInt64(list.count))
            case .place(let value): return LLVMConstSub(LLVMConstPtrToInt(value, wordType), LLVMConstPtrToInt(made, wordType))
            }
        }
        LLVMSetInitializer(made, LLVMConstStructInContext(context, &values, UInt32(values.count), 1))
        LLVMSetGlobalConstant(made, 1)
        LLVMSetAlignment(made, 8)
        LLVMSetSection(made, target.triple.contains("apple") ? "__TEXT,__vestra" : ".note.vestra")
        setVisibility(made, "protected")
        return made
    }
}
