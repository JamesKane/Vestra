import CLLVM
import VestraCore

/// What an image says of itself, for the start function of a program to compare
/// with the others (SPEC §13.1). Its first 40 bytes, the mark and the identity
/// of the compiler, keep their form for ever. The places of the rest are read
/// by `StartCheck`.
public struct ImageRecord: Sendable {
    public enum Kind: UInt64, Sendable { case program = 0, library = 1, system = 2, loadable = 3 }
    /// A name or a key, by its hash, with what is said where it does not fit.
    public struct Entry: Sendable {
        public var key: String
        /// 64 hexadecimal digits, or empty for none.
        public var hash: String
        public var messages: [String]
        public init(key: String, hash: String, messages: [String]) { (self.key, self.hash, self.messages) = (key, hash, messages) }
    }
    public struct Reference: Sendable {
        public var image: String
        public var messages: [String]
        public init(image: String, messages: [String]) { (self.image, self.messages) = (image, messages) }
    }
    public var image = ""
    public var kind = Kind.program
    /// The hash that stands for the compiler, and a text of the target and settings.
    public var compiler = ""
    public var settings = ""
    public var stackFactor: UInt64 = 1
    /// The images it was built against.
    public var images: [Reference] = []
    /// The packages it contains; one it does not export has no hash.
    public var packages: [Entry] = []
    public var reads: [Entry] = []
    public var copies: [Entry] = []
    /// Each with the hash of the copied package it is in, if it is in one.
    public var conformances: [Entry] = []
    /// The names that other images see and that carry no package's (§12.3).
    public var names: [Entry] = []
    /// A function of a `loadable` image that can be found in it: its name, the
    /// hash of its type, and its symbol (§13.4).
    public struct EntryPoint: Sendable {
        public var name: String
        public var signature: String
        public var symbol: String
        public init(name: String, signature: String, symbol: String) { (self.name, self.signature, self.symbol) = (name, signature, symbol) }
    }
    public var entryPoints: [EntryPoint] = []
    /// The C names that a `loadable` image asks for.
    public var foreign: [String] = []
    public init() {}

    public static let mark = Array("VESTRA\u{0}\u{1}".utf8)
    public static func symbol(_ image: String) -> String { "_Vrecord:\(image)" }
    /// What a `loadable` image shows, and nothing else. It is a note of ELF, whose
    /// header is 24 bytes, and a section of its own on macOS.
    public static let loadableSymbol = "_Vloadable"
    public static let noteHeader: [UInt8] = [8, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] + Array("VESTRA\0\0".utf8) + [0, 0, 0, 0]
    /// Where the digest of the file is, from the end of that header.
    public static let digestOffset = 96

    static func bytes(_ hash: String) -> [UInt8] {
        if hash.isEmpty { return [UInt8](repeating: 0, count: 32) }
        let digits = Array(hash.utf8).map { UInt8($0 > 0x39 ? $0 - 0x61 + 10 : $0 - 0x30) }
        return stride(from: 0, to: digits.count, by: 2).map { digits[$0] << 4 | digits[$0 + 1] }
    }
    static func key(_ text: String) -> [UInt8] { bytes(SHA256.hash(Array(text.utf8))) }
}

extension CodeGenerator {
    /// The record as constant data, and the two words by which the start
    /// function goes from one image to the next.
    func defineRecord(_ record: ImageRecord) -> LLVMValueRef {
        let word = wordType
        func number(_ value: UInt64) -> LLVMValueRef { constant(word, value) }
        func data(_ bytes: [UInt8]) -> [LLVMValueRef] {
            stride(from: 0, to: bytes.count, by: 8).map { at in
                number((0..<8).reduce(UInt64(0)) { $0 | UInt64(bytes[at + $1]) << (8 * UInt64($1)) })
            }
        }
        func text(_ text: String) -> LLVMValueRef { global(Array(text.utf8) + [0]) }
        func constantData(_ parts: [LLVMValueRef], _ name: String, writable: Bool = false) -> LLVMValueRef {
            var parts: [LLVMValueRef?] = parts
            let made = LLVMConstStructInContext(context, &parts, UInt32(parts.count), 0)!
            let variable = LLVMAddGlobal(module.module, LLVMTypeOf(made), name)!
            LLVMSetInitializer(variable, made)
            LLVMSetAlignment(variable, 8)
            LLVMSetGlobalConstant(variable, writable ? 0 : 1)
            LLVMSetLinkage(variable, LLVMInternalLinkage)
            return variable
        }
        func list(_ entries: [[LLVMValueRef]], _ name: String) -> [LLVMValueRef] {
            if entries.isEmpty { return [LLVMConstPointerNull(pointerType), number(0)] }
            return [constantData(entries.flatMap { $0 }, name), number(UInt64(entries.count))]
        }
        func entries(_ list: [ImageRecord.Entry]) -> [[LLVMValueRef]] {
            list.map { data(ImageRecord.key($0.key)) + data(ImageRecord.bytes($0.hash)) + $0.messages.map(text) }
        }
        // In the order that the start function compares: words, as it loads them.
        func ordered(_ list: [ImageRecord.Entry]) -> [ImageRecord.Entry] {
            func words(_ one: ImageRecord.Entry) -> [UInt64] {
                let key = ImageRecord.key(one.key)
                return stride(from: 0, to: 32, by: 8).map { at in (0..<8).reduce(UInt64(0)) { $0 | UInt64(key[at + $1]) << (8 * UInt64($1)) } }
            }
            return list.map { (words($0), $0) }.sorted { $0.0.lexicographicallyPrecedes($1.0) }.map(\.1)
        }
        let images = record.images.map { one -> [LLVMValueRef] in
            let name = ImageRecord.symbol(one.image)
            let other = LLVMGetNamedGlobal(module.module, name) ?? LLVMAddGlobal(module.module, byteType, name)!
            return [other] + one.messages.map(text)
        }
        let link = constantData([number(0), number(0)], "_Vrecord.link", writable: true)
        var parts = data(ImageRecord.mark) + data(ImageRecord.bytes(record.compiler)) + data(ImageRecord.key(record.settings))
        parts += [number(record.stackFactor), number(record.kind.rawValue), text(record.settings), text(record.image), link]
        parts += list(images, "_Vrecord.images") + list(entries(record.packages), "_Vrecord.packages")
        parts += list(entries(record.reads), "_Vrecord.reads") + list(entries(record.copies), "_Vrecord.copies")
        parts += list(entries(ordered(record.conformances)), "_Vrecord.conformances")
        parts += list(entries(ordered(record.names)), "_Vrecord.names")
        // Where the package `image` keeps the program's record, if it is here.
        parts.append(programWord.flatMap { LLVMGetNamedGlobal(module.module, $0) } ?? LLVMConstPointerNull(pointerType))
        // What others may ask for by its name, in order.
        var items = zip(program.functions, functions).filter { $0.0.isInterfaceExport && !$0.0.isShape }.map { ($0.0.symbolName, $0.1) }
            + zip(program.statics, statics).filter { $0.0.isInterfaceExport && !$0.0.isThreadLocal }.map { ($0.0.symbolName, $0.1) }
        if offersPanic, let panic { items.append(("__vestra_panic", panic.0)) }
        let address = Dictionary(items) { a, _ in a }
        parts += list(ordered(address.keys.map { .init(key: $0, hash: "", messages: []) }).map { data(ImageRecord.key($0.key)) + [address[$0.key]!] }, "_Vrecord.items")
        let made = constantData(parts, ImageRecord.symbol(record.image))
        if record.kind != .program {
            LLVMSetLinkage(made, LLVMExternalLinkage)
            setVisibility(made, "protected")
        }
        return made
    }
}
