import Foundation
import VestraCore
import VestraDiagnostics
import VestraLLVM
import VestraSema
import VestraSyntax

// What an image that is opened while the program runs has of its own (SPEC §13.4).
extension Images {
    /// The program that opens the image, as the build of its own package makes it.
    func hostPart(of image: Image) -> Part? {
        func refuse(_ message: String) -> Part? {
            error("image `\(image.name)`: \(message)", at: image.span)
            return nil
        }
        guard let host = image.host else { return nil }
        guard let loaded = PackageGraph.load(host.package, features: [], options: [:], sources: sources, diagnostics: diagnostics),
              !diagnostics.hasErrors else { return nil }
        guard let found = loaded.root.images.first(where: { $0.name == host.image && ($0.targets ?? loaded.root.targets).contains(target) })
                ?? loaded.root.images.first(where: { $0.name == host.image && $0.targets == nil && loaded.root.targets.isEmpty }) else {
            return refuse("the package `\(loaded.root.config.name)` has no image `\(host.image)` for `\(target)`, which `host` names (§13.4)")
        }
        guard found.kind == "program", found.main != nil else {
            return refuse("`\(host.image)` is its `host`, and so a `program` with `main` (§13.4)")
        }
        guard loaded.targets[target] != nil else {
            return refuse("the package `\(loaded.root.config.name)` of its `host` does not know the target `\(target)` (§13.4)")
        }
        guard loaded.root.noFloat == graph.root.noFloat else {
            return refuse("`[build] nofp` is \(graph.root.noFloat), and \(loaded.root.noFloat) for its `host` (§13.4)")
        }
        let images = Images(graph: loaded, target: target, profile: profile, asts: [], sources: sources, diagnostics: diagnostics)
        guard let part = images.part(found, of: loaded.root) else { return nil }
        guard part.homes["image"] != nil else {
            return refuse("nothing that its host `\(host.image)` is loaded with has the package `image`, which opens it (§13.4)")
        }
        return part
    }

    /// Each of the image's builds that is open has its own packages, and so they
    /// have no state, and nothing that another build could clash with.
    func checkLoadable(_ image: Image, _ checked: Checked, own: Set<String>) -> Bool {
        let program = checked.typed, symbols = program.symbols
        let before = diagnostics.errorCount
        func refuse(_ package: String, _ what: String, at span: SourceSpan) {
            error("image `\(image.name)`: its own package `\(package)` has \(what) (§13.4)", at: span)
        }
        let packages = Dictionary(checked.files.map { ($0.ast.fileID, $0.package) }) { a, _ in a }
        for (ast, package) in checked.files where own.contains(package) && program.fileOrder.contains(ast.fileID) {
            let pruned = program.prunedDecls[ast.fileID] ?? []
            for (index, node) in ast.arena.decls.enumerated() where !pruned.contains(where: { $0.start <= node.span.start && node.span.end <= $0.end }) {
                switch node.kind {
                case .moduleAsm: refuse(package, "module-level `asm`", at: node.span)
                case .function(let f):
                    if let one = f.attributes.first(where: { ["symbol", "section", "panic_handler"].contains($0.name) }) {
                        refuse(package, one.name == "panic_handler" ? "a `@panic_handler`" : "a `@\(one.name)` item", at: node.span)
                    }
                case .static(let s):
                    if let one = s.attributes.first(where: { ["thread_local", "noinit", "extern", "symbol", "section"].contains($0.name) }) {
                        refuse(package, "a `@\(one.name)` `static`", at: node.span)
                    } else if let id = program.declSymbols[ast.fileID]?[DeclID(UInt32(index))], case .staticVar(let known) = symbols[id],
                              program.holdsInterior(known.type) {
                        refuse(package, "state: `\(known.name)` is or holds an `Atomic` or a `RawCell`, and that is the host's to have", at: node.span)
                    }
                default: break
                }
            }
        }
        func isOwn(_ symbol: SymbolID) -> Bool { program.symbolDecls[symbol].flatMap { packages[$0.0] }.map(own.contains) ?? false }
        for (key, info) in symbols.conformances.sorted(by: { ($0.value.span.fileID.rawValue, $0.value.span.start) < ($1.value.span.fileID.rawValue, $1.value.span.start) }) {
            guard let package = packages[info.declFileID], own.contains(package), !isOwn(key.protocolSym) else { continue }
            if case .nominal(let type) = key.target, isOwn(type) { continue }
            refuse(package, "the conformance of `\(InterfaceText.name(of: key.target, in: program))` to `\(symbols.name(of: key.protocolSym))`, and neither is of a package of the image's own", at: info.span)
        }
        return diagnostics.errorCount == before
    }

    /// The functions that can be found, and what tells the image's types from others.
    func addEntryPoints(_ made: inout Part, _ checked: Checked, own: Set<String>) {
        let program = checked.typed, symbols = program.symbols
        var digested = made.read.sorted { $0.key < $1.key }.map { "\($0.key) \($0.value.hash)\n" }.joined()
            + "\(made.image.name)\n" + made.copyHashes.sorted { $0.key < $1.key }.map { "\($0.key) \($0.value)\n" }.joined() + "\(profile)\n"
        for (ast, package) in checked.files where own.contains(package) {
            let text = SHA256.hash(Array(sources.file(for: ast.fileID).bytes))
            digested += "\(package) \(graph.packages[package]!.config.features.sorted()) \(graph.packages[package]!.config.options.sorted { $0.key < $1.key }.map { "\($0.key)=\($0.value)" }) \(text)\n"
            // What it reads while it is compiled may be in its types too.
            for (path, bytes) in program.embedded.sorted(by: { $0.key < $1.key }) where path.hasPrefix("\(ast.fileID.rawValue):") {
                digested += "\(path.drop { $0 != ":" }) \(SHA256.hash(bytes))\n"
            }
            if let module = ast.moduleName?.joined { program.ownModules.insert(module) }
        }
        program.ownMark = SHA256.hash(Array(digested.utf8))

        func isGeneric(_ owner: SymbolID?) -> Bool {
            guard let owner else { return false }
            switch symbols[owner] {
            case .struct(let s): return !s.genericParams.isEmpty
            case .enum(let e): return !e.genericParams.isEmpty
            default: return true
            }
        }
        func isPublic(_ owner: SymbolID) -> Bool {
            switch symbols[owner] {
            case .struct(let s): return s.visibility == .public
            case .enum(let e): return e.visibility == .public
            default: return false
            }
        }
        func holdsSome(_ type: TypeID) -> Bool {
            switch program.types[type] {
            case .someBound: return true
            case .optional(let inner), .array(let inner, _): return holdsSome(inner)
            case .tuple(let parts): return parts.contains(where: holdsSome)
            case .nominal(_, let args): return args.contains { if case .type(let t) = $0 { return holdsSome(t) } else { return false } }
            default: return false
            }
        }
        for (ast, package) in checked.files where made.image.entries.contains(package) && program.fileOrder.contains(ast.fileID) {
            for (_, id) in (program.declSymbols[ast.fileID] ?? [:]).sorted(by: { $0.key.rawValue < $1.key.rawValue }) {
                guard case .func(let f) = symbols[id], f.visibility == .public, !f.isForeign else { continue }
                var name = "\(symbols[f.declModuleID].fullName).\(f.name)"
                if let owner = f.ownerType {
                    // A method of a type of another package has no name that is the image's.
                    guard f.isStatic, isPublic(owner), program.symbolDecls[owner].map({ one in checked.files.contains { $0.ast.fileID == one.0 && $0.package == package } }) == true else { continue }
                    name = "\(symbols[f.declModuleID].fullName).\(symbols.name(of: owner)).\(f.name)"
                }
                let suspends = f.capabilities.contains {
                    if case .nominal(let named, _) = program.types[$0.cap] { return named == symbols.builtinCapabilities["Suspend"] }
                    return false
                }
                let why: String? = f.isComptime ? "it runs at compile time"
                    : f.attributes.contains(where: { $0.name == "interrupt" }) ? "only the hardware enters it"
                    : f.attributes.contains(where: { $0.name == "cpu" }) ? "it is `@cpu`, and a caller would not know to ask for `Asm`"
                    : !f.genericParams.isEmpty || isGeneric(f.ownerType) ? "it is generic"
                    : holdsSome(f.returnType) || f.params.contains(where: { holdsSome($0.type) }) ? "its signature has a `some`"
                    : suspends && f.stackBudget == nil ? "it suspends and declares no `@stack(max: N)`" : nil
                if let why {
                    diagnostics.warning(.typeMismatch, "`\(name)` is no entry point of the image `\(made.image.name)`, and cannot be found in it: \(why) (§13.4)", at: f.span)
                    continue
                }
                if made.record.entryPoints.contains(where: { $0.name == name }) {
                    error("image `\(made.image.name)`: two of its entry points are named `\(name)` (§13.4)", at: f.span)
                    continue
                }
                made.exports.functions.insert(id)
                // As lowering names what other images see.
                let module = symbols[f.declModuleID].fullName
                var symbol = "_V\(module).\(f.name)"
                if let owner = f.ownerType, let home = program.symbolDecls[owner].flatMap({ program.fileModules[$0.0] }) {
                    symbol = "_V\(module):\(home == f.declModuleID ? "" : "\(symbols[home].fullName).")\(symbols.name(of: owner)).\(f.name)"
                }
                if f.attributes.contains(where: { $0.name == "extern" }) { symbol = f.name }
                made.record.entryPoints.append(.init(name: name, signature: program.signature(of: program.addressType(of: f)), symbol: symbol))
            }
        }
        made.record.entryPoints.sort { $0.name < $1.name }
    }
}

/// The file of a `loadable` image, which holds a digest of itself. That of ELF is
/// of the whole file, with zeros where the digest is. On macOS it leaves out the
/// load commands and the signature, as who signs the file again writes both.
enum LoadableFile {
    struct Unread: Error, CustomStringConvertible { let description = "internal error: the linker wrote a `loadable` image without its record" }

    static func seal(_ path: String) throws {
        let url = URL(fileURLWithPath: path)
        var bytes = [UInt8](try Data(contentsOf: url))
        func number(_ at: Int, _ size: Int) throws -> Int {
            guard at >= 0, at + size <= bytes.count else { throw Unread() }
            return (0..<size).reduce(0) { $0 | Int(bytes[at + $1]) << (8 * $1) }
        }
        func big(_ at: Int) throws -> Int {
            guard at >= 0, at + 4 <= bytes.count else { throw Unread() }
            return bytes[at..<(at + 4)].reduce(0) { $0 << 8 | Int($1) }
        }
        var start = 0, end = bytes.count, note: Int? = nil
        let isMac = bytes.starts(with: [0xcf, 0xfa, 0xed, 0xfe])
        if isMac {
            start = 32 + (try number(20, 4))
            var at = 32
            for _ in 0..<(try number(16, 4)) {
                let kind = try number(at, 4)
                if kind == 0x1d { end = try number(at + 8, 4) }
                if kind == 0x19 {
                    for index in 0..<(try number(at + 64, 4)) {
                        let section = at + 72 + index * 80
                        guard section + 80 <= bytes.count else { throw Unread() }
                        if bytes[section..<(section + 16)].starts(with: Array("__vestra\0".utf8)) { note = try number(section + 48, 4) }
                    }
                }
                at += try number(at + 4, 4)
            }
        } else {
            let table = try number(32, 8)
            for index in 0..<(try number(56, 2)) where try number(table + index * 56, 4) == 4 {
                var at = try number(table + index * 56 + 8, 8)
                let last = at + (try number(table + index * 56 + 32, 8)), align = max(4, try number(table + index * 56 + 48, 8))
                func up(_ n: Int) -> Int { (n + align - 1) / align * align }
                while at + 24 <= last {
                    let name = try number(at, 4), size = try number(at + 4, 4)
                    if name == 8, bytes[(at + 12)..<(at + 20)].elementsEqual(Array("VESTRA\0\0".utf8)) { note = at }
                    at = up(up(at + 12 + name) + size)
                }
            }
        }
        guard let note else { throw Unread() }
        let digest = note + ImageRecord.noteHeader.count + ImageRecord.digestOffset
        guard digest + 32 <= end, start <= digest else { throw Unread() }
        bytes.replaceSubrange(digest..<(digest + 32), with: [UInt8](repeating: 0, count: 32))
        bytes.replaceSubrange(digest..<(digest + 32), with: raw(SHA256.hash(Array(bytes[start..<end]))))
        // The linker's own signature has the hash of each page.
        if isMac && end < bytes.count {
            for index in 0..<(try big(end + 8)) {
                let blob = end + (try big(end + 12 + index * 8 + 4))
                guard try big(blob) == 0xfade_0c02 else { continue }
                let hashes = blob + (try big(blob + 16)), page = 1 << Int(bytes[blob + 39]), limit = try big(blob + 32)
                for one in Set([digest / page, (digest + 31) / page]) {
                    let hash = raw(SHA256.hash(Array(bytes[(one * page)..<min(limit, (one + 1) * page)])))
                    bytes.replaceSubrange((hashes + one * 32)..<(hashes + one * 32 + 32), with: hash)
                }
            }
        }
        // In its place, as the file may be run by who made it.
        let file = try FileHandle(forWritingTo: url)
        try file.write(contentsOf: bytes)
        try file.close()
    }

    private static func raw(_ hash: String) -> [UInt8] {
        let digits = Array(hash.utf8).map { UInt8($0 > 0x39 ? $0 - 0x61 + 10 : $0 - 0x30) }
        return stride(from: 0, to: digits.count, by: 2).map { digits[$0] << 4 | digits[$0 + 1] }
    }
}
