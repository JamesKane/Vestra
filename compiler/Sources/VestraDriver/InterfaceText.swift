import VestraCore
import VestraDiagnostics
import VestraMIR
import VestraSema
import VestraSyntax

/// The interface of one package (SPEC §13.1): the source of every declaration
/// that a user needs, without the bodies that are compiled once, in the image of
/// the package. Every signature says all that a caller relies on, so the text
/// holds what the checker needs of it, and the ordinary parser reads it.
///
/// What is left out leaves its line breaks, so a panic in a body that users
/// compile names the line of the source.
struct InterfaceText {
    struct File {
        var path: String
        var module: String
        var text: String
    }

    private(set) var files: [File] = []
    /// What users call or read in the image, public or not.
    private(set) var exports = MIRLowering.Exports()
    /// The modules that the text uses.
    private(set) var reached: Set<String> = []
    /// What a hash is taken over: the tokens, and which of them begin a line, as
    /// a line may end a statement. So neither comments nor the numbers of lines.
    private(set) var digested: [UInt8] = []

    private typealias Range = Swift.Range<Int>

    /// One declaration, or a member of one, and what may be left out of it.
    private final class Item {
        let file: Int
        let range: Range
        /// Needed as it is `public`, where what it stands in is there.
        var isRoot = false
        var names: Set<String> = []
        var cuts: [Range] = []
        var members: [Item] = []
        /// An extension or `derive`: there if each of these is, or is no item here.
        var needs: [Range] = []
        /// What an extension makes its type conform to. What is not there is left
        /// out of the list, and its `public` members are there all the same.
        var conformances: [Range] = []
        var isExtension = false
        /// A field, a case or a binding, which a type always has.
        var isFixed = false
        var kept = false
        var symbol: (kind: Kind, id: SymbolID)?
        enum Kind { case function, `static`, `deinit` }

        init(file: Int, span: SourceSpan) {
            self.file = file
            range = Int(span.start)..<Int(span.end)
        }
    }

    init(of asts: [(ast: SourceFileAST, path: String)], in program: TypedProgram, sources: SourceManager, diagnostics: DiagnosticEngine,
         package: String = "", isAvailable: (String) -> Bool = { _ in true }) {
        let lowering = MIRLowering(program: program, diagnostics: DiagnosticEngine())
        var items: [Item] = []
        let tokens = asts.map { one in
            var lexer = Lexer(file: sources.file(for: one.ast.fileID), diagnostics: DiagnosticEngine())
            return lexer.lexAll().filter { $0.kind != .eof }
        }
        func bytes(_ file: Int, _ range: Range) -> ArraySlice<UInt8> {
            ArraySlice(sources.file(for: asts[file].ast.fileID).bytes[range])
        }
        func text(_ file: Int, _ range: Range) -> String { String(decoding: bytes(file, range), as: UTF8.self) }
        func range(_ span: SourceSpan) -> Range { Int(span.start)..<Int(span.end) }

        for (index, (ast, _)) in asts.enumerated() {
            let pruned = program.prunedDecls[ast.fileID] ?? []
            let symbols = program.declSymbols[ast.fileID] ?? [:]

            func function(_ id: DeclID, _ f: FuncDecl) -> Item {
                let item = Item(file: index, span: f.span)
                item.names = [f.name]
                item.isRoot = f.visibility == .public
                guard let symbol = symbols[id], let body = f.body, !lowering.isCompiledByUsers(symbol) else { return item }
                item.cuts.append(range(body.span))
                item.symbol = (.function, symbol)
                return item
            }
            /// `nil` for what stays in any case.
            func member(_ id: DeclID) -> Item? {
                let node = ast.arena[id]
                if pruned.contains(node.span) { return nil }
                switch node.kind {
                case .function(let f): return function(id, f)
                case .const(let c):
                    let item = Item(file: index, span: node.span)
                    item.names = [c.name]
                    item.isRoot = c.visibility == .public
                    return item
                default:
                    let item = Item(file: index, span: node.span)
                    item.isFixed = true
                    return item
                }
            }
            func ending(_ owner: DeclID, _ body: Block, _ span: SourceSpan, generic: Bool) -> Item {
                let item = Item(file: index, span: span)
                item.isFixed = true
                if !generic, let symbol = symbols[owner] {
                    item.cuts.append(range(body.span))
                    item.symbol = (.deinit, symbol)
                }
                return item
            }

            for id in ast.declarations {
                let node = ast.arena[id]
                if pruned.contains(node.span) { continue }
                var item = Item(file: index, span: node.span)
                func fixed(_ span: SourceSpan) -> Item {
                    let one = Item(file: index, span: span)
                    one.isFixed = true
                    return one
                }
                switch node.kind {
                case .function(let f): item = function(id, f)
                case .struct(let s):
                    item.names = [s.name]
                    item.isRoot = s.visibility == .public
                    item.members = s.members.compactMap { one in
                        switch one {
                        case .field(let field): return fixed(field.span)
                        case .decl(let m): return member(m)
                        case .deinit(_, _, let body, let span): return ending(id, body, span, generic: !s.generics.isEmpty)
                        }
                    }
                case .enum(let e):
                    item.names = [e.name]
                    item.isRoot = e.visibility == .public
                    item.members = e.members.compactMap { one in
                        switch one {
                        case .case(let c): return fixed(c.span)
                        case .decl(let m): return member(m)
                        case .deinit(_, _, let body, let span): return ending(id, body, span, generic: !e.generics.isEmpty)
                        }
                    }
                case .protocol(let p):
                    item.names = [p.name]
                    item.isRoot = p.visibility == .public
                case .const(let c):
                    item.names = [c.name]
                    item.isRoot = c.visibility == .public
                case .static(let s):
                    item.names = [s.name]
                    item.isRoot = s.visibility == .public
                    // The type, then `=` and the value, which is the image's own.
                    if let value = s.value {
                        item.cuts.append(Int(ast.arena[s.type].span.end)..<Int(ast.arena[value].span.end))
                    }
                    if let symbol = symbols[id], case .staticVar(let known) = program.symbols[symbol], !known.isExtern {
                        item.symbol = (.static, symbol)
                    }
                case .typeAlias(let a):
                    item.names = [a.name]
                    item.isRoot = a.visibility == .public
                case .extension(let e):
                    item.isExtension = true
                    item.needs = [range(ast.arena[e.targetType].span)]
                    item.conformances = e.conformances.map { range(ast.arena[$0].span) }
                    item.members = e.members.compactMap { one in
                        guard case .decl(let m) = one else { return nil }
                        return member(m)
                    }
                case .derive(let d):
                    item.isExtension = true
                    item.needs = ([d.targetType] + d.protocols).map { range(ast.arena[$0].span) }
                    item.isRoot = true
                // Each is run or assembled once, where the package is built.
                case .comptimeBlock, .moduleAsm: continue
                }
                items.append(item)
            }
        }

        /// The tokens in a part of a file, which has them in order.
        func indices(_ file: Int, _ range: Range) -> Range {
            func first(_ holds: (Token) -> Bool) -> Int {
                var low = 0, high = tokens[file].count
                while low < high {
                    let middle = (low + high) / 2
                    if holds(tokens[file][middle]) { high = middle } else { low = middle + 1 }
                }
                return low
            }
            let start = first { Int($0.span.start) >= range.lowerBound }
            return start..<max(start, first { Int($0.span.end) > range.upperBound })
        }
        func word(_ file: Int, _ token: Int) -> String {
            text(file, Int(tokens[file][token].span.start)..<Int(tokens[file][token].span.end))
        }
        func identifiers(_ file: Int, _ ranges: [Range]) -> Set<String> {
            var found: Set<String> = []
            for range in ranges {
                for token in indices(file, range) where tokens[file][token].kind == .ident { found.insert(word(file, token)) }
            }
            return found
        }

        let declared = Set(items.flatMap(\.names))
        var there: Set<String> = []
        /// The modules of other packages that the image does not offer, by the
        /// name that a file has for each.
        let hidden = asts.map { one in
            Set(one.ast.imports.map(\.path.joined).filter { !isAvailable($0) }.compactMap { $0.split(separator: ".").last.map(String.init) })
        }
        func isThere(_ item: Item, _ range: Range) -> Bool {
            let names = identifiers(item.file, [range])
            return names.isDisjoint(with: hidden[item.file]) && names.intersection(declared).isSubset(of: there)
        }
        /// The parts of the list of conformances that are left out, with the
        /// commas between them.
        func missing(_ item: Item) -> [Range] {
            let all = item.conformances, kept = all.indices.filter { isThere(item, all[$0]) }
            guard let first = kept.first else { return all.isEmpty ? [] : [item.needs[0].upperBound..<all.last!.upperBound] }
            return (first > 0 ? [all[0].lowerBound..<all[first].lowerBound] : [])
                + all.indices.dropFirst(first + 1).filter { !kept.contains($0) }.map { all[$0 - 1].upperBound..<all[$0].upperBound }
        }

        // What is left of an item, as ranges in the order of the file.
        func left(_ item: Item) -> [Range] {
            var gaps = item.cuts + missing(item)
            for member in item.members {
                if member.kept { gaps += member.cuts } else { gaps.append(member.range) }
            }
            var made: [Range] = []
            var at = item.range.lowerBound
            for gap in gaps.sorted(by: { $0.lowerBound < $1.lowerBound }) {
                if gap.lowerBound > at { made.append(at..<gap.lowerBound) }
                at = max(at, gap.upperBound)
            }
            if at < item.range.upperBound { made.append(at..<item.range.upperBound) }
            return made
        }
        // Whatever has a name that the text mentions is there too. That may keep
        // an item that only shares the name, which costs a hash that changes more
        // often and nothing else.
        var named: Set<String> = []
        var changed = true
        while changed {
            changed = false
            func keep(_ item: Item) {
                item.kept = true
                changed = true
            }
            there = Set(items.filter(\.kept).flatMap(\.names))
            for item in items {
                if !item.kept {
                    if item.isExtension {
                        let conforms = item.conformances.contains { isThere(item, $0) }
                        let hasMembers = item.isRoot || conforms
                            || item.members.contains { $0.isRoot || !$0.names.isDisjoint(with: named) }
                        if hasMembers && item.needs.allSatisfy({ isThere(item, $0) }) { keep(item) }
                    } else if item.isRoot || !item.names.isDisjoint(with: named) {
                        keep(item)
                    }
                }
                guard item.kept else { continue }
                // What a conformance has is part of it.
                if item.isExtension && !item.conformances.isEmpty && item.members.contains(where: { !$0.isFixed })
                    && item.conformances.contains(where: { isThere(item, $0) }) {
                    for member in item.members { member.isFixed = true }
                }
                for member in item.members where !member.kept {
                    if member.isFixed || member.isRoot || !member.names.isDisjoint(with: named) { keep(member) }
                }
            }
            for item in items where item.kept { named.formUnion(identifiers(item.file, left(item))) }
        }

        for item in items where item.kept {
            for one in [item] + item.members where one.kept {
                guard let (kind, id) = one.symbol else { continue }
                switch kind {
                case .function: exports.functions.insert(id)
                case .static: exports.statics.insert(id)
                case .deinit: exports.deinits.insert(id)
                }
            }
        }

        refuse(exports, of: program, to: diagnostics)
        if named.contains("embedBytes") {
            diagnostics.error(.unimplemented, "the interface of `\(package)` reads a file with `embedBytes`, which is not built yet (§13.1)")
        }

        // What a module adds to types of others is used without its name.
        var added: [String: Set<String>] = [:]
        for file in program.fileOrder {
            guard let ast = program.asts[file], let module = ast.moduleName?.joined else { continue }
            for id in ast.declarations {
                guard case .extension(let e) = ast.arena[id].kind else { continue }
                for case .decl(let member) in e.members {
                    if case .function(let f) = ast.arena[member].kind { added[module, default: []].insert(f.name) }
                }
            }
        }

        // The file as it was, with the line breaks of what is missing.
        for (index, (ast, path)) in asts.enumerated() {
            let kept = items.filter { $0.file == index && $0.kept }.sorted { $0.range.lowerBound < $1.range.lowerBound }
            let source = sources.file(for: ast.fileID)
            func digest(_ text: some Collection<UInt8>, beginsLine: Bool = false) {
                digested.append(beginsLine ? 1 : 0)
                withUnsafeBytes(of: UInt64(text.count).littleEndian) { digested += $0 }
                digested += text
            }
            digest(Array(path.utf8))
            digest(Array((ast.moduleName?.joined ?? "").utf8))

            var qualifiers: Set<String> = []
            for item in kept {
                for range in left(item) {
                    for token in indices(index, range) where tokens[index][token].kind == .ident {
                        let follows = token + 1 < tokens[index].count && tokens[index][token + 1].kind == .dot
                        if follows && (token == 0 || tokens[index][token - 1].kind != .dot) { qualifiers.insert(word(index, token)) }
                    }
                }
            }
            var ranges: [Range] = []
            if let module = ast.moduleName {
                // The word `module` stands before its name.
                let start = tokens[index].last { Int($0.span.end) <= Int(module.span.start) }.map { Int($0.span.start) } ?? Int(module.span.start)
                ranges.append(start..<Int(module.span.end))
            }
            for one in ast.imports {
                let module = one.path.joined
                let isNamed = module.split(separator: ".").last.map { qualifiers.contains(String($0)) } ?? false
                guard isNamed || !(added[module] ?? []).isDisjoint(with: named) else { continue }
                if !isAvailable(module) {
                    // That it adds a method of some name does not say that it is meant.
                    if !isNamed { continue }
                    diagnostics.error(
                        .typeMismatch, "the interface of `\(package)` names `\(module)`, whose package the image neither exports nor copies (§13.1)",
                        at: one.span)
                }
                ranges.append(range(one.span))
                digest(Array(module.utf8))
                reached.insert(module)
            }
            var written: [UInt8] = []
            var at = 0
            func skip(to end: Int, within: Bool) {
                let gap = source.bytes[at..<end]
                // After the last of what is left out: what is before that is not
                // said of what comes next.
                let last = indices(index, 0..<end).last.map { Int(tokens[index][$0].span.end) } ?? 0
                let words = String(decoding: source.bytes[max(at, last)..<end], as: UTF8.self)
                // What a body that users compile says of its safety stays with it.
                if !within, let comment = words.range(of: "// Safety:", options: .backwards) {
                    written += source.bytes[at..<max(at, last)].filter { $0 == 0x0A }
                    written += Array(words[..<comment.lowerBound].utf8).filter { $0 == 0x0A }
                    written += Array(words[comment.lowerBound...].utf8)
                } else {
                    let breaks = gap.filter { $0 == 0x0A }
                    written += breaks.isEmpty && !written.isEmpty && !within ? [0x3B] : breaks
                }
                at = end
            }
            for one in ranges {
                skip(to: one.lowerBound, within: false)
                written += source.bytes[one]
                at = one.upperBound
            }
            for item in kept {
                skip(to: item.range.lowerBound, within: false)
                // Where a function's body was.
                let marks = Set(([item] + item.members).filter { $0.kept && $0.symbol?.kind == .function }.flatMap(\.cuts).map(\.lowerBound))
                for one in left(item) {
                    skip(to: one.lowerBound, within: true)
                    written += source.bytes[one]
                    at = one.upperBound
                    for token in indices(index, one) {
                        let token = tokens[index][token]
                        digest(source.bytes[Int(token.span.start)..<Int(token.span.end)], beginsLine: token.hasLeadingNewline)
                    }
                    if marks.contains(at) {
                        written += Array("...".utf8)
                        digest(Array("...".utf8))
                    }
                }
                skip(to: item.range.upperBound, within: true)
            }
            written.append(0x0A)
            files.append(File(path: path, module: ast.moduleName?.joined ?? "", text: String(decoding: written, as: UTF8.self)))
        }
    }

    /// What §13.1 asks of an opaque function and this compiler does not do yet.
    private func refuse(_ exports: MIRLowering.Exports, of program: TypedProgram, to diagnostics: DiagnosticEngine) {
        func holdsSome(_ type: TypeID) -> Bool {
            func within(_ argument: TypeArg) -> Bool { if case .type(let t) = argument { return holdsSome(t) }; return false }
            switch program.types[type] {
            case .someBound: return true
            case .nominal(_, let arguments): return arguments.contains(where: within)
            case .optional(let inner): return holdsSome(inner)
            case .array(let element, _): return holdsSome(element)
            case .tuple(let elements): return elements.contains(where: holdsSome)
            default: return false
            }
        }
        for symbol in exports.functions.sorted() {
            guard case .func(let f) = program.symbols[symbol] else { continue }
            let suspends = f.capabilities.contains {
                if case .nominal(let named, _) = program.types[$0.cap] { return named == program.symbols.builtinCapabilities["Suspend"] }
                return false
            }
            if suspends {
                diagnostics.error(
                    .unimplemented, "`\(f.name)` is in the interface of its package and suspends, and a call of it from another image is not built yet (§13.1)", at: f.span)
            }
            if holdsSome(f.returnType) {
                diagnostics.error(
                    .unimplemented, "`\(f.name)` is in the interface of its package with a `some` result, which is not built yet (§13.1)", at: f.span)
            }
        }
    }
}
