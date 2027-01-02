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
    private(set) var functions: Set<SymbolID> = []
    private(set) var statics: Set<SymbolID> = []
    private(set) var deinits: Set<SymbolID> = []
    /// The names that the text uses, to find the packages it reaches.
    private(set) var imports: Set<String> = []
    /// What a hash is taken over: the tokens, so neither comments nor lines.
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

    init(of asts: [(ast: SourceFileAST, path: String)], in program: TypedProgram, sources: SourceManager, diagnostics: DiagnosticEngine) {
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
                    item.needs = ([e.targetType] + e.conformances).map { range(ast.arena[$0].span) }
                    item.members = e.members.compactMap { one in
                        guard case .decl(let m) = one else { return nil }
                        let made = member(m)
                        // What a conformance has is part of it.
                        if !e.conformances.isEmpty { made?.isFixed = true }
                        return made
                    }
                    item.isRoot = !e.conformances.isEmpty || item.members.contains(where: \.isRoot)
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

        // What is left of an item, as ranges in the order of the file.
        func left(_ item: Item) -> [Range] {
            var gaps = item.cuts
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
        func identifiers(_ file: Int, _ ranges: [Range]) -> Set<String> {
            var found: Set<String> = []
            for range in ranges {
                // The tokens are in order.
                var low = 0, high = tokens[file].count
                while low < high {
                    let middle = (low + high) / 2
                    if Int(tokens[file][middle].span.start) < range.lowerBound { low = middle + 1 } else { high = middle }
                }
                while low < tokens[file].count, Int(tokens[file][low].span.end) <= range.upperBound {
                    if tokens[file][low].kind == .ident { found.insert(text(file, Int(tokens[file][low].span.start)..<Int(tokens[file][low].span.end))) }
                    low += 1
                }
            }
            return found
        }

        // Whatever has a name that the text mentions is there too. That may keep
        // an item that only shares the name, which costs a hash that changes more
        // often and nothing else.
        let declared = Set(items.flatMap(\.names))
        var named: Set<String> = []
        var changed = true
        while changed {
            changed = false
            func keep(_ item: Item) {
                item.kept = true
                changed = true
            }
            let there = Set(items.filter(\.kept).flatMap(\.names))
            for item in items {
                if !item.kept {
                    if item.isExtension {
                        let wanted = item.needs.reduce(into: Set<String>()) { $0.formUnion(identifiers(item.file, [$1])) }.intersection(declared)
                        let hasMembers = item.isRoot || item.members.contains { !$0.names.isDisjoint(with: named) }
                        if wanted.isSubset(of: there) && hasMembers { keep(item) }
                    } else if item.isRoot || !item.names.isDisjoint(with: named) {
                        keep(item)
                    }
                }
                guard item.kept else { continue }
                for member in item.members where !member.kept {
                    if member.isFixed || member.isRoot || !member.names.isDisjoint(with: named) { keep(member) }
                }
            }
            for item in items where item.kept { named.formUnion(identifiers(item.file, left(item))) }
        }
        imports = named

        for item in items where item.kept {
            for one in [item] + item.members where one.kept {
                guard let (kind, id) = one.symbol else { continue }
                switch kind {
                case .function: functions.insert(id)
                case .static: statics.insert(id)
                case .deinit: deinits.insert(id)
                }
            }
        }

        // The file as it was, with the line breaks of what is missing.
        for (index, (ast, path)) in asts.enumerated() {
            let kept = items.filter { $0.file == index && $0.kept }.sorted { $0.range.lowerBound < $1.range.lowerBound }
            var ranges: [Range] = []
            let source = sources.file(for: ast.fileID)
            if let module = ast.moduleName {
                // The word `module` stands before its name.
                let start = tokens[index].last { Int($0.span.end) <= Int(module.span.start) }.map { Int($0.span.start) } ?? Int(module.span.start)
                ranges.append(start..<Int(module.span.end))
            }
            for one in ast.imports where one.path.joined.split(separator: ".").last.map({ named.contains(String($0)) }) == true {
                ranges.append(range(one.span))
            }
            var written: [UInt8] = []
            var at = 0
            func skip(to end: Int, within: Bool) {
                let gap = source.bytes[at..<end]
                let words = String(decoding: gap, as: UTF8.self)
                // What a body that users compile says of its safety stays with it.
                if !within, let comment = words.range(of: "// Safety:", options: .backwards) {
                    let before = words[..<comment.lowerBound]
                    written += Array(before.utf8).filter { $0 == 0x0A }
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
                for one in left(item) {
                    skip(to: one.lowerBound, within: true)
                    written += source.bytes[one]
                    at = one.upperBound
                }
                skip(to: item.range.upperBound, within: true)
            }
            written.append(0x0A)
            files.append(File(path: path, module: ast.moduleName?.joined ?? "", text: String(decoding: written, as: UTF8.self)))
        }
        for file in files.sorted(by: { $0.path < $1.path }) {
            digested += Array(file.path.utf8) + [0]
            let made = SourceFile(id: FileID(0), path: file.path, content: file.text)
            var lexer = Lexer(file: made, diagnostics: DiagnosticEngine())
            for token in lexer.lexAll() where token.kind != .eof {
                digested += made.bytes[Int(token.span.start)..<Int(token.span.end)]
                digested.append(0)
            }
        }
    }
}
