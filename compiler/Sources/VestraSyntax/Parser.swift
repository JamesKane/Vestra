import VestraCore
import VestraDiagnostics

/// Recursive-descent + Pratt parser for Vestra (SPEC.md §3, §14).
public struct Parser {
    private let file: SourceFile
    private var tokens: [Token]
    private let diagnostics: DiagnosticEngine
    private var arena = ASTArena()
    private var index: Int = 0
    private var insideDelims: Int = 0
    /// Parsing the argument of `@visibility`.
    private var namingVisibility = false
    private var allowClosureLiteral: Bool = true
    private var errorSetStart: Int = 0
    /// The `// Safety:` comment above the current statement, for a `with` inside it.
    private var statementSafetyComment: String?
    /// The file is an interface (§13.1): a `deinit` may be without its body.
    private var isInterface = false

    public init(file: SourceFile, tokens: [Token], diagnostics: DiagnosticEngine) {
        self.file = file
        self.tokens = tokens
        self.diagnostics = diagnostics
    }

    public static func parse(file: SourceFile, diagnostics: DiagnosticEngine, interface: Bool = false) -> SourceFileAST {
        var lexer = Lexer(file: file, diagnostics: diagnostics)
        let tokens = lexer.lexAll()
        var parser = Parser(file: file, tokens: tokens, diagnostics: diagnostics)
        parser.isInterface = interface
        var ast = parser.parseFile()
        ast.isInterface = interface
        return ast
    }

    /// The body of a `deinit`, which an interface leaves out.
    private mutating func parseDeinitBody() -> Block {
        if isInterface && current.kind != .lBrace { return Block(statements: [], span: previous.span) }
        return parseBlock()
    }

    // MARK: - Token Stream Helpers

    private var current: Token {
        index < tokens.count ? tokens[index] : tokens[tokens.count - 1]
    }

    private var previous: Token {
        index > 0 ? tokens[index - 1] : tokens[0]
    }

    private func peek(_ offset: Int = 1) -> Token {
        let i = index + offset
        return i < tokens.count ? tokens[i] : tokens[tokens.count - 1]
    }

    private var isAtEnd: Bool { current.kind == .eof }

    @discardableResult
    private mutating func advance() -> Token {
        let tok = current
        if index < tokens.count - 1 {
            index += 1
        }
        return tok
    }

    private func text(of token: Token) -> String {
        let start = Int(token.span.start)
        let end = Int(token.span.end)
        let raw = file.bytes[start..<end]
        // A `"""` literal is read as the ordinary one that means the same (§4.4).
        if token.kind == .stringLiteral && raw.starts(with: [0x22, 0x22, 0x22]),
           let line = Lexer.singleLine(multiline: raw[...]) {
            return line
        }
        return String(decoding: raw, as: UTF8.self)
    }

    private func isContextual(_ word: String, at offset: Int = 0) -> Bool {
        let tok = offset == 0 ? current : peek(offset)
        return tok.kind == .ident && text(of: tok) == word
    }

    private mutating func match(_ kind: TokenKind) -> Bool {
        if current.kind == kind {
            advance()
            return true
        }
        return false
    }

    @discardableResult
    private mutating func expect(_ kind: TokenKind, _ message: String) -> Token {
        if current.kind == kind {
            return advance()
        }
        diagnostics.error(.syntax, message, at: current.span)
        return current
    }

    private mutating func expectIdent(_ message: String = "expected identifier", allowWildcard: Bool = false) -> (String, SourceSpan) {
        if current.kind == .ident {
            if !allowWildcard && isContextual("_") {
                diagnostics.error(.syntax, "a bare `_` is not a name", at: current.span)
            }
            let tok = advance()
            return (text(of: tok), tok.span)
        }
        // A keyword where a name belongs is taken as the name, so that one
        // mistake is reported once.
        let word = text(of: current)
        if TokenKind.keyword(for: word) != nil {
            diagnostics.error(.syntax, "`\(word)` is a keyword, so it cannot be a name", at: current.span)
            let tok = advance()
            return (word, tok.span)
        }
        diagnostics.error(.syntax, message, at: current.span)
        return ("<error>", current.span)
    }

    private mutating func parseDottedName() -> DottedName {
        let (first, firstSpan) = expectIdent("expected identifier")
        var parts = [first]
        var span = firstSpan
        while current.kind == .dot && peek().kind == .ident || isPathSeparator {
            if isPathSeparator { rejectPathSeparator() } else { advance() }
            let (part, partSpan) = expectIdent()
            parts.append(part)
            span = span.merged(with: partSpan)
        }
        return DottedName(parts: parts, span: span)
    }

    @discardableResult
    private mutating func consumeOptionalSemicolons() -> Bool {
        var saw = false
        while current.kind == .semicolon {
            advance()
            saw = true
        }
        return saw
    }

    private mutating func requireLineEnd() {
        if !consumeOptionalSemicolons() && !isAtEnd && !current.hasLeadingNewline {
            diagnostics.error(.syntax, "expected newline or ';'", at: current.span)
        }
    }

    private mutating func checkSeparator(sawSemicolon: Bool, afterFirst: Bool, context: String) {
        if afterFirst && !sawSemicolon && !current.hasLeadingNewline {
            diagnostics.error(
                .syntax,
                "expected newline or ';' between \(context)",
                at: current.span
            )
        }
    }

    /// Synchronize after a syntax error to avoid cascading diagnostics.
    private mutating func synchronizeDecl() {
        while !isAtEnd {
            switch current.kind {
            case .kwFunc, .kwStruct, .kwEnum, .kwProtocol, .kwExtension,
                 .kwConst, .kwStatic, .kwDerive, .kwComptime, .kwTypealias, .kwCapability,
                 .kwPublic, .kwInternal, .kwPackage, .kwPrivate, .at:
                return
            case .rBrace:
                advance()
                return
            default:
                advance()
            }
        }
    }

    // MARK: - Top-Level File

    public mutating func parseFile() -> SourceFileAST {
        consumeOptionalSemicolons()

        var moduleName: DottedName? = nil
        let fileGates = parseAttributes()
        for attribute in fileGates where attribute.name != "when" {
            diagnostics.error(.syntax, "`module` takes only `@when`", at: attribute.span)
        }
        if match(.kwModule) {
            moduleName = parseDottedName()
            requireLineEnd()
        } else {
            diagnostics.error(.syntax, "expected `module` declaration at start of file", at: current.span)
        }

        var forbids: [ForbidDecl] = []
        var imports: [ImportDecl] = []
        while true {
            if current.kind == .kwForbid {
                let start = advance().span
                var caps: [TypeExprID] = [parseType()]
                while match(.comma) {
                    caps.append(parseType())
                }
                forbids.append(ForbidDecl(capabilities: caps, span: start.merged(with: previous.span)))
                requireLineEnd()
                continue
            }
            if isForeignUse() {
                diagnostics.error(.syntax, "Vestra has no `use`: write `import a.b`", at: current.span)
                repeat { advance() } while !isAtEnd && !current.hasLeadingNewline
                continue
            }
            let savedIndex = index
            let savedDiagCount = diagnostics.diagnostics.count
            let savedAttributeCount = allAttributes.count
            let attrs = parseAttributes()
            guard current.kind == .kwImport else {
                index = savedIndex
                diagnostics.truncate(to: savedDiagCount)
                allAttributes.removeSubrange(savedAttributeCount...)
                break
            }
            for attribute in attrs where attribute.name != "when" {
                diagnostics.error(.syntax, "`import` takes only `@when`", at: attribute.span)
            }
            let start = advance().span
            let path = parseDottedName()
            imports.append(ImportDecl(attributes: attrs, path: path, span: start.merged(with: path.span)))
            requireLineEnd()
        }

        var decls: [DeclID] = []
        var sawSep = true
        while !isAtEnd {
            let semi = consumeOptionalSemicolons()
            if isAtEnd { break }
            if !decls.isEmpty {
                checkSeparator(sawSemicolon: semi || sawSep, afterFirst: true, context: "top-level declarations")
            }
            let before = index
            if let decl = parseDeclaration() {
                decls.append(decl)
            } else if index == before {
                diagnostics.error(.syntax, "unexpected token '\(text(of: current))' at top level", at: current.span)
                advance()
                synchronizeDecl()
            }
            sawSep = consumeOptionalSemicolons()
        }

        var parsed = SourceFileAST(
            fileID: file.id,
            moduleName: moduleName,
            forbids: forbids,
            imports: imports,
            declarations: decls,
            arena: arena,
            allAttributes: allAttributes
        )
        parsed.fileGates = fileGates.filter { $0.name == "when" }
        if !parsed.fileGates.isEmpty {
            parsed.gatedSpan = SourceSpan(fileID: file.id, start: 0, end: current.span.end)
        }
        return parsed
    }

    // MARK: - Attributes & Visibility

    private var allAttributes: [Attribute] = []

    private mutating func parseAttributes(allowParenArgs: Bool = true) -> [Attribute] {
        var attrs: [Attribute] = []
        while current.kind == .at {
            attrs.append(parseOneAttribute(allowParenArgs: allowParenArgs))
        }
        return attrs
    }

    private mutating func parseOneAttribute(allowParenArgs: Bool) -> Attribute {
        let start = advance().span
        let (name, nameSpan) = expectIdent("expected attribute name after `@`")
        var args: [CallArg] = []
        var endSpan = nameSpan
        if allowParenArgs && current.kind == .lParen && !current.hasLeadingNewline {
            advance()
            insideDelims += 1
            namingVisibility = name == "visibility"
            args = parseCallArgList(closing: .rParen)
            namingVisibility = false
            insideDelims -= 1
            endSpan = expect(.rParen, "expected `)` after attribute arguments").span
        }
        let attribute = Attribute(name: name, args: args, span: start.merged(with: endSpan))
        allAttributes.append(attribute)
        return attribute
    }

    private mutating func parseVisibility() -> Visibility {
        adoptForeignDeclaration()
        defer { adoptForeignDeclaration() }
        switch current.kind {
        case .kwPrivate: advance(); return .private
        case .kwInternal: advance(); return .internal
        case .kwPackage: advance(); return .package
        case .kwPublic: advance(); return .public
        default: return .internal
        }
    }

    // MARK: - Declarations

    private mutating func parseDeclaration() -> DeclID? {
        let safetyComment = current.leadingSafetyComment
        let startSpan = current.span

        // Module-scope `comptime { ... }` block (distinct from `comptime func`)
        if current.kind == .kwComptime && peek().kind == .lBrace {
            advance()
            let block = parseBlock()
            return arena.addDecl(DeclNode(kind: .comptimeBlock(block), span: startSpan.merged(with: block.span)))
        }

        let attrs = parseAttributes()
        let written = [.kwPrivate, .kwInternal, .kwPackage, .kwPublic].contains(current.kind)
        let vis = parseVisibility()
        let isBlock = current.kind == .kwComptime && peek().kind == .lBrace || current.kind == .ident && isAsmStart
        if isBlock && (written || attrs.contains { $0.name != "when" }) {
            diagnostics.error(.syntax, "a module-scope `comptime` block or `asm` takes only `@when`", at: startSpan)
        }

        switch current.kind {
        case .kwComptime:
            if peek().kind == .lBrace {
                advance()
                let block = parseBlock()
                let decl = arena.addDecl(DeclNode(kind: .comptimeBlock(block), span: startSpan.merged(with: block.span)))
                arena.gates[decl] = attrs
                return decl
            }
            return parseFuncDecl(attrs: attrs, vis: vis, safetyComment: safetyComment, startSpan: startSpan)

        case .kwFunc, .kwInout, .kwSink:
            return parseFuncDecl(attrs: attrs, vis: vis, safetyComment: safetyComment, startSpan: startSpan)

        case .kwStatic:
            // `static func` vs `static IDENT : type`
            if peek().kind == .kwFunc || peek().kind == .kwInout || peek().kind == .kwSink {
                return parseFuncDecl(attrs: attrs, vis: vis, safetyComment: safetyComment, startSpan: startSpan)
            }
            return parseStaticDecl(attrs: attrs, vis: vis, startSpan: startSpan)

        case .kwLinear, .kwUnique, .kwCapability, .kwNonescaping, .kwStruct, .kwEnum:
            return parseStructOrEnumDecl(attrs: attrs, vis: vis, startSpan: startSpan)

        case .kwProtocol:
            return parseProtocolDecl(attrs: attrs, vis: vis, startSpan: startSpan)

        case .kwExtension:
            return parseExtensionDecl(attrs: attrs, vis: vis, safetyComment: safetyComment, startSpan: startSpan)

        case .kwConst:
            return parseConstDecl(attrs: attrs, vis: vis, startSpan: startSpan)

        case .kwDerive:
            return parseDeriveDecl(attrs: attrs, vis: vis, startSpan: startSpan)

        case .kwTypealias:
            return parseTypeAliasDecl(attrs: attrs, vis: vis, startSpan: startSpan)

        case .ident where isAsmStart:
            let stmt = parseAsmStmt(startSpan: startSpan)
            let decl = arena.addDecl(DeclNode(kind: .moduleAsm(stmt), span: arena[stmt].span))
                arena.gates[decl] = attrs
                if safetyComment != nil { arena.commentedDecls.insert(decl) }
                return decl

        default:
            if !attrs.isEmpty {
                diagnostics.error(.syntax, "expected declaration after attribute", at: current.span)
            }
            return nil
        }
    }

    private mutating func parseFuncDecl(
        attrs: [Attribute],
        vis: Visibility,
        safetyComment: String?,
        startSpan: SourceSpan
    ) -> DeclID {
        let isComptime = match(.kwComptime)
        let isStatic = match(.kwStatic)
        var recvMode: ParamMode? = nil
        if match(.kwInout) {
            recvMode = .inout
        } else if match(.kwSink) {
            recvMode = .sink
        }
        expect(.kwFunc, "expected `func`")
        let (name, _) = expectIdent("expected function name")
        let generics = current.kind == .lBracket ? parseGenericParams() : []
        let params = parseFuncParams()
        let isVariadic = variadicParams
        let effects = parseEffectClause()
        var returnType: TypeExprID? = nil
        if match(.arrow) {
            returnType = parseType()
        }
        let whereClause = parseWhereClause()
        var body: Block? = nil
        if current.kind == .lBrace {
            body = parseBlock()
        }
        // In an interface `...` stands for a body that is in another image (§13.1).
        var isOpaque = false
        if isInterface && current.kind == .dotDot && peek().kind == .dot {
            advance()
            advance()
            isOpaque = true
        }
        let endSpan = body?.span ?? previous.span
        if isVariadic && (!attrs.contains { $0.name == "extern" } || body != nil) {
            diagnostics.error(.syntax, "only a foreign `@extern` declaration ends in `...` (§12.3)", at: startSpan)
        }
        let fn = FuncDecl(
            attributes: attrs,
            visibility: vis,
            isComptime: isComptime,
            isStatic: isStatic,
            receiverMode: recvMode,
            name: name,
            generics: generics,
            params: params,
            effects: effects,
            returnType: returnType,
            whereClause: whereClause,
            body: body,
            safetyComment: safetyComment,
            span: startSpan.merged(with: endSpan)
        )
        var declared = fn
        declared.isVariadic = isVariadic
        declared.isOpaque = isOpaque
        return arena.addDecl(DeclNode(kind: .function(declared), span: fn.span))
    }

    private mutating func parseGenericParams() -> [GenericParam] {
        expect(.lBracket, "expected `[`")
        insideDelims += 1
        var params: [GenericParam] = []
        rejectEmptyList(.rBracket, "a generic parameter list")
        while !isAtEnd && current.kind != .rBracket {
            let before = index
            let start = current.span
            if match(.kwConst) {
                let (name, _) = expectIdent("expected constant generic parameter name")
                expect(.colon, "expected `:` after const generic parameter name")
                let ty = parseType()
                params.append(GenericParam(kind: .constant(name: name, type: ty), span: start.merged(with: previous.span)))
            } else if match(.kwUsing) {
                let (name, _) = expectIdent("expected capability row parameter name")
                let bound = match(.colon) ? parseBoundType() : nil
                params.append(GenericParam(kind: .capabilityRow(name: name, bound: bound), span: start.merged(with: previous.span)))
            } else if match(.kwThrows) {
                let (name, _) = expectIdent("expected error set parameter name")
                let bound = match(.colon) ? parseBoundType() : nil
                params.append(GenericParam(kind: .errorSet(name: name, bound: bound), span: start.merged(with: previous.span)))
            } else {
                let (name, nameSpan) = expectIdent("expected type parameter name")
                var bound: TypeExprID? = nil
                if match(.colon) {
                    bound = parseBoundType()
                }
                params.append(GenericParam(kind: .type(name: name, bound: bound), span: start.merged(with: bound != nil ? previous.span : nameSpan)))
            }
            if !matchListComma() { break }
            if index == before { advance() }
        }
        insideDelims -= 1
        expect(.rBracket, "expected `]` after generic parameters")
        return params
    }

    private var variadicParams = false

    private mutating func parseFuncParams() -> [FuncParam] {
        expect(.lParen, "expected `(` for parameter list")
        insideDelims += 1
        var params: [FuncParam] = []
        variadicParams = false
        while !isAtEnd && current.kind != .rParen {
            let before = index
            let start = current.span
            if current.kind == .dotDot && peek().kind == .dot && !params.isEmpty {
                advance()
                advance()
                variadicParams = true
                break
            }
            if skipDeclaredSelf() { continue }
            let (firstText, _) = expectIdent("expected parameter name or `_`", allowWildcard: true)
            let label: String?
            let name: String
            if current.kind == .ident {
                label = (firstText == "_") ? nil : firstText
                (name, _) = expectIdent("expected internal parameter name")
            } else {
                if firstText == "_" {
                    diagnostics.error(.syntax, "a parameter needs a name after `_`", at: current.span)
                }
                label = (firstText == "_") ? nil : firstText
                name = firstText
            }
            expect(.colon, "expected `:` after parameter name")
            let mode = parseParamMode()
            let ty = parseType()
            var defVal: ExprID? = nil
            if match(.eq) {
                defVal = parseExpr()
            }
            params.append(FuncParam(
                label: label,
                name: name,
                mode: mode,
                type: ty,
                defaultValue: defVal,
                span: start.merged(with: previous.span)
            ))
            if !matchListComma() { break }
            if index == before { advance() }
        }
        insideDelims -= 1
        expect(.rParen, "expected `)` after parameter list")
        return params
    }

    private mutating func parseParamMode() -> ParamMode {
        if match(.kwInout) { return .inout }
        if match(.kwSink) { return .sink }
        if current.kind == .amp {
            let amp = advance().span
            if isContextual("mut") && (peek().kind == .ident || peek().kind == .lBracket) {
                diagnostics.error(.syntax, "Vestra has no `&mut`: write `inout T` here, and `&x` at the call", at: amp)
                advance()
                return .inout
            }
            diagnostics.error(.syntax, "Vestra has no `&T`: write `T`; a parameter is borrowed unless it says `inout` or `sink`", at: amp)
            return .read
        }
        if isContextual("read") {
            advance()
            return .read
        }
        return .read
    }

    private mutating func parseEffectClause() -> EffectClause {
        var items: [RowItem] = []
        if match(.kwUsing) {
            items.append(parseRowItem())
            while match(.comma) {
                items.append(parseRowItem())
            }
        }
        var throwsTy: TypeExprID? = nil
        if match(.kwThrows) {
            expect(.lParen, "expected `(` after `throws`")
            insideDelims += 1
            throwsTy = parseErrorSetType()
            insideDelims -= 1
            expect(.rParen, "expected `)` after error type")
        }
        return EffectClause(capabilities: items.map(\.type), inoutCapabilities: items.map(\.isInout), throwsType: throwsTy)
    }

    private mutating func parseRowItem() -> RowItem {
        let isInout = match(.kwInout)
        return RowItem(isInout: isInout, type: parseType())
    }

    /// `type ('|' type)*`; more than one member yields a `.errorSet` node.
    private mutating func parseErrorSetType() -> TypeExprID {
        let first = parseType()
        if current.kind != .pipe { return first }
        var members = [first]
        while match(.pipe) { members.append(parseType()) }
        return arena.addType(TypeExprNode(kind: .errorSet(members), span: arena[first].span.merged(with: previous.span)))
    }

    private mutating func parseRowList() -> [RowItem] {
        expect(.lParen, "expected `(` to open a capability row")
        insideDelims += 1
        var items: [RowItem] = []
        while !isAtEnd && current.kind != .rParen {
            let before = index
            items.append(parseRowItem())
            if !match(.comma) { break }
            if index == before { advance() }
        }
        insideDelims -= 1
        expect(.rParen, "expected `)` after capability row")
        return items
    }

    private mutating func parseSetList() -> [TypeExprID] {
        expect(.lParen, "expected `(` to open an error set")
        insideDelims += 1
        var types: [TypeExprID] = []
        if current.kind != .rParen {
            types.append(parseType())
            while match(.pipe) { types.append(parseType()) }
        }
        insideDelims -= 1
        expect(.rParen, "expected `)` after error set")
        return types
    }

    /// `using (...)`, `throws (...)`, `using R = (...)` and `throws E = (...)` in brackets.
    private mutating func parseRowOrSetArg() -> GenericArgKind {
        let isRow = advance().kind == .kwUsing
        var name: String? = nil
        if current.kind == .ident {
            name = text(of: advance())
            expect(.eq, "expected `=` after associated row or set name")
        }
        if isRow {
            let items = parseRowList()
            if let name { return .assocRow(name: name, items: items) }
            return .row(items)
        }
        let types = parseSetList()
        if let name { return .assocSet(name: name, types: types) }
        return .errorSet(types)
    }

    private mutating func parseWhereClause() -> [WhereConstraint] {
        guard match(.kwWhere) else { return [] }
        let saved = allowClosureLiteral
        allowClosureLiteral = false
        var constraints: [WhereConstraint] = []
        repeat {
            let savedIndex = index
            let savedDelims = insideDelims
            let savedDiagCount = diagnostics.diagnostics.count
            let lhs = parseType()
            if diagnostics.diagnostics.count == savedDiagCount && match(.colon) {
                constraints.append(.bound(lhs, parseBoundType()))
                continue
            }
            if diagnostics.diagnostics.count == savedDiagCount && match(.eqEq) {
                let rhs = parseType()
                if diagnostics.diagnostics.count == savedDiagCount && (current.kind == .comma || current.kind == .lBrace || current.hasLeadingNewline) {
                    constraints.append(.sameType(lhs, rhs))
                    continue
                }
            }
            index = savedIndex
            insideDelims = savedDelims
            diagnostics.truncate(to: savedDiagCount)
            constraints.append(.predicate(parseExpr()))
        } while match(.comma)
        allowClosureLiteral = saved
        return constraints
    }

    private mutating func parseTypeAliasDecl(attrs: [Attribute], vis: Visibility, startSpan: SourceSpan) -> DeclID {
        expect(.kwTypealias, "expected `typealias`")
        let (name, _) = expectIdent("expected type alias name")
        let generics = current.kind == .lBracket ? parseGenericParams() : []
        expect(.eq, "expected `=` in `typealias`")
        let ty = parseType()
        let decl = TypeAliasDecl(attributes: attrs, visibility: vis, name: name, generics: generics, type: ty, span: startSpan.merged(with: previous.span))
        return arena.addDecl(DeclNode(kind: .typeAlias(decl), span: decl.span))
    }

    private mutating func parseStructOrEnumDecl(
        attrs: [Attribute],
        vis: Visibility,
        startSpan: SourceSpan
    ) -> DeclID {
        var modifiers: [StructModifier] = []
        while true {
            let modSpan = current.span
            let mod: StructModifier
            if match(.kwLinear) { mod = .linear }
            else if match(.kwUnique) { mod = .unique }
            else if match(.kwCapability) { mod = .capability }
            else if match(.kwNonescaping) { mod = .nonescaping }
            else { break }
            if modifiers.contains(mod) {
                diagnostics.error(.syntax, "duplicate modifier '\(mod.rawValue)'", at: modSpan)
            } else {
                if let last = modifiers.last, last == .nonescaping || (mod == .linear && last == .capability) {
                    diagnostics.error(.syntax, "'\(mod.rawValue)' is written before '\(last.rawValue)'", at: modSpan)
                }
                modifiers.append(mod)
            }
        }

        if match(.kwStruct) {
            // SPEC §14: ('linear' | 'unique')? 'nonescaping'? 'struct'
            if modifiers.contains(.linear) && modifiers.contains(.unique) {
                diagnostics.error(.syntax, "`linear` and `unique` cannot both appear on a struct", at: startSpan)
            }
            if modifiers.contains(.capability) && modifiers.contains(.unique) {
                diagnostics.error(.syntax, "`capability` and `unique` cannot both appear on a struct", at: startSpan)
            }
            let (name, _) = expectIdent("expected struct name")
            let generics = current.kind == .lBracket ? parseGenericParams() : []
            let whereClause = parseWhereClause()
            expect(.lBrace, "expected `{` to open struct body")
            var members: [StructMember] = []
            var sawSep = true
            while !isAtEnd && current.kind != .rBrace {
                let semi = consumeOptionalSemicolons()
                if current.kind == .rBrace { break }
                checkSeparator(sawSemicolon: semi || sawSep, afterFirst: !members.isEmpty, context: "struct members")
                let before = index
                let mStart = current.span
                let mSafety = current.leadingSafetyComment
                let mAttrs = parseAttributes()
                let mVis = parseVisibility()
                if current.kind == .kwLet || current.kind == .kwVar {
                    let isMut = advance().kind == .kwVar
                    let (fname, _) = expectIdent("expected field name")
                    expect(.colon, "expected `:` after field name")
                    let fty = parseType()
                    members.append(.field(FieldDecl(
                        attributes: mAttrs,
                        visibility: mVis,
                        isMutable: isMut,
                        name: fname,
                        type: fty,
                        span: mStart.merged(with: previous.span)
                    )))
                } else if match(.kwDeinit) {
                    let body = parseDeinitBody()
                    members.append(.deinit(attributes: mAttrs, visibility: mVis, body: body, span: mStart.merged(with: body.span)))
                } else if current.kind == .kwConst {
                    let c = parseConstDecl(attrs: mAttrs, vis: mVis, startSpan: mStart)
                    members.append(.decl(c))
                } else if current.kind == .kwFunc || current.kind == .kwComptime || current.kind == .kwStatic || current.kind == .kwInout || current.kind == .kwSink {
                    let fn = parseFuncDecl(attrs: mAttrs, vis: mVis, safetyComment: mSafety, startSpan: mStart)
                    members.append(.decl(fn))
                } else {
                    diagnostics.error(.syntax, "unexpected token '\(text(of: current))' in struct body", at: current.span)
                    advance()
                }
                if index == before { advance() }
                sawSep = consumeOptionalSemicolons()
            }
            let endSpan = expect(.rBrace, "expected `}` to close struct body").span
            let s = StructDecl(
                attributes: attrs,
                visibility: vis,
                modifiers: modifiers,
                name: name,
                generics: generics,
                whereClause: whereClause,
                members: members,
                span: startSpan.merged(with: endSpan)
            )
            return arena.addDecl(DeclNode(kind: .struct(s), span: s.span))
        }

        // Enum: SPEC §14: 'linear'? 'nonescaping'? 'enum'
        if modifiers.contains(.capability) {
            diagnostics.error(.syntax, "`capability` modifier is not valid on an `enum`", at: startSpan)
        }
        if modifiers.contains(.linear) && modifiers.contains(.unique) {
            diagnostics.error(.syntax, "`linear` and `unique` cannot both appear on an enum", at: startSpan)
        }
        expect(.kwEnum, "expected `struct` or `enum`")
        let (name, _) = expectIdent("expected enum name")
        let generics = current.kind == .lBracket ? parseGenericParams() : []
        var rawType: TypeExprID? = nil
        if match(.colon) {
            rawType = parseType()
        }
        let whereClause = parseWhereClause()
        expect(.lBrace, "expected `{` to open enum body")
        var members: [EnumMember] = []
        var sawSep = true
        while !isAtEnd && current.kind != .rBrace {
            let semi = consumeOptionalSemicolons()
            if current.kind == .rBrace { break }
            checkSeparator(sawSemicolon: semi || sawSep, afterFirst: !members.isEmpty, context: "enum members")
            let before = index
            if match(.kwCase) {
                members.append(.case(parseEnumVariant(caseStart: previous.span)))
                // Allow comma-separated enum variants: `case a(Int), b = 2, c`
                while match(.comma) {
                    let vBefore = index
                    members.append(.case(parseEnumVariant(caseStart: current.span)))
                    if index == vBefore { advance() }
                }
            } else {
                let mStart = current.span
                let mSafety = current.leadingSafetyComment
                let mAttrs = parseAttributes()
                let mVis = parseVisibility()
                if match(.kwDeinit) {
                    let body = parseDeinitBody()
                    members.append(.deinit(attributes: mAttrs, visibility: mVis, body: body, span: mStart.merged(with: body.span)))
                } else if current.kind == .kwConst {
                    members.append(.decl(parseConstDecl(attrs: mAttrs, vis: mVis, startSpan: mStart)))
                } else if current.kind == .kwFunc || current.kind == .kwComptime || current.kind == .kwStatic || current.kind == .kwInout || current.kind == .kwSink {
                    members.append(.decl(parseFuncDecl(attrs: mAttrs, vis: mVis, safetyComment: mSafety, startSpan: mStart)))
                } else {
                    diagnostics.error(.syntax, "unexpected token '\(text(of: current))' in enum body", at: current.span)
                    advance()
                }
            }
            if index == before { advance() }
            sawSep = consumeOptionalSemicolons()
        }
        let endSpan = expect(.rBrace, "expected `}` to close enum body").span
        let e = EnumDecl(
            attributes: attrs,
            visibility: vis,
            modifiers: modifiers,
            name: name,
            generics: generics,
            rawType: rawType,
            whereClause: whereClause,
            members: members,
            span: startSpan.merged(with: endSpan)
        )
        return arena.addDecl(DeclNode(kind: .enum(e), span: e.span))
    }

    private mutating func parseEnumVariant(caseStart: SourceSpan) -> EnumCaseDecl {
        let (cname, cnameSpan) = expectIdent("expected enum case name")
        var payloads: [EnumCasePayload] = []
        var rawVal: ExprID? = nil
        if match(.lParen) {
            insideDelims += 1
            while !isAtEnd && current.kind != .rParen {
                let before = index
                let pStart = current.span
                var label: String? = nil
                if current.kind == .ident && peek().kind == .colon {
                    label = text(of: advance())
                    advance() // ':'
                }
                let pty = parseType()
                payloads.append(EnumCasePayload(label: label, type: pty, span: pStart.merged(with: previous.span)))
                if !matchListComma() { break }
                if index == before { advance() }
            }
            insideDelims -= 1
            expect(.rParen, "expected `)` after enum case payload")
        } else if match(.eq) {
            rawVal = parseExpr()
        }
        return EnumCaseDecl(
            name: cname,
            payloads: payloads,
            rawValue: rawVal,
            span: caseStart.merged(with: rawVal != nil || !payloads.isEmpty ? previous.span : cnameSpan)
        )
    }

    private mutating func parseProtocolDecl(attrs: [Attribute], vis: Visibility, startSpan: SourceSpan) -> DeclID {
        expect(.kwProtocol, "expected `protocol`")
        let (name, _) = expectIdent("expected protocol name")
        let generics = current.kind == .lBracket ? parseGenericParams() : []
        var supers: [TypeExprID] = []
        if match(.colon) {
            supers.append(parseType())
            while match(.comma) {
                supers.append(parseType())
            }
        }
        let whereClause = parseWhereClause()
        expect(.lBrace, "expected `{` to open protocol body")
        var members: [ProtocolMember] = []
        var sawSep = true
        while !isAtEnd && current.kind != .rBrace {
            let semi = consumeOptionalSemicolons()
            if current.kind == .rBrace { break }
            checkSeparator(sawSemicolon: semi || sawSep, afterFirst: !members.isEmpty, context: "protocol members")
            let before = index
            let mStart = current.span
            if isContextual("type") {
                advance()
                let (tname, _) = expectIdent("expected associated type name")
                var bound: TypeExprID? = nil
                if match(.colon) {
                    bound = parseBoundType()
                }
                members.append(.assocType(name: tname, bound: bound, span: mStart.merged(with: previous.span)))
            } else if current.kind == .kwUsing || current.kind == .kwThrows {
                let isRow = advance().kind == .kwUsing
                let (aname, _) = expectIdent("expected associated row or set name")
                let bound = match(.colon) ? parseBoundType() : nil
                let span = mStart.merged(with: previous.span)
                members.append(isRow ? .assocRow(name: aname, bound: bound, span: span) : .assocSet(name: aname, bound: bound, span: span))
            } else if current.kind == .kwComptime && peek().kind == .lBrace {
                advance()
                let block = parseBlock()
                members.append(.comptimeRequirement(block, span: mStart.merged(with: block.span)))
            } else {
                let mAttrs = parseAttributes()
                if [.kwPrivate, .kwInternal, .kwPackage, .kwPublic].contains(current.kind) {
                    diagnostics.error(.syntax, "a protocol member takes no visibility", at: current.span)
                }
                let mVis = parseVisibility()
                if current.kind == .kwFunc || current.kind == .kwComptime || current.kind == .kwStatic || current.kind == .kwInout || current.kind == .kwSink {
                    let fn = parseFuncDecl(attrs: mAttrs, vis: mVis, safetyComment: nil, startSpan: mStart)
                    if case .function(let f) = arena[fn].kind {
                        if f.isComptime && f.body == nil {
                            diagnostics.error(.syntax, "a `comptime` default needs its block", at: f.span)
                        } else if !f.isComptime && f.body != nil {
                            diagnostics.error(.syntax, "only a `comptime func` requirement has a body", at: f.span)
                        }
                    }
                    members.append(.decl(fn))
                } else {
                    diagnostics.error(.syntax, "unexpected token '\(text(of: current))' in protocol body", at: current.span)
                    advance()
                }
            }
            if index == before { advance() }
            sawSep = consumeOptionalSemicolons()
        }
        let endSpan = expect(.rBrace, "expected `}` to close protocol body").span
        let proto = ProtocolDecl(
            attributes: attrs,
            visibility: vis,
            name: name,
            generics: generics,
            superProtocols: supers,
            whereClause: whereClause,
            members: members,
            span: startSpan.merged(with: endSpan)
        )
        return arena.addDecl(DeclNode(kind: .protocol(proto), span: proto.span))
    }

    private mutating func parseExtensionDecl(
        attrs: [Attribute],
        vis: Visibility,
        safetyComment: String?,
        startSpan: SourceSpan
    ) -> DeclID {
        expect(.kwExtension, "expected `extension`")
        let generics = current.kind == .lBracket ? parseGenericParams() : []
        let target = parseType()
        var conformances: [TypeExprID] = []
        if match(.colon) {
            conformances.append(parseType())
            while match(.comma) {
                conformances.append(parseType())
            }
        }
        let whereClause = parseWhereClause()
        expect(.lBrace, "expected `{` to open extension body")
        var members: [ExtensionMember] = []
        var sawSep = true
        while !isAtEnd && current.kind != .rBrace {
            let semi = consumeOptionalSemicolons()
            if current.kind == .rBrace { break }
            checkSeparator(sawSemicolon: semi || sawSep, afterFirst: !members.isEmpty, context: "extension members")
            let before = index
            let mStart = current.span
            if isContextual("type") {
                advance()
                let (tname, _) = expectIdent("expected associated type name")
                expect(.eq, "expected `=` in associated type binding")
                let ty = parseType()
                members.append(.assocTypeBinding(name: tname, type: ty, span: mStart.merged(with: previous.span)))
            } else if current.kind == .kwUsing || current.kind == .kwThrows {
                let isRow = advance().kind == .kwUsing
                let (aname, _) = expectIdent("expected associated row or set name")
                expect(.eq, "expected `=` in associated row or set binding")
                if isRow {
                    let items = parseRowList()
                    members.append(.assocRowBinding(name: aname, items: items, span: mStart.merged(with: previous.span)))
                } else {
                    let types = parseSetList()
                    members.append(.assocSetBinding(name: aname, types: types, span: mStart.merged(with: previous.span)))
                }
            } else {
                let mSafety = current.leadingSafetyComment
                let mAttrs = parseAttributes()
                let mVis = parseVisibility()
                if current.kind == .kwConst {
                    members.append(.decl(parseConstDecl(attrs: mAttrs, vis: mVis, startSpan: mStart)))
                } else if current.kind == .kwFunc || current.kind == .kwComptime || current.kind == .kwStatic || current.kind == .kwInout || current.kind == .kwSink {
                    members.append(.decl(parseFuncDecl(attrs: mAttrs, vis: mVis, safetyComment: mSafety, startSpan: mStart)))
                } else {
                    diagnostics.error(.syntax, "unexpected token '\(text(of: current))' in extension body", at: current.span)
                    advance()
                }
            }
            if index == before { advance() }
            sawSep = consumeOptionalSemicolons()
        }
        let endSpan = expect(.rBrace, "expected `}` to close extension body").span
        let ext = ExtensionDecl(
            attributes: attrs,
            visibility: vis,
            generics: generics,
            targetType: target,
            conformances: conformances,
            whereClause: whereClause,
            members: members,
            safetyComment: safetyComment,
            span: startSpan.merged(with: endSpan)
        )
        return arena.addDecl(DeclNode(kind: .extension(ext), span: ext.span))
    }

    private mutating func parseConstDecl(attrs: [Attribute], vis: Visibility, startSpan: SourceSpan) -> DeclID {
        expect(.kwConst, "expected `const`")
        let (name, _) = expectIdent("expected constant name")
        var ty: TypeExprID? = nil
        if match(.colon) {
            ty = parseType()
        }
        if current.hasLeadingNewline && previous.kind != .colon {
            diagnostics.error(.syntax, "a line beginning with `=` does not continue the one before", at: current.span)
        }
        expect(.eq, "expected `=` in `const` declaration")
        let value = parseExpr()
        let c = ConstDecl(
            attributes: attrs,
            visibility: vis,
            name: name,
            type: ty,
            value: value,
            span: startSpan.merged(with: previous.span)
        )
        return arena.addDecl(DeclNode(kind: .const(c), span: c.span))
    }

    private mutating func parseStaticDecl(attrs: [Attribute], vis: Visibility, startSpan: SourceSpan) -> DeclID {
        expect(.kwStatic, "expected `static`")
        let (name, _) = expectIdent("expected static name")
        expect(.colon, "expected `:` and type in `static` declaration")
        let ty = parseType()
        var val: ExprID? = nil
        if match(.eq) {
            val = parseExpr()
        }
        let s = StaticDecl(
            attributes: attrs,
            visibility: vis,
            name: name,
            type: ty,
            value: val,
            span: startSpan.merged(with: previous.span)
        )
        return arena.addDecl(DeclNode(kind: .static(s), span: s.span))
    }

    private mutating func parseDeriveDecl(attrs: [Attribute], vis: Visibility, startSpan: SourceSpan) -> DeclID {
        expect(.kwDerive, "expected `derive`")
        let generics = current.kind == .lBracket ? parseGenericParams() : []
        expect(.lParen, "expected `(` after `derive`")
        insideDelims += 1
        var protos: [TypeExprID] = [parseType()]
        while match(.comma) {
            protos.append(parseType())
        }
        insideDelims -= 1
        expect(.rParen, "expected `)` after derive protocol list")
        expect(.kwFor, "expected `for` in `derive` declaration")
        let target = parseType()
        let whereClause = parseWhereClause()
        let d = DeriveDecl(
            attributes: attrs,
            visibility: vis,
            generics: generics,
            protocols: protos,
            targetType: target,
            whereClause: whereClause,
            span: startSpan.merged(with: previous.span)
        )
        return arena.addDecl(DeclNode(kind: .derive(d), span: d.span))
    }

    // MARK: - Type Expressions

    private mutating func parseBoundType() -> TypeExprID {
        let first = parseType()
        if current.kind != .amp {
            return first
        }
        var parts = [first]
        let start = arena[first].span
        while match(.amp) {
            parts.append(parseType())
        }
        return arena.addType(TypeExprNode(kind: .composition(parts), span: start.merged(with: previous.span)))
    }

    private mutating func parseType() -> TypeExprID {
        let base = parsePrimaryType()
        var result = base
        // Postfix `?` binds tighter than leading `[N]` because parsePrimaryType for `[N]T` calls parseType() for `T`.
        while (current.kind == .question || current.kind == .questionQuestion) && continuesLine {
            let token = advance()
            let fullSpan = arena[result].span.merged(with: token.span)
            for _ in 0..<(token.kind == .questionQuestion ? 2 : 1) {
                result = arena.addType(TypeExprNode(kind: .optional(result), span: fullSpan))
            }
        }
        return result
    }

    private mutating func parsePrimaryType() -> TypeExprID {
        let start = current.span

        if current.kind == .amp {
            diagnostics.error(.syntax, "a type has no `&`: write `T`, or `inout T` for a parameter that is changed", at: current.span)
            advance()
            if isContextual("mut") && peek().kind == .ident { advance() }
            return parsePrimaryType()
        }

        // `some Bound` / `dyn Bound`
        if match(.kwSome) {
            let bounds = parseBoundList()
            return arena.addType(TypeExprNode(kind: .someBound(bounds), span: start.merged(with: previous.span)))
        }
        if match(.kwDyn) {
            let bounds = parseBoundList()
            return arena.addType(TypeExprNode(kind: .dynBound(bounds), span: start.merged(with: previous.span)))
        }

        // Function type starting with `@attr`, `nonescaping`, or `[Brand](...) -> R`
        if current.kind == .at || current.kind == .kwNonescaping || current.kind == .kwLinear || current.kind == .kwFn {
            return parseFunctionType()
        }

        // Fixed array `[const-expr]T`
        if match(.lBracket) {
            insideDelims += 1
            let countExpr = parseExpr()
            insideDelims -= 1
            expect(.rBracket, "expected `]` after array length")
            let elemType = parseType()
            return arena.addType(TypeExprNode(kind: .array(count: countExpr, element: elemType), span: start.merged(with: previous.span)))
        }

        // Tuple `(T1, T2)`, grouped `(T)`, or function type `(...) effects? -> R`
        if current.kind == .lParen {
            if isParenFunctionTypeStart() {
                return parseFunctionType()
            }
            advance() // '('
            insideDelims += 1
            if current.kind == .rParen {
                let end = advance().span
                insideDelims -= 1
                diagnostics.error(.syntax, "`()` is not a type: write `Unit`", at: start.merged(with: end))
                return arena.addType(TypeExprNode(kind: .tuple([]), span: start.merged(with: end)))
            }
            let first = parseType()
            if matchListComma() {
                var elems = [first]
                while !isAtEnd && current.kind != .rParen {
                    elems.append(parseType())
                    if !matchListComma() { break }
                }
                if elems.count < 2 {
                    diagnostics.error(.syntax, "a tuple has two or more elements", at: current.span)
                }
                insideDelims -= 1
                let end = expect(.rParen, "expected `)` after tuple type").span
                return arena.addType(TypeExprNode(kind: .tuple(elems), span: start.merged(with: end)))
            }
            insideDelims -= 1
            expect(.rParen, "expected `)` after grouped type")
            return first
        }

        // Named type `dotted gargs?`
        let path: DottedName
        if current.kind == .kwSelfUpper {
            let tok = advance()
            path = DottedName(parts: ["Self"], span: tok.span)
        } else {
            path = parseDottedName()
        }
        var gargs: [GenericArg] = []
        if current.kind == .lBracket && continuesLine {
            gargs = parseGenericArgs()
        }
        return arena.addType(TypeExprNode(kind: .named(path: path, genericArgs: gargs), span: start.merged(with: previous.span)))
    }

    private mutating func parseBoundList() -> [TypeExprID] {
        var bounds: [TypeExprID] = []
        repeat {
            let grouped = current.kind == .lParen
            let bound = parseType()
            if case .optional = arena[bound].kind, !grouped {
                diagnostics.error(.syntax, "`?` does not apply to a `dyn` or `some` bound: write `(dyn P)?`", at: arena[bound].span)
            }
            bounds.append(bound)
        } while match(.amp)
        return bounds
    }

    /// Whether the current token can continue what precedes it (§3 rule 1).
    private var continuesLine: Bool {
        !current.hasLeadingNewline || insideDelims > 0
    }

    private var isTrailingSeparator: Bool {
        previous.kind == .comma && [.rParen, .rBracket, .fatArrow].contains(current.kind)
    }

    /// The `,` between two items of a list. Only an array literal may end in one.
    private mutating func matchListComma() -> Bool {
        guard match(.comma) else { return false }
        if isTrailingSeparator {
            diagnostics.error(.syntax, "a trailing comma is only allowed in an array literal", at: previous.span)
        }
        return true
    }

    private mutating func rejectEmptyList(_ closing: TokenKind, _ what: String) {
        if current.kind == closing {
            diagnostics.error(.syntax, "\(what) may not be empty", at: current.span)
        }
    }

    private func isParenFunctionTypeStart() -> Bool {
        guard current.kind == .lParen else { return false }
        var depth = 0
        var i = 0
        while true {
            let tok = peek(i)
            if tok.kind == .eof { return false }
            if tok.kind == .lParen { depth += 1 }
            else if tok.kind == .rParen {
                depth -= 1
                if depth == 0 {
                    let after = peek(i + 1).kind
                    return after == .arrow || after == .kwUsing || after == .kwThrows
                }
            }
            i += 1
        }
    }

    private mutating func parseFunctionType() -> TypeExprID {
        let start = current.span
        let attrs = parseTypeAttributes()
        let isNonescaping = match(.kwNonescaping)
        let isLinear = match(.kwLinear)
        let isFnPointer = !isNonescaping && !isLinear && match(.kwFn)
        if isFnPointer && (current.kind != .lParen || current.hasLeadingNewline) {
            return arena.addType(TypeExprNode(kind: .handlerPointer(attributes: attrs), span: start.merged(with: previous.span)))
        }
        var brands: [String] = []
        if match(.lBracket) {
            insideDelims += 1
            while !isAtEnd && current.kind != .rBracket {
                let (b, _) = expectIdent("expected brand parameter name")
                brands.append(b)
                if !match(.comma) { break }
            }
            insideDelims -= 1
            expect(.rBracket, "expected `]` after brand parameters")
        }
        expect(.lParen, "expected `(` in function type")
        insideDelims += 1
        var params: [FnTypeParam] = []
        while !isAtEnd && current.kind != .rParen {
            let mode = parseParamMode()
            let ty = parseType()
            params.append(FnTypeParam(mode: mode, type: ty))
            if !match(.comma) { break }
        }
        insideDelims -= 1
        expect(.rParen, "expected `)` in function type")
        let effects = parseEffectClause()
        expect(.arrow, "expected `->` in function type")
        let ret = parseType()
        return arena.addType(TypeExprNode(
            kind: .function(
                attributes: attrs,
                isNonescaping: isNonescaping,
                isLinear: isLinear,
                isFnPointer: isFnPointer,
                brands: brands,
                params: params,
                effects: effects,
                returnType: ret
            ),
            span: start.merged(with: previous.span)
        ))
    }

    /// Attributes of a type. Only the ones that take arguments may consume a `(`,
    /// which otherwise opens the parameter list of a function type.
    private mutating func parseTypeAttributes() -> [Attribute] {
        var attrs: [Attribute] = []
        while current.kind == .at {
            let takesArgs = ["without", "extern", "stack"].contains(text(of: peek()))
            if takesArgs {
                attrs.append(parseOneAttribute(allowParenArgs: true))
            } else {
                attrs.append(parseOneAttribute(allowParenArgs: false))
            }
        }
        return attrs
    }

    private mutating func parseGenericArgs() -> [GenericArg] {
        expect(.lBracket, "expected `[`")
        insideDelims += 1
        var args: [GenericArg] = []
        rejectEmptyList(.rBracket, "a generic argument list")
        while !isAtEnd && current.kind != .rBracket {
            let before = index
            let start = current.span
            if current.kind == .kwUsing || current.kind == .kwThrows {
                let kind = parseRowOrSetArg()
                args.append(GenericArg(kind: kind, span: start.merged(with: previous.span)))
            } else if current.kind == .ident && peek().kind == .eq {
                let name = text(of: advance())
                advance() // '='
                let ty = parseType()
                args.append(GenericArg(kind: .assocBinding(name: name, type: ty), span: start.merged(with: previous.span)))
            } else if let ty = tryParseErrorSetArg() {
                args.append(GenericArg(kind: .type(ty), span: start.merged(with: previous.span)))
            } else if let ty = tryParseTypeFollowedBy([.comma, .rBracket]) {
                args.append(GenericArg(kind: .type(ty), span: start.merged(with: previous.span)))
            } else {
                let e = parseExpr()
                args.append(GenericArg(kind: .expr(e), span: start.merged(with: previous.span)))
            }
            if !matchListComma() { break }
            if index == before { advance() }
        }
        insideDelims -= 1
        expect(.rBracket, "expected `]` after generic arguments")
        return args
    }

    /// `A | B` as the error argument of `Result`, in a type position.
    private mutating func tryParseErrorSetArg() -> TypeExprID? {
        guard tryParseTypeFollowedBy([.pipe]) != nil else { return nil }
        index = errorSetStart
        return parseErrorSetType()
    }

    /// Speculatively parses a `TypeExpr` and commits only if zero diagnostics were emitted
    /// and the next token is one of `terminators`.
    private mutating func tryParseTypeFollowedBy(_ terminators: [TokenKind]) -> TypeExprID? {
        let savedIndex = index
        let savedDelims = insideDelims
        let savedDiagCount = diagnostics.diagnostics.count
        let ty = parseType()
        if diagnostics.diagnostics.count == savedDiagCount && terminators.contains(current.kind) {
            errorSetStart = savedIndex
            return ty
        }
        index = savedIndex
        insideDelims = savedDelims
        diagnostics.truncate(to: savedDiagCount)
        return nil
    }

    // MARK: - Blocks & Statements

    private mutating func parseBlock() -> Block {
        let start = expect(.lBrace, "expected `{`").span
        // SPEC §3 Rule 1: a `{` opened inside `(` or `[` separates by newline within its own body.
        let savedDelims = insideDelims
        insideDelims = 0
        var stmts: [StmtID] = []
        var sawSep = true
        while !isAtEnd && current.kind != .rBrace {
            let semi = consumeOptionalSemicolons()
            if current.kind == .rBrace { break }
            checkSeparator(sawSemicolon: semi || sawSep, afterFirst: !stmts.isEmpty, context: "statements")
            let before = index
            stmts.append(parseStatement())
            sawSep = consumeOptionalSemicolons()
            if index == before {
                advance()
            }
        }
        insideDelims = savedDelims
        let end = expect(.rBrace, "expected `}`").span
        return Block(statements: stmts, span: start.merged(with: end))
    }

    private mutating func parseStatement() -> StmtID {
        let start = current.span
        let safetyComment = current.leadingSafetyComment
        statementSafetyComment = safetyComment

        // `let` / `var` binding
        if current.kind == .kwLet || current.kind == .kwVar {
            let keyword = advance().kind
            let isMut = skipForeignMut() || keyword == .kwVar
            let pat = parsePattern(inCase: false)
            var ty: TypeExprID? = nil
            if match(.colon) {
                ty = parseType()
            }
            if let ty, current.kind != .eq, case .ident(let name) = arena[pat].kind {
                return arena.addStmt(StmtNode(kind: .declare(isMutable: isMut, name: name, type: ty), span: start.merged(with: previous.span)))
            }
            expect(.eq, "expected `=` in binding statement")
            let value = parseExpr()
            return arena.addStmt(StmtNode(
                kind: .binding(isMutable: isMut, pattern: pat, type: ty, value: value),
                span: start.merged(with: previous.span)
            ))
        }

        if let elseIndex = guardElse() {
            return rejectGuard(elseIndex)
        }

        // `_ = expr`
        if isContextual("_") && peek().kind == .eq {
            advance() // '_'
            advance() // '='
            let value = parseExpr()
            return arena.addStmt(StmtNode(kind: .discard(value), span: start.merged(with: previous.span)))
        }

        // `return expr?`
        if match(.kwReturn) {
            var val: ExprID? = nil
            // A line beginning with `.` continues this one (§3 rule 3).
            if !isAtEnd && (!current.hasLeadingNewline || current.kind == .dot) && current.kind != .rBrace && current.kind != .semicolon {
                val = parseExpr()
            }
            return arena.addStmt(StmtNode(kind: .return(val), span: start.merged(with: previous.span)))
        }

        // `break IDENT?` / `continue IDENT?`
        if match(.kwBreak) {
            var label: String? = nil
            if current.kind == .ident && !current.hasLeadingNewline {
                label = text(of: advance())
            }
            return arena.addStmt(StmtNode(kind: .break(label: label), span: start.merged(with: previous.span)))
        }
        if match(.kwContinue) {
            var label: String? = nil
            if current.kind == .ident && !current.hasLeadingNewline {
                label = text(of: advance())
            }
            return arena.addStmt(StmtNode(kind: .continue(label: label), span: start.merged(with: previous.span)))
        }

        // Labeled loop `label: for ...` / `label: while ...`
        if current.kind == .ident && peek().kind == .colon && (peek(2).kind == .kwFor || peek(2).kind == .kwWhile) {
            let label = text(of: advance())
            advance() // ':'
            if current.kind == .kwFor {
                return parseForStmt(label: label, startSpan: start)
            } else {
                return parseWhileStmt(label: label, startSpan: start)
            }
        }

        if current.kind == .kwFor {
            return parseForStmt(label: nil, startSpan: start)
        }
        if current.kind == .kwWhile {
            return parseWhileStmt(label: nil, startSpan: start)
        }

        if current.kind == .kwWith {
            return parseWithStmt(startSpan: start, safetyComment: safetyComment)
        }

        if match(.kwDefer) {
            let body = parseBlock()
            return arena.addStmt(StmtNode(kind: .defer(body), span: start.merged(with: body.span)))
        }

        // `asm(...) { "..." }` or `asm { "..." }` (SPEC §14)
        if isAsmStart {
            return parseAsmStmt(startSpan: start)
        }

        // Expression or assignment `lvalue assign-op expr`
        let parenthesized = current.kind == .lParen
        let expr = parseExpr()
        if let assignOp = assignOpFor(current.kind), continuesLine {
            if parenthesized {
                diagnostics.error(.syntax, "the target of an assignment may not be parenthesized", at: arena[expr].span)
            }
            advance()
            let rhs = parseExpr()
            return arena.addStmt(StmtNode(
                kind: .assign(target: expr, op: assignOp, value: rhs),
                span: start.merged(with: previous.span)
            ))
        }

        return arena.addStmt(StmtNode(kind: .expr(expr), span: arena[expr].span))
    }

    private var isAsmStart: Bool {
        isContextual("asm") && (peek().kind == .lParen || peek().kind == .lBrace) && !peek().hasLeadingNewline
    }

    private mutating func parseWithStmt(startSpan: SourceSpan, safetyComment: String?) -> StmtID {
        expect(.kwWith, "expected `with`")
        var bindings: [WithBinding] = []
        repeat {
            let bStart = current.span
            let cap = parseType()
            var val: ExprID? = nil
            var isInout = false
            if match(.eq) {
                isInout = match(.amp)
                let saved = allowClosureLiteral
                allowClosureLiteral = false
                val = parseExpr()
                allowClosureLiteral = saved
            }
            bindings.append(WithBinding(capability: cap, value: val, isInout: isInout, span: bStart.merged(with: previous.span)))
        } while match(.comma)
        let body = parseBlock()
        return arena.addStmt(StmtNode(
            kind: .with(bindings: bindings, body: body, safetyComment: safetyComment),
            span: startSpan.merged(with: body.span)
        ))
    }

    private mutating func parseAsmStmt(startSpan: SourceSpan) -> StmtID {
        advance() // 'asm'
        let hasArgs = match(.lParen)
        insideDelims += 1
        var args: [AsmArg] = []
        while hasArgs && !isAtEnd && current.kind != .rParen {
            let before = index
            let aStart = current.span
            if isContextual("volatile") {
                advance()
                expect(.colon, "expected `:` after `volatile`")
                let val: Bool
                if match(.kwTrue) { val = true }
                else if match(.kwFalse) { val = false }
                else {
                    diagnostics.error(.syntax, "expected `true` or `false` for `volatile`", at: current.span)
                    val = false
                }
                args.append(AsmArg(kind: .volatile(val), span: aStart.merged(with: previous.span)))
            } else if match(.kwIn) {
                expect(.colon, "expected `:` after `in`")
                let opnds = parseAsmOperandList()
                args.append(AsmArg(kind: .input(opnds), span: aStart.merged(with: previous.span)))
            } else if isContextual("out") {
                advance()
                expect(.colon, "expected `:` after `out`")
                let opnds = parseAsmOperandList()
                args.append(AsmArg(kind: .output(opnds), span: aStart.merged(with: previous.span)))
            } else if match(.kwInout) {
                expect(.colon, "expected `:` after `inout`")
                let opnds = parseAsmOperandList()
                args.append(AsmArg(kind: .inout(opnds), span: aStart.merged(with: previous.span)))
            } else if isContextual("clobbers") {
                advance()
                expect(.colon, "expected `:` after `clobbers`")
                expect(.lBracket, "expected `[` after `clobbers:`")
                var clobbers: [String] = []
                while !isAtEnd && current.kind != .rBracket {
                    let cBefore = index
                    if current.kind == .stringLiteral {
                        clobbers.append(text(of: advance()))
                    } else {
                        diagnostics.error(.syntax, "expected string literal in `clobbers` list", at: current.span)
                        advance()
                    }
                    if !match(.comma) { break }
                    if index == cBefore { advance() }
                }
                expect(.rBracket, "expected `]` after `clobbers` list")
                args.append(AsmArg(kind: .clobbers(clobbers), span: aStart.merged(with: previous.span)))
            } else if isContextual("lateout") || isContextual("sym") {
                let word = text(of: advance())
                expect(.colon, "expected `:` after `\(word)`")
                let opnds = parseAsmOperandList()
                args.append(AsmArg(kind: word == "sym" ? .symbol(opnds) : .lateOutput(opnds), span: aStart.merged(with: previous.span)))
            } else if match(.kwConst) {
                expect(.colon, "expected `:` after `const`")
                let opnds = parseAsmOperandList()
                args.append(AsmArg(kind: .constant(opnds), span: aStart.merged(with: previous.span)))
            } else if isContextual("options") {
                advance()
                expect(.colon, "expected `:` after `options`")
                expect(.lBracket, "expected `[` after `options:`")
                var options: [String] = []
                while current.kind == .ident {
                    options.append(text(of: advance()))
                    if !match(.comma) { break }
                }
                expect(.rBracket, "expected `]` after `options` list")
                args.append(AsmArg(kind: .options(options), span: aStart.merged(with: previous.span)))
            } else {
                diagnostics.error(.syntax, "expected `asm` argument", at: current.span)
                advance()
            }
            if !match(.comma) { break }
            if index == before { advance() }
        }
        insideDelims -= 1
        if hasArgs {
            expect(.rParen, "expected `)` after `asm` arguments")
        }
        expect(.lBrace, "expected `{` after `asm(...)`")
        var templates: [String] = []
        while !isAtEnd && current.kind != .rBrace {
            consumeOptionalSemicolons()
            if current.kind == .rBrace { break }
            if current.kind == .stringLiteral {
                templates.append(text(of: advance()))
            } else {
                diagnostics.error(.syntax, "expected assembly template string literal", at: current.span)
                advance()
            }
            consumeOptionalSemicolons()
        }
        if templates.isEmpty {
            diagnostics.error(.syntax, "`asm` block must contain at least one template string", at: current.span)
        }
        let end = expect(.rBrace, "expected `}` after `asm` template").span
        return arena.addStmt(StmtNode(kind: .asm(args: args, templates: templates), span: startSpan.merged(with: end)))
    }

    private mutating func parseAsmOperandList() -> [AsmOperand] {
        expect(.lBracket, "expected `[` for `asm` operand list")
        var opnds: [AsmOperand] = []
        while !isAtEnd && current.kind != .rBracket {
            let before = index
            let oStart = current.span
            let reg: String
            let isRegStr: Bool
            if current.kind == .ident {
                reg = text(of: advance())
                isRegStr = false
            } else if current.kind == .stringLiteral {
                reg = text(of: advance())
                isRegStr = true
            } else {
                diagnostics.error(.syntax, "expected register identifier or string in `asm` operand", at: current.span)
                reg = "<error>"
                isRegStr = false
            }
            expect(.colon, "expected `:` after register constraint")
            let isInout = match(.amp)
            let expr = parseExpr()
            opnds.append(AsmOperand(
                register: reg,
                isRegisterString: isRegStr,
                isInout: isInout,
                expr: expr,
                span: oStart.merged(with: previous.span)
            ))
            if !match(.comma) { break }
            if index == before { advance() }
        }
        expect(.rBracket, "expected `]` after `asm` operand list")
        return opnds
    }

    private mutating func parseForStmt(label: String?, startSpan: SourceSpan) -> StmtID {
        expect(.kwFor, "expected `for`")
        if let end = threePartForEnd() {
            diagnostics.error(.syntax, "Vestra has no three-part `for`: count over a range, `for i in 0..<n { ... }`", at: current.span)
            index = end
            let body = parseBlock()
            return arena.addStmt(StmtNode(kind: .defer(body), span: startSpan.merged(with: body.span)))
        }
        let pat = parseBinder()
        expect(.kwIn, "expected `in` in `for` loop")
        if case .inoutBinding = arena[pat].kind, current.kind == .kwSink {
            diagnostics.error(.syntax, "`for inout` cannot take with `sink`", at: current.span)
        }
        let isSink = match(.kwSink)
        let saved = allowClosureLiteral
        allowClosureLiteral = false
        let iterable = parseExpr()
        allowClosureLiteral = saved
        let body = parseBlock()
        return arena.addStmt(StmtNode(
            kind: .for(label: label, pattern: pat, isSink: isSink, iterable: iterable, body: body),
            span: startSpan.merged(with: body.span)
        ))
    }

    private mutating func parseWhileStmt(label: String?, startSpan: SourceSpan) -> StmtID {
        expect(.kwWhile, "expected `while`")
        let saved = allowClosureLiteral
        allowClosureLiteral = false
        let cond: WhileCondition
        if skipForeignCase("while") {
            cond = .expr(parseExpr())
        } else if current.kind == .kwLet || current.kind == .kwInout || current.kind == .kwVar {
            if !rejectVarCondition("while") { _ = match(.kwLet) }
            let pat = parseBinder()
            expect(.eq, "expected `=` in `while let`")
            let isSink = match(.kwSink)
            let scrut = parseExpr()
            cond = .let(pattern: pat, isSink: isSink, scrutinee: scrut)
        } else {
            let expr = parseExpr()
            cond = .expr(expr)
        }
        allowClosureLiteral = saved
        let body = parseBlock()
        return arena.addStmt(StmtNode(
            kind: .while(label: label, condition: cond, body: body),
            span: startSpan.merged(with: body.span)
        ))
    }

    private func assignOpFor(_ kind: TokenKind) -> AssignOp? {
        switch kind {
        case .eq: return .assign
        case .plusEq: return .addAssign
        case .minusEq: return .subAssign
        case .ampPlusEq: return .wrapAddAssign
        case .ampMinusEq: return .wrapSubAssign
        case .ampStarEq: return .wrapMulAssign
        case .starEq: return .mulAssign
        case .slashEq: return .divAssign
        case .percentEq: return .remAssign
        case .ampEq: return .bitAndAssign
        case .pipeEq: return .bitOrAssign
        case .caretEq: return .bitXorAssign
        case .ltLtEq: return .shlAssign
        case .gtGtEq: return .shrAssign
        default: return nil
        }
    }

    // MARK: - Expressions (Pratt Parser, SPEC §14)

    // Precedence levels (tightest = highest):
    // 1: try / try? / try! / throw (prefix, covers whole expr to right)
    // 2: ??
    // 3: ||
    // 4: &&
    // 5: == != < <= > >= (non-chaining)
    // 6: .. ..< (non-chaining)
    // 7: |
    // 8: ^
    // 9: &
    // 10: << >>
    // 11: + - &+ &-
    // 12: * / % &*
    // 13: as
    // 14: prefix copy, -, !, ~
    // 15: postfix (), [], ., ?., !

    private mutating func parseExpr(minPrec: Int = 1) -> ExprID {
        var lhs = parsePrefixExpr()

        while !isAtEnd {
            if !canContinueExpression() {
                break
            }

            if isIncrement {
                let op = text(of: current)
                diagnostics.error(.syntax, "Vestra has no `\(op)\(op)`: write `x \(op)= 1`", at: current.span.merged(with: peek().span))
                advance()
                advance()
                continue
            }

            // `c ? a : b`. A `?` against its operand is the pattern `p?`.
            if isTernary {
                if minPrec > 1 { break }
                diagnostics.error(.syntax, "Vestra has no `? :`: write `if c { a } else { b }`", at: current.span)
                advance()
                _ = parseExpr()
                if match(.colon) { _ = parseExpr() }
                continue
            }

            // `as Type` at precedence 13
            if current.kind == .kwAs {
                let prec = 13
                if prec < minPrec { break }
                advance()
                let ty = parseType()
                lhs = arena.addExpr(ExprNode(
                    kind: .bitCast(lhs, ty),
                    span: arena[lhs].span.merged(with: previous.span)
                ))
                continue
            }

            guard let (op, prec, nonChaining) = binaryOpInfo(current.kind) else {
                break
            }
            if prec < minPrec { break }
            advance()
            let rhs = parseExpr(minPrec: prec + 1)
            lhs = arena.addExpr(ExprNode(
                kind: .binary(op, lhs, rhs),
                span: arena[lhs].span.merged(with: arena[rhs].span)
            ))
            if nonChaining {
                while canContinueExpression(),
                      let (nextOp, nextPrec, _) = binaryOpInfo(current.kind),
                      nextPrec == prec {
                    diagnostics.error(.syntax, "operator '\(nextOp.rawValue)' cannot be chained", at: current.span)
                    advance()
                    let extraRhs = parseExpr(minPrec: prec + 1)
                    lhs = arena.addExpr(ExprNode(
                        kind: .binary(nextOp, lhs, extraRhs),
                        span: arena[lhs].span.merged(with: arena[extraRhs].span)
                    ))
                }
            }
        }

        return lhs
    }

    /// Implements SPEC §3 newline continuation rules for infix/postfix operators.
    private func canContinueExpression() -> Bool {
        if insideDelims > 0 || !current.hasLeadingNewline {
            return true
        }
        if previous.kind.continuesLineAtEnd {
            return true
        }
        // Rule 3: next line begins with `.` or `?.` or a binary operator that has no prefix form.
        if current.kind == .dot || current.kind == .questionDot || current.kind.isNonPrefixBinaryOp {
            return true
        }
        return false
    }

    private func binaryOpInfo(_ kind: TokenKind) -> (BinaryOp, Int, Bool)? {
        switch kind {
        case .questionQuestion: return (.nilCoalesce, 2, false)
        case .pipePipe:         return (.logicalOr, 3, false)
        case .ampAmp:           return (.logicalAnd, 4, false)
        case .eqEq:             return (.eq, 5, true)
        case .bangEq:           return (.neq, 5, true)
        case .lt:               return (.lt, 5, true)
        case .ltEq:             return (.lte, 5, true)
        case .gt:               return (.gt, 5, true)
        case .gtEq:             return (.gte, 5, true)
        case .dotDot:           return (.rangeClosed, 6, true)
        case .dotDotLt:         return (.rangeHalfOpen, 6, true)
        case .pipe:             return (.bitOr, 7, false)
        case .caret:            return (.bitXor, 8, false)
        case .amp:              return (.bitAnd, 9, false)
        case .ltLt:             return (.shl, 10, false)
        case .gtGt:             return (.shr, 10, false)
        case .plus:             return (.add, 11, false)
        case .minus:            return (.sub, 11, false)
        case .ampPlus:          return (.wrapAdd, 11, false)
        case .ampMinus:         return (.wrapSub, 11, false)
        case .star:             return (.mul, 12, false)
        case .slash:            return (.div, 12, false)
        case .percent:          return (.rem, 12, false)
        case .ampStar:          return (.wrapMul, 12, false)
        default:                return nil
        }
    }

    private mutating func parsePrefixExpr() -> ExprID {
        let start = current.span
        switch current.kind {
        case .kwTry:
            advance()
            let kind: TryKind
            if !current.hasLeadingNewline && match(.question) {
                kind = .optional
            } else if !current.hasLeadingNewline && match(.bang) {
                kind = .force
            } else {
                kind = .propagate
            }
            let operand = parseExpr(minPrec: 1)
            return arena.addExpr(ExprNode(kind: .try(kind, operand), span: start.merged(with: arena[operand].span)))

        case .kwThrow:
            advance()
            let operand = parseExpr(minPrec: 1)
            return arena.addExpr(ExprNode(kind: .throw(operand), span: start.merged(with: arena[operand].span)))

        case .kwCopy:
            advance()
            let operand = parsePrefixExpr()
            return arena.addExpr(ExprNode(kind: .copy(operand), span: start.merged(with: arena[operand].span)))

        case .minus:
            advance()
            let operand = parsePrefixExpr()
            return arena.addExpr(ExprNode(kind: .unary(.negate, operand), span: start.merged(with: arena[operand].span)))

        case .bang:
            advance()
            let operand = parsePrefixExpr()
            return arena.addExpr(ExprNode(kind: .unary(.logicalNot, operand), span: start.merged(with: arena[operand].span)))

        case .tilde:
            advance()
            let operand = parsePrefixExpr()
            return arena.addExpr(ExprNode(kind: .unary(.bitNot, operand), span: start.merged(with: arena[operand].span)))

        default:
            return parsePostfixExpr()
        }
    }

    private mutating func parsePostfixExpr() -> ExprID {
        var expr = parsePrimaryExpr()

        while !isAtEnd {
            switch current.kind {
            case .lParen:
                if current.hasLeadingNewline && insideDelims == 0 { return expr }
                // Special form: `Type.of(T)` accepts any type expression (§10), including `[N]T`, `T?`, `(A, B)`, `dyn P`.
                if case .member(let base, "of") = arena[expr].kind,
                   case .ident("Type") = arena[base].kind
                {
                    advance()
                    insideDelims += 1
                    let tyExpr = parseType()
                    insideDelims -= 1
                    let end = expect(.rParen, "expected `)` after `Type.of(...)` type argument").span
                    expr = arena.addExpr(ExprNode(kind: .typeOf(tyExpr), span: arena[expr].span.merged(with: end)))
                    continue
                }
                advance()
                insideDelims += 1
                let args = parseCallArgList(closing: .rParen)
                insideDelims -= 1
                let end = expect(.rParen, "expected `)` after call arguments").span
                expr = arena.addExpr(ExprNode(kind: .call(callee: expr, args: args), span: arena[expr].span.merged(with: end)))

            case .lBracket:
                if current.hasLeadingNewline && insideDelims == 0 { return expr }
                advance()
                insideDelims += 1
                let args = parseBracketArgList()
                insideDelims -= 1
                let end = expect(.rBracket, "expected `]` after bracket arguments").span
                expr = arena.addExpr(ExprNode(kind: .bracketApply(base: expr, args: args), span: arena[expr].span.merged(with: end)))

            case .colon where isPathSeparator:
                rejectPathSeparator()
                let (name, nameSpan) = expectIdent("expected member name after `.`")
                expr = arena.addExpr(ExprNode(kind: .member(base: expr, name: name), span: arena[expr].span.merged(with: nameSpan)))

            case .dot:
                advance()
                if case .intLiteral = current.kind {
                    diagnostics.error(.syntax, "a tuple has no `.\(text(of: current))`: take it apart, as in `let (a, b) = t`", at: current.span)
                    advance()
                    continue
                }
                let (name, nameSpan) = expectIdent("expected member name after `.`")
                expr = arena.addExpr(ExprNode(kind: .member(base: expr, name: name), span: arena[expr].span.merged(with: nameSpan)))

            case .questionDot:
                advance()
                let (name, nameSpan) = expectIdent("expected member name after `?.`")
                expr = arena.addExpr(ExprNode(kind: .optionalMember(base: expr, name: name), span: arena[expr].span.merged(with: nameSpan)))

            case .bang:
                if current.hasLeadingNewline { return expr }
                let bangSpan = advance().span
                expr = arena.addExpr(ExprNode(kind: .forceUnwrap(expr), span: arena[expr].span.merged(with: bangSpan)))

            default:
                return expr
            }
        }

        return expr
    }

    private mutating func parsePrimaryExpr() -> ExprID {
        let start = current.span
        if isContextual("unsafe") && peek().kind == .lBrace && !peek().hasLeadingNewline {
            diagnostics.error(.syntax, "Vestra has no `unsafe`: write `with RawMemory { ... }` (or `Mmio`, `Asm`, `Extern`), with a `// Safety:` comment above", at: current.span)
            advance()
            let body = parseBlock()
            return arena.addExpr(ExprNode(kind: .ident("<error>"), span: start.merged(with: body.span)))
        }
        switch current.kind {
        case .intLiteral:
            let tok = advance()
            return arena.addExpr(ExprNode(kind: .intLiteral(text(of: tok)), span: tok.span))
        case .floatLiteral:
            let tok = advance()
            return arena.addExpr(ExprNode(kind: .floatLiteral(text(of: tok)), span: tok.span))
        case .stringLiteral:
            let tok = advance()
            return arena.addExpr(ExprNode(kind: .stringLiteral(text(of: tok)), span: tok.span))
        case .byteStringLiteral:
            let tok = advance()
            return arena.addExpr(ExprNode(kind: .byteStringLiteral(text(of: tok)), span: tok.span))
        case .byteCharLiteral:
            let tok = advance()
            return arena.addExpr(ExprNode(kind: .byteCharLiteral(text(of: tok)), span: tok.span))
        case .kwTrue:
            let tok = advance()
            return arena.addExpr(ExprNode(kind: .boolLiteral(true), span: tok.span))
        case .kwFalse:
            let tok = advance()
            return arena.addExpr(ExprNode(kind: .boolLiteral(false), span: tok.span))
        case .kwNil:
            let tok = advance()
            return arena.addExpr(ExprNode(kind: .nilLiteral, span: tok.span))
        case .kwSelfLower:
            let tok = advance()
            return arena.addExpr(ExprNode(kind: .selfLower, span: tok.span))
        case .kwSelfUpper:
            let tok = advance()
            return arena.addExpr(ExprNode(kind: .selfUpper, span: tok.span))
        case .ident where isAsmStart:
            let stmt = parseAsmStmt(startSpan: start)
            return arena.addExpr(ExprNode(kind: .statement(stmt), span: arena[stmt].span))

        case .ident where isContextual("addr") && peek().kind == .lParen && !peek().hasLeadingNewline:
            return parseAddrExpr()

        case .ident:
            let tok = advance()
            return arena.addExpr(ExprNode(kind: .ident(text(of: tok)), span: tok.span))

        case .kwWith:
            let stmt = parseWithStmt(startSpan: start, safetyComment: current.leadingSafetyComment ?? statementSafetyComment)
            return arena.addExpr(ExprNode(kind: .statement(stmt), span: arena[stmt].span))

        case .dot where peek().kind == .kwSome:
            diagnostics.error(.syntax, "an optional takes the value itself: write `x`, not `.some(x)`", at: start.merged(with: peek().span))
            advance()
            let some = advance()
            return arena.addExpr(ExprNode(kind: .ident("<error>"), span: start.merged(with: some.span)))

        case .dot:
            advance()
            // `.default` is what `@visibility` takes, though `default` is a keyword.
            if namingVisibility && text(of: current) == "default" {
                let word = advance()
                return arena.addExpr(ExprNode(kind: .implicitMember("default"), span: start.merged(with: word.span)))
            }
            let (name, nameSpan) = expectIdent("expected member name after leading `.`")
            return arena.addExpr(ExprNode(kind: .implicitMember(name), span: start.merged(with: nameSpan)))

        case .kwIf:
            return parseIfExpr()

        case .kwMatch:
            return parseMatchExpr()

        case .kwDo:
            return parseDoExpr()

        case .kwComptime:
            advance()
            if current.kind == .lBrace {
                let block = parseBlock()
                return arena.addExpr(ExprNode(kind: .comptimeBlock(block), span: start.merged(with: block.span)))
            } else {
                let inner = parseExpr()
                return arena.addExpr(ExprNode(kind: .comptimeExpr(inner), span: start.merged(with: arena[inner].span)))
            }

        case .lBracket:
            advance()
            insideDelims += 1
            let headRule = allowClosureLiteral
            allowClosureLiteral = true
            defer { allowClosureLiteral = headRule }
            if current.kind == .rBracket {
                let end = advance().span
                insideDelims -= 1
                return arena.addExpr(ExprNode(kind: .arrayLiteral([]), span: start.merged(with: end)))
            }
            let first = parseExpr()
            if match(.semicolon) {
                let count = parseExpr()
                insideDelims -= 1
                let end = expect(.rBracket, "expected `]` after array repeat count").span
                return arena.addExpr(ExprNode(kind: .arrayRepeat(value: first, count: count), span: start.merged(with: end)))
            }
            var elems = [first]
            while match(.comma) {
                if current.kind == .rBracket { break }
                elems.append(parseExpr())
            }
            insideDelims -= 1
            let end = expect(.rBracket, "expected `]` after array literal").span
            return arena.addExpr(ExprNode(kind: .arrayLiteral(elems), span: start.merged(with: end)))

        case .lParen:
            advance()
            insideDelims += 1
            let headRule = allowClosureLiteral
            allowClosureLiteral = true
            defer { allowClosureLiteral = headRule }
            if current.kind == .rParen {
                let end = advance().span
                insideDelims -= 1
                return arena.addExpr(ExprNode(kind: .unitLiteral, span: start.merged(with: end)))
            }
            let first = parseExpr()
            if matchListComma() {
                var elems = [first]
                while !isAtEnd && current.kind != .rParen {
                    elems.append(parseExpr())
                    if !matchListComma() { break }
                }
                if elems.count < 2 {
                    diagnostics.error(.syntax, "a tuple has two or more elements", at: current.span)
                }
                insideDelims -= 1
                let end = expect(.rParen, "expected `)` after tuple literal").span
                return arena.addExpr(ExprNode(kind: .tuple(elems), span: start.merged(with: end)))
            }
            insideDelims -= 1
            expect(.rParen, "expected `)` after grouped expression")
            return first

        case .lBrace where allowClosureLiteral:
            return parseClosureExpr()

        default:
            if let foreign = parseForeignExpr() { return foreign }
            diagnostics.error(.syntax, "expected expression, found '\(text(of: current))'", at: current.span)
            let tok = advance()
            return arena.addExpr(ExprNode(kind: .unitLiteral, span: tok.span))
        }
    }

    private mutating func parseAddrExpr() -> ExprID {
        let start = advance().span // 'addr'
        expect(.lParen, "expected `(` after `addr`")
        insideDelims += 1
        let path = parseDottedName()
        var idxExpr: ExprID? = nil
        if match(.lBracket) {
            idxExpr = parseExpr()
            expect(.rBracket, "expected `]` after `addr` index")
        }
        insideDelims -= 1
        let end = expect(.rParen, "expected `)` after `addr` target").span
        return arena.addExpr(ExprNode(kind: .addr(path: path, index: idxExpr), span: start.merged(with: end)))
    }

    private mutating func parseIfExpr() -> ExprID {
        let start = expect(.kwIf, "expected `if`").span
        let saved = allowClosureLiteral
        allowClosureLiteral = false
        let cond: IfCondition
        if skipForeignCase("if") {
            cond = .expr(parseExpr())
        } else if current.kind == .kwLet || current.kind == .kwInout || current.kind == .kwVar {
            let isInout = !rejectVarCondition("if") && !match(.kwLet)
            let pat = parseBinder()
            expect(.eq, "expected `=` in `if let`")
            if isInout && current.kind == .kwSink {
                diagnostics.error(.syntax, "an `inout` binding cannot take with `sink`", at: current.span)
            }
            let isSink = match(.kwSink)
            let scrut = parseExpr()
            cond = .let(pattern: pat, isSink: isSink, scrutinee: scrut)
        } else {
            let e = parseExpr()
            cond = .expr(e)
        }
        allowClosureLiteral = saved
        let thenBlock = parseBlock()
        var elseBranch: ElseBranch? = nil
        if match(.kwElse) {
            if current.kind == .lBrace {
                elseBranch = .block(parseBlock())
            } else {
                if current.kind != .kwIf {
                    diagnostics.error(.syntax, "`else` takes a block or another `if`", at: current.span)
                }
                elseBranch = .expr(parseExpr())
            }
        }
        let endSpan = previous.span
        return arena.addExpr(ExprNode(
            kind: .if(condition: cond, thenBlock: thenBlock, elseBranch: elseBranch),
            span: start.merged(with: endSpan)
        ))
    }

    private mutating func parseMatchExpr() -> ExprID {
        let start = expect(.kwMatch, "expected `match`").span
        let isSink = match(.kwSink)
        let isInoutMatch = !isSink && match(.kwInout)
        let saved = allowClosureLiteral
        allowClosureLiteral = false
        let scrut = parseExpr()
        allowClosureLiteral = saved
        expect(.lBrace, "expected `{` to open `match` arms")
        rejectEmptyList(.rBrace, "a `match`")
        var arms: [MatchArm] = []
        var sawSep = true
        var saidArrow = false
        while !isAtEnd && current.kind != .rBrace {
            let semi = consumeOptionalSemicolons()
            if current.kind == .rBrace { break }
            checkSeparator(sawSemicolon: semi || sawSep, afterFirst: !arms.isEmpty, context: "`match` arms")
            let before = index
            let armStart = current.span
            if match(.kwDefault) {
                expect(.colon, "expected `:` after `default`")
                let body: MatchArm.MatchArmBody = current.kind == .lBrace ? .block(parseBlock()) : .stmt(parseStatement())
                arms.append(MatchArm(patterns: [], isDefault: true, guardExpr: nil, body: body, span: armStart.merged(with: previous.span)))
            } else if match(.kwCase) {
                var pats: [PatternID] = [parsePattern(inCase: true)]
                var saidComma = false
                while current.kind == .pipe || current.kind == .comma {
                    if current.kind == .comma && !saidComma {
                        saidComma = true
                        diagnostics.error(.syntax, "the patterns of one arm are separated by `|`, not `,`", at: current.span)
                    }
                    advance()
                    pats.append(parsePattern(inCase: true))
                }
                var guardExpr: ExprID? = nil
                if match(.kwWhere) {
                    guardExpr = parseExpr()
                }
                if current.kind == .fatArrow {
                    diagnostics.error(.syntax, "a `case` pattern ends with `:`, not `=>`", at: current.span)
                    advance()
                } else {
                    expect(.colon, "expected `:` after `case` pattern")
                }
                let body: MatchArm.MatchArmBody = current.kind == .lBrace ? .block(parseBlock()) : .stmt(parseStatement())
                arms.append(MatchArm(patterns: pats, isDefault: false, guardExpr: guardExpr, body: body, span: armStart.merged(with: previous.span)))
            } else if let arrow = fatArrowOnThisLine() {
                if !saidArrow {
                    saidArrow = true
                    diagnostics.error(.syntax, "an arm is written `case .name: body`, and `default: body` for the rest", at: current.span)
                }
                index = arrow + 1
                if current.kind == .lBrace { _ = parseBlock() } else { _ = parseStatement() }
                _ = match(.comma)
            } else if !arms.isEmpty && current.kind != .dot && !isContextual("_") {
                diagnostics.error(.syntax, "an arm of more than one statement takes braces: `case .name: { ... }`", at: current.span)
                skipToNextArm()
            } else {
                diagnostics.error(.syntax, "expected `case` or `default` in `match`", at: current.span)
                advance()
            }
            if index == before { advance() }
            sawSep = consumeOptionalSemicolons()
        }
        let end = expect(.rBrace, "expected `}` to close `match`").span
        let id = arena.addExpr(ExprNode(
            kind: .match(isSink: isSink, scrutinee: scrut, arms: arms),
            span: start.merged(with: end)
        ))
        if isInoutMatch { arena.inoutMatches.insert(id) }
        return id
    }

    private mutating func parseDoExpr() -> ExprID {
        let start = expect(.kwDo, "expected `do`").span
        let body = parseBlock()
        var catches: [CatchClause] = []
        while match(.kwCatch) {
            let cStart = previous.span
            var pat: PatternID? = nil
            if current.kind != .lBrace {
                pat = parsePattern(inCase: false)
            }
            let cBody = parseBlock()
            catches.append(CatchClause(pattern: pat, body: cBody, span: cStart.merged(with: cBody.span)))
        }
        if catches.isEmpty {
            diagnostics.error(
                .syntax,
                "expected at least one `catch` clause after `do` block (`do` catches errors, not a standalone scope; a view already ends at its last use (§5.4); where a nested scope is still wanted, use a helper function or `if true { ... }`)",
                at: current.span
            )
        }
        return arena.addExpr(ExprNode(
            kind: .do(body: body, catches: catches),
            span: start.merged(with: previous.span)
        ))
    }

    private mutating func parseClosureExpr() -> ExprID {
        let start = expect(.lBrace, "expected `{`").span
        var brands: [String] = []
        var params: [String] = []
        var head: ClosureHead? = nil

        // Speculatively check for a closure head; anything else is the body.
        if let parsed = tryParseClosureHead() {
            brands = parsed.brands
            params = parsed.params
            head = parsed.head
        }

        // SPEC §3 Rule 1: a `{` closure body opened inside `(` or `[` separates by newline within its own body.
        let savedDelims = insideDelims
        insideDelims = 0
        var stmts: [StmtID] = []
        var sawSep = true
        while !isAtEnd && current.kind != .rBrace {
            let semi = consumeOptionalSemicolons()
            if current.kind == .rBrace { break }
            checkSeparator(sawSemicolon: semi || sawSep, afterFirst: !stmts.isEmpty, context: "statements")
            let before = index
            stmts.append(parseStatement())
            sawSep = consumeOptionalSemicolons()
            if index == before { advance() }
        }
        insideDelims = savedDelims
        let end = expect(.rBrace, "expected `}` to close closure").span
        let body = Block(statements: stmts, span: start.merged(with: end))
        let id = arena.addExpr(ExprNode(
            kind: .closure(brands: brands, params: params, body: body),
            span: body.span
        ))
        if let head { arena.closureHeads[id] = head }
        return id
    }

    /// `brands? ('using' row-list ','?)? (c-param (',' c-param)*)? '=>'`
    private mutating func tryParseClosureHead() -> (brands: [String], params: [String], head: ClosureHead?)? {
        let savedIndex = index
        let savedDelims = insideDelims
        let savedDiagCount = diagnostics.diagnostics.count
        func restore(_ parser: inout Parser) -> (brands: [String], params: [String], head: ClosureHead?)? {
            parser.index = savedIndex
            parser.insideDelims = savedDelims
            parser.diagnostics.truncate(to: savedDiagCount)
            return nil
        }

        var brands: [String] = []
        if match(.lBracket) {
            rejectEmptyList(.rBracket, "a brand list")
            while current.kind == .ident {
                brands.append(text(of: advance()))
                if !matchListComma() { break }
            }
            if !match(.rBracket) { return restore(&self) }
        }
        var row: [RowItem]? = nil
        if match(.kwUsing) {
            row = parseRowList()
            _ = match(.comma)
        }
        var params: [String] = []
        var modes: [ParamMode?] = []
        var types: [TypeExprID?] = []
        while current.kind == .ident {
            params.append(text(of: advance()))
            var mode: ParamMode? = nil
            var type: TypeExprID? = nil
            if match(.colon) {
                if current.kind == .kwInout || current.kind == .kwSink || isContextual("read") {
                    mode = parseParamMode()
                }
                type = parseType()
            }
            modes.append(mode)
            types.append(type)
            if !matchListComma() { break }
        }
        if !match(.fatArrow) || diagnostics.diagnostics.count != savedDiagCount { return restore(&self) }
        let written = row != nil || types.contains { $0 != nil }
        return (brands, params, written ? ClosureHead(paramModes: modes, paramTypes: types, capturedRow: row) : nil)
    }

    private mutating func parseCallArgList(closing: TokenKind) -> [CallArg] {
        var args: [CallArg] = []
        while !isAtEnd && current.kind != closing {
            let before = index
            args.append(parseSingleCallArg())
            if !matchListComma() { break }
            if index == before { advance() }
        }
        return args
    }

    private mutating func parseSingleCallArg() -> CallArg {
        let start = current.span
        var label: String? = nil
        if current.kind == .ident && peek().kind == .colon {
            label = text(of: advance())
            advance() // ':'
        }
        let isInout = match(.amp)
        if isInout && isContextual("mut") && peek().kind == .ident {
            diagnostics.error(.syntax, "Vestra has no `&mut`: write `&\(text(of: peek()))`", at: current.span)
            advance()
        }
        let saved = allowClosureLiteral
        allowClosureLiteral = true
        let expr = parseExpr()
        allowClosureLiteral = saved
        return CallArg(label: label, isInout: isInout, expr: expr, span: start.merged(with: previous.span))
    }

    /// Parses `e[bracket-arg, ...]` per SPEC §14 (`bracket-arg ::= arg | type | IDENT '=' type`).
    private mutating func parseBracketArgList() -> [BracketArg] {
        var args: [BracketArg] = []
        rejectEmptyList(.rBracket, "a bracket-application")
        while !isAtEnd && current.kind != .rBracket {
            let before = index
            let start = current.span
            if current.kind == .kwUsing || current.kind == .kwThrows {
                let kind: BracketArgKind
                switch parseRowOrSetArg() {
                case .row(let items): kind = .row(items)
                case .errorSet(let types): kind = .errorSet(types)
                case .assocRow(let name, let items): kind = .assocRow(name: name, items: items)
                case .assocSet(let name, let types): kind = .assocSet(name: name, types: types)
                case .type, .expr, .assocBinding: preconditionFailure("parseRowOrSetArg returns rows and sets")
                }
                args.append(BracketArg(kind: kind, span: start.merged(with: previous.span)))
            } else if current.kind == .ident && peek().kind == .eq {
                let name = text(of: advance())
                advance() // '='
                let ty = parseType()
                args.append(BracketArg(kind: .assocBinding(name: name, type: ty), span: start.merged(with: previous.span)))
            } else if (current.kind == .ident && peek().kind == .colon) || current.kind == .amp {
                let arg = parseSingleCallArg()
                args.append(BracketArg(kind: .arg(arg), span: arg.span))
            } else {
                // Try parsing as a call argument (expr) first; if that fails or doesn't reach `,` / `]`,
                // backtrack and parse as a TypeExpr (e.g. `[4]UInt8`, `UInt8?`, `() -> Unit`, `some P`).
                let savedIndex = index
                let savedDelims = insideDelims
                let savedDiagCount = diagnostics.diagnostics.count
                let arg = parseSingleCallArg()
                if diagnostics.diagnostics.count == savedDiagCount && (current.kind == .comma || current.kind == .rBracket) {
                    args.append(BracketArg(kind: .arg(arg), span: arg.span))
                } else {
                    index = savedIndex
                    insideDelims = savedDelims
                    diagnostics.truncate(to: savedDiagCount)
                    let ty = parseErrorSetType()
                    args.append(BracketArg(kind: .type(ty), span: start.merged(with: previous.span)))
                }
            }
            if !matchListComma() { break }
            if index == before { advance() }
        }
        return args
    }

    // MARK: - Patterns (§14)

    /// A pattern, then any `?` that opens an Optional (§9).
    private mutating func parsePattern(inCase: Bool) -> PatternID {
        let start = current.span
        var pattern = parsePrimaryPattern(inCase: inCase)
        while (current.kind == .question || current.kind == .questionQuestion) && !current.hasLeadingNewline {
            let levels = current.kind == .questionQuestion ? 2 : 1
            let end = advance().span
            for _ in 0..<levels {
                pattern = arena.addPattern(PatternNode(kind: .optionalSome(pattern), span: start.merged(with: end)))
            }
        }
        return pattern
    }

    private mutating func parsePrimaryPattern(inCase: Bool) -> PatternID {
        let start = current.span
        switch current.kind {
        case .minus where peek().kind == .floatLiteral:
            advance()
            let tok = advance()
            return arena.addPattern(PatternNode(kind: .floatLiteral("-" + text(of: tok)), span: start.merged(with: tok.span)))
        case .minus where peek().kind == .intLiteral:
            advance()
            let tok = advance()
            return arena.addPattern(PatternNode(kind: .intLiteral(text(of: tok), isNegative: true), span: start.merged(with: tok.span)))
        case .intLiteral:
            let tok = advance()
            return arena.addPattern(PatternNode(kind: .intLiteral(text(of: tok), isNegative: false), span: tok.span))
        case .floatLiteral:
            let tok = advance()
            return arena.addPattern(PatternNode(kind: .floatLiteral(text(of: tok)), span: tok.span))
        case .stringLiteral:
            let tok = advance()
            return arena.addPattern(PatternNode(kind: .stringLiteral(text(of: tok)), span: tok.span))
        case .byteCharLiteral:
            let tok = advance()
            return arena.addPattern(PatternNode(kind: .byteCharLiteral(text(of: tok)), span: tok.span))
        case .kwTrue:
            let tok = advance()
            return arena.addPattern(PatternNode(kind: .boolLiteral(true), span: tok.span))
        case .kwFalse:
            let tok = advance()
            return arena.addPattern(PatternNode(kind: .boolLiteral(false), span: tok.span))
        case .kwNil:
            let tok = advance()
            return arena.addPattern(PatternNode(kind: .nilLiteral, span: tok.span))
        case .kwInout:
            advance()
            // `inout v?` is `(inout v)?`: the `?` stands outside.
            let inner = parsePrimaryPattern(inCase: inCase)
            return arena.addPattern(PatternNode(kind: .inoutBinding(inner), span: start.merged(with: previous.span)))

        case .kwLet:
            advance()
            // `_` alone is the pattern that binds nothing.
            if current.kind == .ident && isContextual("_") {
                diagnostics.error(.syntax, "`let _` names nothing: to bind nothing write `_` alone, or for any error `catch {`", at: start.merged(with: current.span))
                return arena.addPattern(PatternNode(kind: .wildcard, span: start.merged(with: advance().span)))
            }
            let (name, nameSpan) = expectIdent("expected identifier after `let` in pattern")
            return arena.addPattern(PatternNode(kind: .letBinding(name), span: start.merged(with: nameSpan)))

        case .dot where peek().kind == .kwSome:
            diagnostics.error(.syntax, "an optional's patterns are `let v?` and `nil`, not `.some` and `.none`", at: start.merged(with: peek().span))
            advance()
            advance()
            skipParenthesized()
            return arena.addPattern(PatternNode(kind: .nilLiteral, span: start.merged(with: previous.span)))

        case .dot:
            advance()
            let (name, _) = expectIdent("expected enum case name after `.`")
            var subpats: [PatternID] = []
            if match(.lParen) {
                insideDelims += 1
                while !isAtEnd && current.kind != .rParen {
                    let before = index
                    subpats.append(parsePattern(inCase: inCase))
                    if !matchListComma() { break }
                    if index == before { advance() }
                }
                insideDelims -= 1
                expect(.rParen, "expected `)` after enum case pattern")
            }
            return arena.addPattern(PatternNode(kind: .enumCase(name: name, subpatterns: subpats), span: start.merged(with: previous.span)))

        case .lParen:
            advance()
            insideDelims += 1
            if current.kind == .rParen {
                let end = advance().span
                insideDelims -= 1
                diagnostics.error(.syntax, "empty tuple pattern `()` is not valid", at: start.merged(with: end))
                return arena.addPattern(PatternNode(kind: .tuple([]), span: start.merged(with: end)))
            }
            let first = parsePattern(inCase: inCase)
            if matchListComma() {
                var pats = [first]
                while !isAtEnd && current.kind != .rParen {
                    let before = index
                    pats.append(parsePattern(inCase: inCase))
                    if !matchListComma() { break }
                    if index == before { advance() }
                }
                insideDelims -= 1
                let end = expect(.rParen, "expected `)` after tuple pattern").span
                return arena.addPattern(PatternNode(kind: .tuple(pats), span: start.merged(with: end)))
            }
            insideDelims -= 1
            diagnostics.error(.syntax, "a pattern may not be parenthesized", at: start.merged(with: current.span))
            expect(.rParen, "expected `)` after grouped pattern")
            return first

        case .ident:
            if isContextual("_") {
                let tok = advance()
                return arena.addPattern(PatternNode(kind: .wildcard, span: tok.span))
            }
            // Check for struct pattern `DottedName(...)`
            if let member = tryParseTypedMemberPattern(inCase: inCase) {
                return member
            }
            if isStructPatternStart() {
                let path = parseDottedName()
                expect(.lParen, "expected `(` in struct pattern")
                insideDelims += 1
                var fields: [FieldPattern] = []
                var hasRest = false
                while !isAtEnd && current.kind != .rParen {
                    let before = index
                    if match(.dotDot) {
                        hasRest = true
                        break
                    }
                    let fStart = current.span
                    let (fname, _) = expectIdent("expected field name in struct pattern")
                    expect(.colon, "expected `:` after field name in struct pattern")
                    let fpat = parsePattern(inCase: inCase)
                    fields.append(FieldPattern(name: fname, pattern: fpat, span: fStart.merged(with: previous.span)))
                    if match(.dotDot) {
                        hasRest = true
                        break
                    }
                    if !matchListComma() { break }
                    if index == before { advance() }
                }
                insideDelims -= 1
                let end = expect(.rParen, "expected `)` after struct pattern").span
                return arena.addPattern(PatternNode(
                    kind: .structPattern(path: path, fields: fields, hasRest: hasRest),
                    span: start.merged(with: end)
                ))
            }
            if peek().kind == .dot && peek(2).kind == .ident {
                let path = parseDottedName()
                return arena.addPattern(PatternNode(kind: .path(path), span: path.span))
            }
            let tok = advance()
            return arena.addPattern(PatternNode(kind: .ident(text(of: tok)), span: tok.span))

        default:
            // A keyword where a name is bound, as in `let some = …`.
            let word = text(of: current)
            if TokenKind.keyword(for: word) != nil {
                let (name, span) = expectIdent()
                return arena.addPattern(PatternNode(kind: .ident(name), span: span))
            }
            diagnostics.error(.syntax, "expected pattern, found '\(word)'", at: current.span)
            let tok = advance()
            return arena.addPattern(PatternNode(kind: .wildcard, span: tok.span))
        }
    }

    /// The binder of `for`, `if let` and `while let`, optionally `inout`.
    private mutating func parseBinder() -> PatternID {
        parsePattern(inCase: false)
    }

    /// `dotted gargs? '(' pattern ')'`: a member of an error set (SPEC §9).
    /// A struct pattern is told apart by its `field:` or `..`.
    private mutating func tryParseTypedMemberPattern(inCase: Bool) -> PatternID? {
        let savedIndex = index
        let savedDelims = insideDelims
        let savedDiagCount = diagnostics.diagnostics.count
        let start = current.span
        let path = parseDottedName()
        var gargs: [GenericArg] = []
        if current.kind == .lBracket && !current.hasLeadingNewline {
            gargs = parseGenericArgs()
        }
        if match(.lParen) && current.kind != .dotDot && current.kind != .rParen
            && !(current.kind == .ident && peek().kind == .colon) {
            insideDelims += 1
            let sub = parsePattern(inCase: inCase)
            insideDelims -= 1
            if match(.rParen) && diagnostics.diagnostics.count == savedDiagCount {
                return arena.addPattern(PatternNode(
                    kind: .typedMember(path: path, genericArgs: gargs, subpattern: sub),
                    span: start.merged(with: previous.span)
                ))
            }
        }
        index = savedIndex
        insideDelims = savedDelims
        diagnostics.truncate(to: savedDiagCount)
        return nil
    }

    private func isStructPatternStart() -> Bool {
        var i = 0
        guard peek(i).kind == .ident else { return false }
        i += 1
        while peek(i).kind == .dot && peek(i + 1).kind == .ident {
            i += 2
        }
        return peek(i).kind == .lParen
    }
}

// MARK: - Spellings from other languages

// Each of these is looked for only where the source is already in error. It is
// reported once, with what Vestra writes, and read as that where it can be.
extension Parser {
    private mutating func adoptForeignDeclaration() {
        guard current.kind == .ident || current.kind == .kwFn else { return }
        let next = peek()
        if next.hasLeadingNewline { return }
        let word = text(of: current)
        let named = next.kind == .ident
        let kind: TokenKind
        let say: String
        switch word {
        case "fn", "fun", "def", "function" where named: (kind, say) = (.kwFunc, "write `func`")
        case "trait", "interface" where named: (kind, say) = (.kwProtocol, "write `protocol`")
        case "class" where named: (kind, say) = (.kwStruct, "write `struct`, and its methods inside it")
        case "impl" where named: (kind, say) = (.kwExtension, "write `extension Type`, or `extension Type: Protocol`")
        case "pub" where TokenKind.keyword(for: text(of: next)) != nil || ["fn", "trait"].contains(text(of: next)):
            (kind, say) = (.kwPublic, "write `public`")
        case "mutating" where next.kind == .kwFunc: (kind, say) = (.kwInout, "write `inout func`")
        case "unsafe" where next.kind == .kwFunc || text(of: next) == "fn":
            diagnostics.error(.syntax, "Vestra has no `unsafe func`: a function names what it needs, `func f() using RawMemory`", at: current.span)
            advance()
            return adoptForeignDeclaration()
        default: return
        }
        diagnostics.error(.syntax, "Vestra has no `\(word)`: \(say)", at: current.span)
        // `impl Protocol for Type` is read as `extension Type`.
        if word == "impl" && index + 3 < tokens.count && tokens[index + 2].kind == .kwFor {
            tokens.removeSubrange(index + 1 ... index + 2)
        }
        tokens[index] = Token(kind: kind, span: current.span, hasLeadingNewline: current.hasLeadingNewline,
                              leadingSafetyComment: current.leadingSafetyComment)
    }

    private func isForeignUse() -> Bool {
        isContextual("use") && peek().kind == .ident && !peek().hasLeadingNewline
    }

    /// Two `:` with nothing between them.
    private var isPathSeparator: Bool {
        current.kind == .colon && peek().kind == .colon && peek().span.start == current.span.end
    }

    private mutating func rejectPathSeparator() {
        diagnostics.error(.syntax, "Vestra has no `::`: write `.`", at: current.span.merged(with: peek().span))
        advance()
        advance()
    }

    /// `x++` or `x--` at the end of a statement.
    private var isIncrement: Bool {
        guard current.kind == .plus || current.kind == .minus, peek().kind == current.kind,
              peek().span.start == current.span.end, current.span.start == previous.span.end else { return false }
        let after = peek(2)
        return after.hasLeadingNewline || after.kind == .rBrace || after.kind == .semicolon
            || after.kind == .rParen || index + 2 >= tokens.count
    }

    private var isTernary: Bool {
        guard current.kind == .question, current.span.start > previous.span.end, !peek().hasLeadingNewline else { return false }
        switch peek().kind {
        case .colon, .rParen, .comma, .lBrace, .rBrace, .semicolon, .dot: return false
        default: return true
        }
    }

    /// Where the body starts of a `for (init; test; step)`.
    private func threePartForEnd() -> Int? {
        guard current.kind == .lParen else { return nil }
        var depth = 0
        var semicolons = false
        var i = index
        while i < tokens.count {
            switch tokens[i].kind {
            case .lParen: depth += 1
            case .rParen:
                depth -= 1
                if depth == 0 { return semicolons && i + 1 < tokens.count && tokens[i + 1].kind == .lBrace ? i + 1 : nil }
            case .semicolon where depth == 1: semicolons = true
            case .lBrace: return nil
            default: break
            }
            i += 1
        }
        return nil
    }

    private func fatArrowOnThisLine() -> Int? {
        var i = index
        while i < tokens.count && (i == index || !tokens[i].hasLeadingNewline) {
            if tokens[i].kind == .fatArrow { return i }
            if tokens[i].kind == .lBrace { return nil }
            i += 1
        }
        return nil
    }

    // Kept out of `parseStatement`: with these written there, the release build
    // of Swift 6.4 fails in its copy propagation.
    private mutating func rejectGuard(_ elseIndex: Int) -> StmtID {
        let start = current.span
        diagnostics.error(.syntax, "Vestra has no `guard`: write `if let v = x { ... } else { ... }`, or `if !condition { return }`", at: start)
        index = elseIndex + 1
        let body = parseBlock()
        return arena.addStmt(StmtNode(kind: .defer(body), span: start.merged(with: body.span)))
    }

    /// The `var` of `if var`, taken as `let` from here on.
    private mutating func rejectVarCondition(_ keyword: String) -> Bool {
        guard current.kind == .kwVar else { return false }
        diagnostics.error(.syntax, "Vestra has no `\(keyword) var`: write `\(keyword) let x = ...`, then `var y = x` inside", at: current.span)
        advance()
        return true
    }

    /// `case pattern =` of `if case`, so that what is matched is read next.
    private mutating func skipForeignCase(_ keyword: String) -> Bool {
        guard current.kind == .kwCase else { return false }
        diagnostics.error(.syntax, "Vestra has no `\(keyword) case`: write `match v { case .a(x): ... default: ... }`", at: current.span)
        while !isAtEnd && current.kind != .eq && current.kind != .lBrace { advance() }
        _ = match(.eq)
        return true
    }

    /// An expression that is another language's, or a keyword taken for a name.
    private mutating func parseForeignExpr() -> ExprID? {
        let word = text(of: current)
        if word == "some" || word == "in" {
            diagnostics.error(.syntax, "`\(word)` is a keyword, so it cannot be a name", at: current.span)
            let tok = advance()
            return arena.addExpr(ExprNode(kind: .unitLiteral, span: tok.span))
        }
        return nil
    }

    /// The `mut` of `let mut x`.
    private mutating func skipForeignMut() -> Bool {
        guard isContextual("mut") && peek().kind == .ident && !peek().hasLeadingNewline else { return false }
        diagnostics.error(.syntax, "Vestra has no `let mut`: write `var`", at: current.span)
        advance()
        return true
    }

    /// The statements that follow an arm's first, up to the next arm.
    private mutating func skipToNextArm() {
        while !isAtEnd && current.kind != .kwCase && current.kind != .kwDefault && current.kind != .rBrace {
            let before = index
            _ = parseStatement()
            consumeOptionalSemicolons()
            if index == before { advance() }
        }
    }

    /// The `else` of a `guard ... else {` written on one line. A name `guard`
    /// is followed by no such thing.
    private func guardElse() -> Int? {
        guard isContextual("guard"), !peek().hasLeadingNewline, peek().kind != .dot, peek().kind != .eq else { return nil }
        var i = index + 1
        while i + 1 < tokens.count && !tokens[i].hasLeadingNewline {
            if tokens[i].kind == .kwElse && tokens[i + 1].kind == .lBrace { return i }
            if tokens[i].kind == .lBrace { return nil }
            i += 1
        }
        return nil
    }

    private mutating func skipParenthesized() {
        guard current.kind == .lParen else { return }
        var depth = 0
        repeat {
            if current.kind == .lParen { depth += 1 }
            if current.kind == .rParen { depth -= 1 }
            advance()
        } while depth > 0 && !isAtEnd
    }

    /// `self`, `&self` or `&mut self` written as a parameter.
    private mutating func skipDeclaredSelf() -> Bool {
        var i = index
        if tokens[i].kind == .amp { i += 1 }
        if i < tokens.count && text(of: tokens[i]) == "mut" { i += 1 }
        guard i + 1 < tokens.count, text(of: tokens[i]) == "self",
              tokens[i + 1].kind == .comma || tokens[i + 1].kind == .rParen else { return false }
        diagnostics.error(.syntax, "a method has `self` without declaring it: write `func f()`, or `inout func f()` to change `self`", at: current.span)
        index = i + 1
        _ = match(.comma)
        return true
    }
}
