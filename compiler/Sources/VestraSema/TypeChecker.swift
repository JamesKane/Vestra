import VestraCore
import VestraDiagnostics
import VestraSyntax

/// A concrete generic function or method instantiation recorded during type checking
/// so `VestraComptime` can execute `comptime { assert(...) }` on every instantiation (§10).
public struct GenericInstantiation: Hashable, Sendable {
    public let symbol: SymbolID
    public let typeArgs: [TypeArg]
    public let ownerArgs: [TypeArg]
    public let span: SourceSpan

    public init(symbol: SymbolID, typeArgs: [TypeArg], ownerArgs: [TypeArg] = [], span: SourceSpan) {
        self.symbol = symbol
        self.typeArgs = typeArgs
        self.ownerArgs = ownerArgs
        self.span = span
    }
}

/// A `derive(P1, P2) for T` site validated by Sema and expanded by `VestraComptime` (§10).
public struct DeriveSite: Sendable {
    public let fileID: FileID
    public let moduleID: ModuleID
    public let protocolSyms: [SymbolID]
    public let targetType: TypeID
    public let span: SourceSpan

    public init(fileID: FileID, moduleID: ModuleID, protocolSyms: [SymbolID], targetType: TypeID, span: SourceSpan) {
        self.fileID = fileID
        self.moduleID = moduleID
        self.protocolSyms = protocolSyms
        self.targetType = targetType
        self.span = span
    }
}

/// A conformance to a protocol that declares `comptime { ... }` requirements (§7.3, §10).
public struct ProtocolComptimeCheck: Sendable {
    public let protocolSym: SymbolID
    public let targetType: TypeID
    public let span: SourceSpan

    public init(protocolSym: SymbolID, targetType: TypeID, span: SourceSpan) {
        self.protocolSym = protocolSym
        self.targetType = targetType
        self.span = span
    }
}

/// Side-table output of semantic analysis (Phase 2+), consumed by Comptime (Phase 4) and VIL (Phase 5).
public final class TypedProgram {
    public let target: TargetConfig
    public let types: TypeTable
    public let symbols: SymbolTable
    public let rules: SemaRules
    public let asts: [FileID: SourceFileAST]
    public let fileOrder: [FileID]
    public let fileModules: [FileID: ModuleID]
    public let fileImports: [FileID: [String: ModuleID]]
    public let declSymbols: [FileID: [DeclID: SymbolID]]
    public let symbolDecls: [SymbolID: (fileID: FileID, declID: DeclID)]
    public let exprTypes: [FileID: [ExprID: TypeID]]
    public let calleeFuncSymbols: [FileID: [ExprID: SymbolID]]
    public let genericInstantiations: [GenericInstantiation]
    public let deriveSites: [DeriveSite]
    public let protocolComptimeChecks: [ProtocolComptimeCheck]

    public init(
        target: TargetConfig,
        types: TypeTable,
        symbols: SymbolTable,
        rules: SemaRules,
        asts: [FileID: SourceFileAST],
        fileOrder: [FileID],
        fileModules: [FileID: ModuleID],
        fileImports: [FileID: [String: ModuleID]],
        declSymbols: [FileID: [DeclID: SymbolID]],
        symbolDecls: [SymbolID: (fileID: FileID, declID: DeclID)],
        exprTypes: [FileID: [ExprID: TypeID]],
        calleeFuncSymbols: [FileID: [ExprID: SymbolID]],
        genericInstantiations: [GenericInstantiation],
        deriveSites: [DeriveSite],
        protocolComptimeChecks: [ProtocolComptimeCheck]
    ) {
        self.target = target
        self.types = types
        self.symbols = symbols
        self.rules = rules
        self.asts = asts
        self.fileOrder = fileOrder
        self.fileModules = fileModules
        self.fileImports = fileImports
        self.declSymbols = declSymbols
        self.symbolDecls = symbolDecls
        self.exprTypes = exprTypes
        self.calleeFuncSymbols = calleeFuncSymbols
        self.genericInstantiations = genericInstantiations
        self.deriveSites = deriveSites
        self.protocolComptimeChecks = protocolComptimeChecks
    }
}

/// Two-pass module loader, name resolver, and bidirectional core type checker (Phase 2).
public final class TypeChecker {
    private let diagnostics: DiagnosticEngine
    private let target: TargetConfig
    private let types = TypeTable()
    private let symbols: SymbolTable
    private let rules: SemaRules

    private var allASTs: [FileID: SourceFileAST] = [:]
    private var fileModules: [FileID: ModuleID] = [:]
    private var fileImports: [FileID: [String: ModuleID]] = [:]
    private var fileForbids: [FileID: Set<TypeID>] = [:]
    private var moduleForbids: [ModuleID: Set<TypeID>] = [:]
    private var declSymbols: [FileID: [DeclID: SymbolID]] = [:]
    private var symbolDecls: [SymbolID: (fileID: FileID, declID: DeclID)] = [:]
    private var exprTypes: [FileID: [ExprID: TypeID]] = [:]
    private var allCalleeFuncSymbols: [FileID: [ExprID: SymbolID]] = [:]
    private var genericInstantiations: [GenericInstantiation] = []
    private var deriveSites: [DeriveSite] = []
    private var protocolComptimeChecks: [ProtocolComptimeCheck] = []

    // Active checking context
    private var currentFile: FileID = FileID(0)
    private var currentModule: ModuleID = ModuleID(0)
    private var currentAST: SourceFileAST!
    private var currentSelfType: TypeID? = nil
    private var currentReceiverMode: ParamMode? = nil
    private var isInStaticMethod: Bool = false
    private var isInInterruptHandler: Bool = false
    private var isInComptimeContext: Bool = false
    private var isInReflectiveDefault: Bool = false
    private var currentReturnType: TypeID
    private var currentThrowsType: TypeID? = nil
    private var activeCapabilities: Set<TypeID> = []
    private var typeParamBounds: [SymbolID: [TypeID]] = [:]
    private var activeSkolems: Set<SymbolID> = []
    private var protocolAssocScope: [String: (protocolSym: SymbolID, selfType: TypeID)] = [:]
    private var captureStack: [[String: (type: TypeID, span: SourceSpan)]] = []
    private var mutatedCaptureStack: [[String: SourceSpan]] = []
    private var scopeDepthAtClosure: [Int] = []
    private var inTryContext: Bool = false
    private var lastCallThrowsType: TypeID? = nil
    private var inDoBlock: Bool = false
    private var caughtErrorTypes: [TypeID] = []
    private var loopStack: [String?] = []
    private var genericScope: [String: SymbolID] = [:]
    private var scopes: [[String: (type: TypeID, isMutable: Bool)]] = []

    /// Tracks special built-in method calls like `.to[T]()` / `.toWrapping[T]()` / `Type.of`.
    private enum PendingBuiltinCall {
        case none
        case numericConvert(targetType: TypeID?)
        case typeOf
        case ptrFromAddress(ptrSym: SymbolID, elemType: TypeID)
        case rawMemoryOp(params: [FnParamType], returnType: TypeID, opName: String)
        case volatileLoad(explicitType: TypeID?)
        case volatileStore(explicitType: TypeID?)
    }
    private var pendingBuiltinCalls: [ExprID: PendingBuiltinCall] = [:]
    private var pendingGenericFunc: [ExprID: (SymbolID, [TypeArg])] = [:]
    private var calleeFuncSymbol: [ExprID: SymbolID] = [:]

    public init(diagnostics: DiagnosticEngine, target: TargetConfig = .macOSArm64) {
        self.diagnostics = diagnostics
        self.target = target
        self.symbols = SymbolTable(types: types)
        self.rules = SemaRules(types: types, symbols: symbols, target: target)
        self.currentReturnType = types.unitType
    }

    public func check(libFiles: [SourceFileAST], sourceFiles: [SourceFileAST]) -> TypedProgram {
        // Pass 1: Register modules (enforcing closed-module boundaries) and collect top-level decls.
        for ast in libFiles {
            registerFile(ast, isLibrary: true)
        }
        for ast in sourceFiles {
            registerFile(ast, isLibrary: false)
        }

        let allFiles = libFiles + sourceFiles
        for ast in allFiles {
            allASTs[ast.fileID] = ast
        }

        // Pass 2a: Resolve imports for every file.
        for ast in allFiles {
            resolveImports(for: ast)
        }

        // Pass 2b: Resolve consts, nominal fields/cases, function signatures, and extensions.
        for ast in allFiles {
            resolveDeclarations(in: ast)
        }

        // Pass 3: Type-check all function/method/extension/comptime bodies.
        for ast in allFiles {
            checkBodies(in: ast)
        }

        var astMap: [FileID: SourceFileAST] = [:]
        var fileOrder: [FileID] = []
        for ast in allFiles {
            astMap[ast.fileID] = ast
            fileOrder.append(ast.fileID)
        }
        for (fid, mapping) in declSymbols {
            for (did, sid) in mapping {
                symbolDecls[sid] = (fid, did)
            }
        }

        return TypedProgram(
            target: target,
            types: types,
            symbols: symbols,
            rules: rules,
            asts: astMap,
            fileOrder: fileOrder,
            fileModules: fileModules,
            fileImports: fileImports,
            declSymbols: declSymbols,
            symbolDecls: symbolDecls,
            exprTypes: exprTypes,
            calleeFuncSymbols: allCalleeFuncSymbols,
            genericInstantiations: genericInstantiations,
            deriveSites: deriveSites,
            protocolComptimeChecks: protocolComptimeChecks
        )
    }

    // MARK: - Pass 1: Module Registration & Declaration Collection

    private func registerFile(_ ast: SourceFileAST, isLibrary: Bool) {
        let modName = ast.moduleName?.joined ?? "<anonymous>"
        let modID: ModuleID
        if !isLibrary, let existing = symbols.findModule(fullName: modName), symbols[existing].isLibrary {
            diagnostics.error(
                .closedModule,
                "cannot declare code in closed module `\(modName)` outside its package manifest",
                at: ast.moduleName?.span
            )
            // Create an isolated module so checking can continue cleanly without polluting the library module.
            modID = symbols.getOrCreateModule(fullName: "\(modName)#rejected#\(ast.fileID.rawValue)", isLibrary: false)
        } else {
            modID = symbols.getOrCreateModule(fullName: modName, isLibrary: isLibrary)
        }

        fileModules[ast.fileID] = modID
        symbols.addFile(ast.fileID, to: modID)
        declSymbols[ast.fileID] = [:]
        exprTypes[ast.fileID] = [:]

        for declID in ast.declarations {
            collectTopLevelDecl(declID, in: ast, moduleID: modID)
        }
    }

    private func registerTopLevel(
        _ sym: SymbolID,
        named name: String,
        in moduleID: ModuleID,
        attrs: [Attribute],
        at span: SourceSpan
    ) {
        let isWhenGated = attrs.contains { $0.name == "when" }
        if symbols[moduleID].members[name] != nil {
            if !isWhenGated {
                diagnostics.error(.typeMismatch, "duplicate declaration of `\(name)` in module `\(symbols[moduleID].fullName)`", at: span)
            }
            return
        }
        symbols.register(sym, named: name, in: moduleID)
    }

    /// For syntax the parser reads but the checker does not yet check. Every such
    /// construct is rejected rather than silently accepted.
    private func unimplemented(_ what: String, at span: SourceSpan) {
        diagnostics.error(.unimplemented, "\(what) is not yet checked by this compiler", at: span)
    }

    private func collectTopLevelDecl(_ declID: DeclID, in ast: SourceFileAST, moduleID: ModuleID) {
        let node = ast.arena[declID]
        switch node.kind {
        case .typeAlias:
            unimplemented("`typealias`", at: node.span)

        case .moduleAsm:
            unimplemented("module-level `asm`", at: node.span)

        case .struct(let s):
            if s.modifiers.contains(.capability) {
                unimplemented("`capability struct`", at: s.span)
            }
            var sym = StructSymbol(
                name: s.name,
                visibility: s.visibility,
                modifiers: s.modifiers,
                attributes: s.attributes,
                declFileID: ast.fileID,
                declModuleID: moduleID,
                span: s.span
            )
            sym.genericParams = collectGenericParamSymbols(s.generics)
            let id = symbols.addSymbol(.struct(sym))
            registerTopLevel(id, named: s.name, in: moduleID, attrs: s.attributes, at: s.span)
            declSymbols[ast.fileID]?[declID] = id

        case .enum(let e):
            var sym = EnumSymbol(
                name: e.name,
                visibility: e.visibility,
                modifiers: e.modifiers,
                attributes: e.attributes,
                declFileID: ast.fileID,
                declModuleID: moduleID,
                span: e.span
            )
            sym.genericParams = collectGenericParamSymbols(e.generics)
            let id = symbols.addSymbol(.enum(sym))
            registerTopLevel(id, named: e.name, in: moduleID, attrs: e.attributes, at: e.span)
            declSymbols[ast.fileID]?[declID] = id

        case .protocol(let p):
            var sym = ProtocolSymbol(
                name: p.name,
                visibility: p.visibility,
                attributes: p.attributes,
                declFileID: ast.fileID,
                declModuleID: moduleID,
                span: p.span
            )
            sym.genericParams = collectGenericParamSymbols(p.generics)
            let id = symbols.addSymbol(.protocol(sym))
            registerTopLevel(id, named: p.name, in: moduleID, attrs: p.attributes, at: p.span)
            declSymbols[ast.fileID]?[declID] = id

        case .function(let fn):
            var sym = FuncSymbol(
                name: fn.name,
                visibility: fn.visibility,
                attributes: fn.attributes,
                isComptime: fn.isComptime,
                isStatic: fn.isStatic,
                receiverMode: fn.receiverMode,
                declFileID: ast.fileID,
                declModuleID: moduleID,
                ownerType: nil,
                span: fn.span,
                returnType: types.unitType
            )
            sym.genericParams = collectGenericParamSymbols(fn.generics)
            let id = symbols.addSymbol(.func(sym))
            registerTopLevel(id, named: fn.name, in: moduleID, attrs: fn.attributes, at: fn.span)
            declSymbols[ast.fileID]?[declID] = id

        case .const(let c):
            let sym = ConstSymbol(
                name: c.name,
                visibility: c.visibility,
                declFileID: ast.fileID,
                declModuleID: moduleID,
                span: c.span,
                type: types.intType
            )
            let id = symbols.addSymbol(.const(sym))
            registerTopLevel(id, named: c.name, in: moduleID, attrs: c.attributes, at: c.span)
            declSymbols[ast.fileID]?[declID] = id

        case .static(let st):
            let sym = StaticSymbol(
                name: st.name,
                visibility: st.visibility,
                isNoInit: st.attributes.contains { $0.name == "noinit" },
                declFileID: ast.fileID,
                declModuleID: moduleID,
                span: st.span,
                type: types.errorType
            )
            let id = symbols.addSymbol(.staticVar(sym))
            registerTopLevel(id, named: st.name, in: moduleID, attrs: st.attributes, at: st.span)
            declSymbols[ast.fileID]?[declID] = id

        case .extension, .derive, .comptimeBlock:
            break
        }
    }

    private func collectGenericParamSymbols(_ params: [GenericParam]) -> [GenericParamInfo] {
        params.map { p in
            switch p.kind {
            case .type(let name, _):
                let sym = symbols.addSymbol(.genericTypeParam(name: name, isBrand: false))
                return GenericParamInfo(symbol: sym, name: name, kind: .type(bounds: []))
            case .constant(let name, _):
                let sym = symbols.addSymbol(.genericConstParam(name: name, type: types.intType))
                return GenericParamInfo(symbol: sym, name: name, kind: .constant(types.intType))
            case .errorSet(let name, _):
                unimplemented("an error-set parameter", at: p.span)
                let sym = symbols.addSymbol(.genericTypeParam(name: name, isBrand: false))
                return GenericParamInfo(symbol: sym, name: name, kind: .type(bounds: []))

            case .capabilityRow(let name, let bound):
                let sym = symbols.addSymbol(.capabilityRowParam(name: name))
                if bound != nil { unimplemented("a bound on a capability row", at: p.span) }
                return GenericParamInfo(symbol: sym, name: name, kind: .capabilityRow)
            }
        }
    }

    // MARK: - Pass 2: Imports, Forbids, Signatures, Members & Extensions

    private func resolveImports(for ast: SourceFileAST) {
        currentFile = ast.fileID
        currentModule = fileModules[ast.fileID]!
        currentAST = ast
        var map: [String: ModuleID] = [:]
        for imp in ast.imports {
            let full = imp.path.joined
            if let modID = symbols.findModule(fullName: full) {
                let short = imp.path.parts.last ?? full
                map[short] = modID
                map[full] = modID
            } else {
                diagnostics.error(.noMember, "cannot find module `\(full)`", at: imp.span)
            }
        }
        fileImports[ast.fileID] = map

        var forbidden: Set<TypeID> = []
        for f in ast.forbids {
            for capExpr in f.capabilities {
                let capTy = resolveType(capExpr)
                if capTy != types.errorType {
                    forbidden.insert(capTy)
                }
            }
        }
        fileForbids[ast.fileID] = forbidden
        moduleForbids[currentModule, default: []].formUnion(forbidden)
    }

    private func resolveDeclarations(in ast: SourceFileAST) {
        currentFile = ast.fileID
        currentModule = fileModules[ast.fileID]!
        currentAST = ast
        genericScope = [:]

        // Resolve consts first so their values are available in generic args like `RwReg[GPU_RCSU + 0x218]`.
        for declID in ast.declarations {
            if case .const(let c) = ast.arena[declID].kind,
               let symID = declSymbols[ast.fileID]?[declID] {
                let annotated = c.type.map { resolveType($0) }
                let val = evalConstExpr(c.value)
                let ty = annotated ?? types.defaultLiteralType(checkExpr(c.value, expected: nil))
                symbols.updateSymbol(symID) { kind in
                    if case .const(var cs) = kind {
                        cs.type = ty
                        cs.value = val
                        kind = .const(cs)
                    }
                }
            }
        }

        // Resolve structs, enums, protocols, functions, statics, extensions.
        for declID in ast.declarations {
            let node = ast.arena[declID]
            switch node.kind {
            case .struct(let s):
                guard let symID = declSymbols[ast.fileID]?[declID] else { continue }
                resolveStructDecl(s, symID: symID)

            case .enum(let e):
                guard let symID = declSymbols[ast.fileID]?[declID] else { continue }
                resolveEnumDecl(e, symID: symID)

            case .protocol(let p):
                guard let symID = declSymbols[ast.fileID]?[declID] else { continue }
                resolveProtocolDecl(p, symID: symID)

            case .function(let fn):
                guard let symID = declSymbols[ast.fileID]?[declID] else { continue }
                resolveFuncSignature(fn, symID: symID, ownerType: nil)

            case .static(let st):
                guard let symID = declSymbols[ast.fileID]?[declID] else { continue }
                let ty = resolveType(st.type)
                symbols.updateSymbol(symID) { kind in
                    if case .staticVar(var sv) = kind {
                        sv.type = ty
                        kind = .staticVar(sv)
                    }
                }

            case .extension(let ext):
                resolveExtensionDecl(ext)

            case .derive(let d):
                resolveDeriveDecl(d)

            case .const, .comptimeBlock, .typeAlias, .moduleAsm:
                break
            }
        }
    }

    private func resolveGenericParamTypes(_ astParams: [GenericParam], info: inout [GenericParamInfo]) {
        for i in 0..<min(astParams.count, info.count) {
            switch astParams[i].kind {
            case .constant(_, let tyExpr):
                let ty = resolveType(tyExpr)
                let sym = info[i].symbol
                info[i] = GenericParamInfo(symbol: sym, name: info[i].name, kind: .constant(ty))
                symbols.updateSymbol(sym) { kind in
                    if case .genericConstParam(let n, _) = kind {
                        kind = .genericConstParam(name: n, type: ty)
                    }
                }
            case .type(_, let boundExpr):
                var bounds: [TypeID] = []
                if let bExpr = boundExpr {
                    if case .composition(let parts) = currentAST.arena[bExpr].kind {
                        bounds = parts.map { resolveType($0) }
                    } else {
                        bounds = [resolveType(bExpr)]
                    }
                }
                let sym = info[i].symbol
                info[i] = GenericParamInfo(symbol: sym, name: info[i].name, kind: .type(bounds: bounds))
                typeParamBounds[sym] = bounds
            case .capabilityRow, .errorSet:
                break
            }
        }
    }

    private func pushGenericScope(_ params: [GenericParamInfo]) -> [String: SymbolID] {
        let saved = genericScope
        for p in params {
            genericScope[p.name] = p.symbol
        }
        return saved
    }

    private func resolveStructDecl(_ s: StructDecl, symID: SymbolID) {
        guard case .struct(var sym) = symbols[symID] else { return }
        resolveGenericParamTypes(s.generics, info: &sym.genericParams)
        let savedGen = pushGenericScope(sym.genericParams)
        let savedSelf = currentSelfType
        currentSelfType = nominalSelfType(symID: symID, genericParams: sym.genericParams)

        var fields: [FieldInfo] = []
        var methods: [String: SymbolID] = [:]
        var staticMethods: [String: SymbolID] = [:]
        var consts: [String: SymbolID] = [:]
        var hasDeinit = false

        for member in s.members {
            switch member {
            case .field(let f):
                let ty = resolveType(f.type)
                fields.append(FieldInfo(
                    name: f.name,
                    visibility: f.visibility,
                    isMutable: f.isMutable,
                    type: ty,
                    attributes: f.attributes,
                    declFileID: currentFile,
                    declModuleID: currentModule,
                    span: f.span
                ))
            case .deinit:
                hasDeinit = true
            case .decl(let mDeclID):
                switch currentAST.arena[mDeclID].kind {
                case .function(let fn):
                    let mSymID = createAndResolveMethod(fn, ownerType: symID)
                    declSymbols[currentFile]?[mDeclID] = mSymID
                    if fn.isStatic {
                        staticMethods[fn.name] = mSymID
                    } else {
                        methods[fn.name] = mSymID
                    }
                case .const(let c):
                    let ty = c.type.map { resolveType($0) } ?? types.intType
                    let val = evalConstExpr(c.value)
                    let cSym = symbols.addSymbol(.const(ConstSymbol(
                        name: c.name,
                        visibility: c.visibility,
                        declFileID: currentFile,
                        declModuleID: currentModule,
                        span: c.span,
                        type: ty,
                        value: val
                    )))
                    consts[c.name] = cSym
                default:
                    break
                }
            }
        }

        currentSelfType = savedSelf
        genericScope = savedGen

        sym.fields = fields
        sym.methods = methods
        sym.staticMethods = staticMethods
        sym.consts = consts
        sym.hasDeinit = hasDeinit
        symbols.updateSymbol(symID) { $0 = .struct(sym) }
    }

    private func resolveEnumDecl(_ e: EnumDecl, symID: SymbolID) {
        guard case .enum(var sym) = symbols[symID] else { return }
        resolveGenericParamTypes(e.generics, info: &sym.genericParams)
        let savedGen = pushGenericScope(sym.genericParams)
        let savedSelf = currentSelfType
        currentSelfType = nominalSelfType(symID: symID, genericParams: sym.genericParams)

        sym.rawType = e.rawType.map { resolveType($0) }
        var cases: [EnumCaseInfo] = []
        var methods: [String: SymbolID] = [:]
        var staticMethods: [String: SymbolID] = [:]
        var consts: [String: SymbolID] = [:]

        for member in e.members {
            switch member {
            case .case(let c):
                let payloads = c.payloads.map { ($0.label, resolveType($0.type)) }
                let rv = c.rawValue.flatMap { evalConstExpr($0) }
                cases.append(EnumCaseInfo(name: c.name, payloads: payloads, rawValue: rv, span: c.span))
            case .decl(let mDeclID):
                switch currentAST.arena[mDeclID].kind {
                case .function(let fn):
                    let mSymID = createAndResolveMethod(fn, ownerType: symID)
                    declSymbols[currentFile]?[mDeclID] = mSymID
                    if fn.isStatic {
                        staticMethods[fn.name] = mSymID
                    } else {
                        methods[fn.name] = mSymID
                    }
                case .const(let c):
                    let ty = c.type.map { resolveType($0) } ?? types.intType
                    let cSym = symbols.addSymbol(.const(ConstSymbol(
                        name: c.name,
                        visibility: c.visibility,
                        declFileID: currentFile,
                        declModuleID: currentModule,
                        span: c.span,
                        type: ty,
                        value: evalConstExpr(c.value)
                    )))
                    consts[c.name] = cSym
                default:
                    break
                }
            }
        }

        currentSelfType = savedSelf
        genericScope = savedGen

        sym.cases = cases
        sym.methods = methods
        sym.staticMethods = staticMethods
        sym.consts = consts
        symbols.updateSymbol(symID) { $0 = .enum(sym) }
    }

    private func resolveProtocolDecl(_ p: ProtocolDecl, symID: SymbolID) {
        guard case .protocol(var sym) = symbols[symID] else { return }
        resolveGenericParamTypes(p.generics, info: &sym.genericParams)
        let savedGen = pushGenericScope(sym.genericParams)
        let savedSelf = currentSelfType
        let savedAssoc = protocolAssocScope
        let protoSelf = nominalSelfType(symID: symID, genericParams: sym.genericParams)
        currentSelfType = protoSelf

        sym.superProtocols = p.superProtocols.map { resolveType($0) }

        // First collect associated type names so protocol method signatures can reference them.
        for member in p.members {
            if case .assocType(let name, let bound, _) = member {
                let bounds: [TypeID]
                if let b = bound {
                    if case .composition(let parts) = currentAST.arena[b].kind {
                        bounds = parts.map { resolveType($0) }
                    } else {
                        bounds = [resolveType(b)]
                    }
                } else {
                    bounds = []
                }
                sym.assocTypes[name] = bounds
                protocolAssocScope[name] = (symID, protoSelf)
            }
        }

        for member in p.members {
            switch member {
            case .decl(let mDeclID):
                if case .function(let fn) = currentAST.arena[mDeclID].kind {
                    let mSymID = createAndResolveMethod(fn, ownerType: symID)
                    declSymbols[currentFile]?[mDeclID] = mSymID
                    sym.methods[fn.name] = mSymID
                    if fn.isComptime && fn.body != nil {
                        sym.reflectiveDefaults[fn.name] = (currentFile, mDeclID, mSymID)
                    }
                }
            case .comptimeRequirement(let block, let span):
                sym.comptimeRequirements.append((currentFile, block, span))
            case .assocType:
                break
            case .assocRow(_, _, let span), .assocSet(_, _, let span):
                unimplemented("an associated row or error set", at: span)
            }
        }

        protocolAssocScope = savedAssoc
        currentSelfType = savedSelf
        genericScope = savedGen
        symbols.updateSymbol(symID) { $0 = .protocol(sym) }
    }

    private func resolveExtensionDecl(_ ext: ExtensionDecl) {
        if !ext.generics.isEmpty {
            unimplemented("a generic `extension`", at: ext.span)
        }
        let savedGen = pushExtensionGenericScope(for: ext.targetType)
        let targetTy = resolveType(ext.targetType)
        let conformanceTarget: ConformanceTarget?
        let targetOriginModule: ModuleID?
        let ownerSym: SymbolID?

        switch types[targetTy] {
        case .nominal(let sym, _):
            conformanceTarget = .nominal(sym)
            ownerSym = sym
            targetOriginModule = symbols.visibilityAndOrigin(of: sym)?.2
        case .primitive(let p):
            conformanceTarget = .primitive(p)
            ownerSym = nil
            targetOriginModule = symbols.coreModuleID
        default:
            conformanceTarget = nil
            ownerSym = nil
            targetOriginModule = nil
        }

        let isAsserted = ext.attributes.contains { $0.name == "asserted" }
        let isRetroactive = ext.attributes.contains { $0.name == "retroactive" }
        let conformsSendable = ext.conformances.contains { confExpr in
            if case .named(let path, _) = currentAST.arena[confExpr].kind {
                return path.joined == "Sendable"
            }
            return false
        }
        if isAsserted && conformsSendable, let targetSym = ownerSym {
            if let rawMemSym = symbols.builtinCapabilities["RawMemory"],
               isCapabilityForbidden(types.intern(.nominal(rawMemSym, []))) {
                diagnostics.error(
                    .forbiddenCapability,
                    "`@asserted extension ...: Sendable` is forbidden in this module (`forbid RawMemory`)",
                    at: ext.span
                )
            }
            symbols.updateSymbol(targetSym) { kind in
                switch kind {
                case .struct(var s): s.isAssertedSendable = true; kind = .struct(s)
                case .enum(var e): e.isAssertedSendable = true; kind = .enum(e)
                default: break
                }
            }
        }

        let savedSelf = currentSelfType
        currentSelfType = targetTy
        var assocBindings: [String: TypeID] = [:]
        var extMethods: [String: SymbolID] = [:]

        for member in ext.members {
            switch member {
            case .assocTypeBinding(let name, let tyExpr, _):
                assocBindings[name] = resolveType(tyExpr)
            case .assocRowBinding(_, _, let span), .assocSetBinding(_, _, let span):
                unimplemented("an associated row or error set", at: span)
            case .decl(let mDeclID):
                if case .function(let fn) = currentAST.arena[mDeclID].kind {
                    let mSymID = createAndResolveMethod(fn, ownerType: ownerSym ?? symbols.typeSym)
                    declSymbols[currentFile]?[mDeclID] = mSymID
                    extMethods[fn.name] = mSymID
                    if let targetSym = ownerSym {
                        symbols.updateSymbol(targetSym) { kind in
                            switch kind {
                            case .struct(var s):
                                if fn.isStatic { s.staticMethods[fn.name] = mSymID } else { s.methods[fn.name] = mSymID }
                                kind = .struct(s)
                            case .enum(var e):
                                if fn.isStatic { e.staticMethods[fn.name] = mSymID } else { e.methods[fn.name] = mSymID }
                                kind = .enum(e)
                            default:
                                break
                            }
                        }
                    } else if case .primitive(let prim) = types[targetTy] {
                        symbols.registerPrimitiveMethod(prim, name: fn.name, sym: mSymID)
                    }
                }
            }
        }

        // Register explicit protocol conformances with @sealed, @retroactive, coherence, and completeness checks (§7.3).
        if let target = conformanceTarget {
            for confExpr in ext.conformances {
                let confTy = resolveType(confExpr)
                guard case .nominal(let protoSym, _) = types[confTy],
                      case .protocol(let proto) = symbols[protoSym] else { continue }

                if proto.isSealed && proto.declModuleID != currentModule {
                    diagnostics.error(
                        .typeMismatch,
                        "cannot conform `\(types.format(targetTy, symbols: symbols))` to `@sealed` protocol `\(proto.name)` outside its defining module",
                        at: currentAST.arena[confExpr].span
                    )
                }

                let isLocalTarget = (targetOriginModule == currentModule)
                let isLocalProto = (proto.declModuleID == currentModule)
                if !isLocalTarget && !isLocalProto && !isRetroactive && !isAsserted {
                    diagnostics.error(
                        .typeMismatch,
                        "conformance of foreign type `\(types.format(targetTy, symbols: symbols))` to foreign protocol `\(proto.name)` requires `@retroactive`",
                        at: currentAST.arena[confExpr].span
                    )
                }

                if !proto.comptimeRequirements.isEmpty {
                    protocolComptimeChecks.append(ProtocolComptimeCheck(
                        protocolSym: protoSym,
                        targetType: targetTy,
                        span: ext.span
                    ))
                }

                // Check super-protocol conformances BEFORE registering this conformance
                // (otherwise `hasExplicitConformance` would see this sub-protocol and think the super-protocol is already satisfied).
                if !proto.isBuiltin {
                    for supTy in proto.superProtocols {
                        if case .nominal(let supSym, _) = types[supTy],
                           !rules.conforms(targetTy, to: supSym, typeParamBounds: typeParamBounds) {
                            diagnostics.error(
                                .typeMismatch,
                                "conformance of `\(types.format(targetTy, symbols: symbols))` to `\(proto.name)` also requires conformance to super-protocol `\(symbols.name(of: supSym))`",
                                at: ext.span
                            )
                        }
                    }
                }

                let key = ConformanceKey(target: target, protocolSym: protoSym)
                let info = ConformanceInfo(
                    declFileID: currentFile,
                    declModuleID: currentModule,
                    isRetroactive: isRetroactive,
                    assocBindings: assocBindings,
                    methods: extMethods,
                    span: ext.span
                )
                if !symbols.registerConformance(key: key, info: info) {
                    diagnostics.error(
                        .typeMismatch,
                        "duplicate conformance of `\(types.format(targetTy, symbols: symbols))` to protocol `\(proto.name)`",
                        at: currentAST.arena[confExpr].span
                    )
                }

                // Verify required associated types, assoc-type bounds, and method signatures (§7.3).
                if !proto.isBuiltin {
                    for (reqAssoc, reqBounds) in proto.assocTypes {
                        guard let boundTy = assocBindings[reqAssoc] else {
                            diagnostics.error(
                                .typeMismatch,
                                "conformance of `\(types.format(targetTy, symbols: symbols))` to `\(proto.name)` is missing associated type `\(reqAssoc)`",
                                at: ext.span
                            )
                            continue
                        }
                        for b in reqBounds {
                            if case .nominal(let bProtoSym, _) = types[b],
                               !rules.conforms(boundTy, to: bProtoSym, typeParamBounds: typeParamBounds) {
                                diagnostics.error(
                                    .typeMismatch,
                                    "associated type `\(reqAssoc)` = `\(types.format(boundTy, symbols: symbols))` does not conform to `\(symbols.name(of: bProtoSym))`",
                                    at: ext.span
                                )
                            }
                        }
                    }
                    let protoSelf = nominalSelfType(symID: protoSym, genericParams: proto.genericParams)
                    for (reqMethod, reqSymID) in proto.methods {
                        let implSymID: SymbolID?
                        if let m = extMethods[reqMethod] {
                            implSymID = m
                        } else if let targetSym = ownerSym {
                            switch symbols[targetSym] {
                            case .struct(let s): implSymID = s.methods[reqMethod] ?? s.staticMethods[reqMethod]
                            case .enum(let e): implSymID = e.methods[reqMethod] ?? e.staticMethods[reqMethod]
                            default: implSymID = nil
                            }
                        } else if case .primitive(let p) = types[targetTy] {
                            implSymID = symbols.primitiveMethods[p]?[reqMethod]
                        } else {
                            implSymID = nil
                        }
                        guard let implID = implSymID,
                              case .func(let reqFn) = symbols[reqSymID],
                              case .func(let implFn) = symbols[implID] else {
                            diagnostics.error(
                                .typeMismatch,
                                "conformance of `\(types.format(targetTy, symbols: symbols))` to `\(proto.name)` is missing required method `\(reqMethod)`",
                                at: ext.span
                            )
                            continue
                        }
                        verifyProtocolMethodSignature(
                            reqFn: reqFn,
                            implFn: implFn,
                            protoSelf: protoSelf,
                            targetTy: targetTy,
                            protoName: proto.name,
                            at: implFn.span
                        )
                    }
                }
            }
        }

        currentSelfType = savedSelf
        genericScope = savedGen
    }

    private func resolveDeriveDecl(_ d: DeriveDecl) {
        let targetTy = resolveType(d.targetType)
        guard case .nominal(let targetSym, let targetArgs) = types[targetTy] else {
            diagnostics.error(
                .typeMismatch,
                "`derive` target must be a struct or enum type, found `\(types.format(targetTy, symbols: symbols))`",
                at: d.span
            )
            return
        }

        // Check if target is a @repr(union) (§10: never legal for a union)
        var isUnion = false
        var isUniqueOrLinear = false
        var fieldTypes: [(name: String, type: TypeID, vis: Visibility, fileID: FileID, modID: ModuleID)] = []
        var isEnumTarget = false

        switch symbols[targetSym] {
        case .struct(let s):
            let subst = rules.buildSubstitution(params: s.genericParams, args: targetArgs)
            if let declAST = allASTs[s.declFileID] {
                for attr in s.attributes where attr.name == "repr" {
                    for arg in attr.args {
                        if case .ident("union") = declAST.arena[arg.expr].kind {
                            isUnion = true
                        }
                    }
                }
            }
            isUniqueOrLinear = s.modifiers.contains(.unique) || s.modifiers.contains(.linear)
            for f in s.fields {
                fieldTypes.append((f.name, rules.substitute(f.type, with: subst), f.visibility, f.declFileID, f.declModuleID))
            }
        case .enum(let e):
            isEnumTarget = true
            let subst = rules.buildSubstitution(params: e.genericParams, args: targetArgs)
            isUniqueOrLinear = e.modifiers.contains(.unique) || e.modifiers.contains(.linear)
            for c in e.cases {
                for (idx, p) in c.payloads.enumerated() {
                    fieldTypes.append(("\(c.name).\(p.label ?? "\(idx)")", rules.substitute(p.type, with: subst), e.visibility, e.declFileID, e.declModuleID))
                }
            }
        default:
            diagnostics.error(
                .typeMismatch,
                "`derive` target must be a struct or enum type, found `\(types.format(targetTy, symbols: symbols))`",
                at: d.span
            )
            return
        }

        if isUnion {
            diagnostics.error(
                .typeMismatch,
                "`derive` is not permitted for `@repr(union)` type `\(types.format(targetTy, symbols: symbols))` (§10)",
                at: d.span
            )
            return
        }

        // §10: Every field of T must be visible at the `derive` declaration site.
        for f in fieldTypes {
            if !rules.isAccessible(
                visibility: f.vis,
                declFileID: f.fileID,
                declModuleID: f.modID,
                fromFile: currentFile,
                fromModule: currentModule
            ) {
                diagnostics.error(
                    .notVisible,
                    "cannot `derive` for `\(types.format(targetTy, symbols: symbols))`: field `\(f.name)` is not visible here (§10)",
                    at: d.span
                )
            }
        }

        var resolvedProtoSyms: [SymbolID] = []
        for protoExpr in d.protocols {
            let protoTy = resolveType(protoExpr)
            guard case .nominal(let protoSym, _) = types[protoTy],
                  case .protocol(let proto) = symbols[protoSym] else {
                diagnostics.error(
                    .typeMismatch,
                    "`derive` argument must be a protocol, found `\(types.format(protoTy, symbols: symbols))`",
                    at: currentAST.arena[protoExpr].span
                )
                continue
            }

            // §10: `derive(Clone)` for a `unique` or `linear` type is rejected everywhere.
            if protoSym == symbols.cloneProtoSym && isUniqueOrLinear {
                diagnostics.error(
                    .copyOfMoveOnly,
                    "cannot `derive(Clone)` for `unique` or `linear` type `\(types.format(targetTy, symbols: symbols))` (§10)",
                    at: currentAST.arena[protoExpr].span
                )
                continue
            }

            // §10: Reflective defaults are defined for records other than unions; not sum types.
            if isEnumTarget && !proto.reflectiveDefaults.isEmpty {
                diagnostics.error(
                    .typeMismatch,
                    "reflective `derive(\(proto.name))` is not supported for sum type `\(types.format(targetTy, symbols: symbols))` (§10)",
                    at: currentAST.arena[protoExpr].span
                )
                continue
            }

            // §10: Every field and payload type must conform to P for standard derivable protocols
            // (and user protocols without reflective defaults). For user protocols with reflective
            // defaults, field requirements are checked when expanding the reflective default on T.
            var allFieldsConform = true
            if proto.reflectiveDefaults.isEmpty {
                for f in fieldTypes {
                    if !rules.conforms(f.type, to: protoSym, typeParamBounds: typeParamBounds) {
                        allFieldsConform = false
                        diagnostics.error(
                            .typeMismatch,
                            "cannot `derive(\(proto.name))` for `\(types.format(targetTy, symbols: symbols))`: field `\(f.name)` of type `\(types.format(f.type, symbols: symbols))` does not conform to `\(proto.name)`",
                            at: currentAST.arena[protoExpr].span
                        )
                    }
                }
            }

            if allFieldsConform {
                let key = ConformanceKey(target: .nominal(targetSym), protocolSym: protoSym)
                let info = ConformanceInfo(
                    declFileID: currentFile,
                    declModuleID: currentModule,
                    isRetroactive: false,
                    assocBindings: [:],
                    methods: [:],
                    span: d.span
                )
                if !symbols.registerConformance(key: key, info: info) {
                    diagnostics.error(
                        .typeMismatch,
                        "duplicate conformance of `\(types.format(targetTy, symbols: symbols))` to protocol `\(proto.name)`",
                        at: currentAST.arena[protoExpr].span
                    )
                } else {
                    resolvedProtoSyms.append(protoSym)
                    if !proto.comptimeRequirements.isEmpty {
                        protocolComptimeChecks.append(ProtocolComptimeCheck(
                            protocolSym: protoSym,
                            targetType: targetTy,
                            span: d.span
                        ))
                    }
                }
            }
        }

        if !resolvedProtoSyms.isEmpty {
            deriveSites.append(DeriveSite(
                fileID: currentFile,
                moduleID: currentModule,
                protocolSyms: resolvedProtoSyms,
                targetType: targetTy,
                span: d.span
            ))
        }
    }

    private func pushExtensionGenericScope(for targetTypeExpr: TypeExprID) -> [String: SymbolID] {
        let saved = genericScope
        if case .named(let path, let gargs) = currentAST.arena[targetTypeExpr].kind, !gargs.isEmpty {
            // Look up the target struct/enum's own generic parameter symbols so Pass 2 and Pass 3
            // share the exact same SymbolIDs for `extension Box[T]`.
            var ownerGenericParams: [GenericParamInfo] = []
            if let sym = resolveTypeSymbol(path: path, span: path.span) {
                switch symbols[sym] {
                case .struct(let s): ownerGenericParams = s.genericParams
                case .enum(let e): ownerGenericParams = e.genericParams
                default: break
                }
            }
            for (idx, garg) in gargs.enumerated() {
                if case .type(let tExpr) = garg.kind,
                   case .named(let p, let subArgs) = currentAST.arena[tExpr].kind,
                   p.parts.count == 1, subArgs.isEmpty {
                    let name = p.parts[0]
                    if PrimitiveKind(rawValue: name) == nil,
                       genericScope[name] == nil,
                       symbols[currentModule].members[name] == nil,
                       symbols[symbols.coreModuleID].members[name] == nil {
                        if idx < ownerGenericParams.count {
                            genericScope[name] = ownerGenericParams[idx].symbol
                        } else {
                            let tpSym = symbols.addSymbol(.genericTypeParam(name: name, isBrand: false))
                            genericScope[name] = tpSym
                        }
                    }
                }
            }
        }
        return saved
    }

    private func verifyProtocolMethodSignature(
        reqFn: FuncSymbol,
        implFn: FuncSymbol,
        protoSelf: TypeID,
        targetTy: TypeID,
        protoName: String,
        at span: SourceSpan
    ) {
        if reqFn.isStatic != implFn.isStatic {
            diagnostics.error(.typeMismatch, "method `\(implFn.name)` static modifier does not match protocol `\(protoName)`", at: span)
        }
        if reqFn.receiverMode != implFn.receiverMode {
            diagnostics.error(.typeMismatch, "method `\(implFn.name)` receiver mode does not match protocol `\(protoName)`", at: span)
        }
        if reqFn.params.count != implFn.params.count {
            diagnostics.error(.typeMismatch, "method `\(implFn.name)` has \(implFn.params.count) parameter(s), but protocol `\(protoName)` requires \(reqFn.params.count)", at: span)
            return
        }
        for (rp, ip) in zip(reqFn.params, implFn.params) {
            let expectedParamTy = replaceProtocolSelf(rp.type, protoSelf: protoSelf, with: targetTy)
            if rp.mode != ip.mode || !isAssignable(from: expectedParamTy, to: ip.type) || !isAssignable(from: ip.type, to: expectedParamTy) {
                diagnostics.error(
                    .typeMismatch,
                    "parameter `\(ip.name)` of `\(implFn.name)` has type `\(types.format(ip.type, symbols: symbols))`, expected `\(types.format(expectedParamTy, symbols: symbols))` from protocol `\(protoName)`",
                    at: span
                )
            }
        }
        let expectedRet = replaceProtocolSelf(reqFn.returnType, protoSelf: protoSelf, with: targetTy)
        if !isAssignable(from: implFn.returnType, to: expectedRet) {
            diagnostics.error(
                .typeMismatch,
                "return type of `\(implFn.name)` is `\(types.format(implFn.returnType, symbols: symbols))`, expected `\(types.format(expectedRet, symbols: symbols))` from protocol `\(protoName)`",
                at: span
            )
        }
        if reqFn.throwsType != implFn.throwsType {
            diagnostics.error(.typeMismatch, "`throws` clause of `\(implFn.name)` does not match protocol `\(protoName)`", at: span)
        }
    }

    private func validateWhenAttributes(_ attrs: [Attribute]) {
        for attr in attrs where attr.name == "when" {
            if attr.args.count != 1 {
                diagnostics.error(.typeMismatch, "`@when(...)` expects exactly 1 compile-time configuration predicate", at: attr.span)
            } else {
                let predTy = checkExpr(attr.args[0].expr, expected: types.boolType)
                checkAssignable(from: predTy, to: types.boolType, at: attr.args[0].span)
            }
        }
    }

    private func createAndResolveMethod(_ fn: FuncDecl, ownerType: SymbolID) -> SymbolID {
        var sym = FuncSymbol(
            name: fn.name,
            visibility: fn.visibility,
            attributes: fn.attributes,
            isComptime: fn.isComptime,
            isStatic: fn.isStatic,
            receiverMode: fn.receiverMode,
            declFileID: currentFile,
            declModuleID: currentModule,
            ownerType: ownerType,
            span: fn.span,
            returnType: types.unitType
        )
        sym.genericParams = collectGenericParamSymbols(fn.generics)
        let id = symbols.addSymbol(.func(sym))
        resolveFuncSignature(fn, symID: id, ownerType: ownerType)
        return id
    }

    private func resolveFuncSignature(_ fn: FuncDecl, symID: SymbolID, ownerType: SymbolID?) {
        guard case .func(var sym) = symbols[symID] else { return }
        resolveGenericParamTypes(fn.generics, info: &sym.genericParams)
        let savedGen = pushGenericScope(sym.genericParams)

        sym.params = fn.params.map { p in
            FuncParamInfo(
                label: p.label,
                name: p.name,
                mode: p.mode,
                type: resolveType(p.type),
                hasDefault: p.defaultValue != nil
            )
        }
        if fn.effects.inoutCapabilities.contains(true) {
            unimplemented("an `inout` capability", at: fn.span)
        }
        sym.capabilities = fn.effects.capabilities.map { resolveType($0) }
        sym.throwsType = fn.effects.throwsType.map { resolveType($0) }
        sym.returnType = fn.returnType.map { resolveType($0) } ?? types.unitType

        // Record any struct capabilities named in `using` rows (§8.3) and check `forbid` (§8.4).
        for (capExpr, capTy) in zip(fn.effects.capabilities, sym.capabilities) {
            if case .nominal(let capSym, _) = types[capTy], case .struct = symbols[capSym] {
                symbols.markStructCapability(capSym)
            }
            if isCapabilityForbidden(capTy) {
                diagnostics.error(
                    .forbiddenCapability,
                    "function `\(fn.name)` cannot request forbidden capability `\(types.format(capTy, symbols: symbols))`",
                    at: currentAST.arena[capExpr].span
                )
            }
        }
        checkLinkageForbids(attrs: fn.attributes, at: fn.span)

        // Check `@interrupt` capability row restrictions (§8.2, §12.3):
        // empty `using` row, `Unit` return type, and no `throws(...)`.
        if fn.attributes.contains(where: { $0.name == "interrupt" }) {
            for (capExpr, capTy) in zip(fn.effects.capabilities, sym.capabilities) {
                diagnostics.error(
                    .interruptRow,
                    "`@interrupt` handler `\(fn.name)` must have an empty `using` row (found `\(types.format(capTy, symbols: symbols))`); discharge RawMemory/Mmio/Asm with `with` inside the body",
                    at: currentAST.arena[capExpr].span
                )
            }
            if sym.throwsType != nil {
                diagnostics.error(.interruptRow, "`@interrupt` handler `\(fn.name)` cannot declare `throws(...)`", at: fn.span)
            }
            if sym.returnType != types.unitType && sym.returnType != types.errorType {
                diagnostics.error(.interruptRow, "`@interrupt` handler `\(fn.name)` must return `Unit`", at: fn.span)
            }
        }

        genericScope = savedGen
        symbols.updateSymbol(symID) { $0 = .func(sym) }
    }

    private func checkLinkageForbids(attrs: [Attribute], at span: SourceSpan) {
        let linkageAttrNames: Set<String> = ["extern", "section", "symbol", "weak", "visibility", "naked", "panic_handler"]
        if let externSym = symbols.builtinCapabilities["Extern"],
           isCapabilityForbidden(types.intern(.nominal(externSym, []))) {
            for attr in attrs where linkageAttrNames.contains(attr.name) {
                diagnostics.error(
                    .forbiddenCapability,
                    "`@\(attr.name)` is forbidden in this module (`forbid Extern`)",
                    at: attr.span
                )
            }
        }
        if let asmSym = symbols.builtinCapabilities["Asm"],
           isCapabilityForbidden(types.intern(.nominal(asmSym, []))) {
            for attr in attrs where attr.name == "naked" {
                diagnostics.error(
                    .forbiddenCapability,
                    "`@naked` is forbidden in this module (`forbid Asm`)",
                    at: attr.span
                )
            }
        }
    }

    private func isCapabilityForbidden(_ capTy: TypeID) -> Bool {
        (fileForbids[currentFile]?.contains(capTy) ?? false)
            || (moduleForbids[currentModule]?.contains(capTy) ?? false)
    }

    private func hasActiveCapability(_ reqCap: TypeID) -> Bool {
        activeCapabilities.contains(reqCap)
    }

    private func requireBuiltinCapability(_ names: [String], operation: String, at span: SourceSpan) {
        let capTypes = names.compactMap { symbols.builtinCapabilities[$0] }.map { types.intern(.nominal($0, [])) }
        for ct in capTypes where hasActiveCapability(ct) {
            return
        }
        let label = names.joined(separator: " or ")
        diagnostics.error(
            .forbiddenCapability,
            "\(operation) requires capability `\(label)`",
            at: span
        )
    }

    private func nominalSelfType(symID: SymbolID, genericParams: [GenericParamInfo]) -> TypeID {
        let args: [TypeArg] = genericParams.map { gp in
            switch gp.kind {
            case .type: return .type(types.intern(.typeParam(gp.symbol)))
            case .constant: return .const(.param(gp.symbol))
            case .capabilityRow: return .type(types.intern(.typeParam(gp.symbol)))
            }
        }
        return types.intern(.nominal(symID, args))
    }

    // MARK: - Type Expression Resolution

    private func resolveType(_ id: TypeExprID) -> TypeID {
        let node = currentAST.arena[id]
        switch node.kind {
        case .named(let path, let gargs):
            if path.parts.count == 1 && path.parts[0] == "Self" {
                return currentSelfType ?? types.errorType
            }
            if path.parts.count == 1, let prim = PrimitiveKind(rawValue: path.parts[0]) {
                return types.primitive(prim)
            }
            if path.parts.count == 1, let gpSym = genericScope[path.parts[0]] {
                return types.intern(.typeParam(gpSym))
            }
            if path.parts.count == 1, let (protoSym, protoSelf) = protocolAssocScope[path.parts[0]] {
                return types.intern(.assocType(base: protoSelf, protocolSym: protoSym, name: path.parts[0]))
            }
            // Associated type projection `S.Item` on bounded generic type parameter `S: P` (§7.3)
            if path.parts.count == 2, let gpSym = genericScope[path.parts[0]] {
                let assocName = path.parts[1]
                let baseTy = types.intern(.typeParam(gpSym))
                if let bounds = typeParamBounds[gpSym] {
                    for b in bounds {
                        if case .nominal(let protoSym, _) = types[b],
                           case .protocol(let proto) = symbols[protoSym],
                           proto.assocTypes[assocName] != nil {
                            return types.intern(.assocType(base: baseTy, protocolSym: protoSym, name: assocName))
                        }
                    }
                }
                diagnostics.error(.noMember, "type parameter `\(path.parts[0])` has no associated type `\(assocName)`", at: node.span)
                return types.errorType
            }
            guard let symID = resolveTypeSymbol(path: path, span: node.span) else {
                return types.errorType
            }
            if symID == symbols.optionalSym, gargs.count == 1, case .type(let inner) = gargs[0].kind {
                return types.optional(resolveType(inner))
            }
            let resolvedArgs: [TypeArg] = gargs.compactMap { garg in
                switch garg.kind {
                case .type(let t):
                    // If a generic arg is an identifier naming a const generic parameter or const decl,
                    // represent it as `.const(...)` so `Regs[N]` in type position matches `Regs[N]` in expr position.
                    if case .named(let p, let subArgs) = currentAST.arena[t].kind,
                       p.parts.count == 1, subArgs.isEmpty {
                        let name = p.parts[0]
                        if let gpSym = genericScope[name], case .genericConstParam = symbols[gpSym] {
                            return .const(.param(gpSym))
                        }
                        if let sym = symbols[currentModule].members[name], case .const(let c) = symbols[sym], let cv = c.value {
                            return .const(cv)
                        }
                    }
                    return .type(resolveType(t))
                case .expr(let e): return .const(evalConstExpr(e) ?? .unevaluated("expr"))
                case .assocBinding: return nil
                case .row, .errorSet, .assocRow, .assocSet:
                    unimplemented("a row or error-set argument", at: garg.span)
                    return nil
                }
            }
            if !resolvedArgs.isEmpty {
                let expectedParams: [GenericParamInfo]
                switch symbols[symID] {
                case .struct(let s): expectedParams = s.genericParams
                case .enum(let e): expectedParams = e.genericParams
                case .protocol(let p): expectedParams = p.genericParams
                default: expectedParams = []
                }
                if !expectedParams.isEmpty {
                    if resolvedArgs.count != expectedParams.count {
                        diagnostics.error(
                            .typeMismatch,
                            "`\(symbols.name(of: symID))` expects \(expectedParams.count) generic argument(s), found \(resolvedArgs.count)",
                            at: node.span
                        )
                    } else {
                        let subst = rules.buildSubstitution(params: expectedParams, args: resolvedArgs)
                        verifyGenericBounds(params: expectedParams, subst: subst, at: node.span)
                    }
                }
            }
            return types.intern(.nominal(symID, resolvedArgs))

        case .array(let countExpr, let elemExpr):
            let elem = resolveType(elemExpr)
            let count = evalConstExpr(countExpr) ?? .unevaluated("len")
            return types.array(element: elem, count: count)

        case .optional(let inner):
            return types.optional(resolveType(inner))

        case .tuple(let elems):
            if elems.isEmpty { return types.unitType }
            return types.intern(.tuple(elems.map { resolveType($0) }))

        case .errorSet(let members):
            for m in members { _ = resolveType(m) }
            unimplemented("an error set", at: node.span)
            return types.errorType

        case .handlerPointer:
            unimplemented("a handler pointer type", at: node.span)
            return types.errorType

        case .function(let attrs, let isNonEsc, let isLinear, let isFnPointer, let brands, let params, let effects, let ret):
            if isLinear { unimplemented("a `linear` function type", at: node.span) }
            if isFnPointer { unimplemented("an `fn` pointer type", at: node.span) }
            if effects.inoutCapabilities.contains(true) {
                unimplemented("an `inout` capability", at: node.span)
            }
            let savedGen = genericScope
            for b in brands {
                let bSym = symbols.addSymbol(.genericTypeParam(name: b, isBrand: true))
                genericScope[b] = bSym
            }
            let fnParams = params.map { FnParamType(mode: $0.mode, type: resolveType($0.type)) }
            let caps = effects.capabilities.map { resolveType($0) }
            for (capExpr, capTy) in zip(effects.capabilities, caps) {
                if case .nominal(let capSym, _) = types[capTy], case .struct = symbols[capSym] {
                    symbols.markStructCapability(capSym)
                }
                if isCapabilityForbidden(capTy) {
                    diagnostics.error(
                        .forbiddenCapability,
                        "function type cannot request forbidden capability `\(types.format(capTy, symbols: symbols))`",
                        at: currentAST.arena[capExpr].span
                    )
                }
            }
            let th = effects.throwsType.map { resolveType($0) }
            let retTy = resolveType(ret)
            genericScope = savedGen
            return types.intern(.function(
                isSendable: attrs.contains { $0.name == "sendable" },
                isNoPanic: attrs.contains { $0.name == "nopanic" },
                isNonescaping: isNonEsc,
                brands: brands,
                params: fnParams,
                capabilities: caps,
                throwsType: th,
                returnType: retTy
            ))

        case .someBound(let bs):
            return types.intern(.someBound(bs.map { resolveType($0) }))

        case .dynBound(let bs):
            return types.intern(.dynBound(bs.map { resolveType($0) }))

        case .composition(let bs):
            return types.intern(.someBound(bs.map { resolveType($0) }))
        }
    }

    private func resolveTypeSymbol(path: DottedName, span: SourceSpan) -> SymbolID? {
        let sym: SymbolID
        let displayName: String
        if path.parts.count == 1 {
            let name = path.parts[0]
            displayName = name
            if let found = symbols[currentModule].members[name] {
                checkVisibility(of: found, name: name, at: span)
                sym = found
            } else if let found = symbols[symbols.coreModuleID].members[name] {
                sym = found
            } else {
                diagnostics.error(.noMember, "cannot find type `\(name)` in scope", at: span)
                return nil
            }
        } else {
            // Qualified lookup: `model.Grants` or `probe.model.Grants`
            let modKey = path.parts.dropLast().joined(separator: ".")
            let memberName = path.parts.last!
            displayName = path.joined
            guard let modID = fileImports[currentFile]?[modKey] ?? symbols.findModule(fullName: modKey) else {
                diagnostics.error(.noMember, "cannot find module `\(modKey)`", at: span)
                return nil
            }
            guard let found = symbols[modID].members[memberName] else {
                diagnostics.error(.noMember, "module `\(modKey)` has no member `\(memberName)`", at: span)
                return nil
            }
            checkVisibility(of: found, name: memberName, at: span)
            sym = found
        }

        switch symbols[sym] {
        case .struct, .enum, .protocol, .builtinCapability, .genericTypeParam, .capabilityRowParam:
            return sym
        default:
            diagnostics.error(.typeMismatch, "`\(displayName)` is not a type", at: span)
            return nil
        }
    }

    @discardableResult
    private func checkVisibility(of sym: SymbolID, name: String, at span: SourceSpan) -> Bool {
        guard let (vis, declFile, declMod) = symbols.visibilityAndOrigin(of: sym) else {
            return true
        }
        if !rules.isAccessible(
            visibility: vis,
            declFileID: declFile,
            declModuleID: declMod,
            fromFile: currentFile,
            fromModule: currentModule
        ) {
            diagnostics.error(.notVisible, "`\(name)` is \(vis.rawValue) and not visible here", at: span)
            return false
        }
        return true
    }

    // MARK: - Simple Constant Expression Folding (for array sizes & const generic args)

    private func evalConstExpr(_ exprID: ExprID) -> ConstArgValue? {
        switch currentAST.arena[exprID].kind {
        case .intLiteral(let raw):
            return parseIntConstValue(raw)
        case .boolLiteral(let b):
            return .bool(b)
        case .ident(let name):
            if let gpSym = genericScope[name] {
                return .param(gpSym)
            }
            if let sym = symbols[currentModule].members[name], case .const(let c) = symbols[sym] {
                return c.value
            }
            return nil
        case .member(let base, let name):
            if case .typeOf(let tyExpr) = currentAST.arena[base].kind {
                let ty = resolveType(tyExpr)
                switch name {
                case "size":
                    if let l = rules.layout(of: ty) { return .int(Int64(l.size)) }
                case "alignment":
                    if let l = rules.layout(of: ty) { return .int(Int64(l.align)) }
                case "count":
                    if case .array(_, let count) = types[ty], let n = count.asInt { return .int(Int64(n)) }
                default:
                    break
                }
                return nil
            }
            if case .ident(let modName) = currentAST.arena[base].kind,
               let modID = fileImports[currentFile]?[modName],
               let sym = symbols[modID].members[name],
               case .const(let c) = symbols[sym] {
                return c.value
            }
            return nil
        case .unary(.negate, let inner):
            if case .int(let v) = evalConstExpr(inner) {
                return .int(-v)
            }
            return nil
        case .binary(let op, let lhs, let rhs):
            let lv = evalConstExpr(lhs)
            let rv = evalConstExpr(rhs)
            if case .int(let l) = lv, case .int(let r) = rv {
                switch op {
                case .add, .wrapAdd: return .int(l &+ r)
                case .sub, .wrapSub: return .int(l &- r)
                case .mul, .wrapMul: return .int(l &* r)
                case .div where r != 0: return .int(l / r)
                case .rem where r != 0: return .int(l % r)
                case .shl: return .int(l << r)
                case .shr: return .int(l >> r)
                case .bitOr: return .int(l | r)
                case .bitAnd: return .int(l & r)
                case .bitXor: return .int(l ^ r)
                default: return nil
                }
            }
            if let lu = asUInt64(lv), let ru = asUInt64(rv) {
                switch op {
                case .add, .wrapAdd: return .uint(lu &+ ru)
                case .sub, .wrapSub: return .uint(lu &- ru)
                case .mul, .wrapMul: return .uint(lu &* ru)
                case .div where ru != 0: return .uint(lu / ru)
                case .rem where ru != 0: return .uint(lu % ru)
                case .shl: return .uint(lu << ru)
                case .shr: return .uint(lu >> ru)
                case .bitOr: return .uint(lu | ru)
                case .bitAnd: return .uint(lu & ru)
                case .bitXor: return .uint(lu ^ ru)
                default: return nil
                }
            }
            return nil
        default:
            return nil
        }
    }

    private func asUInt64(_ v: ConstArgValue?) -> UInt64? {
        switch v {
        case .uint(let u): return u
        case .int(let i) where i >= 0: return UInt64(i)
        default: return nil
        }
    }

    private func parseIntConstValue(_ raw: String) -> ConstArgValue? {
        let cleaned = raw.replacingOccurrences(of: "_", with: "")
        let u: UInt64?
        if cleaned.hasPrefix("0x") || cleaned.hasPrefix("0X") {
            u = UInt64(cleaned.dropFirst(2), radix: 16)
        } else if cleaned.hasPrefix("0o") || cleaned.hasPrefix("0O") {
            u = UInt64(cleaned.dropFirst(2), radix: 8)
        } else if cleaned.hasPrefix("0b") || cleaned.hasPrefix("0B") {
            u = UInt64(cleaned.dropFirst(2), radix: 2)
        } else {
            u = UInt64(cleaned)
        }
        guard let val = u else { return nil }
        if val <= UInt64(Int64.max) {
            return .int(Int64(val))
        }
        return .uint(val)
    }

    // MARK: - Pass 3: Body Type Checking

    private func checkBodies(in ast: SourceFileAST) {
        currentFile = ast.fileID
        currentModule = fileModules[ast.fileID]!
        currentAST = ast
        pendingBuiltinCalls = [:]
        pendingGenericFunc = [:]
        calleeFuncSymbol = [:]

        for declID in ast.declarations {
            checkDeclBody(declID)
        }
        allCalleeFuncSymbols[ast.fileID] = calleeFuncSymbol
    }

    private func checkDeclBody(_ declID: DeclID) {
        switch currentAST.arena[declID].kind {
        case .typeAlias, .moduleAsm:
            break  // reported in pass 1

        case .function(let fn):
            validateWhenAttributes(fn.attributes)
            guard let symID = declSymbols[currentFile]?[declID] else { return }
            checkFuncBody(fn, symID: symID, ownerType: nil)

        case .struct(let s):
            validateWhenAttributes(s.attributes)
            guard let symID = declSymbols[currentFile]?[declID], case .struct(let sSym) = symbols[symID] else { return }
            let savedGen = pushGenericScope(sSym.genericParams)
            let savedSelf = currentSelfType
            currentSelfType = nominalSelfType(symID: symID, genericParams: sSym.genericParams)
            for m in s.members {
                switch m {
                case .decl(let mDeclID):
                    if case .function(let fn) = currentAST.arena[mDeclID].kind,
                       let mSymID = declSymbols[currentFile]?[mDeclID] {
                        validateWhenAttributes(fn.attributes)
                        checkFuncBody(fn, symID: mSymID, ownerType: symID)
                    }
                case .deinit(_, _, let body, _):
                    checkBlockInFreshScope(body, expected: types.unitType)
                case .field:
                    break
                }
            }
            currentSelfType = savedSelf
            genericScope = savedGen

        case .enum(let e):
            validateWhenAttributes(e.attributes)
            guard let symID = declSymbols[currentFile]?[declID], case .enum(let eSym) = symbols[symID] else { return }
            let savedGen = pushGenericScope(eSym.genericParams)
            let savedSelf = currentSelfType
            currentSelfType = nominalSelfType(symID: symID, genericParams: eSym.genericParams)
            for m in e.members {
                if case .decl(let mDeclID) = m,
                   case .function(let fn) = currentAST.arena[mDeclID].kind,
                   let mSymID = declSymbols[currentFile]?[mDeclID] {
                    validateWhenAttributes(fn.attributes)
                    checkFuncBody(fn, symID: mSymID, ownerType: symID)
                }
            }
            currentSelfType = savedSelf
            genericScope = savedGen

        case .extension(let ext):
            validateWhenAttributes(ext.attributes)
            let savedGen = pushExtensionGenericScope(for: ext.targetType)
            let targetTy = resolveType(ext.targetType)
            let ownerSym: SymbolID?
            if case .nominal(let s, _) = types[targetTy] { ownerSym = s } else { ownerSym = nil }
            let savedSelf = currentSelfType
            currentSelfType = targetTy
            for m in ext.members {
                if case .decl(let mDeclID) = m,
                   case .function(let fn) = currentAST.arena[mDeclID].kind,
                   let mSymID = declSymbols[currentFile]?[mDeclID] {
                    validateWhenAttributes(fn.attributes)
                    checkFuncBody(fn, symID: mSymID, ownerType: ownerSym)
                }
            }
            currentSelfType = savedSelf
            genericScope = savedGen

        case .comptimeBlock(let block):
            let savedComptime = isInComptimeContext
            isInComptimeContext = true
            checkBlockInFreshScope(block, expected: types.unitType)
            isInComptimeContext = savedComptime

        case .const(let c):
            validateWhenAttributes(c.attributes)
            let savedComptime = isInComptimeContext
            isInComptimeContext = true
            let expected = c.type.map { resolveType($0) }
            let valTy = expected ?? types.defaultLiteralType(checkExpr(c.value, expected: expected))
            if expected != nil {
                _ = checkExpr(c.value, expected: expected)
            }
            isInComptimeContext = savedComptime
            if let capName = rules.firstHeldStructCapability(in: valTy) {
                diagnostics.error(
                    .forbiddenCapability,
                    "`const` `\(c.name)` cannot hold struct capability `\(capName)` (§8.3)",
                    at: c.span
                )
            }

        case .static(let st):
            validateWhenAttributes(st.attributes)
            checkLinkageForbids(attrs: st.attributes, at: st.span)
            let expected = resolveType(st.type)
            let isNoInit = st.attributes.contains { $0.name == "noinit" }
            if isNoInit && !rules.isTrivial(expected) {
                diagnostics.error(
                    .typeMismatch,
                    "`@noinit static` `\(st.name)` must have a `Trivial` type, found `\(types.format(expected, symbols: symbols))`",
                    at: st.span
                )
            }
            if !rules.isSendable(expected) {
                diagnostics.error(
                    .typeMismatch,
                    "`static` `\(st.name)` must have a `Sendable` type, found `\(types.format(expected, symbols: symbols))`",
                    at: st.span
                )
            }
            if let capName = rules.firstHeldStructCapability(in: expected) {
                diagnostics.error(
                    .forbiddenCapability,
                    "`static` `\(st.name)` cannot hold struct capability `\(capName)` at any depth (§8.3)",
                    at: st.span
                )
            }
            if let val = st.value {
                let got = checkExpr(val, expected: expected)
                checkAssignable(from: got, to: expected, at: currentAST.arena[val].span)
            }

        case .protocol(let p):
            validateWhenAttributes(p.attributes)
            guard let symID = declSymbols[currentFile]?[declID], case .protocol(let pSym) = symbols[symID] else { return }
            let savedGen = pushGenericScope(pSym.genericParams)
            let savedSelf = currentSelfType
            currentSelfType = nominalSelfType(symID: symID, genericParams: pSym.genericParams)
            for m in p.members {
                switch m {
                case .decl(let mDeclID):
                    if case .function(let fn) = currentAST.arena[mDeclID].kind,
                       fn.body != nil,
                       let mSymID = declSymbols[currentFile]?[mDeclID] {
                        let savedRefl = isInReflectiveDefault
                        isInReflectiveDefault = fn.isComptime
                        checkFuncBody(fn, symID: mSymID, ownerType: symID)
                        isInReflectiveDefault = savedRefl
                    }
                case .assocRow, .assocSet:
                    break
                case .comptimeRequirement(let block, _):
                    let savedComptime = isInComptimeContext
                    isInComptimeContext = true
                    checkBlockInFreshScope(block, expected: types.unitType)
                    isInComptimeContext = savedComptime
                case .assocType:
                    break
                }
            }
            currentSelfType = savedSelf
            genericScope = savedGen

        case .derive:
            break
        }
    }

    private func checkFuncBody(_ fn: FuncDecl, symID: SymbolID, ownerType: SymbolID?) {
        guard let body = fn.body, case .func(let fSym) = symbols[symID] else { return }
        let savedGen = pushGenericScope(fSym.genericParams)
        let savedRet = currentReturnType
        let savedThrows = currentThrowsType
        let savedStatic = isInStaticMethod
        let savedInterrupt = isInInterruptHandler
        let savedRecvMode = currentReceiverMode
        let savedLoops = loopStack
        let savedCaps = activeCapabilities
        let savedComptime = isInComptimeContext
        if fn.isComptime && !fSym.capabilities.isEmpty {
            diagnostics.error(
                .forbiddenCapability,
                "`comptime func` `\(fn.name)` must have an empty capability row (§10)",
                at: fn.span
            )
        }
        currentReturnType = fSym.returnType
        currentThrowsType = fSym.throwsType
        isInStaticMethod = fn.isStatic
        isInInterruptHandler = fn.attributes.contains { $0.name == "interrupt" }
        isInComptimeContext = fn.isComptime || savedComptime
        currentReceiverMode = fn.receiverMode
        loopStack = []
        activeCapabilities = Set(fSym.capabilities)

        pushScope()
        for p in fSym.params {
            bindLocal(p.name, type: p.type, isMutable: p.mode == .inout)
        }
        let bodyTy = checkBlock(body, expected: fSym.returnType)
        if fSym.returnType != types.unitType && bodyTy != types.neverType && bodyTy != types.errorType {
            checkAssignable(from: bodyTy, to: fSym.returnType, at: body.span)
        }
        popScope()

        currentReturnType = savedRet
        currentThrowsType = savedThrows
        isInStaticMethod = savedStatic
        isInInterruptHandler = savedInterrupt
        currentReceiverMode = savedRecvMode
        loopStack = savedLoops
        activeCapabilities = savedCaps
        isInComptimeContext = savedComptime
        genericScope = savedGen
    }

    private func checkBlockInFreshScope(_ block: Block, expected: TypeID?) {
        pushScope()
        _ = checkBlock(block, expected: expected)
        popScope()
    }

    @discardableResult
    private func checkBlock(_ block: Block, expected: TypeID?) -> TypeID {
        pushScope()
        var lastTy = types.unitType
        for (idx, stmtID) in block.statements.enumerated() {
            let isLast = (idx == block.statements.count - 1)
            lastTy = checkStmt(stmtID, expectedExprType: isLast ? expected : nil)
        }
        popScope()
        return lastTy
    }

    // MARK: - Statements

    private func checkStmt(_ stmtID: StmtID, expectedExprType: TypeID?) -> TypeID {
        let node = currentAST.arena[stmtID]
        switch node.kind {
        case .binding(let isMut, let pat, let tyExpr, let valExpr):
            let annotated = tyExpr.map { resolveType($0) }
            let rawValTy = checkExpr(valExpr, expected: annotated)
            let finalTy = annotated ?? types.defaultLiteralType(rawValTy)
            if let annotated {
                checkAssignable(from: rawValTy, to: annotated, at: currentAST.arena[valExpr].span)
                checkFunctionValueViewBounds(exprID: valExpr, targetType: annotated, at: currentAST.arena[valExpr].span)
            }
            bindPattern(pat, type: finalTy, isMutable: isMut)
            return types.unitType

        case .discard(let expr):
            _ = checkExpr(expr, expected: nil)
            return types.unitType

        case .assign(let target, let op, let value):
            let targetTy = checkExpr(target, expected: nil)
            checkMutableLValue(target, at: currentAST.arena[target].span)
            let valTy = checkExpr(value, expected: targetTy)
            if op != .assign && targetTy != types.errorType {
                switch op {
                case .addAssign, .subAssign, .mulAssign, .divAssign, .remAssign:
                    if !types.isNumeric(targetTy) {
                        diagnostics.error(.typeMismatch, "compound assignment `\(op.rawValue)` requires numeric type, found `\(types.format(targetTy, symbols: symbols))`", at: node.span)
                    }
                case .bitAndAssign, .bitOrAssign, .bitXorAssign, .shlAssign, .shrAssign:
                    if !types.isInteger(targetTy) {
                        diagnostics.error(.typeMismatch, "bitwise assignment `\(op.rawValue)` requires integer type, found `\(types.format(targetTy, symbols: symbols))`", at: node.span)
                    }
                case .assign:
                    break
                }
            }
            checkAssignable(from: valTy, to: targetTy, at: currentAST.arena[value].span)
            // Brand escape check (§7.4): cannot write a branded value to a place declared outside the closure.
            if !activeSkolems.isEmpty && typeContainsAnySymbol(valTy, in: activeSkolems),
               let outerDepth = scopeDepthAtClosure.last,
               let rootName = rootIdentName(of: target),
               let declDepth = localScopeDepth(of: rootName),
               declDepth < outerDepth {
                diagnostics.error(
                    .typeMismatch,
                    "branded value cannot be assigned to `\(rootName)` declared outside its rank-2 closure scope",
                    at: node.span
                )
            }
            return types.unitType

        case .expr(let expr):
            return checkExpr(expr, expected: expectedExprType)

        case .return(let expr):
            if let expr {
                let got = checkExpr(expr, expected: currentReturnType)
                checkAssignable(from: got, to: currentReturnType, at: currentAST.arena[expr].span)
            } else if currentReturnType != types.unitType && currentReturnType != types.errorType {
                diagnostics.error(
                    .typeMismatch,
                    "missing return value of type `\(types.format(currentReturnType, symbols: symbols))`",
                    at: node.span
                )
            }
            return types.neverType

        case .break(let label):
            if loopStack.isEmpty {
                diagnostics.error(.typeMismatch, "`break` is only valid inside a loop", at: node.span)
            } else if let lbl = label, !loopStack.contains(lbl) {
                diagnostics.error(.noMember, "cannot find loop label `\(lbl)`", at: node.span)
            }
            return types.neverType

        case .continue(let label):
            if loopStack.isEmpty {
                diagnostics.error(.typeMismatch, "`continue` is only valid inside a loop", at: node.span)
            } else if let lbl = label, !loopStack.contains(lbl) {
                diagnostics.error(.noMember, "cannot find loop label `\(lbl)`", at: node.span)
            }
            return types.neverType

        case .for(let label, let pat, _, let iterExpr, let body):
            let iterTy = checkExpr(iterExpr, expected: nil)
            let elemTy: TypeID
            switch types[iterTy] {
            case .array(let e, _): elemTy = e
            case .nominal(let sym, let args) where (sym == symbols.spanSym || sym == symbols.mutSpanSym),
                 .nominal(let sym, let args) where sym == symbols.optionalSym:
                if case .type(let t) = args.first { elemTy = t } else { elemTy = types.errorType }
            default:
                elemTy = types.intType
            }
            pushScope()
            loopStack.append(label)
            bindPattern(pat, type: elemTy, isMutable: false)
            _ = checkBlock(body, expected: types.unitType)
            _ = loopStack.popLast()
            popScope()
            return types.unitType

        case .while(let label, let cond, let body):
            pushScope()
            loopStack.append(label)
            switch cond {
            case .expr(let e):
                let cTy = checkExpr(e, expected: types.boolType)
                checkAssignable(from: cTy, to: types.boolType, at: currentAST.arena[e].span)
            case .let(let pat, _, let scrut):
                let sTy = checkExpr(scrut, expected: nil)
                let unwrapped = unwrapOptionalOrKeep(sTy)
                bindPattern(pat, type: unwrapped, isMutable: false)
            }
            _ = checkBlock(body, expected: types.unitType)
            _ = loopStack.popLast()
            popScope()
            return types.unitType

        case .defer(let body):
            unimplemented("`defer`", at: node.span)
            _ = checkBlock(body, expected: types.unitType)
            return types.unitType

        case .declare(let isMutable, let name, let typeExpr):
            unimplemented("a binding without a value", at: node.span)
            bindLocal(name, type: resolveType(typeExpr), isMutable: isMutable)
            return types.unitType

        case .with(let bindings, let body, let safetyComment):
            let savedCaps = activeCapabilities
            let unsafeMarkers: Set<SymbolID> = Set(["RawMemory", "Mmio", "Asm", "Extern"].compactMap { symbols.builtinCapabilities[$0] })
            let irqAllowedMarkers: Set<SymbolID> = Set(["RawMemory", "Mmio", "Asm"].compactMap { symbols.builtinCapabilities[$0] })
            var dischargesUnsafeMarker = false
            for b in bindings {
                let capTy = resolveType(b.capability)
                if isCapabilityForbidden(capTy) {
                    diagnostics.error(
                        .forbiddenCapability,
                        "capability `\(types.format(capTy, symbols: symbols))` is forbidden in this module",
                        at: b.span
                    )
                }
                if isInInterruptHandler {
                    var allowed = false
                    if b.value == nil, case .nominal(let capSym, _) = types[capTy], irqAllowedMarkers.contains(capSym) {
                        allowed = true
                    }
                    if !allowed {
                        diagnostics.error(
                            .interruptRow,
                            "`@interrupt` handler body may only discharge RawMemory, Mmio, or Asm (cannot bind `\(types.format(capTy, symbols: symbols))`)",
                            at: b.span
                        )
                    }
                }
                if b.value == nil, case .nominal(let capSym, _) = types[capTy], unsafeMarkers.contains(capSym) {
                    dischargesUnsafeMarker = true
                }
                if let val = b.value {
                    let vTy = checkExpr(val, expected: capTy)
                    checkAssignable(from: vTy, to: capTy, at: currentAST.arena[val].span)
                }
                activeCapabilities.insert(capTy)
            }
            if dischargesUnsafeMarker && safetyComment == nil {
                diagnostics.error(
                    .forbiddenCapability,
                    "discharging unsafe capability via `with` requires a leading `// Safety:` comment",
                    at: node.span
                )
            }
            let res = checkBlock(body, expected: expectedExprType)
            activeCapabilities = savedCaps
            return res

        case .asm(let args, _):
            requireBuiltinCapability(["Asm"], operation: "inline `asm`", at: node.span)
            for arg in args {
                switch arg.kind {
                case .input(let ops), .output(let ops), .inout(let ops):
                    for op in ops { _ = checkExpr(op.expr, expected: nil) }
                case .lateOutput(let ops), .constant(let ops), .symbol(let ops):
                    unimplemented("`lateout`, `const` and `sym` `asm` operands", at: arg.span)
                    for op in ops { _ = checkExpr(op.expr, expected: nil) }
                case .volatile, .clobbers, .options:
                    break
                }
            }
            return types.unitType
        }
    }

    // MARK: - Bidirectional Expressions

    @discardableResult
    private func checkExpr(_ exprID: ExprID, expected: TypeID?) -> TypeID {
        let ty = checkExprInner(exprID, expected: expected)
        exprTypes[currentFile]?[exprID] = ty
        return ty
    }

    private func checkExprInner(_ exprID: ExprID, expected: TypeID?) -> TypeID {
        let node = currentAST.arena[exprID]
        switch node.kind {
        case .intLiteral:
            if let exp = expected {
                let target = unwrapOptionalIfNeeded(exp)
                if case .primitive(let p) = types[target], p.isInteger {
                    return target
                }
            }
            return types.intLiteralType

        case .floatLiteral:
            if let exp = expected {
                let target = unwrapOptionalIfNeeded(exp)
                if case .primitive(let p) = types[target], p.isFloat {
                    return target
                }
            }
            return types.floatLiteralType

        case .stringLiteral:
            if expected == types.strType { return types.strType }
            return types.strConstType

        case .byteStringLiteral(let raw):
            let byteCount = decodedByteStringLength(raw)
            return types.array(element: types.uint8Type, count: .int(Int64(byteCount)))

        case .byteCharLiteral:
            return types.uint8Type

        case .boolLiteral:
            return types.boolType

        case .nilLiteral:
            if let exp = expected, case .optional = types[exp] {
                return exp
            }
            return types.optional(types.errorType)

        case .unitLiteral:
            return types.unitType

        case .selfLower:
            if isInStaticMethod {
                diagnostics.error(.typeMismatch, "cannot use `self` inside a `static` method", at: node.span)
                return types.errorType
            }
            return currentSelfType ?? types.errorType

        case .selfUpper:
            return currentSelfType.map { types.metatype($0) } ?? types.errorType

        case .ident(let name):
            return resolveIdentExpr(name, exprID: exprID, at: node.span)

        case .implicitMember(let name):
            return resolveImplicitMember(name, expected: expected, at: node.span)

        case .member(let baseExpr, let name):
            return checkMemberAccess(exprID: exprID, baseExpr: baseExpr, name: name, isOptionalChain: false, at: node.span)

        case .optionalMember(let baseExpr, let name):
            return checkMemberAccess(exprID: exprID, baseExpr: baseExpr, name: name, isOptionalChain: true, at: node.span)

        case .bracketApply(let baseExpr, let args):
            return checkBracketApply(exprID: exprID, baseExpr: baseExpr, args: args, at: node.span)

        case .call(let calleeExpr, let args):
            return checkCall(calleeExpr: calleeExpr, args: args, expected: expected, at: node.span)

        case .forceUnwrap(let inner):
            let innerTy = checkExpr(inner, expected: nil)
            if case .optional(let wrapped) = types[innerTy] {
                return wrapped
            }
            if innerTy != types.errorType {
                diagnostics.error(.typeMismatch, "cannot force-unwrap non-optional type `\(types.format(innerTy, symbols: symbols))`", at: node.span)
            }
            return types.errorType

        case .unary(let op, let operand):
            switch op {
            case .logicalNot:
                let opTy = checkExpr(operand, expected: types.boolType)
                checkAssignable(from: opTy, to: types.boolType, at: currentAST.arena[operand].span)
                return types.boolType
            case .negate, .bitNot:
                return checkExpr(operand, expected: expected)
            }

        case .binary(let op, let lhs, let rhs):
            return checkBinaryExpr(op: op, lhs: lhs, rhs: rhs, expected: expected, at: node.span)

        case .bitCast(let inner, let targetTypeExpr):
            let targetTy = resolveType(targetTypeExpr)
            let rawSrc = checkExpr(inner, expected: nil)
            let srcTy = types.defaultLiteralType(rawSrc)
            rules.checkBitCast(
                source: srcTy,
                target: targetTy,
                fromFile: currentFile,
                fromModule: currentModule,
                at: node.span,
                diagnostics: diagnostics
            )
            return targetTy

        case .if(let cond, let thenBlock, let elseBranch):
            pushScope()
            switch cond {
            case .expr(let c):
                let cTy = checkExpr(c, expected: types.boolType)
                checkAssignable(from: cTy, to: types.boolType, at: currentAST.arena[c].span)
            case .let(let pat, _, let scrut):
                let sTy = checkExpr(scrut, expected: nil)
                let unwrapped = unwrapOptionalOrKeep(sTy)
                bindPattern(pat, type: unwrapped, isMutable: false)
            }
            let thenTy = checkBlock(thenBlock, expected: expected)
            popScope()
            if let eb = elseBranch {
                if let exp = expected, thenTy != types.neverType {
                    checkAssignable(from: thenTy, to: exp, at: thenBlock.span)
                }
                let elseTy: TypeID
                switch eb {
                case .block(let b): elseTy = checkBlock(b, expected: expected ?? thenTy)
                case .expr(let e): elseTy = checkExpr(e, expected: expected ?? thenTy)
                }
                if thenTy == types.neverType { return elseTy }
                if elseTy == types.neverType { return thenTy }
                checkAssignable(from: elseTy, to: expected ?? thenTy, at: node.span)
                return expected ?? types.defaultLiteralType(thenTy)
            }
            return types.unitType

        case .match(_, let scrut, let arms):
            let scrutTy = types.defaultLiteralType(checkExpr(scrut, expected: nil))
            var resultTy = expected
            for arm in arms {
                pushScope()
                for pat in arm.patterns {
                    bindPattern(pat, type: scrutTy, isMutable: false)
                }
                if let g = arm.guardExpr {
                    let gTy = checkExpr(g, expected: types.boolType)
                    checkAssignable(from: gTy, to: types.boolType, at: currentAST.arena[g].span)
                }
                let armTy: TypeID
                switch arm.body {
                case .stmt(let s): armTy = checkStmt(s, expectedExprType: resultTy)
                case .block(let b): armTy = checkBlock(b, expected: resultTy)
                }
                popScope()
                if resultTy == nil && armTy != types.neverType && armTy != types.errorType {
                    resultTy = types.defaultLiteralType(armTy)
                } else if let rt = resultTy, armTy != types.neverType {
                    checkAssignable(from: armTy, to: rt, at: arm.span)
                }
            }
            checkMatchExhaustiveness(scrutineeType: scrutTy, arms: arms, at: node.span)
            return resultTy ?? types.unitType

        case .statement(let stmt):
            unimplemented("`with` or `asm` used as a value", at: node.span)
            _ = checkStmt(stmt, expectedExprType: nil)
            return types.errorType

        case .closure(let closureBrands, let params, let body):
            if currentAST.arena.closureHeads[exprID] != nil {
                unimplemented("a parameter type or captured row in a closure head", at: node.span)
            }
            var expectedParamTypes: [TypeID] = []
            var expectedRet: TypeID? = nil
            var isExpectedSendable = false
            var freshSkolems: [SymbolID] = []

            if let exp = expected,
               case .function(let expSendable, _, _, let expBrands, let fnParams, _, _, let ret) = types[exp] {
                isExpectedSendable = expSendable
                let brandNames = !closureBrands.isEmpty ? closureBrands : expBrands
                if !expBrands.isEmpty {
                    // Create fresh, unique skolem SymbolIDs for this rank-2 closure invocation (§7.4).
                    let oldBrandSyms = collectBrandSymbols(in: fnParams.map(\.type) + [ret])
                    var brandSubst: [SymbolID: TypeArg] = [:]
                    for (idx, expName) in expBrands.enumerated() {
                        let localName = idx < brandNames.count ? brandNames[idx] : expName
                        let skolem = symbols.addSymbol(.genericTypeParam(name: localName, isBrand: true))
                        freshSkolems.append(skolem)
                        for oldSym in oldBrandSyms where symbols.name(of: oldSym) == expName {
                            brandSubst[oldSym] = .type(types.intern(.typeParam(skolem)))
                        }
                    }
                    expectedParamTypes = fnParams.map { rules.substitute($0.type, with: brandSubst) }
                    expectedRet = rules.substitute(ret, with: brandSubst)
                } else {
                    expectedParamTypes = fnParams.map { $0.type }
                    expectedRet = ret
                }
            }

            let savedSkolems = activeSkolems
            activeSkolems.formUnion(freshSkolems)
            captureStack.append([:])
            mutatedCaptureStack.append([:])
            scopeDepthAtClosure.append(scopes.count)
            pushScope()
            var paramFnTypes: [FnParamType] = []
            for (i, pName) in params.enumerated() {
                let pTy = i < expectedParamTypes.count ? expectedParamTypes[i] : types.errorType
                bindLocal(pName, type: pTy, isMutable: false)
                paramFnTypes.append(FnParamType(mode: .read, type: pTy))
            }
            let bodyTy = checkBlock(body, expected: expectedRet)
            popScope()
            _ = scopeDepthAtClosure.popLast()
            let captures = captureStack.popLast() ?? [:]
            let mutatedCaptures = mutatedCaptureStack.popLast() ?? [:]
            activeSkolems = savedSkolems

            // Check brand escape: closure result type cannot mention its own skolem brands (§7.4).
            if !freshSkolems.isEmpty {
                let skolemSet = Set(freshSkolems)
                if typeContainsAnySymbol(bodyTy, in: skolemSet) {
                    diagnostics.error(
                        .typeMismatch,
                        "branded value cannot escape its rank-2 closure scope",
                        at: body.span
                    )
                }
            }

            // Check `@sendable` closure captures (§7.3, §7.4).
            if isExpectedSendable {
                for (capName, capInfo) in captures {
                    if !rules.isSendable(capInfo.type) {
                        diagnostics.error(
                            .typeMismatch,
                            "`@sendable` closure cannot capture non-`Sendable` value `\(capName)` of type `\(types.format(capInfo.type, symbols: symbols))`",
                            at: capInfo.span
                        )
                    }
                }
                for (capName, mutSpan) in mutatedCaptures {
                    diagnostics.error(
                        .typeMismatch,
                        "`@sendable` closure cannot mutate captured variable `\(capName)` (§7.3)",
                        at: mutSpan
                    )
                }
            }

            let retTy = expectedRet ?? types.defaultLiteralType(bodyTy)
            if let exp = expected, case .function = types[exp] {
                return exp
            }
            return types.intern(.function(
                isSendable: isExpectedSendable,
                isNoPanic: false,
                isNonescaping: false,
                brands: closureBrands,
                params: paramFnTypes,
                capabilities: [],
                throwsType: nil,
                returnType: retTy
            ))

        case .comptimeBlock(let b):
            let savedComptime = isInComptimeContext
            isInComptimeContext = true
            let ty = checkBlock(b, expected: expected)
            isInComptimeContext = savedComptime
            return ty

        case .comptimeExpr(let e):
            let savedComptime = isInComptimeContext
            isInComptimeContext = true
            let ty = checkExpr(e, expected: expected)
            isInComptimeContext = savedComptime
            return ty

        case .try(let kind, let operand):
            let savedTry = inTryContext
            let savedLastThrows = lastCallThrowsType
            inTryContext = true
            lastCallThrowsType = nil
            let opTy = checkExpr(operand, expected: kind == .optional ? unwrapOptionalIfNeeded(expected ?? types.errorType) : expected)
            let thrown = lastCallThrowsType
            inTryContext = savedTry
            lastCallThrowsType = savedLastThrows
            switch kind {
            case .propagate:
                if let thrown {
                    if inDoBlock {
                        caughtErrorTypes.append(thrown)
                    } else if let enclosingThrows = currentThrowsType {
                        checkAssignable(from: thrown, to: enclosingThrows, at: node.span)
                    } else {
                        diagnostics.error(
                            .typeMismatch,
                            "`try` propagates error `\(types.format(thrown, symbols: symbols))` in a function that does not declare `throws(...)`",
                            at: node.span
                        )
                    }
                }
                return opTy
            case .optional:
                return types.optional(types.defaultLiteralType(opTy))
            case .force:
                return opTy
            }

        case .do(let body, let catches):
            let savedInDo = inDoBlock
            let savedCaught = caughtErrorTypes
            inDoBlock = true
            caughtErrorTypes = []
            let bodyTy = checkBlock(body, expected: expected)
            let errTy = caughtErrorTypes.first ?? types.errorType
            for otherErr in caughtErrorTypes.dropFirst() where otherErr != errTy && otherErr != types.errorType {
                diagnostics.error(
                    .typeMismatch,
                    "all `try` expressions in one `do` block must have the same error type (found `\(types.format(otherErr, symbols: symbols))`, expected `\(types.format(errTy, symbols: symbols))`)",
                    at: node.span
                )
            }
            inDoBlock = savedInDo
            caughtErrorTypes = savedCaught
            for c in catches {
                pushScope()
                if let pat = c.pattern {
                    bindPattern(pat, type: errTy, isMutable: false)
                }
                let catchTy = checkBlock(c.body, expected: expected ?? (bodyTy == types.neverType ? nil : bodyTy))
                if let targetTy = expected ?? (bodyTy == types.neverType ? nil : bodyTy),
                   catchTy != types.neverType && targetTy != types.unitType {
                    checkAssignable(from: catchTy, to: targetTy, at: c.span)
                }
                popScope()
            }
            return bodyTy

        case .copy(let inner):
            return checkExpr(inner, expected: expected)

        case .throw(let inner):
            if let thTy = currentThrowsType {
                let got = checkExpr(inner, expected: thTy)
                checkAssignable(from: got, to: thTy, at: currentAST.arena[inner].span)
            } else if inDoBlock {
                let got = types.defaultLiteralType(checkExpr(inner, expected: nil))
                caughtErrorTypes.append(got)
            } else {
                _ = checkExpr(inner, expected: nil)
                diagnostics.error(.typeMismatch, "`throw` used in a function that does not declare `throws(...)`", at: node.span)
            }
            return types.neverType

        case .typeOf(let tyExpr):
            _ = resolveType(tyExpr)
            return types.intern(.nominal(symbols.typeSym, []))

        case .addr(let path, let indexExpr):
            return checkAddrExpr(path: path, indexExpr: indexExpr, at: node.span)

        case .arrayLiteral(let elems):
            var elemExpected: TypeID? = nil
            if let exp = expected, case .array(let e, _) = types[exp] {
                elemExpected = e
            }
            var inferredElem = elemExpected
            for elem in elems {
                let t = checkExpr(elem, expected: inferredElem)
                if inferredElem == nil {
                    inferredElem = types.defaultLiteralType(t)
                } else {
                    checkAssignable(from: t, to: inferredElem!, at: currentAST.arena[elem].span)
                }
            }
            return types.array(element: inferredElem ?? types.errorType, count: .int(Int64(elems.count)))

        case .arrayRepeat(let valExpr, let countExpr):
            var elemExpected: TypeID? = nil
            if let exp = expected, case .array(let e, _) = types[exp] {
                elemExpected = e
            }
            let vTy = types.defaultLiteralType(checkExpr(valExpr, expected: elemExpected))
            _ = checkExpr(countExpr, expected: types.intType)
            let count = evalConstExpr(countExpr) ?? .unevaluated("repeat")
            return types.array(element: vTy, count: count)

        case .tuple(let elems):
            var expElems: [TypeID] = []
            if let exp = expected, case .tuple(let es) = types[exp] {
                expElems = es
            }
            let tys = elems.enumerated().map { (i, e) -> TypeID in
                let exp = i < expElems.count ? expElems[i] : nil
                return types.defaultLiteralType(checkExpr(e, expected: exp))
            }
            return types.intern(.tuple(tys))
        }
    }

    private func resolveIdentExpr(_ name: String, exprID: ExprID, at span: SourceSpan) -> TypeID {
        if let local = lookupLocal(name, at: span) {
            return local.type
        }
        if let gpSym = genericScope[name] {
            switch symbols[gpSym] {
            case .genericConstParam(_, let ty): return ty
            case .genericTypeParam: return types.metatype(types.intern(.typeParam(gpSym)))
            default: break
            }
        }
        if let sym = symbols[currentModule].members[name] {
            checkVisibility(of: sym, name: name, at: span)
            if case .func(let f) = symbols[sym], f.attributes.contains(where: { $0.name == "interrupt" }) {
                diagnostics.error(
                    .interruptRow,
                    "`@interrupt` function `\(f.name)` cannot be called or used as a value; only `addr(\(f.name))` may name it (§12.3)",
                    at: span
                )
            }
            return valueTypeOfSymbol(sym, exprID: exprID)
        }
        if let modID = fileImports[currentFile]?[name] {
            return types.intern(.module(modID))
        }
        if let prim = PrimitiveKind(rawValue: name) {
            return types.metatype(types.primitive(prim))
        }
        if let sym = symbols[symbols.coreModuleID].members[name] {
            return valueTypeOfSymbol(sym, exprID: exprID)
        }
        diagnostics.error(.noMember, "cannot find `\(name)` in scope", at: span)
        return types.errorType
    }

    private func valueTypeOfSymbol(_ sym: SymbolID, exprID: ExprID) -> TypeID {
        switch symbols[sym] {
        case .protocol:
            let protoTy = types.intern(.nominal(sym, []))
            if activeCapabilities.contains(protoTy) {
                return types.intern(.dynBound([protoTy]))
            }
            return types.metatype(protoTy)
        case .struct, .enum:
            return types.metatype(types.intern(.nominal(sym, [])))
        case .func(let f):
            calleeFuncSymbol[exprID] = sym
            if sym == symbols.volatileLoadSym {
                pendingBuiltinCalls[exprID] = .volatileLoad(explicitType: nil)
            } else if sym == symbols.volatileStoreSym {
                pendingBuiltinCalls[exprID] = .volatileStore(explicitType: nil)
            } else if !f.genericParams.isEmpty {
                pendingGenericFunc[exprID] = (sym, [])
            }
            return funcType(of: f, subst: [:])
        case .const(let c):
            return c.type
        case .staticVar(let s):
            return s.type
        default:
            return types.errorType
        }
    }

    private func resolveImplicitMember(_ name: String, expected: TypeID?, at span: SourceSpan) -> TypeID {
        guard let exp = expected else {
            diagnostics.error(.typeMismatch, "cannot infer enum type for `.\(name)` without context", at: span)
            return types.errorType
        }
        let target = unwrapOptionalIfNeeded(exp)
        if case .nominal(let sym, _) = types[target], case .enum(let e) = symbols[sym] {
            if e.cases.contains(where: { $0.name == name }) {
                return target
            }
            diagnostics.error(.noMember, "enum `\(e.name)` has no case `.\(name)`", at: span)
            return types.errorType
        }
        return target
    }

    private func checkMemberAccess(
        exprID: ExprID,
        baseExpr: ExprID,
        name: String,
        isOptionalChain: Bool,
        at span: SourceSpan
    ) -> TypeID {
        let rawBase = checkExpr(baseExpr, expected: nil)
        if rawBase == types.errorType { return types.errorType }

        let baseTy: TypeID
        if isOptionalChain {
            if case .optional(let inner) = types[rawBase] {
                baseTy = inner
            } else {
                diagnostics.error(.typeMismatch, "optional chaining `?.` requires an Optional receiver", at: span)
                return types.errorType
            }
        } else {
            baseTy = rawBase
        }

        let memberTy = lookupMember(on: baseTy, name: name, exprID: exprID, at: span)
        return isOptionalChain ? types.optional(memberTy) : memberTy
    }

    private func lookupMember(on baseTy: TypeID, name: String, exprID: ExprID, at span: SourceSpan) -> TypeID {
        switch types[baseTy] {
        case .module(let modID):
            let mod = symbols[modID]
            guard let sym = mod.members[name] else {
                diagnostics.error(.noMember, "module `\(mod.fullName)` has no member `\(name)`", at: span)
                return types.errorType
            }
            checkVisibility(of: sym, name: name, at: span)
            return valueTypeOfSymbol(sym, exprID: exprID)

        case .metatype(let inner):
            return lookupStaticMember(on: inner, name: name, exprID: exprID, at: span)

        case .primitive(let p):
            if p.isNumeric {
                if name == "to" || name == "toWrapping" {
                    pendingBuiltinCalls[exprID] = .numericConvert(targetType: nil)
                    return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [], capabilities: [], throwsType: nil, returnType: types.errorType))
                }
            }
            if p.isInteger {
                if name == "addingChecked" || name == "subtractingChecked" || name == "multiplyingChecked" {
                    return types.intern(.function(
                        isSendable: false, isNoPanic: false, isNonescaping: false, brands: [],
                        params: [FnParamType(mode: .read, type: baseTy)],
                        capabilities: [], throwsType: nil,
                        returnType: types.intern(.tuple([baseTy, types.boolType]))
                    ))
                }
                if name == "shiftedWrapping" {
                    return types.intern(.function(
                        isSendable: false, isNoPanic: false, isNonescaping: false, brands: [],
                        params: [FnParamType(mode: .read, type: types.intType)],
                        capabilities: [], throwsType: nil,
                        returnType: baseTy
                    ))
                }
            }
            if p == .strConst && name == "str" {
                return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [], capabilities: [], throwsType: nil, returnType: types.strType))
            }
            if p == .str && name == "baseAddress" {
                return types.uintType
            }
            if let mSym = symbols.primitiveMethods[p]?[name], case .func(let f) = symbols[mSym] {
                checkVisibility(of: mSym, name: name, at: span)
                calleeFuncSymbol[exprID] = mSym
                return funcType(of: f, subst: [:])
            }
            diagnostics.error(.noMember, "type `\(p.rawValue)` has no member `\(name)`", at: span)
            return types.errorType

        case .array(let elem, _):
            switch name {
            case "count": return types.intType
            case "span":
                return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [], capabilities: [], throwsType: nil, returnType: types.intern(.nominal(symbols.spanSym, [.type(elem)]))))
            case "mutSpan":
                return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [], capabilities: [], throwsType: nil, returnType: types.intern(.nominal(symbols.mutSpanSym, [.type(elem)]))))
            default:
                diagnostics.error(.noMember, "array type has no member `\(name)`", at: span)
                return types.errorType
            }

        case .optional(let inner):
            switch name {
            case "take":
                return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [], capabilities: [], throwsType: nil, returnType: types.optional(inner)))
            case "put":
                return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [FnParamType(mode: .sink, type: inner)], capabilities: [], throwsType: nil, returnType: types.unitType))
            case "replace":
                return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [FnParamType(mode: .sink, type: inner)], capabilities: [], throwsType: nil, returnType: types.optional(inner)))
            case "isNil":
                return types.boolType
            default:
                diagnostics.error(.noMember, "optional type has no member `\(name)`", at: span)
                return types.errorType
            }

        case .nominal(let sym, let args):
            // Built-in reflection & memory types
            if sym == symbols.typeSym {
                switch name {
                case "kind": return types.intern(.nominal(symbols.typeKindSym, []))
                case "name": return types.strConstType
                case "element": return types.intern(.nominal(symbols.typeSym, []))
                case "fields": return types.intern(.nominal(symbols.spanSym, [.type(types.intern(.nominal(symbols.fieldSym, [])))]))
                case "cases": return types.intern(.nominal(symbols.spanSym, [.type(types.intern(.nominal(symbols.caseSym, [])))]))
                case "count", "size", "alignment": return types.intType
                default: break
                }
            }
            if sym == symbols.fieldSym {
                switch name {
                case "name": return types.strConstType
                case "type": return types.intern(.nominal(symbols.typeSym, []))
                case "offset", "size": return types.intType
                default: break
                }
            }
            if sym == symbols.caseSym {
                switch name {
                case "name": return types.strConstType
                case "fields": return types.intern(.nominal(symbols.spanSym, [.type(types.intern(.nominal(symbols.fieldSym, [])))]))
                default: break
                }
            }
            if sym == symbols.cfgSym {
                switch name {
                case "arch": return types.intern(.nominal(symbols.cfgArchSym, []))
                case "os": return types.intern(.nominal(symbols.cfgOsSym, []))
                case "endian": return types.intern(.nominal(symbols.cfgEndianSym, []))
                case "pointerBits": return types.intType
                case "profile": return types.intern(.nominal(symbols.cfgProfileSym, []))
                case "has":
                    return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [FnParamType(mode: .read, type: types.strConstType)], capabilities: [], throwsType: nil, returnType: types.boolType))
                case "option":
                    return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [FnParamType(mode: .read, type: types.strConstType)], capabilities: [], throwsType: nil, returnType: types.optional(types.strConstType)))
                default: break
                }
            }
            if sym == symbols.ptrSym || sym == symbols.mutPtrSym {
                let elemTy = args.first.flatMap { if case .type(let t) = $0 { return t } else { return nil } } ?? types.errorType
                if name == "address" {
                    return types.uintType
                }
                if name == "offset" {
                    return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [FnParamType(mode: .read, type: types.intType)], capabilities: [], throwsType: nil, returnType: baseTy))
                }
                if name == "load" {
                    pendingBuiltinCalls[exprID] = .rawMemoryOp(params: [], returnType: elemTy, opName: "`load`")
                    return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [], capabilities: [], throwsType: nil, returnType: elemTy))
                }
                if sym == symbols.mutPtrSym {
                    if name == "store" {
                        let ps = [FnParamType(mode: .sink, type: elemTy)]
                        pendingBuiltinCalls[exprID] = .rawMemoryOp(params: ps, returnType: types.unitType, opName: "`store`")
                        return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: ps, capabilities: [], throwsType: nil, returnType: types.unitType))
                    }
                    if name == "initialize" {
                        let ps = [FnParamType(mode: .sink, type: elemTy)]
                        pendingBuiltinCalls[exprID] = .rawMemoryOp(params: ps, returnType: types.unitType, opName: "`initialize`")
                        return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: ps, capabilities: [], throwsType: nil, returnType: types.unitType))
                    }
                    if name == "take" {
                        pendingBuiltinCalls[exprID] = .rawMemoryOp(params: [], returnType: elemTy, opName: "`take`")
                        return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [], capabilities: [], throwsType: nil, returnType: elemTy))
                    }
                }
            }
            if sym == symbols.spanSym || sym == symbols.mutSpanSym {
                let elemTy = args.first.flatMap { if case .type(let t) = $0 { return t } else { return nil } } ?? types.errorType
                if name == "count" { return types.intType }
                if name == "baseAddress" { return types.uintType }
                if name == "get" {
                    return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [FnParamType(mode: .read, type: types.intType)], capabilities: [], throwsType: nil, returnType: types.optional(elemTy)))
                }
                if name == "split" {
                    return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [FnParamType(mode: .read, type: types.intType)], capabilities: [], throwsType: nil, returnType: types.intern(.tuple([baseTy, baseTy]))))
                }
                if name == "chunks" {
                    return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [FnParamType(mode: .read, type: types.intType)], capabilities: [], throwsType: nil, returnType: types.intern(.nominal(symbols.spanSym, [.type(baseTy)]))))
                }
            }
            if sym == symbols.rawCellSym, case .type(let inner) = args.first {
                if name == "unwrap" {
                    return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [], capabilities: [], throwsType: nil, returnType: inner))
                }
                if name == "get" {
                    return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [], capabilities: [], throwsType: nil, returnType: types.intern(.nominal(symbols.mutPtrSym, [.type(inner)]))))
                }
            }

            switch symbols[sym] {
            case .struct(let s):
                let subst = rules.buildSubstitution(params: s.genericParams, args: args)
                if let field = s.fields.first(where: { $0.name == name }) {
                    if !rules.isAccessible(
                        visibility: field.visibility,
                        declFileID: field.declFileID,
                        declModuleID: field.declModuleID,
                        fromFile: currentFile,
                        fromModule: currentModule
                    ) {
                        diagnostics.error(.notVisible, "field `\(name)` of `\(s.name)` is \(field.visibility.rawValue) and not visible here", at: span)
                    }
                    return rules.substitute(field.type, with: subst)
                }
                if let mSym = s.methods[name], case .func(let f) = symbols[mSym] {
                    checkVisibility(of: mSym, name: name, at: span)
                    calleeFuncSymbol[exprID] = mSym
                    if !f.genericParams.isEmpty {
                        pendingGenericFunc[exprID] = (mSym, args)
                    }
                    return funcType(of: f, subst: subst)
                }
                diagnostics.error(.noMember, "type `\(s.name)` has no member `\(name)`", at: span)
                return types.errorType

            case .enum(let e):
                let subst = rules.buildSubstitution(params: e.genericParams, args: args)
                if let mSym = e.methods[name], case .func(let f) = symbols[mSym] {
                    checkVisibility(of: mSym, name: name, at: span)
                    calleeFuncSymbol[exprID] = mSym
                    return funcType(of: f, subst: subst)
                }
                diagnostics.error(.noMember, "enum `\(e.name)` has no member `\(name)`", at: span)
                return types.errorType

            default:
                diagnostics.error(.noMember, "type `\(types.format(baseTy, symbols: symbols))` has no member `\(name)`", at: span)
                return types.errorType
            }

        case .typeParam(let tpSym):
            if let bounds = typeParamBounds[tpSym],
               let methodTy = lookupProtocolMethod(in: bounds, selfType: baseTy, name: name, exprID: exprID, at: span) {
                return methodTy
            }
            diagnostics.error(.noMember, "type parameter `\(symbols.name(of: tpSym))` has no member `\(name)`", at: span)
            return types.errorType

        case .someBound(let bounds), .dynBound(let bounds):
            if let methodTy = lookupProtocolMethod(in: bounds, selfType: baseTy, name: name, exprID: exprID, at: span) {
                return methodTy
            }
            diagnostics.error(.noMember, "type `\(types.format(baseTy, symbols: symbols))` has no member `\(name)`", at: span)
            return types.errorType

        default:
            diagnostics.error(.noMember, "type `\(types.format(baseTy, symbols: symbols))` has no member `\(name)`", at: span)
            return types.errorType
        }
    }

    private func lookupProtocolMethod(
        in bounds: [TypeID],
        selfType: TypeID,
        name: String,
        exprID: ExprID,
        at span: SourceSpan
    ) -> TypeID? {
        for b in bounds {
            guard case .nominal(let protoSym, _) = types[b],
                  case .protocol(let proto) = symbols[protoSym] else { continue }
            if let mSym = proto.methods[name], case .func(let f) = symbols[mSym] {
                calleeFuncSymbol[exprID] = mSym
                let protoSelf = nominalSelfType(symID: protoSym, genericParams: proto.genericParams)
                // Substitute protocol's Self with the concrete receiver type (e.g. `S` in `S.Item`).
                let rawFnTy = funcType(of: f, subst: [:])
                return replaceProtocolSelf(rawFnTy, protoSelf: protoSelf, with: selfType)
            }
            if let superTy = lookupProtocolMethod(in: proto.superProtocols, selfType: selfType, name: name, exprID: exprID, at: span) {
                return superTy
            }
        }
        return nil
    }

    private func replaceProtocolSelf(_ ty: TypeID, protoSelf: TypeID, with replacement: TypeID) -> TypeID {
        if ty == protoSelf { return replacement }
        switch types[ty] {
        case .assocType(let base, let pSym, let name):
            let newBase = replaceProtocolSelf(base, protoSelf: protoSelf, with: replacement)
            if let resolved = rules.resolveAssocType(on: newBase, protocolSym: pSym, name: name) {
                return resolved
            }
            return types.intern(.assocType(base: newBase, protocolSym: pSym, name: name))
        case .optional(let inner):
            return types.optional(replaceProtocolSelf(inner, protoSelf: protoSelf, with: replacement))
        case .array(let elem, let count):
            return types.array(element: replaceProtocolSelf(elem, protoSelf: protoSelf, with: replacement), count: count)
        case .tuple(let es):
            return types.intern(.tuple(es.map { replaceProtocolSelf($0, protoSelf: protoSelf, with: replacement) }))
        case .function(let s, let np, let ne, let br, let ps, let cs, let th, let r):
            return types.intern(.function(
                isSendable: s,
                isNoPanic: np,
                isNonescaping: ne,
                brands: br,
                params: ps.map { FnParamType(mode: $0.mode, type: replaceProtocolSelf($0.type, protoSelf: protoSelf, with: replacement)) },
                capabilities: cs,
                throwsType: th.map { replaceProtocolSelf($0, protoSelf: protoSelf, with: replacement) },
                returnType: replaceProtocolSelf(r, protoSelf: protoSelf, with: replacement)
            ))
        default:
            return ty
        }
    }

    private func lookupStaticMember(on inner: TypeID, name: String, exprID: ExprID, at span: SourceSpan) -> TypeID {
        switch types[inner] {
        case .primitive(let p) where p.isInteger:
            if name == "min" || name == "max" { return inner }
            if name == "bitWidth" { return types.intType }
            diagnostics.error(.noMember, "type `\(p.rawValue)` has no static member `\(name)`", at: span)
            return types.errorType

        case .nominal(let sym, let args):
            if (sym == symbols.ptrSym || sym == symbols.mutPtrSym) && name == "fromAddress" {
                let elemTy: TypeID = (args.first.flatMap { if case .type(let t) = $0 { return t } else { return nil } }) ?? types.uint8Type
                pendingBuiltinCalls[exprID] = .ptrFromAddress(ptrSym: sym, elemType: elemTy)
                return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [FnParamType(mode: .read, type: types.uintType)], capabilities: [], throwsType: nil, returnType: types.intern(.nominal(sym, [.type(elemTy)]))))
            }
            if (sym == symbols.spanSym || sym == symbols.mutSpanSym) && name == "raw" {
                let elemTy: TypeID = (args.first.flatMap { if case .type(let t) = $0 { return t } else { return nil } }) ?? types.errorType
                let ptrSym = (sym == symbols.mutSpanSym) ? symbols.mutPtrSym : symbols.ptrSym
                let ps = [
                    FnParamType(mode: .read, type: types.intern(.nominal(ptrSym, [.type(elemTy)]))),
                    FnParamType(mode: .read, type: types.intType),
                ]
                let ret = types.intern(.nominal(sym, [.type(elemTy)]))
                pendingBuiltinCalls[exprID] = .rawMemoryOp(params: ps, returnType: ret, opName: "`\(sym == symbols.mutSpanSym ? "MutSpan" : "Span").raw`")
                return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: ps, capabilities: [], throwsType: nil, returnType: ret))
            }
            if sym == symbols.typeSym && name == "of" {
                pendingBuiltinCalls[exprID] = .typeOf
                return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [], capabilities: [], throwsType: nil, returnType: types.intern(.nominal(symbols.typeSym, []))))
            }
            if name == "make" && inner == currentSelfType {
                if !isInReflectiveDefault {
                    diagnostics.error(
                        .typeMismatch,
                        "`Self.make` is only allowed inside a `comptime` reflective default of a protocol (§10)",
                        at: span
                    )
                }
                let fieldTy = types.intern(.nominal(symbols.fieldSym, []))
                let builderFn = types.intern(.function(
                    isSendable: false, isNoPanic: false, isNonescaping: true, brands: [],
                    params: [FnParamType(mode: .read, type: fieldTy)],
                    capabilities: [], throwsType: nil, returnType: types.errorType
                ))
                return types.intern(.function(
                    isSendable: false, isNoPanic: false, isNonescaping: false, brands: [],
                    params: [FnParamType(mode: .read, type: builderFn)],
                    capabilities: [], throwsType: nil, returnType: inner
                ))
            }
            switch symbols[sym] {
            case .struct(let s):
                let subst = rules.buildSubstitution(params: s.genericParams, args: args)
                if let mSym = s.staticMethods[name], case .func(let f) = symbols[mSym] {
                    checkVisibility(of: mSym, name: name, at: span)
                    calleeFuncSymbol[exprID] = mSym
                    return funcType(of: f, subst: subst)
                }
                if let cSym = s.consts[name], case .const(let c) = symbols[cSym] {
                    checkVisibility(of: cSym, name: name, at: span)
                    return c.type
                }
                // Struct capability-as-value inside `using Cap` bodies (§8.1)
                if activeCapabilities.contains(inner) {
                    if let mSym = s.methods[name], case .func(let f) = symbols[mSym] {
                        checkVisibility(of: mSym, name: name, at: span)
                        calleeFuncSymbol[exprID] = mSym
                        return funcType(of: f, subst: subst)
                    }
                    if let field = s.fields.first(where: { $0.name == name }) {
                        if !rules.isAccessible(
                            visibility: field.visibility,
                            declFileID: field.declFileID,
                            declModuleID: field.declModuleID,
                            fromFile: currentFile,
                            fromModule: currentModule
                        ) {
                            diagnostics.error(.notVisible, "field `\(name)` of `\(s.name)` is \(field.visibility.rawValue) and not visible here", at: span)
                        }
                        return rules.substitute(field.type, with: subst)
                    }
                }
                diagnostics.error(.noMember, "type `\(s.name)` has no static member `\(name)`", at: span)
                return types.errorType
            case .enum(let e):
                if let c = e.cases.first(where: { $0.name == name }) {
                    if c.payloads.isEmpty { return inner }
                    let subst = rules.buildSubstitution(params: e.genericParams, args: args)
                    let ps = c.payloads.map { FnParamType(mode: .sink, type: rules.substitute($0.type, with: subst)) }
                    return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: ps, capabilities: [], throwsType: nil, returnType: inner))
                }
                if let mSym = e.staticMethods[name], case .func(let f) = symbols[mSym] {
                    checkVisibility(of: mSym, name: name, at: span)
                    return funcType(of: f, subst: [:])
                }
                diagnostics.error(.noMember, "enum `\(e.name)` has no static member `\(name)`", at: span)
                return types.errorType
            default:
                diagnostics.error(.noMember, "type `\(types.format(inner, symbols: symbols))` has no static member `\(name)`", at: span)
                return types.errorType
            }

        default:
            diagnostics.error(.noMember, "type `\(types.format(inner, symbols: symbols))` has no static member `\(name)`", at: span)
            return types.errorType
        }
    }

    // MARK: - Bracket Application `e[...]` Disambiguation (§3)

    private func checkBracketApply(exprID: ExprID, baseExpr: ExprID, args: [BracketArg], at span: SourceSpan) -> TypeID {
        let baseTy = checkExpr(baseExpr, expected: nil)
        if baseTy == types.errorType { return types.errorType }

        // 1. Built-in `.to[T]()` / `.toWrapping[T]()`
        if case .numericConvert = pendingBuiltinCalls[baseExpr] {
            let targetTy = args.first.map { resolveBracketArgAsType($0) } ?? types.errorType
            pendingBuiltinCalls[exprID] = .numericConvert(targetType: targetTy)
            return types.intern(.function(isSendable: false, isNoPanic: false, isNonescaping: false, brands: [], params: [], capabilities: [], throwsType: nil, returnType: targetTy))
        }

        // 2. Generic nominal type instantiation: `Ptr[UInt32]`, `RwReg[GPU_RCSU + 0x218]`
        if case .metatype(let inner) = types[baseTy], case .nominal(let sym, _) = types[inner] {
            let resolvedArgs = args.map { resolveBracketArgAsTypeArg($0) }
            let expectedParams: [GenericParamInfo]
            switch symbols[sym] {
            case .struct(let s): expectedParams = s.genericParams
            case .enum(let e): expectedParams = e.genericParams
            case .protocol(let p): expectedParams = p.genericParams
            default: expectedParams = []
            }
            if !expectedParams.isEmpty {
                if resolvedArgs.count != expectedParams.count {
                    diagnostics.error(
                        .typeMismatch,
                        "`\(symbols.name(of: sym))` expects \(expectedParams.count) generic argument(s), found \(resolvedArgs.count)",
                        at: span
                    )
                } else {
                    let subst = rules.buildSubstitution(params: expectedParams, args: resolvedArgs)
                    verifyGenericBounds(params: expectedParams, subst: subst, at: span)
                }
            }
            return types.metatype(types.intern(.nominal(sym, resolvedArgs)))
        }

        // 3. Generic function/method instantiation: `mbox.setWatermark[32]()`
        if let (fnSym, ownerArgs) = pendingGenericFunc[baseExpr], case .func(let f) = symbols[fnSym] {
            let fnArgs = args.map { resolveBracketArgAsTypeArg($0) }
            if fnArgs.count != f.genericParams.count {
                diagnostics.error(
                    .typeMismatch,
                    "`\(f.name)` expects \(f.genericParams.count) generic argument(s), found \(fnArgs.count)",
                    at: span
                )
            }
            var subst: [SymbolID: TypeArg] = [:]
            if let owner = f.ownerType, case .struct(let s) = symbols[owner] {
                subst.merge(rules.buildSubstitution(params: s.genericParams, args: ownerArgs)) { _, new in new }
            }
            let fnSubst = rules.buildSubstitution(params: f.genericParams, args: fnArgs)
            verifyGenericBounds(params: f.genericParams, subst: fnSubst, at: span)
            subst.merge(fnSubst) { _, new in new }
            calleeFuncSymbol[exprID] = fnSym
            if isConcreteTypeArgs(fnArgs) && isConcreteTypeArgs(ownerArgs) {
                genericInstantiations.append(GenericInstantiation(
                    symbol: fnSym,
                    typeArgs: fnArgs,
                    ownerArgs: ownerArgs,
                    span: span
                ))
            }
            return funcType(of: f, subst: subst)
        }

        // 4. Indexing on array / Span / MutSpan or reflective `self[f]` (§10)
        if let firstArg = args.first, case .arg(let callArg) = firstArg.kind {
            let idxTy = checkExpr(callArg.expr, expected: nil)
            if case .nominal(let idxSym, _) = types[idxTy], idxSym == symbols.fieldSym {
                if !isInReflectiveDefault {
                    diagnostics.error(
                        .typeMismatch,
                        "reflective field indexing `value[field]` is only allowed inside a `comptime` reflective default of a protocol (§10)",
                        at: span
                    )
                }
                return types.errorType
            }
            if !types.isInteger(idxTy) && idxTy != types.errorType {
                diagnostics.error(.typeMismatch, "index must be an integer, found `\(types.format(idxTy, symbols: symbols))`", at: firstArg.span)
            }
        }
        switch types[baseTy] {
        case .array(let elem, _):
            return elem
        case .nominal(let sym, let typeArgs) where sym == symbols.spanSym || sym == symbols.mutSpanSym:
            if case .type(let elem) = typeArgs.first { return elem }
            return types.errorType
        default:
            diagnostics.error(.typeMismatch, "cannot index or instantiate type `\(types.format(baseTy, symbols: symbols))`", at: span)
            return types.errorType
        }
    }

    private func resolveBracketArgAsType(_ arg: BracketArg) -> TypeID {
        switch arg.kind {
        case .type(let tyExpr):
            return resolveType(tyExpr)
        case .arg(let callArg):
            return resolveExprAsType(callArg.expr)
        case .assocBinding(_, let tyExpr):
            return resolveType(tyExpr)
        case .row, .errorSet, .assocRow, .assocSet:
            unimplemented("a row or error-set argument", at: arg.span)
            return types.errorType
        }
    }

    private func resolveBracketArgAsTypeArg(_ arg: BracketArg) -> TypeArg {
        switch arg.kind {
        case .type(let tyExpr):
            return .type(resolveType(tyExpr))
        case .assocBinding(_, let tyExpr):
            return .type(resolveType(tyExpr))
        case .row, .errorSet, .assocRow, .assocSet:
            unimplemented("a row or error-set argument", at: arg.span)
            return .type(types.errorType)
        case .arg(let callArg):
            if let cv = evalConstExpr(callArg.expr) {
                return .const(cv)
            }
            let ty = resolveExprAsType(callArg.expr)
            if ty != types.errorType {
                return .type(ty)
            }
            return .const(.unevaluated("expr"))
        }
    }

    private func resolveExprAsType(_ exprID: ExprID) -> TypeID {
        let node = currentAST.arena[exprID]
        switch node.kind {
        case .ident(let name):
            if let prim = PrimitiveKind(rawValue: name) { return types.primitive(prim) }
            if let gpSym = genericScope[name] { return types.intern(.typeParam(gpSym)) }
            if let sym = symbols[currentModule].members[name] ?? symbols[symbols.coreModuleID].members[name] {
                return types.intern(.nominal(sym, []))
            }
            return types.errorType
        case .member(let base, let name):
            if case .ident(let modName) = currentAST.arena[base].kind,
               let modID = fileImports[currentFile]?[modName],
               let sym = symbols[modID].members[name] {
                checkVisibility(of: sym, name: name, at: node.span)
                return types.intern(.nominal(sym, []))
            }
            return types.errorType
        default:
            return types.errorType
        }
    }

    // MARK: - Calls

    private func checkCall(calleeExpr: ExprID, args: [CallArg], expected: TypeID?, at span: SourceSpan) -> TypeID {
        let calleeTy = checkExpr(calleeExpr, expected: nil)
        if calleeTy == types.errorType {
            for a in args { _ = checkExpr(a.expr, expected: nil) }
            return types.errorType
        }

        // Special built-in calls
        if let special = pendingBuiltinCalls[calleeExpr] {
            switch special {
            case .numericConvert(let targetTy):
                return targetTy ?? types.errorType
            case .typeOf:
                return types.intern(.nominal(symbols.typeSym, []))
            case .ptrFromAddress(let ptrSym, let elemTy):
                requireBuiltinCapability(["RawMemory"], operation: "`fromAddress`", at: span)
                if let arg = args.first {
                    let aTy = checkExpr(arg.expr, expected: types.uintType)
                    checkAssignable(from: aTy, to: types.uintType, at: arg.span)
                }
                return types.intern(.nominal(ptrSym, [.type(elemTy)]))
            case .rawMemoryOp(let opParams, let retTy, let opName):
                requireBuiltinCapability(["RawMemory"], operation: opName, at: span)
                for (i, arg) in args.enumerated() {
                    let exp = i < opParams.count ? opParams[i].type : nil
                    let got = checkExpr(arg.expr, expected: exp)
                    if let exp { checkAssignable(from: got, to: exp, at: arg.span) }
                }
                return retTy
            case .volatileLoad:
                requireBuiltinCapability(["Mmio"], operation: "`volatileLoad`", at: span)
                if let arg = args.first {
                    let ptrTy = checkExpr(arg.expr, expected: nil)
                    if case .nominal(let sym, let targs) = types[ptrTy],
                       (sym == symbols.ptrSym || sym == symbols.mutPtrSym),
                       case .type(let elem) = targs.first {
                        if elem == types.boolType {
                            diagnostics.error(.typeMismatch, "`volatileLoad` cannot load `Bool` (§12.2)", at: span)
                        }
                        return elem
                    }
                }
                return types.errorType
            case .volatileStore:
                requireBuiltinCapability(["Mmio"], operation: "`volatileStore`", at: span)
                if args.count >= 2 {
                    let ptrTy = checkExpr(args[0].expr, expected: nil)
                    var elemTy: TypeID? = nil
                    if case .nominal(let sym, let targs) = types[ptrTy],
                       sym == symbols.mutPtrSym,
                       case .type(let elem) = targs.first {
                        if elem == types.boolType {
                            diagnostics.error(.typeMismatch, "`volatileStore` cannot store `Bool` (§12.2)", at: span)
                        }
                        elemTy = elem
                    }
                    let vTy = checkExpr(args[1].expr, expected: elemTy)
                    if let elemTy { checkAssignable(from: vTy, to: elemTy, at: args[1].span) }
                }
                return types.unitType
            case .none:
                break
            }
        }

        // Type construction / numeric literal typing: `UInt8(0)`, `Point(x: 1, y: 2)`, `RawCell(0)`
        if case .metatype(let constructedTy) = types[calleeTy] {
            return checkTypeConstruction(constructedTy, args: args, expected: expected, at: span)
        }

        // Regular function / method / closure call
        guard case .function(_, _, _, _, let fnParams, let fnCaps, let fnThrowsTy, let retTy) = types[calleeTy] else {
            diagnostics.error(.typeMismatch, "cannot call value of type `\(types.format(calleeTy, symbols: symbols))`", at: span)
            return types.errorType
        }

        // Enforce required capabilities in caller's active capability row (§8.1)
        for reqCap in fnCaps {
            if case .typeParam(let sym) = types[reqCap], case .capabilityRowParam = symbols[sym] {
                continue
            }
            if !hasActiveCapability(reqCap) {
                diagnostics.error(
                    .forbiddenCapability,
                    "call requires capability `\(types.format(reqCap, symbols: symbols))` which is not in scope",
                    at: span
                )
            }
        }

        // Enforce `try` / `try?` / `try!` on throwing calls (§9)
        if let fnThrowsTy {
            if !inTryContext {
                diagnostics.error(
                    .typeMismatch,
                    "call can throw `\(types.format(fnThrowsTy, symbols: symbols))` and must be marked with `try`, `try?`, or `try!`",
                    at: span
                )
            }
            lastCallThrowsType = fnThrowsTy
        }

        // Check arity (accounting for default parameters on known FuncSymbol)
        let funcInfo: FuncSymbol?
        if let sym = calleeFuncSymbol[calleeExpr], case .func(let f) = symbols[sym] {
            funcInfo = f
            if f.attributes.contains(where: { $0.name == "extern" }) {
                requireBuiltinCapability(["Extern"], operation: "calling `@extern` function `\(f.name)`", at: span)
            }
        } else {
            funcInfo = nil
        }
        let minArgs = funcInfo?.params.filter { !$0.hasDefault }.count ?? fnParams.count
        let maxArgs = fnParams.count
        if args.count < minArgs || args.count > maxArgs {
            diagnostics.error(
                .typeMismatch,
                "expected \(minArgs == maxArgs ? "\(maxArgs)" : "\(minArgs)..\(maxArgs)") argument(s), found \(args.count)",
                at: span
            )
        }

        // Call-site generic type & const inference when explicit `[...]` args were not supplied.
        var inferredSubst: [SymbolID: TypeArg] = [:]
        let genericParamSet: Set<SymbolID> = Set(funcInfo?.genericParams.map(\.symbol) ?? [])
        let isUninstantiatedGeneric = !genericParamSet.isEmpty && pendingGenericFunc[calleeExpr] != nil

        for (i, arg) in args.enumerated() {
            if let f = funcInfo, i < f.params.count {
                let expectedLabel = f.params[i].label
                if expectedLabel != arg.label {
                    let expStr = expectedLabel.map { "`\($0):`" } ?? "no label"
                    let gotStr = arg.label.map { "`\($0):`" } ?? "no label"
                    diagnostics.error(.typeMismatch, "argument label mismatch: expected \(expStr), found \(gotStr)", at: arg.span)
                }
            }
            if i < fnParams.count {
                let param = fnParams[i]
                if param.mode == .inout && !arg.isInout {
                    diagnostics.error(.typeMismatch, "`inout` parameter requires `&` at call site", at: arg.span)
                } else if param.mode != .inout && arg.isInout {
                    diagnostics.error(.typeMismatch, "unexpected `&` for non-`inout` parameter", at: arg.span)
                }
                let paramTy = rules.substitute(param.type, with: inferredSubst)
                let expectedForArg: TypeID? = (isUninstantiatedGeneric && typeContainsAnySymbol(paramTy, in: genericParamSet)) ? nil : paramTy
                let argTy = checkExpr(arg.expr, expected: expectedForArg)
                if param.mode == .inout {
                    checkMutableLValue(arg.expr, at: arg.span)
                }
                if isUninstantiatedGeneric {
                    unifyGeneric(
                        pattern: paramTy,
                        concrete: types.defaultLiteralType(argTy),
                        genericParams: genericParamSet,
                        subst: &inferredSubst
                    )
                }
                let finalParamTy = rules.substitute(param.type, with: inferredSubst)
                checkAssignable(from: argTy, to: finalParamTy, at: arg.span)
                checkFunctionValueViewBounds(exprID: arg.expr, targetType: finalParamTy, at: arg.span)
            } else {
                _ = checkExpr(arg.expr, expected: nil)
            }
        }

        // Enforce `comptime func` call rules (§10):
        // - Inside `comptime` context, only `comptime func`s (or built-ins) may be called.
        // - Outside `comptime` context, a `comptime func` whose signature involves `Type`/`Field`/`Case` cannot be called.
        if let f = funcInfo, !f.isBuiltin {
            if isInComptimeContext && !f.isComptime {
                diagnostics.error(
                    .typeMismatch,
                    "cannot call non-`comptime` function `\(f.name)` from a `comptime` context (§10)",
                    at: span
                )
            }
            if !isInComptimeContext && f.isComptime && funcSignatureUsesReflectionTypes(f) {
                diagnostics.error(
                    .typeMismatch,
                    "cannot call `comptime func` `\(f.name)` at run time because its signature involves `Type` or `Field` (§10)",
                    at: span
                )
            }
        }

        // Verify generic protocol bounds on inferred arguments (§7.2, §7.3)
        if isUninstantiatedGeneric, let f = funcInfo {
            verifyGenericBounds(params: f.genericParams, subst: inferredSubst, at: span)
            if let fnSym = calleeFuncSymbol[calleeExpr] {
                let resolvedArgs = f.genericParams.compactMap { inferredSubst[$0.symbol] }
                let ownerArgs = pendingGenericFunc[calleeExpr]?.1 ?? []
                if resolvedArgs.count == f.genericParams.count && isConcreteTypeArgs(resolvedArgs) && isConcreteTypeArgs(ownerArgs) {
                    genericInstantiations.append(GenericInstantiation(
                        symbol: fnSym,
                        typeArgs: resolvedArgs,
                        ownerArgs: ownerArgs,
                        span: span
                    ))
                }
            }
        }

        return rules.substitute(retTy, with: inferredSubst)
    }

    private func isConcreteTypeArgs(_ args: [TypeArg]) -> Bool {
        for arg in args {
            switch arg {
            case .type(let t):
                if typeContainsAnyUnresolvedParam(t) { return false }
            case .const(let c):
                if case .param = c { return false }
            }
        }
        return true
    }

    private func typeContainsAnyUnresolvedParam(_ ty: TypeID) -> Bool {
        switch types[ty] {
        case .typeParam:
            return true
        case .nominal(_, let args):
            return !isConcreteTypeArgs(args)
        case .array(let elem, let count):
            if case .param = count { return true }
            return typeContainsAnyUnresolvedParam(elem)
        case .optional(let inner):
            return typeContainsAnyUnresolvedParam(inner)
        case .tuple(let elems):
            return elems.contains { typeContainsAnyUnresolvedParam($0) }
        case .function(_, _, _, _, let params, _, let th, let ret):
            return params.contains { typeContainsAnyUnresolvedParam($0.type) }
                || (th.map { typeContainsAnyUnresolvedParam($0) } ?? false)
                || typeContainsAnyUnresolvedParam(ret)
        default:
            return false
        }
    }

    private func funcSignatureUsesReflectionTypes(_ f: FuncSymbol) -> Bool {
        func usesRefl(_ ty: TypeID) -> Bool {
            switch types[ty] {
            case .nominal(let sym, let args):
                if sym == symbols.typeSym || sym == symbols.fieldSym || sym == symbols.caseSym { return true }
                return args.contains { if case .type(let t) = $0 { return usesRefl(t) } else { return false } }
            case .optional(let inner): return usesRefl(inner)
            case .array(let elem, _): return usesRefl(elem)
            case .tuple(let es): return es.contains { usesRefl($0) }
            default: return false
            }
        }
        if usesRefl(f.returnType) { return true }
        return f.params.contains { usesRefl($0.type) }
    }

    private func checkTypeConstruction(
        _ constructedTy: TypeID,
        args: [CallArg],
        expected: TypeID?,
        at span: SourceSpan
    ) -> TypeID {
        switch types[constructedTy] {
        case .primitive(let p) where p.isNumeric:
            if args.count != 1 {
                diagnostics.error(.typeMismatch, "`\(p.rawValue)(...)` expects 1 literal argument", at: span)
                return constructedTy
            }
            let argKind = currentAST.arena[args[0].expr].kind
            let unwrappedKind: ExprKind
            if case .unary(.negate, let inner) = argKind {
                unwrappedKind = currentAST.arena[inner].kind
            } else {
                unwrappedKind = argKind
            }
            let validLiteral: Bool
            if p.isInteger {
                if case .intLiteral = unwrappedKind { validLiteral = true } else { validLiteral = false }
            } else {
                if case .floatLiteral = unwrappedKind { validLiteral = true }
                else if case .intLiteral = unwrappedKind { validLiteral = true }
                else { validLiteral = false }
            }
            if !validLiteral {
                diagnostics.error(
                    .typeMismatch,
                    "`\(p.rawValue)(x)` only accepts matching numeric literals; use `.to[\(p.rawValue)]()` or `.toWrapping[\(p.rawValue)]()` to convert values",
                    at: args[0].span
                )
            }
            _ = checkExpr(args[0].expr, expected: constructedTy)
            return constructedTy

        case .nominal(let sym, let typeArgs):
            if sym == symbols.rawCellSym {
                var elemExp: TypeID? = typeArgs.first.flatMap { if case .type(let t) = $0 { return t } else { return nil } }
                if elemExp == nil, let exp = expected, case .nominal(let eSym, let eArgs) = types[exp], eSym == symbols.rawCellSym {
                    elemExp = eArgs.first.flatMap { if case .type(let t) = $0 { return t } else { return nil } }
                }
                let valTy = args.first.map { types.defaultLiteralType(checkExpr($0.expr, expected: elemExp)) } ?? types.errorType
                return types.intern(.nominal(symbols.rawCellSym, [.type(elemExp ?? valTy)]))
            }
            guard case .struct(let s) = symbols[sym] else {
                diagnostics.error(.typeMismatch, "type `\(types.format(constructedTy, symbols: symbols))` cannot be constructed by call", at: span)
                return types.errorType
            }
            // Synthesized memberwise initializer visibility (§6.1)
            let (initVis, initFile, initMod) = rules.memberwiseInitVisibility(of: s)
            if !rules.isAccessible(
                visibility: initVis,
                declFileID: initFile,
                declModuleID: initMod,
                fromFile: currentFile,
                fromModule: currentModule
            ) {
                diagnostics.error(
                    .notVisible,
                    "memberwise initializer of `\(s.name)` is \(initVis.rawValue) because it has a non-public field",
                    at: span
                )
            }
            // If generic args were omitted on construction (e.g. `Nvme(base: base)`), adopt from `expected` if available.
            var effectiveArgs = typeArgs
            if effectiveArgs.isEmpty && !s.genericParams.isEmpty,
               let exp = expected,
               case .nominal(let expSym, let expArgs) = types[exp],
               expSym == sym {
                effectiveArgs = expArgs
            }
            let subst = rules.buildSubstitution(params: s.genericParams, args: effectiveArgs)
            var providedFields: Set<String> = []
            for (idx, arg) in args.enumerated() {
                let field: FieldInfo?
                if let lbl = arg.label {
                    field = s.fields.first { $0.name == lbl }
                } else {
                    field = idx < s.fields.count ? s.fields[idx] : nil
                }
                if let field {
                    if !providedFields.insert(field.name).inserted {
                        diagnostics.error(.typeMismatch, "duplicate argument for field `\(field.name)` of `\(s.name)`", at: arg.span)
                    }
                    let fieldTy = rules.substitute(field.type, with: subst)
                    let argTy = checkExpr(arg.expr, expected: fieldTy)
                    checkAssignable(from: argTy, to: fieldTy, at: arg.span)
                } else {
                    _ = checkExpr(arg.expr, expected: nil)
                    if let lbl = arg.label {
                        diagnostics.error(.noMember, "struct `\(s.name)` has no field `\(lbl)`", at: arg.span)
                    } else {
                        diagnostics.error(.typeMismatch, "too many arguments for `\(s.name)` initializer", at: arg.span)
                    }
                }
            }
            let missing = s.fields.map(\.name).filter { !providedFields.contains($0) }
            if !missing.isEmpty {
                diagnostics.error(
                    .typeMismatch,
                    "missing field(s) in `\(s.name)` initializer: \(missing.joined(separator: ", "))",
                    at: span
                )
            }
            return types.intern(.nominal(sym, effectiveArgs))

        default:
            diagnostics.error(.typeMismatch, "type `\(types.format(constructedTy, symbols: symbols))` cannot be constructed by call", at: span)
            return types.errorType
        }
    }

    // MARK: - Binary Operators & Assignability

    private func checkBinaryExpr(op: BinaryOp, lhs: ExprID, rhs: ExprID, expected: TypeID?, at span: SourceSpan) -> TypeID {
        switch op {
        case .logicalAnd, .logicalOr:
            let l = checkExpr(lhs, expected: types.boolType)
            let r = checkExpr(rhs, expected: types.boolType)
            checkAssignable(from: l, to: types.boolType, at: currentAST.arena[lhs].span)
            checkAssignable(from: r, to: types.boolType, at: currentAST.arena[rhs].span)
            return types.boolType

        case .eq, .neq, .lt, .lte, .gt, .gte:
            let l = checkExpr(lhs, expected: nil)
            let rExpected = (l == types.intLiteralType || l == types.floatLiteralType) ? nil : l
            let r = checkExpr(rhs, expected: rExpected)
            if l == types.intLiteralType || l == types.floatLiteralType {
                if r != types.intLiteralType && r != types.floatLiteralType {
                    checkAssignable(from: l, to: r, at: currentAST.arena[lhs].span)
                }
            } else {
                checkAssignable(from: r, to: l, at: currentAST.arena[rhs].span)
            }
            return types.boolType

        case .nilCoalesce:
            let l = checkExpr(lhs, expected: expected.map { types.optional($0) })
            let inner: TypeID
            if case .optional(let w) = types[l] { inner = w } else { inner = l }
            let r = checkExpr(rhs, expected: inner)
            checkAssignable(from: r, to: inner, at: currentAST.arena[rhs].span)
            return inner

        case .shl, .shr:
            let l = checkExpr(lhs, expected: expected)
            if l != types.errorType && !types.isInteger(l) {
                diagnostics.error(.typeMismatch, "shift operator `\(op.rawValue)` requires integer operand, found `\(types.format(l, symbols: symbols))`", at: currentAST.arena[lhs].span)
            }
            let r = checkExpr(rhs, expected: l == types.intLiteralType ? types.intType : l)
            if r != types.errorType && !types.isInteger(r) {
                diagnostics.error(.typeMismatch, "shift amount must be an integer, found `\(types.format(r, symbols: symbols))`", at: currentAST.arena[rhs].span)
            }
            return l

        case .rangeClosed, .rangeHalfOpen:
            let l = checkExpr(lhs, expected: nil)
            let r = checkExpr(rhs, expected: l == types.intLiteralType ? nil : l)
            if l != types.errorType && !types.isInteger(l) {
                diagnostics.error(.typeMismatch, "range endpoint must be an integer, found `\(types.format(l, symbols: symbols))`", at: currentAST.arena[lhs].span)
            }
            if r != types.errorType && !types.isInteger(r) {
                diagnostics.error(.typeMismatch, "range endpoint must be an integer, found `\(types.format(r, symbols: symbols))`", at: currentAST.arena[rhs].span)
            }
            return types.defaultLiteralType(l == types.intLiteralType ? r : l)

        case .wrapAdd, .wrapSub, .wrapMul, .bitAnd, .bitOr, .bitXor:
            let l = checkExpr(lhs, expected: expected)
            let rExp = (l == types.intLiteralType) ? expected : l
            let r = checkExpr(rhs, expected: rExp)
            let result = (l == types.intLiteralType && types.isInteger(r)) ? r : l
            if result != types.errorType && !types.isInteger(result) {
                diagnostics.error(.typeMismatch, "operator `\(op.rawValue)` requires integer operands, found `\(types.format(result, symbols: symbols))`", at: span)
            } else if l != types.intLiteralType {
                checkAssignable(from: r, to: l, at: currentAST.arena[rhs].span)
            }
            return result

        case .add, .sub, .mul, .div, .rem:
            let l = checkExpr(lhs, expected: expected)
            let rExp = (l == types.intLiteralType || l == types.floatLiteralType) ? expected : l
            let r = checkExpr(rhs, expected: rExp)
            let result: TypeID
            if l == types.intLiteralType && types.isInteger(r) { result = r }
            else if l == types.floatLiteralType && types.isFloat(r) { result = r }
            else { result = l }
            if result != types.errorType && !types.isNumeric(result) {
                diagnostics.error(.typeMismatch, "arithmetic operator `\(op.rawValue)` requires numeric operands, found `\(types.format(result, symbols: symbols))`", at: span)
            } else if l != types.intLiteralType && l != types.floatLiteralType {
                checkAssignable(from: r, to: l, at: currentAST.arena[rhs].span)
            }
            return result
        }
    }

    private func isAssignable(from src: TypeID, to dst: TypeID) -> Bool {
        if src == dst || src == types.errorType || dst == types.errorType || src == types.neverType {
            return true
        }
        // `dyn P` / `some P` existential & opaque coercion (§7.3)
        if case .dynBound(let bounds) = types[dst] {
            // Branded values cannot be erased into `dyn P` (§7.4).
            if !activeSkolems.isEmpty && typeContainsAnySymbol(src, in: activeSkolems) {
                return false
            }
            return bounds.allSatisfy { b in
                if case .nominal(let pSym, _) = types[b] {
                    return rules.conforms(src, to: pSym, typeParamBounds: typeParamBounds)
                }
                return false
            }
        }
        if case .someBound(let bounds) = types[dst] {
            return bounds.allSatisfy { b in
                if case .nominal(let pSym, _) = types[b] {
                    return rules.conforms(src, to: pSym, typeParamBounds: typeParamBounds)
                }
                return false
            }
        }
        // Distinct type parameters and rank-2 brands NEVER unify unless identical (`src == dst` above).
        if case .typeParam = types[src] { return false }
        if case .typeParam = types[dst] { return false }
        // `T` -> `T?` implicit optional wrapping (§9)
        if case .optional(let inner) = types[dst] {
            if case .optional(let srcInner) = types[src], srcInner == types.errorType {
                return true // `nil` literal
            }
            if isAssignable(from: src, to: inner) {
                return true
            }
        }
        // Typed numeric literals (§4.1)
        if src == types.intLiteralType && types.isInteger(dst) { return true }
        if src == types.floatLiteralType && types.isFloat(dst) { return true }
        // StrConst -> Str (§4.4)
        if src == types.strConstType && dst == types.strType { return true }
        // MutSpan[T] -> Span[T] implicit read-downgrade (§9)
        if case .nominal(let s1, let a1) = types[src],
           case .nominal(let s2, let a2) = types[dst],
           s1 == symbols.mutSpanSym && s2 == symbols.spanSym,
           a1.count == 1 && a2.count == 1,
           case .type(let t1) = a1[0], case .type(let t2) = a2[0] {
            return isAssignable(from: t1, to: t2)
        }
        // Nominal with same symbol & compatible args
        if case .nominal(let s1, let a1) = types[src], case .nominal(let s2, let a2) = types[dst], s1 == s2 {
            if a1.count != a2.count { return false }
            return zip(a1, a2).allSatisfy { x, y in
                switch (x, y) {
                case (.type(let t1), .type(let t2)): return isAssignable(from: t1, to: t2)
                case (.const(let c1), .const(let c2)):
                    if case .param = c1 { return true }
                    if case .param = c2 { return true }
                    return c1 == c2
                default: return false
                }
            }
        }
        // Array compatibility
        if case .array(let e1, let c1) = types[src], case .array(let e2, let c2) = types[dst] {
            let countOk: Bool
            switch (c1, c2) {
            case (.param, _), (_, .param): countOk = true
            default: countOk = (c1 == c2)
            }
            return countOk && isAssignable(from: e1, to: e2)
        }
        // Tuple compatibility
        if case .tuple(let e1) = types[src], case .tuple(let e2) = types[dst], e1.count == e2.count {
            return zip(e1, e2).allSatisfy { isAssignable(from: $0, to: $1) }
        }
        // Function compatibility (allow non-sendable closure literal in Phase 2; full Sendable capture check in Phase 3)
        if case .function(_, _, _, _, let p1, _, _, let r1) = types[src],
           case .function(_, _, _, _, let p2, _, _, let r2) = types[dst],
           p1.count == p2.count {
            return zip(p1, p2).allSatisfy { isAssignable(from: $0.type, to: $1.type) }
                && isAssignable(from: r1, to: r2)
        }
        return false
    }

    /// §5.4: Using a function as a value of a function type is legal only if every source
    /// its own signature gives its result or error is also a source under the function type.
    private func checkFunctionValueViewBounds(exprID: ExprID, targetType: TypeID, at span: SourceSpan) {
        guard case .function(_, _, _, _, let targetParams, _, let targetThrows, let targetRet) = types[targetType] else {
            return
        }
        let resultOrErrorMayBeNonescaping = !rules.isEscapable(targetRet)
            || (targetThrows.map { !rules.isEscapable($0) } ?? false)
        guard resultOrErrorMayBeNonescaping else { return }

        guard let fnSym = calleeFuncSymbol[exprID], case .func(let f) = symbols[fnSym] else { return }
        for (i, origParam) in f.params.enumerated() where i < targetParams.count {
            guard origParam.mode == .read && targetParams[i].mode == .read else { continue }
            let origExempt = isDeclaredTypeExemptFromViewBound(origParam.type)
            let targetExempt = isDeclaredTypeExemptFromViewBound(targetParams[i].type)
            if !origExempt && targetExempt {
                diagnostics.error(
                    .typeMismatch,
                    "cannot use `\(f.name)` as `\(types.format(targetType, symbols: symbols))`: parameter `\(origParam.name)` bounds the result under `\(f.name)`'s signature but is exempt under the target function type (§5.4)",
                    at: span
                )
            }
        }
    }

    private func isDeclaredTypeExemptFromViewBound(_ ty: TypeID) -> Bool {
        switch types[ty] {
        case .primitive(let p):
            return p != .str
        case .nominal(let sym, _):
            return sym == symbols.ptrSym || sym == symbols.mutPtrSym
        default:
            return false
        }
    }

    private func checkAssignable(from src: TypeID, to dst: TypeID, at span: SourceSpan) {
        if !isAssignable(from: src, to: dst) {
            diagnostics.error(
                .typeMismatch,
                "cannot assign value of type `\(types.format(src, symbols: symbols))` to expected type `\(types.format(dst, symbols: symbols))`",
                at: span
            )
        }
    }

    // MARK: - Patterns & Match Exhaustiveness

    private func bindPattern(_ patID: PatternID, type: TypeID, isMutable: Bool) {
        let node = currentAST.arena[patID]
        switch node.kind {
        case .path:
            unimplemented("a dotted constant or case pattern", at: node.span)
        case .inoutBinding(let inner):
            unimplemented("an `inout` binding", at: node.span)
            bindPattern(inner, type: type, isMutable: true)
        case .typedMember(_, _, let sub):
            unimplemented("an error-set member pattern", at: node.span)
            bindPattern(sub, type: types.errorType, isMutable: isMutable)
        case .wildcard:
            break
        case .intLiteral:
            checkAssignable(from: types.intLiteralType, to: type, at: node.span)
        case .floatLiteral:
            checkAssignable(from: types.floatLiteralType, to: type, at: node.span)
        case .stringLiteral:
            checkAssignable(from: types.strConstType, to: type, at: node.span)
        case .byteCharLiteral:
            checkAssignable(from: types.uint8Type, to: type, at: node.span)
        case .boolLiteral:
            checkAssignable(from: types.boolType, to: type, at: node.span)
        case .nilLiteral:
            if type != types.errorType {
                if case .optional = types[type] {
                    // ok
                } else {
                    diagnostics.error(.typeMismatch, "`nil` pattern requires an Optional scrutinee, found `\(types.format(type, symbols: symbols))`", at: node.span)
                }
            }
        case .ident(let name), .letBinding(let name):
            bindLocal(name, type: type, isMutable: isMutable)
        case .tuple(let subpats):
            if case .tuple(let elemTys) = types[type] {
                if subpats.count != elemTys.count {
                    diagnostics.error(.typeMismatch, "tuple pattern has \(subpats.count) element(s), expected \(elemTys.count)", at: node.span)
                }
                for (p, t) in zip(subpats, elemTys) {
                    bindPattern(p, type: t, isMutable: isMutable)
                }
            } else {
                if type != types.errorType {
                    diagnostics.error(.typeMismatch, "tuple pattern cannot match non-tuple type `\(types.format(type, symbols: symbols))`", at: node.span)
                }
                for p in subpats { bindPattern(p, type: types.errorType, isMutable: isMutable) }
            }
        case .enumCase(let caseName, let subpats):
            if case .nominal(let sym, let args) = types[type], case .enum(let e) = symbols[sym] {
                if let c = e.cases.first(where: { $0.name == caseName }) {
                    let subst = rules.buildSubstitution(params: e.genericParams, args: args)
                    for (p, payload) in zip(subpats, c.payloads) {
                        bindPattern(p, type: rules.substitute(payload.type, with: subst), isMutable: isMutable)
                    }
                } else {
                    diagnostics.error(.noMember, "enum `\(e.name)` has no case `.\(caseName)`", at: node.span)
                }
            } else {
                for p in subpats { bindPattern(p, type: types.errorType, isMutable: isMutable) }
            }
        case .structPattern(let path, let fields, let hasRest):
            let resolvedSym = resolveTypeSymbol(path: path, span: path.span)
            guard let sym = resolvedSym, case .struct(let s) = symbols[sym] else {
                for f in fields { bindPattern(f.pattern, type: types.errorType, isMutable: isMutable) }
                return
            }
            var args: [TypeArg] = []
            if case .nominal(let tSym, let tArgs) = types[type] {
                if tSym != sym {
                    diagnostics.error(.typeMismatch, "struct pattern `\(s.name)` does not match scrutinee type `\(types.format(type, symbols: symbols))`", at: node.span)
                } else {
                    args = tArgs
                }
            } else if type != types.errorType {
                diagnostics.error(.typeMismatch, "struct pattern `\(s.name)` cannot match type `\(types.format(type, symbols: symbols))`", at: node.span)
            }
            let subst = rules.buildSubstitution(params: s.genericParams, args: args)
            var matchedFields: Set<String> = []
            for fp in fields {
                matchedFields.insert(fp.name)
                if let fInfo = s.fields.first(where: { $0.name == fp.name }) {
                    if !rules.isAccessible(
                        visibility: fInfo.visibility,
                        declFileID: fInfo.declFileID,
                        declModuleID: fInfo.declModuleID,
                        fromFile: currentFile,
                        fromModule: currentModule
                    ) {
                        diagnostics.error(
                            .notVisible,
                            "cannot destructure field `\(fp.name)` of `\(s.name)`: field is \(fInfo.visibility.rawValue)",
                            at: fp.span
                        )
                    }
                    bindPattern(fp.pattern, type: rules.substitute(fInfo.type, with: subst), isMutable: isMutable)
                } else {
                    diagnostics.error(.noMember, "struct `\(s.name)` has no field `\(fp.name)`", at: fp.span)
                }
            }
            if !hasRest {
                let missing = s.fields.map(\.name).filter { !matchedFields.contains($0) }
                if !missing.isEmpty {
                    diagnostics.error(.typeMismatch, "struct pattern `\(s.name)` omits field(s) \(missing.joined(separator: ", ")); use `..` to ignore remaining fields", at: node.span)
                }
            }
        }
    }

    private func isIrrefutablePattern(_ patID: PatternID) -> Bool {
        switch currentAST.arena[patID].kind {
        case .wildcard, .ident, .letBinding:
            return true
        case .tuple(let subpats):
            return subpats.allSatisfy { isIrrefutablePattern($0) }
        case .structPattern(_, let fields, _):
            return fields.allSatisfy { isIrrefutablePattern($0.pattern) }
        default:
            return false
        }
    }

    private func checkMatchExhaustiveness(scrutineeType: TypeID, arms: [MatchArm], at span: SourceSpan) {
        if scrutineeType == types.errorType { return }
        let hasCatchAll = arms.contains { arm in
            if arm.isDefault { return true }
            if arm.guardExpr != nil { return false }
            return arm.patterns.contains { isIrrefutablePattern($0) }
        }
        if hasCatchAll { return }

        switch types[scrutineeType] {
        case .primitive(.bool):
            var sawTrue = false
            var sawFalse = false
            for arm in arms where arm.guardExpr == nil {
                for pID in arm.patterns {
                    if case .boolLiteral(true) = currentAST.arena[pID].kind { sawTrue = true }
                    if case .boolLiteral(false) = currentAST.arena[pID].kind { sawFalse = true }
                }
            }
            if !sawTrue || !sawFalse {
                diagnostics.error(.typeMismatch, "non-exhaustive `match` on `Bool`", at: span)
            }

        case .optional:
            var sawNil = false
            var sawSome = false
            for arm in arms where arm.guardExpr == nil {
                for pID in arm.patterns {
                    switch currentAST.arena[pID].kind {
                    case .nilLiteral: sawNil = true
                    case .letBinding, .ident, .wildcard: sawSome = true
                    case .enumCase("none", _): sawNil = true
                    case .enumCase("some", _): sawSome = true
                    default: break
                    }
                }
            }
            if !sawNil || !sawSome {
                diagnostics.error(.typeMismatch, "non-exhaustive `match` on Optional type `\(types.format(scrutineeType, symbols: symbols))`", at: span)
            }

        case .nominal(let sym, _):
            if case .enum(let e) = symbols[sym] {
                var covered: Set<String> = []
                for arm in arms where arm.guardExpr == nil {
                    for pID in arm.patterns {
                        if case .enumCase(let name, _) = currentAST.arena[pID].kind {
                            covered.insert(name)
                        }
                    }
                }
                let missing = e.cases.map(\.name).filter { !covered.contains($0) }
                if !missing.isEmpty {
                    diagnostics.error(
                        .typeMismatch,
                        "non-exhaustive `match` on enum `\(e.name)`: missing case(s) \(missing.map { ".\($0)" }.joined(separator: ", "))",
                        at: span
                    )
                }
            } else {
                diagnostics.error(.typeMismatch, "non-exhaustive `match` on `\(types.format(scrutineeType, symbols: symbols))`; add a `default:` arm", at: span)
            }

        default:
            diagnostics.error(.typeMismatch, "non-exhaustive `match` on `\(types.format(scrutineeType, symbols: symbols))`; add a `default:` arm", at: span)
        }
    }

    // MARK: - LValue, Addr & Literal Helpers

    private func checkMutableLValue(_ exprID: ExprID, at span: SourceSpan) {
        switch currentAST.arena[exprID].kind {
        case .ident(let name):
            if let local = lookupLocal(name) {
                if !local.isMutable {
                    diagnostics.error(.typeMismatch, "cannot mutate immutable binding `\(name)`", at: span)
                }
                if !mutatedCaptureStack.isEmpty {
                    // Check if `name` is declared outside any active closure
                    for idx in stride(from: scopes.count - 1, through: 0, by: -1) {
                        if scopes[idx][name] != nil {
                            for cIdx in 0..<mutatedCaptureStack.count {
                                if idx < scopeDepthAtClosure[cIdx] {
                                    mutatedCaptureStack[cIdx][name] = span
                                }
                            }
                            break
                        }
                    }
                }
                return
            }
            diagnostics.error(.typeMismatch, "cannot assign to non-mutable identifier `\(name)`", at: span)

        case .selfLower:
            if currentReceiverMode != .inout {
                diagnostics.error(.typeMismatch, "cannot mutate `self` in a non-`inout` method", at: span)
            }

        case .member(let base, let name):
            if let baseTy = exprTypes[currentFile]?[base],
               case .nominal(let sym, _) = types[baseTy],
               case .struct(let s) = symbols[sym],
               let field = s.fields.first(where: { $0.name == name }) {
                if !field.isMutable {
                    diagnostics.error(.typeMismatch, "cannot mutate `let` field `\(name)` of `\(s.name)`", at: span)
                    return
                }
            }
            checkMutableLValue(base, at: currentAST.arena[base].span)

        case .bracketApply(let base, _):
            if let baseTy = exprTypes[currentFile]?[base] {
                switch types[baseTy] {
                case .nominal(let sym, _) where sym == symbols.mutSpanSym:
                    return // MutSpan elements are always mutable
                case .nominal(let sym, _) where sym == symbols.spanSym:
                    diagnostics.error(.typeMismatch, "cannot mutate element through immutable `Span`", at: span)
                    return
                default:
                    break
                }
            }
            checkMutableLValue(base, at: currentAST.arena[base].span)

        default:
            diagnostics.error(.typeMismatch, "expression is not a mutable lvalue", at: span)
        }
    }

    private func checkAddrExpr(path: DottedName, indexExpr: ExprID?, at span: SourceSpan) -> TypeID {
        let targetSym: SymbolID?
        if path.parts.count == 1 {
            targetSym = symbols[currentModule].members[path.parts[0]]
        } else {
            let modKey = path.parts.dropLast().joined(separator: ".")
            let member = path.parts.last!
            targetSym = (fileImports[currentFile]?[modKey] ?? symbols.findModule(fullName: modKey))
                .flatMap { symbols[$0].members[member] }
        }
        guard let sym = targetSym else {
            diagnostics.error(.noMember, "cannot find `static` declaration `\(path.joined)` for `addr(...)`", at: path.span)
            return types.errorType
        }
        checkVisibility(of: sym, name: path.joined, at: path.span)
        var targetTy: TypeID
        var isMutPtr = false
        switch symbols[sym] {
        case .staticVar(let sv):
            targetTy = sv.type
            isMutPtr = sv.isNoInit
        case .const(let cs):
            targetTy = cs.type
        default:
            diagnostics.error(.typeMismatch, "`addr(...)` requires a `static` declaration, found `\(path.joined)`", at: path.span)
            return types.errorType
        }
        if let idx = indexExpr {
            let idxTy = checkExpr(idx, expected: types.intType)
            if idxTy != types.errorType && !types.isInteger(idxTy) {
                diagnostics.error(.typeMismatch, "`addr` index must be an integer", at: currentAST.arena[idx].span)
            }
            if case .array(let elem, _) = types[targetTy] {
                targetTy = elem
            } else {
                diagnostics.error(.typeMismatch, "cannot index non-array static `\(path.joined)` in `addr(...)`", at: span)
            }
        }
        let ptrSym = isMutPtr ? symbols.mutPtrSym : symbols.ptrSym
        return types.intern(.nominal(ptrSym, [.type(targetTy)]))
    }

    /// Decodes the exact byte length of a `b"..."` literal, handling escapes (`\n`, `\xHH`, `\u{...}`).
    private func decodedByteStringLength(_ raw: String) -> Int {
        let bytes = Array(raw.utf8)
        guard bytes.count >= 3, bytes[0] == 0x62, bytes[1] == 0x22, bytes[bytes.count - 1] == 0x22 else {
            return 0
        }
        var count = 0
        var i = 2
        let end = bytes.count - 1
        while i < end {
            if bytes[i] == 0x5C && i + 1 < end { // '\'
                let code = bytes[i + 1]
                if code == 0x78 && i + 3 < end { // \xHH
                    i += 4
                } else if code == 0x75 && i + 2 < end && bytes[i + 2] == 0x7B { // \u{...}
                    i += 3
                    while i < end && bytes[i] != 0x7D { i += 1 }
                    if i < end { i += 1 }
                } else {
                    i += 2
                }
                count += 1
            } else {
                i += 1
                count += 1
            }
        }
        return count
    }

    // MARK: - Helpers

    private func funcType(of f: FuncSymbol, subst: [SymbolID: TypeArg]) -> TypeID {
        types.intern(.function(
            isSendable: false,
            isNoPanic: false,
            isNonescaping: false,
            brands: [],
            params: f.params.map { FnParamType(mode: $0.mode, type: rules.substitute($0.type, with: subst)) },
            capabilities: f.capabilities.map { rules.substitute($0, with: subst) },
            throwsType: f.throwsType.map { rules.substitute($0, with: subst) },
            returnType: rules.substitute(f.returnType, with: subst)
        ))
    }

    private func unwrapOptionalIfNeeded(_ ty: TypeID) -> TypeID {
        if case .optional(let inner) = types[ty] { return inner }
        return ty
    }

    private func unwrapOptionalOrKeep(_ ty: TypeID) -> TypeID {
        if case .optional(let inner) = types[ty] { return inner }
        return ty
    }

    private func pushScope() {
        scopes.append([:])
    }

    private func popScope() {
        _ = scopes.popLast()
    }

    private func bindLocal(_ name: String, type: TypeID, isMutable: Bool) {
        if name == "_" { return }
        if scopes.isEmpty { scopes.append([:]) }
        scopes[scopes.count - 1][name] = (type, isMutable)
    }

    private func localScopeDepth(of name: String) -> Int? {
        for idx in stride(from: scopes.count - 1, through: 0, by: -1) {
            if scopes[idx][name] != nil { return idx }
        }
        return nil
    }

    private func rootIdentName(of exprID: ExprID) -> String? {
        switch currentAST.arena[exprID].kind {
        case .ident(let name): return name
        case .member(let base, _), .bracketApply(let base, _): return rootIdentName(of: base)
        default: return nil
        }
    }

    private func lookupLocal(_ name: String, at span: SourceSpan? = nil) -> (type: TypeID, isMutable: Bool)? {
        for idx in stride(from: scopes.count - 1, through: 0, by: -1) {
            if let entry = scopes[idx][name] {
                if let span, !captureStack.isEmpty {
                    for cIdx in 0..<captureStack.count {
                        if idx < scopeDepthAtClosure[cIdx] {
                            captureStack[cIdx][name] = (entry.type, span)
                        }
                    }
                }
                return entry
            }
        }
        return nil
    }

    // MARK: - Generic Unification, Bounds & Rank-2 Brand Helpers

    private func unifyGeneric(
        pattern: TypeID,
        concrete: TypeID,
        genericParams: Set<SymbolID>,
        subst: inout [SymbolID: TypeArg]
    ) {
        if concrete == types.errorType { return }
        switch (types[pattern], types[concrete]) {
        case (.typeParam(let sym), _) where genericParams.contains(sym):
            if subst[sym] == nil {
                subst[sym] = .type(concrete)
            }
        case (.optional(let pInner), .optional(let cInner)):
            unifyGeneric(pattern: pInner, concrete: cInner, genericParams: genericParams, subst: &subst)
        case (.array(let pElem, let pCount), .array(let cElem, let cCount)):
            unifyGeneric(pattern: pElem, concrete: cElem, genericParams: genericParams, subst: &subst)
            if case .param(let cSym) = pCount, genericParams.contains(cSym), subst[cSym] == nil {
                subst[cSym] = .const(cCount)
            }
        case (.tuple(let ps), .tuple(let cs)) where ps.count == cs.count:
            for (p, c) in zip(ps, cs) {
                unifyGeneric(pattern: p, concrete: c, genericParams: genericParams, subst: &subst)
            }
        case (.nominal(let s1, let a1), .nominal(let s2, let a2)) where s1 == s2 && a1.count == a2.count:
            for (x, y) in zip(a1, a2) {
                switch (x, y) {
                case (.type(let t1), .type(let t2)):
                    unifyGeneric(pattern: t1, concrete: t2, genericParams: genericParams, subst: &subst)
                case (.const(.param(let cSym)), .const(let cv)) where genericParams.contains(cSym):
                    if subst[cSym] == nil { subst[cSym] = .const(cv) }
                default:
                    break
                }
            }
        default:
            break
        }
    }

    private func verifyGenericBounds(params: [GenericParamInfo], subst: [SymbolID: TypeArg], at span: SourceSpan) {
        for p in params {
            guard case .type(let bounds) = p.kind, !bounds.isEmpty else { continue }
            guard case .type(let argTy) = subst[p.symbol] else { continue }
            for b in bounds {
                if case .nominal(let protoSym, _) = types[b] {
                    if !rules.conforms(argTy, to: protoSym, typeParamBounds: typeParamBounds) {
                        diagnostics.error(
                            .typeMismatch,
                            "type `\(types.format(argTy, symbols: symbols))` does not conform to protocol `\(symbols.name(of: protoSym))`",
                            at: span
                        )
                    }
                }
            }
        }
    }

    private func collectBrandSymbols(in typeIDs: [TypeID]) -> [SymbolID] {
        var result: [SymbolID] = []
        func walk(_ ty: TypeID) {
            switch types[ty] {
            case .typeParam(let sym):
                if case .genericTypeParam(_, let isBrand) = symbols[sym], isBrand {
                    result.append(sym)
                }
            case .nominal(_, let args):
                for a in args { if case .type(let t) = a { walk(t) } }
            case .array(let e, _): walk(e)
            case .optional(let i): walk(i)
            case .tuple(let es): es.forEach(walk)
            case .function(_, _, _, _, let ps, let cs, let th, let r):
                ps.forEach { walk($0.type) }
                cs.forEach(walk)
                if let th { walk(th) }
                walk(r)
            default: break
            }
        }
        typeIDs.forEach(walk)
        return result
    }

    private func typeContainsAnySymbol(_ ty: TypeID, in set: Set<SymbolID>) -> Bool {
        switch types[ty] {
        case .typeParam(let sym): return set.contains(sym)
        case .assocType(let base, _, _): return typeContainsAnySymbol(base, in: set)
        case .nominal(_, let args):
            return args.contains { arg in
                switch arg {
                case .type(let t): return typeContainsAnySymbol(t, in: set)
                case .const(.param(let s)): return set.contains(s)
                case .const: return false
                }
            }
        case .array(let e, let c):
            if case .param(let s) = c, set.contains(s) { return true }
            return typeContainsAnySymbol(e, in: set)
        case .optional(let i): return typeContainsAnySymbol(i, in: set)
        case .tuple(let es): return es.contains { typeContainsAnySymbol($0, in: set) }
        case .function(_, _, _, _, let ps, let cs, let th, let r):
            return ps.contains { typeContainsAnySymbol($0.type, in: set) }
                || cs.contains { typeContainsAnySymbol($0, in: set) }
                || (th.map { typeContainsAnySymbol($0, in: set) } ?? false)
                || typeContainsAnySymbol(r, in: set)
        default: return false
        }
    }
}
