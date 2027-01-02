import VestraCore
import VestraDiagnostics
import VestraSyntax

// Module registration, imports, forbids, signatures, members and extensions.
extension TypeChecker {
    // MARK: - Pass 1: Module Registration & Declaration Collection

    func registerFile(_ ast: SourceFileAST, isLibrary: Bool) {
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

        var seenAttributes: Set<SourceSpan> = []
        for attribute in ast.allAttributes where seenAttributes.insert(attribute.span).inserted {
            if Attributes.unchecked.contains(attribute.name) {
                unimplemented("`@\(attribute.name)`", at: attribute.span)
            }
        }

        for declID in ast.declarations {
            collectTopLevelDecl(declID, in: ast, moduleID: modID)
        }
    }

    func registerTopLevel(
        _ sym: SymbolID,
        named name: String,
        in moduleID: ModuleID,
        attrs: [Attribute],
        at span: SourceSpan
    ) {
        // `@when` has already removed what it leaves out (§10).
        if symbols[moduleID].members[name] != nil {
            diagnostics.error(.typeMismatch, "duplicate declaration of `\(name)` in module `\(symbols[moduleID].fullName)`", at: span)
            return
        }
        symbols.register(sym, named: name, in: moduleID)
    }

    /// For syntax the parser reads but the checker does not yet check. Every such
    /// construct is rejected rather than silently accepted.
    func unimplemented(_ what: String, at span: SourceSpan) {
        diagnostics.error(.unimplemented, "\(what) is not yet checked by this compiler", at: span)
    }

    func collectTopLevelDecl(_ declID: DeclID, in ast: SourceFileAST, moduleID: ModuleID) {
        let node = ast.arena[declID]
        switch node.kind {
        case .typeAlias(let alias):
            var sym = TypeAliasSymbol(
                name: alias.name, visibility: alias.visibility, declFileID: ast.fileID, declModuleID: moduleID, decl: alias)
            sym.genericParams = collectGenericParamSymbols(alias.generics)
            let id = symbols.addSymbol(.typeAlias(sym))
            registerTopLevel(id, named: alias.name, in: moduleID, attrs: alias.attributes, at: alias.span)
            declSymbols[ast.fileID]?[declID] = id

        case .moduleAsm:
            break  // checked with the bodies

        case .struct(let s):
            var sym = StructSymbol(
                name: s.name,
                visibility: s.visibility,
                // A capability struct is implicitly `unique` (§5.2).
                modifiers: s.modifiers.contains(.capability) && !s.modifiers.contains(.unique) ? s.modifiers + [.unique] : s.modifiers,
                attributes: s.attributes,
                declFileID: ast.fileID,
                declModuleID: moduleID,
                span: s.span
            )
            sym.genericParams = collectGenericParamSymbols(s.generics)
            let id = symbols.addSymbol(.struct(sym))
            if s.modifiers.contains(.capability) { symbols.markStructCapability(id) }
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
            sym.isVariadic = fn.isVariadic
            sym.isOpaque = fn.isOpaque
            sym.isForeign = fn.body == nil && !fn.isOpaque && fn.attributes.contains { $0.name == "extern" }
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
            var sym = StaticSymbol(
                name: st.name,
                visibility: st.visibility,
                isNoInit: st.attributes.contains { $0.name == "noinit" },
                declFileID: ast.fileID,
                declModuleID: moduleID,
                span: st.span,
                type: types.errorType
            )
            sym.isThreadLocal = st.attributes.contains { $0.name == "thread_local" }
            sym.isExtern = st.attributes.contains { $0.name == "extern" }
            sym.isOpaque = ast.isInterface && !sym.isExtern
            sym.isWeak = sym.isExtern && st.attributes.contains { $0.name == "weak" }
            let id = symbols.addSymbol(.staticVar(sym))
            registerTopLevel(id, named: st.name, in: moduleID, attrs: st.attributes, at: st.span)
            declSymbols[ast.fileID]?[declID] = id

        case .extension, .derive, .comptimeBlock:
            break
        }
    }

    func collectGenericParamSymbols(_ params: [GenericParam]) -> [GenericParamInfo] {
        params.map { p in
            switch p.kind {
            case .type(let name, _):
                let sym = symbols.addSymbol(.genericTypeParam(name: name, isBrand: false))
                return GenericParamInfo(symbol: sym, name: name, kind: .type(bounds: []))
            case .constant(let name, _):
                let sym = symbols.addSymbol(.genericConstParam(name: name, type: types.intType))
                return GenericParamInfo(symbol: sym, name: name, kind: .constant(types.intType))
            case .errorSet(let name, _):
                let sym = symbols.addSymbol(.genericTypeParam(name: name, isBrand: false))
                errorSetParams.insert(sym)
                return GenericParamInfo(symbol: sym, name: name, kind: .errorSet(bounds: []))

            case .capabilityRow(let name, let bound):
                let sym = symbols.addSymbol(.capabilityRowParam(name: name))
                return GenericParamInfo(symbol: sym, name: name, kind: .capabilityRow(bounds: []))
            }
        }
    }

    // MARK: - Pass 2: Imports, Forbids, Signatures, Members & Extensions

    func resolveImports(for ast: SourceFileAST) {
        currentFile = ast.fileID
        currentModule = fileModules[ast.fileID]!
        currentAST = ast
        var map: [String: ModuleID] = [:]
        var shortNames: [String: [String]] = [:]
        var fullNames: Set<String> = []
        func isFalse(_ gate: Attribute) -> Bool { gate.args.count == 1 && evalGate(gate.args[0].expr) == false }
        let fileIsOut = ast.fileGates.contains(where: isFalse)
        /// What the file would import under its own configuration: its `forbid`
        /// covers the module on every target, so its names are still found (§8.4).
        var ownImports: [String: ModuleID] = [:]
        for imp in ast.imports {
            validateWhenAttributes(imp.attributes)
            // An import gated out by `@when` is not looked for (§10).
            if imp.attributes.contains(where: isFalse) { continue }
            if fileIsOut {
                if let found = symbols.findModule(fullName: imp.path.joined) {
                    ownImports[imp.path.parts.last ?? imp.path.joined] = found
                    ownImports[imp.path.joined] = found
                }
                continue
            }
            let full = imp.path.joined
            if let package = build.packages[ast.fileID], let first = imp.path.parts.first,
               first != package.name && !package.dependencies.contains(first) {
                diagnostics.error(.closedModule, "package `\(first)` is not listed in the `[dependencies]` of `\(package.name)` (§13.2)", at: imp.span)
                continue
            }
            if let modID = symbols.findModule(fullName: full) {
                let short = imp.path.parts.last ?? full
                map[short] = modID
                map[full] = modID
                fullNames.insert(full)
                if shortNames[short]?.contains(full) != true { shortNames[short, default: []].append(full) }
            } else {
                diagnostics.error(.noMember, "cannot find module `\(full)`", at: imp.span)
            }
        }
        // A full name is never ambiguous.
        ambiguousImports[ast.fileID] = shortNames.filter { $0.value.count > 1 && !fullNames.contains($0.key) }
        for (short, modules) in shortNames where fullNames.contains(short) && modules.count > 1 {
            map[short] = symbols.findModule(fullName: short)
        }
        fileImports[ast.fileID] = map

        var forbidden: Set<TypeID> = []
        if fileIsOut { fileImports[ast.fileID] = ownImports }
        let said = diagnostics.diagnostics.count
        for f in ast.forbids {
            for capExpr in f.capabilities {
                let capTy = resolveType(capExpr)
                if capTy != types.errorType {
                    forbidden.insert(capTy)
                }
            }
        }
        // A file that is not here may name what is not here either; it is checked
        // under a configuration that has it.
        if fileIsOut {
            diagnostics.truncate(to: said)
            fileImports[ast.fileID] = [:]
        }
        for name in build.packages[ast.fileID]?.forbid ?? [] {
            let declared = symbols.modules.compactMap { $0.members[name] }.first { (id: SymbolID) -> Bool in
                if case .struct(let s) = symbols[id] { return s.modifiers.contains(.capability) }
                return false
            }
            if let capability = symbols.builtinCapabilities[name] ?? declared {
                forbidden.insert(types.intern(.nominal(capability, [])))
            } else {
                diagnostics.error(.noMember, "`forbid` in the manifest names no capability `\(name)` (§8.4)", at: ast.moduleName?.span)
            }
        }
        fileForbids[ast.fileID] = forbidden
        moduleForbids[currentModule, default: []].formUnion(forbidden)
    }

    /// The module an import of this file gives `name`.
    func importedModule(_ name: String, at span: SourceSpan) -> ModuleID? {
        if let modules = ambiguousImports[currentFile]?[name] {
            diagnostics.error(.noMember, "`\(name)` could be \(modules.map { "`\($0)`" }.joined(separator: " or ")): use the full name (§10)", at: span)
        }
        return fileImports[currentFile]?[name]
    }

    /// Runs `check` now, or once the declarations have all been resolved, with
    /// the scope it was asked in.
    func afterDeclarations(_ check: @escaping () -> Void) {
        guard isResolvingDeclarations else { return check() }
        let file = currentFile, module = currentModule, ast = currentAST, selfType = currentSelfType
        let scope = genericScope, bounds = typeParamBounds
        let projections = rules.projectionBounds, pins = rules.projectionPins
        deferredChecks.append { [unowned self] in
            let outer = (currentFile, currentModule, currentAST, currentSelfType, genericScope)
            defer { (currentFile, currentModule, currentAST, currentSelfType, genericScope) = outer }
            currentFile = file
            currentModule = module
            currentAST = ast
            currentSelfType = selfType
            genericScope = scope
            let savedBounds = typeParamBounds
            let savedProjections = rules.projectionBounds, savedPins = rules.projectionPins
            typeParamBounds.merge(bounds) { _, new in new }
            rules.projectionBounds.merge(projections) { _, new in new }
            rules.projectionPins.merge(pins) { _, new in new }
            check()
            typeParamBounds = savedBounds
            rules.projectionBounds = savedProjections
            rules.projectionPins = savedPins
        }
    }

    /// Literals, operators and names of constants already typed.
    private func isReadableAlone(_ expr: ExprID) -> Bool {
        switch currentAST.arena[expr].kind {
        case .intLiteral, .floatLiteral, .boolLiteral, .stringLiteral: return true
        case .unary(_, let operand): return isReadableAlone(operand)
        case .binary(_, let lhs, let rhs): return isReadableAlone(lhs) && isReadableAlone(rhs)
        case .ident(let name):
            guard let sym = symbols[currentModule].members[name] else { return false }
            resolveConst(sym)
            guard !resolvingConsts.contains(sym), case .const(let c) = symbols[sym] else { return false }
            return c.type != types.errorType && pendingConstTypes[sym] == nil
        default: return false
        }
    }

    /// The type of a constant that was left until signatures were known.
    func resolvePendingConst(_ symbol: SymbolID, at span: SourceSpan) {
        if typingConsts.contains(symbol) {
            constCycles.append((symbol, span))
            return
        }
        guard let resolve = pendingConstTypes[symbol] else { return }
        typingConsts.insert(symbol)
        resolve()
        typingConsts.remove(symbol)
        pendingConstTypes[symbol] = nil
    }

    /// Creates the associated `const`s of a file's types, and leaves every
    /// `const` of the file to be resolved when something first asks for it.
    func declareConsts(in ast: SourceFileAST) {
        currentFile = ast.fileID
        currentModule = fileModules[ast.fileID]!
        currentAST = ast
        for declID in ast.declarations {
            guard let symID = declSymbols[ast.fileID]?[declID] else { continue }
            switch ast.arena[declID].kind {
            case .const(let c):
                deferConst(c, symID: symID, owner: nil)
            case .struct(let s):
                let decls = s.members.compactMap { member -> DeclID? in
                    if case .decl(let id) = member { return id }
                    return nil
                }
                guard case .struct(var sym) = symbols[symID] else { continue }
                sym.consts = declareAssocConsts(decls, owner: symID)
                symbols.updateSymbol(symID) { $0 = .struct(sym) }
            case .enum(let e):
                let decls = e.members.compactMap { member -> DeclID? in
                    if case .decl(let id) = member { return id }
                    return nil
                }
                guard case .enum(var sym) = symbols[symID] else { continue }
                sym.consts = declareAssocConsts(decls, owner: symID)
                symbols.updateSymbol(symID) { $0 = .enum(sym) }
            default:
                break
            }
        }
    }

    /// The `const`s an extension adds to its type. They are declared with the
    /// type's own, so that a field or a signature may name one.
    func declareExtensionConsts(in ast: SourceFileAST) {
        currentFile = ast.fileID
        currentModule = fileModules[ast.fileID]!
        currentAST = ast
        for declID in ast.declarations {
            guard case .extension(let ext) = ast.arena[declID].kind else { continue }
            let decls = ext.members.compactMap { member -> DeclID? in
                guard case .decl(let id) = member, case .const = ast.arena[id].kind else { return nil }
                return id
            }
            guard !decls.isEmpty else { continue }
            // The header is resolved again with the extension, and reported there.
            let reported = diagnostics.diagnostics.count
            let savedGen = pushExtensionGenericScope(for: ext.targetType)
            let target = resolveType(ext.targetType)
            genericScope = savedGen
            diagnostics.truncate(to: reported)

            var owner: SymbolID? = nil
            if case .nominal(let sym, _) = types[target] {
                switch symbols[sym] {
                case .struct, .enum: owner = sym
                default: break
                }
            }
            var isConditional = !ext.whereClause.isEmpty
            for parameter in ext.generics {
                switch parameter.kind {
                case .type(_, let bound): isConditional = isConditional || bound != nil
                default: break
                }
            }
            guard let owner, !isConditional else {
                diagnostics.error(
                    .unimplemented,
                    "a `const` is supported only in an extension of a `struct` or `enum` that has no bounds or `where`",
                    at: ext.span)
                continue
            }
            for decl in decls {
                guard case .const(let c) = ast.arena[decl].kind else { continue }
                if hasMember(c.name, of: owner) {
                    diagnostics.error(.typeMismatch, "a second member named `\(c.name)`: there is no overloading", at: c.span)
                    continue
                }
                let added = declareAssocConsts([decl], owner: owner)
                symbols.updateSymbol(owner) { kind in
                    switch kind {
                    case .struct(var s):
                        s.consts.merge(added) { $1 }
                        kind = .struct(s)
                    case .enum(var e):
                        e.consts.merge(added) { $1 }
                        kind = .enum(e)
                    default: break
                    }
                }
            }
        }
    }

    private func declareAssocConsts(_ decls: [DeclID], owner: SymbolID) -> [String: SymbolID] {
        var consts: [String: SymbolID] = [:]
        for declID in decls {
            guard case .const(let c) = currentAST.arena[declID].kind else { continue }
            let id = symbols.addSymbol(.const(ConstSymbol(
                name: c.name,
                visibility: c.visibility,
                declFileID: currentFile,
                declModuleID: currentModule,
                span: c.span,
                type: types.intType
            )))
            consts[c.name] = id
            assocConstDecls[id] = (currentFile, declID)
            deferConst(c, symID: id, owner: owner)
        }
        return consts
    }

    private func deferConst(_ c: ConstDecl, symID: SymbolID, owner: SymbolID?) {
        let file = currentFile, module = currentModule, ast = currentAST
        unresolvedConsts[symID] = { [unowned self] in
            let outer = (currentFile, currentModule, currentAST, currentSelfType, genericScope, scopes)
            defer { (currentFile, currentModule, currentAST, currentSelfType, genericScope, scopes) = outer }
            (currentFile, currentModule, currentAST, currentSelfType, genericScope, scopes) = (file, module, ast, nil, [:], [])
            if let owner {
                // An associated `const` sees its type's parameters and `Self`.
                let params: [GenericParamInfo]
                switch symbols[owner] {
                case .struct(let s): params = s.genericParams
                case .enum(let e): params = e.genericParams
                default: params = []
                }
                _ = pushGenericScope(params)
                currentSelfType = nominalSelfType(symID: owner, genericParams: params)
                resolveDeclaredConst(c, symID: symID)
                // What is not a plain number is worked out from where it is written.
                if case .const(let found) = symbols[symID], found.value == nil { symbolDecls[symID] = assocConstDecls[symID] }
            } else {
                resolveDeclaredConst(c, symID: symID)
            }
        }
    }

    /// Gives a `const` its type and value, if nothing has yet. One asked for
    /// while it is being resolved is left as it is: it depends on itself.
    func resolveConst(_ symbol: SymbolID) {
        guard let resolve = unresolvedConsts.removeValue(forKey: symbol) else { return }
        resolvingConsts.insert(symbol)
        resolve()
        resolvingConsts.remove(symbol)
    }

    private func resolveDeclaredConst(_ c: ConstDecl, symID: SymbolID) {
        let annotated = c.type.map { resolveType($0) }
        let val = evalConstExpr(c.value, as: annotated)
        // A call or a construction has a type only once the signatures do.
        let isLate = annotated == nil && !isReadableAlone(c.value)
        let ty = annotated ?? (isLate ? types.errorType : types.defaultLiteralType(checkExpr(c.value, expected: nil)))
        symbols.updateSymbol(symID) { kind in
            if case .const(var cs) = kind {
                cs.type = ty
                cs.value = val
                kind = .const(cs)
            }
        }
        guard isLate else { return }
        let value = c.value, file = currentFile, module = currentModule, ast = currentAST
        let selfType = currentSelfType, generics = genericScope
        pendingConstTypes[symID] = { [unowned self] in
            let outer = (currentFile, currentModule, currentAST, currentSelfType, genericScope, scopes)
            defer { (currentFile, currentModule, currentAST, currentSelfType, genericScope, scopes) = outer }
            (currentFile, currentModule, currentAST, currentSelfType, genericScope, scopes) = (file, module, ast, selfType, generics, [])
            let wasComptime = isInComptimeContext
            isInComptimeContext = true
            defer { isInComptimeContext = wasComptime }
            // The body pass checks the value again, and reports on it.
            let reported = diagnostics.diagnostics.count
            let found = types.defaultLiteralType(checkExpr(value, expected: nil))
            diagnostics.truncate(to: reported)
            symbols.updateSymbol(symID) { kind in
                if case .const(var cs) = kind {
                    cs.type = found
                    kind = .const(cs)
                }
            }
        }
        constOrder.append(symID)
    }

    func resolveDeclarations(in ast: SourceFileAST) {
        currentFile = ast.fileID
        currentModule = fileModules[ast.fileID]!
        currentAST = ast
        genericScope = [:]

        // Resolve this file's consts that nothing has asked for yet, in the order written.
        for declID in ast.declarations {
            if case .const = ast.arena[declID].kind,
               let symID = declSymbols[ast.fileID]?[declID] {
                resolveConst(symID)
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
                // After every type, so that one written first adds its members all the same.
                pendingExtensions.append((currentFile, currentModule, currentAST, ext))

            case .derive(let d):
                // After every type and protocol, wherever they are written.
                pendingDerives.append((currentFile, currentModule, currentAST, d))

            case .const, .comptimeBlock, .typeAlias, .moduleAsm:
                break
            }
        }
    }

    func resolveGenericParamTypes(_ astParams: [GenericParam], info: inout [GenericParamInfo]) {
        for i in 0..<min(astParams.count, info.count) {
            switch astParams[i].kind {
            case .constant(_, let tyExpr):
                let declared = resolveType(tyExpr)
                if types.isFloat(declared) || declared == types.strType {
                    diagnostics.error(.typeMismatch, "a `const` parameter may not be a `\(types.format(declared, symbols: symbols))` (§7.2)", at: currentAST.arena[tyExpr].span)
                }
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
                        bounds = parts.map { resolveBound($0) }
                    } else {
                        bounds = [resolveBound(bExpr)]
                    }
                }
                let sym = info[i].symbol
                info[i] = GenericParamInfo(symbol: sym, name: info[i].name, kind: .type(bounds: bounds))
                typeParamBounds[sym] = bounds
            case .capabilityRow(_, let boundExpr):
                let bounds = resolveBounds(boundExpr)
                typeParamBounds[info[i].symbol] = bounds
                info[i] = GenericParamInfo(symbol: info[i].symbol, name: info[i].name, kind: .capabilityRow(bounds: bounds))
            case .errorSet(_, let boundExpr):
                let bounds = resolveBounds(boundExpr)
                typeParamBounds[info[i].symbol] = bounds
                info[i] = GenericParamInfo(symbol: info[i].symbol, name: info[i].name, kind: .errorSet(bounds: bounds))
            }
        }
    }

    /// The bounds of a type parameter, which may be a function type (§7.2).
    func resolveTypeBounds(_ expr: TypeExprID?) -> [TypeID] {
        guard let expr else { return [] }
        if case .composition(let parts) = currentAST.arena[expr].kind {
            return parts.map { resolveBound($0) }
        }
        return [resolveBound(expr)]
    }

    func resolveBounds(_ expr: TypeExprID?) -> [TypeID] {
        guard let expr else { return [] }
        if case .composition(let parts) = currentAST.arena[expr].kind {
            return parts.map { resolveType($0) }
        }
        return [resolveType(expr)]
    }

    func pushGenericScope(_ params: [GenericParamInfo]) -> [String: SymbolID] {
        let saved = genericScope
        for p in params {
            genericScope[p.name] = p.symbol
        }
        return saved
    }

    func resolveStructDecl(_ s: StructDecl, symID: SymbolID) {
        guard case .struct(var sym) = symbols[symID] else { return }
        for attribute in s.attributes where attribute.name == "threadbound" { handledThreadbound.insert(attribute.span) }
        // A bound may name its own parameter or a sibling.
        let savedGen = pushGenericScope(sym.genericParams)
        resolveGenericParamTypes(s.generics, info: &sym.genericParams)
        var outer = EnclosingConstraints()
        sym.wherePredicates = applyWhere(s.whereClause, to: &sym.genericParams, enclosing: &outer, at: s.span)
        let savedSelf = currentSelfType
        currentSelfType = nominalSelfType(symID: symID, genericParams: sym.genericParams)

        var fields: [FieldInfo] = []
        var methods: [String: SymbolID] = [:]
        var staticMethods: [String: SymbolID] = [:]
        var consts: [String: SymbolID] = [:]
        var hasDeinit = false

        // Resolve associated `const`s first so `Self.C` works in fields and method signatures.
        consts = sym.consts
        for member in s.members {
            if case .decl(let mDeclID) = member, case .const(let c) = currentAST.arena[mDeclID].kind,
               let cSym = consts[c.name] {
                resolveConst(cSym)
            }
        }

        for member in s.members {
            switch member {
            case .field(let f):
                for attribute in f.attributes where attribute.name == "when" {
                    diagnostics.error(.typeMismatch, "`@when` gates declarations, not fields (§10)", at: attribute.span)
                }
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
            case .deinit(let attributes, _, _, _):
                hasDeinit = true
                sym.isDeinitNoPanic = attributes.contains { $0.name == "nopanic" }
                sym.deinitWithout = resolveWithout(attributes)
                sym.isDeinitNoFloat = build.noFloat || attributes.contains { $0.name == "nofp" }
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
                case .const:
                    break
                default:
                    break
                }
            }
        }

        currentSelfType = savedSelf
        genericScope = savedGen

        for index in fields.indices { fields[index].bits = bitWidth(of: fields[index]) }
        sym.fields = fields
        sym.methods = methods
        sym.staticMethods = staticMethods
        sym.consts = consts
        sym.hasDeinit = hasDeinit
        checkNoLinearDeinit(sym.modifiers, hasDeinit: hasDeinit, at: s.span)
        applyRepr(s.attributes, to: &sym, at: s.span)
        symbols.updateSymbol(symID) { $0 = .struct(sym) }
        unresolvedShapes.remove(symID)
    }

    /// §6.3: `C`, `packed`, `packed(N)` and `union` each choose a layout, and a struct
    /// has at most one; `align(N)` may be added to any.
    private func applyRepr(_ attributes: [Attribute], to sym: inout StructSymbol, at span: SourceSpan) {
        var layouts = 0
        for attribute in attributes where attribute.name == "repr" {
            if attribute.args.isEmpty {
                diagnostics.error(.typeMismatch, "`@repr` names a layout or an alignment (§6.3)", at: attribute.span)
            }
            for argument in attribute.args {
                switch currentAST.arena[argument.expr].kind {
                case .ident("C"): sym.isC = true; layouts += 1
                case .ident("union"): sym.isUnion = true; layouts += 1
                case .ident("packed"): sym.isPacked = true; layouts += 1
                case .call(let callee, let args) where args.count == 1:
                    guard case .ident(let what) = currentAST.arena[callee].kind, what == "packed" || what == "align" else { break }
                    if what == "packed" { sym.isPacked = true; layouts += 1 }
                    guard let n = reprBytes(args[0].expr, of: what, at: argument.span) else { break }
                    if what == "packed" { sym.packLimit = Int(n) } else { sym.minAlign = max(sym.minAlign, Int(n)) }
                default: break
                }
            }
        }
        if layouts > 1 {
            diagnostics.error(.typeMismatch, "a struct has at most one of `C`, `packed`, `packed(N)` and `union` (§6.3)", at: span)
        }
    }

    /// The `N` of `packed(N)` or `align(N)`, which may be found by reflection.
    func reprBytes(_ expr: ExprID, of what: String, at span: SourceSpan) -> Int64? {
        let reported = diagnostics.diagnostics.count
        _ = checkExpr(expr, expected: types.intType)
        if case .int(let n) = evalConstExpr(expr) {
            if n > 0, n & (n - 1) == 0 { return Int64(n) }
        } else if diagnostics.diagnostics.count == reported {
            unfoldedLengths.append((currentFile, expr))
        }
        diagnostics.error(.typeMismatch, "`@repr(\(what)(N))` needs a constant power of two (§6.3)", at: span)
        return nil
    }

    /// A `linear` type is consumed explicitly and has no `deinit` (§5.5).
    func hasMember(_ name: String, of symbol: SymbolID) -> Bool {
        switch symbols[symbol] {
        case .struct(let s):
            return s.methods[name] != nil || s.staticMethods[name] != nil || s.consts[name] != nil || s.fields.contains { $0.name == name }
        case .enum(let e):
            return e.methods[name] != nil || e.staticMethods[name] != nil || e.consts[name] != nil || e.cases.contains { $0.name == name }
        default:
            return false
        }
    }

    func checkNoLinearDeinit(_ modifiers: [StructModifier], hasDeinit: Bool, at span: SourceSpan) {
        // Its life may be shortened to its last use, which must not be observable.
        if hasDeinit && modifiers.contains(.nonescaping) {
            diagnostics.error(.typeMismatch, "a `nonescaping` type has no `deinit` (§5.4)", at: span)
        }
        if hasDeinit && modifiers.contains(.linear) {
            diagnostics.error(.typeMismatch, "a `linear` type has no `deinit` (§5.5)", at: span)
        }
    }

    func resolveEnumDecl(_ e: EnumDecl, symID: SymbolID) {
        guard case .enum(var sym) = symbols[symID] else { return }
        for attribute in e.attributes where attribute.name == "threadbound" { handledThreadbound.insert(attribute.span) }
        // A bound may name its own parameter or a sibling.
        let savedGen = pushGenericScope(sym.genericParams)
        resolveGenericParamTypes(e.generics, info: &sym.genericParams)
        var outer = EnclosingConstraints()
        sym.wherePredicates = applyWhere(e.whereClause, to: &sym.genericParams, enclosing: &outer, at: e.span)
        let savedSelf = currentSelfType
        currentSelfType = nominalSelfType(symID: symID, genericParams: sym.genericParams)

        sym.rawType = e.rawType.map { resolveType($0) }
        var cases: [EnumCaseInfo] = []
        var methods: [String: SymbolID] = [:]
        var staticMethods: [String: SymbolID] = [:]
        var consts: [String: SymbolID] = [:]
        var nextRawValue: ConstArgValue? = .int(0)

        // Resolve associated `const`s first so `Self.C` works in cases and method signatures.
        consts = sym.consts
        for member in e.members {
            if case .decl(let mDeclID) = member, case .const(let c) = currentAST.arena[mDeclID].kind,
               let cSym = consts[c.name] {
                resolveConst(cSym)
            }
        }

        for member in e.members {
            switch member {
            case .case(let c):
                let payloads = c.payloads.map { ($0.label, resolveType($0.type)) }
                // §6.2: every case of a raw type states its value. One that does not is
                // still counted on, so that it alone is reported.
                var rv = c.rawValue.flatMap { written -> ConstArgValue? in
                    if let raw = sym.rawType, isWide(raw) { return currentAST.flatMap { WideLiteral(written, in: $0)?.twosComplement } }
                    return evalConstExpr(written, as: sym.rawType)
                }
                if let written = c.rawValue, rv == nil, let raw = sym.rawType, !isWide(raw) {
                    diagnostics.error(.typeMismatch, "a raw value is a constant that fits its raw type (§6.2)", at: currentAST.arena[written].span)
                }
                if c.rawValue == nil, sym.rawType != nil {
                    diagnostics.error(.typeMismatch, "`\(c.name)` states no raw value: every case of an enum with a raw type has one (§6.2)", at: c.span)
                    rv = nextRawValue
                }
                nextRawValue = rv.flatMap {
                    switch $0 {
                    case .int(let v): return v < .max ? .int(v + 1) : .uint(UInt64(v) + 1)
                    case .uint(let v): return v < .max ? .uint(v + 1) : nil
                    default: return nil
                    }
                }
                cases.append(EnumCaseInfo(name: c.name, payloads: payloads, rawValue: rv, span: c.span))
            case .deinit(let attributes, _, _, _):
                sym.hasDeinit = true
                sym.isDeinitNoPanic = attributes.contains { $0.name == "nopanic" }
                sym.deinitWithout = resolveWithout(attributes)
                sym.isDeinitNoFloat = build.noFloat || attributes.contains { $0.name == "nofp" }
                checkNoLinearDeinit(sym.modifiers, hasDeinit: true, at: e.span)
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
                case .const:
                    break
                default:
                    break
                }
            }
        }

        currentSelfType = savedSelf
        genericScope = savedGen

        // §7.3: a case is a member, so nothing else of the type has its name.
        for one in cases where methods[one.name] != nil || staticMethods[one.name] != nil || consts[one.name] != nil {
            diagnostics.error(.duplicateMember, "`\(sym.name)` already has a member `\(one.name)` (§7.3)", at: one.span)
        }

        sym.cases = cases
        sym.methods = methods
        sym.staticMethods = staticMethods
        sym.consts = consts
        symbols.updateSymbol(symID) { $0 = .enum(sym) }
        unresolvedShapes.remove(symID)
    }

    private func isWide(_ type: TypeID) -> Bool {
        if case .primitive(let p) = types[type] { return p == .int128 || p == .uint128 }
        return false
    }

    func resolveProtocolDecl(_ p: ProtocolDecl, symID: SymbolID) {
        guard case .protocol(var sym) = symbols[symID] else { return }
        // A bound may name its own parameter or a sibling.
        let savedGen = pushGenericScope(sym.genericParams)
        resolveGenericParamTypes(p.generics, info: &sym.genericParams)
        let savedSelf = currentSelfType
        let savedAssoc = protocolAssocScope
        let protoSelf = nominalSelfType(symID: symID, genericParams: sym.genericParams)
        currentSelfType = protoSelf
        let savedProjections = assumeSelfConforms()
        defer { rules.projectionBounds = savedProjections }

        sym.superProtocols = p.superProtocols.map { resolveType($0) }

        // First collect associated type names so protocol method signatures can reference them.
        for member in p.members {
            switch member {
            case .assocType(_, _, let span), .assocRow(_, _, let span), .assocSet(_, _, let span):
                let name: String
                switch member {
                case .assocType(let n, _, _), .assocRow(let n, _, _), .assocSet(let n, _, _): name = n
                default: continue
                }
                if sym.assocTypes[name] != nil || sym.assocRows[name] != nil || sym.assocSets[name] != nil {
                    diagnostics.error(.duplicateMember, "`\(p.name)` already has a member `\(name)` (§7.3)", at: span)
                    continue
                }
                if case .assocRow(_, let bound, _) = member {
                    sym.assocRows[name] = resolveBounds(bound)
                    protocolAssocScope[name] = (symID, protoSelf)
                } else if case .assocSet(_, let bound, _) = member {
                    sym.assocSets[name] = resolveBounds(bound)
                    protocolAssocScope[name] = (symID, protoSelf)
                }
            default:
                break
            }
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
        symbols.updateSymbol(symID) { $0 = .protocol(sym) }

        for member in p.members {
            switch member {
            case .decl(let mDeclID):
                if case .function(let fn) = currentAST.arena[mDeclID].kind {
                    let mSymID = createAndResolveMethod(fn, ownerType: symID)
                    declSymbols[currentFile]?[mDeclID] = mSymID
                    if sym.methods[fn.name] != nil || sym.assocTypes[fn.name] != nil || sym.assocRows[fn.name] != nil
                        || sym.assocSets[fn.name] != nil {
                        diagnostics.error(.duplicateMember, "`\(p.name)` already has a member `\(fn.name)` (§7.3)", at: fn.span)
                    }
                    sym.methods[fn.name] = mSymID
                    for attribute in fn.attributes where attribute.name == "stack" {
                        handledStack.insert(attribute.span)
                    }
                    if fn.isComptime && fn.body != nil {
                        sym.reflectiveDefaults[fn.name] = (currentFile, mDeclID, mSymID)
                    }
                }
            case .comptimeRequirement(let block, let span):
                sym.comptimeRequirements.append((currentFile, block, span))
            case .assocType, .assocRow, .assocSet:
                break
            }
        }

        protocolAssocScope = savedAssoc
        currentSelfType = savedSelf
        genericScope = savedGen
        symbols.updateSymbol(symID) { $0 = .protocol(sym) }
        applyProtocolWhere(p.whereClause, to: &sym, symID: symID)
        symbols.updateSymbol(symID) { $0 = .protocol(sym) }
    }

    /// The members of the built-in types, as `TypeChecker+Members` finds them.
    private func hasOwnMember(_ p: PrimitiveKind, _ name: String, isStatic: Bool) -> Bool {
        if isStatic { return false }
        if p.isNumeric, ["to", "toWrapping", "toChecked", "toSaturating"].contains(name) { return true }
        if p == .float32 || p == .float64 { return name == "mulAdd" }
        if p == .str { return ["count", "bytes"].contains(name) }
        if p == .strConst { return ["count", "bytes", "str"].contains(name) }
        if !p.isInteger { return false }
        if name == "byteSwapped" { return p != .int8 && p != .uint8 }
        return [
            "addingChecked", "subtractingChecked", "multiplyingChecked",
            "addingSaturating", "subtractingSaturating", "multiplyingSaturating",
            "dividingChecked", "remainderChecked", "shiftedWrapping",
            "countOnes", "leadingZeros", "trailingZeros",
        ].contains(name)
    }

    /// What a conditional conformance needs of the target's arguments.
    private func assertedNeeds(
        _ generics: [GenericParam], of target: TypeExprID, _ constraints: EnclosingConstraints
    ) -> [AssertedNeed] {
        guard case .named(_, let targetArgs) = currentAST.arena[target].kind else { return [] }
        var needs: [AssertedNeed] = []
        let positions = targetArgs.enumerated().compactMap { position, argument -> (SymbolID, Int)? in
            guard case .type(let t) = argument.kind, case .named(let path, _) = currentAST.arena[t].kind,
                  let param = genericScope[path.joined] else { return nil }
            return (param, position)
        }
        let at = Dictionary(positions, uniquingKeysWith: { first, _ in first })
        var bounds = constraints.bounds
        // Bounds written in the header.
        for generic in generics {
            if case .type(let name, let bound) = generic.kind, let param = genericScope[name] {
                bounds[param, default: []] += resolveTypeBounds(bound)
            }
        }
        for (param, list) in bounds {
            guard let position = at[param] else { continue }
            for bound in list {
                if case .function = types[bound] {
                    needs.append(AssertedNeed(argument: position, marker: nil, signature: bound, positions: at))
                }
                guard case .nominal(let sym, let pins) = types[bound] else { continue }
                needs.append(AssertedNeed(argument: position, marker: sym))
                for case .pin(let name, .type(let wanted)) in pins {
                    needs.append(AssertedNeed(argument: position, marker: nil, steps: [(sym, name)], equals: wanted))
                }
            }
        }
        for requirement in constraints.requirements where requirement.kind != .row {
            var type = requirement.subject
            var steps: [(protocolSym: SymbolID, name: String)] = []
            while case .assocType(let base, let protoSym, let name) = types[type] {
                steps.insert((protoSym, name), at: 0)
                type = base
            }
            guard case .typeParam(let root) = types[type], let position = at[root] else { continue }
            for bound in requirement.bounds {
                if case .nominal(let sym, _) = types[bound] {
                    needs.append(AssertedNeed(argument: position, marker: sym, steps: steps))
                }
            }
            if let wanted = requirement.equals {
                needs.append(AssertedNeed(argument: position, marker: nil, steps: steps, equals: wanted))
            }
        }
        let owned = ownerParams(of: target)
        for (position, param) in owned.enumerated() {
            if let written = constraints.arguments[param.symbol] {
                needs.append(AssertedNeed(argument: position, marker: nil, equals: written))
            }
        }
        for predicate in constraints.predicates {
            needs.append(AssertedNeed(argument: 0, marker: nil, predicate: predicate, file: currentFile, positions: at))
        }
        return needs
    }

    private func ownerParams(of target: TypeExprID) -> [GenericParamInfo] {
        guard case .named(let path, let args) = currentAST.arena[target].kind, !args.isEmpty,
              let sym = resolveTypeSymbol(path: path, span: path.span) else { return [] }
        switch symbols[sym] {
        case .struct(let s): return s.genericParams
        case .enum(let e): return e.genericParams
        default: return []
        }
    }

    /// What `extension[T: P] Box[T] where ...` asks of the parameters of `Box`. Each
    /// parameter the extension declares is by itself an argument of the target, once,
    /// and it declares every parameter it names (§7.2). An extension of one `written`
    /// type, `Box[Int]`, may also write an argument outright.
    func extensionBounds(
        _ generics: [GenericParam], of target: TypeExprID, where whereClause: [WhereConstraint], at span: SourceSpan,
        written: TypeID? = nil
    ) -> EnclosingConstraints {
        var constraints = EnclosingConstraints()
        guard case .named(_, let targetArgs) = currentAST.arena[target].kind else {
            if !generics.isEmpty || !whereClause.isEmpty {
                diagnostics.error(.typeMismatch, "an extension's parameters are arguments of the type it extends (§7.2)", at: span)
            }
            return constraints
        }
        let arguments: [String?] = targetArgs.map { argument in
            switch argument.kind {
            case .type(let t):
                if case .named(let path, let args) = currentAST.arena[t].kind, args.isEmpty { return path.joined }
                return nil
            case .expr(let e):
                if case .ident(let name) = currentAST.arena[e].kind { return name }
                return nil
            default:
                return nil
            }
        }
        var declared: Set<String> = []
        for generic in generics {
            let name: String
            var bound: TypeExprID? = nil
            switch generic.kind {
            case .type(let n, let b): (name, bound) = (n, b)
            case .constant(let n, _): name = n
            case .capabilityRow(let n, let b), .errorSet(let n, let b): (name, bound) = (n, b)
            }
            declared.insert(name)
            guard arguments.filter({ $0 == name }).count == 1, let param = genericScope[name] else {
                diagnostics.error(.typeMismatch, "`\(name)` is not, by itself and once, an argument of the extended type (§7.2)", at: span)
                continue
            }
            let bounds: [TypeID]
            if case .type = generic.kind { bounds = resolveTypeBounds(bound) } else { bounds = resolveBounds(bound) }
            if !bounds.isEmpty {
                constraints.bounds[param, default: []] += bounds
                typeParamBounds[param, default: []] += bounds
            }
        }
        // Every argument is one of them, so overlap can be read from the header.
        func isOther(_ name: String) -> Bool {
            !declared.contains(name) && (PrimitiveKind(rawValue: name) != nil
                || symbols[currentModule].members[name] != nil || symbols[symbols.coreModuleID].members[name] != nil)
        }
        var resolved: [TypeArg] = []
        if let written, case .nominal(_, let args) = types[written] { resolved = args }
        let owned = resolved.isEmpty ? [] : ownerParams(of: target)
        var isRefused = false
        for (position, name) in arguments.enumerated() where name.map(isOther) ?? true {
            if position < resolved.count, position < owned.count, case .type = owned[position].kind,
               case .type(let argument) = resolved[position], argument != types.errorType,
               !typeContainsAnyUnresolvedParam(argument) {
                constraints.arguments[owned[position].symbol] = argument
            } else {
                isRefused = true
            }
        }
        if isRefused {
            diagnostics.error(.typeMismatch, "an argument of an extended type is one of the extension's own parameters (§7.2)", at: currentAST.arena[target].span)
        }
        for case .some(let name) in arguments where !declared.contains(name) && genericScope[name] != nil {
            diagnostics.error(.typeMismatch, "an `extension` or `derive` declares every parameter it names: `\(name)` is not declared (§7.2)", at: span)
        }
        var none: [GenericParamInfo] = []
        constraints.predicates = applyWhere(whereClause, to: &none, enclosing: &constraints, at: span)
        return constraints
    }

    func resolveExtensionDecl(_ ext: ExtensionDecl) {
        // Of generic extensions, only an `@asserted` marker conformance is checked.
        let isMarkerAssertion = ext.members.isEmpty && ext.attributes.contains { $0.name == "asserted" }
        let savedGen = pushExtensionGenericScope(for: ext.targetType)
        let targetTy = resolveType(ext.targetType)
        let savedBounds = typeParamBounds
        defer { typeParamBounds = savedBounds }
        var addedBounds: [SymbolID: [TypeID]] = [:]
        var writtenArguments: [SymbolID: TypeID] = [:]
        var needs: [AssertedNeed] = []
        var constraints = EnclosingConstraints()
        let savedProjections = rules.projectionBounds, savedPins = rules.projectionPins
        defer { rules.projectionBounds = savedProjections; rules.projectionPins = savedPins }
        if !isMarkerAssertion {
            // An `@asserted` conformance speaks for every argument it does not bound.
            constraints = extensionBounds(
                ext.generics, of: ext.targetType, where: ext.whereClause, at: ext.span,
                written: ext.attributes.contains { $0.name == "asserted" } ? nil : targetTy)
            writtenArguments = constraints.arguments
            addedBounds = constraints.bounds
            needs = assertedNeeds(ext.generics, of: ext.targetType, constraints)
        }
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
            switch types[targetTy] {
            case .optional, .array, .tuple, .function, .dynBound, .someBound:
                // Nothing finds such a conformance; methods alone are harmless.
                guard !ext.conformances.isEmpty else { break }
                diagnostics.error(
                    .typeMismatch,
                    "only a struct, an enum or a primitive type is made to conform to a protocol, not `\(types.format(targetTy, symbols: symbols))`: wrap it in a struct of your own (§7.2)",
                    at: ext.span)
                return
            default: break
            }
            conformanceTarget = nil
            ownerSym = nil
            targetOriginModule = nil
        }

        let isAsserted = ext.attributes.contains { $0.name == "asserted" }
        let isRetroactive = ext.attributes.contains { $0.name == "retroactive" }
        let assertedMarkers: Set<String> = Set(ext.conformances.compactMap { confExpr in
            if case .named(let path, _) = currentAST.arena[confExpr].kind,
               path.joined == "Sendable" || path.joined == "Shareable" {
                return path.joined
            }
            return nil
        })
        if isAsserted && ext.safetyComment == nil {
            diagnostics.error(.forbiddenCapability, "an `@asserted` conformance requires a `// Safety:` comment (§7.3)", at: ext.span)
        }
        // Only `Sendable` and `Shareable` are written, and only as assertions (§7.3).
        if isAsserted {
            for confExpr in ext.conformances {
                if case .named(let path, _) = currentAST.arena[confExpr].kind,
                   ["Sendable", "Shareable", "Copyable", "Trivial", "Primitive", "Discardable", "Escapable"].contains(path.joined) { continue }
                diagnostics.error(.typeMismatch, "only `Sendable` and `Shareable` are `@asserted` (§7.3)", at: currentAST.arena[confExpr].span)
            }
        }
        for confExpr in ext.conformances {
            guard case .named(let path, _) = currentAST.arena[confExpr].kind, path.parts.count == 1 else { continue }
            let at = currentAST.arena[confExpr].span
            if ["Copyable", "Trivial", "Primitive", "Discardable", "Escapable"].contains(path.joined) {
                diagnostics.error(.typeMismatch, "`\(path.joined)` follows from a type's structure and is not declared (§7.3)", at: at)
            } else if !isAsserted && (path.joined == "Sendable" || path.joined == "Shareable") {
                diagnostics.error(.typeMismatch, "a conformance to `\(path.joined)` is written `@asserted` (§7.3)", at: at)
            }
        }
        if let targetSym = ownerSym, case .struct(let s) = symbols[targetSym], !rules.samePackage(s.declModuleID, currentModule),
           s.attributes.contains(where: { $0.name == "sealed" }) {
            diagnostics.error(.typeMismatch, "`\(s.name)` is `@sealed`: only its own module extends it (§7.3)", at: ext.span)
        }
        if isAsserted && !assertedMarkers.isEmpty && rules.isThreadbound(targetTy) {
            diagnostics.error(.typeMismatch, "a `@threadbound` type cannot be asserted `Sendable` or `Shareable` (§12.7)", at: ext.span)
        }
        if isAsserted && !assertedMarkers.isEmpty, let targetSym = ownerSym {
            if let rawMemSym = symbols.builtinCapabilities["RawMemory"],
               isCapabilityForbidden(types.intern(.nominal(rawMemSym, []))) {
                diagnostics.error(
                    .forbiddenCapability,
                    "an `@asserted` `Sendable` or `Shareable` conformance is forbidden in this module (`forbid RawMemory`)",
                    at: ext.span
                )
            }
            let needs = assertedNeeds(
                ext.generics, of: ext.targetType,
                extensionBounds(ext.generics, of: ext.targetType, where: ext.whereClause, at: ext.span))
            symbols.updateSymbol(targetSym) { kind in
                switch kind {
                case .struct(var s):
                    if assertedMarkers.contains("Sendable") { s.isAssertedSendable = true; s.assertedSendableNeeds = needs }
                    if assertedMarkers.contains("Shareable") { s.isAssertedShareable = true; s.assertedShareableNeeds = needs }
                    kind = .struct(s)
                case .enum(var e):
                    if assertedMarkers.contains("Sendable") { e.isAssertedSendable = true; e.assertedSendableNeeds = needs }
                    if assertedMarkers.contains("Shareable") { e.isAssertedShareable = true; e.assertedShareableNeeds = needs }
                    kind = .enum(e)
                default: break
                }
            }
        }

        let savedSelf = currentSelfType
        currentSelfType = targetTy
        var assocBindings: [String: TypeID] = [:]
        var extMethods: [String: SymbolID] = [:]
        var rowBindings: [String: [CapEntry]] = [:]
        var setBindings: [String: [TypeID]] = [:]

        for member in ext.members {
            switch member {
            case .assocTypeBinding(let name, let tyExpr, _):
                assocBindings[name] = resolveType(tyExpr)
            case .assocRowBinding(let name, let items, let span):
                if rowBindings[name] != nil { diagnostics.error(.typeMismatch, "`\(name)` is bound twice", at: span) }
                let row = resolveRowItems(items)
                for entry in row {
                    requireCapability(entry.cap, at: span)
                    if isCapabilityForbidden(entry.cap) {
                        diagnostics.error(.forbiddenCapability, "`\(name)` holds forbidden capability `\(types.format(entry.cap, symbols: symbols))`", at: span)
                    }
                }
                rowBindings[name] = row
            case .assocSetBinding(let name, let members, let span):
                if setBindings[name] != nil { diagnostics.error(.typeMismatch, "`\(name)` is bound twice", at: span) }
                setBindings[name] = resolveErrorMembers(members)
            case .decl(let mDeclID):
                if case .function(let fn) = currentAST.arena[mDeclID].kind {
                    let mSymID = createAndResolveMethod(fn, ownerType: ownerSym ?? symbols.typeSym)
                    declSymbols[currentFile]?[mDeclID] = mSymID
                    tables.extensionSelfTypes[mSymID] = targetTy
                    if !constraints.predicates.isEmpty {
                        symbols.updateSymbol(mSymID) { kind in
                            if case .func(var f) = kind {
                                f.wherePredicates += constraints.predicates
                                kind = .func(f)
                            }
                        }
                    }
                    if !constraints.requirements.isEmpty { methodConstraints[mSymID, default: []] += constraints.requirements }
                    if !addedBounds.isEmpty {
                        symbols.updateSymbol(mSymID) { kind in
                            if case .func(var f) = kind {
                                f.extensionBounds.merge(addedBounds) { $0 + $1 }
                                kind = .func(f)
                            }
                        }
                    }
                    if !writtenArguments.isEmpty {
                        symbols.updateSymbol(mSymID) { kind in
                            if case .func(var f) = kind {
                                f.extensionArguments = writtenArguments
                                kind = .func(f)
                            }
                        }
                    }
                    if let targetSym = ownerSym,
                       hasMember(fn.name, of: targetSym) {
                        diagnostics.error(.typeMismatch, "a second member named `\(fn.name)`: there is no overloading", at: fn.span)
                    }
                    // Nor one that a built-in type has of its own, which a call
                    // would find in place of this one (§4.1).
                    if case .primitive(let p) = types[targetTy], hasOwnMember(p, fn.name, isStatic: fn.isStatic) {
                        diagnostics.error(.typeMismatch, "a second member named `\(fn.name)`: `\(p.rawValue)` has one of its own", at: fn.span)
                    }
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
                        // Another extension's, in this module or any other (§7.1).
                        if symbols.primitiveMethods[prim]?[fn.name] != nil {
                            diagnostics.error(.typeMismatch, "a second member named `\(fn.name)`: there is no overloading", at: fn.span)
                        }
                        symbols.registerPrimitiveMethod(prim, name: fn.name, sym: mSymID)
                    }
                }
            }
        }

        // What a built-in type has of the four standard protocols is fixed (§7.3).
        if isBuiltinType(targetTy) {
            for confExpr in ext.conformances {
                requireNotFixed(resolveType(confExpr), for: targetTy, at: currentAST.arena[confExpr].span)
            }
        }

        // Register explicit protocol conformances with @sealed, @retroactive, coherence, and completeness checks (§7.3).
        if let target = conformanceTarget {
            for confExpr in ext.conformances {
                let confTy = resolveType(confExpr)
                guard case .nominal(let protoSym, _) = types[confTy],
                      case .protocol(let proto) = symbols[protoSym] else { continue }

                if proto.isSealed && !rules.samePackage(proto.declModuleID, currentModule) {
                    diagnostics.error(
                        .typeMismatch,
                        "cannot conform `\(types.format(targetTy, symbols: symbols))` to `@sealed` protocol `\(proto.name)` outside its defining module",
                        at: currentAST.arena[confExpr].span
                    )
                }

                let isLocalTarget = targetOriginModule.map { rules.samePackage($0, currentModule) } ?? false
                let isLocalProto = rules.samePackage(proto.declModuleID, currentModule)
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

                let key = ConformanceKey(target: target, protocolSym: protoSym)
                var targetParams: [GenericParamInfo] = []
                if let ownerSym {
                    switch symbols[ownerSym] {
                    case .struct(let s): targetParams = s.genericParams
                    case .enum(let e): targetParams = e.genericParams
                    default: break
                    }
                }
                let info = ConformanceInfo(
                    declFileID: currentFile,
                    declModuleID: currentModule,
                    isRetroactive: isRetroactive,
                    assocBindings: assocBindings,
                    methods: extMethods,
                    span: ext.span,
                    needs: needs,
                    genericParams: targetParams,
                    rowBindings: rowBindings,
                    setBindings: setBindings,
                    protocolArgs: { if case .nominal(_, let args) = types[confTy] { return args } else { return [] } }()
                )
                if !symbols.registerConformance(key: key, info: info) {
                    diagnostics.error(
                        .duplicateConformance,
                        "duplicate conformance of `\(types.format(targetTy, symbols: symbols))` to protocol `\(proto.name)`",
                        at: currentAST.arena[confExpr].span
                    )
                }

                // What follows asks about other conformances, which may be written later.
                let conformanceSpan = ext.span, rows = rowBindings, sets = setBindings, bindings = assocBindings
                let methods = extMethods, given = constraints
                let written: [TypeArg] = { if case .nominal(_, let args) = types[confTy] { return args } else { return [] } }()
                afterDeclarations { [unowned self] in
                    guard case .protocol(let proto) = symbols[protoSym], !proto.isBuiltin else { return }
                    checkSuperConformances(of: proto, written, targetTy, at: conformanceSpan)
                    // A parameter passed on as a protocol's argument meets its bounds
                    // too, or generic code could not rely on them (§7.2).
                    for (param, argument) in zip(proto.genericParams, written) {
                        guard case .type(let bounds) = param.kind, case .type(let given) = argument,
                              !isConcreteTypeArgs([argument]) else { continue }
                        for case .nominal(let wanted, _) in bounds.map({ types[$0] })
                        where !rules.conforms(given, to: wanted, typeParamBounds: typeParamBounds) {
                            diagnostics.error(
                                .typeMismatch,
                                "`\(types.format(given, symbols: symbols))` does not conform to `\(symbols.name(of: wanted))`, which `\(proto.name)` needs of `\(param.name)` (§7.2)",
                                at: conformanceSpan)
                        }
                    }
                                    for (reqAssoc, reqBounds) in proto.assocTypes {
                        guard let boundTy = bindings[reqAssoc] else {
                            diagnostics.error(
                                .typeMismatch,
                                "conformance of `\(types.format(targetTy, symbols: symbols))` to `\(proto.name)` is missing associated type `\(reqAssoc)`",
                                at: conformanceSpan
                            )
                            continue
                        }
                        for b in reqBounds {
                            if case .nominal(let bProtoSym, _) = types[b],
                               !rules.conforms(boundTy, to: bProtoSym, typeParamBounds: typeParamBounds) {
                                diagnostics.error(
                                    .typeMismatch,
                                    "associated type `\(reqAssoc)` = `\(types.format(boundTy, symbols: symbols))` does not conform to `\(symbols.name(of: bProtoSym))`",
                                    at: conformanceSpan
                                )
                            }
                        }
                    }
                    checkAssocBindings(of: proto, rows: rows, sets: sets, at: conformanceSpan)
                    checkProtocolRequirements(of: proto, target: targetTy, bindings: bindings, at: conformanceSpan)
                    let protoSelf = nominalSelfType(symID: protoSym, genericParams: proto.genericParams)
                    for (reqMethod, reqSymID) in proto.methods {
                        let implSymID: SymbolID?
                        if let m = methods[reqMethod] {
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
                                at: conformanceSpan
                            )
                            continue
                        }
                        verifyProtocolMethodSignature(
                            reqFn: reqFn,
                            implFn: implFn,
                            protoSelf: protoSelf,
                            targetTy: targetTy,
                            protoName: proto.name,
                            implID: implID,
                            protoArgs: rules.buildSubstitution(params: proto.genericParams, args: written),
                            extension: given,
                            at: implFn.span
                        )
                    }
                }
            }
        }

        currentSelfType = savedSelf
        genericScope = savedGen
    }

    var markerProtocols: [SymbolID] {
        [symbols.primitiveProtoSym, symbols.trivialProtoSym, symbols.copyableProtoSym, symbols.discardableProtoSym,
         symbols.escapableProtoSym, symbols.sendableProtoSym, symbols.shareableProtoSym]
    }

    /// A conformance to `proto` also needs one to each protocol it refines.
    private func checkSuperConformances(of proto: ProtocolSymbol, _ written: [TypeArg], _ targetTy: TypeID, at span: SourceSpan) {
        let own = rules.buildSubstitution(params: proto.genericParams, args: written)
        for supTy in proto.superProtocols {
            guard case .nominal(let supSym, _) = types[supTy] else { continue }
            // The refined protocol's arguments must be those conformed to (§7.3).
            if case .nominal(let sym, let targetArgs) = types[targetTy],
               let info = symbols.conformances[ConformanceKey(target: .nominal(sym), protocolSym: supSym)],
               !info.protocolArgs.isEmpty, case .nominal(_, let wanted) = types[rules.substitute(supTy, with: own)],
               !wanted.isEmpty {
                let subst = rules.buildSubstitution(params: info.genericParams, args: targetArgs)
                let found = rules.substitute(types.intern(.nominal(supSym, info.protocolArgs)), with: subst)
                if found != types.intern(.nominal(supSym, wanted)) {
                    diagnostics.error(
                        .typeMismatch,
                        "`\(proto.name)` refines `\(types.format(types.intern(.nominal(supSym, wanted)), symbols: symbols))`, and `\(types.format(targetTy, symbols: symbols))` conforms to `\(types.format(found, symbols: symbols))` (§7.3)",
                        at: span)
                }
            }
            var holds = rules.conforms(targetTy, to: supSym, typeParamBounds: typeParamBounds)
            // For a type that is conformed by hand, a conformance to another
            // refinement of the protocol is not one to it.
            if !markerProtocols.contains(supSym), case .nominal(let sym, _) = types[targetTy] {
                holds = holds && symbols.conformances[ConformanceKey(target: .nominal(sym), protocolSym: supSym)] != nil
            }
            if !holds {
                diagnostics.error(
                    .typeMismatch,
                    "conformance of `\(types.format(targetTy, symbols: symbols))` to `\(proto.name)` also requires conformance to super-protocol `\(symbols.name(of: supSym))`",
                    at: span
                )
            }
        }
    }

    private func isBuiltinType(_ type: TypeID) -> Bool {
        switch types[type] {
        case .primitive, .array, .tuple, .optional, .function: return true
        case .nominal(let sym, _):
            switch symbols[sym] {
            case .struct(let s): return s.isBuiltin
            case .enum(let e): return e.isBuiltin
            default: return false
            }
        default: return false
        }
    }

    /// Reports a conformance of a built-in type to one of the four, and says
    /// whether it was none.
    @discardableResult
    private func requireNotFixed(_ proto: TypeID, for target: TypeID, at span: SourceSpan) -> Bool {
        guard case .nominal(let sym, _) = types[proto],
              [symbols.eqProtoSym, symbols.ordProtoSym, symbols.hashProtoSym, symbols.cloneProtoSym].contains(sym)
        else { return true }
        diagnostics.error(.typeMismatch, "which of the four standard protocols the built-in type `\(types.format(target, symbols: symbols))` conforms to is fixed: no conformance to `\(symbols.name(of: sym))` is declared for it (§7.3)", at: span)
        return false
    }

    func resolveDeriveDecl(_ d: DeriveDecl) {
        let savedGen = pushExtensionGenericScope(for: d.targetType)
        let savedBounds = typeParamBounds
        defer {
            genericScope = savedGen
            typeParamBounds = savedBounds
        }
        let targetTy = resolveType(d.targetType)
        // An array or tuple has its own report, below.
        let isStructural: Bool
        switch types[targetTy] {
        case .array, .tuple: isStructural = true
        default: isStructural = false
        }
        if !isStructural && isBuiltinType(targetTy) {
            var refused = false
            for protoExpr in d.protocols {
                if !requireNotFixed(resolveType(protoExpr), for: targetTy, at: currentAST.arena[protoExpr].span) { refused = true }
            }
            if refused { return }
        }
        switch types[targetTy] {
        case .array, .tuple:
            diagnostics.error(.duplicateConformance, "`\(types.format(targetTy, symbols: symbols))` is `Eq`, `Hash` and `Clone` whenever its elements are: no `derive` is written for it (§10)", at: d.span)
            return
        default:
            break
        }
        var needs: [AssertedNeed] = []
        let savedProjections = rules.projectionBounds, savedPins = rules.projectionPins
        defer { rules.projectionBounds = savedProjections; rules.projectionPins = savedPins }
        needs = assertedNeeds(
            d.generics, of: d.targetType,
            extensionBounds(d.generics, of: d.targetType, where: d.whereClause, at: d.span))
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
            if markerProtocols.contains(protoSym) {
                diagnostics.error(.typeMismatch, "`\(proto.name)` follows from a type's structure and is not declared (§7.3)", at: currentAST.arena[protoExpr].span)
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
            let fields = fieldTypes
            afterDeclarations { [unowned self] in
                guard case .protocol(let proto) = symbols[protoSym], proto.reflectiveDefaults.isEmpty else { return }
                // `Ord` and `Hash` refine `Eq`, which may be derived later or written.
                if protoSym == symbols.ordProtoSym || protoSym == symbols.hashProtoSym {
                    checkSuperConformances(of: proto, [], targetTy, at: currentAST.arena[protoExpr].span)
                }
                for f in fields {
                    if !rules.conforms(f.type, to: protoSym, typeParamBounds: typeParamBounds) {
                        diagnostics.error(
                            .typeMismatch,
                            "cannot `derive(\(proto.name))` for `\(types.format(targetTy, symbols: symbols))`: field `\(f.name)` of type `\(types.format(f.type, symbols: symbols))` does not conform to `\(proto.name)`",
                            at: currentAST.arena[protoExpr].span
                        )
                    }
                }
            }

            do {
                let key = ConformanceKey(target: .nominal(targetSym), protocolSym: protoSym)
                let info = ConformanceInfo(
                    declFileID: currentFile,
                    declModuleID: currentModule,
                    isRetroactive: false,
                    assocBindings: [:],
                    methods: [:],
                    span: d.span,
                    needs: needs,
                    protocolArgs: { if case .nominal(_, let args) = types[protoTy] { return args } else { return [] } }()
                )
                if !symbols.registerConformance(key: key, info: info) {
                    diagnostics.error(
                        .duplicateConformance,
                        "duplicate conformance of `\(types.format(targetTy, symbols: symbols))` to protocol `\(proto.name)`",
                        at: currentAST.arena[protoExpr].span
                    )
                } else {
                    resolvedProtoSyms.append(protoSym)
                    if !proto.reflectiveDefaults.isEmpty {
                        adoptions.append((protoSym, targetTy, typeParamBounds, d.span))
                    }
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

    func pushExtensionGenericScope(for targetTypeExpr: TypeExprID) -> [String: SymbolID] {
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

    func verifyProtocolMethodSignature(
        reqFn: FuncSymbol,
        implFn: FuncSymbol,
        protoSelf: TypeID,
        targetTy: TypeID,
        protoName: String,
        implID: SymbolID,
        protoArgs: [SymbolID: TypeArg],
        extension given: EnclosingConstraints,
        at span: SourceSpan
    ) {
        // The requirement's own parameters stand for the method's (§7.3).
        var renamed = protoArgs
        if reqFn.genericParams.count != implFn.genericParams.count {
            diagnostics.error(.typeMismatch, "`\(implFn.name)` has \(implFn.genericParams.count) generic parameter(s), but protocol `\(protoName)` requires \(reqFn.genericParams.count)", at: span)
            return
        }
        for (rp, ip) in zip(reqFn.genericParams, implFn.genericParams) {
            renamed[rp.symbol] = parameterArgument(ip)
        }
        func required(_ type: TypeID) -> TypeID {
            rules.substitute(replaceProtocolSelf(type, protoSelf: protoSelf, with: targetTy), with: renamed)
        }
        checkAsksNoMore(reqFn: reqFn, implFn: implFn, implID: implID, renamed: renamed, extension: given, required: required, protoName: protoName)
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
            if rp.label != ip.label {
                diagnostics.error(.typeMismatch, "`\(implFn.name)` writes the label `\(ip.label ?? "_")` where its requirement in `\(protoName)` writes `\(rp.label ?? "_")` (§7.3)", at: span)
            }
            let expectedParamTy = required(rp.type)
            if rp.mode != ip.mode {
                diagnostics.error(.typeMismatch, "parameter `\(ip.name)` of `\(implFn.name)` is `\(ip.mode.rawValue)`, but protocol `\(protoName)` requires `\(rp.mode.rawValue)` (§7.3)", at: span)
            } else if !isSameType(expectedParamTy, ip.type) {
                diagnostics.error(
                    .typeMismatch,
                    "parameter `\(ip.name)` of `\(implFn.name)` has type `\(types.format(ip.type, symbols: symbols))`, expected `\(types.format(expectedParamTy, symbols: symbols))` from protocol `\(protoName)`",
                    at: span
                )
            }
        }
        var expectedRet = required(reqFn.returnType)
        // Each conformance has its own type behind the requirement's `some`.
        if case .someBound(let wanted, _?) = types[expectedRet] {
            expectedRet = implFn.returnType
            if case .someBound(let given, _) = types[implFn.returnType], !Set(wanted).isSubset(of: given) {
                expectedRet = required(reqFn.returnType)
            } else if case .someBound = types[implFn.returnType] {} else {
                for case .nominal(let proto, _) in wanted.map({ types[$0] })
                where !rules.conforms(implFn.returnType, to: proto, typeParamBounds: typeParamBounds) {
                    expectedRet = required(reqFn.returnType)
                }
            }
        }
        if !isSameType(implFn.returnType, expectedRet) {
            diagnostics.error(
                .typeMismatch,
                "return type of `\(implFn.name)` is `\(types.format(implFn.returnType, symbols: symbols))`, expected `\(types.format(expectedRet, symbols: symbols))` from protocol `\(protoName)`",
                at: span
            )
        }
        let requiredRow = rules.substituteRow(replaceProtocolSelf(row: reqFn.capabilities, protoSelf: protoSelf, with: targetTy), with: renamed)
        for entry in implFn.capabilities {
            if case .typeParam = types[entry.cap] { continue }
            if !requiredRow.contains(where: { $0.cap == entry.cap && ($0.isInout || !entry.isInout) }) {
                diagnostics.error(.rowBound, "`\(implFn.name)` requires `\(entry.isInout ? "inout " : "")\(types.format(entry.cap, symbols: symbols))`, which its requirement in `\(protoName)` does not (§7.3)", at: implFn.span)
            }
        }
        if !build.noFloat && reqFn.attributes.contains(where: { $0.name == "nofp" }) && !implFn.attributes.contains(where: { $0.name == "nofp" }) {
            diagnostics.error(.typeMismatch, "`\(implFn.name)` must be `@nofp`, as its requirement is", at: implFn.span)
        }
        // §12.3: a call through the requirement asks for no more than it says.
        if let ast = allASTs[implFn.declFileID] {
            let named = allASTs[reqFn.declFileID].map { namedFeatures(reqFn.attributes, in: $0) } ?? []
            if !namedFeatures(implFn.attributes, in: ast).isSubset(of: named) {
                diagnostics.error(.forbiddenCapability, "`\(implFn.name)` is `@cpu`, and a call through `\(protoName)` would not ask for `Asm`", at: implFn.span)
            }
        }
        if reqFn.attributes.contains(where: { $0.name == "nopanic" }) && !implFn.attributes.contains(where: { $0.name == "nopanic" }) {
            diagnostics.error(.noPanicViolation, "`\(implFn.name)` must be `@nopanic`, as its requirement is", at: implFn.span)
        }
        if let bytes = reqFn.stackBudget {
            if let own = implFn.stackBudget, own > bytes {
                diagnostics.error(.stackBudget, "`\(implFn.name)` declares a budget of \(own), and its requirement in `\(protoName)` has \(bytes) (§12.7)", at: implFn.span)
            } else if let own = implFn.stackBudget, own + 128 > bytes, !implFn.isOpaque {
                diagnostics.warning(
                    .stackBudget,
                    "another image that calls `\(implFn.name)` through `\(protoName)` counts up to 128 bytes more, and may be over the budget of \(bytes) there (§12.7)", at: implFn.span)
            }
            budgetObligations.append(BudgetObligation(function: implFn.span, bytes: bytes))
        }
        for cap in reqFn.without where !implFn.without.contains(cap) {
            diagnostics.error(.forbiddenCapability, "`\(implFn.name)` must be `@without(\(types.format(cap, symbols: symbols)))`, as its requirement is", at: implFn.span)
        }
        checkViewBoundNoWider(reqFn: reqFn, implFn: implFn, protoSelf: protoSelf, targetTy: targetTy, protoName: protoName)
        if reqFn.attributes.contains(where: { $0.name == "disjoint" }) && !implFn.attributes.contains(where: { $0.name == "disjoint" }) {
            diagnostics.error(.needsDisjoint, "`\(implFn.name)` must be `@disjoint`, as its requirement is", at: implFn.span)
        }
        if reqFn.throwsType.map(required) != implFn.throwsType {
            diagnostics.error(.typeMismatch, "`throws` clause of `\(implFn.name)` does not match protocol `\(protoName)`", at: span)
        }
    }

    /// A conforming method may be called wherever its requirement may, so it asks
    /// nothing of an argument that neither the requirement nor the conformance does.
    private func checkAsksNoMore(
        reqFn: FuncSymbol, implFn: FuncSymbol, implID: SymbolID, renamed: [SymbolID: TypeArg],
        extension given: EnclosingConstraints, required: (TypeID) -> TypeID, protoName: String
    ) {
        func asksMore(_ what: String) {
            diagnostics.error(.typeMismatch, "`\(implFn.name)` asks \(what), which its requirement in `\(protoName)` does not (§7.3)", at: implFn.span)
        }
        func bounds(_ kind: GenericParamInfo.Kind) -> [TypeID] {
            switch kind {
            case .type(let bs), .capabilityRow(let bs), .errorSet(let bs): return bs
            case .constant: return []
            }
        }
        for (rp, ip) in zip(reqFn.genericParams, implFn.genericParams) {
            switch (rp.kind, ip.kind) {
            case (.type, .type), (.capabilityRow, .capabilityRow), (.errorSet, .errorSet): break
            case (.constant(let a), .constant(let b)) where a == b: break
            default:
                diagnostics.error(.typeMismatch, "`\(ip.name)` of `\(implFn.name)` is not the kind of parameter `\(protoName)` requires", at: implFn.span)
                continue
            }
            let asked = bounds(rp.kind).map(required)
            for bound in bounds(ip.kind) {
                let met = asked.contains { had in
                    if had == bound { return true }
                    guard case .nominal(let wanted, let args) = types[bound], args.isEmpty,
                          case .nominal(let have, _) = types[had] else { return false }
                    return rules.protocolInherits(have, from: wanted)
                }
                if !met { asksMore("`\(ip.name)` to be `\(types.format(bound, symbols: symbols))`") }
            }
        }
        // A method of `Box[Int]` alone conforms no other `Box`.
        if implFn.extensionArguments.contains(where: { given.arguments[$0.key] != $0.value }) {
            asksMore("its type's arguments to be those of its own `extension`")
        }
        var declared: [GenericParamInfo] = []
        if let owner = implFn.ownerType {
            switch symbols[owner] {
            case .struct(let s): declared = s.genericParams
            case .enum(let e): declared = e.genericParams
            default: break
            }
        }
        for (param, wanted) in implFn.extensionBounds {
            let type = types.intern(.typeParam(param))
            // What the conformance itself asks, and what the type declares.
            var allowed = given.bounds[param] ?? []
            for case let info in declared where info.symbol == param {
                if case .type(let own) = info.kind { allowed += own }
            }
            for bound in wanted {
                guard case .nominal(let proto, _) = types[bound],
                      !rules.conforms(type, to: proto, typeParamBounds: [param: allowed]) else { continue }
                asksMore("`\(symbols.name(of: param))` to be `\(symbols.name(of: proto))`")
            }
        }
        var printer = ASTPrinter(ast: allASTs[implFn.declFileID]!)
        let asked = reqFn.wherePredicates.map { id -> String in
            var other = ASTPrinter(ast: allASTs[reqFn.declFileID]!)
            return other.formatExpr(id)
        }
        for predicate in implFn.wherePredicates where !given.predicates.contains(predicate) {
            if !asked.contains(printer.formatExpr(predicate)) { asksMore("a `where` predicate") }
        }
        if (methodConstraints[implID]?.count ?? 0) > given.requirements.count {
            asksMore("a `where` constraint")
        }
    }

    func validateWhenAttributes(_ attrs: [Attribute]) {
        for attr in attrs where attr.name == "when" {
            if attr.args.count != 1 {
                diagnostics.error(.typeMismatch, "`@when(...)` expects exactly 1 compile-time configuration predicate", at: attr.span)
            } else {
                let predTy = checkExpr(attr.args[0].expr, expected: types.boolType)
                checkAssignable(from: predTy, to: types.boolType, at: attr.args[0].span)
                if predTy == types.boolType && (undecidedGuards.contains(attr.args[0].span) || evalGate(attr.args[0].expr) == nil) {
                    diagnostics.error(.typeMismatch, "a `@when` guard compares `cfg` fields and options with constants, or asks `cfg.has` (§10)", at: attr.args[0].span)
                }
            }
        }
    }

    func createAndResolveMethod(_ fn: FuncDecl, ownerType: SymbolID) -> SymbolID {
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
        sym.isVariadic = fn.isVariadic
        sym.isOpaque = fn.isOpaque
            sym.isForeign = fn.body == nil && !fn.isOpaque && fn.attributes.contains { $0.name == "extern" }
        sym.genericParams = collectGenericParamSymbols(fn.generics)
        let id = symbols.addSymbol(.func(sym))
        resolveFuncSignature(fn, symID: id, ownerType: ownerType)
        return id
    }

    /// Whether a `some` is written anywhere in `type`.
    func holdsSome(_ type: TypeID) -> Bool {
        holdsSome(type) { _ in true }
    }

    /// Whether a `some` in `type` was given no slot: one inside a function type or
    /// a bound.
    func holdsUnnumberedSome(_ type: TypeID) -> Bool {
        holdsSome(type) { $0 == nil }
    }

    /// Whether `type` mentions a `some` of a parameter, seen from inside its function.
    func holdsParameterSome(_ type: TypeID) -> Bool {
        holdsSome(type) { $0?.parameter != nil }
    }

    private func holdsSome(_ type: TypeID, _ counts: (OpaqueOrigin?) -> Bool) -> Bool {
        func inner(_ part: TypeID) -> Bool { holdsSome(part, counts) }
        func argument(_ arg: TypeArg) -> Bool {
            switch arg {
            case .type(let t): return inner(t)
            case .pin(_, let pinned): return argument(pinned)
            default: return false
            }
        }
        switch types[type] {
        case .someBound(let bounds, let origin):
            return counts(origin) || bounds.contains(where: inner) || (origin?.arguments.contains(where: argument) ?? false)
        case .nominal(_, let args): return args.contains(where: argument)
        case .optional(let part), .array(let part, _): return inner(part)
        case .tuple(let elements): return elements.contains(where: inner)
        case .function(_, _, _, _, let params, _, _, let result):
            return params.contains { inner($0.type) } || inner(result)
        default: return false
        }
    }

    /// Makes each `some` in `type` a type of its own, numbered as written.
    func numberSomes(
        _ type: TypeID, function: SymbolID, arguments: [TypeArg], parameter: Int? = nil, next: inout Int
    ) -> TypeID {
        func inner(_ part: TypeID) -> TypeID {
            numberSomes(part, function: function, arguments: arguments, parameter: parameter, next: &next)
        }
        switch types[type] {
        case .someBound(let bounds, nil):
            var origin = OpaqueOrigin(function: function, arguments: arguments, parameter: parameter)
            origin.slot = next
            next += 1
            return types.intern(.someBound(bounds, of: origin))
        case .nominal(let sym, let args):
            return types.intern(.nominal(sym, args.map {
                if case .type(let t) = $0 { return .type(inner(t)) }
                return $0
            }))
        case .array(let element, let count): return types.array(element: inner(element), count: count)
        case .optional(let wrapped): return types.optional(inner(wrapped))
        case .tuple(let elements): return types.intern(.tuple(elements.map(inner)))
        default: return type
        }
    }

    /// The slots of the `some`s numbered in a result.
    func ownSlots(in type: TypeID) -> [Int] {
        switch types[type] {
        case .someBound(_, let origin?) where origin.parameter == nil: return [origin.slot]
        case .nominal(_, let args):
            return args.flatMap { if case .type(let t) = $0 { return ownSlots(in: t) }; return [] }
        case .optional(let inner), .array(let inner, _): return ownSlots(in: inner)
        case .tuple(let elements): return elements.flatMap { ownSlots(in: $0) }
        default: return []
        }
    }

    /// The generic arguments a function's own `some`s are written at.
    func opaqueArguments(of sym: FuncSymbol) -> [TypeArg] {
        var params: [GenericParamInfo] = []
        switch sym.ownerType.map({ symbols[$0] }) {
        case .struct(let s): params = s.genericParams
        case .enum(let e): params = e.genericParams
        default: break
        }
        return (params + sym.genericParams).map { parameterArgument($0) }
    }

    private func isInGenericType(_ owner: SymbolID?) -> Bool {
        switch owner.map({ symbols[$0] }) {
        case .struct(let s): return !s.genericParams.isEmpty
        case .enum(let e): return !e.genericParams.isEmpty
        default: return false
        }
    }

    func resolveFuncSignature(_ fn: FuncDecl, symID: SymbolID, ownerType: SymbolID?) {
        guard case .func(var sym) = symbols[symID] else { return }
        // A parameter's bound may name its siblings.
        let savedGen = pushGenericScope(sym.genericParams)
        resolveGenericParamTypes(fn.generics, info: &sym.genericParams)
        var outer = EnclosingConstraints()
        sym.wherePredicates = applyWhere(fn.whereClause, to: &sym.genericParams, enclosing: &outer, at: fn.span)
        sym.extensionBounds = outer.bounds

        sym.params = fn.params.map { p in
            FuncParamInfo(
                label: p.label,
                name: p.name,
                mode: p.mode,
                type: resolveType(p.type),
                hasDefault: p.defaultValue != nil
            )
        }
        sym.capabilities = resolveRow(fn.effects)
        sym.stackBudget = stackBytes(fn.attributes)
        // A function that other images may see the signature of alone (§13.1). It
        // need not be `public`, as what users compile may call it.
        if let bytes = sym.stackBudget, let written = fn.attributes.first(where: { $0.name == "stack" }), !fn.isComptime,
           fn.isOpaque || sym.genericParams.isEmpty && !isInGenericType(ownerType),
           sym.capabilities.contains(where: { isSuspend($0.cap) }) {
            handledStack.insert(written.span)
            if fn.body != nil { budgetObligations.append(BudgetObligation(function: fn.span, bytes: bytes)) }
        }
        sym.without = resolveWithout(fn.attributes)
        for entry in sym.capabilities where sym.without.contains(entry.cap) {
            diagnostics.error(.forbiddenCapability, "`\(fn.name)` is `@without(\(types.format(entry.cap, symbols: symbols)))` and cannot request it", at: fn.span)
        }
        sym.throwsType = resolveThrows(fn.effects.throwsType)
        sym.returnType = fn.returnType.map { resolveType($0) } ?? types.unitType
        // Each `some` of a parameter is numbered where its body is checked.
        for (written, param) in zip(fn.params, sym.params) where holdsSome(param.type) {
            var next = 0
            if holdsUnnumberedSome(numberSomes(param.type, function: symID, arguments: [], next: &next)) {
                diagnostics.error(.unimplemented, "`some` inside a function type or a bound is not checked for one concrete type, so this compiler does not accept it (§7.3)", at: currentAST.arena[written.type].span)
            }
        }
        // Two functions' `some P` results are two types (§7.3).
        if let written = fn.returnType, holdsSome(sym.returnType) {
            var isRequirement = false
            if let ownerType, case .protocol = symbols[ownerType] { isRequirement = true }
            var isWhole = false
            if case .someBound = types[sym.returnType] { isWhole = true }
            var next = 0
            sym.returnType = numberSomes(sym.returnType, function: symID, arguments: opaqueArguments(of: sym), next: &next)
            if holdsUnnumberedSome(sym.returnType) {
                diagnostics.error(.unimplemented, "`some` inside a function type or a bound is not checked for one concrete type, so this compiler does not accept it (§7.3)", at: currentAST.arena[written].span)
            } else if isRequirement && !isWhole {
                diagnostics.error(.unimplemented, "`some` inside another type in a requirement's result is not checked against conformances, so this compiler does not accept it (§7.3)", at: currentAST.arena[written].span)
            }
        }
        checkPanicHandler(sym, at: fn.span)

        // Record any struct capabilities named in `using` rows (§8.3) and check `forbid` (§8.4).
        for (capExpr, capTy) in zip(fn.effects.capabilities, fn.effects.capabilities.map { resolveCapability($0) }) {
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
            for (capExpr, capTy) in zip(fn.effects.capabilities, fn.effects.capabilities.map { resolveCapability($0) }) {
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

        // What the result may write is known only once every type is resolved.
        for attribute in fn.attributes where attribute.name == "disjoint" { handledDisjoint.insert(attribute.span) }
        pendingWritableResults.append((symID, fn, currentFile))
    }

    // MARK: - Results that can write (§5.4)

    func checkWritableResults(_ files: [SourceFileAST]) {
        for (symID, decl, file) in pendingWritableResults {
            guard case .func(let sym) = symbols[symID] else { continue }
            currentFile = file
            checkBoundedList(sym, decl: decl)
            checkWritableResult(sym, decl: decl)
        }
        for file in files {
            currentFile = file.fileID
            var seen = handledDisjoint
            for attribute in file.allAttributes where attribute.name == "disjoint" && seen.insert(attribute.span).inserted {
                diagnostics.error(.typeMismatch, "`@disjoint` marks only a function or a requirement (§5.4)", at: attribute.span)
            }
        }
    }

    /// An implementation contributes no source to its result or error that the
    /// requirement does not (§5.4, §7.3).
    private func checkViewBoundNoWider(
        reqFn: FuncSymbol, implFn: FuncSymbol, protoSelf: TypeID, targetTy: TypeID, protoName: String
    ) {
        /// What the bounds in force for `f` say of its type parameters.
        func bounds(_ f: FuncSymbol) -> [SymbolID: [TypeID]] {
            var bounds = typeParamBounds
            for param in f.genericParams {
                switch param.kind {
                case .type(let own), .capabilityRow(let own), .errorSet(let own): bounds[param.symbol, default: []] += own
                case .constant: break
                }
            }
            for (param, own) in f.extensionBounds { bounds[param, default: []] += own }
            return bounds
        }
        func mayView(_ type: TypeID, _ f: FuncSymbol) -> Bool {
            !rules.conforms(type, to: symbols.escapableProtoSym, typeParamBounds: bounds(f))
        }
        let results = [implFn.returnType] + (implFn.throwsType.map { [$0] } ?? [])
        if !results.contains(where: { mayView($0, implFn) }) { return }

        /// The sources of a signature, `self` being at -1, and whether each is `through:`.
        func sources(of f: FuncSymbol) -> [Int: Bool] {
            let listed = f.attributes.filter { $0.name == "bounded" }.flatMap(\.args).compactMap { argument -> (Int, Bool)? in
                let position: Int?
                switch allASTs[f.declFileID]?.arena[argument.expr].kind {
                case .ident(let name): position = f.params.firstIndex { $0.name == name }
                case .selfLower: position = -1
                default: position = nil
                }
                return position.map { ($0, argument.label == "through") }
            }
            if !listed.isEmpty { return Dictionary(listed, uniquingKeysWith: { $0 && $1 }) }
            var found: [Int: Bool] = [:]
            func add(_ position: Int, _ mode: ParamMode, _ type: TypeID) {
                switch mode {
                case .inout: break
                case .sink: if !mayView(type, f) { return }
                case .read: if isExemptFromViewBound(type) { return }
                }
                found[position] = false
            }
            if !f.isStatic { add(-1, f.receiverMode ?? .read, targetTy) }
            for (position, param) in f.params.enumerated() {
                add(position, param.mode, f.ownerType == implFn.ownerType ? param.type : replaceProtocolSelf(param.type, protoSelf: protoSelf, with: targetTy))
            }
            return found
        }

        let allowed = sources(of: reqFn)
        for (position, isThrough) in sources(of: implFn).sorted(by: { $0.key < $1.key }) {
            if let requiredThrough = allowed[position], isThrough || !requiredThrough { continue }
            let name = position < 0 ? "self" : implFn.params[position].name
            diagnostics.error(.viewEscapes, "`\(implFn.name)` may bound its result by `\(name)`, which its requirement in `\(protoName)` does not (§5.4)", at: implFn.span)
        }
    }

    /// `through: p` must not take a view of a thread-bound value off its thread:
    /// the result and error are then `@threadbound` too (§5.4).
    private func checkThroughKeepsThread(_ sym: FuncSymbol, decl: FuncDecl, results: [TypeID]) {
        for attribute in decl.attributes where attribute.name == "bounded" {
            for argument in attribute.args where argument.label == "through" {
                let type: TypeID?
                switch allASTs[currentFile]?.arena[argument.expr].kind {
                case .ident(let name): type = sym.params.first { $0.name == name }?.type
                case .selfLower: type = sym.ownerType.map { types.intern(.nominal($0, [])) }
                default: type = nil
                }
                guard let type, rules.isThreadbound(type) else { continue }
                if results.contains(where: { $0 != types.unitType && !rules.isThreadbound($0) }) {
                    diagnostics.error(.viewEscapes, "`through:` a `@threadbound` value needs a result and error that are `@threadbound` too (§5.4)", at: argument.span)
                }
            }
        }
    }

    private func checkWritableResult(_ sym: FuncSymbol, decl: FuncDecl) {
        let results = [sym.returnType] + (sym.throwsType.map { [$0] } ?? [])
        checkThroughKeepsThread(sym, decl: decl, results: results)
        let isDisjoint = decl.attributes.contains { $0.name == "disjoint" }
        guard isDisjoint || results.contains(where: { holdsWritableView($0) }) else { return }

        // The sources the signature gives, after `@bounded` (§5.4).
        let listed = decl.attributes.filter { $0.name == "bounded" }.flatMap { $0.args.compactMap { argument -> String? in
            switch allASTs[currentFile]?.arena[argument.expr].kind {
            case .ident(let name): return name
            case .selfLower: return "self"
            default: return nil
            }
        } }
        func isListed(_ name: String) -> Bool { listed.isEmpty || listed.contains(name) }
        var parameters: [(mode: ParamMode, type: TypeID?)] = []
        if let mode = sym.receiverMode ?? (sym.ownerType != nil && !sym.isStatic ? .read : nil), isListed("self") {
            parameters.append((mode, nil))
        }
        for p in sym.params where isListed(p.name) { parameters.append((p.mode, p.type)) }

        var writable = sym.capabilities.contains { $0.isInout }
        var owned = false
        var readSources = !sym.capabilities.isEmpty
        for (mode, type) in parameters {
            switch mode {
            case .inout: writable = true; owned = true
            case .sink:
                if let type, holdsWritableView(type) { writable = true }
                if let type, !rules.isEscapable(type) { owned = true }
            case .read:
                // Arguments the default bound exempts are no source (§5.4).
                if !(type.map(isExemptFromViewBound) ?? false) { readSources = true }
            }
        }

        if isDisjoint {
            if owned || sym.capabilities.contains(where: { $0.isInout }) || !readSources {
                diagnostics.error(.typeMismatch, "`@disjoint` needs every source to be a `read` argument, receiver or capability (§5.4)", at: decl.span)
            }
            if results.allSatisfy({ rules.isEscapable($0) }) {
                diagnostics.error(.typeMismatch, "`@disjoint` needs a result that can hold a `nonescaping` value (§5.4)", at: decl.span)
            }
        } else if !writable {
            // Deferred, so that what the body does with the result is checked too.
            diagnostics.deferError(.needsDisjoint, "the result of `\(sym.name)` can write, so it needs an `inout` or writable `sink` source, or `@disjoint` (§5.4)", at: decl.span)
        }
    }

    /// §5.4: what `@bounded` may list.
    private func checkBoundedList(_ sym: FuncSymbol, decl: FuncDecl) {
        let results = [sym.returnType] + (sym.throwsType.map { [$0] } ?? [])
        /// §5.8: not move-only, at any depth.
        func isCopyable(_ type: TypeID, _ seen: Set<TypeID> = []) -> Bool {
            if seen.contains(type) { return true }
            if case .nominal(let s, _) = types[type] {
                if s == symbols.mutSpanSym || s == symbols.mutChunksSym { return false }
                if s == symbols.spanSym { return true }
                switch symbols[s] {
                case .struct(let d) where d.modifiers.contains(.unique) || d.modifiers.contains(.linear) || d.modifiers.contains(.capability): return false
                case .enum(let d) where d.modifiers.contains(.unique) || d.modifiers.contains(.linear): return false
                default: break
                }
            }
            return rules.directHeldTypes(of: type).allSatisfy { isCopyable($0, seen.union([type])) }
        }
        func mayHoldDyn(_ type: TypeID) -> Bool {
            switch types[type] {
            case .dynBound, .typeParam, .assocType: return true
            case .optional(let inner): return mayHoldDyn(inner)
            case .tuple(let elements): return elements.contains(where: mayHoldDyn)
            default: return false
            }
        }
        for attribute in decl.attributes where attribute.name == "bounded" {
            for argument in attribute.args {
                let type: TypeID, mode: ParamMode
                switch allASTs[currentFile]?.arena[argument.expr].kind {
                case .ident(let name):
                    guard let param = sym.params.first(where: { $0.name == name }) else { continue }
                    (type, mode) = (param.type, param.mode)
                case .selfLower:
                    guard let owner = sym.ownerType else { continue }
                    (type, mode) = (types.intern(.nominal(owner, [])), sym.receiverMode ?? .read)
                default:
                    continue
                }
                if argument.label == "by" {
                    let exempt = mode == .read ? isExemptFromViewBound(type) : mode == .sink && rules.isEscapable(type)
                    if exempt {
                        diagnostics.error(.viewEscapes, "`by:` lists an argument that is never a source of the result (§5.4)", at: argument.span)
                    }
                } else if argument.label == "through" {
                    if !isCopyable(type) || !results.allSatisfy({ isCopyable($0) }) {
                        diagnostics.error(.viewEscapes, "`through:` needs a `Copyable` parameter, result and error (§5.4)", at: argument.span)
                    } else if results.contains(where: mayHoldDyn) || mayHoldDyn(type) {
                        diagnostics.error(.viewEscapes, "`through:` needs types that are provably free of `dyn` (§5.4)", at: argument.span)
                    }
                }
            }
        }
    }

    private func isExemptFromViewBound(_ type: TypeID) -> Bool {
        switch types[type] {
        case .primitive(let p): return p != .str
        case .nominal(let s, _): return s == symbols.ptrSym || s == symbols.mutPtrSym
        default: return false
        }
    }

    /// Whether a value of the type holds a `MutSpan` by value (§5.8).
    private func holdsWritableView(_ type: TypeID, _ seen: Set<TypeID> = []) -> Bool {
        if seen.contains(type) { return false }
        if case .nominal(let s, _) = types[type], s == symbols.mutSpanSym || s == symbols.mutChunksSym { return true }
        if case .nominal(let s, _) = types[type], s == symbols.spanSym { return false }
        return rules.directHeldTypes(of: type).contains { holdsWritableView($0, seen.union([type])) }
    }

    /// `@panic_handler @nopanic func f(_: StrConst, _: UInt32) -> Never` (§9).
    func checkPanicHandler(_ sym: FuncSymbol, at span: SourceSpan) {
        guard sym.attributes.contains(where: { $0.name == "panic_handler" }) else { return }
        if let other = panicHandler, other != span {
            diagnostics.error(.typeMismatch, "a program has one `@panic_handler` (§9)", at: span)
        }
        panicHandler = span
        let fits = sym.attributes.contains { $0.name == "nopanic" }
            && sym.params.count == 2 && sym.params.allSatisfy { $0.label == nil && $0.mode == .read }
            && sym.params[0].type == types.strConstType && types.format(sym.params[1].type, symbols: symbols) == "UInt32"
            && sym.returnType == types.neverType && sym.throwsType == nil && sym.capabilities.isEmpty
            && sym.genericParams.isEmpty && sym.ownerType == nil
        if !fits {
            diagnostics.error(.typeMismatch, "a `@panic_handler` is written `@nopanic func f(_ file: StrConst, _ line: UInt32) -> Never` (§9)", at: span)
        }
    }

    func checkLinkageForbids(attrs: [Attribute], at span: SourceSpan) {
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
            for attr in attrs where attr.name == "naked" || attr.name == "cpu" {
                diagnostics.error(
                    .forbiddenCapability,
                    "`@\(attr.name)` is forbidden in this module (`forbid Asm`)",
                    at: attr.span
                )
            }
        }
    }

    func isCapabilityForbidden(_ capTy: TypeID) -> Bool {
        (fileForbids[currentFile]?.contains(capTy) ?? false)
            || (moduleForbids[currentModule]?.contains(capTy) ?? false)
    }

    func hasActiveCapability(_ reqCap: TypeID) -> Bool {
        usedCapabilities.insert(reqCap)
        return activeCapabilities[reqCap] != nil
    }

    func resolveWithout(_ attributes: [Attribute]) -> [TypeID] {
        attributes.filter { $0.name == "without" }.flatMap { attribute -> [TypeID] in
            handledWithout.insert(attribute.span)
            return attribute.args.map { argument in
                let capability = resolveExprAsType(argument.expr)
                if capability == types.errorType {
                    diagnostics.error(.noMember, "`@without` names no capability here (§8.5)", at: currentAST.arena[argument.expr].span)
                }
                requireCapability(capability, at: attribute.span)
                return capability
            }
        }
    }

    /// `@threadbound` marks a type, and nothing else (§12.7).
    func checkThreadboundPlacement(_ files: [SourceFileAST]) {
        var seen: Set<SourceSpan> = []
        for file in files {
            for attribute in file.allAttributes where attribute.name == "threadbound" && seen.insert(attribute.span).inserted {
                if !handledThreadbound.contains(attribute.span) {
                    diagnostics.error(.typeMismatch, "`@threadbound` is written only on a `struct` or `enum` (§12.7)", at: attribute.span)
                }
            }
        }
    }

    /// `@stack(max:)` states a budget where the body is unknown (§12.7). Budgets are
    /// compared with frame sizes, which only code generation knows.
    func checkStackPlacement(_ files: [SourceFileAST]) {
        var seen: Set<SourceSpan> = []
        for file in files {
            for attribute in file.allAttributes where attribute.name == "stack" && seen.insert(attribute.span).inserted {
                if handledStack.contains(attribute.span) {
                    diagnostics.warning(.deferredToCodegen, "this stack budget is checked in full only when code is generated", at: attribute.span)
                } else {
                    diagnostics.error(.typeMismatch, "`@stack` is written only on a protocol requirement, before an `fn` type, or on a function that suspends and is not generic (§12.7)", at: attribute.span)
                }
            }
        }
    }

    /// `@without` is checked on functions and requirements; anywhere else it is rejected.
    func checkUnhandledWithout(_ files: [SourceFileAST]) {
        for file in files {
            currentFile = file.fileID
            var seen = handledWithout
            for attribute in file.allAttributes where attribute.name == "without" && seen.insert(attribute.span).inserted {
                diagnostics.error(.typeMismatch, "`@without` marks only a function, a requirement, a `deinit` or a function type (§8.5)", at: attribute.span)
            }
        }
    }

    func isSuspend(_ cap: TypeID) -> Bool {
        if case .nominal(let sym, _) = types[cap] { return sym == symbols.builtinCapabilities["Suspend"] }
        return false
    }

    func noteDynamicUse(_ type: TypeID, at span: SourceSpan) {
        if case .nominal(let sym, let args) = types[type], case .protocol = symbols[sym] {
            var pinned: Set<String> = [], suspending: Set<String> = []
            for case .pin(let name, let value) in args {
                pinned.insert(name)
                if case .row(let row) = value, row.contains(where: { isSuspend($0.cap) }) { suspending.insert(name) }
            }
            dynamicUses.append((sym, pinned, suspending, span))
        }
    }

    /// §7.3 rule 3: what is called through a witness table has no body to measure,
    /// so a requirement that may suspend says how much stack it needs.
    func checkSuspendingRequirementsHaveBudgets() {
        var reported: Set<SourceSpan> = []
        checkDynCompatibility()
        for use in dynamicUses {
            var seen: Set<SymbolID> = []
            var work = [use.protocolSym]
            while let sym = work.popLast() {
                guard seen.insert(sym).inserted, case .protocol(let p) = symbols[sym] else { continue }
                for parent in p.superProtocols {
                    if case .nominal(let parentSym, _) = types[parent] { work.append(parentSym) }
                }
                for (name, method) in p.methods.sorted(by: { $0.key < $1.key }) {
                    guard case .func(let f) = symbols[method], f.receiverMode != .sink, !f.isStatic,
                          f.capabilities.contains(where: { entry in
                              if isSuspend(entry.cap) { return true }
                              // A row that a pin fills in counts as one written.
                              if case .assocType(_, _, let row) = types[entry.cap] { return use.suspending.contains(row) }
                              return false
                          }),
                          !f.attributes.contains(where: { $0.name == "stack" }),
                          reported.insert(use.span).inserted
                    else { continue }
                    diagnostics.error(.typeMismatch, "`\(p.name)` cannot be used here: its suspending requirement `\(name)` declares no `@stack(max: N)` (§7.3, §12.7)", at: use.span)
                }
            }
        }
    }

    /// §7.3 rules 1 and 2, for every protocol used as `dyn P` or as a capability.
    private func checkDynCompatibility() {
        var reported: Set<SourceSpan> = []
        for use in dynamicUses {
            var seen: Set<SymbolID> = []
            var work = [use.protocolSym]
            while let sym = work.popLast() {
                guard seen.insert(sym).inserted, case .protocol(let p) = symbols[sym], !p.isBuiltin else { continue }
                for parent in p.superProtocols {
                    if case .nominal(let parentSym, _) = types[parent] { work.append(parentSym) }
                }
                let members = Set(p.assocTypes.keys).union(p.assocRows.keys).union(p.assocSets.keys)
                if let unpinned = members.subtracting(use.pinned).sorted().first, reported.insert(use.span).inserted {
                    diagnostics.error(.typeMismatch, "`\(p.name)` cannot be used as `dyn` or as a capability until `\(unpinned)` is pinned (§7.3)", at: use.span)
                }
                for (name, method) in p.methods.sorted(by: { $0.key < $1.key }) {
                    guard case .func(let f) = symbols[method], f.receiverMode != .sink, !f.isStatic else { continue }
                    let why: String
                    if !f.genericParams.isEmpty {
                        why = "has generic parameters of its own"
                    } else if f.params.contains(where: { takesSome($0.type) }) {
                        why = "has a `some` parameter, which is a generic one"
                    } else if (f.params.map(\.type) + [f.returnType]).contains(where: { mentions(sym, in: $0) }) {
                        why = "mentions `Self` outside its receiver"
                    } else {
                        continue
                    }
                    if reported.insert(use.span).inserted {
                        diagnostics.error(.typeMismatch, "`\(p.name)` cannot be used as `dyn` or as a capability: `\(name)` \(why) (§7.3)", at: use.span)
                    }
                }
            }
        }
    }

    private func takesSome(_ type: TypeID) -> Bool {
        if case .someBound = types[type] { return true }
        return rules.directHeldTypes(of: type).contains { takesSome($0) }
    }

    private func mentions(_ symbol: SymbolID, in type: TypeID) -> Bool {
        switch types[type] {
        case .nominal(let sym, let args):
            return sym == symbol || args.contains { if case .type(let t) = $0 { return mentions(symbol, in: t) }; return false }
        case .optional(let inner), .array(let inner, _):
            return mentions(symbol, in: inner)
        case .tuple(let elements):
            return elements.contains { mentions(symbol, in: $0) }
        case .function(_, _, _, _, let params, _, _, let result):
            return params.contains { mentions(symbol, in: $0.type) } || mentions(symbol, in: result)
        default:
            return false
        }
    }

    func resolveRow(_ effects: EffectClause) -> [CapEntry] {
        let saved = allowsRowProjection
        allowsRowProjection = true
        defer { allowsRowProjection = saved }
        return CapEntry.row(splicingPins(zip(effects.capabilities, effects.inoutCapabilities).map {
            let cap = resolveCapability($0)
            noteDynamicUse(cap, at: currentAST.arena[$0].span)
            requireCapability(cap, at: currentAST.arena[$0].span)
            if $1 && isSuspend(cap) {
                diagnostics.error(.typeMismatch, "`Suspend` is always `read` (§12.7)", at: currentAST.arena[$0].span)
            }
            return CapEntry(cap: cap, isInout: $1)
        }))
    }

    /// Every capability in a callee's row is in scope with at least the required mode (§8.2).
    func requireRow(_ row: [CapEntry], at span: SourceSpan) {
        for entry in row {
            let name = types.format(entry.cap, symbols: symbols)
            usedCapabilities.insert(entry.cap)
            guard let isInout = activeCapabilities[entry.cap] else {
                if inferredRow != nil {
                    inferredRow?.append(entry)
                    continue
                }
                diagnostics.error(isCapabilityForbidden(entry.cap) ? .forbiddenCapability : .missingCapability, "call requires capability `\(name)` which is not in scope", at: span)
                continue
            }
            if entry.isInout && !isInout && !useInoutWhileInferring(entry.cap) {
                diagnostics.error(.missingCapability, "call requires `inout \(name)`, but it is bound `read`", at: span)
            }
        }
    }

    func requireBuiltinCapability(_ names: [String], operation: String, at span: SourceSpan) {
        let capTypes = names.compactMap { symbols.builtinCapabilities[$0] }.map { types.intern(.nominal($0, [])) }
        for ct in capTypes where hasActiveCapability(ct) {
            return
        }
        let label = names.joined(separator: " or ")
        diagnostics.error(
            capTypes.allSatisfy { isCapabilityForbidden($0) } ? .forbiddenCapability : .missingCapability,
            "\(operation) requires capability `\(label)`",
            at: span
        )
    }

    func nominalSelfType(symID: SymbolID, genericParams: [GenericParamInfo]) -> TypeID {
        let args: [TypeArg] = genericParams.map { gp in
            switch gp.kind {
            case .type: return .type(types.intern(.typeParam(gp.symbol)))
            case .constant: return .const(.param(gp.symbol))
            case .capabilityRow: return .row([CapEntry(cap: types.intern(.typeParam(gp.symbol)), isInout: false)])
            case .errorSet: return .errors([types.intern(.typeParam(gp.symbol))])
            }
        }
        return types.intern(.nominal(symID, args))
    }
}
