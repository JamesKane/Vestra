import VestraCore
import VestraDiagnostics
import VestraSyntax

// Declaration bodies, blocks and statements.
extension TypeChecker {
    // MARK: - Pass 3: Body Type Checking

    func checkBodies(in ast: SourceFileAST) {
        currentFile = ast.fileID
        currentModule = fileModules[ast.fileID]!
        currentAST = ast
        pendingBuiltinCalls = [:]
        caseLabels = [:]
        pendingGenericFunc = [:]
        calleeFuncSymbol = [:]
        // Expression numbers are a file's own.
        typeNames = []
        callTargets = []
        writtenElements = [:]
        pendingOwner = [:]
        comptimeHeads = []

        for declID in ast.declarations {
            checkDeclBody(declID)
        }
        allCalleeFuncSymbols[ast.fileID] = calleeFuncSymbol
    }

    /// A reflective default is checked again for each type of field it is adopted
    /// over: `self[f]` is of that type, and `Self.make` must produce it (§10).
    func checkAdoptedDefaults(in files: [SourceFileAST]) {
        var jobs: [(adoption: Int, name: String, field: TypeID, isLet: Bool)] = []
        /// The fields that each job's copy of the body stands for.
        var fieldsOfJob: [Int: [Int]] = [:]
        for (index, adoption) in adoptions.enumerated() {
            guard case .protocol(let proto) = symbols[adoption.protocolSym],
                  case .nominal(let target, let args) = types[adoption.target],
                  case .struct(let record) = symbols[target] else { continue }
            let subst = rules.buildSubstitution(params: record.genericParams, args: args)
            for name in proto.reflectiveDefaults.keys.sorted() {
                var seen: [String: Int] = [:]
                for (position, field) in record.fields.enumerated() {
                    let type = rules.substitute(field.type, with: subst)
                    let key = "\(type.rawValue) \(!field.isMutable)"
                    if seen[key] == nil {
                        seen[key] = jobs.count
                        jobs.append((index, name, type, !field.isMutable))
                    }
                    fieldsOfJob[seen[key]!, default: []].append(position)
                }
            }
        }
        // The flow checks read the types of the last pass over a body, so the
        // types that are most restricted go last.
        func rank(_ type: TypeID) -> Int {
            rules.isCopyable(type) ? 0 : rules.isDiscardable(type) ? 1 : 2
        }
        for (number, job) in jobs.enumerated().sorted(by: { (rank($0.element.field), $0.offset) < (rank($1.element.field), $1.offset) }) {
            let adoption = adoptions[job.adoption]
            guard case .protocol(let proto) = symbols[adoption.protocolSym], let adopted = proto.reflectiveDefaults[job.name],
                  let ast = files.first(where: { $0.fileID == adopted.fileID }),
                  case .function(let fn) = ast.arena[adopted.declID].kind else { continue }
            currentFile = ast.fileID
            currentModule = fileModules[ast.fileID]!
            currentAST = ast
            pendingBuiltinCalls = [:]
            caseLabels = [:]
            pendingGenericFunc = [:]
            calleeFuncSymbol = allCalleeFuncSymbols[ast.fileID] ?? [:]
            typeNames = []
        callTargets = []
            writtenElements = [:]
            pendingOwner = [:]
            comptimeHeads = []
            let savedGen = pushGenericScope(proto.genericParams)
            let savedSelf = currentSelfType, savedBounds = typeParamBounds
            currentSelfType = nominalSelfType(symID: adoption.protocolSym, genericParams: proto.genericParams)
            let savedProjections = assumeSelfConforms()
            typeParamBounds = adoption.bounds
            forgetOptionalNotes(within: ast.arena[adopted.declID].span)
            let before = diagnostics.diagnostics.count
            reflectedField = job.field
            isInReflectiveDefault = true
            checkFuncBody(fn, symID: adopted.symID, ownerType: adoption.protocolSym)
            isInReflectiveDefault = false
            reflectedField = nil
            if case .nominal(let target, _) = types[adoption.target] {
                let key = ReflectiveDefaultKey(protocolSym: adoption.protocolSym, target: target, name: job.name)
                let copy = keepReflectiveCopy()
                reflectiveAdopters[key] = (adoption.target, adoption.bounds)
                for field in fieldsOfJob[number] ?? [] { reflectiveCopies[key, default: [:]][field] = copy }
            }
            if diagnostics.diagnostics.count > before {
                diagnostics.error(
                    .typeMismatch,
                    "`\(types.format(adoption.target, symbols: symbols))` cannot adopt `\(job.name)` from `\(proto.name)`: it does not check for a field of type `\(types.format(job.field, symbols: symbols))` (§10)",
                    at: adoption.span)
            }
            typeParamBounds = savedBounds
            genericScope = savedGen
            currentSelfType = savedSelf
            rules.projectionBounds = savedProjections
        }
    }

    /// In a protocol `Self` is written as the protocol, and is a type that
    /// conforms to it (§7.3). Gives what was assumed before.
    func assumeSelfConforms() -> [TypeID: [TypeID]] {
        let before = rules.projectionBounds
        if let type = currentSelfType { rules.projectionBounds[type, default: []].append(type) }
        return before
    }

    /// `asm { "..." }` as a declaration (§12.3).
    private func checkModuleAsm(_ declID: DeclID, _ stmt: StmtID) {
        let node = currentAST.arena[stmt]
        guard case .asm(let args, _) = node.kind else { return }
        for arg in args {
            switch arg.kind {
            case .constant, .symbol:
                break
            default:
                diagnostics.error(.typeMismatch, "module-level `asm` takes only `const` and `sym` operands (§12.3)", at: arg.span)
            }
        }
        if !currentAST.arena.commentedDecls.contains(declID) {
            diagnostics.error(.forbiddenCapability, "module-level `asm` needs a `// Safety:` comment (§12.3)", at: node.span)
        }
        guard let asmSym = symbols.builtinCapabilities["Asm"] else { return }
        let asm = types.intern(.nominal(asmSym, []))
        if isCapabilityForbidden(asm) {
            diagnostics.error(.forbiddenCapability, "module-level `asm` is rejected under `forbid Asm` (§12.3)", at: node.span)
        }
        let saved = activeCapabilities
        activeCapabilities[asm] = false
        pushScope()
        // It is written out once, so its labels may have names.
        namedAsmLabels = true
        _ = checkStmt(stmt, expectedExprType: nil)
        namedAsmLabels = false
        popScope()
        activeCapabilities = saved
    }

    func checkDeclBody(_ declID: DeclID) {
        if isCheckingDefaultsOnly {
            switch currentAST.arena[declID].kind {
            case .function, .struct, .enum, .extension, .protocol: break
            default: return
            }
        }
        switch currentAST.arena[declID].kind {
        case .typeAlias:
            break

        case .moduleAsm(let stmt):
            checkModuleAsm(declID, stmt)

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
            checkPredicateTypes(sSym.wherePredicates)
            for m in s.members {
                switch m {
                case .decl(let mDeclID):
                    if case .function(let fn) = currentAST.arena[mDeclID].kind,
                       let mSymID = declSymbols[currentFile]?[mDeclID] {
                        validateWhenAttributes(fn.attributes)
                        checkFuncBody(fn, symID: mSymID, ownerType: symID)
                    }
                case .deinit(_, _, let body, let span):
                    checkDeinitBody(body, owner: s.name, at: span)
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
            checkPredicateTypes(eSym.wherePredicates)
            for m in e.members {
                if case .deinit(_, _, let body, let span) = m {
                    checkDeinitBody(body, owner: e.name, at: span)
                }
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
            sealed("comptime") { checkBlockInFreshScope(block, expected: types.unitType) }
            isInComptimeContext = savedComptime

        case .const(let c):
            validateWhenAttributes(c.attributes)
            let savedComptime = isInComptimeContext
            isInComptimeContext = true
            let expected = c.type.map { resolveType($0) }
            let valTy = expected ?? types.defaultLiteralType(checkExpr(c.value, expected: expected))
            if let expected {
                let got = checkExpr(c.value, expected: expected)
                checkAssignable(from: got, to: expected, at: currentAST.arena[c.value].span)
            }
            isInComptimeContext = savedComptime
            for proto in [symbols.copyableProtoSym, symbols.discardableProtoSym, symbols.escapableProtoSym]
            where !rules.conforms(valTy, to: proto, typeParamBounds: typeParamBounds) {
                diagnostics.error(.typeMismatch, "each use of a `const` writes its value out, so `\(types.format(valTy, symbols: symbols))`, which is not `\(symbols.name(of: proto))`, cannot be one\(valTy == types.strType ? ": write `StrConst`" : "") (§4.3)", at: c.span)
                break
            }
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
            let isThreadLocal = st.attributes.contains { $0.name == "thread_local" }
            // A `static` lives as long as the program, so what its cells keep is not
            // lost. A thread's instance ends with the thread.
            if isThreadLocal && !rules.conforms(expected, to: symbols.discardableProtoSym, typeParamBounds: typeParamBounds) {
                diagnostics.error(.linearNotConsumed, "the instance of a `@thread_local static` ends with its thread, so the type of `\(st.name)` may not be `linear` (§4.3)", at: st.span)
            } else if rules.holdsLinearOutsideCell(expected) {
                diagnostics.error(.linearNotConsumed, "`static` `\(st.name)` is never consumed, so it may hold a `linear` value only inside a `RawCell`, as a lock does (§4.3)", at: st.span)
            }
            if !isThreadLocal && !rules.isShareable(expected) {
                diagnostics.error(
                    .notShareable,
                    "`static` `\(st.name)` must have a `Shareable` type, found `\(types.format(expected, symbols: symbols))`",
                    at: st.span
                )
            }
            if isThreadLocal, st.attributes.contains(where: { $0.name == "extern" }),
               let weak = st.attributes.first(where: { $0.name == "weak" }) {
                diagnostics.error(
                    .typeMismatch,
                    "an `@extern` `@thread_local` may not be `@weak`, since `access` could not tell that `\(st.name)` is missing (§4.3)", at: weak.span)
            }
            // A fiber may leave a value there and go on on another thread.
            if isThreadLocal && !rules.conforms(expected, to: symbols.sendableProtoSym, typeParamBounds: typeParamBounds) {
                diagnostics.error(
                    .typeMismatch,
                    "`@thread_local static` `\(st.name)` must have a `Sendable` type, found `\(types.format(expected, symbols: symbols))` (§4.3)",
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
            let isExtern = st.attributes.contains { $0.name == "extern" }
            if let val = st.value {
                if isNoInit || isExtern {
                    diagnostics.error(.typeMismatch, "a `@\(isNoInit ? "noinit" : "extern") static` has no initializer (§4.3)", at: currentAST.arena[val].span)
                }
                // Initialized at compile time (§4.3).
                let savedComptime = isInComptimeContext
                isInComptimeContext = true
                isInStaticInitializer = true
                let got = checkExpr(val, expected: expected)
                isInStaticInitializer = false
                isInComptimeContext = savedComptime
                checkAssignable(from: got, to: expected, at: currentAST.arena[val].span)
            } else if !isNoInit && !isExtern && !currentAST.isInterface {
                diagnostics.error(.typeMismatch, "`static` `\(st.name)` needs an initializer (§4.3)", at: st.span)
            }

        case .protocol(let p):
            validateWhenAttributes(p.attributes)
            guard let symID = declSymbols[currentFile]?[declID], case .protocol(let pSym) = symbols[symID] else { return }
            let savedGen = pushGenericScope(pSym.genericParams)
            let savedSelf = currentSelfType
            currentSelfType = nominalSelfType(symID: symID, genericParams: pSym.genericParams)
            let savedProjections = assumeSelfConforms()
            defer { rules.projectionBounds = savedProjections }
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
                    sealed("comptime") { checkBlockInFreshScope(block, expected: types.unitType) }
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

    /// A default is evaluated where the argument is left out, so it may not name
    /// the parameters (§7.1). The row it needs is the caller's.
    private func checkDefaults(_ fn: FuncDecl, _ fSym: FuncSymbol, symID: SymbolID) {
        for (index, (param, info)) in zip(fn.params, fSym.params).enumerated() {
            guard let value = param.defaultValue else { continue }
            let span = currentAST.arena[value].span
            if info.mode == .inout {
                diagnostics.error(.typeMismatch, "an `inout` parameter has no default", at: span)
                continue
            }
            let savedRow = inferredRow, savedScopes = scopes, savedCaps = activeCapabilities
            inferredRow = []
            scopes = [[:]]
            activeCapabilities = [:]
            let called = Set(calleeFuncSymbol.keys)
            let savedDefault = currentDefault
            currentDefault = (symID, index)
            checkAssignable(from: checkExpr(value, expected: info.type), to: info.type, at: span)
            currentDefault = savedDefault
            if defaultRows[symID]?[index] == nil {
                defaultCallees[symID, default: [:]][index] = calleeFuncSymbol.filter { !called.contains($0.key) }.map(\.value)
                defaultRows[symID, default: [:]][index] = inferredRow ?? []
            } else if !isCheckingDefaultsOnly, defaultExpandsForever(symID, index) {
                diagnostics.error(.typeMismatch, "this default argument evaluates itself, without end (§7.1)", at: span)
            }
            inferredRow = savedRow
            scopes = savedScopes
            activeCapabilities = savedCaps
        }
    }

    private func methodSymbol(_ name: String, of symbol: SymbolID) -> SymbolID? {
        switch symbols[symbol] {
        case .struct(let s): return s.methods[name]
        case .enum(let e): return e.methods[name]
        default: return nil
        }
    }

    /// The promises of the body being checked (§8.5, §9.1, §12.3).
    var promises: Promises {
        Promises(without: currentWithout, noFloat: isInNoFloatFunction, noPanic: isInNoPanicFunction)
    }

    /// For what is run without being written as a call.
    func requirePromises(_ promises: Promises, of symbol: SymbolID, _ what: String, at span: SourceSpan) {
        guard case .func(let f) = symbols[symbol], !f.isBuiltin else { return }
        for cap in promises.without where !f.without.contains(cap) {
            diagnostics.error(.forbiddenCapability, "\(what) `\(f.name)`, which is not `@without(\(types.format(cap, symbols: symbols)))` (§8.5)", at: span)
        }
        if promises.noFloat && !build.noFloat && !f.attributes.contains(where: { $0.name == "nofp" }) {
            diagnostics.error(.typeMismatch, "\(what) `\(f.name)`, which is not `@nofp` (§12.3)", at: span)
        }
        if promises.noPanic && !f.attributes.contains(where: { $0.name == "nopanic" }) {
            diagnostics.error(.noPanicViolation, "\(what) `\(f.name)`, which is not `@nopanic` (§9.1)", at: span)
        }
    }

    /// A default is evaluated in the caller's capability row (§7.1).
    /// What leaving these arguments out calls and needs, the defaults that those
    /// calls leave out in turn included.
    func defaultNeeds(_ function: SymbolID, _ parameters: [Int]) -> (callees: [SymbolID], row: [CapEntry]) {
        var callees: [SymbolID] = [], row: [CapEntry] = [], seen: Set<String> = []
        var pending = parameters.map { (function, $0) }
        while let (function, parameter) = pending.popLast() {
            guard seen.insert("\(function.rawValue).\(parameter)").inserted else { continue }
            callees += defaultCallees[function]?[parameter] ?? []
            row += defaultRows[function]?[parameter] ?? []
            for call in nestedDefaults[function]?[parameter] ?? [] {
                pending += call.parameters.map { (call.function, $0) }
            }
        }
        return (callees, row)
    }

    private func defaultExpandsForever(_ function: SymbolID, _ parameter: Int) -> Bool {
        var seen: Set<String> = []
        var pending = nestedDefaults[function]?[parameter] ?? []
        while let call = pending.popLast() {
            if call.function == function && call.parameters.contains(parameter) { return true }
            for next in call.parameters where seen.insert("\(call.function.rawValue).\(next)").inserted {
                pending += nestedDefaults[call.function]?[next] ?? []
            }
        }
        return false
    }

    func checkOmittedDefaults() {
        for call in omittedDefaults {
            for callee in Set(defaultNeeds(call.function, call.parameters).callees) {
                requirePromises(call.promises, of: callee, "a default argument evaluated here calls", at: call.span)
                // It runs on the caller's stack (§12.7).
                if case .func(let f) = symbols[callee], f.capabilities.contains(where: { isSuspend($0.cap) }) {
                    defaultSuspendCalls[call.span, default: []].append(callee)
                    if let from = call.node { flowEvents.append(FlowEvent(from: from, kind: .call(callee), span: call.span)) }
                }
            }
            if let first = call.parameters.first(where: { defaultNeeds(call.function, [$0]).row.contains { isSuspend($0.cap) } }) {
                suspendingDefaults[call.span] = call.written.filter { $0 > first }.count
            }
            // An earlier default's value is held while a later one runs (§12.7).
            if let last = call.parameters.last(where: { defaultNeeds(call.function, [$0]).row.contains { isSuspend($0.cap) } }),
               case .func(let f) = symbols[call.function],
               call.parameters.contains(where: { $0 < last && rules.isThreadbound(f.params[$0].type) }) {
                diagnostics.error(.threadboundSuspend, "a `@threadbound` default argument is held while a later default suspends (§12.7)", at: call.span)
            }
            let needed = defaultNeeds(call.function, call.parameters).row
            for entry in needed {
                if let isInout = call.active[entry.cap], isInout || !entry.isInout { continue }
                diagnostics.error(
                    .missingCapability,
                    "a default argument evaluated here requires capability `\(types.format(entry.cap, symbols: symbols))`, which is not in scope",
                    at: call.span)
            }
        }
    }

    /// A capability struct with no method and only `private let` fields has
    /// nothing to use: its entry in a row is what it is for (§8.1).
    private func isProofOnly(_ capability: TypeID) -> Bool {
        guard case .nominal(let sym, _) = types[capability], case .struct(let s) = symbols[sym] else { return false }
        return s.modifiers.contains(.capability) && s.methods.isEmpty
            && s.fields.allSatisfy { $0.visibility == .private && !$0.isMutable }
    }

    func checkFuncBody(_ fn: FuncDecl, symID: SymbolID, ownerType: SymbolID?) {
        if case .func(let fSym) = symbols[symID], fSym.declModuleID != symbols.coreModuleID { checkDeclaredShape(fn, fSym) }
        if case .func(let fSym) = symbols[symID] {
            let savedGen = pushGenericScope(fSym.genericParams)
            checkDefaults(fn, fSym, symID: symID)
            genericScope = savedGen
        }
        if isCheckingDefaultsOnly { return }
        guard let body = fn.body, case .func(let fSym) = symbols[symID] else { return }
        let savedBounds = typeParamBounds
        defer { typeParamBounds = savedBounds }
        for param in fSym.genericParams {
            switch param.kind {
            case .type(let bounds), .capabilityRow(let bounds), .errorSet(let bounds):
                if !bounds.isEmpty { typeParamBounds[param.symbol] = bounds }
            case .constant: break
            }
        }
        for (param, bounds) in fSym.extensionBounds { typeParamBounds[param, default: []] += bounds }
        // What a bound's `where` promises of this function's own parameters holds in
        // every later pass over it, so it is not undone with what follows.
        for param in typeParamBounds.keys.sorted(by: { $0.rawValue < $1.rawValue }) { assumeRequirements(of: param) }
        let savedProjections = rules.projectionBounds, savedPins = rules.projectionPins
        defer { rules.projectionBounds = savedProjections; rules.projectionPins = savedPins }
        for requirement in methodConstraints[symID] ?? [] {
            rules.projectionBounds[requirement.subject, default: []] += requirement.bounds
            if let wanted = requirement.equals { rules.projectionPins[requirement.subject] = wanted }
        }
        let savedGen = pushGenericScope(fSym.genericParams)
        let savedRet = currentReturnType
        let savedOwner = opaqueOwner
        let savedHidden = (hiddenBindings, hiddenArguments, nextHiddenSlot, hiddenParameterTypes)
        hiddenParameterTypes = []
        opaqueOwner = symID
        hiddenBindings = [:]
        hiddenArguments = opaqueArguments(of: fSym)
        let resultSlots = ownSlots(in: fSym.returnType)
        nextHiddenSlot = resultSlots.count
        defer {
            opaqueOwner = savedOwner
            (hiddenBindings, hiddenArguments, nextHiddenSlot, hiddenParameterTypes) = savedHidden
        }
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
        let savedFeatures = cpuFeatures
        defer { cpuFeatures = savedFeatures }
        cpuFeatures = namedFeatures(fn.attributes, in: currentAST)
        let savedNoPanic = isInNoPanicFunction
        defer { isInNoPanicFunction = savedNoPanic }
        isInNoPanicFunction = fn.attributes.contains { $0.name == "nopanic" }
        let savedNoFloat = isInNoFloatFunction, savedReported = reportedFloat
        defer { isInNoFloatFunction = savedNoFloat; reportedFloat = savedReported }
        isInNoFloatFunction = build.noFloat || fn.attributes.contains { $0.name == "nofp" }
        reportedFloat = false
        for type in fSym.params.map(\.type) + [fSym.returnType] { requireNoFloat(type, at: fn.span) }
        isInComptimeContext = fn.isComptime || savedComptime
        checkPredicateTypes(fSym.wherePredicates)
        currentReceiverMode = fn.receiverMode
        // A generic function is written out once for each of its types.
        let savedNamedLabels = namedAsmLabels
        namedAsmLabels = fn.attributes.contains { $0.name == "naked" } && genericScope.isEmpty
        defer { namedAsmLabels = savedNamedLabels }
        loopStack = []
        inferredRow = nil
        inferredErrors = nil
        currentWithout = fSym.without
        activeCapabilities = Dictionary(fSym.capabilities.map { ($0.cap, $0.isInout) }, uniquingKeysWith: { $0 || $1 })

        let savedNode = currentNode, savedFunctions = localFunctions
        currentNode = .function(symID)
        localFunctions = [:]
        functionsWithBody.insert(symID)
        defer { currentNode = savedNode; localFunctions = savedFunctions }

        var named: Set<String> = []
        for p in fSym.params where p.name != "_" && !named.insert(p.name).inserted {
            diagnostics.error(.typeMismatch, "two parameters are named `\(p.name)`", at: fn.span)
        }

        pushScope()
        for (i, p) in fSym.params.enumerated() {
            // Each `some` written in a parameter is a type of its own (§7.3).
            var next = 0
            let type = numberSomes(p.type, function: symID, arguments: [], parameter: i, next: &next)
            if next > 0 { hiddenParameterTypes.append(.type(type)) }
            bindLocal(p.name, type: type, isMutable: p.mode == .inout, isOwned: p.mode == .sink, id: .parameter(i))
            if p.mode == .inout { readDynBindings.remove(p.name) }
            localFunctions[p.name] = .parameter(symID, i)
        }
        joinNextBlock()
        asmHere = []
        let savedUsed = usedCapabilities
        defer { usedCapabilities = savedUsed }
        usedCapabilities = []
        let bodyTy = checkBlock(body, expected: fSym.returnType)
        checkAsm(row: fSym.capabilities)
        for entry in fSym.capabilities where !usedCapabilities.contains(entry.cap) && !isProofOnly(entry.cap)
            // What the package `image` asks for is a promise of its caller's (§13.4).
            && !(build.opensImages && symbols[fSym.declModuleID].fullName == "image") {
            diagnostics.warning(.unusedCapability, "`\(fSym.name)` never uses `\(types.format(entry.cap, symbols: symbols))` (§8.1)", at: fn.span)
        }
        // A `@naked` function's `asm` returns for it (§12.3).
        if fSym.returnType != types.unitType && !fn.attributes.contains(where: { $0.name == "naked" }) && bodyTy != types.neverType && bodyTy != types.errorType && completes(block: body) {
            checkAssignable(from: bodyTy, to: fSym.returnType, at: body.span)
        }
        if !resultSlots.isEmpty {
            // A body that never returns needs no type, unless one has to be laid out.
            var isWhole = false
            if case .someBound = types[fSym.returnType] { isWhole = true }
            resolveHidden(resultSlots, of: symID, at: fn.span, required: !isWhole)
        }
        popScope()

        currentWithout = []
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

    /// Gives each `some` in `slots` the one type that everything put there has
    /// (§7.3).
    func resolveHidden(_ slots: [Int], of function: SymbolID, at span: SourceSpan, required: Bool) {
        let name = symbols.name(of: function)
        func isOwn(_ type: TypeID) -> OpaqueOrigin? {
            if case .someBound(_, let origin?) = types[type], origin.function == function, origin.parameter == nil { return origin }
            return nil
        }
        var failed = false
        for slot in slots {
            let given = hiddenBindings[slot] ?? []
            var first: TypeID? = nil
            for binding in given where isOwn(binding.type) == nil {
                let type = rules.reveal(binding.type)
                // A parameter's nested `some` has no identity of its own yet.
                if holdsUnnumberedSome(type) {
                    failed = true
                    diagnostics.error(.unimplemented, "a `some` result that is made of a parameter's nested `some` is not checked, so this compiler does not accept it (§7.3)", at: binding.span ?? span)
                    break
                }
                guard let wanted = first else { first = type; continue }
                if type != wanted {
                    failed = true
                    diagnostics.error(.typeMismatch, "a `some` result is one concrete type: here `\(types.format(type, symbols: symbols))`, elsewhere `\(types.format(wanted, symbols: symbols))` (§7.3)", at: binding.span ?? span)
                    break
                }
            }
            if let first {
                opaqueDefinitions[OpaqueSlot(function: function, slot: slot)] = (first, span)
            } else if required || !given.isEmpty {
                failed = true
                diagnostics.error(.typeMismatch, "nothing gives the `some` result of `\(name)` a concrete type (§7.3)", at: span)
            }
        }
        if failed { return }
        // One `some` of this function put into another, or the same one at other
        // generic arguments, has to come to the same type.
        for slot in slots {
            guard let found = opaqueDefinitions[OpaqueSlot(function: function, slot: slot)] else { continue }
            for binding in hiddenBindings[slot] ?? [] {
                guard let origin = isOwn(binding.type) else { continue }
                let other = opaqueDefinitions[origin.key].map { rules.instantiate($0.type, of: function, at: origin.arguments) }
                // Given other types for its `some` parameters, it may hide another.
                let isAsDeclared = origin.arguments == hiddenArguments + hiddenParameterTypes || !holdsParameterSome(found.type)
                if other != found.type || !isAsDeclared {
                    diagnostics.error(.typeMismatch, "a `some` result is one concrete type: `\(types.format(binding.type, symbols: symbols))` here is not `\(types.format(found.type, symbols: symbols))` (§7.3)", at: binding.span ?? span)
                }
            }
        }
    }

    /// Results that are only each other have no concrete type.
    func checkOpaqueCycles() {
        for start in opaqueDefinitions.keys.sorted(by: { ($0.function, $0.slot) < ($1.function, $1.slot) }) {
            var seen: Set<OpaqueSlot> = []
            var current = start
            if let found = opaqueDefinitions[start], holdsHidden(start, in: found.type) {
                diagnostics.error(.typeMismatch, "the `some` result of `\(symbols.name(of: start.function))` would hold itself (§7.3)", at: found.span)
                continue
            }
            while let found = opaqueDefinitions[current], case .someBound(_, let origin?) = types[found.type], origin.parameter == nil {
                guard seen.insert(current).inserted else { break }
                current = origin.key
                if current == start {
                    diagnostics.error(.typeMismatch, "nothing gives the `some` result of `\(symbols.name(of: start.function))` a concrete type (§7.3)", at: opaqueDefinitions[start]!.span)
                    break
                }
            }
        }
    }

    /// Whether `type` is built around the hidden type at `slot`, which would then
    /// be a type inside itself.
    private func holdsHidden(_ slot: OpaqueSlot, in type: TypeID) -> Bool {
        var seen: Set<TypeID> = []
        func argument(_ arg: TypeArg) -> Bool {
            if case .type(let t) = arg { return nested(t, inside: true) }
            return false
        }
        func nested(_ type: TypeID, inside: Bool) -> Bool {
            if case .someBound(_, let origin?) = types[type] {
                guard origin.parameter == nil else { return false }
                if origin.key == slot { return inside }
                guard seen.insert(type).inserted else { return false }
                // What another result hides may hold what it was given.
                if origin.arguments.contains(where: argument) { return true }
                guard let found = opaqueDefinitions[origin.key] else { return false }
                return nested(found.type, inside: inside)
            }
            switch types[type] {
            case .nominal(_, let args): return args.contains(where: argument)
            case .optional(let inner), .array(let inner, _): return nested(inner, inside: true)
            case .tuple(let elements): return elements.contains { nested($0, inside: true) }
            case .closure(let index): return types.closures[index].captures.contains { nested($0.type, inside: true) }
            default: return false
            }
        }
        return nested(type, inside: false)
    }

    /// `Type`, `Field` and `Case` values exist only at compile time (§10).
    func holdsReflection(_ type: TypeID) -> Bool {
        switch types[type] {
        case .metatype: return true
        case .nominal(let sym, let args):
            if sym == symbols.typeSym || sym == symbols.fieldSym || sym == symbols.caseSym { return true }
            return args.contains { if case .type(let t) = $0 { return holdsReflection(t) }; return false }
        case .optional(let inner), .array(let inner, _): return holdsReflection(inner)
        case .tuple(let elements): return elements.contains { holdsReflection($0) }
        default: return false
        }
    }

    /// An `asm` block's use of the stack is unknown, so it may not be in a function
    /// that suspends (§12.7).
    func checkAsm(row: [CapEntry], suspends: Bool = false) {
        let isSuspending = suspends || row.contains { isSuspend($0.cap) }
        for span in asmHere {
            if isSuspending {
                diagnostics.error(.asmInSuspending, "an `asm` block may not be in a suspending function: put it in an ordinary one (§12.7)", at: span)
            } else if row.contains(where: { isAbstractMember($0.cap) }), let node = currentNode {
                conditionalAsm[node] = span
            }
        }
        asmHere = []
    }

    /// `sym:` names a function or a `static`, an `@interrupt` handler included (§12.3).
    private func checkSymbolOperand(_ expr: ExprID) {
        // The expression as a dotted path, and the name that it starts with.
        func parts(_ id: ExprID) -> [String]? {
            switch currentAST.arena[id].kind {
            case .ident(let name): return [name]
            case .member(let base, let name): return parts(base).map { $0 + [name] }
            default: return nil
            }
        }
        var found: SymbolID? = nil
        if let names = parts(expr), lookupLocal(names[0]) == nil {
            found = declaration(at: DottedName(parts: names, span: currentAST.arena[expr].span))
        }
        if let found {
            switch symbols[found] {
            case .func, .staticVar:
                checkVisibility(of: found, name: "symbol", at: currentAST.arena[expr].span)
                tables.names[currentFile, default: [:]][expr] = .symbol(found)
                return
            default:
                break
            }
        }
        diagnostics.error(.typeMismatch, "a `sym:` operand names a function or a `static` (§12.3)", at: currentAST.arena[expr].span)
    }

    func checkBlockInFreshScope(_ block: Block, expected: TypeID?) {
        pushScope()
        _ = checkBlock(block, expected: expected)
        popScope()
    }

    @discardableResult
    func checkBlock(_ block: Block, expected: TypeID?) -> TypeID {
        pushScope()
        var lastTy = types.unitType
        var reachable = true
        var reported = false
        for (idx, stmtID) in block.statements.enumerated() {
            let isLast = (idx == block.statements.count - 1)
            // Judged on the body as written, not on a field's copy of it (§10).
            if !reachable && !reported && reflectedField == nil {
                diagnostics.error(.unreachable, "control cannot reach this statement (§5.7, §7.1)", at: currentAST.arena[stmtID].span)
                reported = true
            }
            lastTy = checkStmt(stmtID, expectedExprType: isLast ? expected : nil)
            if !isLast || expected == types.unitType { checkDropped(stmtID, lastTy) }
            if reachable { reachable = completes(stmtID) }
        }
        popScope()
        // A block that ends in an endless loop gives no `Unit`: it gives nothing.
        if !reachable && lastTy == types.unitType { return types.neverType }
        return lastTy
    }

    /// §7.1: a result that is not `Unit` is not silently dropped.
    private func checkDropped(_ stmtID: StmtID, _ type: TypeID) {
        guard case .expr(let expr) = currentAST.arena[stmtID].kind,
              type != types.unitType, type != types.neverType, type != types.errorType else { return }
        var callee = expr
        while case .try(_, let inner) = currentAST.arena[callee].kind { callee = inner }
        if case .call(let called, _) = currentAST.arena[callee].kind, let sym = calleeFuncSymbol[called],
           case .func(let f) = symbols[sym], f.attributes.contains(where: { $0.name == "discardable" }) {
            // A `Result` or a `linear` value is never dropped this way.
            if rules.conforms(type, to: symbols.discardableProtoSym, typeParamBounds: typeParamBounds), resultParts(type) == nil { return }
        }
        if case .closure(let brands, let params, _) = currentAST.arena[expr].kind,
           brands.isEmpty, params.isEmpty, currentAST.arena.closureHeads[expr] == nil {
            diagnostics.error(
                .typeMismatch,
                "a bare `{ ... }` is an uncalled closure literal, not a scope block; a view already ends at its last use (§5.4); where a nested scope is still wanted, use a helper function or `if true { ... }` (§7.1)",
                at: currentAST.arena[expr].span
            )
            return
        }
        let dropped = "a `\(types.format(type, symbols: symbols))` is dropped"
        let span = currentAST.arena[expr].span
        if resultParts(type) != nil {
            diagnostics.error(.unusedResult, "\(dropped): `try` it, `match` it, or write `_ = ...` (§7.1)", at: span)
        } else if !rules.conforms(type, to: symbols.discardableProtoSym, typeParamBounds: typeParamBounds) {
            diagnostics.error(.typeMismatch, "\(dropped), and it is `linear`: bind it and consume it (§5.5)", at: span)
        } else {
            diagnostics.error(.typeMismatch, "\(dropped): write `_ = ...`, or mark the function `@discardable` (§7.1)", at: span)
        }
    }

    // MARK: - Completion (§7.1)

    /// Whether control can pass the statement, which has just been checked.
    func completes(_ stmtID: StmtID) -> Bool {
        switch currentAST.arena[stmtID].kind {
        case .return, .break, .continue: return false
        case .binding(_, _, _, let value), .discard(let value), .expr(let value): return completes(expr: value)
        case .assign(let target, _, let value): return completes(expr: target) && completes(expr: value)
        case .while: return !endlessLoops[currentFile, default: []].contains(stmtID)
        case .with(_, let body, _): return completes(block: body)
        case .asm(let args, _):
            return !args.contains { if case .options(let names) = $0.kind { return names.contains("noreturn") }; return false }
        case .for, .defer, .declare: return true
        }
    }

    func completes(block: Block) -> Bool {
        block.statements.allSatisfy { completes($0) }
    }

    private func completes(expr id: ExprID) -> Bool {
        if exprTypes[currentFile]?[id] == types.neverType { return false }
        switch currentAST.arena[id].kind {
        case .if(_, let thenBlock, let elseBranch):
            switch elseBranch {
            case .block(let other): return completes(block: thenBlock) || completes(block: other)
            case .expr(let other): return completes(block: thenBlock) || completes(expr: other)
            case nil: return true
            }
        case .match(_, _, let arms):
            return arms.isEmpty || arms.contains { arm in
                switch arm.body {
                case .stmt(let s): return completes(s)
                case .block(let b): return completes(block: b)
                }
            }
        case .do(let body, let catches):
            return completes(block: body) || catches.contains { completes(block: $0.body) }
        case .call(_, let args):
            return args.allSatisfy { completes(expr: $0.expr) }
        default:
            return true
        }
    }

    // MARK: - Statements

    func checkStmt(_ stmtID: StmtID, expectedExprType: TypeID?) -> TypeID {
        let node = currentAST.arena[stmtID]
        switch node.kind {
        case .binding(let isMut, let pat, let tyExpr, let valExpr):
            var annotated = tyExpr.map { resolveType($0) }
            // §7.3: a `some` inside the type of a local is a bound too, and the
            // local has the one type its value shows for each.
            var localSlots: [Int] = []
            if let written = annotated, holdsSome(written) {
                if case .someBound = types[written] {} else if let owner = opaqueOwner {
                    let first = nextHiddenSlot
                    annotated = numberSomes(written, function: owner, arguments: hiddenArguments, next: &nextHiddenSlot)
                    localSlots = Array(first..<nextHiddenSlot)
                    if holdsUnnumberedSome(annotated!) {
                        diagnostics.error(.unimplemented, "`some` inside a bound of a local's type is not checked, so this compiler does not accept it (§7.3)", at: currentAST.arena[valExpr].span)
                    }
                } else {
                    diagnostics.error(.unimplemented, "`some` inside another type is checked only in a function's body (§7.3)", at: currentAST.arena[valExpr].span)
                }
            }
            // Against a bound, a closure or function keeps its own type (§7.4).
            var bound = annotated.flatMap { functionBound(of: $0) }
            if let annotated, case .function(let traits, _, let nonescaping, _, _, _, _, _) = types[annotated],
               !nonescaping && !traits.contains(.pointer) {
                bound = annotated
            }
            // On a local `some` hides nothing: it is a bound the value is held to (§7.3).
            var isOpaque = false
            if let annotated, case .someBound = types[annotated] { isOpaque = true }
            let reportedBefore = diagnostics.diagnostics.count
            let rawValTy = checkExpr(valExpr, expected: bound ?? (isOpaque ? nil : annotated))
            if isOpaque { bound = annotated }
            var finalTy = bound != nil ? types.defaultLiteralType(rawValTy) : annotated ?? types.defaultLiteralType(rawValTy)
            // A literal with no context type is an `Int`, and fits one.
            if annotated == nil && rawValTy == types.intLiteralType, case .intLiteral(let raw) = currentAST.arena[valExpr].kind {
                checkLiteralRange(raw, negated: false, types.intType, at: currentAST.arena[valExpr].span)
            }
            if !isInComptimeContext && holdsReflection(finalTy) {
                diagnostics.error(.typeMismatch, "a type is a value only at compile time (§10)", at: currentAST.arena[valExpr].span)
            }
            if let annotated = bound ?? annotated {
                checkAssignable(from: rawValTy, to: annotated, at: currentAST.arena[valExpr].span)
            }
            if !localSlots.isEmpty, let owner = opaqueOwner {
                let reported = diagnostics.diagnostics.count
                resolveHidden(localSlots, of: owner, at: currentAST.arena[valExpr].span, required: true)
                for slot in localSlots {
                    let key = OpaqueSlot(function: owner, slot: slot)
                    if let found = opaqueDefinitions[key] { rules.hiddenTypes[key] = found.type }
                }
                finalTy = diagnostics.diagnostics.count == reported ? rules.reveal(finalTy) : types.errorType
            }
            // An `if` or `match` with `nil` in one branch and no type written.
            if annotated == nil, bound == nil, case .optional(let inner) = types[finalTy], inner == types.errorType,
               diagnostics.diagnostics.count == reportedBefore,
               { if case .nilLiteral = currentAST.arena[valExpr].kind { return false }; return true }()
            {
                diagnostics.error(.typeMismatch, "the type of `nil` is not known here: write it (§9)", at: currentAST.arena[valExpr].span)
                finalTy = types.errorType
            }
            let value = flowValue(valExpr)
            if case .nilLiteral = currentAST.arena[valExpr].kind, annotated == nil {
                diagnostics.error(.typeMismatch, "the type of `nil` is not known here: write it (§9)", at: currentAST.arena[valExpr].span)
            }
            bindPattern(pat, type: finalTy, isMutable: isMut)
            checkIrrefutable(pat, type: finalTy)
            var bound_: Set<String> = []
            checkDistinctBindings(pat, &bound_)
            switch currentAST.arena[pat].kind {
            case .ident(let name), .letBinding(let name): localFunctions[name] = value
            default: break
            }
            return types.unitType

        case .discard(let expr):
            _ = checkExpr(expr, expected: nil)
            return types.unitType

        case .assign(let target, let op, let value):
            if op == .assign { assignedPlace = target }
            let targetTy = checkExpr(target, expected: nil)
            assignedPlace = nil
            if !(op == .assign && initializesLateLocal(target, at: currentAST.arena[target].span)) {
                checkMutableLValue(target, at: currentAST.arena[target].span)
                requireNotReplaced(targetTy, at: node.span)
            }
            let valTy = checkExpr(value, expected: targetTy)
            // §11: on vectors, `+ - * /` of floats and `/ % & | ^` of integers.
            var lane: TypeID? = nil
            if op != .assign, case .array(let element, _) = types[targetTy] { lane = element }
            if lane != nil { requireNoLanes(at: node.span) }
            let laneAllowed = lane.map { element in
                types.isFloat(element) ? [.addAssign, .subAssign, .mulAssign, .divAssign].contains(op)
                    : types.isInteger(element) && [.divAssign, .remAssign, .bitAndAssign, .bitOrAssign, .bitXorAssign, .wrapAddAssign, .wrapSubAssign, .wrapMulAssign].contains(op)
            } ?? false
            if op != .assign && targetTy != types.errorType && !laneAllowed {
                switch op {
                case .addAssign, .subAssign, .mulAssign, .divAssign, .remAssign:
                    if !types.isNumeric(targetTy) {
                        diagnostics.error(.typeMismatch, "compound assignment `\(op.rawValue)` requires numeric type, found `\(types.format(targetTy, symbols: symbols))`", at: node.span)
                    }
                case .bitAndAssign, .bitOrAssign, .bitXorAssign, .shlAssign, .shrAssign:
                    if op == .shlAssign || op == .shrAssign { checkConstantShift(value, of: targetTy) }
                    if !types.isInteger(targetTy) {
                        diagnostics.error(.typeMismatch, "bitwise assignment `\(op.rawValue)` requires integer type, found `\(types.format(targetTy, symbols: symbols))`", at: node.span)
                    }
                case .wrapAddAssign, .wrapSubAssign, .wrapMulAssign:
                    if !types.isInteger(targetTy) {
                        diagnostics.error(.typeMismatch, "wrapping assignment `\(op.rawValue)` requires integer type, found `\(types.format(targetTy, symbols: symbols))`", at: node.span)
                    }
                case .assign:
                    break
                }
            }
            checkAssignable(from: valTy, to: targetTy, at: currentAST.arena[value].span)
            if let (_, info) = field(target) {
                if op == .assign {
                    checkBitsStore(value, into: info)
                } else if bitWidth(of: info) != nil {
                    trappingStores.insert(currentAST.arena[value].span)
                }
            }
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
            if sealedLoopBase != nil {
                diagnostics.error(.typeMismatch, "`return` cannot leave a `\(sealedBlock)` block", at: node.span)
            }
            if isReturnOpen {
                let got = expr.map { checkExpr($0, expected: returnedType) } ?? types.unitType
                if let first = returnedType {
                    checkAssignable(from: got, to: first, at: node.span)
                } else {
                    returnedType = types.defaultLiteralType(got)
                }
            } else if let expr {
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
            if let target = label.map({ loopStack.lastIndex(of: $0) }) ?? loopStack.indices.last {
                brokenLoops.insert(target)
            }
            if let base = sealedLoopBase, (label.map({ loopStack.lastIndex(of: $0) }) ?? loopStack.indices.last).map({ $0 < base }) ?? false {
                diagnostics.error(.typeMismatch, "`break` cannot leave a `\(sealedBlock)` block", at: node.span)
            } else if loopStack.isEmpty {
                diagnostics.error(.typeMismatch, "`break` is only valid inside a loop", at: node.span)
            } else if let lbl = label, !loopStack.contains(lbl) {
                diagnostics.error(.noMember, "cannot find loop label `\(lbl)`", at: node.span)
            }
            return types.neverType

        case .continue(let label):
            if let base = sealedLoopBase, (label.map({ loopStack.lastIndex(of: $0) }) ?? loopStack.indices.last).map({ $0 < base }) ?? false {
                diagnostics.error(.typeMismatch, "`continue` cannot leave a `\(sealedBlock)` block", at: node.span)
            } else if loopStack.isEmpty {
                diagnostics.error(.typeMismatch, "`continue` is only valid inside a loop", at: node.span)
            } else if let lbl = label, !loopStack.contains(lbl) {
                diagnostics.error(.noMember, "cannot find loop label `\(lbl)`", at: node.span)
            }
            return types.neverType

        case .for(let label, let pat, let isSink, let iterExpr, let body):
            let iterTy = checkExpr(iterExpr, expected: nil)
            let elemTy: TypeID
            switch types[iterTy] {
            case .array(let e, _): elemTy = e
            case .nominal(let sym, let args) where (sym == symbols.spanSym || sym == symbols.mutSpanSym),
                 .nominal(let sym, let args) where sym == symbols.optionalSym || sym == symbols.rangeSym:
                if case .type(let t) = args.first { elemTy = t } else { elemTy = types.errorType }
            case .nominal(let sym, let args) where sym == symbols.mutChunksSym:
                // §7.5: each step gives an owned piece, as an iterator does.
                if case .type(let t) = args.first {
                    elemTy = types.intern(.nominal(symbols.mutSpanSym, [.type(t)]))
                    iteratorLoops[currentFile, default: [:]][iterExpr] = elemTy
                    if isPlaceExpr(iterExpr) { checkMutableLValue(iterExpr, at: currentAST.arena[iterExpr].span) }
                } else {
                    elemTy = types.errorType
                }
            default:
                if let element = iteratorElement(iterTy, at: currentAST.arena[iterExpr].span) {
                    elemTy = element
                    iteratorLoops[currentFile, default: [:]][iterExpr] = element
                    if case .nominal(let owner, _) = types[iterTy], let next = methodSymbol("next", of: owner) {
                        requirePromises(promises, of: next, "this loop calls", at: currentAST.arena[iterExpr].span)
                    }
                    // `next` takes the iterator `inout`.
                    if isPlaceExpr(iterExpr) { checkMutableLValue(iterExpr, at: currentAST.arena[iterExpr].span) }
                } else {
                    if iterTy != types.errorType {
                        diagnostics.error(.typeMismatch, "`\(types.format(iterTy, symbols: symbols))` cannot be iterated (§7.5)", at: currentAST.arena[iterExpr].span)
                    }
                    elemTy = types.errorType
                }
            }
            pushScope()
            loopStack.append(label)
            let savedInout = inInoutPattern
            inInoutPattern = isInoutPattern(pat)
            if inInoutPattern {
                let span = currentAST.arena[iterExpr].span
                switch types[iterTy] {
                case .array:
                    checkInoutScrutinee(iterExpr)
                case .nominal(let sym, _) where sym == symbols.mutSpanSym:
                    if isPlaceExpr(iterExpr) { checkMutableLValue(iterExpr, at: span, throughView: true) }
                case .error:
                    break
                default:
                    diagnostics.error(.typeMismatch, "`for inout` goes over a mutable array or `MutSpan` (§7.5)", at: span)
                }
            }
            // What an iterator yields, or a consuming loop moves out, is the variable's own (§7.5).
            let savedOwned = bindsOwned
            bindsOwned = isSink || iteratorLoops[currentFile]?[iterExpr] != nil
            bindPattern(pat, type: elemTy, isMutable: false)
            bindsOwned = savedOwned
            inInoutPattern = savedInout
            let savedWalk = walk, savedWalkDepth = walkDepth
            if isFieldsOfSelf(iterExpr) {
                enterWalk(currentAST.arena.boundName(of: pat))
            }
            joinNextBlock()
            _ = checkBlock(body, expected: types.unitType)
            (walk, walkDepth) = (savedWalk, savedWalkDepth)
            _ = loopStack.popLast()
            popScope()
            return types.unitType

        case .while(let label, let cond, let body):
            pushScope()
            let depth = loopStack.count
            brokenLoops.remove(depth)
            loopStack.append(label)
            switch cond {
            case .expr(let e):
                let cTy = checkExpr(e, expected: types.boolType)
                checkAssignable(from: cTy, to: types.boolType, at: currentAST.arena[e].span)
            case .let(let pat, _, let scrut):
                let sTy = checkExpr(scrut, expected: nil)
                let unwrapped = unwrapOptionalOrKeep(sTy)
                checkOpens(pat, sTy, at: currentAST.arena[scrut].span)
                bindConditionPattern(pat, type: unwrapped, scrutinee: scrut)
            }
            joinNextBlock()
            _ = checkBlock(body, expected: types.unitType)
            _ = loopStack.popLast()
            popScope()
            if case .expr(let e) = cond, case .boolLiteral(true) = currentAST.arena[e].kind, !brokenLoops.contains(depth) {
                endlessLoops[currentFile, default: []].insert(stmtID)
            }
            return types.unitType

        case .defer(let body):
            // The block runs at each exit, so nothing in it may leave it (§5.5).
            _ = sealed("defer") { checkBlock(body, expected: types.unitType) }
            return types.unitType

        case .declare(let isMutable, let name, let typeExpr):
            let declared = resolveType(typeExpr)
            if holdsSome(declared) {
                diagnostics.error(.unimplemented, "a local declared without a value takes no `some` type from what is assigned later, so this compiler does not accept it (§7.3)", at: node.span)
            }
            declaredTypes[currentFile, default: [:]][stmtID] = declared
            requireUnbound(name, at: node.span)
            bindLocal(name, type: declared, isMutable: isMutable, id: .declaration(stmtID))
            lateNames.append((scopes.count - 1, name))
            return types.unitType

        case .with(let bindings, let body, let safetyComment):
            let savedCaps = activeCapabilities
            let unsafeMarkers: Set<SymbolID> = Set(["RawMemory", "Mmio", "Asm", "Extern"].compactMap { symbols.builtinCapabilities[$0] })
            let irqAllowedMarkers: Set<SymbolID> = Set(["RawMemory", "Mmio", "Asm"].compactMap { symbols.builtinCapabilities[$0] })
            var dischargesUnsafeMarker = false
            for b in bindings {
                let capTy = resolveType(b.capability)
                if isSuspend(capTy) {
                    diagnostics.error(.typeMismatch, "`Suspend` cannot be bound by `with`: only a fiber has it (§12.7)", at: b.span)
                }
                if currentWithout.contains(capTy) {
                    diagnostics.error(.forbiddenCapability, "a `@without(\(types.format(capTy, symbols: symbols)))` function cannot bind it", at: b.span)
                }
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
                requireCapability(capTy, at: b.span)
                boundCapabilities[b.span] = capTy
                if b.value == nil, case .nominal(let capSym, _) = types[capTy], !symbols.builtinCapabilities.values.contains(capSym) {
                    diagnostics.error(.typeMismatch, "`with \(types.format(capTy, symbols: symbols))` needs a value: only a marker has none (§8.2)", at: b.span)
                }
                if let val = b.value {
                    // A protocol capability takes any value of a conforming type (§8.3).
                    if case .nominal(let proto, _) = types[capTy], case .protocol = symbols[proto] {
                        let vTy = types.defaultLiteralType(checkExpr(val, expected: nil))
                        if vTy != types.errorType && !rules.conforms(vTy, to: proto, typeParamBounds: typeParamBounds) {
                            diagnostics.error(.typeMismatch, "`\(types.format(vTy, symbols: symbols))` does not conform to `\(symbols.name(of: proto))`", at: currentAST.arena[val].span)
                        }
                    } else {
                        let vTy = checkExpr(val, expected: capTy)
                        checkAssignable(from: vTy, to: capTy, at: currentAST.arena[val].span)
                    }
                }
                // `&place` and a temporary bind `inout`; a place binds `read` (§8.2).
                var isInout = true
                if let val = b.value {
                    if b.isInout {
                        checkMutableLValue(val, at: currentAST.arena[val].span)
                    } else {
                        isInout = !isPlaceExpr(val)
                    }
                }
                activeCapabilities[capTy] = isInout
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

        case .asm(let args, let templates):
            requireBuiltinCapability(["Asm"], operation: "inline `asm`", at: node.span)
            asmHere.append(node.span)
            for arg in args {
                switch arg.kind {
                case .input(let ops):
                    for op in ops {
                        _ = checkExpr(op.expr, expected: nil)
                        if op.isInout { diagnostics.error(.typeMismatch, "an `in:` operand is a value, written without `&` (§12.3)", at: op.span) }
                    }
                case .output(let ops), .lateOutput(let ops):
                    for op in ops { checkAsmResult(op, reads: false) }
                case .inout(let ops):
                    for op in ops { checkAsmResult(op, reads: true) }
                case .constant(let ops):
                    for op in ops {
                        let type = checkExpr(op.expr, expected: nil)
                        if type != types.errorType && type != types.strConstType
                            && !(types.isInteger(types.defaultLiteralType(type)) && evalConstExpr(op.expr) != nil) {
                            diagnostics.error(.typeMismatch, "a `const:` operand is a compile-time integer or `StrConst` (§12.3)", at: op.span)
                        }
                    }
                case .symbol(let ops):
                    for op in ops { checkSymbolOperand(op.expr) }
                case .options(let names):
                    for name in names where !["nomem", "readonly", "preservesFlags", "noreturn"].contains(name) {
                        diagnostics.error(.typeMismatch, "`\(name)` is not an `asm` option (§12.3)", at: arg.span)
                    }
                case .volatile, .clobbers:
                    break
                }
            }
            checkAsmShape(args, templates: templates, at: node.span)
            // `noreturn` is the author's promise that control never leaves (§12.3).
            let noReturn = args.contains { if case .options(let names) = $0.kind { return names.contains("noreturn") }; return false }
            return noReturn ? types.neverType : types.unitType
        }
    }
}
