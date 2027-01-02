import VestraCore
import VestraDiagnostics
import VestraSyntax

// Bidirectional expression checking.
extension TypeChecker {
    // MARK: - Bidirectional Expressions

    @discardableResult
    func checkExpr(_ exprID: ExprID, expected: TypeID?) -> TypeID {
        let ty: TypeID
        if comptimeHeads.remove(exprID) != nil {
            let savedComptime = isInComptimeContext, savedFloor = comptimeFloor
            if !savedComptime { comptimeFloor = scopes.count }
            isInComptimeContext = true
            ty = checkExprInner(exprID, expected: expected)
            isInComptimeContext = savedComptime
            comptimeFloor = savedFloor
        } else {
            ty = checkExprInner(exprID, expected: expected)
        }
        // §6.3: a `dyn P` borrows where the value is.
        if let expected, case .dynBound = types[expected], case .member = currentAST.arena[exprID].kind {
            if case .dynBound = types[ty] {} else { requireBorrowable(exprID) }
        }
        if case .member = currentAST.arena[exprID].kind {
            switch pendingBuiltinCalls[exprID] {
            case .ptrFromAddress: requireBuiltinCapability(["RawMemory"], operation: "`fromAddress`", at: currentAST.arena[exprID].span)
            case .rawMemoryOp(_, _, let name): requireBuiltinCapability(["RawMemory"], operation: name, at: currentAST.arena[exprID].span)
            default: break
            }
        }
        exprTypes[currentFile]?[exprID] = ty
        if let expected, changesShape(ty, to: expected) { coercions[currentFile, default: [:]][exprID] = expected }
        if let expected { noteConversion(exprID, from: ty, to: expected) }
        requireNoFloat(ty, at: currentAST.arena[exprID].span)
        let isCall: Bool
        if case .call = currentAST.arena[exprID].kind { isCall = true } else { isCall = false }
        requireKeptInPlace(ty, isCall: isCall, at: currentAST.arena[exprID].span)
        // A function's own name has its signature, which is no type of a value.
        if case .function = types[ty], !isCall {} else { requireWellFormedRows(ty, at: currentAST.arena[exprID].span) }
        if expected == nil, case .function = types[ty], !callTargets.contains(exprID) {
            checkFunctionValueViewBounds(exprID: exprID, targetType: ty, at: currentAST.arena[exprID].span)
        }
        checkUncalledMethod(exprID, type: ty)
        // A view made into another is, from here on, of that type.
        if let expected, let view = otherView(ty, wanted: expected) { return view }
        return ty
    }

    private func checkUncalledMethod(_ exprID: ExprID, type: TypeID) {
        guard !callTargets.contains(exprID) else { return }
        var effective = type
        if case .optionalMember = currentAST.arena[exprID].kind, case .optional(let inner) = types[type] {
            effective = inner
        }
        guard case .function = types[effective] else { return }
        let span = currentAST.arena[exprID].span
        switch currentAST.arena[exprID].kind {
        case .member(let base, let name), .optionalMember(let base, let name):
            if name == "access", threadLocal(base) != nil {
                diagnostics.error(.typeMismatch, "`\(name)` must be called", at: span)
                return
            }
            switch tables.members[currentFile]?[exprID] {
            case .method:
                diagnostics.error(.typeMismatch, "method `\(name)` must be called", at: span)
            case .builtin:
                diagnostics.error(.typeMismatch, "`\(name)` must be called", at: span)
            case .enumCase:
                diagnostics.error(.typeMismatch, "enum case `\(name)` takes arguments and must be called", at: span)
            case .staticMethod(let sym), .moduleMember(let sym):
                if case .func(let f) = symbols[sym], f.isBuiltin {
                    diagnostics.error(.typeMismatch, "`\(name)` must be called", at: span)
                }
            default:
                break
            }
        case .bracketApply(let base, _):
            if pendingBuiltinCalls[exprID] != nil {
                diagnostics.error(.typeMismatch, "this built-in operation must be called", at: span)
            } else if case .method = tables.members[currentFile]?[base] {
                diagnostics.error(.typeMismatch, "this method must be called", at: span)
            } else if case .builtin = tables.members[currentFile]?[base] {
                diagnostics.error(.typeMismatch, "this built-in operation must be called", at: span)
            }
        case .ident(let name):
            if let sym = calleeFuncSymbol[exprID], case .func(let f) = symbols[sym], f.isBuiltin {
                diagnostics.error(.typeMismatch, "`\(name)` must be called", at: span)
            }
        default:
            break
        }
    }

    /// `E.name` of a generic enum, with no value to infer from, takes the type
    /// expected of it (§7.2).
    private func caseWithoutPayload(_ found: TypeID, exprID: ExprID, expected: TypeID?, at span: SourceSpan) -> TypeID {
        guard let sym = pendingOwner[exprID], case .nominal(sym, []) = types[found] else { return found }
        if let expected {
            let wanted = unwrapOptionalIfNeeded(expected)
            if case .nominal(sym, _) = types[wanted] { return wanted }
        }
        diagnostics.error(.typeMismatch, "nothing determines the arguments of `\(symbols.name(of: sym))`: write them, as `\(symbols.name(of: sym))[...]` (§7.2)", at: span)
        return types.errorType
    }

    private func changesShape(_ source: TypeID, to target: TypeID) -> Bool {
        if source == target || source == types.errorType || source == types.neverType { return false }
        switch types[target] {
        case .dynBound:
            // Between views, only where the other has a table of its own.
            if case .dynBound(let have) = types[source] {
                guard otherView(source, wanted: target) != nil, case .dynBound(let wanted) = types[target] else { return false }
                return tabled(have) != tabled(wanted)
            }
            return true
        case .optional:
            if case .optional = types[source] { return false }
            return true
        case .nominal(let sym, _) where sym == symbols.spanSym:
            if case .nominal(let from, _) = types[source] { return from == symbols.mutSpanSym }
            return false
        default:
            return false
        }
    }

    func checkExprInner(_ exprID: ExprID, expected: TypeID?) -> TypeID {
        let node = currentAST.arena[exprID]
        switch node.kind {
        case .intLiteral:
            if let exp = expected {
                var target = unwrapOptionalIfNeeded(exp)
                // A set is not a type to adopt: among its members the literal is an `Int` (§9).
                if case .errorSet(let members) = types[target], members.contains(types.intType) { target = types.intType }
                if case .primitive(let p) = types[target], p.isInteger {
                    if case .intLiteral(let raw) = node.kind {
                        checkLiteralRange(raw, negated: negatedLiteral == exprID, target, at: node.span)
                    }
                    return target
                }
                if case .primitive(let p) = types[target], types.isFloat(target) {
                    if case .intLiteral(let raw) = node.kind, !floatHolds(raw, p) {
                        diagnostics.error(.typeMismatch, "`\(types.format(target, symbols: symbols))` cannot hold `\(raw)` exactly (§4.1)", at: node.span)
                    }
                    return target
                }
            }
            return types.intLiteralType

        case .floatLiteral(let raw):
            if let exp = expected {
                var target = unwrapOptionalIfNeeded(exp)
                if case .errorSet(let members) = types[target], let own = members.first(where: { $0 == types.defaultLiteralType(types.floatLiteralType) }) { target = own }
                if case .primitive(let p) = types[target], p.isFloat {
                    let value = Double(raw.replacingOccurrences(of: "_", with: "")) ?? 0
                    if value.isInfinite || (p == .float32 && Float(value).isInfinite) {
                        diagnostics.error(.typeMismatch, "`\(raw)` does not fit `\(p.rawValue)`", at: node.span)
                    }
                    return target
                }
            }
            return types.floatLiteralType

        case .stringLiteral:
            // Also where a `Str?` is expected, which the `Str` is then wrapped for.
            var wanted = expected
            while let outer = wanted, case .optional(let inner) = types[outer] { wanted = inner }
            if wanted == types.strType { return types.strType }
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
            noteSelfCapture(node.span)
            return currentSelfType ?? types.errorType

        case .selfUpper:
            return currentSelfType.map { types.metatype($0) } ?? types.errorType

        case .ident(let name):
            let resolved = resolveIdentExpr(name, exprID: exprID, at: node.span)
            return instantiatedFunctionValue(exprID, resolved, expected: expected, at: node.span) ?? resolved

        case .implicitMember(let name):
            return resolveImplicitMember(name, exprID: exprID, expected: expected, at: node.span)

        case .member(let baseExpr, let name):
            defer { requireRawMemoryForUnion(exprID, baseExpr, at: node.span) }
            if let local = threadLocal(baseExpr) {
                checkVisibility(of: local.symbol, name: local.info.name, at: currentAST.arena[baseExpr].span)
                if name == "access" { return threadLocalAccess(local.symbol, local.info, exprID: exprID) }
                diagnostics.error(.typeMismatch, "a `@thread_local static` is reached only by `\(local.info.name).access(f)` (§4.3)", at: node.span)
                return types.errorType
            }
            if let module = fullModuleName(baseExpr, name) {
                tables.names[currentFile, default: [:]][exprID] = .module(module)
                return types.intern(.module(module))
            }
            let found = checkMemberAccess(exprID: exprID, baseExpr: baseExpr, name: name, isOptionalChain: false, at: node.span)
            return caseWithoutPayload(found, exprID: exprID, expected: expected, at: node.span)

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
            case .negate:
                negatedLiteral = operand
                let opTy = checkExpr(operand, expected: operandType(wanted: expected))
                if !types.isNumeric(opTy) && opTy != types.errorType || isUnsigned(opTy) {
                    diagnostics.error(.typeMismatch, "unary `-` requires a signed integer or a float, found `\(types.format(opTy, symbols: symbols))`", at: node.span)
                }
                if case .intLiteral = currentAST.arena[operand].kind {} else { checkConstantRange(exprID, opTy) }
                return opTy
            case .bitNot:
                let opTy = checkExpr(operand, expected: operandType(wanted: expected))
                if !types.isInteger(opTy) && opTy != types.errorType {
                    diagnostics.error(.typeMismatch, "`~` requires an integer, found `\(types.format(opTy, symbols: symbols))`", at: node.span)
                }
                return opTy
            }

        case .binary(let op, let lhs, let rhs):
            let result = checkBinaryExpr(op: op, lhs: lhs, rhs: rhs, expected: expected, at: node.span)
            // The result is what is wrapped, never an operand of arithmetic.
            if [.add, .sub, .mul, .div, .rem, .wrapAdd, .wrapSub, .wrapMul, .bitAnd, .bitOr, .bitXor, .shl, .shr].contains(op) {
                dropWraps(lhs)
                dropWraps(rhs)
            }
            if [.add, .sub, .mul, .div, .rem, .shl].contains(op) { checkConstantRange(exprID, result) }
            return result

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
            if case .expr(let c) = cond, let taken = decidedIfs.removeValue(forKey: exprID) {
                checkAssignable(from: checkExpr(c, expected: types.boolType), to: types.boolType, at: currentAST.arena[c].span)
                var branchTy = types.unitType
                if taken {
                    pushScope()
                    joinNextBlock()
                    branchTy = checkBlock(thenBlock, expected: expected)
                    popScope()
                } else {
                    switch elseBranch {
                    case .block(let b): branchTy = checkBlock(b, expected: expected)
                    case .expr(let e): branchTy = checkExpr(e, expected: expected)
                    case nil: break
                    }
                }
                if elseBranch == nil { return types.unitType }
                // What it gives was converted there, as in any other `if`.
                if let expected, expected != types.unitType, expected != types.errorType, branchTy != types.neverType,
                   isAssignable(from: branchTy, to: expected) { return expected }
                return branchTy
            }
            pushScope()
            switch cond {
            case .expr(let c):
                let cTy = checkExpr(c, expected: types.boolType)
                checkAssignable(from: cTy, to: types.boolType, at: currentAST.arena[c].span)
            case .let(let pat, _, let scrut):
                let sTy = checkExpr(scrut, expected: nil)
                let unwrapped = unwrapOptionalOrKeep(sTy)
                checkOpens(pat, sTy, at: currentAST.arena[scrut].span)
                bindConditionPattern(pat, type: unwrapped, scrutinee: scrut)
            }
            joinNextBlock()
            let thenTy = checkBlock(thenBlock, expected: expected)
            popScope()
            if let eb = elseBranch {
                if let exp = expected, thenTy != types.neverType {
                    checkAssignable(from: thenTy, to: exp, at: thenBlock.span)
                }
                let elseTy: TypeID
                switch eb {
                case .block(let b): elseTy = checkBlock(b, expected: expected ?? nonLiteral(thenTy))
                case .expr(let e): elseTy = checkExpr(e, expected: expected ?? nonLiteral(thenTy))
                }
                // A literal in the first branch takes its type from the second.
                if expected == nil && (thenTy == types.intLiteralType || thenTy == types.floatLiteralType)
                    && elseTy != types.neverType && elseTy != thenTy {
                    let settled = settleTail(thenBlock, thenTy, as: elseTy)
                    checkAssignable(from: settled, to: elseTy, at: thenBlock.span)
                    return elseTy
                }
                // What `cfg` leaves out may name what this target has not, and
                // says nothing about the type (§10).
                if thenTy == types.errorType || elseTy == types.errorType,
                   let taken = tables.cfgChoices[currentFile]?[exprID] {
                    return taken == 0 ? thenTy : elseTy
                }
                // A branch that does not come back says nothing about the type.
                // The other's value is still converted to what is expected, so
                // that is the type of the whole: a `T` where a `T?` is wanted
                // has to be wrapped.
                if thenTy == types.neverType {
                    guard let exp = expected, elseTy != types.neverType else { return elseTy }
                    checkAssignable(from: elseTy, to: exp, at: node.span)
                    return exp
                }
                if elseTy == types.neverType { return expected ?? thenTy }
                checkAssignable(from: elseTy, to: expected ?? thenTy, at: node.span)
                return expected ?? types.defaultLiteralType(thenTy)
            }
            return types.unitType

        case .match(_, let scrut, let arms):
            let scrutTy = types.defaultLiteralType(checkExpr(scrut, expected: nil))
            var resultTy = expected
            let isInout = currentAST.arena.inoutMatches.contains(exprID)
            if isInout { checkInoutScrutinee(scrut) }
            let only = decidedArms.removeValue(forKey: exprID)
            var armTypes: [TypeID] = []
            for (index, arm) in arms.enumerated() where only == nil || only == index {
                pushScope()
                let savedInout = inInoutPattern
                inInoutPattern = isInout
                bindCasePatterns(arm, type: scrutTy)
                inInoutPattern = savedInout
                if let g = arm.guardExpr {
                    let gTy = checkExpr(g, expected: types.boolType)
                    checkAssignable(from: gTy, to: types.boolType, at: currentAST.arena[g].span)
                }
                let armTy: TypeID
                joinNextBlock()
                switch arm.body {
                case .stmt(let s):
                    let found = checkStmt(s, expectedExprType: resultTy)
                    // A `while true` with no `break` is never got past (§7.1).
                    if case .while = currentAST.arena[s].kind, !completes(s) { armTy = types.neverType } else { armTy = found }
                case .block(let b): armTy = checkBlock(b, expected: resultTy)
                }
                popScope()
                armTypes.append(armTy)
                if resultTy == nil && armTy != types.neverType && armTy != types.errorType {
                    resultTy = types.defaultLiteralType(armTy)
                } else if let rt = resultTy, armTy != types.neverType {
                    checkAssignable(from: armTy, to: rt, at: arm.span)
                }
            }
            checkMatchExhaustiveness(scrutineeType: scrutTy, arms: arms, at: node.span)
            // Where no arm that says anything comes back, neither does the `match`.
            if resultTy == nil && armTypes.contains(types.neverType)
                && armTypes.allSatisfy({ $0 == types.neverType || $0 == types.errorType }) {
                return types.neverType
            }
            return resultTy ?? types.unitType

        case .statement(let stmt):
            // A `with` block has the value of its body.
            if case .asm = currentAST.arena[stmt].kind {
                return checkStmt(stmt, expectedExprType: expected)
            }
            if case .with = currentAST.arena[stmt].kind {
                return checkStmt(stmt, expectedExprType: expected)
            }
            let type = checkStmt(stmt, expectedExprType: nil)
            // A `while true` with no `break` is never got past (§7.1).
            if case .while = currentAST.arena[stmt].kind, !completes(stmt) { return types.neverType }
            return type

        case .closure(let closureBrands, let params, let body):
            // What a `static` holds runs at run time: its body is not `comptime` code (§4.3).
            let outerComptime = isInComptimeContext, outerStatic = isInStaticInitializer
            if outerStatic {
                isInComptimeContext = false
                isInStaticInitializer = false
            }
            defer { isInComptimeContext = outerComptime; isInStaticInitializer = outerStatic }
            let head = currentAST.arena.closureHeads[exprID]
            var expectedParamTypes: [TypeID] = []
            var expectedRet: TypeID? = nil
            var isExpectedSendable = false
            var isExpectedShareable = false
            var isExpectedNonescaping = false
            var expectedRow: [CapEntry] = []
            var expectedThrows: TypeID? = nil
            var expectedModes: [ParamMode] = []
            var expectedTraits: FnTraits = []
            var hasExpectedSignature = false
            var freshSkolems: [SymbolID] = []

            if let exp = expected,
               case .function(let expTraits, _, let expNonescaping, let expBrands, let fnParams, let expRow, let expThrows, let ret) = types[exp] {
                expectedRow = expRow
                expectedThrows = expThrows
                expectedModes = fnParams.map(\.mode)
                hasExpectedSignature = true
                isExpectedSendable = expTraits.contains(.sendable)
                isExpectedShareable = expTraits.contains(.shareable)
                expectedTraits = expTraits
                isExpectedNonescaping = expNonescaping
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

            // A result still to be inferred is taken from the body.
            let isResultOpen = expectedRet.map { !openResultParams.isEmpty && typeContainsAnySymbol($0, in: openResultParams) } ?? false
            if isResultOpen { expectedRet = nil }
            // Likewise the errors: what is named, with what the body throws.
            let namedErrors = types.errorMembers(expectedThrows).filter { !typeContainsAnySymbol($0, in: openResultParams) }
            let isThrowsOpen = namedErrors.count != types.errorMembers(expectedThrows).count
            let savedOpenResults = openResultParams
            openResultParams = []
            defer { openResultParams = savedOpenResults }

            let savedSkolems = activeSkolems
            activeSkolems.formUnion(freshSkolems)
            // The body names the brands by the names the closure gave them.
            let savedBrandScope = genericScope
            for skolem in freshSkolems { genericScope[symbols.name(of: skolem)] = skolem }
            captureStack.append([:])
            captureUses.append([:])
            mutatedCaptureStack.append([:])
            movedCaptureStack.append([])
            scopeDepthAtClosure.append(scopes.count)
            pushScope()
            var paramFnTypes: [FnParamType] = []
            let savedNode = currentNode, savedFunctions = localFunctions
            currentNode = .closure(currentFile, exprID)
            for name in params { localFunctions[name] = nil }
            for (i, pName) in params.enumerated() {
                var pTy = i < expectedParamTypes.count ? expectedParamTypes[i] : types.errorType
                var mode: ParamMode = i < expectedModes.count ? expectedModes[i] : .read
                if let head, i < head.paramTypes.count, let written = head.paramTypes[i] {
                    let writtenTy = resolveType(written)
                    // What is written is what the callers pass, with no conversion.
                    if i < expectedParamTypes.count && !typeContainsAnySymbol(pTy, in: savedOpenResults) {
                        if !isSameType(pTy, writtenTy) {
                            diagnostics.error(.typeMismatch, "closure parameter `\(pName)` is written `\(types.format(writtenTy, symbols: symbols))`, but the expected type has `\(types.format(pTy, symbols: symbols))`", at: currentAST.arena[written].span)
                        }
                    } else if i < expectedParamTypes.count {
                        checkAssignable(from: pTy, to: writtenTy, at: currentAST.arena[written].span)
                    }
                    pTy = writtenTy
                }
                if let head, i < head.paramModes.count, let written = head.paramModes[i] {
                    if i < expectedModes.count && written != mode {
                        diagnostics.error(.typeMismatch, "closure parameter `\(pName)` is written `\(written.rawValue)`, but the expected type has `\(mode.rawValue)`", at: node.span)
                    }
                    mode = written
                }
                // §7.4: a type is left out only where a function type is expected.
                if !hasExpectedSignature && !(head.map { i < $0.paramTypes.count && $0.paramTypes[i] != nil } ?? false) {
                    diagnostics.error(.typeMismatch, "nothing gives the type of `\(pName)`: write it (§7.4)", at: node.span)
                }
                requireUnbound(pName, at: node.span)
                bindLocal(pName, type: pTy, isMutable: mode == .inout, isOwned: mode == .sink, id: .closureParameter(exprID, i))
                if mode == .inout { readDynBindings.remove(pName) }
                paramFnTypes.append(FnParamType(mode: mode, type: pTy))
            }
            // The row is that of the type the closure is checked against, never that of
            // the place it is written (§7.4). A body row is not inferred yet.
            // Checked against a `@without` type, the body keeps that promise too (§8.5).
            let savedWithout = currentWithout
            defer { currentWithout = savedWithout }
            for cap in types.without(of: expectedTraits) where !currentWithout.contains(cap) { currentWithout.append(cap) }
            let savedCaps = activeCapabilities
            let savedOuter = outerCapabilities
            outerCapabilities = savedCaps
            defer { outerCapabilities = savedOuter }
            for entry in expectedRow where isCapabilityForbidden(entry.cap) {
                diagnostics.error(.forbiddenCapability, "this closure's row holds `\(types.format(entry.cap, symbols: symbols))`, which the module forbids (§8.4)", at: node.span)
            }
            activeCapabilities = Dictionary(expectedRow.map { ($0.cap, $0.isInout) }, uniquingKeysWith: { $0 || $1 })
            // `using (...)` in the head captures capabilities of the place it is written.
            var capturedRow: [TypeID] = []
            for item in head?.capturedRow ?? [] {
                let cap = resolveType(item.type)
                capturedRow.append(cap)
                let at = currentAST.arena[item.type].span
                if !isExpectedNonescaping {
                    diagnostics.error(.rowCapture, "only a closure passed to a `nonescaping` parameter can capture a row", at: at)
                } else if item.isInout {
                    diagnostics.error(.rowCapture, "a capability cannot be captured `inout`", at: at)
                } else if isMarkerCapability(cap) {
                    diagnostics.error(.rowCapture, "a built-in marker cannot be captured", at: at)
                } else if savedCaps[cap] == nil {
                    diagnostics.error(.rowCapture, "`\(types.format(cap, symbols: symbols))` is not in scope here", at: at)
                } else {
                    if (isExpectedSendable || isExpectedShareable)
                        && !rules.conforms(cap, to: symbols.shareableProtoSym, typeParamBounds: typeParamBounds) {
                        diagnostics.error(.notShareable, "`\(isExpectedShareable ? "@shareable" : "@sendable")` closure captures `\(types.format(cap, symbols: symbols))`, which is not `Shareable`", at: at)
                    }
                    usedCapabilities.insert(cap)
                    activeCapabilities[cap] = activeCapabilities[cap] ?? false
                }
            }
            // Errors likewise stop at the closure.
            let savedThrows = currentThrowsType, savedDo = doErrors
            let savedShown = shownInErrorSet, savedSealedBase = sealedLoopBase
            shownInErrorSet = []
            sealedLoopBase = nil
            currentThrowsType = expectedThrows
            doErrors = nil
            // Passed to a `nonescaping` parameter it borrows its captures and takes that
            // type; otherwise it escapes, and has a type of its own (§7.4).
            let isEscaping = !isExpectedNonescaping && !expectedTraits.contains(.pointer)
            let savedRow = inferredRow, savedErrors = inferredErrors
            if !hasExpectedSignature {
                openClosure = exprID
                inferredRow = []
                inferredErrors = []
            }
            if openClosure != exprID {
                inferredRow = nil
                inferredErrors = nil
            }
            let savedAsm = asmHere, suspendingBefore = suspendingCalls.count
            asmHere = []
            // `return` leaves the closure, not the function around it.
            let savedReturn = currentReturnType, savedOpenReturn = isReturnOpen, savedReturned = returnedType
            isReturnOpen = expectedRet == nil
            returnedType = nil
            currentReturnType = expectedRet ?? types.errorType
            let savedWalk = walk, savedWalkDepth = walkDepth
            if makeClosure == exprID { enterWalk(params.count == 1 ? params[0] : nil) }
            joinNextBlock()
            var bodyTy = checkBlock(body, expected: expectedRet)
            (walk, walkDepth) = (savedWalk, savedWalkDepth)
            let bodyEnd = body.statements.last.map { currentAST.arena[$0].span } ?? body.span
            if let ret = expectedRet {
                // An empty body, or one that ends in a statement, gives `Unit`.
                if body.statements.allSatisfy({ completes($0) }) { checkAssignable(from: bodyTy, to: ret, at: bodyEnd) }
            } else if let returned = returnedType {
                if bodyTy == types.neverType {
                    bodyTy = returned
                } else {
                    checkAssignable(from: bodyTy, to: returned, at: bodyEnd)
                }
            }
            currentReturnType = savedReturn
            isReturnOpen = savedOpenReturn
            returnedType = savedReturned
            if hasExpectedSignature && params.count != expectedParamTypes.count {
                diagnostics.error(.typeMismatch, "the closure takes \(params.count) parameter(s) where \(expectedParamTypes.count) are expected", at: node.span)
            }
            checkAsm(row: expectedRow + (inferredRow ?? []), suspends: suspendingCalls.count > suspendingBefore)
            asmHere = savedAsm
            let bodyRow = inferredRow ?? [], bodyErrors = inferredErrors ?? []
            if openClosure != exprID || !hasExpectedSignature {
                inferredRow = savedRow
                inferredErrors = savedErrors
            }
            currentThrowsType = savedThrows
            doErrors = savedDo
            shownInErrorSet = savedShown
            sealedLoopBase = savedSealedBase
            activeCapabilities = savedCaps
            currentNode = savedNode
            localFunctions = savedFunctions
            popScope()
            _ = scopeDepthAtClosure.popLast()
            let captures = captureStack.popLast() ?? [:]
            let mutatedCaptures = mutatedCaptureStack.popLast() ?? [:]
            let movedCaptures = movedCaptureStack.popLast() ?? []
            // What the closure holds: a lent one borrows, as its accesses say, and a
            // `linear` one owns whole variables, whose other parts it must consume.
            let uses = captureUses.popLast() ?? [:]
            let places = captures.sorted(by: { $0.key < $1.key }).flatMap { name, info in
                capturedPlaces(name, rootType: info.type, uses: uses[name] ?? [], isWhole: expectedTraits.contains(.linear))
                    .map { (capture: $0, span: info.span) }
            }
            /// What is judged of the closure: its places if it escapes, and else
            /// the variables it borrows.
            let held: [(name: String, type: TypeID, span: SourceSpan)] = isEscaping
                ? places.map { ($0.capture.name, $0.capture.type, $0.span) }
                : captures.sorted(by: { $0.key < $1.key }).map { ($0.key, $0.value.type, $0.value.span) }
            activeSkolems = savedSkolems
            genericScope = savedBrandScope
            let firstNamed = uses.mapValues { $0.map(\.start).min() ?? 0 }
            tables.closureCaptures[currentFile, default: [:]][exprID] = captures
                .sorted { (firstNamed[$0.key] ?? 0, $0.key) < (firstNamed[$1.key] ?? 0, $1.key) }
                .map { Capture(root: $0.key == "self" ? .receiver : lookupLocal($0.key)?.id ?? .parameter(0), name: $0.key, type: $0.value.type, isMutated: mutatedCaptures[$0.key] != nil, isMoved: movedCaptures.contains($0.key)) }
            tables.capturedRows[currentFile, default: [:]][exprID] = capturedRow

            // Check brand escape: closure result type cannot mention its own skolem brands (§7.4).
            if !freshSkolems.isEmpty {
                let skolemSet = Set(freshSkolems)
                if typeContainsAnySymbol(bodyTy, in: skolemSet) {
                    diagnostics.error(
                        .brandEscapes,
                        "branded value cannot escape its rank-2 closure scope",
                        at: body.span
                    )
                }
            }

            // Check `@sendable` closure captures (§7.3, §7.4).
            if isExpectedSendable {
                // What the closure borrows `read`, another thread reaches where it is: it
                // must be `Shareable`. What it moves in, or borrows `inout`, must be
                // `Sendable`. Only a `linear` closure may change a capture (§7.3).
                let isOnce = expectedTraits.contains(.linear)
                for capInfo in held {
                    let capName = capInfo.name
                    let isBorrowedRead = isExpectedNonescaping
                        && !(isOnce && (mutatedCaptures[capName] != nil || movedCaptures.contains(capName)))
                    if isBorrowedRead && !rules.isShareable(capInfo.type, bounds: typeParamBounds) {
                        diagnostics.error(
                            .notShareable,
                            "`@sendable` closure borrows `\(capName)`, whose type `\(types.format(capInfo.type, symbols: symbols))` is not `Shareable`",
                            at: capInfo.span
                        )
                    } else if !isBorrowedRead && !rules.isSendable(capInfo.type, bounds: typeParamBounds) {
                        diagnostics.error(
                            .typeMismatch,
                            "`@sendable` closure cannot capture non-`Sendable` value `\(capName)` of type `\(types.format(capInfo.type, symbols: symbols))`",
                            at: capInfo.span
                        )
                    }
                }
                if !isOnce {
                    for (capName, mutSpan) in mutatedCaptures {
                        diagnostics.error(
                            .typeMismatch,
                            "`@sendable` closure cannot mutate captured variable `\(capName)` (§7.3)",
                            at: mutSpan
                        )
                    }
                }
            }

            // A `@shareable` closure is read by many at once: every capture is
            // `Shareable`, and its body changes none (§7.3).
            if isExpectedShareable {
                for capInfo in held where !rules.isShareable(capInfo.type, bounds: typeParamBounds) {
                    let capName = capInfo.name
                    diagnostics.error(
                        .notShareable,
                        "`@shareable` closure captures `\(capName)`, whose type `\(types.format(capInfo.type, symbols: symbols))` is not `Shareable`",
                        at: capInfo.span)
                }
                for (capName, mutSpan) in mutatedCaptures {
                    diagnostics.error(.notShareable, "`@shareable` closure cannot change the captured `\(capName)` (§7.3)", at: mutSpan)
                }
            }

            let retTy = expectedRet ?? types.defaultLiteralType(bodyTy)
            if expectedTraits.contains(.pointer) && !captures.isEmpty {
                diagnostics.error(.typeMismatch, "a closure that captures is not an `fn` (§7.3)", at: node.span)
            }
            if expectedTraits.contains(.named) {
                diagnostics.error(.typeMismatch, "a closure is not a named function: give the place it goes to a `fn` or closure type (§7.3)", at: node.span)
            }
            var expected = expected
            if isResultOpen || isThrowsOpen, let exp = expected,
               case .function(let t, let noPanic, let nonescaping, let brands, let ps, let row, let thrown, let result) = types[exp] {
                expected = types.intern(.function(
                    traits: t, isNoPanic: noPanic, isNonescaping: nonescaping, brands: brands,
                    params: ps, capabilities: row,
                    throwsType: isThrowsOpen ? types.errorSet(namedErrors + bodyErrors) : thrown,
                    returnType: isResultOpen ? retTy : result))
            }
            if !isEscaping || expectedTraits.contains(.pointer), let exp = expected, hasExpectedSignature {
                return exp
            }

            let isLinear = expectedTraits.contains(.linear)
            for info in held where !rules.conforms(info.type, to: symbols.escapableProtoSym, typeParamBounds: typeParamBounds) {
                diagnostics.error(.viewEscapes, "an escaping closure cannot capture `\(info.name)`, which is `nonescaping` (§7.4)", at: info.span)
            }
            if !isLinear {
                for (name, mutSpan) in mutatedCaptures.sorted(by: { $0.key < $1.key }) {
                    diagnostics.error(.moveOutOfCapture, "only a `linear` escaping closure may change its capture `\(name)` (§7.4)", at: mutSpan)
                }
            }
            let signature: TypeID
            if let exp = expected, hasExpectedSignature {
                signature = exp
            } else {
                signature = types.function(
                    params: paramFnTypes,
                    capabilities: bodyRow,
                    throwsType: types.errorSet(bodyErrors),
                    returnType: retTy
                )
            }
            return types.closure(ClosureInfo(
                signature: signature,
                captures: places.map(\.capture),
                isLinear: isLinear,
                changesCaptures: !mutatedCaptures.isEmpty
            ))

        case .comptimeBlock(let b):
            return checkComptime { checkBlock(b, expected: expected) }

        case .comptimeExpr(let e):
            // `comptime if` and `comptime match` choose by a comptime condition; what
            // they choose is ordinary code (§10).
            var head: ExprID? = e, isBranch = false
            while let current = head {
                head = nil
                switch currentAST.arena[current].kind {
                case .if(.expr(let condition), _, let otherwise):
                    comptimeHeads.insert(condition)
                    decidedIfs[current] = decidedByField(condition)
                    tables.fieldChoices[currentFile, default: [:]][current] = decidedIfs[current].map { $0 ? 0 : 1 }
                    tables.cfgChoices[currentFile, default: [:]][current] = activeBranch(of: condition).map { $0 ? 0 : 1 }
                    isBranch = true
                    if case .expr(let chained) = otherwise { head = chained }
                case .match(_, let scrutinee, let arms):
                    comptimeHeads.insert(scrutinee)
                    decidedArms[current] = armDecidedByField(scrutinee, arms)
                    tables.fieldChoices[currentFile, default: [:]][current] = decidedArms[current]
                    tables.cfgChoices[currentFile, default: [:]][current] = activeArm(of: scrutinee, arms)
                    isBranch = true
                default:
                    break
                }
            }
            if isBranch { return checkExpr(e, expected: expected) }
            return checkComptime { checkExpr(e, expected: expected) }

        case .try(let kind, let operand):
            // `try` and its variants are operators on a `Result` (§9).
            let hint = kind == .optional ? expected.map { unwrapOptionalIfNeeded($0) } : expected
            let opTy = checkExpr(operand, expected: hint)
            // `hint` is for the unwrapped `ok` value, not a coercion of the `Result` itself.
            tables.conversions[currentFile]?[operand] = nil
            coercions[currentFile]?[operand] = nil
            guard let (value, error) = resultParts(opTy) else {
                if opTy != types.errorType {
                    diagnostics.error(.typeMismatch, "`try` applies to a `Result`, found `\(types.format(opTy, symbols: symbols))`", at: node.span)
                }
                return types.errorType
            }
            let thrown = types.errorMembers(error)
            switch kind {
            case .propagate:
                if doErrors != nil {
                    doErrors?.append(contentsOf: thrown)
                } else {
                    requirePropagable(thrown, verb: "`try` propagates", at: node.span)
                }
                return value
            case .optional:
                requireDiscardableErrors(thrown, by: "`try?`", at: node.span)
                return types.optional(types.defaultLiteralType(value))
            case .force:
                // A panic runs nothing, so nothing is discarded (§5.5, §9.1).
                return value
            }

        case .do(let body, let catches):
            return checkDo(body: body, catches: catches, expected: expected, at: node.span)

        case .copy(let inner):
            return checkExpr(inner, expected: expected)

        case .throw(let inner):
            // Inside a `do` it goes to the clauses, as a `try` does (§9).
            if doErrors != nil {
                var head = inner
                if case .call(let callee, _) = currentAST.arena[head].kind { head = callee }
                if case .implicitMember(let name) = currentAST.arena[head].kind {
                    diagnostics.error(.typeMismatch, "a `throw` inside a `do` has no type to take `.\(name)` from: write `T.\(name)` (§9)", at: currentAST.arena[inner].span)
                    // So that the `do` is not also said to raise nothing.
                    doErrors?.append(types.errorType)
                    return types.neverType
                }
                let got = types.defaultLiteralType(checkExpr(inner, expected: nil))
                requireErrors(types.errorMembers(got), at: currentAST.arena[inner].span)
                doErrors?.append(contentsOf: types.errorMembers(got))
                return types.neverType
            }
            let members = types.errorMembers(currentThrowsType)
            let singleExpected: TypeID? = (inferredErrors == nil && members.count == 1) ? members[0] : nil
            let got = types.defaultLiteralType(checkExpr(inner, expected: singleExpected))
            if inferredErrors == nil && members.count == 1 && types.errorMembers(got).count == 1 && !shownInErrorSet.contains(got) {
                checkAssignable(from: got, to: members[0], at: currentAST.arena[inner].span)
            } else if got != types.errorType {
                // Where the set is inferred, nothing else says what may be in it.
                if inferredErrors != nil { requireErrors(types.errorMembers(got), at: currentAST.arena[inner].span) }
                requirePropagable(types.errorMembers(got), verb: "`throw` returns", at: node.span)
            }
            return types.neverType

        case .typeOf(let tyExpr):
            tables.namedTypes[currentFile, default: [:]][exprID] = resolveType(tyExpr)
            return types.intern(.nominal(symbols.typeSym, []))

        case .addr(let path, let indexExpr):
            return checkAddrExpr(path: path, indexExpr: indexExpr, exprID: exprID, expected: expected, at: node.span)

        case .arrayLiteral(let elems):
            let elemExpected = expectedPart(of: exprID, expected) { if case .array(let e, _) = $0 { return e }; return nil }
            var inferredElem = elemExpected.known
            for elem in elems {
                let t = checkPart(elem, expected: (inferredElem, elemExpected.partly))
                if inferredElem == nil {
                    inferredElem = types.defaultLiteralType(t)
                } else {
                    checkAssignable(from: t, to: inferredElem!, at: currentAST.arena[elem].span)
                }
            }
            return types.array(element: inferredElem ?? types.errorType, count: .int(Int64(elems.count)))

        case .arrayRepeat(let valExpr, let countExpr):
            let elemExpected = expectedPart(of: exprID, expected) { if case .array(let e, _) = $0 { return e }; return nil }
            let vTy = types.defaultLiteralType(checkPart(valExpr, expected: elemExpected))
            _ = checkExpr(countExpr, expected: types.intType)
            let count = arrayLength(countExpr)
            if !isInComptimeContext && vTy != types.errorType
                && !rules.isImplicitlyCopyable(vTy, typeParamBounds: typeParamBounds, size: { rules.layout(of: $0)?.size }) {
                requireEvaluable(valExpr)
            }
            return types.array(element: placedType(vTy, in: elemExpected.known), count: count)

        case .tuple(let elems):
            let tys = elems.enumerated().map { (i, e) -> TypeID in
                let exp = expectedPart(of: exprID, expected) { if case .tuple(let es) = $0, i < es.count { return es[i] }; return nil }
                return placedType(types.defaultLiteralType(checkPart(e, expected: exp)), in: exp.known)
            }
            return types.intern(.tuple(tys))
        }
    }

    private typealias ExpectedPart = (known: TypeID?, partly: (type: TypeID, unknown: Set<SymbolID>)?)

    /// What is wanted of a part of the literal `expr`: the type of it, or as much
    /// of that as is known while the rest is inferred from the literal.
    private func expectedPart(of expr: ExprID, _ expected: TypeID?, _ part: (TypeKind) -> TypeID?) -> ExpectedPart {
        if let expected { return (part(types[unwrapped(expected)]), nil) }
        guard let (type, unknown) = partlyExpected[expr], let found = part(types[unwrapped(type)]) else { return (nil, nil) }
        return typeContainsAnySymbol(found, in: unknown) ? (nil, (found, unknown)) : (found, nil)
    }

    private func checkPart(_ expr: ExprID, expected: ExpectedPart) -> TypeID {
        checkExpr(expr, expected: expected.known, partly: expected.partly)
    }

    /// Checks `expr`, of whose type only a part may be known yet.
    func checkExpr(_ expr: ExprID, expected: TypeID?, partly: (type: TypeID, unknown: Set<SymbolID>)?) -> TypeID {
        guard expected == nil, let partly else { return checkExpr(expr, expected: expected) }
        partlyExpected[expr] = partly
        defer { partlyExpected[expr] = nil }
        return checkExpr(expr, expected: nil)
    }

    /// The value of a repeat literal of values that are not copied is evaluated
    /// for each element, and so must be one that could be evaluated at compile
    /// time (§10, §11).
    private func requireEvaluable(_ expr: ExprID) {
        let node = currentAST.arena[expr]
        func refuse(_ why: String) {
            diagnostics.error(
                .typeMismatch,
                "a repeat literal of values that are not copied takes an expression that can be evaluated at compile time, and \(why) (§11)",
                at: node.span)
        }
        if staticNames[currentFile]?.contains(expr) == true { return refuse("a `static` is read when the program runs") }
        switch node.kind {
        case .intLiteral, .floatLiteral, .stringLiteral, .byteStringLiteral, .byteCharLiteral, .boolLiteral,
             .nilLiteral, .unitLiteral, .selfUpper, .implicitMember, .typeOf, .comptimeBlock, .comptimeExpr:
            break
        case .ident(let name):
            if lookupLocal(name) != nil { refuse("`\(name)` is known only at run time") }
        case .selfLower:
            refuse("`self` is known only at run time")
        case .member(let base, _), .optionalMember(let base, _):
            requireEvaluable(base)
        case .call(let callee, let args):
            if let symbol = calleeFuncSymbol[callee], case .func(let f) = symbols[symbol], !f.isBuiltin, !f.isComptime {
                return refuse("`\(f.name)` is not `comptime`")
            }
            requireEvaluable(callee)
            args.forEach { requireEvaluable($0.expr) }
        case .bracketApply(let base, let args):
            requireEvaluable(base)
            for arg in args { if case .arg(let value) = arg.kind { requireEvaluable(value.expr) } }
        case .forceUnwrap(let inner), .unary(_, let inner), .bitCast(let inner, _), .copy(let inner),
             .try(_, let inner), .arrayRepeat(let inner, _):
            requireEvaluable(inner)
        case .binary(let op, let lhs, let rhs):
            // A comparison of values that are no primitives calls what their
            // types declare.
            if [.eq, .neq, .lt, .lte, .gt, .gte].contains(op), let type = exprTypes[currentFile]?[lhs] {
                let name = op == .eq || op == .neq ? "eq" : "compare"
                if let run = runTimeComparison(name, of: type) { return refuse("`\(run)` is not `comptime`") }
            }
            requireEvaluable(lhs)
            requireEvaluable(rhs)
        case .arrayLiteral(let parts), .tuple(let parts):
            parts.forEach(requireEvaluable)
        case .addr:
            refuse("an address is not known until then")
        // An `if` or `match` is, where all its parts are.
        case .if(.expr(let condition), let then, let otherwise):
            requireEvaluable(condition)
            requireEvaluable(then)
            switch otherwise {
            case .block(let block): requireEvaluable(block)
            case .expr(let chained): requireEvaluable(chained)
            case nil: break
            }
        case .match(_, let scrutinee, let arms):
            requireEvaluable(scrutinee)
            for arm in arms {
                if let condition = arm.guardExpr { requireEvaluable(condition) }
                switch arm.body {
                case .block(let block): requireEvaluable(block)
                case .stmt(let statement): requireEvaluable(statement)
                }
            }
        case .if, .closure, .do, .throw, .statement:
            unknownWhetherEvaluable(node.span)
        }
    }

    /// The `eq` or `compare`, written without `comptime`, that comparing two
    /// values of `type` would call, of itself or of what it holds.
    private func runTimeComparison(_ name: String, of type: TypeID, _ seen: Set<TypeID> = []) -> String? {
        if seen.contains(type) { return nil }
        if case .nominal(let owner, _) = types[type] {
            var written = false
            for symbol in symbols.symbols {
                guard case .func(let f) = symbol, f.name == name, f.ownerType == owner, !f.isBuiltin else { continue }
                if !f.isComptime { return "\(symbols.name(of: owner)).\(name)" }
                written = true
            }
            // A written one decides what is compared under it.
            if written { return nil }
        }
        for held in rules.directHeldTypes(of: type) {
            if let run = runTimeComparison(name, of: held, seen.union([type])) { return run }
        }
        return nil
    }

    private func requireEvaluable(_ block: Block) {
        block.statements.forEach { requireEvaluable($0) }
    }

    private func requireEvaluable(_ statement: StmtID) {
        switch currentAST.arena[statement].kind {
        case .expr(let value), .binding(_, _, _, let value): requireEvaluable(value)
        default: unknownWhetherEvaluable(currentAST.arena[statement].span)
        }
    }

    private func unknownWhetherEvaluable(_ span: SourceSpan) {
        diagnostics.error(
            .unimplemented,
            "this compiler does not tell whether this can be evaluated at compile time, so write it as `comptime { ... }` (§11)",
            at: span)
    }

    /// The type a value of `type` is wrapped from (§9).
    private func unwrapped(_ type: TypeID) -> TypeID {
        if case .optional(let inner) = types[type] { return unwrapped(inner) }
        return type
    }

    /// The value of a block that was checked before its type was known: a
    /// literal there is checked again against the type, as one written where it
    /// is expected is. So what is lowered has that type, wrapped where it is an
    /// optional, and a literal out of range is refused.
    private func settleTail(_ block: Block, _ literal: TypeID, as wanted: TypeID) -> TypeID {
        guard let last = block.statements.last, case .expr(let tail) = currentAST.arena[last].kind else { return literal }
        var number = wanted
        while case .optional(let inner) = types[number] { number = inner }
        let takes = literal == types.intLiteralType
            ? types.isInteger(number) && number != types.intLiteralType || types.isFloat(number)
            : types.isFloat(number)
        return takes ? checkExpr(tail, expected: wanted) : literal
    }

    /// An array or tuple literal written where the type was still to be inferred
    /// is converted element by element once it is known. Gives its type then.
    func settleLiteral(_ expr: ExprID, _ type: TypeID, as wanted: TypeID) -> TypeID {
        func element(_ expr: ExprID, _ type: TypeID, as wanted: TypeID) -> TypeID {
            let settled = settleLiteral(expr, type, as: wanted)
            let placed = placedType(settled, in: wanted)
            if placed != settled { noteConversion(expr, from: settled, to: placed) }
            return placed
        }
        let settled: TypeID
        switch (currentAST.arena[expr].kind, types[type], types[unwrapped(wanted)]) {
        case (.tuple(let elems), .tuple(let have), .tuple(let want)) where have.count == want.count && elems.count == want.count:
            settled = types.intern(.tuple(elems.indices.map { element(elems[$0], have[$0], as: want[$0]) }))
        case (.arrayLiteral(let elems), .array(let have, let count), .array(let want, _)):
            let placed = elems.map { element($0, have, as: want) }
            settled = types.array(element: placed.first ?? have, count: count)
        case (.arrayRepeat(let value, _), .array(let have, let count), .array(let want, _)):
            settled = types.array(element: element(value, have, as: want), count: count)
        default:
            return type
        }
        exprTypes[currentFile]?[expr] = settled
        return settled
    }

    /// A value written into an array or tuple is converted where it is written, to
    /// the type the context gives that place. A `some` there is filled by it.
    private func placedType(_ type: TypeID, in expected: TypeID?) -> TypeID {
        guard let expected, type != types.neverType, !typeContainsSome(expected),
              isAssignable(from: type, to: expected) else { return type }
        return expected
    }

    private func typeContainsSome(_ type: TypeID) -> Bool {
        switch types[type] {
        case .someBound: return true
        case .nominal(_, let args):
            return args.contains { if case .type(let t) = $0 { return typeContainsSome(t) }; return false }
        case .optional(let inner), .array(let inner, _): return typeContainsSome(inner)
        case .tuple(let elements): return elements.contains(where: typeContainsSome)
        default: return false
        }
    }

    /// A generic function named where a function type is expected takes its type
    /// arguments from it (§7.3).
    func instantiatedFunctionValue(_ exprID: ExprID, _ generic: TypeID, expected: TypeID?, at span: SourceSpan) -> TypeID? {
        guard let expected, case .function = types[expected], let (symbol, _) = pendingGenericFunc[exprID],
              case .func(let f) = symbols[symbol], f.genericParams.allSatisfy({ if case .type = $0.kind { return true }; return false })
        else { return nil }
        var subst: [SymbolID: TypeArg] = [:]
        unifyGeneric(pattern: generic, concrete: expected, genericParams: Set(f.genericParams.map(\.symbol)), subst: &subst)
        guard f.genericParams.allSatisfy({ subst[$0.symbol] != nil }) else { return nil }
        pendingGenericFunc[exprID] = nil
        tables.instantiations[currentFile, default: [:]][exprID] = subst
        verifyGenericBounds(params: f.genericParams, subst: subst, at: span)
        checkPredicates(f.wherePredicates, in: f.declFileID, params: f.genericParams, subst: subst, at: span)
        genericCalls.append(GenericCall(callee: symbol, arguments: subst, span: span))
        let arguments = f.genericParams.compactMap { subst[$0.symbol] }
        if arguments.allSatisfy({ rules.isFixed($0) }) {
            genericInstantiations.append(GenericInstantiation(symbol: symbol, typeArgs: arguments, ownerArgs: [], span: span))
        }
        return funcType(of: f, subst: subst)
    }

    func resolveIdentExpr(_ name: String, exprID: ExprID, at span: SourceSpan) -> TypeID {
        func resolves(_ resolution: NameResolution) { tables.names[currentFile, default: [:]][exprID] = resolution }
        if let local = lookupLocal(name, at: span) {
            resolves(.local(local.id))
            return local.type
        }
        if let gpSym = genericScope[name] {
            switch symbols[gpSym] {
            case .genericConstParam(_, let ty):
                resolves(.constParameter(gpSym))
                return ty
            case .genericTypeParam:
                resolves(.typeParameter(gpSym))
                return types.metatype(types.intern(.typeParam(gpSym)))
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
            resolves(.symbol(sym))
            return valueTypeOfSymbol(sym, exprID: exprID)
        }
        if let modID = importedModule(name, at: span) {
            resolves(.module(modID))
            return types.intern(.module(modID))
        }
        if let prim = PrimitiveKind(rawValue: name) {
            resolves(.primitiveType(prim))
            return types.metatype(types.primitive(prim))
        }
        if let sym = symbols[symbols.coreModuleID].members[name] {
            resolves(.symbol(sym))
            return valueTypeOfSymbol(sym, exprID: exprID)
        }
        diagnostics.error(.noMember, "cannot find `\(name)` in scope\(ForeignNames.hint(name))", at: span)
        return types.errorType
    }

    func useInoutWhileInferring(_ capability: TypeID) -> Bool {
        usedCapabilities.insert(capability)
        guard let index = inferredRow?.firstIndex(where: { $0.cap == capability }),
              outerCapabilities[capability] == true else { return false }
        inferredRow?[index] = CapEntry(cap: capability, isInout: true)
        activeCapabilities[capability] = true
        return true
    }

    /// In a closure whose row is being inferred, naming a capability puts it in
    /// that row (§8.2); the call the closure is passed to must then have it.
    func useWhileInferring(_ capability: TypeID) {
        usedCapabilities.insert(capability)
        guard inferredRow != nil, activeCapabilities[capability] == nil else { return }
        inferredRow?.append(CapEntry(cap: capability, isInout: false))
        activeCapabilities[capability] = false
    }

    func valueTypeOfSymbol(_ sym: SymbolID, exprID: ExprID) -> TypeID {
        switch symbols[sym] {
        case .builtinCapability(let name) where !typeNames.contains(exprID):
            diagnostics.error(.typeMismatch, "`\(name)` is permission, not a value (§8.1)", at: currentAST.arena[exprID].span)
            return types.errorType
        case .protocol:
            let protoTy = types.intern(.nominal(sym, []))
            useWhileInferring(protoTy)
            if activeCapabilities[protoTy] != nil {
                tables.names[currentFile, default: [:]][exprID] = .capability(protoTy)
                return types.intern(.dynBound([protoTy]))
            }
            return types.metatype(protoTy)
        case .struct(let s) where s.modifiers.contains(.capability) && !typeNames.contains(exprID):
            // Where an expression is expected, the name of a capability in scope
            // is its value (§8.1).
            let own = types.intern(.nominal(sym, []))
            useWhileInferring(own)
            if activeCapabilities[own] != nil { tables.names[currentFile, default: [:]][exprID] = .capability(own) }
            return activeCapabilities[own] != nil ? own : types.metatype(own)
        case .struct, .enum:
            return types.metatype(types.intern(.nominal(sym, [])))
        case .func(let f):
            calleeFuncSymbol[exprID] = sym
            requireFeatures(of: f, at: currentAST.arena[exprID].span)
            if sym == symbols.volatileLoadSym {
                pendingBuiltinCalls[exprID] = .volatileLoad(explicitType: nil)
            } else if sym == symbols.volatileStoreSym {
                pendingBuiltinCalls[exprID] = .volatileStore(explicitType: nil)
            } else if !f.genericParams.isEmpty {
                pendingGenericFunc[exprID] = (sym, [])
            }
            return funcType(of: f, subst: [:])
        case .const:
            resolveConst(sym)
            resolvePendingConst(sym, at: currentAST.arena[exprID].span)
            guard case .const(let c) = symbols[sym] else { return types.errorType }
            if case .int(let value) = c.value { constantNames[currentFile, default: [:]][exprID] = value }
            return c.type
        case .typeAlias:
            // A generic one named without its arguments is refused here.
            let aliased = expandAlias(sym, [], at: currentAST.arena[exprID].span)
            return aliased == types.errorType ? aliased : types.metatype(aliased)
        case .staticVar(let s):
            staticNames[currentFile, default: []].insert(exprID)
            if isInStaticInitializer {
                diagnostics.error(.typeMismatch, "`\(s.name)` is a `static`, which is read when the program runs: an initializer reads none (§4.3)", at: currentAST.arena[exprID].span)
            }
            if s.isThreadLocal {
                diagnostics.error(.typeMismatch, "a `@thread_local static` is reached only by `\(s.name).access(f)` (§4.3)", at: currentAST.arena[exprID].span)
                return types.errorType
            }
            if s.isNoInit || s.isExtern {
                diagnostics.error(.typeMismatch, "`\(s.name)` is not readable as a variable: it is reached through `addr(\(s.name))` (§12.3)", at: currentAST.arena[exprID].span)
            }
            return s.type
        default:
            return types.errorType
        }
    }

    func resolveImplicitMember(_ name: String, exprID: ExprID, expected: TypeID?, at span: SourceSpan) -> TypeID {
        guard let exp = expected else {
            diagnostics.error(.typeMismatch, "cannot infer enum type for `.\(name)` without context", at: span)
            return types.errorType
        }
        let target = unwrapOptionalIfNeeded(exp)
        if case .nominal(let sym, _) = types[target], case .enum(let e) = symbols[sym] {
            if let found = e.cases.first(where: { $0.name == name }) {
                if !found.payloads.isEmpty {
                    diagnostics.error(.typeMismatch, "`.\(name)` takes \(found.payloads.count) value(s): write them (§6.2)", at: span)
                }
                noteImplicitCase(exprID, sym, name)
                return target
            }
            diagnostics.error(.noMember, "enum `\(e.name)` has no case `.\(name)`", at: span)
            return types.errorType
        }
        return target
    }

    func checkMemberAccess(
        exprID: ExprID,
        baseExpr: ExprID,
        name: String,
        isOptionalChain: Bool,
        at span: SourceSpan
    ) -> TypeID {
        // Static members are reached through the name as the type it is.
        if case .ident(let typeName) = currentAST.arena[baseExpr].kind, lookupLocal(typeName) == nil,
           let sym = symbols[currentModule].members[typeName], case .struct(let s) = symbols[sym],
           s.staticMethods[name] != nil {
            typeNames.insert(baseExpr)
        }
        var rawBase = checkExpr(baseExpr, expected: nil)
        if rawBase == types.errorType { return types.errorType }
        // A literal that is asked for a member has its default type.
        if rawBase != types.defaultLiteralType(rawBase) {
            rawBase = checkExpr(baseExpr, expected: types.defaultLiteralType(rawBase))
        }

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
        if memberTy != types.errorType { noteMember(exprID, of: baseTy, name: name) }
        if !isOptionalChain && calleeFuncSymbol[exprID] == nil {
            if case .nominal(let sym, _) = types[baseTy], case .struct(let s) = symbols[sym],
               let index = s.fields.firstIndex(where: { $0.name == name }) {
                noteFieldChain(exprID, of: baseExpr, .field(name: name, index: index), type: memberTy)
            } else if case .tuple = types[baseTy], let index = Int(name) {
                noteFieldChain(exprID, of: baseExpr, .field(name: name, index: index), type: memberTy)
            }
        }
        // A member that is an Optional already is not wrapped again (§9).
        guard isOptionalChain else { return memberTy }
        if case .optional = types[memberTy] { return memberTy }
        return types.optional(memberTy)
    }

    /// What `-` or `~` asks of its operand where its result is `wanted`. The
    /// result is converted, not the operand: an optional or a `dyn` is made of
    /// what the operator gives.
    private func operandType(wanted: TypeID?) -> TypeID? {
        guard var wanted else { return nil }
        while case .optional(let inner) = types[wanted] { wanted = inner }
        switch types[wanted] {
        case .dynBound, .someBound: return nil
        default: return wanted
        }
    }

    private func nonLiteral(_ ty: TypeID) -> TypeID? {
        // A branch that does not complete says nothing about the other's type.
        ty == types.intLiteralType || ty == types.floatLiteralType || ty == types.neverType ? nil : ty
    }

    /// The value and error of a `Result`.
    func resultParts(_ type: TypeID) -> (value: TypeID, error: TypeID)? {
        guard case .nominal(let sym, let args) = types[type], sym == symbols.resultSym, args.count == 2,
              case .type(let value) = args[0], case .type(let error) = args[1] else { return nil }
        return (value, error)
    }

    /// §9: what is thrown is a struct, enum or primitive, as in `throws(...)`.
    private func requireErrors(_ members: [TypeID], at span: SourceSpan) {
        for member in members {
            switch types[member] {
            case .array, .tuple, .optional, .dynBound, .someBound, .function, .closure:
                diagnostics.error(.typeMismatch, "an error is a struct, enum or primitive, not `\(types.format(member, symbols: symbols))` (§9)", at: span)
            default:
                break
            }
        }
    }

    private func requirePropagable(_ errors: [TypeID], verb: String, at span: SourceSpan) {
        let declared = types.errorMembers(currentThrowsType)
        for error in errors where error != types.errorType && !declared.contains(error) && !shownInErrorSet.contains(error) {
            if inferredErrors != nil {
                inferredErrors?.append(error)
                continue
            }
            let name = types.format(error, symbols: symbols)
            diagnostics.error(
                .typeMismatch,
                declared.isEmpty
                    ? "\(verb) error `\(name)` in a function that does not declare `throws(...)`"
                    : "\(verb) error `\(name)`, which `throws(\(types.format(currentThrowsType!, symbols: symbols)))` does not contain",
                at: span
            )
        }
    }

    private func isMarkerCapability(_ cap: TypeID) -> Bool {
        if case .nominal(let sym, _) = types[cap] { return symbols.builtinCapabilities.values.contains(sym) }
        return false
    }

    func requireCapability(_ cap: TypeID, at span: SourceSpan) {
        switch types[cap] {
        case .nominal(let sym, _):
            if case .protocol = symbols[sym] { return }
            if case .struct(let s) = symbols[sym], s.modifiers.contains(.capability) { return }
            if symbols.builtinCapabilities.values.contains(sym) { return }
        case .typeParam, .error:
            return
        case .assocType(_, let protoSym, let name):
            if case .protocol(let p) = symbols[protoSym], p.assocRows[name] != nil { return }
        default:
            break
        }
        diagnostics.error(.typeMismatch, "`\(types.format(cap, symbols: symbols))` is not a capability (§8)", at: span)
    }

    /// §6.3: reading a field of a union needs `RawMemory`.
    private func requireRawMemoryForUnion(_ exprID: ExprID, _ base: ExprID, at span: SourceSpan) {
        guard assignedPlace != exprID, let baseTy = exprTypes[currentFile]?[base],
              case .nominal(let sym, _) = types[baseTy], case .struct(let s) = symbols[sym], s.isUnion else { return }
        requireBuiltinCapability(["RawMemory"], operation: "reading a field of a union", at: span)
    }

    private func requireDiscardableErrors(_ errors: [TypeID], by what: String, at span: SourceSpan) {
        for error in errors where !rules.conforms(error, to: symbols.discardableProtoSym, typeParamBounds: typeParamBounds) {
            diagnostics.error(.linearNotConsumed, "\(what) would discard a `linear` error of type `\(types.format(error, symbols: symbols))` (§5.5)", at: span)
        }
    }

    /// `do { } catch ...`: the clauses must cover every error the body raises, by
    /// `try` or by `throw` (§9).
    private func checkDo(body: Block, catches: [CatchClause], expected: TypeID?, at span: SourceSpan) -> TypeID {
        let savedDo = doErrors
        doErrors = []
        let reported = diagnostics.diagnostics.count
        let bodyTy = checkBlock(body, expected: expected)
        // With nothing raised there is nothing to catch, unless the body is already in error.
        var spent = doErrors?.isEmpty == true && diagnostics.diagnostics.count == reported
        let raised = types.errorMembers(types.errorSet(doErrors ?? []))
        doErrors = savedDo

        var remaining = raised
        var partial: [TypeID: [PatternID]] = [:]
        var resultTy = bodyTy
        // Behind a clause that takes everything, only that is said.
        var caughtAll = false
        for clause in catches {
            if spent {
                diagnostics.error(.unreachable, "no error is left for this `catch`, so control cannot reach it (§5.7, §9)", at: clause.span)
                spent = false
            }
            switch clause.pattern.map({ currentAST.arena[$0].kind }) {
            case nil, .letBinding?, .ident?, .wildcard?: spent = true; caughtAll = true
            default: break
            }
            pushScope()
            if let pat = clause.pattern {
                let node = currentAST.arena[pat]
                var bound = types.errorType
                switch node.kind {
                case .typedMember(let path, _, let sub):
                    if let member = errorMember(named: path, in: raised, patternSpan: node.span) {
                        bound = member
                        bindPattern(sub, type: member, isMutable: false)
                        if !caughtAll { refuseSpent(member, sub, raised: raised, remaining: remaining, partial: partial, at: clause.span) }
                        if isIrrefutablePattern(sub) {
                            remaining.removeAll { $0 == member }
                        } else {
                            partial[member, default: []].append(sub)
                        }
                    } else {
                        bindPattern(sub, type: types.errorType, isMutable: false)
                    }
                case .letBinding, .ident, .wildcard:
                    bound = types.errorSet(remaining) ?? types.errorType
                    if case .wildcard = node.kind { requireDiscardableErrors(remaining, by: "`_`", at: node.span) }
                    bindPattern(pat, type: bound, isMutable: false)
                    remaining = []
                default:
                    if raised.count == 1 {
                        bound = raised[0]
                        if !caughtAll { refuseSpent(bound, pat, raised: raised, remaining: remaining, partial: partial, at: clause.span) }
                        partial[bound, default: []].append(pat)
                        if isIrrefutablePattern(pat) { remaining = [] }
                    } else {
                        diagnostics.error(.typeMismatch, "a bare `catch` pattern needs a `do` block with exactly one error type; write `T(pattern)`", at: node.span)
                    }
                    bindPattern(pat, type: bound, isMutable: false)
                }
                catchTypes[currentFile, default: [:]][pat] = bound
            } else {
                requireDiscardableErrors(remaining, by: "a `catch` with no pattern", at: clause.span)
                remaining = []
            }
            let target = expected ?? (bodyTy == types.neverType ? nil : bodyTy)
            // Matching a type an abstract set need not contain shows that it does.
            let shown = shownInErrorSet.count
            if let pat = clause.pattern, let caught = catchTypes[currentFile]?[pat],
               !raised.contains(caught), caught != types.errorType,
               types.errorMembers(currentThrowsType).contains(where: isErrorSetParam)
            {
                shownInErrorSet.append(caught)
            }
            joinNextBlock()
            let catchTy = checkBlock(clause.body, expected: target)
            shownInErrorSet.removeSubrange(shown...)
            if let target, catchTy != types.neverType && target != types.unitType {
                checkAssignable(from: catchTy, to: target, at: clause.span)
            }
            if resultTy == types.neverType { resultTy = catchTy }
            popScope()
        }

        for member in remaining where member != types.errorType {
            if let patterns = partial[member], exhaustivenessGap(type: member, patterns: patterns) == nil { continue }
            diagnostics.error(.nonExhaustive, "no `catch` clause handles every `\(types.format(member, symbols: symbols))` this `do` block can throw", at: span)
        }
        return resultTy
    }

    /// A clause that the clauses before it leave nothing to is an error, as a
    /// `match` arm is (§6.2, §9). One that an instantiation empties is not.
    private func refuseSpent(
        _ member: TypeID, _ pattern: PatternID, raised: [TypeID], remaining: [TypeID], partial: [TypeID: [PatternID]], at span: SourceSpan
    ) {
        guard raised.contains(member) else { return }
        if !remaining.contains(member) || partial[member].map({ isCovered(pattern, by: $0, type: member) }) == true {
            diagnostics.error(.unreachable, "the clauses above cover this one, so it can never be taken (§6.2, §9)", at: span)
        }
    }

    func isErrorSetParam(_ type: TypeID) -> Bool {
        if case .typeParam(let s) = types[type] { return errorSetParams.contains(s) }
        if case .assocType(_, let protoSym, let name) = types[type], case .protocol(let p) = symbols[protoSym] {
            return p.assocSets[name] != nil
        }
        return false
    }

    func errorMember(named path: DottedName, in members: [TypeID], patternSpan span: SourceSpan) -> TypeID? {
        let name = path.joined.split(separator: ".").last.map(String.init) ?? path.joined
        let found = members.filter { member in
            switch types[member] {
            case .nominal(let sym, _): return symbols.name(of: sym) == name
            case .primitive(let p): return p.rawValue == name
            default: return false
            }
        }
        if found.count == 1 { return found[0] }
        // An error-set parameter may turn out to contain any type (§9).
        let isAbstract = members.contains(where: isErrorSetParam)
        if found.isEmpty && isAbstract, let sym = resolveTypeSymbol(path: path, span: span) {
            return types.intern(.nominal(sym, []))
        }
        diagnostics.error(
            .typeMismatch,
            found.isEmpty ? "no error of type `\(path.joined)` can be here" : "`\(path.joined)` names more than one error type here",
            at: span
        )
        return nil
    }
}

extension TypeChecker {
    /// `base.name` as the full name of an imported module, such as `a.log`.
    func fullModuleName(_ base: ExprID, _ name: String) -> ModuleID? {
        var parts = [name], expr = base
        while true {
            switch currentAST.arena[expr].kind {
            case .member(let inner, let part):
                parts.append(part)
                expr = inner
            case .ident(let first):
                guard lookupLocal(first) == nil, genericScope[first] == nil, symbols[currentModule].members[first] == nil else { return nil }
                parts.append(first)
                return fileImports[currentFile]?[parts.reversed().joined(separator: ".")]
            default:
                return nil
            }
        }
    }
}
