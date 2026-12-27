import VestraCore
import VestraDiagnostics
import VestraSyntax

// Calls and type construction.
extension TypeChecker {
    // MARK: - Calls

    func checkCall(calleeExpr: ExprID, args: [CallArg], expected: TypeID?, at span: SourceSpan) -> TypeID {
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

    func isConcreteTypeArgs(_ args: [TypeArg]) -> Bool {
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

    func typeContainsAnyUnresolvedParam(_ ty: TypeID) -> Bool {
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

    func funcSignatureUsesReflectionTypes(_ f: FuncSymbol) -> Bool {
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

    func checkTypeConstruction(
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
}
