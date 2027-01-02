import VestraCore
import VestraDiagnostics
import VestraSyntax

// Calls and type construction.
extension TypeChecker {
    // MARK: - Calls

    /// `.name(...)` where an enum is expected builds that case.
    private func checkImplicitCase(_ calleeExpr: ExprID, _ args: [CallArg], expected: TypeID?, at span: SourceSpan) -> TypeID? {
        guard case .implicitMember(let name) = currentAST.arena[calleeExpr].kind, let expected else { return nil }
        let target = unwrapOptionalIfNeeded(expected)
        guard case .nominal(let sym, let targs) = types[target], case .enum(let e) = symbols[sym],
              let found = e.cases.first(where: { $0.name == name }), !found.payloads.isEmpty else { return nil }
        let subst = rules.buildSubstitution(params: e.genericParams, args: targs)
        exprTypes[currentFile, default: [:]][calleeExpr] = target
        noteImplicitCase(calleeExpr, sym, name)
        noteCall(calleeExpr, .enumCase(sym, index: e.cases.firstIndex { $0.name == name } ?? 0),
                 parameters: args.indices.map { .written($0) }, signature: target)
        if args.count != found.payloads.count {
            diagnostics.error(.typeMismatch, "`.\(name)` takes \(found.payloads.count) value(s), found \(args.count)", at: span)
        }
        for (index, arg) in args.enumerated() {
            guard index < found.payloads.count else { _ = checkExpr(arg.expr, expected: nil); continue }
            let payload = found.payloads[index]
            if arg.label != payload.label {
                diagnostics.error(.typeMismatch, "argument label mismatch in `.\(name)`", at: arg.span)
            }
            let type = rules.substitute(payload.type, with: subst)
            checkAssignable(from: checkExpr(arg.expr, expected: type), to: type, at: arg.span)
        }
        return target
    }

    func checkCall(calleeExpr: ExprID, args: [CallArg], expected: TypeID?, at span: SourceSpan) -> TypeID {
        if let built = checkImplicitCase(calleeExpr, args, expected: expected, at: span) { return built }
        if isInReflectiveDefault, args.count == 1, case .member(let base, "make") = currentAST.arena[calleeExpr].kind,
           isSelfName(base) {
            makeClosure = args[0].expr
            // The check for each type of field has one field to go by, and this has two.
            if walkDepth > 0, reflectedField == nil {
                diagnostics.error(
                    .unimplemented,
                    "this compiler does not yet handle `Self.make` inside a walk of the fields: call it before the walk, or in a function of its own (§10)",
                    at: span)
            }
        }
        let result = checkPlainCall(calleeExpr: calleeExpr, args: args, expected: expected, at: span)
        // `a?.f()` and `a?.f[T]()` are `nil` when `a` is. A result that is an
        // Optional already is not wrapped again, as a field is not (§9).
        var named = calleeExpr
        if case .bracketApply(let inner, _) = currentAST.arena[named].kind { named = inner }
        guard case .optionalMember = currentAST.arena[named].kind, result != types.errorType else { return result }
        tables.chainedResults[currentFile, default: [:]][calleeExpr] = result
        if case .optional = types[result] { return result }
        return types.optional(result)
    }

    /// `Ptr.fromAddress(a)` without a type in brackets takes the element type the context gives.
    private func adoptPointee(_ calleeExpr: ExprID, expected: TypeID?) -> TypeID? {
        guard case .ptrFromAddress(let ptrSym, _) = pendingBuiltinCalls[calleeExpr],
              case .member(let base, _) = currentAST.arena[calleeExpr].kind, case .ident = currentAST.arena[base].kind,
              var wanted = expected else { return nil }
        if case .optional(let inner) = types[wanted] { wanted = inner }
        guard case .nominal(let sym, let args) = types[wanted], sym == ptrSym, case .type(let element)? = args.first else { return nil }
        let adopted = types.function(params: [FnParamType(mode: .read, type: types.uintType)], returnType: wanted)
        pendingBuiltinCalls[calleeExpr] = .ptrFromAddress(ptrSym: ptrSym, elemType: element)
        exprTypes[currentFile, default: [:]][calleeExpr] = adopted
        return adopted
    }

    private func checkPlainCall(calleeExpr: ExprID, args: [CallArg], expected: TypeID?, at span: SourceSpan) -> TypeID {
        callTargets.insert(calleeExpr)
        if case .bracketApply(let inner, _) = currentAST.arena[calleeExpr].kind { callTargets.insert(inner) }
        switch currentAST.arena[calleeExpr].kind {
        case .ident, .member: typeNames.insert(calleeExpr)
        default: break
        }
        var calleeTy = checkExpr(calleeExpr, expected: nil)
        if calleeTy == types.errorType {
            for a in args { _ = checkExpr(a.expr, expected: nil) }
            return types.errorType
        }
        if let adopted = adoptPointee(calleeExpr, expected: expected) { calleeTy = adopted }

        if calleeFuncSymbol[calleeExpr] == symbols.assertSym && !isInComptimeContext {
            diagnostics.error(.comptimeAssert, "`assert` is a compile-time operation: write it in a `comptime` block (§10)", at: span)
        }

        if calleeFuncSymbol[calleeExpr] == symbols.embedBytesSym {
            for a in args { _ = checkExpr(a.expr, expected: types.strConstType) }
            guard let size = embeddedSize(args) else { return types.errorType }
            return types.array(element: types.uint8Type, count: .int(Int64(size)))
        }

        // Special built-in calls
        if let special = pendingBuiltinCalls[calleeExpr] {
            if case .none = special {} else if let callee = builtinCallee(calleeExpr) {
                noteCall(calleeExpr, callee, parameters: args.indices.map { .written($0) }, signature: calleeTy)
            }
            switch special {
            case .numericConvert(let targetTy):
                if targetTy == nil {
                    diagnostics.error(.typeMismatch, "a conversion names its target, as in `x.to[UInt8]()` (§4.2)", at: span)
                    return types.errorType
                }
                // `toChecked` yields `T?`.
                if case .function(_, _, _, _, _, _, _, let result) = types[calleeTy] { return result }
                return targetTy ?? types.errorType
            case .typeOf:
                return types.intern(.nominal(symbols.typeSym, []))
            case .shuffle:
                diagnostics.error(.typeMismatch, "`shuffle` names its lanes, as in `shuffle[[1, 0]]()` (§11)", at: span)
                return types.errorType
            case .asFunction:
                diagnostics.error(.typeMismatch, "`asFunction` names the function type, as in `asFunction[F]()`", at: span)
                return types.errorType
            case .loadAs:
                // Reached only without the type it loads.
                diagnostics.error(.typeMismatch, "`loadAs` names its type, as in `loadAs[UInt32](at:)`", at: span)
                return types.errorType
            case .ptrFromAddress(let ptrSym, let elemTy):
                if let arg = args.first {
                    let aTy = checkExpr(arg.expr, expected: types.uintType)
                    checkAssignable(from: aTy, to: types.uintType, at: arg.span)
                }
                return types.intern(.nominal(ptrSym, [.type(elemTy)]))
            case .rawMemoryOp(let opParams, let retTy, let opName):
                // A method is gated where it is named; `cast[U]` only here.
                if case .bracketApply = currentAST.arena[calleeExpr].kind {
                    requireBuiltinCapability(["RawMemory"], operation: opName, at: span)
                }
                var opParams = opParams
                var retTy = retTy
                // Without a type argument the element comes from the pointer.
                if case .nominal(let view, let viewArgs) = types[retTy],
                   view == symbols.spanSym || view == symbols.mutSpanSym,
                   case .type(let declared) = viewArgs.first, declared == types.errorType,
                   let first = args.first
                {
                    let got = checkExpr(first.expr, expected: nil)
                    if case .nominal(let ptr, let ptrArgs) = types[got],
                       ptr == symbols.mutPtrSym || (ptr == symbols.ptrSym && view == symbols.spanSym),
                       case .type(let element) = ptrArgs.first
                    {
                        retTy = types.intern(.nominal(view, [.type(element)]))
                        opParams[0] = FnParamType(mode: .read, type: got)
                        pendingBuiltinCalls[calleeExpr] = .rawMemoryOp(params: opParams, returnType: retTy, opName: opName)
                    }
                }
                for (i, arg) in args.enumerated() {
                    let exp = i < opParams.count ? opParams[i].type : nil
                    // A `Span` may be minted from a `MutPtr` as well (§12.1).
                    let got = checkExpr(arg.expr, expected: exp)
                    if i == 0, case .nominal(let ptr, let ptrArgs) = types[got], ptr == symbols.mutPtrSym,
                       let exp, case .nominal(let wanted, let wantedArgs) = types[exp], wanted == symbols.ptrSym, ptrArgs == wantedArgs
                    {
                        continue
                    }
                    if let exp { checkAssignable(from: got, to: exp, at: arg.span) }
                }
                // Safe code reads and writes its elements, so they are not views (§12.1).
                if case .nominal(let view, let viewArgs) = types[retTy], view == symbols.spanSym || view == symbols.mutSpanSym,
                   case .type(let element) = viewArgs.first, element != types.errorType {
                    checkPointerElement(element, operation: opName, at: span)
                }
                return retTy
            case .ptrCast:
                diagnostics.error(.typeMismatch, "`cast` needs a type argument: `p.cast[U]()`", at: span)
                return types.errorType
            case .viewOf(let isMutable):
                return checkViewOf(isMutable: isMutable, args: args, expected: expected, at: span)
            case .atomicOp(let name, let params, let returnType):
                checkAtomicOp(name: name, params: params, args: args, at: span)
                return returnType
            case .volatileLoad:
                requireBuiltinCapability(["Mmio"], operation: "`volatileLoad`", at: span)
                if let arg = args.first {
                    let ptrTy = checkExpr(arg.expr, expected: nil)
                    if case .nominal(let sym, let targs) = types[ptrTy],
                       (sym == symbols.ptrSym || sym == symbols.mutPtrSym),
                       case .type(let elem) = targs.first {
                        if let written = writtenElements[calleeExpr] { checkAssignable(from: elem, to: written, at: arg.span) }
                        if !isVolatileWidth(elem) {
                            diagnostics.error(.typeMismatch, "`volatileLoad` cannot load `\(types.format(elem, symbols: symbols))`: an integer or float (§12.2)", at: span)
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
                    if case .nominal(let sym, _) = types[ptrTy], sym != symbols.mutPtrSym {
                        diagnostics.error(.typeMismatch, "`volatileStore` writes through a `MutPtr`, not `\(types.format(ptrTy, symbols: symbols))` (§12.2)", at: args[0].span)
                    } else if case .primitive = types[ptrTy] {
                        diagnostics.error(.typeMismatch, "`volatileStore` writes through a `MutPtr`, not `\(types.format(ptrTy, symbols: symbols))` (§12.2)", at: args[0].span)
                    }
                    if case .nominal(let sym, let targs) = types[ptrTy],
                       sym == symbols.mutPtrSym,
                       case .type(let elem) = targs.first {
                        if let written = writtenElements[calleeExpr] { checkAssignable(from: elem, to: written, at: args[0].span) }
                        if !isVolatileWidth(elem) {
                            diagnostics.error(.typeMismatch, "`volatileStore` cannot store `\(types.format(elem, symbols: symbols))`: an integer or float (§12.2)", at: span)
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
            let built = checkTypeConstruction(constructedTy, args: args, expected: expected, at: span)
            noteCall(calleeExpr, .construction(built), parameters: args.indices.map { .written($0) }, signature: calleeTy)
            return built
        }

        // Regular function / method / closure call
        var signature = calleeTy
        // `a?.method()` calls the method when there is an `a`.
        if case .optionalMember = currentAST.arena[calleeExpr].kind, case .optional(let inner) = types[calleeTy] {
            signature = inner
        }
        guard case .function(let calleeTraits, _, _, _, var fnParams, let fnCaps, let fnThrowsTy, let retTy) = types[callableSignature(signature)] else {
            if case .module(let mod) = types[calleeTy] {
                let name = symbols.modules[Int(mod.rawValue)].fullName
                diagnostics.error(.typeMismatch, "`\(name)` is a module here and cannot be called: a submodule hides a function of the same name", at: span)
            } else {
                diagnostics.error(.typeMismatch, "cannot call value of type `\(types.format(calleeTy, symbols: symbols))`", at: span)
            }
            return types.errorType
        }
        if calleeTraits.contains(.interrupt) {
            diagnostics.error(.interruptRow, "an `@interrupt fn` cannot be called: only the hardware enters it (§12.3)", at: span)
        }
        if calleeTraits.contains(.linear) { noteMoved(calleeExpr) }

        // Enforce required capabilities in caller's active capability row (§8.1)
        // An `inout` method writes through its receiver.
        if let sym = calleeFuncSymbol[calleeExpr], case .func(let f) = symbols[sym], f.receiverMode == .inout {
            checkInoutReceiver(of: calleeExpr, method: f.name)
            var target = calleeExpr
            if case .bracketApply(let inner, _) = currentAST.arena[target].kind { target = inner }
            if case .member(let receiver, _) = currentAST.arena[target].kind,
               let type = exprTypes[currentFile]?[receiver], case .dynBound = types[type], isReadDynView(receiver) {
                diagnostics.error(.typeMismatch, "an `inout` method is called through `dyn` only on an `inout dyn` parameter (§7.3)", at: span)
            }
        }

        checkViewReceiver(of: calleeExpr)

        // Check arity (accounting for default parameters on known FuncSymbol)
        let funcInfo: FuncSymbol?
        if let sym = calleeFuncSymbol[calleeExpr], case .func(let f) = symbols[sym] {
            funcInfo = f
            if f.ownerType != nil { requireFeatures(of: f, at: span) }
            if f.isForeign {
                requireBuiltinCapability(["Extern"], operation: "calling `@extern` function `\(f.name)`", at: span)
            }
        } else {
            funcInfo = nil
        }
        // A provided `hash` is judged once its hasher is known.
        let hashedParts = hashReceivers.removeValue(forKey: calleeExpr)
        if hashedParts == nil { checkWithout(callee: calleeExpr, type: calleeTy, function: funcInfo, at: span) }

        let minArgs = funcInfo?.params.filter { !$0.hasDefault }.count ?? fnParams.count
        let isVariadic = funcInfo?.isVariadic == true
        let maxArgs = isVariadic ? Int.max : fnParams.count
        if args.count < minArgs || args.count > maxArgs {
            diagnostics.error(
                .typeMismatch,
                "expected \(minArgs == maxArgs ? "\(maxArgs)" : isVariadic ? "at least \(minArgs)" : "\(minArgs)..\(maxArgs)") argument(s), found \(args.count)",
                at: span
            )
        }

        // Call-site generic type & const inference when explicit `[...]` args were not supplied.
        var inferredSubst: [SymbolID: TypeArg] = [:]
        // `E.case(x)` and `Box.of(x)` also leave the type's own arguments to be inferred.
        let owner = pendingOwner[calleeExpr]
        let ownerParams = owner.map { genericParams(of: $0) } ?? []
        let hasOwnParams = !(funcInfo?.genericParams.isEmpty ?? true) && pendingGenericFunc[calleeExpr] != nil
        let openParams = ownerParams + (hasOwnParams ? funcInfo?.genericParams ?? [] : [])
        let isUninstantiatedGeneric = !openParams.isEmpty
        var typeParams: Set<SymbolID> = []
        var rowVars: Set<SymbolID> = []
        var errorVars: Set<SymbolID> = []
        if isUninstantiatedGeneric {
            for p in openParams {
                switch p.kind {
                case .type, .constant: typeParams.insert(p.symbol)
                case .capabilityRow: rowVars.insert(p.symbol)
                case .errorSet: errorVars.insert(p.symbol)
                }
            }
        }
        // The type the call is expected to have, used where the arguments say nothing.
        var hint: [SymbolID: TypeArg] = [:]
        if isUninstantiatedGeneric, let expected {
            hintFromExpected(pattern: retTy, expected: expected, genericParams: typeParams, into: &hint)
        }
        var rowContributions: [SymbolID: [CapEntry]] = [:]
        var errorContributions: [SymbolID: [TypeID]] = [:]
        var argTypes: [Int: TypeID] = [:]

        // Closure literals are checked last: their rows are inferred against what the
        // other arguments have already fixed (§8.2).
        if let f = funcInfo, f.isBuiltin, f.name == "atomicFence", args.count == 1,
           let order = constantOrdering(args[0].expr, in: currentAST) {
            if order == "relaxed" { diagnostics.error(.invalidOrdering, "`atomicFence` cannot take `.relaxed`", at: span) }
            // Known here, so no instance has anything to check.
            constantOrderings[currentFile, default: []].insert(args[0].expr)
        }
        let slots = funcInfo.map { argumentSlots(labels: args.map(\.label), params: $0.params) } ?? Array(args.indices)
        if let f = funcInfo, args.count >= minArgs {
            let filled = Set(slots)
            for (index, param) in f.params.enumerated() where !param.hasDefault && !filled.contains(index) && !(f.isVariadic && index == f.params.count - 1) {
                diagnostics.error(.typeMismatch, "missing the argument for `\(param.label.map { "\($0):" } ?? param.name)`", at: span)
            }
            let omitted = f.params.indices.filter { f.params[$0].hasDefault && !filled.contains($0) }
            if !omitted.isEmpty, let symbol = calleeFuncSymbol[calleeExpr] {
                noteOmittedDefaults(of: symbol, omitted, written: slots, at: span)
            }
        }
        // A compiler-known operation with no declaration of its own, and a function
        // value, take only the labels named here.
        if funcInfo == nil {
            var callee = calleeExpr
            if case .bracketApply(let inner, _) = currentAST.arena[callee].kind { callee = inner }
            var allowed: Set<String> = []
            if case .member(_, let member) = currentAST.arena[callee].kind {
                if member == "split" { allowed = ["at"] }
                if member == "slice" { allowed = ["from", "to"] }
                if member == "shiftedWrapping" { allowed = ["left", "right"] }
                if member == "offset" { allowed = ["by"] }
                // `E.from(raw:)` of an enum, and `Str.from(utf8:)`.
                if member == "from" {
                    let isText: Bool
                    if case .function(_, _, _, _, _, _, _, let result) = types[calleeTy],
                       case .optional(let inner) = types[result], case .primitive(.str) = types[inner] {
                        isText = true
                    } else {
                        isText = false
                    }
                    allowed = isText ? ["utf8"] : ["raw"]
                    if isText && args.first.map({ $0.label != "utf8" }) == true {
                        diagnostics.error(.typeMismatch, "argument label mismatch: expected `utf8:`", at: args[0].span)
                    }
                }
                if member == "loadAs" { allowed = ["at"] }
                if ["load", "store", "exchange"].contains(member) || member.hasPrefix("fetch") { allowed = ["order"] }
                if member.hasPrefix("compareExchange") { allowed = ["expected", "desired", "success", "failure", "order"] }
            }
            if let labels = caseLabels[callee] {
                for (arg, label) in zip(args, labels) where arg.label != label {
                    diagnostics.error(.typeMismatch, "argument label mismatch: expected \(label.map { "`\($0):`" } ?? "no label")", at: arg.span)
                }
            } else if case .function = types[calleeTy] {
                for arg in args {
                    if let label = arg.label, !allowed.contains(label) {
                        diagnostics.error(.typeMismatch, "argument label mismatch: expected no label, found `\(label):`", at: arg.span)
                    }
                }
            }
        }
        // The bounds of `slice` are both `Int`, so each is told apart by its label.
        if funcInfo == nil, case .member(let receiver, "slice") = currentAST.arena[calleeExpr].kind,
           let receiverTy = exprTypes[currentFile]?[receiver], case .nominal(let view, _) = types[receiverTy],
           view == symbols.spanSym || view == symbols.mutSpanSym, args.map(\.label) != ["from", "to"] {
            diagnostics.error(.typeMismatch, "`slice` is written `slice(from:to:)`", at: span)
        }
        // A numeric literal waits for the other arguments that are not closures.
        func isArray(_ type: TypeID) -> Bool {
            if case .array = types[type] { return true }
            return false
        }
        func takesShiftAmount(_ found: TypeID, as wanted: TypeID) -> Bool {
            if case .array(_, let lanes) = types[wanted] {
                guard case .array(let elem, let count) = types[found] else { return false }
                return count == lanes && types.isInteger(elem)
            }
            return types.isInteger(found) && found != types.intLiteralType
        }
        func rank(_ i: Int) -> Int {
            inferenceRank(args[i].expr)
        }
        // An `inout` argument says exactly what its parameter is, so it is inferred
        // from before what may be converted.
        func isLent(_ i: Int) -> Int { slots[i] < fnParams.count && fnParams[slots[i]].mode == .inout ? 0 : 1 }
        let order = args.indices.sorted { (rank($0), isLent($0), $0) < (rank($1), isLent($1), $1) }
        for i in order {
            let arg = args[i]
            let slot = slots[i]
            // A numeric literal takes the type the context gives before its default.
            if rank(i) == 1 {
                for (v, known) in hint where inferredSubst[v] == nil {
                    if case .type = known { inferredSubst[v] = known }
                }
                let pairs = args.indices.compactMap { slots[$0] < fnParams.count ? (fnParams[slots[$0]].type, args[$0].expr) : nil }
                for v in floatLiteralParameters(pairs, among: typeParams) where inferredSubst[v] == nil {
                    inferredSubst[v] = .type(types.float64Type)
                }
            }
            if let f = funcInfo, slot < f.params.count {
                let expectedLabel = f.params[slot].label
                if expectedLabel != arg.label {
                    let expStr = expectedLabel.map { "`\($0):`" } ?? "no label"
                    let gotStr = arg.label.map { "`\($0):`" } ?? "no label"
                    diagnostics.error(.typeMismatch, "argument label mismatch: expected \(expStr), found \(gotStr)", at: arg.span)
                }
            }
            guard slot < fnParams.count else {
                let extra = checkExpr(arg.expr, expected: nil)
                if isVariadic {
                    checkVariadicArgument(extra, arg)
                } else if args.count <= maxArgs {
                    diagnostics.error(.typeMismatch, "no parameter is left for `\(arg.label ?? "this argument")\(arg.label == nil ? "" : ":")`: arguments are written in the order of the parameters", at: arg.span)
                }
                continue
            }
            let param = fnParams[slot]
            if param.mode == .inout && !arg.isInout {
                diagnostics.error(.typeMismatch, "`inout` parameter requires `&` at call site", at: arg.span)
            } else if param.mode != .inout && arg.isInout {
                diagnostics.error(.typeMismatch, "unexpected `&` for non-`inout` parameter", at: arg.span)
            }
            var paramTy = rules.substitute(param.type, with: inferredSubst)
            // §4.1: the amount of `shiftedWrapping` may be of any integer type.
            // On a vector it is one amount for each lane (§11).
            if case .member(_, "shiftedWrapping") = currentAST.arena[calleeExpr].kind, calleeFuncSymbol[calleeExpr] == nil,
               paramTy == types.intType || isArray(paramTy) && !needsContext(arg.expr) {
                let found = checkExpr(arg.expr, expected: nil)
                if takesShiftAmount(found, as: paramTy) {
                    paramTy = found
                    fnParams[slot] = FnParamType(mode: fnParams[slot].mode, type: found)
                }
            }
            var expectedForArg: TypeID? = (isUninstantiatedGeneric && typeContainsAnySymbol(paramTy, in: typeParams)) ? nil : paramTy
            // The result's expected type reaches nested calls (§7.2).
            if expectedForArg == nil, needsContext(arg.expr) || isCall(arg.expr) {
                let known = rules.substitute(paramTy, with: hint)
                if !typeContainsAnySymbol(known, in: typeParams) { expectedForArg = known }
            }
            // A parameter bounded by a function type: a closure is checked against the bound.
            var signatureTy = param.type
            if let bound = functionBound(of: param.type) {
                signatureTy = bound
                if isClosureLiteral(arg.expr) { expectedForArg = rules.substitute(bound, with: inferredSubst) }
            }

            var openRowVar: SymbolID? = nil
            var openErrorVar: SymbolID? = nil
            var namedRow: [CapEntry] = []
            var namedErrors: [TypeID] = []
            if case .function(_, _, _, _, _, let row, let thrown, _) = types[signatureTy] {
                let rowsHere = row.compactMap { entry -> SymbolID? in
                    if case .typeParam(let sym) = types[entry.cap], rowVars.contains(sym) { return sym }
                    return nil
                }
                let errorsHere = types.errorMembers(thrown).compactMap { member -> SymbolID? in
                    if case .typeParam(let sym) = types[member], errorVars.contains(sym) { return sym }
                    return nil
                }
                if rowsHere.count > 1 || errorsHere.count > 1 {
                    diagnostics.error(.typeMismatch, "a parameter has two undetermined row or error-set parameters; write the arguments", at: arg.span)
                }
                openRowVar = rowsHere.first
                openErrorVar = errorsHere.first
                namedRow = row.filter { entry in rowsHere.first.map { types.intern(.typeParam($0)) != entry.cap } ?? true }
                namedErrors = types.errorMembers(thrown).filter { member in errorsHere.first.map { types.intern(.typeParam($0)) != member } ?? true }
            }

            var argTy: TypeID
            let isLiteral = isClosureLiteral(arg.expr)
            var openHere: Set<SymbolID> = []
            if isLiteral && isUninstantiatedGeneric {
                // A closure is checked against the parameter's signature even where
                // its result is still to be inferred (§8.2).
                let known = inferredSubst.merging(hint) { fixed, _ in fixed }
                if case .function = types[signatureTy] {
                    expectedForArg = rules.substitute(signatureTy, with: known)
                    openHere = typeParams.union(errorVars).filter { known[$0] == nil }
                }
            }
            var bodyRow: [CapEntry] = []
            var bodyErrors: [TypeID] = []
            if isLiteral {
                let savedRow = inferredRow, savedErrors = inferredErrors
                inferredRow = openRowVar == nil ? nil : []
                inferredErrors = openErrorVar == nil ? nil : []
                let savedOpen = openClosure
                openClosure = arg.expr
                let savedOpenResults = openResultParams
                openResultParams = openHere
                argTy = checkExpr(arg.expr, expected: expectedForArg)
                openResultParams = savedOpenResults
                openClosure = savedOpen
                bodyRow = inferredRow ?? []
                bodyErrors = inferredErrors ?? []
                inferredRow = savedRow
                inferredErrors = savedErrors
            } else {
                let known = hintForLiteral(arg.expr, hint)
                let open = typeParams.union(rowVars).union(errorVars).filter { inferredSubst[$0] == nil && known[$0] == nil }
                argTy = checkExpr(
                    arg.expr, expected: expectedForArg, partly: (type: rules.substitute(paramTy, with: known), unknown: open))
                if case .function(_, _, _, _, _, let row, let thrown, _) = types[callableSignature(argTy)] {
                    bodyRow = row
                    bodyErrors = types.errorMembers(thrown)
                }
            }
            if let openRowVar {
                rowContributions[openRowVar, default: []] += bodyRow.filter { need in
                    !namedRow.contains { $0.cap == need.cap && ($0.isInout || !need.isInout) }
                }
            }
            if let openErrorVar {
                errorContributions[openErrorVar, default: []] += bodyErrors.filter { !namedErrors.contains($0) }
            }
            if param.mode == .inout {
                checkMutableLValue(arg.expr, at: arg.span)
            }
            if param.mode == .sink { noteMoved(arg.expr) }
            if isUninstantiatedGeneric {
                unifyGeneric(
                    pattern: paramTy,
                    concrete: types.defaultLiteralType(argTy),
                    genericParams: typeParams.union(errorVars),
                    subst: &inferredSubst
                )
                // A function type, or a parameter bounded by one, takes the signature.
                if case .function = types[signatureTy] {
                    unifyGeneric(
                        pattern: signatureTy,
                        concrete: callableSignature(argTy),
                        genericParams: typeParams,
                        subst: &inferredSubst
                    )
                }
            }
            argTypes[i] = argTy
            if param.mode == .inout, case .dynBound = types[paramTy], case .dynBound = types[argTy], isReadDynView(arg.expr) {
                diagnostics.error(.typeMismatch, "this `dyn` is a read view: only an `inout dyn` parameter is passed on as one (§7.3)", at: arg.span)
            }
        }

        for (v, arg) in hint where inferredSubst[v] == nil { inferredSubst[v] = arg }
        // Until a type adopts a reflective default, the type of a field it reads or
        // makes is open, and so is what follows from it. Each copy is checked with its own (§10).
        if isInReflectiveDefault, reflectedField == nil, expected == types.errorType || argTypes.values.contains(types.errorType) {
            for v in typeParams where inferredSubst[v] == nil { inferredSubst[v] = .type(types.errorType) }
        }
        for v in rowVars { inferredSubst[v] = .row(CapEntry.row(rowContributions[v] ?? [])) }
        for v in errorVars {
            // What closures throw, with what the other arguments fixed.
            var members = errorContributions[v] ?? []
            if case .errors(let already) = inferredSubst[v] { members += already }
            inferredSubst[v] = .errors(types.errorMembers(types.errorSet(members)))
        }

        // A literal was checked against a type that still had parameters in it.
        for (i, argTy) in argTypes where isClosureLiteral(args[i].expr) {
            let settled = rules.substitute(argTy, with: inferredSubst)
            argTypes[i] = settled
            exprTypes[currentFile]?[args[i].expr] = settled
            tables.conversions[currentFile]?[args[i].expr] = nil
            for (v, filled) in inferredSubst where filled == .type(argTy) { inferredSubst[v] = .type(settled) }
        }
        for (i, inferredFrom) in argTypes.sorted(by: { $0.key < $1.key }) {
            let finalParamTy = rules.substitute(fnParams[slots[i]].type, with: inferredSubst)
            let argTy = settleLiteral(args[i].expr, inferredFrom, as: finalParamTy)
            if fnParams[slots[i]].mode == .inout, !isLendable(argTy, asInout: finalParamTy) {
                diagnostics.error(.typeMismatch, "an `inout` argument has exactly the parameter's type: `\(types.format(argTy, symbols: symbols))` cannot be lent as `\(types.format(finalParamTy, symbols: symbols))`, which could be written back (§5.1)", at: args[i].span)
                continue
            }
            checkAssignable(from: argTy, to: finalParamTy, at: args[i].span)
            requireWellFormedRows(finalParamTy, at: args[i].span)
            noteConversion(args[i].expr, from: argTy, to: finalParamTy)
        }

        let calleeRow = rules.substituteRow(fnCaps, with: inferredSubst)
        for (v, p) in openParams.map({ ($0.symbol, $0) }) where rowVars.contains(v) {
            if case .row(let row) = inferredSubst[v] { checkRowArgument(row, of: p, at: span) }
        }
        requireRow(calleeRow, at: span)
        noteSuspension(calleeRow, at: span)
        requireBorrowableArguments(calleeExpr, args)
        requireExclusiveCapabilities(args, row: calleeRow)
        if let hashedParts {
            let hasher = args.indices.first.flatMap { argTypes[$0] } ?? types.errorType
            calleeTy = judgeProvidedHash(calleeExpr, parts: hashedParts, hasher: hasher, type: calleeTy)
            checkWithout(callee: calleeExpr, type: calleeTy, function: funcInfo, at: span)
        }
        requireNoFloatCallee(calleeExpr, type: calleeTy, at: span)
        noteFlow(calleeExpr, calleeTy, args, at: span)

        // A call of a `throws(E)` function yields `Result[T, E]` (§9).
        let calleeThrows = fnThrowsTy.flatMap { types.errorSet([rules.substitute($0, with: inferredSubst)]) }

        // Enforce `comptime func` call rules (§10):
        // - Inside `comptime` context, only `comptime func`s (or built-ins) may be called.
        // - Outside `comptime` context, a `comptime func` whose signature involves `Type`/`Field`/`Case` cannot be called.
        if let f = funcInfo, !f.isBuiltin {
            // A reflective default is written as a `comptime func` but runs when
            // the program does, and may call what is not `comptime`.
            // A protocol's requirement is judged by what runs: the type it is
            // evaluated with may provide it or write it `comptime` (§10).
            let isRequirement = f.ownerType.map {
                if case .protocol = symbols[$0] { return true }
                return false
            } ?? false
            if isInComptimeContext && !f.isComptime && !isInReflectiveDefault && !isRequirement {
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
        if isUninstantiatedGeneric {
            let name = funcInfo?.name ?? owner.map { symbols.name(of: $0) } ?? ""
            for param in openParams where isEmptyOfNothing(inferredSubst[param.symbol]) && !diagnostics.hasErrors {
                diagnostics.error(.typeMismatch, "nothing says what `nil` is empty of here, so `\(param.name)` is not determined (§9)", at: span)
            }
            for param in openParams where inferredSubst[param.symbol] == nil && !diagnostics.hasErrors {
                switch param.kind {
                case .type, .constant:
                    let written = ownerParams.contains { $0.symbol == param.symbol } ? owner.map { symbols.name(of: $0) } ?? name : name
                    diagnostics.error(.typeMismatch, "nothing determines `\(param.name)`: write it, as `\(written)[...]` (§7.2)", at: span)
                case .capabilityRow, .errorSet:
                    break
                }
            }
            if let owner, ownerParams.allSatisfy({ inferredSubst[$0.symbol] != nil }) {
                verifyGenericBounds(params: ownerParams, subst: inferredSubst, at: span)
                checkTypePredicates(of: owner, subst: inferredSubst, at: span)
                if let fnSym = calleeFuncSymbol[calleeExpr], case .func(let f) = symbols[fnSym] {
                    requireExtensionBounds(f, inferredSubst, name: f.name, at: span, method: fnSym)
                }
                exprTypes[currentFile]?[calleeExpr] = rules.substitute(calleeTy, with: inferredSubst)
            }
            let ownerArgs = owner == nil ? pendingGenericFunc[calleeExpr]?.1 ?? [] : ownerParams.compactMap { inferredSubst[$0.symbol] }
            let own = hasOwnParams ? funcInfo : nil
            if let own {
                verifyGenericBounds(params: own.genericParams, subst: inferredSubst, at: span)
                var allParams: [GenericParamInfo] = []
                var fullSubst = inferredSubst
                if let ownerSym = own.ownerType {
                    let oParams = genericParams(of: ownerSym)
                    allParams += oParams
                    if owner == nil {
                        fullSubst.merge(rules.buildSubstitution(params: oParams, args: ownerArgs)) { existing, _ in existing }
                    }
                }
                allParams += own.genericParams
                checkPredicates(own.wherePredicates, in: own.declFileID, params: allParams, subst: fullSubst, at: span)
            }
            if let f = funcInfo, let fnSym = calleeFuncSymbol[calleeExpr] {
                if hasOwnParams { checkThreadLocalAccess(fnSym, inferredSubst, at: span) }
                let resolvedArgs = (own?.genericParams ?? []).compactMap { inferredSubst[$0.symbol] }
                if resolvedArgs.count == (own?.genericParams.count ?? 0) && ownerArgs.count >= ownerParams.count
                    && isConcreteTypeArgs(resolvedArgs) && isConcreteTypeArgs(ownerArgs) && !f.isBuiltin {
                    genericInstantiations.append(GenericInstantiation(
                        symbol: fnSym,
                        typeArgs: resolvedArgs,
                        ownerArgs: ownerArgs,
                        span: span
                    ))
                }
            }
        }

        let substitution = noteGenericCall(calleeExpr, inferredSubst, at: span)
        noteFunctionCall(calleeExpr, signature, args: args, slots: slots, function: funcInfo, substitution: substitution)
        if let f = funcInfo, let callee = calleeFuncSymbol[calleeExpr] {
            for (index, arg) in args.enumerated() where index < slots.count && slots[index] < f.params.count {
                guard holdsSome(f.params[slots[index]].type),
                      let argument = exprTypes[currentFile]?[arg.expr] else { continue }
                opaqueArguments.append(OpaqueArgument(callee: callee, argument: argument, span: arg.span))
            }
        }
        noteMethodOfGenericType(calleeExpr, at: span)

        // §7.3: what a `some` result hides may depend on the types given to the
        // `some` parameters, so a result at other ones is another type.
        let given = argTypes.filter { holdsSome(fnParams[slots[$0.key]].type) }.sorted { $0.key < $1.key }
            .map { TypeArg.type(types.defaultLiteralType($0.value)) }
        let result = given.isEmpty ? retTy : keyed(retTy, by: given)
        let value = rules.substitute(result, with: inferredSubst)
        guard let calleeThrows else { return value }
        return types.intern(.nominal(symbols.resultSym, [.type(value), .type(calleeThrows)]))
    }

    /// `type` with `given` added to what each `some` result in it is a result at.
    private func keyed(_ type: TypeID, by given: [TypeArg]) -> TypeID {
        func inner(_ part: TypeID) -> TypeID { keyed(part, by: given) }
        switch types[type] {
        case .someBound(let bounds, let origin?) where origin.parameter == nil:
            var at = OpaqueOrigin(function: origin.function, arguments: origin.arguments + given)
            at.slot = origin.slot
            return types.intern(.someBound(bounds, of: at))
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

    // MARK: - Inferring type arguments (§7.2)

    func genericParams(of type: SymbolID) -> [GenericParamInfo] {
        switch symbols[type] {
        case .struct(let s): return s.genericParams
        case .enum(let e): return e.genericParams
        default: return []
        }
    }

    /// A parameter as the argument that stands for itself.
    func parameterArgument(_ param: GenericParamInfo) -> TypeArg {
        switch param.kind {
        case .type: return .type(types.intern(.typeParam(param.symbol)))
        case .constant: return .const(.param(param.symbol))
        case .capabilityRow: return .row([CapEntry(cap: types.intern(.typeParam(param.symbol)), isInout: false)])
        case .errorSet: return .errors([types.intern(.typeParam(param.symbol))])
        }
    }

    func checkTypePredicates(of type: SymbolID, subst: [SymbolID: TypeArg], at span: SourceSpan) {
        switch symbols[type] {
        case .struct(let s): checkPredicates(s.wherePredicates, in: s.declFileID, params: s.genericParams, subst: subst, at: span)
        case .enum(let e): checkPredicates(e.wherePredicates, in: e.declFileID, params: e.genericParams, subst: subst, at: span)
        default: break
        }
    }

    /// What the type expected of a result says of the parameters in `pattern`.
    func hintFromExpected(pattern: TypeID, expected: TypeID, genericParams: Set<SymbolID>, into hint: inout [SymbolID: TypeArg]) {
        var wanted = expected
        if case .optional(let inner) = types[expected], case .nominal = types[pattern] { wanted = inner }
        unifyGeneric(pattern: pattern, concrete: wanted, genericParams: genericParams, subst: &hint)
    }

    /// An expression that has no type of its own.
    func needsContext(_ expr: ExprID) -> Bool {
        switch currentAST.arena[expr].kind {
        case .implicitMember, .nilLiteral: return true
        // `Opt.empty` of a generic enum has nothing of its own to say what it is of.
        case .member(let base, let name):
            guard case .ident(let owner) = currentAST.arena[base].kind, lookupLocal(owner) == nil,
                  let sym = symbols[currentModule].members[owner], case .enum(let e) = symbols[sym],
                  !e.genericParams.isEmpty else { return false }
            return e.cases.contains { $0.name == name && $0.payloads.isEmpty }
        case .arrayLiteral(let elements): return elements.isEmpty
        case .call(let callee, _): if case .implicitMember = currentAST.arena[callee].kind { return true } else { return false }
        default: return false
        }
    }

    private func inferFieldRow(_ pattern: TypeID, from concrete: TypeID, unknown: Set<SymbolID>, into subst: inout [SymbolID: TypeArg]) {
        guard case .function(_, _, _, _, _, let wanted, _, _) = types[pattern],
              case .function(_, _, _, _, _, let given, _, _) = types[concrete] else { return }
        for entry in wanted {
            guard case .typeParam(let param) = types[entry.cap], unknown.contains(param), subst[param] == nil else { continue }
            subst[param] = .row(given.filter { one in !wanted.contains { $0.cap == one.cap } })
        }
    }

    /// Closure literals are inferred from last; a numeric literal waits for the
    /// other arguments, and so does what needs a type to be read.
    private func isCall(_ expr: ExprID) -> Bool {
        if case .call = currentAST.arena[expr].kind { return true }
        return false
    }

    /// Where only literals are left for `T`, it is `Float64` if one of them is a
    /// float literal, in any order (§7.2).
    private func floatLiteralParameters(_ arguments: [(TypeID, ExprID)], among open: Set<SymbolID>) -> [SymbolID] {
        arguments.compactMap { wanted, expr in
            guard case .typeParam(let param) = types[wanted], open.contains(param) else { return nil }
            var inner = expr
            if case .unary(.negate, let operand) = currentAST.arena[expr].kind { inner = operand }
            if case .floatLiteral = currentAST.arena[inner].kind { return param }
            return nil
        }
    }

    /// What the type expected of a result says of the elements of a literal. The
    /// arguments come first (§7.2), so it is only for numeric literals and `nil`,
    /// which have no type of their own, and a number does not become an Optional
    /// for its sake.
    private func hintForLiteral(_ expr: ExprID, _ hint: [SymbolID: TypeArg]) -> [SymbolID: TypeArg] {
        var hasNil = false
        func isOpen(_ expr: ExprID) -> Bool {
            switch currentAST.arena[expr].kind {
            case .intLiteral, .floatLiteral: return true
            case .nilLiteral: hasNil = true; return true
            case .unary(.negate, let operand): return isOpen(operand)
            case .arrayLiteral(let elements), .tuple(let elements): return elements.allSatisfy(isOpen)
            case .arrayRepeat(let value, _): return isOpen(value)
            default: return false
            }
        }
        guard isOpen(expr) else { return [:] }
        return hint.filter {
            guard case .type(let type) = $0.value else { return false }
            if case .optional = types[type] { return hasNil }
            return types.isInteger(type) || types.isFloat(type)
        }
    }

    func inferenceRank(_ expr: ExprID) -> Int {
        var inner = expr
        if case .unary(.negate, let operand) = currentAST.arena[expr].kind { inner = operand }
        switch currentAST.arena[inner].kind {
        case .intLiteral, .floatLiteral: return 1
        default: return isClosureLiteral(expr) ? 2 : needsContext(expr) ? 1 : 0
        }
    }

    func isConcreteTypeArgs(_ args: [TypeArg]) -> Bool {
        for arg in args {
            switch arg {
            case .type(let t):
                if typeContainsAnyUnresolvedParam(t) { return false }
            case .const(let c):
                if c.isSymbolic { return false }
            case .row(let r):
                if r.contains(where: { typeContainsAnyUnresolvedParam($0.cap) }) { return false }
            case .errors(let es):
                if es.contains(where: { typeContainsAnyUnresolvedParam($0) }) { return false }
            case .pin:
                break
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
            if count.isSymbolic { return true }
            return typeContainsAnyUnresolvedParam(elem)
        case .optional(let inner):
            return typeContainsAnyUnresolvedParam(inner)
        case .tuple(let elems):
            return elems.contains { typeContainsAnyUnresolvedParam($0) }
        case .errorSet(let members):
            return members.contains { typeContainsAnyUnresolvedParam($0) }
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
            if sym == symbols.atomicSym {
                return checkAtomicConstruction(typeArgs: typeArgs, args: args, expected: expected, at: span)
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
            // Arguments not written are inferred from the values, and then from `expected` (§7.2).
            let isOpen = typeArgs.isEmpty && !s.genericParams.isEmpty
            let open: Set<SymbolID> = isOpen ? Set(s.genericParams.map(\.symbol)) : []
            var inferred = isOpen ? [:] : rules.buildSubstitution(params: s.genericParams, args: typeArgs)
            var hint: [SymbolID: TypeArg] = [:]
            if isOpen, let expected {
                let pattern = types.intern(.nominal(sym, s.genericParams.map { parameterArgument($0) }))
                hintFromExpected(pattern: pattern, expected: expected, genericParams: open, into: &hint)
            }
            var providedFields: Set<String> = []
            var lastIndex = -1
            var values: [(arg: CallArg, field: FieldInfo)] = []
            for (idx, arg) in args.enumerated() {
                let field: FieldInfo?
                if let lbl = arg.label {
                    field = s.fields.first { $0.name == lbl }
                } else {
                    field = idx < s.fields.count ? s.fields[idx] : nil
                }
                if let field {
                    let position = s.fields.firstIndex { $0.name == field.name } ?? 0
                    if position < lastIndex && !providedFields.contains(field.name) {
                        diagnostics.error(.typeMismatch, "`\(field.name):` is out of order: arguments are written in the order of the fields (§7.1)", at: arg.span)
                    }
                    lastIndex = max(lastIndex, position)
                    if !providedFields.insert(field.name).inserted {
                        diagnostics.error(.typeMismatch, "duplicate argument for field `\(field.name)` of `\(s.name)`", at: arg.span)
                    }
                    values.append((arg, field))
                } else {
                    _ = checkExpr(arg.expr, expected: nil)
                    if let lbl = arg.label {
                        diagnostics.error(.noMember, "struct `\(s.name)` has no field `\(lbl)`", at: arg.span)
                    } else {
                        diagnostics.error(.typeMismatch, "too many arguments for `\(s.name)` initializer", at: arg.span)
                    }
                }
            }
            if isOpen { values = values.enumerated().sorted { (inferenceRank($0.element.arg.expr), $0.offset) < (inferenceRank($1.element.arg.expr), $1.offset) }.map(\.element) }
            var checked: [(arg: CallArg, field: FieldInfo, type: TypeID)] = []
            for (arg, field) in values {
                if inferenceRank(arg.expr) == 1 {
                    for (v, known) in hint where inferred[v] == nil { inferred[v] = known }
                    for v in floatLiteralParameters(values.map { ($0.field.type, $0.arg.expr) }, among: open) where inferred[v] == nil {
                        inferred[v] = .type(types.float64Type)
                    }
                }
                let fieldTy = rules.substitute(field.type, with: inferred)
                let unknown = open.filter { inferred[$0] == nil }
                var wanted: TypeID? = typeContainsAnySymbol(fieldTy, in: unknown) ? nil : fieldTy
                // A field of a function-bounded type parameter fixes it to the argument's type.
                var bound: TypeID?
                if case .typeParam(let param) = types[field.type], isOpen, open.contains(param),
                   let found = functionBound(of: field.type) {
                    bound = found
                    wanted = isClosureLiteral(arg.expr) ? rules.substitute(found, with: inferred) : nil
                } else if wanted == nil, needsContext(arg.expr) || isCall(arg.expr) || isClosureLiteral(arg.expr) {
                    // Inside a generic type the hint for its parameter is the
                    // parameter itself, so it is the hints that are looked for.
                    if !typeContainsAnySymbol(fieldTy, in: unknown.filter { hint[$0] == nil }) {
                        wanted = rules.substitute(fieldTy, with: hint)
                    }
                }
                let known = hintForLiteral(arg.expr, hint)
                let partly = bound == nil ? (type: rules.substitute(fieldTy, with: known), unknown: unknown.filter { known[$0] == nil }) : nil
                let argTy = checkExpr(arg.expr, expected: wanted, partly: partly)
                if let bound { checkAssignable(from: argTy, to: rules.substitute(bound, with: inferred), at: arg.span) }
                if isOpen {
                    unifyGeneric(pattern: fieldTy, concrete: types.defaultLiteralType(argTy), genericParams: unknown, subst: &inferred)
                    // A field's row parameter is what the function given needs beyond the rest (§8.2).
                    inferFieldRow(fieldTy, from: argTy, unknown: unknown, into: &inferred)
                }
                checked.append((arg, field, argTy))
            }
            for (v, known) in hint where inferred[v] == nil { inferred[v] = known }
            for (arg, field, inferredFrom) in checked {
                let wanted = rules.substitute(field.type, with: inferred)
                let argTy = settleLiteral(arg.expr, inferredFrom, as: wanted)
                checkAssignable(from: argTy, to: wanted, at: arg.span)
                // It was not noted while the field's type had parameters in it.
                noteConversion(arg.expr, from: argTy, to: wanted)
                checkBitsStore(arg.expr, into: field)
            }
            let missing = s.fields.map(\.name).filter { !providedFields.contains($0) }
            if s.isUnion {
                if args.count != 1 {
                    diagnostics.error(.typeMismatch, "the initializer of the union `\(s.name)` names exactly one field (§6.3)", at: span)
                }
            } else if !missing.isEmpty {
                diagnostics.error(
                    .typeMismatch,
                    "missing field(s) in `\(s.name)` initializer: \(missing.joined(separator: ", "))",
                    at: span
                )
            }
            guard isOpen else { return types.intern(.nominal(sym, typeArgs)) }
            for param in s.genericParams where isEmptyOfNothing(inferred[param.symbol]) && !diagnostics.hasErrors {
                diagnostics.error(.typeMismatch, "nothing says what `nil` is empty of here, so `\(param.name)` is not determined (§9)", at: span)
                return types.errorType
            }
            for param in s.genericParams where inferred[param.symbol] == nil {
                if !diagnostics.hasErrors {
                    diagnostics.error(.typeMismatch, "nothing determines `\(param.name)`: write it, as `\(s.name)[...]` (§7.2)", at: span)
                }
                return types.errorType
            }
            verifyGenericBounds(params: s.genericParams, subst: inferred, at: span)
            checkTypePredicates(of: sym, subst: inferred, at: span)
            return types.intern(.nominal(sym, s.genericParams.compactMap { inferred[$0.symbol] }))

        default:
            diagnostics.error(.typeMismatch, "type `\(types.format(constructedTy, symbols: symbols))` cannot be constructed by call", at: span)
            return types.errorType
        }
    }

    /// `Span.of(place)` / `MutSpan.of(&place)`: a one-element view of a place (SPEC §5.3).
    private func checkViewOf(isMutable: Bool, args: [CallArg], expected: TypeID?, at span: SourceSpan) -> TypeID {
        let viewSym = isMutable ? symbols.mutSpanSym : symbols.spanSym
        let name = isMutable ? "MutSpan.of" : "Span.of"
        guard args.count == 1, args[0].label == nil else {
            diagnostics.error(.typeMismatch, "`\(name)` takes one place", at: span)
            for a in args { _ = checkExpr(a.expr, expected: nil) }
            return types.errorType
        }
        var elemExpected: TypeID? = nil
        if let expected, case .nominal(let sym, let targs) = types[expected], sym == viewSym, case .type(let t) = targs.first {
            elemExpected = t
        }
        let elem = types.defaultLiteralType(checkExpr(args[0].expr, expected: elemExpected))
        switch currentAST.arena[args[0].expr].kind {
        case .ident, .selfLower, .member, .bracketApply:
            break
        default:
            diagnostics.error(.typeMismatch, "`\(name)` borrows a place, not a temporary value", at: args[0].span)
        }
        requireBorrowable(args[0].expr)
        if isMutable != args[0].isInout {
            diagnostics.error(.typeMismatch, isMutable ? "`MutSpan.of` borrows its place `inout`: write `&`" : "`Span.of` borrows its place `read`", at: args[0].span)
        } else if isMutable {
            checkMutableLValue(args[0].expr, at: args[0].span)
        }
        return types.intern(.nominal(viewSym, [.type(elem)]))
    }

    private func checkAtomicOp(name: String, params: [AtomicParam], args: [CallArg], at span: SourceSpan) {
        var next = 0
        var orders: [String: String] = [:]
        for arg in args {
            while next < params.count && params[next].label != arg.label && !params[next].required { next += 1 }
            guard next < params.count, params[next].label == arg.label else {
                diagnostics.error(.typeMismatch, "unexpected argument to atomic `\(name)`", at: arg.span)
                _ = checkExpr(arg.expr, expected: nil)
                continue
            }
            let param = params[next]
            let got = checkExpr(arg.expr, expected: param.type)
            checkAssignable(from: got, to: param.type, at: arg.span)
            if let label = param.label, let order = constantOrdering(arg.expr, in: currentAST) {
                orders[label] = order
                constantOrderings[currentFile, default: []].insert(arg.expr)
            }
            next += 1
        }
        if params[min(next, params.count)...].contains(where: \.required) {
            diagnostics.error(.typeMismatch, "missing argument to atomic `\(name)`", at: span)
        }
        checkOrderings(name: name, orders: orders, at: span)
    }

    private func constantOrdering(_ expr: ExprID, in ast: SourceFileAST, _ depth: Int = 0) -> String? {
        switch ast.arena[expr].kind {
        case .implicitMember(let name):
            return name
        case .member(let base, let name):
            if case .ident("MemoryOrder") = ast.arena[base].kind { return name }
            return nil
        case .ident(let name) where depth < 8 && lookupLocal(name) == nil:
            guard let sym = symbols[currentModule].members[name], case .const(let c) = symbols[sym],
                  let declAST = allASTs[c.declFileID] else { return nil }
            for (declID, id) in declSymbols[c.declFileID] ?? [:] where id == sym {
                if case .const(let decl) = declAST.arena[declID].kind {
                    return constantOrdering(decl.value, in: declAST, depth + 1)
                }
            }
            return nil
        default:
            return nil
        }
    }

    /// Constant orderings that the operation does not allow (SPEC §12.2).
    private func checkOrderings(name: String, orders: [String: String], at span: SourceSpan) {
        func invalid(_ message: String) {
            diagnostics.error(.invalidOrdering, message, at: span)
        }
        if name == "load", let o = orders["order"], o == "release" || o == "acqRel" {
            invalid("`load` cannot take `.\(o)`")
        }
        if name == "store", let o = orders["order"], o == "acquire" || o == "acqRel" {
            invalid("`store` cannot take `.\(o)`")
        }
        if let failure = orders["failure"] {
            let strength = ["relaxed": 0, "acquire": 1, "release": 1, "acqRel": 2, "seqCst": 3]
            if failure == "release" || failure == "acqRel" {
                invalid("a failed compare-exchange cannot take `.\(failure)`")
            } else if (strength[failure] ?? 0) > (strength[orders["success"] ?? "seqCst"] ?? 3)
                        || failure == "acquire" && orders["success"] == "release" {
                invalid("the failure ordering is stronger than the success ordering")
            }
        }
    }

    private func checkAtomicConstruction(typeArgs: [TypeArg], args: [CallArg], expected: TypeID?, at span: SourceSpan) -> TypeID {
        var elemExpected: TypeID? = typeArgs.first.flatMap { if case .type(let t) = $0 { return t } else { return nil } }
        if elemExpected == nil, let expected, case .nominal(let sym, let targs) = types[expected],
           sym == symbols.atomicSym, case .type(let t) = targs.first {
            elemExpected = t
        }
        guard args.count == 1 else {
            diagnostics.error(.typeMismatch, "`Atomic` takes one value", at: span)
            return types.errorType
        }
        let got = checkExpr(args[0].expr, expected: elemExpected)
        if let elemExpected { checkAssignable(from: got, to: elemExpected, at: args[0].span) }
        let elem = elemExpected ?? types.defaultLiteralType(got)
        if elem != types.errorType && !isAtomicElement(elem) {
            diagnostics.error(.typeMismatch, "`Atomic` cannot hold `\(types.format(elem, symbols: symbols))` (§12.2)", at: span)
        }
        return types.intern(.nominal(symbols.atomicSym, [.type(elem)]))
    }

    private func isAtomicElement(_ ty: TypeID) -> Bool {
        switch types[ty] {
        case .primitive(let p):
            return p.isInteger && !p.rawValue.hasSuffix("128") || ty == types.boolType
        case .nominal(let sym, _):
            return sym == symbols.ptrSym || sym == symbols.mutPtrSym
        case .optional(let inner):
            if case .nominal(let sym, _) = types[inner] { return sym == symbols.ptrSym || sym == symbols.mutPtrSym }
            return false
        case .array(let elem, let count):
            if case .int(2) = count { return elem == types.uintType }
            return false
        default:
            return false
        }
    }

    /// In a `@without(Cap)` body every call must keep the same promise (§8.5).
    private func checkWithout(callee: ExprID, type: TypeID, function: FuncSymbol?, at span: SourceSpan) {
        if currentWithout.isEmpty { return }
        for cap in currentWithout {
            let name = types.format(cap, symbols: symbols)
            if let called = standardCallees[currentFile]?[callee] {
                if !called.allSatisfy({ $0.map { $0.isBuiltin || $0.without.contains(cap) } ?? false }) {
                    diagnostics.error(.forbiddenCapability, "a `@without(\(name))` function cannot make this call, which runs a method that is not (§8.5)", at: span)
                }
            } else if let f = function {
                if f.isBuiltin { continue }
                if case .nominal(let proto, _) = types[cap], case .protocol(let p) = symbols[proto],
                   p.methods[f.name] != nil, let owner = f.ownerType,
                   owner == proto || rules.conforms(types.intern(.nominal(owner, [])), to: proto, typeParamBounds: typeParamBounds) {
                    diagnostics.error(.forbiddenCapability, "`\(f.name)` is a requirement of `\(name)`, which this function is `@without`", at: span)
                } else if !f.without.contains(cap) {
                    diagnostics.error(.forbiddenCapability, "a `@without(\(name))` function cannot call `\(f.name)`, which is not", at: span)
                }
            } else if isIndirectCallee(callee, type: type) && !types.without(ofType: type).contains(cap) {
                diagnostics.error(.forbiddenCapability, "a `@without(\(name))` function cannot make this indirect call", at: span)
            }
        }
    }

    /// A call of a function value, as opposed to a compiler-known operation.
    private func isIndirectCallee(_ callee: ExprID, type: TypeID) -> Bool {
        if types.closureInfo(type) != nil || functionBound(of: type) != nil { return true }
        switch currentAST.arena[callee].kind {
        case .ident(let name):
            return lookupLocal(name) != nil
        case .member(let base, let name):
            guard let baseTy = exprTypes[currentFile]?[base], case .nominal(let sym, _) = types[baseTy],
                  case .struct(let s) = symbols[sym] else { return false }
            return s.fields.contains { $0.name == name }
        case .bracketApply(let base, _):
            if let baseTy = exprTypes[currentFile]?[base], case .function = types[baseTy] { return false }
            return true
        default:
            return true
        }
    }

    private func isClosureLiteral(_ expr: ExprID) -> Bool {
        if case .closure = currentAST.arena[expr].kind { return true }
        return false
    }

    /// A row given for a row parameter: nothing forbidden (§8.4), and within the
    /// parameter's bound (§8.2).
    /// A `var` holding a `dyn`: the name may be assigned, what is behind it may not (§7.3).
    private func isReadDynView(_ expr: ExprID) -> Bool {
        guard case .ident(let name) = currentAST.arena[expr].kind, let local = lookupLocal(name) else { return false }
        return local.isMutable && readDynBindings.contains(name)
    }

    func checkRowArgument(_ row: [CapEntry], of param: GenericParamInfo, at span: SourceSpan) {
        guard case .capabilityRow(let bounds) = param.kind else { return checkRow(row, against: [], named: "row parameter `\(param.name)`", at: span) }
        checkRow(row, against: bounds, named: "row parameter `\(param.name)`", at: span)
    }

    func checkRow(_ row: [CapEntry], against bounds: [TypeID], named what: String, at span: SourceSpan) {
        for entry in row where isCapabilityForbidden(entry.cap) {
            diagnostics.error(.forbiddenCapability, "the \(what) contains forbidden capability `\(types.format(entry.cap, symbols: symbols))`", at: span)
        }
        guard !bounds.isEmpty else { return }
        for entry in row {
            var admitted = !entry.isInout
            if case .nominal(let sym, _) = types[entry.cap] {
                switch symbols[sym] {
                case .struct, .protocol: break
                default: admitted = false
                }
            } else if isAbstractMember(entry.cap) {
                // The caller's own row parameter or associated row.
            } else {
                admitted = false
            }
            for bound in bounds {
                if case .nominal(let proto, _) = types[bound],
                   !rules.conforms(entry.cap, to: proto, typeParamBounds: typeParamBounds) {
                    admitted = false
                }
            }
            if !admitted {
                diagnostics.error(.rowBound, "`\(entry.isInout ? "inout " : "")\(types.format(entry.cap, symbols: symbols))` does not meet the bound on \(what)", at: span)
            }
        }
    }

    /// What the parameters of the callee, and of the type it is a member of, stand for.
    private func noteGenericCall(_ calleeExpr: ExprID, _ inferred: [SymbolID: TypeArg], at span: SourceSpan) -> [SymbolID: TypeArg] {
        var arguments = inferred
        guard let callee = calleeFuncSymbol[calleeExpr] else { return arguments }
        var target = calleeExpr
        if case .bracketApply(let inner, _) = currentAST.arena[target].kind { target = inner }
        if case .member(let receiver, _) = currentAST.arena[target].kind, var type = exprTypes[currentFile]?[receiver] {
            if case .metatype(let inner) = types[type] { type = inner }
            if case .nominal(let owner, let args) = types[type] {
                let params: [GenericParamInfo]
                switch symbols[owner] {
                case .struct(let s): params = s.genericParams
                case .enum(let e): params = e.genericParams
                default: params = []
                }
                arguments.merge(rules.buildSubstitution(params: params, args: args)) { own, _ in own }
            }
        }
        if !arguments.isEmpty {
            genericCalls.append(GenericCall(callee: callee, arguments: arguments, span: span))
        }
        return arguments
    }

    /// A method with no parameters of its own is still made for each instantiation
    /// of its type, with whatever it asserts (§10).
    private func noteMethodOfGenericType(_ callee: ExprID, at span: SourceSpan) {
        guard case .member(let base, _) = currentAST.arena[callee].kind,
              let symbol = calleeFuncSymbol[callee], case .func(let f) = symbols[symbol],
              f.genericParams.isEmpty, let owner = f.ownerType, var type = exprTypes[currentFile]?[base] else { return }
        if case .metatype(let inner) = types[type] { type = inner }
        guard case .nominal(owner, let args) = types[type], !args.isEmpty, isConcreteTypeArgs(args) else { return }
        genericInstantiations.append(GenericInstantiation(symbol: symbol, typeArgs: [], ownerArgs: args, span: span))
    }

    /// What is passed `&` or viewed is borrowed where it is.
    private func requireBorrowableArguments(_ calleeExpr: ExprID, _ args: [CallArg]) {
        for arg in args where arg.isInout {
            requireBorrowable(arg.expr)
            if let type = exprTypes[currentFile]?[arg.expr] { requireNotReplaced(type, at: currentAST.arena[arg.expr].span) }
        }
        guard case .member(let receiver, let name) = currentAST.arena[calleeExpr].kind else { return }
        if name == "span" || name == "mutSpan" { requireBorrowable(receiver) }
        if name == "of", case .ident(let base) = currentAST.arena[receiver].kind, base == "Span" || base == "MutSpan" {
            for arg in args { requireBorrowable(arg.expr) }
        }
    }

    /// Records a call that suspends, or may. A thread-bound capability is held
    /// across any that does (§12.7).
    private func noteSuspension(_ row: [CapEntry], at span: SourceSpan) {
        if row.contains(where: { isSuspend($0.cap) }) {
            suspendingCalls.insert(span)
            for capability in activeCapabilities.keys where rules.isThreadbound(capability) {
                diagnostics.error(.threadboundSuspend, "the `@threadbound` capability `\(types.format(capability, symbols: symbols))` is held across this suspending call (§12.7)", at: span)
            }
        } else if row.contains(where: { if isAbstractMember($0.cap) { return true }; return false }) {
            maybeSuspendingCalls.insert(span)
        }
    }

    /// An argument inferred from `nil` alone (§9).
    private func isEmptyOfNothing(_ argument: TypeArg?) -> Bool {
        guard case .type(var type) = argument, case .optional = types[type] else { return false }
        while case .optional(let inner) = types[type] { type = inner }
        return type == types.errorType
    }

    private func noteOmittedDefaults(of symbol: SymbolID, _ omitted: [Int], written: [Int], at span: SourceSpan) {
        if let outer = currentDefault {
            if defaultRows[outer.function]?[outer.parameter] == nil {
                nestedDefaults[outer.function, default: [:]][outer.parameter, default: []].append((symbol, omitted))
            }
        } else if !isCheckingDefaultsOnly {
            // A closure whose row is inferred needs what its omitted defaults do.
            var active = activeCapabilities
            if inferredRow != nil {
                for entry in defaultNeeds(symbol, omitted).row where active[entry.cap] == nil {
                    inferredRow?.append(entry)
                    active[entry.cap] = entry.isInout
                }
            }
            omittedDefaults.append((symbol, omitted, active, promises, written, currentNode, span))
        }
    }

    /// The built-in operations that write their receiver, or hand out a writable view of it.
    private func checkViewReceiver(of calleeExpr: ExprID) {
        var callee = calleeExpr
        if case .bracketApply(let inner, _) = currentAST.arena[callee].kind { callee = inner }
        guard case .member(let recv, let name) = currentAST.arena[callee].kind,
              let recvTy = exprTypes[currentFile]?[recv] else { return }
        let at = currentAST.arena[recv].span
        switch types[recvTy] {
        case .array where name == "mutSpan":
            checkMutableLValue(recv, at: at)
        case .optional where ["take", "put", "replace"].contains(name) && isPlaceExpr(recv):
            checkMutableLValue(recv, at: at)
        case .nominal(let sym, _) where sym == symbols.mutSpanSym && ["slice", "split", "chunks"].contains(name) && isPlaceExpr(recv):
            checkMutableLValue(recv, at: at, throughView: true)
        case .nominal(let sym, _) where sym == symbols.mutChunksSym && name == "next" && isPlaceExpr(recv):
            checkMutableLValue(recv, at: at)
        default:
            break
        }
    }

    /// A capability held `inout` has one user at a time (§8.1): it is not passed
    /// `inout` beside another use of it, nor passed at all to what takes it `inout`
    /// from the row.
    private func requireExclusiveCapabilities(_ args: [CallArg], row: [CapEntry]) {
        let named: [(capability: TypeID, arg: CallArg)] = args.compactMap { arg in
            if case .capability(let capability)? = tables.names[currentFile]?[arg.expr] {
                if activeCapabilities[capability] != nil { usedCapabilities.insert(capability) }
                return activeCapabilities[capability] == nil ? nil : (capability, arg)
            }
            guard case .ident(let name) = currentAST.arena[arg.expr].kind, lookupLocal(name) == nil,
                  let type = exprTypes[currentFile]?[arg.expr] else { return nil }
            var capability = type
            if case .dynBound(let bounds) = types[type], let first = bounds.first { capability = first }
            if activeCapabilities[capability] != nil { usedCapabilities.insert(capability) }
            return activeCapabilities[capability] == nil ? nil : (capability, arg)
        }
        for (index, use) in named.enumerated() {
            let inRow = row.first { $0.cap == use.capability }
            let twice = named.enumerated().contains {
                $0.offset != index && $0.element.capability == use.capability && (use.arg.isInout || $0.element.arg.isInout)
            }
            if twice || (inRow.map { use.arg.isInout || $0.isInout } ?? false) {
                diagnostics.error(
                    .exclusivity,
                    "`\(types.format(use.capability, symbols: symbols))` is used twice by this call, once `inout` (§8.1)",
                    at: use.arg.span)
                return
            }
        }
    }

    /// Whether `expr` is a place that a `!` is on the way to. What `!` reaches is
    /// written like the Optional that holds it.
    private func isUnwrappedPlace(_ expr: ExprID) -> Bool {
        switch currentAST.arena[expr].kind {
        case .forceUnwrap(let inner): return isPlaceExpr(inner) || isUnwrappedPlace(inner)
        case .member(let inner, _), .bracketApply(let inner, _): return isUnwrappedPlace(inner)
        default: return false
        }
    }

    private func checkInoutReceiver(of calleeExpr: ExprID, method: String) {
        var callee = calleeExpr
        if case .bracketApply(let inner, _) = currentAST.arena[callee].kind { callee = inner }
        let recv: ExprID
        switch currentAST.arena[callee].kind {
        case .member(let base, _), .optionalMember(let base, _): recv = base
        default: return
        }
        guard isPlaceExpr(recv) || isUnwrappedPlace(recv) else { return }
        // A capability used as a value is written in the mode of the row (§8.1).
        if case .capability(let cap)? = tables.names[currentFile]?[recv], let isInout = activeCapabilities[cap] {
            usedCapabilities.insert(cap)
            if !isInout && !useInoutWhileInferring(cap) {
                diagnostics.error(.typeMismatch, "`\(method)` is `inout`, but `\(types.format(cap, symbols: symbols))` is bound `read`", at: currentAST.arena[recv].span)
            }
            return
        }
        if let recvTy = exprTypes[currentFile]?[recv], case .ident(let name) = currentAST.arena[recv].kind,
           lookupLocal(name) == nil {
            let cap: TypeID?
            switch types[recvTy] {
            case .metatype(let inner): cap = inner
            case .dynBound(let bounds): cap = bounds.first
            default: cap = nil
            }
            if let cap, let isInout = activeCapabilities[cap] {
                usedCapabilities.insert(cap)
                if !isInout && !useInoutWhileInferring(cap) {
                    diagnostics.error(.typeMismatch, "`\(method)` is `inout`, but `\(name)` is bound `read`", at: currentAST.arena[recv].span)
                }
                return
            }
        }
        let throughView: Bool
        if let recvTy = exprTypes[currentFile]?[recv], case .nominal(let sym, _) = types[recvTy], sym == symbols.mutSpanSym {
            throughView = true
        } else {
            throughView = false
        }
        checkMutableLValue(recv, at: currentAST.arena[recv].span, throughView: throughView, unwrapping: true)
        requireBorrowable(recv)
    }

    func isPlaceExpr(_ expr: ExprID) -> Bool {
        switch currentAST.arena[expr].kind {
        case .ident, .selfLower, .member, .bracketApply: return true
        default: return false
        }
    }
}
