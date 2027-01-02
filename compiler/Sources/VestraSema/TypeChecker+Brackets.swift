import VestraCore
import VestraDiagnostics
import VestraSyntax

// `e[...]`: instantiation or index.
extension TypeChecker {
    // MARK: - Bracket Application `e[...]` Disambiguation (§3)

    func checkBracketApply(exprID: ExprID, baseExpr: ExprID, args: [BracketArg], at span: SourceSpan) -> TypeID {
        callTargets.insert(baseExpr)
        // `List[Int]` where `List` is a generic `typealias` names a type (§6.1).
        if let sym = namedAlias(baseExpr), case .typeAlias(let alias) = symbols[sym] {
            let aliased = expandAlias(sym, resolveBracketArgs(args, for: alias.genericParams), at: span)
            return aliased == types.errorType ? aliased : types.metatype(aliased)
        }
        let baseTy = checkExpr(baseExpr, expected: nil)
        if baseTy == types.errorType { return types.errorType }

        // 1. Built-in `.to[T]()` / `.toWrapping[T]()`
        if case .numericConvert = pendingBuiltinCalls[baseExpr] {
            let targetTy = args.first.map { resolveBracketArgAsType($0) } ?? types.errorType
            var wrapped: ExprID? = nil
            switch currentAST.arena[baseExpr].kind {
            case .member(let receiver, "toWrapping"), .optionalMember(let receiver, "toWrapping"): wrapped = receiver
            default: break
            }
            if let wrapped, var source = exprTypes[currentFile]?[wrapped] {
                if case .optional(let held) = types[source] { source = held }
                if types.isFloat(source) || types.isFloat(targetTy) {
                diagnostics.error(.typeMismatch, "`toWrapping` converts between integer types only (§4.2)", at: span)
                }
            }
            pendingBuiltinCalls[exprID] = .numericConvert(targetType: targetTy)
            if targetTy != types.errorType && !types.isInteger(targetTy) && !types.isFloat(targetTy) {
                if case .typeParam = types[targetTy] {} else {
                    diagnostics.error(.typeMismatch, "a conversion goes from a number to a number, not to `\(types.format(targetTy, symbols: symbols))` (§4.1)", at: span)
                }
            }
            var conversion: String? = nil
            switch currentAST.arena[baseExpr].kind {
            case .member(_, let name), .optionalMember(_, let name): conversion = name
            default: break
            }
            if let conversion {
                if conversion == "toChecked" { return types.function(isNoPanic: true, returnType: types.optional(targetTy)) }
                if conversion == "toSaturating" && targetTy != types.errorType && !types.isInteger(targetTy) {
                    diagnostics.error(.typeMismatch, "`toSaturating` converts to an integer (§4.2)", at: span)
                }
                if conversion == "toWrapping" || conversion == "toSaturating" {
                    return types.function(isNoPanic: true, returnType: targetTy)
                }
            }
            return types.function(returnType: targetTy)
        }

        // `volatileLoad[T](p)` names what it moves.
        switch pendingBuiltinCalls[baseExpr] {
        case .volatileLoad, .volatileStore:
            pendingBuiltinCalls[exprID] = pendingBuiltinCalls[baseExpr]
            calleeFuncSymbol[exprID] = calleeFuncSymbol[baseExpr]
            writtenElements[exprID] = args.first.map { resolveBracketArgAsType($0) }
            return baseTy
        default:
            break
        }

        // `bytes.loadAs[T](at: i)`
        if case .loadAs = pendingBuiltinCalls[baseExpr] {
            let target = args.first.map { resolveBracketArgAsType($0) } ?? types.errorType
            if target != types.errorType && !rules.conforms(target, to: symbols.trivialProtoSym, typeParamBounds: typeParamBounds) {
                diagnostics.error(.typeMismatch, "`loadAs` needs a `Trivial` type (§4.2)", at: span)
            } else {
                // The bytes may be anything, so the type takes the rules of an `as` target.
                rules.checkBitCast(source: target, target: target, fromFile: currentFile, fromModule: currentModule, at: span, diagnostics: diagnostics, targetOnly: true)
            }
            return types.function(isNoPanic: true, params: [FnParamType(mode: .read, type: types.intType)], returnType: types.optional(target))
        }

        if case .asFunction = pendingBuiltinCalls[baseExpr] {
            return asFunction(args.first.map { resolveBracketArgAsType($0) } ?? types.errorType, at: span)
        }

        if case .shuffle(let element, let lanes) = pendingBuiltinCalls[baseExpr] {
            if args.count == 1, case .arg(let list) = args[0].kind, let positions = evalConstExpr(list.expr) {
                tables.shuffles[currentFile, default: [:]][exprID] = positions
            }
            return shuffle(element, lanes: lanes, list: args, at: span)
        }

        // `p.cast[U]()`
        if case .ptrCast(let ptrSym) = pendingBuiltinCalls[baseExpr] {
            let elemTy = args.first.map { resolveBracketArgAsType($0) } ?? types.errorType
            let result = types.intern(.nominal(ptrSym, [.type(elemTy)]))
            pendingBuiltinCalls[exprID] = .rawMemoryOp(params: [], returnType: result, opName: "`cast`")
            return types.function(returnType: result)
        }

        // 2. Generic nominal type instantiation: `Ptr[UInt32]`, `RwReg[GPU_RCSU + 0x218]`
        if case .metatype(let inner) = types[baseTy], case .nominal(let sym, _) = types[inner] {
            let expectedParams = declaredParams(of: sym)
            let resolvedArgs = resolveBracketArgs(args, for: expectedParams)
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
            let fnArgs = resolveBracketArgs(args, for: f.genericParams)
            if fnArgs.count != f.genericParams.count {
                diagnostics.error(
                    .typeMismatch,
                    "`\(f.name)` expects \(f.genericParams.count) generic argument(s), found \(fnArgs.count)",
                    at: span
                )
            }
            var subst: [SymbolID: TypeArg] = [:]
            var allParams: [GenericParamInfo] = []
            if let owner = f.ownerType {
                let ownerParams = genericParams(of: owner)
                allParams += ownerParams
                subst.merge(rules.buildSubstitution(params: ownerParams, args: ownerArgs)) { _, new in new }
            }
            let fnSubst = rules.buildSubstitution(params: f.genericParams, args: fnArgs)
            verifyGenericBounds(params: f.genericParams, subst: fnSubst, at: span)
            subst.merge(fnSubst) { _, new in new }
            allParams += f.genericParams
            checkPredicates(f.wherePredicates, in: f.declFileID, params: allParams, subst: subst, at: span)
            tables.instantiations[currentFile, default: [:]][exprID] = subst
            calleeFuncSymbol[exprID] = fnSym
            genericCalls.append(GenericCall(callee: fnSym, arguments: subst, span: span))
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
                if baseTy != currentSelfType && baseTy != types.errorType {
                    diagnostics.error(.typeMismatch, "`value[field]` needs a value of `Self`, which the field belongs to (§10)", at: span)
                }
                if isInReflectiveDefault && !isWalkField(callArg.expr) {
                    diagnostics.error(
                        .typeMismatch,
                        "`value[field]` takes the field a walk of `Self` is at: the `f` of `for f in Type.of(Self).fields` or of `Self.make`, and of no walk within another (§10)",
                        at: span
                    )
                }
                return reflectedField ?? types.errorType
            }
            if !types.isInteger(idxTy) && idxTy != types.errorType {
                diagnostics.error(.typeMismatch, "index must be an integer, found `\(types.format(idxTy, symbols: symbols))`", at: firstArg.span)
            }
        }
        switch types[baseTy] {
        case .array(let elem, let count):
            if let n = count.asInt, args.count == 1, case .arg(let index) = args[0].kind {
                checkConstantIndex(index.expr, of: n)
            }
            // Only a literal names one element before the body runs (§7.4).
            if args.count == 1, case .arg(let index) = args[0].kind,
               case .intLiteral(let raw) = currentAST.arena[index.expr].kind, let at = Int(raw) {
                noteFieldChain(exprID, of: baseExpr, .element(at), type: elem)
            }
            return elem
        case .nominal(let sym, let typeArgs) where sym == symbols.spanSym || sym == symbols.mutSpanSym:
            if case .type(let elem) = typeArgs.first { return elem }
            return types.errorType
        default:
            diagnostics.error(.typeMismatch, "cannot index or instantiate type `\(types.format(baseTy, symbols: symbols))`", at: span)
            return types.errorType
        }
    }

    func resolveBracketArgAsType(_ arg: BracketArg) -> TypeID {
        switch arg.kind {
        case .type(let tyExpr):
            return resolveType(tyExpr)
        case .arg(let callArg):
            return resolveExprAsType(callArg.expr)
        case .assocBinding(_, let tyExpr):
            return resolveType(tyExpr)
        case .row, .errorSet, .assocRow, .assocSet:
            diagnostics.error(.typeMismatch, "a capability row or an error set is not a type", at: arg.span)
            return types.errorType
        }
    }

    func resolveRowItems(_ items: [RowItem]) -> [CapEntry] {
        let saved = allowsRowProjection
        allowsRowProjection = true
        defer { allowsRowProjection = saved }
        return CapEntry.row(items.map { CapEntry(cap: resolveType($0.type), isInout: $0.isInout) })
    }

    func resolveErrorMembers(_ members: [TypeExprID]) -> [TypeID] {
        let saved = allowsErrorSetParam
        allowsErrorSetParam = true
        defer { allowsErrorSetParam = saved }
        let resolved = members.map { member -> TypeID in
            let type = resolveType(member)
            switch types[type] {
            case .array, .tuple, .optional, .dynBound, .someBound, .function:
                diagnostics.error(.typeMismatch, "an error is a struct, enum or primitive, not `\(types.format(type, symbols: symbols))` (§9)", at: currentAST.arena[member].span)
                return types.errorType
            default:
                return type
            }
        }
        return types.errorMembers(types.errorSet(resolved))
    }

    private func declaredParams(of sym: SymbolID) -> [GenericParamInfo] {
        switch symbols[sym] {
        case .struct(let s): return s.genericParams
        case .enum(let e): return e.genericParams
        case .protocol(let p): return p.genericParams
        default: return []
        }
    }

    /// Each argument, a constant one computed in the type of its parameter.
    private func resolveBracketArgs(_ args: [BracketArg], for params: [GenericParamInfo]) -> [TypeArg] {
        args.enumerated().map { index, arg in
            var expected: TypeID? = nil
            if index < params.count, case .constant(let type) = params[index].kind { expected = type }
            if case .type(let written) = arg.kind { refuseOwnProtocol(in: written) }
            return resolveBracketArgAsTypeArg(arg, expected: expected)
        }
    }

    /// In a protocol its name and `Self` are one type here, and only `Self` is one
    /// that conforms (§7.3): as a type argument the name is refused.
    func refuseOwnProtocol(in type: TypeExprID) {
        let node = currentAST.arena[type]
        switch node.kind {
        case .named(let path, _):
            let found = path.parts.count == 1
                ? genericScope[path.parts[0]] == nil ? symbols[currentModule].members[path.parts[0]] : nil
                : fileImports[currentFile]?[path.parts.dropLast().joined(separator: ".")].flatMap { symbols[$0].members[path.parts.last!] }
            if let found { refuseOwnProtocol(found, at: node.span) }
        case .optional(let inner), .array(_, let inner): refuseOwnProtocol(in: inner)
        case .tuple(let parts): parts.forEach(refuseOwnProtocol(in:))
        case .function(_, _, _, _, _, let params, _, let result):
            params.forEach { refuseOwnProtocol(in: $0.type) }
            refuseOwnProtocol(in: result)
        default: break
        }
    }

    @discardableResult
    func refuseOwnProtocol(_ symbol: SymbolID, at span: SourceSpan) -> Bool {
        guard let current = currentSelfType, case .nominal(symbol, _) = types[current], case .protocol(let p) = symbols[symbol] else { return false }
        diagnostics.error(
            .typeMismatch, "`\(p.name)` is a protocol, and not a type that conforms to it: write `Self`, or `dyn \(p.name)` (§7.3)", at: span)
        return true
    }

    func resolveBracketArgAsTypeArg(_ arg: BracketArg, expected: TypeID? = nil) -> TypeArg {
        switch arg.kind {
        case .type(let tyExpr):
            return .type(resolveType(tyExpr))
        case .assocBinding(_, let tyExpr):
            return .type(resolveType(tyExpr))
        case .row(let items):
            return .row(resolveRowItems(items))
        case .errorSet(let members):
            return .errors(resolveErrorMembers(members))
        case .assocRow, .assocSet:
            diagnostics.error(.typeMismatch, "an associated row or set is pinned only in a type, on `dyn P` or a protocol bound (§7.3)", at: arg.span)
            return .type(types.errorType)
        case .arg(let callArg):
            if let cv = constantArgument(callArg.expr, as: expected) {
                return .const(cv)
            }
            let ty = resolveExprAsType(callArg.expr)
            // What is wrong with it has been said, perhaps the last time it was read.
            let written = currentAST.arena[callArg.expr].span
            func isWithin(_ span: SourceSpan?) -> Bool {
                span.map { $0.fileID == written.fileID && written.start <= $0.start && $0.end <= written.end } ?? false
            }
            if ty != types.errorType || diagnostics.diagnostics.contains(where: { isWithin($0.primarySpan) }) {
                return .type(ty)
            }
            if case .member(let field, "type") = currentAST.arena[callArg.expr].kind, isWalkField(field) {
                diagnostics.error(
                    .typeMismatch,
                    "the type of a field is a value here, and not a type argument: leave it out where the argument or the result decides it (§10)",
                    at: arg.span)
                return .type(types.errorType)
            }
            return .const(.unevaluated("expr"))
        }
    }

    func resolveExprAsType(_ exprID: ExprID) -> TypeID {
        let node = currentAST.arena[exprID]
        switch node.kind {
        case .selfUpper:
            return currentSelfType ?? types.errorType
        case .ident(let name):
            if let prim = PrimitiveKind(rawValue: name) { return types.primitive(prim) }
            if let gpSym = genericScope[name] { return types.intern(.typeParam(gpSym)) }
            if let sym = symbols[currentModule].members[name] ?? symbols[symbols.coreModuleID].members[name] {
                if refuseOwnProtocol(sym, at: node.span) { return types.errorType }
                return namedType(sym, [], at: node.span)
            }
            return types.errorType
        case .member(let base, let name):
            if let modName = dottedName(of: base)?.parts.joined(separator: "."),
               let modID = importedModule(modName, at: node.span),
               let sym = symbols[modID].members[name] {
                checkVisibility(of: sym, name: name, at: node.span)
                if refuseOwnProtocol(sym, at: node.span) { return types.errorType }
                return namedType(sym, [], at: node.span)
            }
            // `T.Item`, as in a type (§7.3).
            if let path = dottedName(of: exprID)?.parts, let param = genericScope[path[0]] {
                if path.count > 2 { return projectionChain(param, Array(path.dropFirst()), at: node.span)?.0 ?? types.errorType }
                if let bounds = typeParamBounds[param], let owner = protocolDeclaring(name, in: bounds) {
                    return projection(of: types.intern(.typeParam(param)), protocolSym: owner, name: name, at: node.span)
                }
            }
            return types.errorType
        case .unitLiteral:
            return types.unitType
        case .tuple(let elements):
            // `(Int, Bool)` written inside brackets.
            let parts = elements.map { resolveExprAsType($0) }
            return parts.contains(types.errorType) ? types.errorType : types.intern(.tuple(parts))
        case .binary(.bitOr, let lhs, let rhs):
            // An error set, as in `Result[T, A | B]` written in an expression (§9).
            let members = [resolveExprAsType(lhs), resolveExprAsType(rhs)]
            if members.contains(types.errorType) { return types.errorType }
            return types.errorSet(members) ?? types.errorType
        case .bracketApply(let base, let args):
            // A generic type written with its arguments inside brackets.
            if let sym = namedAlias(base), case .typeAlias(let alias) = symbols[sym] {
                return expandAlias(sym, resolveBracketArgs(args, for: alias.genericParams), at: node.span)
            }
            guard case .nominal(let sym, _) = types[resolveExprAsType(base)] else { return types.errorType }
            return types.intern(.nominal(sym, resolveBracketArgs(args, for: declaredParams(of: sym))))
        default:
            return types.errorType
        }
    }

    /// What `sym` stands for: a `typealias` is transparent wherever it is named (§6.1).
    private func namedType(_ sym: SymbolID, _ arguments: [TypeArg], at span: SourceSpan) -> TypeID {
        if case .typeAlias = symbols[sym] { return expandAlias(sym, arguments, at: span) }
        return types.intern(.nominal(sym, arguments))
    }

    /// The `typealias` that `exprID` names, if it names one.
    private func namedAlias(_ exprID: ExprID) -> SymbolID? {
        let node = currentAST.arena[exprID]
        var found: SymbolID? = nil
        if case .ident(let name) = node.kind, genericScope[name] == nil {
            found = symbols[currentModule].members[name]
        } else if case .member(let base, let name) = node.kind,
                  let module = dottedName(of: base)?.parts.joined(separator: "."),
                  let id = importedModule(module, at: node.span) {
            found = symbols[id].members[name]
            if let found { checkVisibility(of: found, name: name, at: node.span) }
        }
        guard let found, case .typeAlias = symbols[found] else { return nil }
        return found
    }
}
