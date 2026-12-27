import VestraCore
import VestraDiagnostics
import VestraSyntax

// Type expressions and constant folding.
extension TypeChecker {
    // MARK: - Type Expression Resolution

    func resolveType(_ id: TypeExprID) -> TypeID {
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
                if errorSetParams.contains(gpSym) && !allowsErrorSetParam {
                    diagnostics.error(.typeMismatch, "error-set parameter `\(path.parts[0])` may be used only in `throws(...)`, in `Result` and as an argument to another (§9)", at: node.span)
                }
                return types.intern(.typeParam(gpSym))
            }
            if path.parts.count == 1, let (protoSym, protoSelf) = protocolAssocScope[path.parts[0]] {
                return projection(of: protoSelf, protocolSym: protoSym, name: path.parts[0], at: node.span)
            }
            // Associated type projection `S.Item` on bounded generic type parameter `S: P` (§7.3)
            if path.parts.count == 2, let gpSym = genericScope[path.parts[0]] {
                let assocName = path.parts[1]
                let baseTy = types.intern(.typeParam(gpSym))
                if let bounds = typeParamBounds[gpSym], let protoSym = protocolDeclaring(assocName, in: bounds) {
                    return projection(of: baseTy, protocolSym: protoSym, name: assocName, at: node.span)
                }
                diagnostics.error(.noMember, "type parameter `\(path.parts[0])` has no associated type `\(assocName)`", at: node.span)
                return types.errorType
            }
            if path.parts.count > 2, let gpSym = genericScope[path.parts[0]] {
                return projectionChain(gpSym, Array(path.parts.dropFirst()), at: node.span)?.0 ?? types.errorType
            }
            guard let symID = resolveTypeSymbol(path: path, span: node.span) else {
                return types.errorType
            }
            if case .typeAlias = symbols[symID] {
                let arguments: [TypeArg] = gargs.compactMap { garg in
                    switch garg.kind {
                    case .type(let t): return .type(resolveType(t))
                    case .expr(let e): return evalConstExpr(e).map { .const($0) }
                    default: return nil
                    }
                }
                return expandAlias(symID, arguments, at: node.span)
            }
            if symID == symbols.atomicSym, gargs.count == 1, case .type(let inner) = gargs[0].kind {
                checkAtomicElement(resolveType(inner), at: node.span)
            }
            if symID == symbols.optionalSym, gargs.count == 1, case .type(let inner) = gargs[0].kind {
                return types.optional(resolveType(inner))
            }
            // Where a generic argument is an error set: a `throws` parameter, and `Result`'s second.
            let declared: [GenericParamInfo]
            switch symbols[symID] {
            case .struct(let s): declared = s.genericParams
            case .enum(let e): declared = e.genericParams
            case .protocol(let p): declared = p.genericParams
            default: declared = []
            }
            func isErrorSetPosition(_ index: Int) -> Bool {
                if symID == symbols.resultSym { return index == 1 }
                guard index < declared.count, case .errorSet = declared[index].kind else { return false }
                return true
            }
            let resolvedArgs: [TypeArg] = gargs.enumerated().compactMap { index, garg in
                let saved = allowsErrorSetParam
                if isErrorSetPosition(index) { allowsErrorSetParam = true }
                defer { allowsErrorSetParam = saved }
                if symID == symbols.resultSym, index == 1 {
                    if case .errorSet(let members) = garg.kind {
                        return .type(types.errorSet(resolveErrorMembers(members)) ?? types.neverType)
                    }
                    if case .type(let t) = garg.kind, case .errorSet = currentAST.arena[t].kind {
                        return .type(resolveThrows(t) ?? types.neverType)
                    }
                }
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
                case .assocBinding, .assocRow, .assocSet:
                    guard case .protocol(let p) = symbols[symID] else {
                        diagnostics.error(.typeMismatch, "only the associated members of a protocol are pinned (§7.3)", at: garg.span)
                        return nil
                    }
                    return resolvePin(garg, of: p, protocolSym: symID)
                case .row(let items):
                    return .row(resolveRowItems(items))
                case .errorSet(let members):
                    return .errors(resolveErrorMembers(members))
                }
            }
            do {
                let expectedParams: [GenericParamInfo]
                switch symbols[symID] {
                case .struct(let s): expectedParams = s.genericParams
                case .enum(let e): expectedParams = e.genericParams
                case .protocol(let p): expectedParams = p.genericParams
                default: expectedParams = []
                }
                if !expectedParams.isEmpty {
                    let positional = resolvedArgs.filter { if case .pin = $0 { return false }; return true }
                    if positional.count != expectedParams.count {
                        diagnostics.error(
                            .typeMismatch,
                            "`\(symbols.name(of: symID))` expects \(expectedParams.count) generic argument(s), found \(positional.count)",
                            at: node.span
                        )
                    } else {
                        let subst = rules.buildSubstitution(params: expectedParams, args: positional)
                        // A bound `P[T]` names only what some conformance, itself
                        // checked, gives `P` (§7.3).
                        var checked = expectedParams
                        if case .protocol = symbols[symID] {
                            checked = expectedParams.filter { param in
                                if case .type(let argument) = subst[param.symbol], case .typeParam = types[argument] { return false }
                                return true
                            }
                        }
                        verifyGenericBounds(params: checked, subst: subst, at: node.span)
                    }
                }
            }
            switch symbols[symID] {
            case .struct(let s) where !s.wherePredicates.isEmpty:
                checkPredicates(s.wherePredicates, in: s.declFileID, params: s.genericParams,
                                subst: rules.buildSubstitution(params: s.genericParams, args: resolvedArgs), at: node.span, deferring: false)
            case .enum(let e) where !e.wherePredicates.isEmpty:
                checkPredicates(e.wherePredicates, in: e.declFileID, params: e.genericParams,
                                subst: rules.buildSubstitution(params: e.genericParams, args: resolvedArgs), at: node.span, deferring: false)
            default:
                break
            }
            return types.intern(.nominal(symID, resolvedArgs))

        case .array(let countExpr, let elemExpr):
            let elem = resolveType(elemExpr)
            let count = arrayLength(countExpr)
            return types.array(element: elem, count: count)

        case .optional(let inner):
            return types.optional(resolveType(inner))

        case .tuple(let elems):
            if elems.isEmpty { return types.unitType }
            return types.intern(.tuple(elems.map { resolveType($0) }))

        case .errorSet(let members):
            for m in members { _ = resolveType(m) }
            diagnostics.error(.typeMismatch, "an error set of two or more types is written only in `throws(...)`", at: node.span)
            return types.errorType

        case .handlerPointer(let attributes):
            if !attributes.contains(where: { $0.name == "interrupt" }) {
                diagnostics.error(.typeMismatch, "`fn` is written with its parameters and result, unless it is `@interrupt fn` (§7.3)", at: node.span)
                return types.errorType
            }
            return handlerPointerType

        case .function(let attrs, let isNonEsc, let isLinear, let isFnPointer, let brands, let params, let effects, let ret):
            // §12.7: an `fn` that can suspend states a budget.
            let suspends = effects.capabilities.contains { isSuspend(resolveCapability($0)) }
            for attribute in attrs where attribute.name == "extern" { checkConvention(attribute) }
            for attribute in attrs where attribute.name == "stack" && isFnPointer {
                handledStack.insert(attribute.span)
            }
            if isFnPointer && suspends && !attrs.contains(where: { $0.name == "stack" }) {
                diagnostics.error(.typeMismatch, "an `fn` type whose row has `Suspend` states a budget, `@stack(max: N)` (§12.7)", at: node.span)
            }
            if !isNonEsc && !isFnPointer && !allowsFunctionBound {
                diagnostics.deferError(
                    .typeMismatch,
                    "a bare function type is a bound, not the type of a value: write `nonescaping`, `fn(...)`, `some ...`, or make it a bound on a type parameter (§7.2)",
                    at: node.span
                )
            }
            // Nothing inside the signature is itself a bound.
            let savedAllows = allowsFunctionBound
            allowsFunctionBound = false
            defer { allowsFunctionBound = savedAllows }
            if suspends {
                for p in params {
                    if case .function(_, true, _, _, _, _, let inner, _) = currentAST.arena[p.type].kind,
                       inner.capabilities.contains(where: { isSuspend(resolveCapability($0)) })
                    {
                        diagnostics.error(.typeMismatch, "a suspending function type may not take a suspending `nonescaping` function (§12.7)", at: currentAST.arena[p.type].span)
                    }
                }
            }
            let savedGen = genericScope
            for b in brands {
                let bSym = symbols.addSymbol(.genericTypeParam(name: b, isBrand: true))
                genericScope[b] = bSym
            }
            let fnParams = params.map { FnParamType(mode: $0.mode, type: resolveType($0.type)) }
            let caps = effects.capabilities.map { resolveCapability($0) }
            for (capExpr, capTy) in zip(effects.capabilities, caps) {
                noteDynamicUse(capTy, at: currentAST.arena[capExpr].span)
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
            let th = resolveThrows(effects.throwsType)
            let retTy = resolveType(ret)
            genericScope = savedGen
            let convention = conventionIndex(attrs, in: currentAST)
            if convention != 0 {
                foreignSignatures.append(ForeignSignature(
                    params: fnParams.map(\.type), result: retTy, throwsType: th,
                    row: zip(caps, effects.inoutCapabilities).map { CapEntry(cap: $0, isInout: $1) }, span: node.span,
                    hasSink: fnParams.contains { $0.mode == .sink }))
            }
            return types.function(
                traits: ([
                    attrs.contains { $0.name == "sendable" } ? .sendable : [],
                    isLinear ? .linear : [],
                    isFnPointer ? .pointer : [],
                    attrs.contains { $0.name == "nofp" } ? .nofp : [],
                    attrs.contains { $0.name == "shareable" } ? .shareable : [],
                    attrs.contains { $0.name == "without" } ? types.withoutTraits(resolveWithout(attrs)) : [],
                ] as FnTraits).union(stackBudget(attrs, isFnPointer: isFnPointer)).union(.convention(convention)),
                isNoPanic: attrs.contains { $0.name == "nopanic" },
                isNonescaping: isNonEsc,
                brands: brands,
                params: fnParams,
                capabilities: zip(caps, effects.inoutCapabilities).map { CapEntry(cap: $0, isInout: $1) },
                throwsType: th,
                returnType: retTy
            )

        case .someBound(let bs):
            return types.intern(.someBound(bs.map { resolveBound($0) }, of: nil))

        case .dynBound(let bs):
            let bounds = bs.map { resolveType($0) }
            for bound in bounds { noteDynamicUse(bound, at: node.span) }
            return types.intern(.dynBound(bounds))

        case .composition(let bs):
            return types.intern(.someBound(bs.map { resolveBound($0) }, of: nil))
        }
    }

    var handlerPointerType: TypeID {
        types.function(traits: [.pointer, .interrupt], returnType: types.unitType)
    }

    private func stackBudget(_ attrs: [Attribute], isFnPointer: Bool) -> FnTraits {
        guard isFnPointer, let bytes = stackBytes(attrs) else { return [] }
        return .budgeted(bytes)
    }

    /// The `N` of `@stack(max: N)`.
    func stackBytes(_ attrs: [Attribute]) -> UInt64? {
        guard let attribute = attrs.first(where: { $0.name == "stack" }) else { return nil }
        if let argument = attribute.args.first, argument.label == "max",
           case .intLiteral(let text) = currentAST.arena[argument.expr].kind,
           let bytes = integerValue(text)
        {
            return bytes
        }
        diagnostics.error(.typeMismatch, "a stack budget is written `max:` and a number of bytes (§12.7)", at: attribute.span)
        return nil
    }

    private func integerValue(_ literal: String) -> UInt64? {
        let digits = literal.replacingOccurrences(of: "_", with: "")
        for (prefix, radix) in [("0x", 16), ("0o", 8), ("0b", 2)] where digits.hasPrefix(prefix) {
            return UInt64(digits.dropFirst(2), radix: radix)
        }
        return UInt64(digits)
    }

    /// The type written in `throws(...)`: `nil` for none (or `Never`), and an error
    /// set when it lists several.
    func resolveThrows(_ expr: TypeExprID?) -> TypeID? {
        guard let expr else { return nil }
        let saved = allowsErrorSetParam
        allowsErrorSetParam = true
        defer { allowsErrorSetParam = saved }
        guard case .errorSet(let members) = currentAST.arena[expr].kind else {
            let only = resolveType(expr)
            switch types[only] {
            case .array, .tuple, .optional, .dynBound, .someBound, .function:
                diagnostics.error(.typeMismatch, "an error is a named type, not `\(types.format(only, symbols: symbols))` (§9)", at: currentAST.arena[expr].span)
            default:
                break
            }
            return types.errorSet([only])
        }
        let resolved = members.map { member -> TypeID in
            let ty = resolveType(member)
            switch types[ty] {
            case .nominal, .primitive, .typeParam, .assocType, .error:
                break
            default:
                diagnostics.error(.typeMismatch, "a member of an error set is a named type, not `\(types.format(ty, symbols: symbols))` (§9)", at: currentAST.arena[member].span)
            }
            return ty
        }
        return types.errorSet(resolved)
    }

    func resolveBound(_ expr: TypeExprID) -> TypeID {
        let saved = allowsFunctionBound
        allowsFunctionBound = true
        defer { allowsFunctionBound = saved }
        return resolveType(expr)
    }

    func resolveTypeSymbol(path: DottedName, span: SourceSpan) -> SymbolID? {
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
            guard let modID = importedModule(modKey, at: span) ?? symbols.findModule(fullName: modKey) else {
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
        case .struct, .enum, .protocol, .builtinCapability, .genericTypeParam, .capabilityRowParam, .typeAlias:
            return sym
        default:
            diagnostics.error(.typeMismatch, "`\(displayName)` is not a type", at: span)
            return nil
        }
    }

    @discardableResult
    func checkVisibility(of sym: SymbolID, name: String, at span: SourceSpan) -> Bool {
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

    func evalConstExpr(_ exprID: ExprID) -> ConstArgValue? {
        if let known = foldedConstants[currentFile]?[exprID] { return known }
        switch currentAST.arena[exprID].kind {
        case .intLiteral(let raw):
            return parseIntConstValue(raw)
        case .boolLiteral(let b):
            return .bool(b)
        case .ident(let name):
            if let gpSym = genericScope[name] {
                // A type parameter in brackets is a type, not a constant.
                if case .genericConstParam = symbols[gpSym] { return constBindings[gpSym] ?? .param(gpSym) }
                return nil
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
            if case .ident("cfg") = currentAST.arena[base].kind, name == "pointerBits" {
                return .int(Int64(target.pointerBits))
            }
            if case .ident(let modName) = currentAST.arena[base].kind,
               let modID = importedModule(modName, at: currentAST.arena[base].span),
               let sym = symbols[modID].members[name],
               case .const(let c) = symbols[sym] {
                return c.value
            }
            return nil
        case .call(let callee, let args):
            if case .ident("embedSize") = currentAST.arena[callee].kind { return embeddedSize(args).map { .int(Int64($0)) } }
            return nil
        case .arrayLiteral(let elements):
            let values = elements.compactMap { evalConstExpr($0) }
            return values.count == elements.count ? .list(values) : nil
        case .arrayRepeat(let value, let count):
            guard let element = evalConstExpr(value), let n = evalConstExpr(count)?.asInt, n >= 0, n <= 1 << 16 else { return nil }
            return .list(Array(repeating: element, count: n))
        case .unary(.negate, let inner):
            let operand = evalConstExpr(inner)
            if case .int(let v) = operand {
                return .int(-v)
            }
            if let operand, operand.isSymbolic { return .op("neg", [operand]) }
            return nil
        case .binary(let op, let lhs, let rhs):
            let lv = evalConstExpr(lhs)
            let rv = evalConstExpr(rhs)
            if let lv, let rv, lv.isSymbolic || rv.isSymbolic {
                let arithmetic: [BinaryOp] = [.add, .sub, .mul, .div, .rem, .wrapAdd, .wrapSub, .wrapMul, .shl, .shr, .bitAnd, .bitOr, .bitXor]
                return arithmetic.contains(op) ? .op(op.rawValue, [lv, rv]) : nil
            }
            if case .bool(let l) = lv, case .bool(let r) = rv {
                if op == .logicalAnd { return .bool(l && r) }
                if op == .logicalOr { return .bool(l || r) }
            }
            if case .int(let l) = lv, case .int(let r) = rv {
                switch op {
                case .eq: return .bool(l == r)
                case .neq: return .bool(l != r)
                case .lt: return .bool(l < r)
                case .lte: return .bool(l <= r)
                case .gt: return .bool(l > r)
                case .gte: return .bool(l >= r)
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

    /// §11: the length of an array is known at compile time and is not negative.
    func arrayLength(_ expr: ExprID) -> ConstArgValue {
        if let value = evalConstExpr(expr) {
            guard case .int(let n) = value, n < 0 else { return value }
            diagnostics.error(.typeMismatch, "an array length is not negative (§11)", at: currentAST.arena[expr].span)
            return .unevaluated("len")
        }
        let reported = diagnostics.diagnostics.count
        requireConstantNames(expr)
        if diagnostics.diagnostics.count == reported { unfoldedLengths.append((currentFile, expr)) }
        return .unevaluated("len")
    }

    /// Reports a name in a constant expression that no compile-time value has.
    private func requireConstantNames(_ expr: ExprID) {
        let node = currentAST.arena[expr]
        switch node.kind {
        case .ident(let name):
            if lookupLocal(name) != nil {
                diagnostics.error(.typeMismatch, "an array length is known at compile time, and `\(name)` is not (§11)", at: node.span)
            } else if genericScope[name] == nil && symbols[currentModule].members[name] == nil
                        && symbols[symbols.coreModuleID].members[name] == nil && fileImports[currentFile]?[name] == nil
                        && PrimitiveKind(rawValue: name) == nil {
                diagnostics.error(.noMember, "cannot find `\(name)` in scope", at: node.span)
            }
        case .unary(_, let inner):
            requireConstantNames(inner)
        case .binary(_, let lhs, let rhs):
            requireConstantNames(lhs)
            requireConstantNames(rhs)
        default:
            break
        }
    }

    func asUInt64(_ v: ConstArgValue?) -> UInt64? {
        switch v {
        case .uint(let u): return u
        case .int(let i) where i >= 0: return UInt64(i)
        default: return nil
        }
    }

    func parseIntConstValue(_ raw: String) -> ConstArgValue? {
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
}
