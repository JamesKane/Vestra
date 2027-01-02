import VestraCore
import VestraDiagnostics
import VestraSyntax

// Binary operators and assignability.
extension TypeChecker {
    /// A `case` that names a constant compares with `==` (§6.2).
    func checkConstantComparison(_ type: TypeID, at span: SourceSpan) {
        if type == types.errorType { return }
        if case .primitive = types[type] { return }
        if case .nominal(let sym, _) = types[type], case .enum(let e) = symbols[sym], e.isBuiltin { return }
        if rules.conforms(type, to: symbols.eqProtoSym, typeParamBounds: typeParamBounds) {
            checkOperatorCall("eq", on: type, .eq, at: span)
        } else {
            diagnostics.error(.typeMismatch, "`\(types.format(type, symbols: symbols))` does not conform to `Eq`, which a constant pattern needs (§6.2)", at: span)
        }
    }

    private func checkComparable(_ op: BinaryOp, _ type: TypeID, _ lhs: ExprID, _ rhs: ExprID, at span: SourceSpan) {
        if case .nilLiteral = currentAST.arena[lhs].kind { return }
        if case .nilLiteral = currentAST.arena[rhs].kind { return }
        if type == types.errorType || type == types.intLiteralType || type == types.floatLiteralType { return }
        let isEquality = op == .eq || op == .neq
        if case .primitive = types[type] { return }
        let proto = isEquality ? symbols.eqProtoSym : symbols.ordProtoSym
        var conforms = rules.conforms(type, to: proto, typeParamBounds: typeParamBounds)
        // `TypeKind` and the other built-in enums compare natively.
        if isEquality, case .nominal(let sym, _) = types[type], case .enum(let e) = symbols[sym], e.isBuiltin { conforms = true }
        if !isEquality {
            // Arrays and tuples do not conform to `Ord` (§10, §11).
            switch types[type] {
            case .array, .tuple: conforms = false
            default: break
            }
        }
        if conforms { checkOperatorCall(isEquality ? "eq" : "compare", on: type, op, at: span) }
        if !conforms {
            var hint = ""
            if !isEquality, case .array = types[type] { hint = ": compare lanes with `laneLt`" }
            diagnostics.error(.typeMismatch, "`\(types.format(type, symbols: symbols))` does not conform to `\(symbols.name(of: proto))`, which `\(op.rawValue)` needs\(hint)", at: span)
        }
    }

    /// §7.3: on a type that is not built in, an operator counts as a call of its
    /// method, and is held to what the body promises.
    func checkOperatorCall(_ method: String, on type: TypeID, _ op: BinaryOp, at span: SourceSpan) {
        let (called, usesFloats) = standardCalls(method, on: type)
        func all(_ keeps: (FuncSymbol) -> Bool) -> Bool {
            called.allSatisfy { $0.map { $0.isBuiltin || keeps($0) } ?? false }
        }
        let what = "`\(op.rawValue)` here calls `\(method)`, which is not"
        if isInNoPanicFunction && !all({ $0.attributes.contains { $0.name == "nopanic" } }) {
            diagnostics.error(.noPanicViolation, "\(what) `@nopanic` (§9.1)", at: span)
        }
        for cap in currentWithout where !all({ $0.without.contains(cap) }) {
            diagnostics.error(.forbiddenCapability, "\(what) `@without(\(types.format(cap, symbols: symbols)))` (§8.5)", at: span)
        }
        if isInNoFloatFunction && !build.noFloat && (usesFloats || !all({ $0.attributes.contains { $0.name == "nofp" } })) {
            diagnostics.error(.typeMismatch, "\(what) `@nofp` (§12.3)", at: span)
        }
    }

    // MARK: - Binary Operators & Assignability

    func checkBinaryExpr(op: BinaryOp, lhs: ExprID, rhs: ExprID, expected: TypeID?, at span: SourceSpan) -> TypeID {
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
                    // Of an optional it is checked as the right side would be.
                    let adopted = if case .optional = types[r] { checkExpr(lhs, expected: r) } else { adoptLiteral(lhs, l, from: r) }
                    checkAssignable(from: adopted, to: r, at: currentAST.arena[lhs].span)
                }
            } else if case .stringLiteral = currentAST.arena[lhs].kind, r == types.strType {
                // A literal on the left is text of the same kind as the right.
                _ = checkExpr(lhs, expected: r)
            } else {
                checkAssignable(from: r, to: l, at: currentAST.arena[rhs].span)
            }
            checkComparable(op, l == types.intLiteralType || l == types.floatLiteralType ? r : l, lhs, rhs, at: span)
            return types.boolType

        case .nilCoalesce:
            // A hint, for literals and type arguments: one layer of Optional over
            // the base, so that it never asks for the left side to be wrapped.
            let l = checkExpr(lhs, expected: expected.map { hint in
                var base = hint
                while case .optional(let held) = types[base] { base = held }
                return types.optional(base)
            })
            let inner: TypeID
            if case .optional(let w) = types[l] {
                inner = w
            } else {
                inner = l
                if l != types.errorType {
                    diagnostics.error(.typeMismatch, "`??` needs an Optional on its left, found `\(types.format(l, symbols: symbols))`", at: currentAST.arena[lhs].span)
                }
            }
            let r = checkExpr(rhs, expected: inner)
            checkAssignable(from: r, to: inner, at: currentAST.arena[rhs].span)
            return inner

        case .shl, .shr:
            let l = checkExpr(lhs, expected: expected)
            defer { checkConstantOperand(op, l, rhs) }
            if l != types.errorType && !types.isInteger(l) {
                diagnostics.error(.typeMismatch, "shift operator `\(op.rawValue)` requires integer operand, found `\(types.format(l, symbols: symbols))`", at: currentAST.arena[lhs].span)
            }
            let r = checkExpr(rhs, expected: literalLeadsTyped(rhs) ? nil : l == types.intLiteralType ? types.intType : l)
            if r != types.errorType && !types.isInteger(r) {
                diagnostics.error(.typeMismatch, "shift amount must be an integer, found `\(types.format(r, symbols: symbols))`", at: currentAST.arena[rhs].span)
            }
            return l

        case .rangeClosed, .rangeHalfOpen:
            let l = checkExpr(lhs, expected: nil)
            let r = checkExpr(rhs, expected: l == types.intLiteralType ? nil : l)
            if l != r && types.isInteger(l) && types.isInteger(r) && l != types.intLiteralType && r != types.intLiteralType {
                diagnostics.error(.typeMismatch, "the ends of a range have one type, not `\(types.format(l, symbols: symbols))` and `\(types.format(r, symbols: symbols))`", at: span)
            }
            if l != types.errorType && !types.isInteger(l) {
                diagnostics.error(.typeMismatch, "range endpoint must be an integer, found `\(types.format(l, symbols: symbols))`", at: currentAST.arena[lhs].span)
            }
            if r != types.errorType && !types.isInteger(r) {
                diagnostics.error(.typeMismatch, "range endpoint must be an integer, found `\(types.format(r, symbols: symbols))`", at: currentAST.arena[rhs].span)
            }
            _ = adoptLiteral(lhs, l, from: r)
            let element = types.defaultLiteralType(l == types.intLiteralType ? r : l)
            return element == types.errorType ? element : types.intern(.nominal(symbols.rangeSym, [.type(element)]))

        case .wrapAdd, .wrapSub, .wrapMul, .bitAnd, .bitOr, .bitXor:
            let l = checkExpr(lhs, expected: expected)
            let rExp = (l == types.intLiteralType) ? expected : l
            let r = checkExpr(rhs, expected: rExp)
            let result = adoptLiteral(lhs, l, from: r)
            // `[N]T` is lane-wise (§11).
            if laneType(result) != result { requireNoLanes(at: span) }
            if result != types.errorType && !types.isInteger(laneType(result)) {
                diagnostics.error(.typeMismatch, "operator `\(op.rawValue)` requires integer operands, found `\(types.format(result, symbols: symbols))`", at: span)
            } else if l != types.intLiteralType {
                checkAssignable(from: r, to: l, at: currentAST.arena[rhs].span)
            }
            return result

        case .add, .sub, .mul, .div, .rem:
            let l = checkExpr(lhs, expected: expected)
            let rExp = (l == types.intLiteralType || l == types.floatLiteralType) ? expected : l
            let r = checkExpr(rhs, expected: rExp)
            let result = adoptLiteral(lhs, l, from: r)
            checkConstantOperand(op, result, rhs)
            // Integer lanes wrap: only `/` and `%` of these apply to them (§11).
            let lanes = laneType(result)
            let isLaneWise = lanes != result && (types.isFloat(lanes) ? op != .rem : (op == .div || op == .rem))
            if isLaneWise { requireNoLanes(at: span) }
            if result != types.errorType && !(lanes == result ? types.isNumeric(result) : isLaneWise) {
                diagnostics.error(.typeMismatch, "arithmetic operator `\(op.rawValue)` requires numeric operands, found `\(types.format(result, symbols: symbols))`", at: span)
            } else if l != types.intLiteralType && l != types.floatLiteralType {
                checkAssignable(from: r, to: l, at: currentAST.arena[rhs].span)
            }
            return result
        }
    }

    /// Whether arithmetic starts with a literal and holds something that is not
    /// one, as in `8 * k`. A shift amount may be of any integer type (§4.1), so
    /// there the literal takes its type from the rest, and not from a hint.
    private func literalLeadsTyped(_ expr: ExprID) -> Bool {
        var isFirst = true, leads = false, typed = false
        func visit(_ expr: ExprID) {
            switch currentAST.arena[expr].kind {
            case .binary(.shl, let lhs, _), .binary(.shr, let lhs, _):
                visit(lhs)
            case .binary(let op, let lhs, let rhs)
                where [.add, .sub, .mul, .div, .rem, .wrapAdd, .wrapSub, .wrapMul, .bitAnd, .bitOr, .bitXor].contains(op):
                visit(lhs)
                visit(rhs)
            case .unary(.negate, let inner), .unary(.bitNot, let inner):
                visit(inner)
            case .intLiteral:
                if isFirst { leads = true }
                isFirst = false
            default:
                typed = true
                isFirst = false
            }
        }
        visit(expr)
        return leads && typed
    }

    /// A literal on the left takes the type of what is on the right, and is
    /// checked again with it, so that what is lowered has that type too.
    private func adoptLiteral(_ expr: ExprID, _ literal: TypeID, from other: TypeID) -> TypeID {
        let takes = literal == types.intLiteralType
            ? (types.isInteger(other) && other != types.intLiteralType) || types.isFloat(other)
            : literal == types.floatLiteralType && types.isFloat(other)
        guard takes, other != types.floatLiteralType else { return literal }
        return checkExpr(expr, expected: other)
    }

    private func laneType(_ type: TypeID) -> TypeID {
        if case .array(let element, _) = types[type] { return element }
        return type
    }

    /// Whether `src` is `dst` as it is stored, with no conversion. A literal has
    /// yet to take its type, so it is that of any type it can take.
    /// `src` with its own brands named as `dst` names its: each written
    /// `[Brand]` is a symbol of its own, and two signatures that differ in
    /// those alone are the same (§7.4).
    private func brandedAs(_ dst: TypeID, _ src: TypeID) -> TypeID {
        guard case .function(let traits, let noPanic, let nonescaping, let own, let params, let row, let thrown, let result) = types[src],
              case .function(_, _, _, let theirs, let otherParams, _, _, let otherResult) = types[dst],
              !own.isEmpty, own.count == theirs.count else { return src }
        let mine = collectBrandSymbols(in: params.map(\.type) + [result])
        let wanted = collectBrandSymbols(in: otherParams.map(\.type) + [otherResult])
        var renamed: [SymbolID: TypeArg] = [:]
        for (ownName, theirName) in zip(own, theirs) {
            guard let to = wanted.first(where: { symbols.name(of: $0) == theirName }) else { continue }
            for from in mine where symbols.name(of: from) == ownName && from != to {
                renamed[from] = .type(types.intern(.typeParam(to)))
            }
        }
        if renamed.isEmpty { return src }
        return types.function(
            traits: traits, isNoPanic: noPanic, isNonescaping: nonescaping, brands: theirs,
            params: params.map { FnParamType(mode: $0.mode, type: rules.substitute($0.type, with: renamed)) },
            capabilities: row.map { CapEntry(cap: rules.substitute($0.cap, with: renamed), isInout: $0.isInout) },
            throwsType: thrown.map { rules.substitute($0, with: renamed) }, returnType: rules.substitute(result, with: renamed))
    }

    func isSameType(_ src: TypeID, _ dst: TypeID) -> Bool {
        let src = brandedAs(dst, src)
        if src == dst || src == types.errorType || dst == types.errorType || src == types.neverType {
            return true
        }
        if src == types.intLiteralType { return types.isInteger(dst) }
        if src == types.floatLiteralType { return types.isFloat(dst) }
        if src == types.strConstType { return dst == types.strType }
        func sameErrors(_ a: [TypeID], _ b: [TypeID]) -> Bool { Set(a) == Set(b) }
        switch (types[src], types[dst]) {
        case (.optional(let a), .optional(let b)):
            return a == types.errorType || isSameType(a, b)
        case (.array(let a, let m), .array(let b, let n)):
            return m == n && isSameType(a, b)
        case (.tuple(let a), .tuple(let b)):
            return a.count == b.count && zip(a, b).allSatisfy { isSameType($0, $1) }
        case (.errorSet(let a), .errorSet(let b)):
            return sameErrors(a, b)
        case (.nominal(let s, let a), .nominal(let t, let b)):
            return s == t && a.count == b.count && zip(a, b).allSatisfy { x, y in
                switch (x, y) {
                case (.type(let from), .type(let to)): return isSameType(from, to)
                case (.const(let m), .const(let n)): return m == n
                case (.errors(let m), .errors(let n)): return sameErrors(m, n)
                default: return x == y
                }
            }
        case (.function(let t1, let np1, let ne1, _, let p1, let row1, let th1, let r1),
              .function(let t2, let np2, let ne2, _, let p2, let row2, let th2, let r2)):
            return t1 == t2 && np1 == np2 && ne1 == ne2 && row1 == row2
                && sameErrors(types.errorMembers(th1), types.errorMembers(th2))
                && p1.count == p2.count && zip(p1, p2).allSatisfy { $0.mode == $1.mode && isSameType($0.type, $1.type) }
                && isSameType(r1, r2)
        default:
            return false
        }
    }

    /// What is lent `inout` can be written back, so it has exactly the parameter's
    /// type. The exceptions change nothing about the place: `inout dyn P` is a view
    /// formed over it (§7.3), and a `some` is filled by the type itself.
    func isLendable(_ src: TypeID, asInout dst: TypeID) -> Bool {
        if case .dynBound = types[dst] { return isAssignable(from: src, to: dst) }
        if isOpenSome(dst) || holdsOpenSome(dst) { return isAssignable(from: src, to: dst) }
        return isSameType(src, dst)
    }

    /// The protocols of a `dyn` type that have a table: not the built-in
    /// markers, which add nothing to it.
    func tabled(_ bounds: [TypeID]) -> [TypeID] {
        bounds.filter { bound in
            guard case .nominal(let sym, _) = types[bound], case .protocol(let p) = symbols[sym] else { return true }
            return !p.isBuiltin
        }
    }

    /// The `dyn` type that `src`, itself one, becomes where `dst` is expected:
    /// one of a protocol that it is or refines (§7.3). `nil` where it cannot.
    func otherView(_ src: TypeID, wanted dst: TypeID) -> TypeID? {
        var dst = dst
        while case .optional(let inner) = types[dst] { dst = inner }
        guard src != dst, case .dynBound(let have) = types[src], case .dynBound(let wanted) = types[dst],
              tabled(wanted).count == 1 || tabled(wanted) == tabled(have) else { return nil }
        let meets = wanted.allSatisfy { bound in
            guard case .nominal(let sym, let args) = types[bound],
                  rules.conforms(src, to: sym, typeParamBounds: typeParamBounds),
                  rules.matchesProtocolArguments(src, bound, typeParamBounds: typeParamBounds) else { return false }
            return args.allSatisfy { arg in
                guard case .pin(let name, let value) = arg else { return true }
                return rules.pin(name, of: sym, on: src) == value
            }
        }
        return meets ? dst : nil
    }

    func isAssignable(from src: TypeID, to dst: TypeID) -> Bool {
        let src = brandedAs(dst, src)
        if src == dst || src == types.errorType || dst == types.errorType || src == types.neverType {
            return true
        }
        // A member goes into a `Result` whose set contains it (§9).
        if case .errorSet(let members) = types[dst] {
            return types.errorMembers(src).allSatisfy { members.contains($0) }
        }
        // §7.3: a type with `some`s inside is filled part by part, with no
        // conversion that would change its layout.
        if holdsOpenSome(dst), fills(src, dst) { return true }
        // `dyn P` / `some P` existential & opaque coercion (§7.3)
        if case .dynBound(let bounds) = types[dst] {
            // The table of a `dyn B` is not that of a `dyn A`, whatever `B`
            // refines: the one view is made into the other only where
            // `checkExpr` records it (`otherView`), never inside another type.
            if case .dynBound = types[src] { return false }
            // Branded values cannot be erased into `dyn P` (§7.4).
            if !activeSkolems.isEmpty && typeContainsAnySymbol(src, in: activeSkolems) {
                return false
            }
            return bounds.allSatisfy { b in
                if case .nominal(let pSym, _) = types[b] {
                    return rules.conforms(src, to: pSym, typeParamBounds: typeParamBounds)
                        && rules.matchesProtocolArguments(src, b, typeParamBounds: typeParamBounds)
                }
                return false
            }
        }
        // A value with a function-type bound can be used where that function type fits.
        if case .function = types[dst], let bound = functionBound(of: src) {
            return isAssignable(from: bound, to: dst)
        }
        if case .someBound(let bounds, let origin) = types[dst] {
            // Only the function itself says what is behind its result (§7.3).
            if let origin, origin.function != opaqueOwner || origin.parameter != nil { return false }
            // At other arguments than its own, what is hidden is not yet known.
            var isOwnType = false
            if case .someBound(_, let from?) = types[src], from.function == opaqueOwner, from.parameter == nil { isOwnType = true }
            if let origin, origin.arguments != hiddenArguments, !isOwnType { return false }
            let meets = bounds.allSatisfy { b in
                if case .function = types[b] { return !isNonescapingFunction(src) && isAssignable(from: src, to: b) }
                if case .nominal(let pSym, _) = types[b] {
                    return rules.conforms(src, to: pSym, typeParamBounds: typeParamBounds)
                        && rules.matchesProtocolArguments(src, b, typeParamBounds: typeParamBounds)
                }
                return false
            }
            if meets, let origin {
                hiddenBindings[origin.slot, default: []].append(HiddenBinding(type: types.defaultLiteralType(src), span: conversionSpan))
            }
            return meets
        }
        // `T` -> `T?` implicit optional wrapping (§9)
        if case .optional(let inner) = types[dst] {
            if case .optional(let srcInner) = types[src], srcInner == types.errorType {
                return true // `nil` literal
            }
            if isAssignable(from: src, to: inner) {
                return true
            }
        }
        // Distinct type parameters and rank-2 brands NEVER unify unless identical (`src == dst` above).
        if case .typeParam = types[src] { return false }
        if case .typeParam = types[dst] { return false }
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
            return isSameType(t1, t2)
        }
        // Nominal with same symbol & compatible args
        if case .nominal(let s1, let a1) = types[src], case .nominal(let s2, let a2) = types[dst], s1 == s2 {
            if a1.count != a2.count { return false }
            return zip(a1, a2).allSatisfy { x, y in
                switch (x, y) {
                case (.type(let t1), .type(let t2)):
                    // A `Result` of one error is one of a set that holds it (§9).
                    // Nothing else inside another type is converted.
                    if case .errorSet = types[t2] { return isAssignable(from: t1, to: t2) }
                    return isSameType(t1, t2)
                case (.const(let c1), .const(let c2)):
                    return c1 == c2
                default: return false
                }
            }
        }
        // Array compatibility
        if case .array(let e1, let c1) = types[src], case .array(let e2, let c2) = types[dst] {
            return c1 == c2 && isSameType(e1, e2)
        }
        // Tuple compatibility
        if case .tuple(let e1) = types[src], case .tuple(let e2) = types[dst], e1.count == e2.count {
            return zip(e1, e2).allSatisfy { isSameType($0, $1) }
        }
        // Function compatibility (§8.2, §9).
        if case .closure = types[src] {
            if case .function = types[dst] { return rules.functionFits(src, dst, same: isSameType) }
            if let bound = functionBound(of: dst) { return isAssignable(from: src, to: bound) }
        }
        if case .function = types[src], case .function = types[dst] {
            if rules.functionFits(src, dst, same: isSameType) { return true }
            if case .function(_, _, _, _, let p1, _, _, _) = types[src], case .function(_, _, _, _, let p2, _, _, _) = types[dst],
               p1.count == p2.count { return false }
        }
        if case .function = types[src], !isNonescapingFunction(src), let bound = functionBound(of: dst) {
            return isAssignable(from: src, to: bound)
        }
        return false
    }

    /// §5.4: Using a function as a value of a function type is legal only if every source
    /// its own signature gives its result or error is also a source under the function type.
    func checkFunctionValueViewBounds(exprID: ExprID, targetType: TypeID, at span: SourceSpan) {
        guard case .function(_, _, _, _, let targetParams, _, let targetThrows, let targetRet) = types[targetType] else {
            return
        }
        let resultOrErrorMayBeNonescaping = ([targetRet] + (targetThrows.map { [$0] } ?? [])).contains {
            !rules.conforms($0, to: symbols.escapableProtoSym, typeParamBounds: typeParamBounds)
        }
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

    func isDeclaredTypeExemptFromViewBound(_ ty: TypeID) -> Bool {
        switch types[ty] {
        case .primitive(let p):
            return p != .str
        case .nominal(let sym, _):
            return sym == symbols.ptrSym || sym == symbols.mutPtrSym
        default:
            return false
        }
    }

    /// A function-type bound implies `Escapable`, which a `nonescaping` value is not (§7.4).
    func isNonescapingFunction(_ type: TypeID) -> Bool {
        if case .function(_, _, true, _, _, _, _, _) = types[type] { return true }
        return false
    }

    /// The function type among the bounds of a type parameter or `some` type.
    func functionBound(of type: TypeID) -> TypeID? {
        let bounds: [TypeID]
        switch types[type] {
        case .typeParam(let sym): bounds = typeParamBounds[sym] ?? []
        case .someBound(let bs, _): bounds = bs
        default: return nil
        }
        return bounds.first { if case .function = types[$0] { return true } else { return false } }
    }

    /// The signature a value of `type` is called with.
    func callableSignature(_ type: TypeID) -> TypeID {
        if let info = types.closureInfo(type) { return info.signature }
        return functionBound(of: type) ?? type
    }

    /// A `some` that a value can fill: a result's or a local's own, or one of a
    /// called function's parameters.
    private func isOpenSome(_ type: TypeID) -> Bool {
        guard case .someBound(_, let origin) = types[type] else { return false }
        guard let origin else { return true }
        return origin.function == opaqueOwner && origin.parameter == nil
    }

    /// Whether `type` holds, but is not itself, a `some` that a value can fill.
    private func holdsOpenSome(_ type: TypeID) -> Bool {
        func open(_ part: TypeID) -> Bool { isOpenSome(part) || holdsOpenSome(part) }
        switch types[type] {
        case .nominal(_, let args):
            return args.contains { if case .type(let t) = $0 { return open(t) }; return false }
        case .optional(let inner), .array(let inner, _): return open(inner)
        case .tuple(let elements): return elements.contains(where: open)
        default: return false
        }
    }

    /// Whether `src` is `dst` with a type in the place of each `some`.
    private func fills(_ src: TypeID, _ dst: TypeID) -> Bool {
        if src == dst { return true }
        if isOpenSome(dst) { return isAssignable(from: src, to: dst) }
        switch (types[src], types[dst]) {
        case (.optional(let a), .optional(let b)):
            return a == types.errorType || fills(a, b)
        case (.array(let a, let m), .array(let b, let n)):
            return m == n && fills(a, b)
        case (.tuple(let a), .tuple(let b)):
            return a.count == b.count && zip(a, b).allSatisfy { fills($0, $1) }
        case (.nominal(let s, let a), .nominal(let t, let b)):
            return s == t && a.count == b.count && zip(a, b).allSatisfy { x, y in
                if case .type(let from) = x, case .type(let to) = y { return fills(from, to) }
                return x == y
            }
        default:
            return false
        }
    }

    private func refusedOnlyForThreads(_ src: TypeID, _ dst: TypeID) -> Bool {
        guard types.closureInfo(src) != nil,
              case .function(var traits, let np, let ne, let br, let ps, let row, let th, let r) = types[dst],
              !traits.isDisjoint(with: [.sendable, .shareable]) else { return false }
        traits.subtract([.sendable, .shareable])
        return isAssignable(from: src, to: types.function(
            traits: traits, isNoPanic: np, isNonescaping: ne, brands: br, params: ps, capabilities: row, throwsType: th, returnType: r))
    }

    func checkAssignable(from src: TypeID, to dst: TypeID, at span: SourceSpan) {
        let savedSpan = conversionSpan
        conversionSpan = span
        defer { conversionSpan = savedSpan }
        switch types[dst] {
        case .someBound(let bounds, _), .dynBound(let bounds):
            if src != dst { for bound in bounds { checkPins(of: src, against: bound, at: span) } }
        default:
            break
        }
        // A result that is only itself says nothing, which is an error unless
        // another value does.
        if src == dst, case .someBound(_, let origin?) = types[dst], origin.function == opaqueOwner, origin.parameter == nil {
            hiddenBindings[origin.slot, default: []].append(HiddenBinding(type: src, span: span))
        }
        if !isAssignable(from: src, to: dst) {
            // A closure that may not cross threads has been told why where it is written.
            if refusedOnlyForThreads(src, dst), diagnostics.diagnostics.contains(where: {
                guard let at = $0.primarySpan, $0.severity == .error else { return false }
                return at.fileID == span.fileID && at.start >= span.start && at.end <= span.end
            }) { return }
            let unmarked = resultParts(src).map { $0.value == dst } ?? false
            var hint = unmarked ? "; a call that can throw must be marked with `try`, `try?`, or `try!`" : ""
            if case .someBound(_, let have?) = types[src], case .someBound(_, let wanted?) = types[dst], have != wanted {
                hint = have.parameter != nil || wanted.parameter != nil ? "; each `some` parameter is its own type (§7.3)" : "; the first is `\(symbols.name(of: have.function))`'s result and the second `\(symbols.name(of: wanted.function))`'s, and each is its own type (§7.3)"
            }
            var given = src, wanted = dst
            while case .optional(let inner) = types[given] { given = inner }
            while case .optional(let inner) = types[wanted] { wanted = inner }
            if case .dynBound = types[given], case .dynBound = types[wanted], given != wanted {
                hint = "; one `dyn` view is made from another only as a value of its own, into a single protocol that the other is or refines (§7.3)"
            }
            // `nil`, or a branch that is, with nothing to say what it is empty of.
            var isUntypedNil = false
            if case .optional(let inner) = types[src] { isUntypedNil = inner == types.errorType }
            diagnostics.error(
                .typeMismatch,
                isUntypedNil ? "`nil` is a value of an Optional, not of `\(types.format(dst, symbols: symbols))` (§9)" :
                "cannot assign value of type `\(types.format(src, symbols: symbols))` to expected type `\(types.format(dst, symbols: symbols))`\(hint)",
                at: span
            )
        }
    }
}
