import VestraCore
import VestraDiagnostics
import VestraSyntax

// Patterns and match exhaustiveness.
extension TypeChecker {
    // MARK: - Patterns & Match Exhaustiveness

    func bindPattern(_ patID: PatternID, type: TypeID, isMutable: Bool) {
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

    func isIrrefutablePattern(_ patID: PatternID) -> Bool {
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

    func checkMatchExhaustiveness(scrutineeType: TypeID, arms: [MatchArm], at span: SourceSpan) {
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
                diagnostics.error(.nonExhaustive, "non-exhaustive `match` on `Bool`", at: span)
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
                diagnostics.error(.nonExhaustive, "non-exhaustive `match` on Optional type `\(types.format(scrutineeType, symbols: symbols))`", at: span)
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
                        .nonExhaustive,
                        "non-exhaustive `match` on enum `\(e.name)`: missing case(s) \(missing.map { ".\($0)" }.joined(separator: ", "))",
                        at: span
                    )
                }
            } else {
                diagnostics.error(.nonExhaustive, "non-exhaustive `match` on `\(types.format(scrutineeType, symbols: symbols))`; add a `default:` arm", at: span)
            }

        default:
            diagnostics.error(.nonExhaustive, "non-exhaustive `match` on `\(types.format(scrutineeType, symbols: symbols))`; add a `default:` arm", at: span)
        }
    }
}
