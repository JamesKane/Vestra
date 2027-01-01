import VestraCore
import VestraDiagnostics
import VestraSyntax

// Patterns and match exhaustiveness.
extension TypeChecker {
    // MARK: - Patterns & Match Exhaustiveness

    /// What a `let` or `var` takes apart has to match every value.
    func checkIrrefutable(_ patID: PatternID, type: TypeID) {
        let node = currentAST.arena[patID]
        func refuse() {
            diagnostics.error(.typeMismatch, "this pattern may not match: use `if let` or `match` (§5.6)", at: node.span)
        }
        switch node.kind {
        case .intLiteral, .floatLiteral, .stringLiteral, .byteCharLiteral, .boolLiteral, .nilLiteral, .optionalSome:
            refuse()
        case .path(let path):
            if path.parts.count > 1 { refuse() }
        case .enumCase(_, let subpatterns):
            if case .nominal(let sym, _) = types[type], case .enum(let e) = symbols[sym], e.cases.count > 1 { refuse() }
            for sub in subpatterns { checkIrrefutable(sub, type: types.errorType) }
        case .tuple(let elements):
            if case .tuple(let found) = types[type], found.count == elements.count {
                for (element, type) in zip(elements, found) { checkIrrefutable(element, type: type) }
            }
        default:
            break
        }
    }

    func checkDistinctBindings(_ patID: PatternID, _ names: inout Set<String>) {
        let node = currentAST.arena[patID]
        switch node.kind {
        case .ident(let name), .letBinding(let name):
            if name != "_" && !names.insert(name).inserted {
                diagnostics.error(.typeMismatch, "`\(name)` is bound twice in this pattern", at: node.span)
            }
        case .tuple(let elements), .enumCase(_, let elements):
            for element in elements { checkDistinctBindings(element, &names) }
        case .inoutBinding(let inner), .optionalSome(let inner):
            checkDistinctBindings(inner, &names)
        default:
            break
        }
    }

    func bindPattern(_ patID: PatternID, type: TypeID, isMutable: Bool) {
        let node = currentAST.arena[patID]
        switch node.kind {
        case .path(let path):
            bindPathPattern(path, patID, type: type, at: node.span)
        case .inoutBinding(let inner):
            if !inInoutPattern {
                diagnostics.error(.typeMismatch, "an `inout` binding belongs to `match inout`, `if inout`, `while inout` or `for inout` (§5.6)", at: node.span)
            }
            // `inout x` binds, also in a `case`, where a bare name does not.
            let savedCase = inCasePattern
            if case .ident = currentAST.arena[inner].kind { inCasePattern = false }
            bindPattern(inner, type: type, isMutable: true)
            inCasePattern = savedCase
        case .optionalSome(let inner):
            var wrapped = types.errorType
            if case .optional(let w) = types[type] {
                wrapped = w
            } else if type != types.errorType {
                diagnostics.error(.typeMismatch, "a `?` pattern requires an Optional scrutinee, found `\(types.format(type, symbols: symbols))`", at: node.span)
            }
            bindPattern(inner, type: wrapped, isMutable: isMutable)
        case .typedMember(let path, _, let sub):
            // `T(p)` matches an error of member type `T` against `p` (§9).
            var member = types.errorType
            if type != types.errorType, let found = errorMember(named: path, in: types.errorMembers(type), patternSpan: node.span) {
                member = found
                catchTypes[currentFile, default: [:]][patID] = found
            }
            bindPattern(sub, type: member, isMutable: isMutable)
        case .wildcard:
            break
        case .intLiteral(let raw, let negated):
            requireUnwrapped(type, at: node.span)
            checkAssignable(from: types.intLiteralType, to: type, at: node.span)
            checkLiteralRange(raw, negated: negated, type, at: node.span)
            if negated, case .primitive(let p) = types[type], p.rawValue.hasPrefix("UInt"), raw != "0" {
                diagnostics.error(.typeMismatch, "`-\(raw)` does not fit `\(p.rawValue)`", at: node.span)
            }
        case .floatLiteral:
            requireUnwrapped(type, at: node.span)
            checkAssignable(from: types.floatLiteralType, to: type, at: node.span)
        case .stringLiteral:
            requireUnwrapped(type, at: node.span)
            checkAssignable(from: types.strConstType, to: type, at: node.span)
        case .byteCharLiteral:
            requireUnwrapped(type, at: node.span)
            checkAssignable(from: types.uint8Type, to: type, at: node.span)
        case .boolLiteral:
            requireUnwrapped(type, at: node.span)
            checkAssignable(from: types.boolType, to: type, at: node.span)
        case .nilLiteral:
            if type != types.errorType {
                if case .optional = types[type] {
                    // ok
                } else {
                    diagnostics.error(.typeMismatch, "`nil` pattern requires an Optional scrutinee, found `\(types.format(type, symbols: symbols))`", at: node.span)
                }
            }
        case .ident(let name) where inCasePattern:
            bindCaseReference(name, patID, type: type, at: node.span)
        case .ident(let name), .letBinding(let name):
            if !alternativeNames.contains(name) || (inCasePattern && boundByPattern[name] != nil) {
                requireUnbound(name, at: node.span)
            }
            boundByPattern[name] = type
            var mutable = isMutable
            if case .letBinding = node.kind, inInoutPattern { mutable = false }
            bindLocal(name, type: type, isMutable: mutable, isOwned: bindsOwned, id: .pattern(patID))
            tables.patternBindings[currentFile, default: [:]][patID] = PatternBinding(
                type: type, isMutable: mutable, isOwned: bindsOwned, inInoutPattern: inInoutPattern)
            localFunctions[name] = nil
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
                    // A bare `.name` omits the payload; a written one is complete (§6.2).
                    if !subpats.isEmpty && subpats.count != c.payloads.count {
                        diagnostics.error(.typeMismatch, "case `.\(caseName)` has \(c.payloads.count) value(s), and the pattern takes \(subpats.count)", at: node.span)
                    }
                    for (p, payload) in zip(subpats, c.payloads) {
                        bindPattern(p, type: rules.substitute(payload.type, with: subst), isMutable: isMutable)
                    }
                } else {
                    diagnostics.error(.noMember, "enum `\(e.name)` has no case `.\(caseName)`", at: node.span)
                }
            } else {
                if type != types.errorType && type != types.neverType {
                    var hint = ""
                    if case .optional = types[type] { hint = ": an optional's patterns are `let v?` and `nil`" }
                    diagnostics.error(.typeMismatch, "`.\(caseName)` is a case of an enum, and cannot match type `\(types.format(type, symbols: symbols))`\(hint) (§5.6)", at: node.span)
                }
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
                    // §6.3: reading a field, by pattern too.
                    if s.isUnion, case let kind = currentAST.arena[fp.pattern].kind, !{ if case .wildcard = kind { return true }; return false }() {
                        requireBuiltinCapability(["RawMemory"], operation: "reading a field of a union", at: fp.span)
                    }
                    if inInoutPattern && (isMutable || isInoutPattern(fp.pattern)) && (!fInfo.isMutable || s.isUnion) {
                        diagnostics.error(.typeMismatch, s.isUnion
                            ? "a field of a union cannot be bound `inout`: the fields overlap"
                            : "`\(fInfo.name)` is a `let` field and cannot be bound `inout` (§6.1)", at: fp.span)
                    }
                    // §6.3: nor is a field that may be misaligned, or anything inside it.
                    if inInoutPattern && s.isPacked && (isMutable && !isWildcard(fp.pattern) || bindsInout(fp.pattern))
                        && (bitWidth(of: fInfo) != nil || (rules.layout(of: fInfo.type)?.align ?? .max) > s.packLimit) {
                        diagnostics.error(.misalignedBorrow, "`\(fInfo.name)` may be misaligned in `\(s.name)`: it can be copied or assigned, not borrowed (§6.3)", at: fp.span)
                    }
                    bindPattern(fp.pattern, type: rules.substitute(fInfo.type, with: subst), isMutable: isMutable)
                } else {
                    diagnostics.error(.noMember, "struct `\(s.name)` has no field `\(fp.name)`", at: fp.span)
                }
            }
            // §6.2: a struct pattern takes apart a struct whose fields are all visible.
            if let hidden = s.fields.first(where: { field in
                !matchedFields.contains(field.name) && !rules.isAccessible(
                    visibility: field.visibility, declFileID: field.declFileID, declModuleID: field.declModuleID,
                    fromFile: currentFile, fromModule: currentModule)
            }) {
                diagnostics.error(.notVisible, "a struct pattern needs every field of `\(s.name)` visible here, and `\(hidden.name)` is \(hidden.visibility.rawValue) (§6.2)", at: node.span)
            }
            if !hasRest {
                let missing = s.fields.map(\.name).filter { !matchedFields.contains($0) }
                if !missing.isEmpty {
                    diagnostics.error(.typeMismatch, "struct pattern `\(s.name)` omits field(s) \(missing.joined(separator: ", ")); use `..` to ignore remaining fields", at: node.span)
                }
            }
        }
    }

    /// `Type.CONST`, `module.CONST` or `Enum.case` (§14).
    private func bindPathPattern(_ path: DottedName, _ patID: PatternID, type: TypeID, at span: SourceSpan) {
        guard let name = path.parts.last else { return }
        let owner = DottedName(parts: Array(path.parts.dropLast()), span: path.span)
        var constant: SymbolID? = nil
        if let module = importedModule(owner.parts.joined(separator: "."), at: span) {
            constant = symbols[module].members[name]
        } else if let sym = resolveTypeSymbol(path: owner, span: span) {
            switch symbols[sym] {
            case .struct(let s):
                constant = s.consts[name]
            case .enum(let e):
                if let index = e.cases.firstIndex(where: { $0.name == name }) {
                    let c = e.cases[index]
                    tables.patternReferences[currentFile, default: [:]][patID] = .enumCase(sym, index: index)
                    if case .nominal(let scrutinee, _) = types[type], scrutinee == sym {
                        if !c.payloads.isEmpty {
                            diagnostics.error(.typeMismatch, "case `.\(name)` has a payload, which the pattern does not take", at: span)
                        }
                    } else if type != types.errorType {
                        diagnostics.error(.typeMismatch, "`\(e.name).\(name)` cannot match type `\(types.format(type, symbols: symbols))`", at: span)
                    }
                    return
                }
                constant = e.consts[name]
            default:
                break
            }
        } else {
            return
        }
        guard let constant, case .const(let c) = symbols[constant] else {
            diagnostics.error(.noMember, "`\(path.parts.joined(separator: "."))` is not a constant or a case", at: span)
            return
        }
        tables.patternReferences[currentFile, default: [:]][patID] = .constant(constant)
        checkVisibility(of: constant, name: name, at: span)
        checkAssignable(from: c.type, to: type, at: span)
        checkConstantComparison(c.type, at: span)
    }

    private func isWildcard(_ patID: PatternID) -> Bool {
        if case .wildcard = currentAST.arena[patID].kind { return true }
        return false
    }

    /// Whether the pattern, at any depth, binds `inout`.
    private func bindsInout(_ patID: PatternID) -> Bool {
        switch currentAST.arena[patID].kind {
        case .inoutBinding: return true
        case .optionalSome(let inner), .typedMember(_, _, let inner): return bindsInout(inner)
        case .tuple(let elements), .enumCase(_, let elements): return elements.contains(where: bindsInout)
        case .structPattern(_, let fields, _): return fields.contains { bindsInout($0.pattern) }
        default: return false
        }
    }

    func isInoutPattern(_ patID: PatternID) -> Bool {
        if case .inoutBinding = currentAST.arena[patID].kind { return true }
        return false
    }

    /// The pattern of `if let` and `while let`, or of their `inout` forms.
    /// `if let` opens an Optional; a lone name has nothing to open in anything else (§9).
    func checkOpens(_ pattern: PatternID, _ scrutineeType: TypeID, at span: SourceSpan) {
        var pattern = pattern
        while case .inoutBinding(let inner) = currentAST.arena[pattern].kind { pattern = inner }
        switch currentAST.arena[pattern].kind {
        case .ident, .letBinding, .wildcard:
            if case .optional = types[scrutineeType] { return }
            if scrutineeType == types.errorType || scrutineeType == types.neverType { return }
            diagnostics.error(.typeMismatch, "`if let` opens an Optional, not `\(types.format(scrutineeType, symbols: symbols))`", at: span)
        default:
            break
        }
    }

    func bindConditionPattern(_ pattern: PatternID, type: TypeID, scrutinee: ExprID) {
        let saved = inInoutPattern
        inInoutPattern = isInoutPattern(pattern)
        if inInoutPattern { checkInoutScrutinee(scrutinee) }
        bindPattern(pattern, type: type, isMutable: false)
        inInoutPattern = saved
    }

    /// §5.6: what `inout` bindings view is a mutable place.
    func checkInoutScrutinee(_ expr: ExprID) {
        let span = currentAST.arena[expr].span
        if isPlaceExpr(expr) {
            checkMutableLValue(expr, at: span)
            requireBorrowable(expr)
        } else {
            diagnostics.error(.typeMismatch, "`inout` bindings need a mutable place, not a temporary value (§5.6)", at: span)
        }
    }

    func isIrrefutablePattern(_ patID: PatternID) -> Bool {
        switch currentAST.arena[patID].kind {
        case .inoutBinding(let inner):
            return isIrrefutablePattern(inner)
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

    /// Binds the alternatives of an arm, which must bind the same names alike.
    func bindCasePatterns(_ arm: MatchArm, type: TypeID) {
        var first: [String: TypeID]? = nil
        for pattern in arm.patterns {
            inCasePattern = true
            boundByPattern = [:]
            bindPattern(pattern, type: type, isMutable: false)
            inCasePattern = false
            if let expected = first, expected != boundByPattern {
                diagnostics.error(.typeMismatch, "the alternatives of a `case` bind the same names at the same types", at: currentAST.arena[pattern].span)
            }
            first = first ?? boundByPattern
            alternativeNames = Set(boundByPattern.keys)
        }
        alternativeNames = []
    }

    private func bindCaseReference(_ name: String, _ patID: PatternID, type: TypeID, at span: SourceSpan) {
        caseReferences[currentFile, default: []].insert(patID)
        let target = unwrapOptionalIfNeeded(type)
        if case .nominal(let sym, _) = types[target], case .enum(let e) = symbols[sym],
           let index = e.cases.firstIndex(where: { $0.name == name }) {
            let found = e.cases[index]
            tables.patternReferences[currentFile, default: [:]][patID] = .enumCase(sym, index: index)
            if !found.payloads.isEmpty {
                diagnostics.error(.typeMismatch, "`.\(name)` carries a payload, which the pattern must list", at: span)
            }
            return
        }
        if lookupLocal(name) == nil, let sym = symbols[currentModule].members[name], case .const(let c) = symbols[sym] {
            tables.patternReferences[currentFile, default: [:]][patID] = .constant(sym)
            checkAssignable(from: c.type, to: type, at: span)
            checkConstantComparison(c.type, at: span)
            return
        }
        if type != types.errorType {
            diagnostics.error(.noMember, "`\(name)` is not a constant or a case: in a `case`, `let \(name)` binds (§6.2)", at: span)
        }
    }

    func checkMatchExhaustiveness(scrutineeType: TypeID, arms: [MatchArm], at span: SourceSpan) {
        checkReachableArms(scrutineeType: scrutineeType, arms: arms)
        let hasCatchAll = arms.contains { $0.isDefault }
        if hasCatchAll { return }
        let patterns = arms.filter { $0.guardExpr == nil }.flatMap(\.patterns)
        if let gap = exhaustivenessGap(type: scrutineeType, patterns: patterns) {
            diagnostics.error(.nonExhaustive, gap, at: span)
        }
    }

    /// Why the unguarded `patterns` do not cover `scrutineeType`, or `nil` if they do.
    func exhaustivenessGap(type scrutineeType: TypeID, patterns: [PatternID]) -> String? {
        if scrutineeType == types.errorType { return nil }
        let rows = patterns.map { [shape(of: $0, type: scrutineeType)] }
        if covers(rows, [scrutineeType]) { return nil }
        let name = types.format(scrutineeType, symbols: symbols)
        let heads = Set(rows.compactMap { row -> String? in
            if case .constructor(let head, _) = row[0] { return head }
            return nil
        })
        switch types[scrutineeType] {
        case .primitive(.bool):
            return "non-exhaustive `match` on `Bool`"
        case .optional:
            return "non-exhaustive `match` on Optional type `\(name)`"
        case .nominal(let sym, _):
            if case .enum(let e) = symbols[sym] {
                let missing = e.cases.map(\.name).filter { !heads.contains($0) }
                if missing.isEmpty { return "non-exhaustive `match` on enum `\(e.name)`: not every payload is covered" }
                return "non-exhaustive `match` on enum `\(e.name)`: missing case(s) \(missing.map { ".\($0)" }.joined(separator: ", "))"
            }
            fallthrough
        default:
            return "non-exhaustive `match` on `\(name)`; add a `default:` arm"
        }
    }

    /// A pattern as far as coverage is concerned.
    private indirect enum PatternShape {
        case any
        case constructor(String, [PatternShape])
        /// A literal or a constant, which covers one value of many. Two with the
        /// same key cover the same value.
        case literal(String)
    }

    /// The constructors of a type, with the types each holds; `nil` if it has no
    /// finite list of them.
    private func constructors(of type: TypeID) -> [(name: String, fields: [TypeID])]? {
        switch types[type] {
        case .primitive(.bool):
            return [("true", []), ("false", [])]
        case .optional(let inner):
            return [("none", []), ("some", [inner])]
        case .tuple(let elements):
            return [("(", elements)]
        case .nominal(let sym, let args):
            if case .enum(let e) = symbols[sym] {
                let subst = rules.buildSubstitution(params: e.genericParams, args: args)
                return e.cases.map { c in (c.name, c.payloads.map { rules.substitute($0.type, with: subst) }) }
            }
            if case .struct(let s) = symbols[sym] {
                let subst = rules.buildSubstitution(params: s.genericParams, args: args)
                return [("{", s.fields.map { rules.substitute($0.type, with: subst) })]
            }
            return nil
        case .errorSet:
            return types.errorMembers(type).map { (types.format($0, symbols: symbols), [$0]) }
        default:
            return nil
        }
    }

    private func shape(of patID: PatternID, type: TypeID) -> PatternShape {
        let unlike = PatternShape.literal("#\(patID.rawValue)")
        let cases = constructors(of: type)
        func constructor(_ name: String, _ subpatterns: [PatternID]) -> PatternShape {
            guard let found = cases?.first(where: { $0.name == name }) else { return unlike }
            return .constructor(name, found.fields.enumerated().map { index, field in
                index < subpatterns.count ? shape(of: subpatterns[index], type: field) : .any
            })
        }
        var isOptional = false
        if case .optional = types[type] { isOptional = true }
        switch currentAST.arena[patID].kind {
        case .ident(let name) where caseReferences[currentFile]?.contains(patID) == true:
            if let found = cases, found.contains(where: { $0.name == name }) { return constructor(name, []) }
            // A named constant's value may change, so it covers nothing (§6.2).
            return unlike
        case .wildcard:
            return .any
        case .ident, .letBinding:
            return .any
        case .optionalSome(let inner):
            guard case .optional(let wrapped) = types[type] else { return unlike }
            return .constructor("some", [shape(of: inner, type: wrapped)])
        case .inoutBinding(let inner):
            if case .ident = currentAST.arena[inner].kind { return .any }
            return shape(of: inner, type: type)
        case .boolLiteral(let value):
            return constructor(value ? "true" : "false", [])
        case .nilLiteral:
            return constructor("none", [])
        case .enumCase(let name, let subpatterns):
            return constructor(name, subpatterns)
        case .typedMember(_, _, let sub):
            guard let member = catchTypes[currentFile]?[patID] else { return unlike }
            // Over a single error type the set has no other members.
            if member == type { return shape(of: sub, type: type) }
            return constructor(types.format(member, symbols: symbols), [sub])
        case .path(let path):
            // An associated constant covers nothing either.
            if path.parts.count == 2, let owner = symbols[currentModule].members[path.parts[0]],
               case .struct(let shape) = symbols[owner], shape.consts[path.parts[1]] != nil {
                return unlike
            }
            return path.parts.last.map { constructor($0, []) } ?? unlike
        case .tuple(let subpatterns):
            return constructor("(", subpatterns)
        case .structPattern(_, let fields, _):
            guard case .nominal(let sym, _) = types[type], case .struct(let s) = symbols[sym],
                  let found = cases?.first else { return unlike }
            return .constructor("{", zip(s.fields, found.fields).map { info, fieldType in
                fields.first { $0.name == info.name }.map { shape(of: $0.pattern, type: fieldType) } ?? .any
            })
        case .intLiteral(let text, let isNegative):
            let digits = text.filter { $0 != "_" }
            var value: UInt64? = UInt64(digits)
            for (prefix, radix) in [("0x", 16), ("0o", 8), ("0b", 2)] where digits.hasPrefix(prefix) {
                value = UInt64(digits.dropFirst(2), radix: radix)
            }
            // A value too large to work out here still matches its own spelling.
            return value.map { .literal("\(isNegative && $0 != 0 ? "-" : "")\($0)") }
                ?? .literal("\(isNegative ? "-" : "")\(decimalDigits(digits))")
        case .floatLiteral(let text):
            // `0.0` and `-0.0` compare equal.
            return Double(text.filter { $0 != "_" }).map { .literal("f\($0 == 0 ? 0 : $0)") } ?? unlike
        case .stringLiteral(let text):
            return .literal("s\(literalBytes(text))")
        case .byteCharLiteral(let text):
            let bytes = literalBytes(text)
            return bytes.count == 1 ? .literal("\(bytes[0])") : unlike
        default:
            return unlike
        }
    }

    /// A literal of any size, written in decimal.
    private func decimalDigits(_ literal: String) -> String {
        var text = literal.filter { $0 != "_" }.lowercased()[...]
        var radix = 10
        for (prefix, base) in [("0x", 16), ("0b", 2), ("0o", 8)] where text.hasPrefix(prefix) {
            text = text.dropFirst(2)
            radix = base
        }
        var digits = [0]  // Least significant first.
        for character in text {
            guard var carry = character.hexDigitValue else { return String(text) }
            for index in digits.indices {
                let value = digits[index] * radix + carry
                digits[index] = value % 10
                carry = value / 10
            }
            while carry > 0 {
                digits.append(carry % 10)
                carry /= 10
            }
        }
        return digits.reversed().map(String.init).joined()
    }

    /// The bytes a string or byte literal stands for.
    private func literalBytes(_ raw: String) -> [UInt8] {
        var text = Array(raw.utf8)
        if text.first == UInt8(ascii: "b") { text.removeFirst() }
        if text.count >= 2 { text = Array(text.dropFirst().dropLast()) }
        var out: [UInt8] = [], i = 0
        while i < text.count {
            guard text[i] == UInt8(ascii: "\\"), i + 1 < text.count else {
                out.append(text[i])
                i += 1
                continue
            }
            let code = text[i + 1]
            i += 2
            switch code {
            case UInt8(ascii: "n"): out.append(10)
            case UInt8(ascii: "r"): out.append(13)
            case UInt8(ascii: "t"): out.append(9)
            case UInt8(ascii: "0"): out.append(0)
            case UInt8(ascii: "x") where i + 1 < text.count:
                out.append(UInt8(String(decoding: text[i..<i + 2], as: UTF8.self), radix: 16) ?? 0)
                i += 2
            case UInt8(ascii: "u"):
                let start = i + 1
                while i < text.count && text[i] != UInt8(ascii: "}") { i += 1 }
                if start <= i, let value = UInt32(String(decoding: text[start..<i], as: UTF8.self), radix: 16),
                   let scalar = Unicode.Scalar(value) {
                    out += Array(String(Character(scalar)).utf8)
                }
                i += 1
            default: out.append(code)
            }
        }
        return out
    }

    /// A literal is not wrapped: `case 3?:` is the pattern (§9).
    private func requireUnwrapped(_ type: TypeID, at span: SourceSpan) {
        if case .optional = types[type] {
            diagnostics.error(.typeMismatch, "a literal is not a pattern of `\(types.format(type, symbols: symbols))`: write it with a `?` (§9)", at: span)
        }
    }

    /// Whether the patterns `before` already take all that `pattern` would.
    func isCovered(_ pattern: PatternID, by before: [PatternID], type: TypeID) -> Bool {
        type != types.errorType && !matchesMore([shape(of: pattern, type: type)], than: before.map { [shape(of: $0, type: type)] }, [type])
    }

    /// An arm that the unguarded arms before it cover can never be taken (§6.2).
    private func checkReachableArms(scrutineeType: TypeID, arms: [MatchArm]) {
        if scrutineeType == types.errorType { return }
        var before: [[PatternShape]] = []
        for arm in arms {
            let rows = arm.isDefault ? [[PatternShape.any]] : arm.patterns.map { [shape(of: $0, type: scrutineeType)] }
            if !rows.isEmpty, rows.allSatisfy({ !matchesMore($0, than: before, [scrutineeType]) }) {
                diagnostics.error(.unreachable, "the arms above cover this one, so it can never be taken (§6.2)", at: arm.span)
            } else if rows.indices.contains(where: { !matchesMore(rows[$0], than: Array(rows[..<$0]), [scrutineeType]) }) {
                diagnostics.error(.unreachable, "an alternative before this one covers it (§6.2)", at: arm.span)
            }
            if arm.guardExpr == nil { before += rows }
        }
    }

    /// Whether some value matches `row` and none of `rows`.
    private func matchesMore(_ row: [PatternShape], than rows: [[PatternShape]], _ column: [TypeID]) -> Bool {
        guard let type = column.first, let head = row.first else { return rows.isEmpty }
        let rest = Array(column.dropFirst()), tail = Array(row.dropFirst())
        let cases = constructors(of: type)
        func under(_ name: String, _ count: Int) -> [[PatternShape]] {
            rows.compactMap { other in
                switch other[0] {
                case .constructor(name, let fields): return fields + other.dropFirst()
                case .any: return Array(repeating: .any, count: count) + other.dropFirst()
                default: return nil
                }
            }
        }
        let anyRows = rows.compactMap { other -> [PatternShape]? in
            if case .any = other[0] { return Array(other.dropFirst()) }
            return nil
        }
        switch head {
        case .constructor(let name, let fields):
            guard let found = cases?.first(where: { $0.name == name }) else { return true }
            return matchesMore(fields + tail, than: under(name, fields.count), found.fields + rest)
        case .literal(let key):
            // It adds nothing where the rows cover every value.
            if cases != nil, !matchesMore([.any] + tail, than: rows, column) { return false }
            let same = rows.compactMap { other -> [PatternShape]? in
                switch other[0] {
                case .literal(key), .any: return Array(other.dropFirst())
                default: return nil
                }
            }
            return matchesMore(tail, than: same, rest)
        case .any:
            let heads = Set(rows.compactMap { other -> String? in
                if case .constructor(let name, _) = other[0] { return name }
                return nil
            })
            if let cases, cases.allSatisfy({ heads.contains($0.name) }) {
                return cases.contains { c in
                    matchesMore(Array(repeating: .any, count: c.fields.count) + tail, than: under(c.name, c.fields.count), c.fields + rest)
                }
            }
            return matchesMore(tail, than: anyRows, rest)
        }
    }

    /// Whether every row of values of the types `column` matches some row of patterns.
    private func covers(_ rows: [[PatternShape]], _ column: [TypeID]) -> Bool {
        guard let type = column.first else { return !rows.isEmpty }
        let rest = Array(column.dropFirst())
        let heads = Set(rows.compactMap { row -> String? in
            if case .constructor(let head, _) = row[0] { return head }
            return nil
        })
        if let cases = constructors(of: type), cases.allSatisfy({ heads.contains($0.name) }) {
            return cases.allSatisfy { c in
                let narrowed = rows.compactMap { row -> [PatternShape]? in
                    switch row[0] {
                    case .constructor(c.name, let fields): return fields + row.dropFirst()
                    case .any: return Array(repeating: .any, count: c.fields.count) + row.dropFirst()
                    default: return nil
                    }
                }
                return covers(narrowed, c.fields + rest)
            }
        }
        // An enum without cases needs no arm.
        if constructors(of: type)?.isEmpty == true { return true }
        let others = rows.compactMap { row -> [PatternShape]? in
            if case .any = row[0] { return Array(row.dropFirst()) }
            return nil
        }
        return covers(others, rest)
    }
}
