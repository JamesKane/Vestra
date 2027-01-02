import VestraCore
import VestraDiagnostics
import VestraSyntax

// Member lookup, built-in members included.
extension TypeChecker {
    func lookupMember(on baseTy: TypeID, name: String, exprID: ExprID, at span: SourceSpan) -> TypeID {
        switch types[baseTy] {
        case .module(let modID):
            let mod = symbols[modID]
            guard let sym = mod.members[name] else {
                diagnostics.error(.noMember, "module `\(mod.fullName)` has no member `\(name)`", at: span)
                return types.errorType
            }
            checkVisibility(of: sym, name: name, at: span)
            return valueTypeOfSymbol(sym, exprID: exprID)

        case .metatype(let inner):
            return lookupStaticMember(on: inner, name: name, exprID: exprID, at: span)

        case .function(let traits, _, _, _, _, _, _, _) where traits.contains(.pointer) && name == "address":
            return types.uintType

        case .primitive(let p):
            if p.isNumeric {
                if name == "to" || name == "toWrapping" || name == "toChecked" || name == "toSaturating" {
                    pendingBuiltinCalls[exprID] = .numericConvert(targetType: nil)
                    return types.function(returnType: types.errorType)
                }
            }
            if (p == .float32 || p == .float64) && name == "mulAdd" {
                return types.function(isNoPanic: true, params: [FnParamType(mode: .read, type: baseTy), FnParamType(mode: .read, type: baseTy)], returnType: baseTy)
            }
            if p.isInteger {
                if name == "addingChecked" || name == "subtractingChecked" || name == "multiplyingChecked" {
                    return types.function(
                        isNoPanic: true,
                        params: [FnParamType(mode: .read, type: baseTy)],
                        returnType: types.intern(.tuple([baseTy, types.boolType]))
                    )
                }
                if name == "addingSaturating" || name == "subtractingSaturating" || name == "multiplyingSaturating" {
                    return types.function(isNoPanic: true, params: [FnParamType(mode: .read, type: baseTy)], returnType: baseTy)
                }
                if name == "dividingChecked" || name == "remainderChecked" {
                    return types.function(
                        isNoPanic: true,
                        params: [FnParamType(mode: .read, type: baseTy)],
                        returnType: types.optional(baseTy)
                    )
                }
                // §4.1: counts of bits, and the bytes in the other order.
                if name == "countOnes" || name == "leadingZeros" || name == "trailingZeros" { return types.intType }
                if name == "byteSwapped" && p != .int8 && p != .uint8 { return baseTy }
                if name == "shiftedWrapping" {
                    return types.function(
                        isNoPanic: true,
                        params: [FnParamType(mode: .read, type: types.intType)],
                        returnType: baseTy
                    )
                }
            }
            if p == .strConst && name == "str" {
                return types.function(isNoPanic: true, returnType: types.strType)
            }
            if p == .str || p == .strConst {
                if name == "count" { return types.intType }
                if name == "bytes" {
                    return types.function(isNoPanic: true, returnType: types.intern(.nominal(symbols.spanSym, [.type(types.intern(.primitive(.uint8)))])))
                }
            }
            if p == .str && name == "baseAddress" {
                return types.uintType
            }
            if let mSym = symbols.primitiveMethods[p]?[name], case .func(let f) = symbols[mSym] {
                checkVisibility(of: mSym, name: name, at: span)
                calleeFuncSymbol[exprID] = mSym
                return funcType(of: f, subst: [:])
            }
            if let standard = standardMember(name, of: baseTy, exprID: exprID, at: span) { return standard }
            diagnostics.error(.noMember, "type `\(p.rawValue)` has no member `\(name)`", at: span)
            return types.errorType

        case .array(let elem, let count):
            // §11: lane-wise comparisons and reductions of numeric arrays.
            if types.isNumeric(elem) {
                let laneWise = ["laneEq", "laneNe", "laneLt", "laneLe", "laneGt", "laneGe", "sum", "min", "max",
                                "addingSaturating", "subtractingSaturating", "shiftedWrapping", "mulAdd", "shuffle"]
                if laneWise.contains(name) { requireNoLanes(at: span) }
                if ["laneEq", "laneNe", "laneLt", "laneLe", "laneGt", "laneGe"].contains(name) {
                    return types.function(
                        isNoPanic: true,
                        params: [FnParamType(mode: .read, type: baseTy)],
                        returnType: types.array(element: types.boolType, count: count))
                }
                if ["sum", "min", "max"].contains(name) {
                    // §11: a least or greatest lane needs a lane, judged at each
                    // instantiation where the count is a parameter.
                    if name != "sum" {
                        if count.asInt == 0 { diagnostics.error(.typeMismatch, "`.\(name)()` needs at least one lane (§11)", at: span) }
                        if case .param(let parameter) = count { lanesNeeded.insert(parameter) }
                    }
                    return types.function(isNoPanic: true, returnType: elem)
                }
                if (name == "addingSaturating" || name == "subtractingSaturating") && types.isInteger(elem) {
                    return types.function(isNoPanic: true, params: [FnParamType(mode: .read, type: baseTy)], returnType: baseTy)
                }
                if name == "shiftedWrapping" && types.isInteger(elem) {
                    return types.function(isNoPanic: true, params: [FnParamType(mode: .read, type: baseTy)], returnType: baseTy)
                }
                if name == "mulAdd" && types.isFloat(elem) {
                    return types.function(isNoPanic: true, params: [FnParamType(mode: .read, type: baseTy), FnParamType(mode: .read, type: baseTy)], returnType: baseTy)
                }
            }
            if name == "shuffle" && types.isNumeric(elem) {
                pendingBuiltinCalls[exprID] = .shuffle(element: elem, lanes: count)
                return types.function(returnType: types.errorType)
            }
            if case .member(let base, _) = currentAST.arena[exprID].kind, case .arrayLiteral(let parts) = currentAST.arena[base].kind, parts.isEmpty {
                diagnostics.error(.typeMismatch, "nothing gives the type of the elements of `[]`: bind it first, as `let a: [0]Int = []` (§11)", at: span)
                return types.errorType
            }
            switch name {
            case "count": return types.intType
            case "span":
                return types.function(isNoPanic: true, returnType: types.intern(.nominal(symbols.spanSym, [.type(elem)])))
            case "mutSpan":
                return types.function(isNoPanic: true, returnType: types.intern(.nominal(symbols.mutSpanSym, [.type(elem)])))
            default:
                if let standard = standardMember(name, of: baseTy, exprID: exprID, at: span) { return standard }
                diagnostics.error(.noMember, "array type has no member `\(name)`", at: span)
                return types.errorType
            }

        // A tuple has the methods of the standard protocols its elements give it, and
        // an `fn` pointer is `Clone` (§7.3, §10).
        case .tuple, .function:
            if let standard = standardMember(name, of: baseTy, exprID: exprID, at: span) { return standard }
            diagnostics.error(.noMember, "type `\(types.format(baseTy, symbols: symbols))` has no member `\(name)`", at: span)
            return types.errorType

        case .optional(let inner):
            switch name {
            case "take":
                return types.function(isNoPanic: true, returnType: types.optional(inner))
            case "put":
                return types.function(params: [FnParamType(mode: .sink, type: inner)], returnType: types.unitType)
            case "replace":
                return types.function(isNoPanic: true, params: [FnParamType(mode: .sink, type: inner)], returnType: types.optional(inner))
            case "isNil":
                return types.boolType
            default:
                if let standard = standardMember(name, of: baseTy, exprID: exprID, at: span) { return standard }
                diagnostics.error(.noMember, "optional type has no member `\(name)`", at: span)
                return types.errorType
            }

        case .nominal(let sym, let args):
            if name == "asFunction", sym == symbols.ptrSym, case .type(let element) = args.first,
               element == types.intern(.primitive(.uint8)) {
                pendingBuiltinCalls[exprID] = .asFunction
                return types.function(returnType: types.errorType)
            }
            // Built-in reflection & memory types
            if sym == symbols.typeSym {
                switch name {
                case "kind": return types.intern(.nominal(symbols.typeKindSym, []))
                case "name": return types.strConstType
                // What `find` compares (§13.4).
                case "signature" where build.opensImages && symbols[currentModule].fullName == "image": return types.strConstType
                case "element": return types.intern(.nominal(symbols.typeSym, []))
                case "members": return types.intern(.nominal(symbols.spanSym, [.type(types.intern(.nominal(symbols.typeSym, [])))]))
                case "field":
                    return types.function(
                        params: [FnParamType(mode: .read, type: types.strConstType)],
                        returnType: types.intern(.nominal(symbols.fieldSym, [])))
                case "fields": return types.intern(.nominal(symbols.spanSym, [.type(types.intern(.nominal(symbols.fieldSym, [])))]))
                case "cases": return types.intern(.nominal(symbols.spanSym, [.type(types.intern(.nominal(symbols.caseSym, [])))]))
                case "count", "size", "alignment": return types.intType
                default: break
                }
            }
            if sym == symbols.fieldSym {
                switch name {
                case "name": return types.strConstType
                case "type": return types.intern(.nominal(symbols.typeSym, []))
                case "offset", "size", "bitOffset", "bitSize": return types.intType
                default: break
                }
            }
            if sym == symbols.caseSym {
                switch name {
                case "name": return types.strConstType
                case "fields": return types.intern(.nominal(symbols.spanSym, [.type(types.intern(.nominal(symbols.fieldSym, [])))]))
                default: break
                }
            }
            if sym == symbols.cfgSym {
                switch name {
                case "arch": return types.intern(.nominal(symbols.cfgArchSym, []))
                case "os": return types.intern(.nominal(symbols.cfgOsSym, []))
                case "endian": return types.intern(.nominal(symbols.cfgEndianSym, []))
                case "pointerBits": return types.intType
                case "profile": return types.intern(.nominal(symbols.cfgProfileSym, []))
                case "has":
                    return types.function(params: [FnParamType(mode: .read, type: types.strConstType)], returnType: types.boolType)
                case "option":
                    return types.function(params: [FnParamType(mode: .read, type: types.strConstType)], returnType: types.strConstType)
                default: break
                }
            }
            if sym == symbols.ptrSym || sym == symbols.mutPtrSym {
                let elemTy = args.first.flatMap { if case .type(let t) = $0 { return t } else { return nil } } ?? types.errorType
                if ["load", "store", "initialize", "take", "loadUnaligned", "storeUnaligned"].contains(name), let at = currentAST.arena[exprID].span as SourceSpan? {
                    checkPointerElement(elemTy, operation: "`\(name)`", at: at)
                }
                if name == "address" {
                    return types.uintType
                }
                if (name == "loadUnaligned" || name == "storeUnaligned") && elemTy != types.errorType
                    && !rules.conforms(elemTy, to: symbols.trivialProtoSym, typeParamBounds: typeParamBounds) {
                    diagnostics.error(.typeMismatch, "`\(name)` needs a `Trivial` element (§12.1)", at: currentAST.arena[exprID].span)
                }
                if name == "loadUnaligned" {
                    pendingBuiltinCalls[exprID] = .rawMemoryOp(params: [], returnType: elemTy, opName: "`loadUnaligned`")
                    return types.function(returnType: elemTy)
                }
                if name == "storeUnaligned" && sym == symbols.mutPtrSym {
                    let ps = [FnParamType(mode: .sink, type: elemTy)]
                    pendingBuiltinCalls[exprID] = .rawMemoryOp(params: ps, returnType: types.unitType, opName: "`storeUnaligned`")
                    return types.function(params: ps, returnType: types.unitType)
                }
                if name == "offset" || name == "byteOffset" {
                    let ps = [FnParamType(mode: .read, type: types.intType)]
                    pendingBuiltinCalls[exprID] = .rawMemoryOp(params: ps, returnType: baseTy, opName: "`\(name)`")
                    return types.function(params: ps, returnType: baseTy)
                }
                if name == "cast" {
                    pendingBuiltinCalls[exprID] = .ptrCast(ptrSym: sym)
                    return types.function(returnType: types.errorType)
                }
                if name == "load" {
                    pendingBuiltinCalls[exprID] = .rawMemoryOp(params: [], returnType: elemTy, opName: "`load`")
                    return types.function(returnType: elemTy)
                }
                if sym == symbols.mutPtrSym {
                    if name == "store" {
                        let ps = [FnParamType(mode: .sink, type: elemTy)]
                        pendingBuiltinCalls[exprID] = .rawMemoryOp(params: ps, returnType: types.unitType, opName: "`store`")
                        return types.function(params: ps, returnType: types.unitType)
                    }
                    if name == "initialize" {
                        let ps = [FnParamType(mode: .sink, type: elemTy)]
                        pendingBuiltinCalls[exprID] = .rawMemoryOp(params: ps, returnType: types.unitType, opName: "`initialize`")
                        return types.function(params: ps, returnType: types.unitType)
                    }
                    if name == "take" {
                        pendingBuiltinCalls[exprID] = .rawMemoryOp(params: [], returnType: elemTy, opName: "`take`")
                        return types.function(returnType: elemTy)
                    }
                }
            }
            if sym == symbols.spanSym || sym == symbols.mutSpanSym {
                let elemTy = args.first.flatMap { if case .type(let t) = $0 { return t } else { return nil } } ?? types.errorType
                // §5.3: reached where it cannot be written, a `MutSpan` is a
                // `Span`, and what it hands out is a `Span`'s.
                var sym = sym, baseTy = baseTy
                if sym == symbols.mutSpanSym && ["pointer", "slice", "split"].contains(name),
                   case .member(let receiver, _) = currentAST.arena[exprID].kind, !isWritableView(receiver) {
                    sym = symbols.spanSym
                    baseTy = types.intern(.nominal(sym, args))
                    exprTypes[currentFile, default: [:]][receiver] = baseTy
                }
                // §4.2: reinterpret bytes of a buffer.
                if name == "loadAs" && elemTy == types.intern(.primitive(.uint8)) {
                    pendingBuiltinCalls[exprID] = .loadAs
                    return types.function(returnType: types.errorType)
                }
                if name == "withElement" || (name == "withMutElement" && sym == symbols.mutSpanSym) {
                    let (accessor, f) = elementAccessor(of: elemTy, span: baseTy, mutable: name == "withMutElement")
                    calleeFuncSymbol[exprID] = accessor
                    pendingGenericFunc[exprID] = (accessor, [])
                    return funcType(of: f, subst: [:])
                }
                if name == "count" { return types.intType }
                if name == "baseAddress" { return types.uintType }
                if name == "pointer" {
                    let ptrSym = sym == symbols.mutSpanSym ? symbols.mutPtrSym : symbols.ptrSym
                    return types.intern(.nominal(ptrSym, [.type(elemTy)]))
                }
                if name == "get" {
                    return types.function(isNoPanic: true, params: [FnParamType(mode: .read, type: types.intType)], returnType: types.optional(elemTy))
                }
                if name == "slice" {
                    let bound = FnParamType(mode: .read, type: types.intType)
                    return types.function(isNoPanic: true, params: [bound, bound], returnType: types.optional(baseTy))
                }
                if name == "split" {
                    return types.function(params: [FnParamType(mode: .read, type: types.intType)], returnType: types.intern(.tuple([baseTy, baseTy])))
                }
                if name == "chunks", sym == symbols.mutSpanSym {
                    return types.function(params: [FnParamType(mode: .read, type: types.intType)], returnType: types.intern(.nominal(symbols.mutChunksSym, [.type(elemTy)])))
                }
            }
            if sym == symbols.mutChunksSym, case .type(let elemTy) = args.first, name == "next" {
                let piece = types.intern(.nominal(symbols.mutSpanSym, [.type(elemTy)]))
                return types.function(isNoPanic: true, returnType: types.optional(piece))
            }
            if sym == symbols.rawCellSym, case .type(let inner) = args.first {
                if name == "unwrap" {
                    return types.function(isNoPanic: true, returnType: inner)
                }
                if name == "ptr" {
                    return types.function(isNoPanic: true, returnType: types.intern(.nominal(symbols.mutPtrSym, [.type(inner)])))
                }
            }
            if sym == symbols.atomicSym, case .type(let inner) = args.first,
               let opTy = lookupAtomicOp(on: inner, name: name, exprID: exprID) {
                return opTy
            }

            switch symbols[sym] {
            case .struct(let s):
                let subst = rules.buildSubstitution(params: s.genericParams, args: args)
                if let field = s.fields.first(where: { $0.name == name }) {
                    if !rules.isAccessible(
                        visibility: field.visibility,
                        declFileID: field.declFileID,
                        declModuleID: field.declModuleID,
                        fromFile: currentFile,
                        fromModule: currentModule
                    ) {
                        diagnostics.error(.notVisible, "field `\(name)` of `\(s.name)` is \(field.visibility.rawValue) and not visible here", at: span)
                    }
                    return rules.substitute(field.type, with: subst)
                }
                if let mSym = s.methods[name], case .func(let f) = symbols[mSym] {
                    checkVisibility(of: mSym, name: name, at: span)
                    calleeFuncSymbol[exprID] = mSym
                    requireExtensionBounds(f, subst, name: name, at: span, method: mSym)
                    if !f.genericParams.isEmpty {
                        pendingGenericFunc[exprID] = (mSym, args)
                    }
                    return funcType(of: f, subst: subst)
                }
                if let adopted = adoptedMember(name, of: baseTy, isStatic: false, exprID: exprID, at: span) { return adopted }
                if let standard = standardMember(name, of: baseTy, exprID: exprID, at: span) { return standard }
                diagnostics.error(.noMember, "type `\(s.name)` has no member `\(name)`", at: span)
                return types.errorType

            case .enum(let e):
                let subst = rules.buildSubstitution(params: e.genericParams, args: args)
                if let mSym = e.methods[name], case .func(let f) = symbols[mSym] {
                    checkVisibility(of: mSym, name: name, at: span)
                    calleeFuncSymbol[exprID] = mSym
                    requireExtensionBounds(f, subst, name: name, at: span, method: mSym)
                    if !f.genericParams.isEmpty {
                        pendingGenericFunc[exprID] = (mSym, args)
                    }
                    return funcType(of: f, subst: subst)
                }
                if name == "mapError", sym == symbols.resultSym, args.count == 2,
                   case .type(let value) = args[0], case .type(let error) = args[1] {
                    if case .errorSet = types[error] {
                        diagnostics.error(.typeMismatch, "`mapError` needs a `Result` with a single error type; for a set use `do`/`catch` (§9)", at: span)
                    } else if isErrorSetParam(error) {
                        diagnostics.error(.typeMismatch, "`mapError` needs a `Result` with a single error type, and `\(types.format(error, symbols: symbols))` may be a set (§9)", at: span)
                    }
                    let (mapper, f) = errorMapper(value: value, error: error)
                    calleeFuncSymbol[exprID] = mapper
                    pendingGenericFunc[exprID] = (mapper, [])
                    return funcType(of: f, subst: [:])
                }
                if name == "rawValue", let raw = e.rawType { return raw }
                if let adopted = adoptedMember(name, of: baseTy, isStatic: false, exprID: exprID, at: span) { return adopted }
                if let standard = standardMember(name, of: baseTy, exprID: exprID, at: span) { return standard }
                diagnostics.error(.noMember, "enum `\(e.name)` has no member `\(name)`", at: span)
                return types.errorType

            default:
                // Within a protocol, `Self` has what the protocol states (§7.3).
                if case .protocol = symbols[sym], baseTy == currentSelfType,
                   let methodTy = lookupProtocolMethod(in: [baseTy], selfType: baseTy, name: name, exprID: exprID, at: span) {
                    return methodTy
                }
                diagnostics.error(.noMember, "type `\(types.format(baseTy, symbols: symbols))` has no member `\(name)`", at: span)
                return types.errorType
            }

        case .typeParam(let tpSym):
            if let bounds = typeParamBounds[tpSym],
               let methodTy = lookupProtocolMethod(in: bounds, selfType: baseTy, name: name, exprID: exprID, at: span) {
                return methodTy
            }
            diagnostics.error(.noMember, "type parameter `\(symbols.name(of: tpSym))` has no member `\(name)`", at: span)
            return types.errorType

        case .assocType(_, let protoSym, let member):
            var bounds = rules.projectionBounds[baseTy] ?? []
            if case .protocol(let p) = symbols[protoSym] { bounds += p.assocTypes[member] ?? [] }
            if let methodTy = lookupProtocolMethod(in: bounds, selfType: baseTy, name: name, exprID: exprID, at: span) {
                return methodTy
            }
            diagnostics.error(.noMember, "type `\(types.format(baseTy, symbols: symbols))` has no member `\(name)`", at: span)
            return types.errorType

        case .someBound(let bounds, _), .dynBound(let bounds):
            if let methodTy = lookupProtocolMethod(in: bounds, selfType: baseTy, name: name, exprID: exprID, at: span) {
                // §7.3: what is behind a `dyn` is borrowed, and its type is not known.
                if case .dynBound = types[baseTy], let symbol = calleeFuncSymbol[exprID], case .func(let f) = symbols[symbol] {
                    if f.receiverMode == .sink {
                        diagnostics.error(.typeMismatch, "the `sink` method `\(name)` cannot be called through `dyn` (§7.3)", at: span)
                    } else if f.isStatic {
                        diagnostics.error(.typeMismatch, "the `static` member `\(name)` cannot be called through `dyn` (§7.3)", at: span)
                    }
                }
                return methodTy
            }
            diagnostics.error(.noMember, "type `\(types.format(baseTy, symbols: symbols))` has no member `\(name)`", at: span)
            return types.errorType

        default:
            diagnostics.error(.noMember, "type `\(types.format(baseTy, symbols: symbols))` has no member `\(name)`", at: span)
            return types.errorType
        }
    }

    func lookupProtocolMethod(
        in bounds: [TypeID],
        selfType: TypeID,
        name: String,
        exprID: ExprID,
        at span: SourceSpan
    ) -> TypeID? {
        for b in bounds {
            guard case .nominal(let protoSym, _) = types[b],
                  case .protocol(let proto) = symbols[protoSym] else { continue }
            if let mSym = proto.methods[name], case .func(let f) = symbols[mSym] {
                calleeFuncSymbol[exprID] = mSym
                if !f.genericParams.isEmpty { pendingGenericFunc[exprID] = (mSym, []) }
                let protoSelf = nominalSelfType(symID: protoSym, genericParams: proto.genericParams)
                // Substitute protocol's Self with the concrete receiver type (e.g. `S` in `S.Item`).
                let rawFnTy = funcType(of: f, subst: [:])
                // The bound says what the protocol's own parameters are.
                return rules.substitute(replaceProtocolSelf(rawFnTy, protoSelf: protoSelf, with: selfType), with: arguments(proto, b))
            }
            let supers = proto.superProtocols.map { rules.substitute($0, with: arguments(proto, b)) }
            if let superTy = lookupProtocolMethod(in: supers, selfType: selfType, name: name, exprID: exprID, at: span) {
                return superTy
            }
        }
        return nil
    }

    private func arguments(_ proto: ProtocolSymbol, _ bound: TypeID) -> [SymbolID: TypeArg] {
        guard case .nominal(_, let args) = types[bound] else { return [:] }
        let positional = args.filter { if case .pin = $0 { return false }; return true }
        return rules.buildSubstitution(params: proto.genericParams, args: positional)
    }

    func replaceProtocolSelf(row: [CapEntry], protoSelf: TypeID, with replacement: TypeID) -> [CapEntry] {
        CapEntry.row(row.flatMap { entry -> [CapEntry] in
            guard case .assocType(let base, let pSym, let name) = types[entry.cap] else { return [entry] }
            let newBase = replaceProtocolSelf(base, protoSelf: protoSelf, with: replacement)
            if let bound = rules.resolveAssocRow(on: newBase, protocolSym: pSym, name: name) { return bound }
            if case .row(let pinned) = pinnedMember(of: newBase, protocolSym: pSym, name: name) { return pinned }
            return [CapEntry(cap: types.intern(.assocType(base: newBase, protocolSym: pSym, name: name)), isInout: entry.isInout)]
        })
    }

    func replaceProtocolSelf(_ ty: TypeID, protoSelf: TypeID, with replacement: TypeID) -> TypeID {
        if ty == protoSelf { return replacement }
        switch types[ty] {
        case .assocType(let base, let pSym, let name):
            let newBase = replaceProtocolSelf(base, protoSelf: protoSelf, with: replacement)
            if let resolved = rules.resolveAssocType(on: newBase, protocolSym: pSym, name: name) {
                return resolved
            }
            switch pinnedMember(of: newBase, protocolSym: pSym, name: name) {
            case .type(let pinned): return pinned
            case .errors(let members): return types.errorSet(members) ?? types.neverType
            default: break
            }
            if let members = rules.resolveAssocSet(on: newBase, protocolSym: pSym, name: name) {
                return types.errorSet(members) ?? types.neverType
            }
            let still = types.intern(.assocType(base: newBase, protocolSym: pSym, name: name))
            return rules.projectionPins[still] ?? still
        case .nominal(let symbol, let args) where !args.isEmpty:
            // `Span[Self]`, `Result[Self, E]` and the like.
            func replaced(_ type: TypeID) -> TypeID { replaceProtocolSelf(type, protoSelf: protoSelf, with: replacement) }
            return types.intern(.nominal(symbol, args.map { arg in
                switch arg {
                case .type(let t): return .type(replaced(t))
                case .errors(let members): return .errors(types.errorMembers(types.errorSet(members.map(replaced))))
                default: return arg
                }
            }))
        case .errorSet(let members):
            return types.errorSet(members.map { replaceProtocolSelf($0, protoSelf: protoSelf, with: replacement) }) ?? types.neverType
        case .optional(let inner):
            return types.optional(replaceProtocolSelf(inner, protoSelf: protoSelf, with: replacement))
        case .array(let elem, let count):
            return types.array(element: replaceProtocolSelf(elem, protoSelf: protoSelf, with: replacement), count: count)
        case .tuple(let es):
            return types.intern(.tuple(es.map { replaceProtocolSelf($0, protoSelf: protoSelf, with: replacement) }))
        case .function(let s, let np, let ne, let br, let ps, let cs, let th, let r):
            return types.function(
                traits: s,
                isNoPanic: np,
                isNonescaping: ne,
                brands: br,
                params: ps.map { FnParamType(mode: $0.mode, type: replaceProtocolSelf($0.type, protoSelf: protoSelf, with: replacement)) },
                capabilities: replaceProtocolSelf(row: cs, protoSelf: protoSelf, with: replacement),
                throwsType: th.map { replaceProtocolSelf($0, protoSelf: protoSelf, with: replacement) },
                returnType: replaceProtocolSelf(r, protoSelf: protoSelf, with: replacement)
            )
        default:
            return ty
        }
    }

    func lookupStaticMember(on inner: TypeID, name: String, exprID: ExprID, at span: SourceSpan) -> TypeID {
        switch types[inner] {
        // §4.4: the bytes as a `Str`, if they are well-formed UTF-8.
        case .primitive(.str) where name == "from":
            let bytes = types.intern(.nominal(symbols.spanSym, [.type(types.uint8Type)]))
            return types.function(isNoPanic: true, params: [FnParamType(mode: .read, type: bytes)], returnType: types.optional(inner))

        case .primitive(let p) where p.isInteger:
            if name == "min" || name == "max" { return inner }
            if name == "bitWidth" { return types.intType }
            diagnostics.error(.noMember, "type `\(p.rawValue)` has no static member `\(name)`", at: span)
            return types.errorType

        case .nominal(let sym, let args):
            if (sym == symbols.ptrSym || sym == symbols.mutPtrSym) && name == "fromAddress" {
                let elemTy: TypeID = (args.first.flatMap { if case .type(let t) = $0 { return t } else { return nil } }) ?? types.uint8Type
                pendingBuiltinCalls[exprID] = .ptrFromAddress(ptrSym: sym, elemType: elemTy)
                return types.function(params: [FnParamType(mode: .read, type: types.uintType)], returnType: types.intern(.nominal(sym, [.type(elemTy)])))
            }
            if (sym == symbols.spanSym || sym == symbols.mutSpanSym) && name == "raw" {
                let elemTy: TypeID = (args.first.flatMap { if case .type(let t) = $0 { return t } else { return nil } }) ?? types.errorType
                let ptrSym = (sym == symbols.mutSpanSym) ? symbols.mutPtrSym : symbols.ptrSym
                let ps = [
                    FnParamType(mode: .read, type: types.intern(.nominal(ptrSym, [.type(elemTy)]))),
                    FnParamType(mode: .read, type: types.intType),
                ]
                let ret = types.intern(.nominal(sym, [.type(elemTy)]))
                pendingBuiltinCalls[exprID] = .rawMemoryOp(params: ps, returnType: ret, opName: "`\(sym == symbols.mutSpanSym ? "MutSpan" : "Span").raw`")
                return types.function(params: ps, returnType: ret)
            }
            if (sym == symbols.spanSym || sym == symbols.mutSpanSym) && name == "of" {
                pendingBuiltinCalls[exprID] = .viewOf(isMutable: sym == symbols.mutSpanSym)
                return types.function(returnType: types.errorType)
            }
            if sym == symbols.typeSym && name == "of" {
                pendingBuiltinCalls[exprID] = .typeOf
                return types.function(returnType: types.intern(.nominal(symbols.typeSym, [])))
            }
            // A `make` that the type declares is that one; a reflective default
            // means the one the compiler writes (§10).
            let declaresMake = switch symbols[sym] {
            case .struct(let s): s.staticMethods["make"] != nil
            case .enum(let e): e.staticMethods["make"] != nil || e.cases.contains { $0.name == "make" }
            default: false
            }
            if name == "make" && inner == currentSelfType && (isInReflectiveDefault || !declaresMake) {
                if !isInReflectiveDefault {
                    diagnostics.error(
                        .typeMismatch,
                        "`Self.make` is only allowed inside a `comptime` reflective default of a protocol (§10)",
                        at: span
                    )
                }
                let fieldTy = types.intern(.nominal(symbols.fieldSym, []))
                let builderFn = types.function(
                    isNonescaping: true, params: [FnParamType(mode: .read, type: fieldTy)],
                    returnType: reflectedField ?? types.errorType
                )
                return types.function(
                    params: [FnParamType(mode: .read, type: builderFn)],
                    returnType: inner
                )
            }
            switch symbols[sym] {
            case .struct(let s):
                let subst = rules.buildSubstitution(params: s.genericParams, args: args)
                if let mSym = s.staticMethods[name], case .func(let f) = symbols[mSym] {
                    checkVisibility(of: mSym, name: name, at: span)
                    calleeFuncSymbol[exprID] = mSym
                    if args.isEmpty && !s.genericParams.isEmpty { pendingOwner[exprID] = sym }
                    if !args.isEmpty { requireExtensionBounds(f, subst, name: name, at: span, method: mSym) }
                    if !f.genericParams.isEmpty { pendingGenericFunc[exprID] = (mSym, args) }
                    return funcType(of: f, subst: subst)
                }
                if let cSym = s.consts[name] { resolveConst(cSym) }
                if let cSym = s.consts[name], case .const(let c) = symbols[cSym] {
                    checkVisibility(of: cSym, name: name, at: span)
                    return c.type
                }
                // Struct capability-as-value inside `using Cap` bodies (§8.1)
                if s.modifiers.contains(.capability) { useWhileInferring(inner) }
                if activeCapabilities[inner] != nil {
                    if let mSym = s.methods[name], case .func(let f) = symbols[mSym] {
                        checkVisibility(of: mSym, name: name, at: span)
                        calleeFuncSymbol[exprID] = mSym
                        requireExtensionBounds(f, subst, name: name, at: span, method: mSym)
                        return funcType(of: f, subst: subst)
                    }
                    if let field = s.fields.first(where: { $0.name == name }) {
                        if !rules.isAccessible(
                            visibility: field.visibility,
                            declFileID: field.declFileID,
                            declModuleID: field.declModuleID,
                            fromFile: currentFile,
                            fromModule: currentModule
                        ) {
                            diagnostics.error(.notVisible, "field `\(name)` of `\(s.name)` is \(field.visibility.rawValue) and not visible here", at: span)
                        }
                        return rules.substitute(field.type, with: subst)
                    }
                }
                if let adopted = adoptedMember(name, of: inner, isStatic: true, exprID: exprID, at: span) { return adopted }
                diagnostics.error(.noMember, "type `\(s.name)` has no static member `\(name)`", at: span)
                return types.errorType
            case .enum(let e):
                if let c = e.cases.first(where: { $0.name == name }) {
                    if c.payloads.isEmpty {
                        if args.isEmpty && !e.genericParams.isEmpty { pendingOwner[exprID] = sym }
                        return inner
                    }
                    if args.isEmpty && !e.genericParams.isEmpty { pendingOwner[exprID] = sym }
                    let subst = rules.buildSubstitution(params: e.genericParams, args: args)
                    let ps = c.payloads.map { FnParamType(mode: .sink, type: rules.substitute($0.type, with: subst)) }
                    caseLabels[exprID] = c.payloads.map(\.label)
                    let result = pendingOwner[exprID] == nil ? inner : types.intern(.nominal(sym, e.genericParams.map { parameterArgument($0) }))
                    return types.function(params: ps, returnType: result)
                }
                if let mSym = e.staticMethods[name], case .func(let f) = symbols[mSym] {
                    checkVisibility(of: mSym, name: name, at: span)
                    calleeFuncSymbol[exprID] = mSym
                    if args.isEmpty && !e.genericParams.isEmpty { pendingOwner[exprID] = sym }
                    if !f.genericParams.isEmpty { pendingGenericFunc[exprID] = (mSym, args) }
                    let subst = rules.buildSubstitution(params: e.genericParams, args: args)
                    if !args.isEmpty { requireExtensionBounds(f, subst, name: name, at: span, method: mSym) }
                    return funcType(of: f, subst: subst)
                }
                if let cSym = e.consts[name] { resolveConst(cSym) }
                if let cSym = e.consts[name], case .const(let c) = symbols[cSym] {
                    checkVisibility(of: cSym, name: name, at: span)
                    return c.type
                }
                // `E.from(raw:)` yields the case that has the value, if one does (§6.3).
                if name == "from", let raw = e.rawType {
                    return types.function(isNoPanic: true, params: [FnParamType(mode: .read, type: raw)], returnType: types.optional(inner))
                }
                diagnostics.error(.noMember, "enum `\(e.name)` has no static member `\(name)`", at: span)
                return types.errorType
            default:
                // Within a protocol, `Self` has what the protocol states (§7.3).
                if case .protocol = symbols[sym], inner == currentSelfType,
                   let methodTy = lookupProtocolMethod(in: [inner], selfType: inner, name: name, exprID: exprID, at: span),
                   let symbol = calleeFuncSymbol[exprID], case .func(let f) = symbols[symbol], f.isStatic {
                    return methodTy
                }
                diagnostics.error(.noMember, "type `\(types.format(inner, symbols: symbols))` has no static member `\(name)`", at: span)
                return types.errorType
            }

        case .typeParam, .assocType:
            // A `static` requirement is called on the parameter that stands for the type.
            var bounds: [TypeID] = []
            if case .typeParam(let param) = types[inner] { bounds = typeParamBounds[param] ?? [] }
            if case .assocType(_, let protoSym, let member) = types[inner] {
                bounds = rules.projectionBounds[inner] ?? []
                if case .protocol(let p) = symbols[protoSym] { bounds += p.assocTypes[member] ?? [] }
            }
            if let methodTy = lookupProtocolMethod(in: bounds, selfType: inner, name: name, exprID: exprID, at: span),
               let symbol = calleeFuncSymbol[exprID], case .func(let f) = symbols[symbol], f.isStatic {
                return methodTy
            }
            fallthrough

        default:
            diagnostics.error(.noMember, "type `\(types.format(inner, symbols: symbols))` has no static member `\(name)`", at: span)
            return types.errorType
        }
    }

    /// The method of a standard protocol that a built-in type, or a derived
    /// conformance, has without its being written (§7.3).
    private func standardMember(_ name: String, of type: TypeID, exprID: ExprID, at span: SourceSpan) -> TypeID? {
        let proto: SymbolID
        switch name {
        case "eq": proto = symbols.eqProtoSym
        case "compare": proto = symbols.ordProtoSym
        case "hash": proto = symbols.hashProtoSym
        case "clone": proto = symbols.cloneProtoSym
        default: return nil
        }
        guard rules.conforms(type, to: proto, typeParamBounds: typeParamBounds),
              let found = lookupProtocolMethod(in: [types.intern(.nominal(proto, []))], selfType: type, name: name, exprID: exprID, at: span),
              case .function(var traits, _, let nonescaping, let brands, let params, let row, let thrown, let result) = types[found]
        else { return nil }
        var (called, comparesFloats) = standardCalls(name, on: type)
        // `hash` calls the hasher too, which is known only at the call.
        if name == "hash" {
            hashReceivers[exprID] = called
            called.append(nil)
        }
        standardCallees[currentFile, default: [:]][exprID] = called
        if !comparesFloats, called.allSatisfy({ $0.map { $0.isBuiltin || $0.attributes.contains { $0.name == "nofp" } } ?? false }) {
            traits.insert(.nofp)
        }
        let isNoPanic = called.allSatisfy { $0.map { $0.attributes.contains { $0.name == "nopanic" } } ?? false }
        return types.function(
            traits: traits, isNoPanic: isNoPanic, isNonescaping: nonescaping, brands: brands, params: params,
            capabilities: row, throwsType: thrown, returnType: result)
    }

    /// A provided `hash` carries the promises that the parts it feeds and the
    /// `write` of its hasher allow (§7.3). Gives the callee's type at this hasher.
    func judgeProvidedHash(_ callee: ExprID, parts: [FuncSymbol?], hasher: TypeID, type: TypeID) -> TypeID {
        var write: FuncSymbol?
        if case .nominal(let sym, _) = types[hasher] {
            let written: SymbolID?
            switch symbols[sym] {
            case .struct(let s): written = s.methods["write"]
            case .enum(let e): written = e.methods["write"]
            default: written = nil
            }
            if let written, case .func(let f) = symbols[written] { write = f }
        }
        let called = parts + [write]
        standardCallees[currentFile, default: [:]][callee] = called
        guard case .function(var traits, _, let nonescaping, let brands, let params, let row, let thrown, let result) = types[type]
        else { return type }
        func all(_ name: String) -> Bool {
            called.allSatisfy { $0.map { $0.isBuiltin || $0.attributes.contains { $0.name == name } } ?? false }
        }
        if all("nofp") { traits.insert(.nofp) }
        let judged = types.function(
            traits: traits, isNoPanic: all("nopanic"), isNonescaping: nonescaping, brands: brands, params: params,
            capabilities: row, throwsType: thrown, returnType: result)
        exprTypes[currentFile]?[callee] = judged
        return judged
    }

    /// The written methods that `eq`, `compare` or `clone` on a value of `type`
    /// runs; `nil` stands for one that is not known here, which promises nothing.
    /// And whether what is provided for it works on a float itself.
    func standardCalls(_ name: String, on type: TypeID) -> (called: [FuncSymbol?], usesFloats: Bool) {
        var seen: Set<TypeID> = [], found: [FuncSymbol?] = [], usesFloats = false
        func walk(_ type: TypeID) {
            guard seen.insert(type).inserted else { return }
            switch types[type] {
            case .typeParam, .assocType, .someBound, .dynBound:
                found.append(nil)
            case .array(let element, _): walk(element)
            case .optional(let inner): walk(inner)
            case .tuple(let elements): elements.forEach(walk)
            case .nominal(let sym, let args):
                let written: SymbolID?
                let parts: [TypeID]
                let params: [GenericParamInfo]
                switch symbols[sym] {
                case .struct(let s):
                    if s.isBuiltin { return }
                    (written, parts, params) = (s.methods[name], s.fields.map(\.type), s.genericParams)
                case .enum(let e):
                    if e.isBuiltin { return }
                    (written, parts, params) = (e.methods[name], e.cases.flatMap { $0.payloads.map(\.type) }, e.genericParams)
                default:
                    found.append(nil)
                    return
                }
                if let written, case .func(let f) = symbols[written] {
                    found.append(f)
                } else {
                    let subst = rules.buildSubstitution(params: params, args: args)
                    parts.forEach { walk(rules.substitute($0, with: subst)) }
                }
            default:
                if types.isFloat(type) { usesFloats = true }
            }
        }
        walk(type)
        return (found, usesFloats)
    }

    /// A reflective default that `derive` adopted is a member of the type (§10).
    private func adoptedMember(_ name: String, of type: TypeID, isStatic: Bool, exprID: ExprID, at span: SourceSpan) -> TypeID? {
        guard case .nominal(let sym, _) = types[type] else { return nil }
        let found = symbols.conformances.keys
            .filter { key in
                guard key.target == .nominal(sym), case .protocol(let p) = symbols[key.protocolSym],
                      let adopted = p.reflectiveDefaults[name], case .func(let f) = symbols[adopted.symID] else { return false }
                return f.isStatic == isStatic && rules.conforms(type, to: key.protocolSym, typeParamBounds: typeParamBounds)
            }
            .map(\.protocolSym).sorted()
        guard let proto = found.first else { return nil }
        if found.count > 1 {
            diagnostics.error(.duplicateMember, "`\(name)` is a member of more than one protocol of `\(types.format(type, symbols: symbols))`", at: span)
        }
        return lookupProtocolMethod(in: [types.intern(.nominal(proto, []))], selfType: type, name: name, exprID: exprID, at: span)
    }

    /// A method of a generic extension exists where the extension's bounds hold (§7.2).
    func requireExtensionBounds(_ f: FuncSymbol, _ subst: [SymbolID: TypeArg], name: String, at span: SourceSpan, method: SymbolID) {
        for requirement in methodConstraints[method] ?? [] { checkRequirement(requirement, subst: subst, at: span) }
        if f.genericParams.isEmpty { checkPredicates(f.wherePredicates, in: f.declFileID, params: [], subst: subst, at: span) }
        for (param, wanted) in f.extensionArguments {
            let found: TypeID? = if case .type(let argument) = subst[param] { argument } else { nil }
            if found == wanted || found == types.errorType { continue }
            diagnostics.error(.noMember, "`\(name)` is a member only where `\(symbols.name(of: param))` is `\(types.format(wanted, symbols: symbols))` (§7.2)", at: span)
        }
        for (param, bounds) in f.extensionBounds {
            guard case .type(let argument) = subst[param] else { continue }
            for bound in bounds {
                if case .function = types[bound] {
                    let wanted = rules.substitute(bound, with: subst)
                    if isNonescapingFunction(argument) || !isAssignable(from: argument, to: wanted) {
                        diagnostics.error(.noMember, "`\(name)` needs `\(types.format(argument, symbols: symbols))` to meet the bound `\(types.format(wanted, symbols: symbols))`, which implies `Escapable` (§7.4)", at: span)
                    }
                    continue
                }
                checkPins(of: argument, against: bound, at: span)
                guard case .nominal(let proto, _) = types[bound],
                      !rules.conforms(argument, to: proto, typeParamBounds: typeParamBounds) else { continue }
                diagnostics.error(.noMember, "`\(name)` needs `\(types.format(argument, symbols: symbols))` to be `\(symbols.name(of: proto))`", at: span)
            }
        }
    }

    /// The operations of `Atomic[T]` (SPEC §12.2). `nil` if `T` has no such operation.
    private func lookupAtomicOp(on elem: TypeID, name: String, exprID: ExprID) -> TypeID? {
        let order = types.intern(.nominal(symbols.memoryOrderSym, []))
        let isInteger: Bool
        if case .primitive(let p) = types[elem] { isInteger = p.isInteger } else { isInteger = false }
        let isBool = elem == types.boolType
        let value = AtomicParam(label: nil, type: elem, required: true)
        let ordering = AtomicParam(label: "order", type: order, required: false)
        let params: [AtomicParam]
        let result: TypeID
        switch name {
        case "load":
            (params, result) = ([ordering], elem)
        case "store":
            (params, result) = ([value, ordering], types.unitType)
        case "exchange":
            (params, result) = ([value, ordering], elem)
        case "fetchAdd", "fetchSub":
            guard isInteger else { return nil }
            (params, result) = ([value, ordering], elem)
        case "fetchAnd", "fetchOr", "fetchXor":
            guard isInteger || isBool else { return nil }
            (params, result) = ([value, ordering], elem)
        case "compareExchange", "compareExchangeWeak":
            params = [
                AtomicParam(label: "expected", type: elem, required: true),
                AtomicParam(label: "desired", type: elem, required: true),
                AtomicParam(label: "success", type: order, required: false),
                AtomicParam(label: "failure", type: order, required: false),
            ]
            result = types.intern(.tuple([types.boolType, elem]))
        default:
            return nil
        }
        pendingBuiltinCalls[exprID] = .atomicOp(name: name, params: params, returnType: result)
        return types.function(returnType: result)
    }
}
