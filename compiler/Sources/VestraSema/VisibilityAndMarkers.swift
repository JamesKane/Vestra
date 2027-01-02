import VestraCore
import VestraDiagnostics
import VestraSyntax

/// Visibility, `holdsByValue` (§5.8), derived marker protocols (§7.3),
/// and 6-rule `as` bit-cast validation (§4.2).
public struct SemaRules {
    public let types: TypeTable
    public let symbols: SymbolTable
    public let target: TargetConfig
    /// What a `where` clause says of an associated member of a parameter (§7.2).
    /// The concrete type behind each function's `some` result.
    var hiddenTypes: [OpaqueSlot: TypeID] = [:]
    public var projectionBounds: [TypeID: [TypeID]] = [:]
    /// The package each module of a manifest build is in.
    public var modulePackage: [ModuleID: String] = [:]

    /// Without a manifest, each module stands for a package of its own.
    public func samePackage(_ a: ModuleID, _ b: ModuleID) -> Bool {
        a == b || (modulePackage[a] != nil && modulePackage[a] == modulePackage[b])
    }
    /// A member some `where` fixes, further than one step from its parameter.
    public var projectionPins: [TypeID: TypeID] = [:]
    /// Whether a `const` predicate holds; the checker evaluates it.
    var predicateHolds: ((ExprID, FileID, [SymbolID: ConstArgValue]) -> Bool)? = nil

    private func meetsPredicate(_ need: AssertedNeed, _ args: [TypeArg]) -> Bool {
        guard let predicate = need.predicate, let file = need.file, let ask = predicateHolds else { return true }
        var values: [SymbolID: ConstArgValue] = [:]
        for (symbol, position) in need.positions where position < args.count {
            if case .const(let value) = args[position] { values[symbol] = value }
        }
        return ask(predicate, file, values)
    }

    /// Whether such a clause gives `type` this protocol.
    func assumes(_ type: TypeID, _ protoSym: SymbolID) -> Bool {
        var given = projectionBounds[type] ?? []
        if case .assocType(_, let owner, let name) = types[type], case .protocol(let p) = symbols[owner] {
            given += p.assocTypes[name] ?? []
        }
        return given.contains { bound in
            if case .nominal(let sym, _) = types[bound] { return sym == protoSym || protocolInherits(sym, from: protoSym) }
            return false
        }
    }

    public init(types: TypeTable, symbols: SymbolTable, target: TargetConfig = .macOSArm64) {
        self.types = types
        self.symbols = symbols
        self.target = target
    }

    // MARK: - Visibility (§6.1)

    public func isAccessible(
        visibility: Visibility,
        declFileID: FileID,
        declModuleID: ModuleID,
        fromFile: FileID,
        fromModule: ModuleID
    ) -> Bool {
        switch visibility {
        case .public:
            return true
        case .package:
            // Without a manifest there is nothing to tell packages apart by.
            return modulePackage[declModuleID] == modulePackage[fromModule]
        case .internal:
            return declModuleID == fromModule
        case .private:
            return declFileID == fromFile
        }
    }

    /// Returns the synthesized memberwise initializer visibility of a struct:
    /// the minimum visibility of all its fields (or the struct's own visibility if it has no fields).
    public func memberwiseInitVisibility(of s: StructSymbol) -> (Visibility, FileID, ModuleID) {
        var minVis = s.visibility
        var originFile = s.declFileID
        var originMod = s.declModuleID
        for field in s.fields {
            if visibilityRank(field.visibility) < visibilityRank(minVis) {
                minVis = field.visibility
                originFile = field.declFileID
                originMod = field.declModuleID
            }
        }
        return (minVis, originFile, originMod)
    }

    private func visibilityRank(_ v: Visibility) -> Int {
        switch v {
        case .private: return 0
        case .internal: return 1
        case .package: return 2
        case .public: return 3
        }
    }

    // MARK: - holdsByValue (§5.8)

    /// Direct child types held by value inside `type` (with generic parameters substituted).
    public func directHeldTypes(of typeID: TypeID) -> [TypeID] {
        switch types[typeID] {
        case .error, .primitive, .intLiteral, .floatLiteral, .metatype, .module, .typeParam, .assocType, .someBound, .dynBound, .function:
            return []
        case .closure(let index):
            return types.closures[index].captures.map(\.type)
        case .array(let elem, _):
            return [elem]
        case .optional(let inner):
            return [inner]
        case .tuple(let elems), .errorSet(let elems):
            return elems
        case .nominal(let sym, let args):
            if sym == symbols.ptrSym || sym == symbols.mutPtrSym || sym == symbols.spanSym || sym == symbols.mutSpanSym
                || sym == symbols.mutChunksSym {
                // Pointers and spans point to T; they do not hold T by value.
                return []
            }
            if sym == symbols.rawCellSym || sym == symbols.atomicSym || sym == symbols.optionalSym {
                // RawCell[T], Atomic[T], Optional[T] hold T by value (§5.8, §12.4).
                return args.compactMap { if case .type(let t) = $0 { return t } else { return nil } }
            }
            if sym == symbols.resultSym {
                return args.compactMap { if case .type(let t) = $0 { return t } else { return nil } }
            }
            switch symbols[sym] {
            case .struct(let s):
                let subst = buildSubstitution(params: s.genericParams, args: args)
                return s.fields.map { substitute($0.type, with: subst) }
            case .enum(let e):
                let subst = buildSubstitution(params: e.genericParams, args: args)
                return e.cases.flatMap { c in c.payloads.map { substitute($0.type, with: subst) } }
            default:
                return []
            }
        }
    }

    // MARK: - Generic Substitution

    public func buildSubstitution(params: [GenericParamInfo], args: [TypeArg]) -> [SymbolID: TypeArg] {
        var map: [SymbolID: TypeArg] = [:]
        for (p, a) in zip(params, args) {
            map[p.symbol] = a
        }
        return map
    }

    /// A row parameter's entry is replaced by the whole row given for it.
    public func substituteRow(_ row: [CapEntry], with subst: [SymbolID: TypeArg]) -> [CapEntry] {
        CapEntry.row(row.flatMap { entry -> [CapEntry] in
            if case .typeParam(let sym) = types[entry.cap], case .row(let replacement) = subst[sym] {
                return replacement
            }
            if case .assocType(let base, let protoSym, let name) = types[entry.cap],
               let bound = resolveAssocRow(on: substitute(base, with: subst), protocolSym: protoSym, name: name) {
                return bound
            }
            return [CapEntry(cap: substitute(entry.cap, with: subst), isInout: entry.isInout)]
        })
    }

    public func substitute(_ typeID: TypeID, with subst: [SymbolID: TypeArg]) -> TypeID {
        if subst.isEmpty { return typeID }
        switch types[typeID] {
        case .typeParam(let sym):
            switch subst[sym] {
            case .type(let replacement): return replacement
            case .errors(let members): return types.errorSet(members) ?? types.neverType
            default: return typeID
            }
        case .assocType(let base, let protoSym, let name):
            let newBase = substitute(base, with: subst)
            if let resolved = resolveAssocType(on: newBase, protocolSym: protoSym, name: name) {
                return resolved
            }
            if let members = resolveAssocSet(on: newBase, protocolSym: protoSym, name: name) {
                return types.errorSet(members) ?? types.neverType
            }
            let still = types.intern(.assocType(base: newBase, protocolSym: protoSym, name: name))
            return projectionPins[still] ?? still
        case .nominal(let sym, let args):
            // A protocol's `Self` is written as the protocol, and code generation gives it.
            if case .type(let replacement) = subst[sym] { return replacement }
            let newArgs = args.map { arg -> TypeArg in
                switch arg {
                case .type(let t): return .type(substitute(t, with: subst))
                case .const(let c):
                    return .const(c.substituting(subst))
                case .row(let r): return .row(substituteRow(r, with: subst))
                case .errors(let es): return .errors(types.errorMembers(types.errorSet(es.map { substitute($0, with: subst) })))
                case .pin(let n, let value):
                    switch value {
                    case .type(let t): return .pin(n, .type(substitute(t, with: subst)))
                    case .row(let r): return .pin(n, .row(substituteRow(r, with: subst)))
                    case .errors(let es): return .pin(n, .errors(types.errorMembers(types.errorSet(es.map { substitute($0, with: subst) }))))
                    default: return arg
                    }
                }
            }
            return types.intern(.nominal(sym, newArgs))
        case .array(let elem, let count):
            return types.array(element: substitute(elem, with: subst), count: count.substituting(subst))
        case .optional(let inner):
            return types.optional(substitute(inner, with: subst))
        case .tuple(let elems):
            return types.intern(.tuple(elems.map { substitute($0, with: subst) }))
        case .errorSet(let members):
            return types.errorSet(members.map { substitute($0, with: subst) }) ?? types.neverType
        case .someBound(let bounds, let origin):
            let owned = origin.map {
                OpaqueOrigin(function: $0.function, arguments: $0.arguments.map { substitute(argument: $0, with: subst) },
                             slot: $0.slot)
            }
            return types.intern(.someBound(bounds.map { substitute($0, with: subst) }, of: owned))
        case .closure(let index):
            // A closure checked against a signature with parameters in it (§8.2).
            let info = types.closures[index]
            let signature = substitute(info.signature, with: subst)
            if signature == info.signature { return typeID }
            return types.closure(ClosureInfo(
                signature: signature, captures: info.captures, isLinear: info.isLinear,
                changesCaptures: info.changesCaptures))
        case .function(let s, let np, let ne, let br, let ps, let caps, let th, let ret):
            return types.function(
                traits: s,
                isNoPanic: np,
                isNonescaping: ne,
                brands: br,
                params: ps.map { FnParamType(mode: $0.mode, type: substitute($0.type, with: subst)) },
                capabilities: substituteRow(caps, with: subst),
                throwsType: th.map { substitute($0, with: subst) },
                returnType: substitute(ret, with: subst)
            )
        default:
            return typeID
        }
    }

    /// `type` with every `some` whose hidden type is known replaced by it, however
    /// deep it stands (§7.3).
    public func reveal(_ type: TypeID, depth: Int = 0) -> TypeID {
        // Self-containment is refused; the bound only ends a program that has it.
        if depth > 64 { return type }
        func inner(_ part: TypeID) -> TypeID { reveal(part, depth: depth + 1) }
        switch types[type] {
        case .someBound(_, let origin?):
            return hiddenType(of: origin).map(inner) ?? type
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

    /// What a function's `some` result hides, at the arguments it was called with.
    public func hiddenType(of origin: OpaqueOrigin) -> TypeID? {
        guard origin.parameter == nil, let hidden = hiddenTypes[origin.key] else { return nil }
        return instantiate(hidden, of: origin.function, at: origin.arguments)
    }

    /// What a `some` result hides, as written in its function, and what that
    /// function's parameters are here. Code generation substitutes it itself.
    public func hiddenDefinition(of origin: OpaqueOrigin) -> (type: TypeID, substitution: [SymbolID: TypeArg])? {
        guard origin.parameter == nil, let hidden = hiddenTypes[origin.key],
              case .func(let f) = symbols[origin.function] else { return nil }
        var params: [GenericParamInfo] = []
        switch f.ownerType.map({ symbols[$0] }) {
        case .struct(let s): params = s.genericParams
        case .enum(let e): params = e.genericParams
        default: break
        }
        return (hidden, buildSubstitution(params: params + f.genericParams, args: origin.arguments))
    }

    /// A type written in the terms of `function`'s parameters, at `arguments`.
    func instantiate(_ hidden: TypeID, of function: SymbolID, at arguments: [TypeArg]) -> TypeID {
        guard case .func(let f) = symbols[function] else { return hidden }
        var params: [GenericParamInfo] = []
        switch f.ownerType.map({ symbols[$0] }) {
        case .struct(let s): params = s.genericParams
        case .enum(let e): params = e.genericParams
        default: break
        }
        return substitute(hidden, with: buildSubstitution(params: params + f.genericParams, args: arguments))
    }

    // MARK: - Protocol Conformance & Associated Type Projection (§7.3)

    /// The pin of `name` among bounds that name `protocolSym`.
    public func pin(_ name: String, of protocolSym: SymbolID, in bounds: [TypeID]) -> TypeArg? {
        for bound in bounds {
            guard case .nominal(let sym, let args) = types[bound],
                  sym == protocolSym || protocolInherits(sym, from: protocolSym) else { continue }
            for case .pin(name, let value) in args { return value }
        }
        return nil
    }

    public func pin(_ name: String, of protocolSym: SymbolID, on base: TypeID) -> TypeArg? {
        switch types[base] {
        case .someBound(let bounds, _), .dynBound(let bounds): return pin(name, of: protocolSym, in: bounds)
        default: return nil
        }
    }

    public func resolveAssocType(on base: TypeID, protocolSym: SymbolID, name: String) -> TypeID? {
        if case .type(let pinned) = pin(name, of: protocolSym, on: base) { return pinned }
        let target: ConformanceTarget?
        switch types[base] {
        case .nominal(let sym, _): target = .nominal(sym)
        case .primitive(let p): target = .primitive(p)
        default: target = nil
        }
        if let target, let info = symbols.conformances[ConformanceKey(target: target, protocolSym: protocolSym)],
           let boundTy = info.assocBindings[name], meetsWrittenArguments(info, of: base) {
            if case .nominal(_, let args) = types[base], !info.genericParams.isEmpty {
                return substitute(boundTy, with: buildSubstitution(params: info.genericParams, args: args))
            }
            return boundTy
        }
        return nil
    }

    private func conformanceAndSubstitution(on base: TypeID, protocolSym: SymbolID) -> (ConformanceInfo, [SymbolID: TypeArg])? {
        let target: ConformanceTarget
        var args: [TypeArg] = []
        switch types[base] {
        case .nominal(let sym, let a): target = .nominal(sym); args = a
        case .primitive(let p): target = .primitive(p)
        default: return nil
        }
        guard let info = symbols.conformances[ConformanceKey(target: target, protocolSym: protocolSym)],
              meetsWrittenArguments(info, of: base) else { return nil }
        return (info, buildSubstitution(params: info.genericParams, args: args))
    }

    public func resolveAssocRow(on base: TypeID, protocolSym: SymbolID, name: String) -> [CapEntry]? {
        if case .row(let pinned) = pin(name, of: protocolSym, on: base) { return pinned }
        guard let (info, subst) = conformanceAndSubstitution(on: base, protocolSym: protocolSym),
              let row = info.rowBindings[name] else { return nil }
        return substituteRow(row, with: subst)
    }

    public func resolveAssocSet(on base: TypeID, protocolSym: SymbolID, name: String) -> [TypeID]? {
        if case .errors(let pinned) = pin(name, of: protocolSym, on: base) { return pinned }
        guard let (info, subst) = conformanceAndSubstitution(on: base, protocolSym: protocolSym),
              let members = info.setBindings[name] else { return nil }
        return members.map { substitute($0, with: subst) }
    }

    /// The arguments `protoSym` is given by a bound on it or on a refinement.
    public func protocolArguments(of protoSym: SymbolID, within bound: TypeID, visited: Set<SymbolID> = []) -> [TypeArg]? {
        guard case .nominal(let sym, let args) = types[bound], case .protocol(let p) = symbols[sym] else { return nil }
        let positional = args.filter { if case .pin = $0 { return false }; return true }
        if sym == protoSym { return positional }
        if visited.contains(sym) { return nil }
        let subst = buildSubstitution(params: p.genericParams, args: positional)
        for sup in p.superProtocols {
            if let found = protocolArguments(of: protoSym, within: substitute(sup, with: subst), visited: visited.union([sym])) {
                return found
            }
        }
        return nil
    }

    /// Whether `typeID` conforms to the protocol of `bound` at the arguments it
    /// writes. A type conforms to a protocol once, whatever the arguments (§7.3).
    public func matchesProtocolArguments(_ typeID: TypeID, _ bound: TypeID, typeParamBounds: [SymbolID: [TypeID]] = [:]) -> Bool {
        guard case .nominal(let protoSym, let args) = types[bound] else { return true }
        let wanted = args.filter { if case .pin = $0 { return false }; return true }
        if wanted.isEmpty || typeID == types.errorType { return true }
        let have: [TypeArg]?
        switch types[typeID] {
        case .typeParam(let sym):
            have = (typeParamBounds[sym] ?? []).lazy.compactMap { self.protocolArguments(of: protoSym, within: $0) }.first
        case .someBound(let bounds, _), .dynBound(let bounds):
            have = bounds.lazy.compactMap { self.protocolArguments(of: protoSym, within: $0) }.first
        case .nominal(let sym, let targs):
            // A protocol's `Self` has the arguments its bound is written with.
            have = (projectionBounds[typeID] ?? []).lazy.compactMap { self.protocolArguments(of: protoSym, within: $0) }.first
                ?? conformanceArguments(.nominal(sym), protoSym, targs)
        case .primitive(let p):
            have = conformanceArguments(.primitive(p), protoSym, [])
        default:
            have = nil
        }
        return have.map { $0 == wanted } ?? true
    }

    private func conformanceArguments(_ target: ConformanceTarget, _ protoSym: SymbolID, _ targs: [TypeArg]) -> [TypeArg]? {
        for (key, info) in symbols.conformances where key.target == target && protocolInherits(key.protocolSym, from: protoSym) {
            guard case .protocol = symbols[key.protocolSym] else { continue }
            if !info.needs.allSatisfy({ isWrittenArgumentMet($0, targs) }) { continue }
            let written = types.intern(.nominal(key.protocolSym, info.protocolArgs))
            let subst = buildSubstitution(params: info.genericParams, args: targs)
            if let found = protocolArguments(of: protoSym, within: substitute(written, with: subst)) { return found }
        }
        return nil
    }

    public func conforms(
        _ typeID: TypeID,
        to protoSym: SymbolID,
        typeParamBounds: [SymbolID: [TypeID]] = [:]
    ) -> Bool {
        if typeID == types.errorType || assumes(typeID, protoSym) { return true }
        // A protocol capability is `Sendable` or `Shareable` only if it refines the marker (§8.2).
        if protoSym == symbols.sendableProtoSym || protoSym == symbols.shareableProtoSym,
           case .nominal(let symbol, _) = types[typeID], case .protocol = symbols[symbol] {
            return protocolInherits(symbol, from: protoSym)
        }

        // A row parameter crosses threads only if its bound says it may (§8.2).
        if protoSym == symbols.sendableProtoSym || protoSym == symbols.shareableProtoSym,
           case .typeParam(let symbol) = types[typeID], case .capabilityRowParam = symbols[symbol] {
            return (typeParamBounds[symbol] ?? []).contains { bound in
                if case .nominal(let b, _) = types[bound] { return b == protoSym || protocolInherits(b, from: protoSym) }
                return false
            }
        }

        // Check explicit bounds on a generic type parameter FIRST (so `[M: Discardable]` or `[T: Trivial]` works!).
        if case .typeParam(let tpSym) = types[typeID], let bounds = typeParamBounds[tpSym] {
            let isMarker = (protoSym == symbols.discardableProtoSym || protoSym == symbols.escapableProtoSym
                || protoSym == symbols.copyableProtoSym)
            if bounds.contains(where: { boundTy in
                if case .nominal(let bSym, _) = types[boundTy] {
                    if bSym == protoSym || protocolInherits(bSym, from: protoSym) { return true }
                    if protoSym == symbols.trivialProtoSym && bSym == symbols.primitiveProtoSym { return true }
                    if isMarker && (bSym == symbols.primitiveProtoSym || bSym == symbols.trivialProtoSym) { return true }
                }
                return false
            }) {
                return true
            }
        }

        // A function-type bound implies `Escapable`, and `Discardable` unless `linear` (§7.4).
        if case .typeParam(let tpSym) = types[typeID], let bounds = typeParamBounds[tpSym],
           bounds.contains(where: { bound in
               if case .function = types[bound] { return boundImpliesMarker(bound, marker: protoSym) }
               return false
           }) {
            return true
        }

        // Derived marker protocols (§7.3)
        if protoSym == symbols.primitiveProtoSym || protoSym == symbols.trivialProtoSym || protoSym == symbols.copyableProtoSym {
            // A part that is a type parameter has what its bounds state.
            var scoped = self
            for (param, bounds) in typeParamBounds { scoped.projectionBounds[types.intern(.typeParam(param)), default: []] += bounds }
            if protoSym == symbols.primitiveProtoSym { return scoped.isPrimitive(typeID) }
            if protoSym == symbols.trivialProtoSym { return scoped.isTrivial(typeID) }
            return scoped.isCopyable(typeID)
        }
        if protoSym == symbols.discardableProtoSym { return isDiscardable(typeID, typeParamBounds: typeParamBounds) }
        if protoSym == symbols.escapableProtoSym {
            return isEscapable(typeID) && !holdsAbstractView(typeID, typeParamBounds: typeParamBounds)
        }
        if protoSym == symbols.sendableProtoSym { return isSendable(typeID, bounds: typeParamBounds) }
        if protoSym == symbols.shareableProtoSym { return isShareable(typeID, bounds: typeParamBounds) }

        // Standard derivable protocols (§10)
        if protoSym == symbols.eqProtoSym || protoSym == symbols.hashProtoSym
            || protoSym == symbols.cloneProtoSym || protoSym == symbols.ordProtoSym
        {
            if conformsToStandardDerivable(typeID, protoSym: protoSym, typeParamBounds: typeParamBounds) {
                return true
            }
        }

        switch types[typeID] {
        case .nominal(let sym, _):
            return hasExplicitConformance(target: .nominal(sym), protoSym: protoSym)
                && meetsNeeds(typeID, protoSym, typeParamBounds: typeParamBounds)
        case .primitive(let p):
            return hasExplicitConformance(target: .primitive(p), protoSym: protoSym)
        case .typeParam(let tpSym):
            guard let bounds = typeParamBounds[tpSym] else { return false }
            return bounds.contains { boundTy in
                if case .nominal(let bSym, _) = types[boundTy] {
                    return bSym == protoSym || protocolInherits(bSym, from: protoSym)
                }
                return false
            }
        case .someBound(let bs, _), .dynBound(let bs):
            return bs.contains { b in
                if case .nominal(let bSym, _) = types[b] {
                    return bSym == protoSym || protocolInherits(bSym, from: protoSym)
                }
                return false
            }
        default:
            return false
        }
    }

    private func conformsToStandardDerivable(
        _ typeID: TypeID,
        protoSym: SymbolID,
        typeParamBounds: [SymbolID: [TypeID]]
    ) -> Bool {
        switch types[typeID] {
        case .primitive(let p):
            if p == .never { return false }
            if protoSym == symbols.eqProtoSym || protoSym == symbols.cloneProtoSym {
                return true
            }
            // Hash and Ord on integers, Bool, StrConst, Str, Unit (not floats)
            return !p.isFloat
        case .intLiteral, .floatLiteral:
            return true
        // Arrays, tuples and optionals are never `Ord` (§10).
        case .array(let elem, _):
            return protoSym != symbols.ordProtoSym && conforms(elem, to: protoSym, typeParamBounds: typeParamBounds)
        case .tuple(let elems):
            return protoSym != symbols.ordProtoSym && elems.allSatisfy { conforms($0, to: protoSym, typeParamBounds: typeParamBounds) }
        case .optional(let inner):
            return protoSym != symbols.ordProtoSym && conforms(inner, to: protoSym, typeParamBounds: typeParamBounds)
        case .nominal(let sym, _):
            // A pointer compares and copies, and hashing one would expose its
            // address (§7.3, §12.1).
            if sym == symbols.ptrSym || sym == symbols.mutPtrSym {
                return protoSym == symbols.eqProtoSym || protoSym == symbols.cloneProtoSym
            }
            if sym == symbols.spanSym || sym == symbols.rangeSym {
                return protoSym == symbols.cloneProtoSym
            }
            // MutSpan is move-only and cannot be cloned (§10)
            return false
        case .function(let traits, _, _, _, _, _, _, _):
            return protoSym == symbols.cloneProtoSym && traits.contains(.pointer)
        default:
            return false
        }
    }

    /// `extension Box[Int]: P` says nothing of a `Box[Bool]`.
    private func isWrittenArgumentMet(_ need: AssertedNeed, _ args: [TypeArg]) -> Bool {
        guard need.predicate == nil, need.steps.isEmpty, let wanted = need.equals else { return true }
        guard need.argument < args.count, case .type(let found) = args[need.argument] else { return false }
        return found == wanted || found == types.errorType
    }

    private func meetsWrittenArguments(_ info: ConformanceInfo, of base: TypeID) -> Bool {
        guard case .nominal(_, let args) = types[base] else { return true }
        return info.needs.allSatisfy { isWrittenArgumentMet($0, args) }
    }

    private func meetsNeeds(_ typeID: TypeID, _ protoSym: SymbolID, typeParamBounds: [SymbolID: [TypeID]]) -> Bool {
        guard case .nominal(let sym, let args) = types[typeID] else { return true }
        // Without a conformance to the protocol itself, one to a refinement of it
        // stands for it, and asks what it asks.
        if let info = symbols.conformances[ConformanceKey(target: .nominal(sym), protocolSym: protoSym)] {
            return meets(info, args, typeParamBounds: typeParamBounds)
        }
        return symbols.conformances.contains { key, info in
            key.target == .nominal(sym) && protocolInherits(key.protocolSym, from: protoSym)
                && meets(info, args, typeParamBounds: typeParamBounds)
        }
    }

    private func meets(_ info: ConformanceInfo, _ args: [TypeArg], typeParamBounds: [SymbolID: [TypeID]]) -> Bool {
        info.needs.allSatisfy { need in
            if need.predicate != nil { return meetsPredicate(need, args) }
            if !isWrittenArgumentMet(need, args) { return false }
            guard need.argument < args.count, case .type(var found) = args[need.argument] else { return true }
            for step in need.steps {
                if let next = resolveAssocType(on: found, protocolSym: step.protocolSym, name: step.name) {
                    found = next
                } else {
                    found = types.intern(.assocType(base: found, protocolSym: step.protocolSym, name: step.name))
                }
            }
            if let signature = need.signature {
                let substitution = need.positions.compactMapValues { $0 < args.count ? args[$0] : nil }
                return meetsFunctionBound(found, substitute(signature, with: substitution), typeParamBounds: typeParamBounds)
            }
            if let wanted = need.equals { return found == wanted }
            guard let marker = need.marker else { return true }
            return conforms(found, to: marker, typeParamBounds: typeParamBounds)
        }
    }

    /// Whether a closure or a function value of `src` can be used as the function
    /// type `dst` (§8.2, §9, §12.3).
    public func functionFits(_ src: TypeID, _ dst: TypeID, same: (TypeID, TypeID) -> Bool) -> Bool {
        if case .closure(let index) = types[src] {
            let info = types.closures[index]
            guard case .function(var t, let np, let ne, let br, let ps, let row, let th, let r) = types[dst] else { return false }
            // A linear closure never becomes ordinary; only one with no captures is an `fn`.
            if info.isLinear && !t.contains(.linear) { return false }
            if t.contains(.pointer) && !info.captures.isEmpty { return false }
            // The captures say whether it may cross threads (§7.3).
            if t.contains(.sendable) && !isSendable(src) { return false }
            if t.contains(.shareable) && !isShareable(src) { return false }
            t.subtract([.sendable, .shareable])
            let target = types.function(
                traits: t, isNoPanic: np, isNonescaping: ne, brands: br, params: ps, capabilities: row,
                throwsType: th, returnType: r)
            return functionFits(info.signature, target, same: same)
        }
        guard case .function(let t1, let np1, let ne1, _, let p1, let row1, let th1, let r1) = types[src],
              case .function(let t2, let np2, _, _, let p2, let row2, let th2, let r2) = types[dst],
              p1.count == p2.count else { return false }
        if t1.contains(.linear) && !t2.contains(.linear) { return false }
        if t2.contains(.nofp) && !t1.contains(.nofp) { return false }
        // What is declared to be a named function takes no other value: it can
        // convert to what a closure or an `fn` value cannot (§8.2, §12.3).
        if t2.contains(.named) && !t1.contains(.named) { return false }
        // A marked function fits where an unmarked one is expected, never the reverse (§8.5).
        if !types.without(of: t2).isSubset(of: types.without(of: t1)) { return false }
        // The convention is part of an `fn` type, and two different ones never match
        // (§12.3). A `nonescaping` value is not an `fn`, and can adapt a named function.
        if t1.convention != t2.convention && (t2.contains(.pointer) || !(t1.contains(.named) && t2.convention == 0)) { return false }
        // A named function and an `fn` pointer capture nothing.
        if t1.isDisjoint(with: [.named, .pointer]) {
            if t2.contains(.sendable) && !t1.contains(.sendable) { return false }
            if t2.contains(.shareable) && !t1.contains(.shareable) { return false }
        }
        if t1.contains(.interrupt) != t2.contains(.interrupt) { return false }
        // A smaller budget fits where a larger one is expected (§12.7).
        if let have = t1.budget, let wanted = t2.budget, have > wanted { return false }
        let rowFits = row1.allSatisfy { need in
            row2.contains { $0.cap == need.cap && ($0.isInout || !need.isInout) }
        }
        let throwsFits = Set(types.errorMembers(th1)).isSubset(of: types.errorMembers(th2))
        if t2.contains(.pointer) {
            if ne1 || !(t1.contains(.named) || t1.contains(.pointer)) { return false }
            // Only a named function converts to a larger row or set (§8.2).
            if !t1.contains(.named) && (row1 != row2 || types.errorMembers(th1) != types.errorMembers(th2)) { return false }
        }
        return rowFits && throwsFits && (np1 || !np2)
            && zip(p1, p2).allSatisfy { $0.mode == $1.mode && same($0.type, $1.type) }
            && same(r1, r2)
    }

    /// Whether a value of `type` meets the function-type bound `wanted`, which it
    /// does as a type argument only where it is escaping (§7.4).
    private func meetsFunctionBound(_ type: TypeID, _ wanted: TypeID, typeParamBounds: [SymbolID: [TypeID]]) -> Bool {
        if type == types.errorType { return true }
        func same(_ a: TypeID, _ b: TypeID) -> Bool { a == b || a == types.neverType || a == types.errorType }
        func own(_ bounds: [TypeID]) -> Bool {
            bounds.first { if case .function = types[$0] { return true }; return false }
                .map { functionFits($0, wanted, same: same) } ?? false
        }
        switch types[type] {
        case .typeParam(let param): return own(typeParamBounds[param] ?? [])
        case .someBound(let bounds, _): return own(bounds)
        default:
            return conforms(type, to: symbols.escapableProtoSym, typeParamBounds: typeParamBounds)
                && functionFits(type, wanted, same: same)
        }
    }

    private func hasExplicitConformance(target: ConformanceTarget, protoSym: SymbolID) -> Bool {
        if symbols.conformances[ConformanceKey(target: target, protocolSym: protoSym)] != nil {
            return true
        }
        // Check if target conforms to any sub-protocol of protoSym.
        for (key, _) in symbols.conformances where key.target == target {
            if protocolInherits(key.protocolSym, from: protoSym) {
                return true
            }
        }
        return false
    }

    public func protocolInherits(_ subSym: SymbolID, from superSym: SymbolID, visited: Set<SymbolID> = []) -> Bool {
        if subSym == superSym { return true }
        if visited.contains(subSym) { return false }
        var next = visited
        next.insert(subSym)
        guard case .protocol(let p) = symbols[subSym] else { return false }
        for sup in p.superProtocols {
            if case .nominal(let sSym, _) = types[sup], protocolInherits(sSym, from: superSym, visited: next) {
                return true
            }
        }
        return false
    }

    // MARK: - Derived Marker Protocols (§7.3)

    /// Whether a bound written on a `some` type gives it one of these (§7.3).
    private func someStates(_ typeID: TypeID, _ markers: [SymbolID]) -> Bool {
        guard case .someBound(let bounds, _) = types[typeID] else { return false }
        return bounds.contains { bound in
            guard case .nominal(let sym, _) = types[bound] else { return false }
            return markers.contains { protocolInherits(sym, from: $0) }
        }
    }

    public func isPrimitive(_ typeID: TypeID) -> Bool {
        if someStates(typeID, [symbols.primitiveProtoSym]) { return true }
        switch types[typeID] {
        case .primitive(let p):
            return p != .str
        case .nominal(let sym, _):
            return sym == symbols.ptrSym || sym == symbols.mutPtrSym
        default:
            return false
        }
    }

    public func isTrivial(_ typeID: TypeID, visited: Set<TypeID> = []) -> Bool {
        if visited.contains(typeID) || someStates(typeID, [symbols.primitiveProtoSym, symbols.trivialProtoSym]) { return true }
        if assumes(typeID, symbols.primitiveProtoSym) || assumes(typeID, symbols.trivialProtoSym) { return true }
        var nextVisited = visited
        nextVisited.insert(typeID)
        switch types[typeID] {
        case .error: return true
        case .function(let traits, _, _, _, _, _, _, _): return traits.contains(.pointer)
        case .primitive(let p): return p != .str
        case .intLiteral, .floatLiteral: return true
        case .array(let elem, _): return isTrivial(elem, visited: nextVisited)
        case .optional(let inner): return isTrivial(inner, visited: nextVisited)
        case .tuple(let elems): return elems.allSatisfy { isTrivial($0, visited: nextVisited) }
        case .nominal(let sym, _):
            if sym == symbols.ptrSym || sym == symbols.mutPtrSym { return true }
            if sym == symbols.spanSym || sym == symbols.mutSpanSym || sym == symbols.mutChunksSym
                || sym == symbols.rawCellSym || sym == symbols.atomicSym {
                return false
            }
            switch symbols[sym] {
            case .struct(let s):
                if s.hasDeinit || !s.modifiers.isEmpty { return false }
                return directHeldTypes(of: typeID).allSatisfy { isTrivial($0, visited: nextVisited) }
            case .enum(let e):
                if !e.modifiers.isEmpty { return false }
                return directHeldTypes(of: typeID).allSatisfy { isTrivial($0, visited: nextVisited) }
            default:
                return false
            }
        default:
            return false
        }
    }

    public func isCopyable(_ typeID: TypeID, visited: Set<TypeID> = []) -> Bool {
        if isTrivial(typeID, visited: visited) || someStates(typeID, [symbols.copyableProtoSym]) { return true }
        if assumes(typeID, symbols.copyableProtoSym) { return true }
        if visited.contains(typeID) { return true }
        // Otherwise a value is copied by `copy` unless it, or a part, is move-only (§5.2).
        let next = visited.union([typeID])
        func parts() -> Bool { directHeldTypes(of: typeID).allSatisfy { isCopyable($0, visited: next) } }
        switch types[typeID] {
        case .optional, .tuple, .array, .errorSet: return parts()
        case .primitive(.str), .dynBound: return true
        case .nominal(let sym, _):
            if sym == symbols.spanSym { return true }
            if sym == symbols.mutSpanSym || sym == symbols.mutChunksSym || sym == symbols.rawCellSym || sym == symbols.atomicSym {
                return false
            }
            switch symbols[sym] {
            case .struct(let s):
                return !s.hasDeinit && !s.modifiers.contains { $0 == .unique || $0 == .linear || $0 == .capability } && parts()
            case .enum(let e):
                return !e.hasDeinit && !e.modifiers.contains { $0 == .unique || $0 == .linear } && parts()
            case .protocol:
                // `Self` of a default is what the protocol states (§7.3).
                return boundImpliesMarker(typeID, marker: symbols.copyableProtoSym)
            default:
                return false
            }
        case .function(let traits, _, _, _, _, _, _, _):
            // A `@shareable` value changes nothing, so two of it do no harm (§7.4).
            return traits.contains(.shareable)
        default:
            return false
        }
    }

    /// Its meaning depends on which thread holds it (§12.7). The property spreads
    /// to whatever holds it, type arguments included (§5.8).
    public func isThreadbound(_ typeID: TypeID, visited: Set<TypeID> = []) -> Bool {
        if visited.contains(typeID) { return false }
        let next = visited.union([typeID])
        // What a `some` result hides is as thread-bound as it was.
        if case .someBound(_, let origin?) = types[typeID],
           let hidden = hiddenDefinition(of: origin),
           isThreadbound(substitute(hidden.type, with: hidden.substitution), visited: next) {
            return true
        }
        if case .nominal(let sym, let args) = types[typeID] {
            let attributes: [Attribute]
            switch symbols[sym] {
            case .struct(let s): attributes = s.attributes
            case .enum(let e): attributes = e.attributes
            default: attributes = []
            }
            if attributes.contains(where: { $0.name == "threadbound" }) { return true }
            if args.contains(where: { if case .type(let t) = $0 { return isThreadbound(t, visited: next) }; return false }) {
                return true
            }
        }
        return directHeldTypes(of: typeID).contains { isThreadbound($0, visited: next) }
    }

    public func isDiscardable(
        _ typeID: TypeID, typeParamBounds: [SymbolID: [TypeID]] = [:], visited: Set<TypeID> = []
    ) -> Bool {
        if assumes(typeID, symbols.discardableProtoSym) { return true }
        if isUnknownSelf(typeID) { return boundImpliesMarker(typeID, marker: symbols.discardableProtoSym) }
        if visited.contains(typeID) { return true }
        var nextVisited = visited
        nextVisited.insert(typeID)
        switch types[typeID] {
        case .function(let traits, _, _, _, _, _, _, _):
            return !traits.contains(.linear)
        case .closure(let index):
            let info = types.closures[index]
            return !info.isLinear && info.captures.allSatisfy {
                isDiscardable($0.type, typeParamBounds: typeParamBounds, visited: nextVisited)
            }
        case .error, .primitive, .intLiteral, .floatLiteral, .metatype, .module:
            return true
        case .typeParam(let parameter):
            // Unconstrained type parameter is treated as linear unless bounded by Discardable (§5.5).
            return (typeParamBounds[parameter] ?? []).contains { boundImpliesMarker($0, marker: symbols.discardableProtoSym) }
        case .assocType(_, let protoSym, let name):
            if case .protocol(let p) = symbols[protoSym], let bounds = p.assocTypes[name] ?? p.assocSets[name] {
                return bounds.contains { boundImpliesMarker($0, marker: symbols.discardableProtoSym) }
            }
            return false
        case .someBound(let bounds, _):
            return bounds.contains { boundImpliesMarker($0, marker: symbols.discardableProtoSym) }
        case .nominal(let sym, _):
            switch symbols[sym] {
            case .struct(let s):
                if s.modifiers.contains(.linear) { return false }
            case .enum(let e):
                if e.modifiers.contains(.linear) { return false }
            default:
                break
            }
            return directHeldTypes(of: typeID).allSatisfy { isDiscardable($0, typeParamBounds: typeParamBounds, visited: nextVisited) }
        default:
            return directHeldTypes(of: typeID).allSatisfy { isDiscardable($0, typeParamBounds: typeParamBounds, visited: nextVisited) }
        }
    }

    /// Whether `type` is, or holds, a type parameter that may be a view: an
    /// abstract type has no property its bounds do not state (§5.5), and a
    /// `T?` or a `Box[T]` views where its `T` does.
    private func holdsAbstractView(_ type: TypeID, typeParamBounds: [SymbolID: [TypeID]], visited: Set<TypeID> = []) -> Bool {
        if visited.contains(type) || assumes(type, symbols.escapableProtoSym) { return false }
        if case .typeParam(let param) = types[type], case .genericTypeParam = symbols[param] {
            return !(typeParamBounds[param] ?? []).contains { boundImpliesMarker($0, marker: symbols.escapableProtoSym) }
        }
        return directHeldTypes(of: type).contains {
            holdsAbstractView($0, typeParamBounds: typeParamBounds, visited: visited.union([type]))
        }
    }

    /// Whether an argument declared with this type is a function value.
    public func isFunctionValue(_ type: TypeID, typeParamBounds: [SymbolID: [TypeID]]) -> Bool {
        let bounds: [TypeID]
        switch types[type] {
        case .function, .closure: return true
        case .optional(let inner): return isFunctionValue(inner, typeParamBounds: typeParamBounds)
        case .someBound(let written, _): bounds = written
        case .typeParam(let param): bounds = typeParamBounds[param] ?? []
        default: return false
        }
        return bounds.contains { if case .function = types[$0] { return true }; return false }
    }

    /// §5.4: a function value is a source of a result only if the result could hold
    /// it, or a view of something `nonescaping`.
    public func mayHoldFunctionValue(
        _ type: TypeID, typeParamBounds: [SymbolID: [TypeID]], visited: Set<TypeID> = []
    ) -> Bool {
        if visited.contains(type) { return false }
        func holds(_ part: TypeID) -> Bool {
            mayHoldFunctionValue(part, typeParamBounds: typeParamBounds, visited: visited.union([type]))
        }
        switch types[type] {
        case .function, .closure:
            return true
        case .typeParam(let param):
            // An abstract type may, unless known `Escapable`.
            return isFunctionValue(type, typeParamBounds: typeParamBounds)
                || !(typeParamBounds[param] ?? []).contains { boundImpliesMarker($0, marker: symbols.escapableProtoSym) }
        case .assocType, .someBound, .dynBound:
            return isFunctionValue(type, typeParamBounds: typeParamBounds) || !isEscapable(type)
        case .nominal(let sym, let args) where sym == symbols.spanSym || sym == symbols.mutSpanSym || sym == symbols.mutChunksSym:
            guard case .type(let element) = args.first else { return false }
            return !isEscapable(element) || holds(element)
        default:
            return directHeldTypes(of: type).contains { holds($0) }
        }
    }

    public func isEscapable(_ typeID: TypeID, visited: Set<TypeID> = []) -> Bool {
        if assumes(typeID, symbols.escapableProtoSym) { return true }
        if isUnknownSelf(typeID) { return boundImpliesMarker(typeID, marker: symbols.escapableProtoSym) }
        if visited.contains(typeID) { return true }
        var nextVisited = visited
        nextVisited.insert(typeID)
        switch types[typeID] {
        case .error, .intLiteral, .floatLiteral, .metatype, .module:
            return true
        case .primitive(let p):
            return p != .str
        case .function(_, _, let isNonEsc, _, _, _, _, _):
            return !isNonEsc
        case .closure:
            return true
        case .dynBound:
            return false
        case .someBound(let bounds, _):
            return bounds.contains { boundImpliesMarker($0, marker: symbols.escapableProtoSym) }
        case .assocType(_, let protoSym, let name):
            if case .protocol(let p) = symbols[protoSym], let bounds = p.assocTypes[name] ?? p.assocSets[name] {
                return bounds.contains { boundImpliesMarker($0, marker: symbols.escapableProtoSym) }
            }
            return false
        case .nominal(let sym, _):
            if sym == symbols.spanSym || sym == symbols.mutSpanSym || sym == symbols.mutChunksSym { return false }
            switch symbols[sym] {
            case .struct(let s):
                if s.modifiers.contains(.nonescaping) { return false }
            case .enum(let e):
                if e.modifiers.contains(.nonescaping) { return false }
            default:
                break
            }
            return directHeldTypes(of: typeID).allSatisfy { isEscapable($0, visited: nextVisited) }
        default:
            return directHeldTypes(of: typeID).allSatisfy { isEscapable($0, visited: nextVisited) }
        }
    }

    private func boundImpliesMarker(_ boundTy: TypeID, marker: SymbolID) -> Bool {
        if case .function(let traits, _, _, _, _, _, _, _) = types[boundTy] {
            return marker == symbols.escapableProtoSym
                || (marker == symbols.discardableProtoSym && !traits.contains(.linear))
        }
        guard case .nominal(let bSym, _) = types[boundTy] else { return false }
        // A raw pointer is `Primitive`, and is neither `Sendable` nor `Shareable`.
        if bSym == marker || ((protocolInherits(bSym, from: symbols.primitiveProtoSym) || protocolInherits(bSym, from: symbols.trivialProtoSym))
            && marker != symbols.sendableProtoSym && marker != symbols.shareableProtoSym) {
            return true
        }
        return protocolInherits(bSym, from: marker)
    }

    /// Whether a value of `type` is copied where it is used (§5.2): a view of
    /// what can be read by many, or `Trivial` and at most 64 bytes.
    public func isImplicitlyCopyable(
        _ type: TypeID, typeParamBounds: [SymbolID: [TypeID]] = [:], size: (TypeID) -> Int?
    ) -> Bool {
        switch types[type] {
        case .typeParam:
            return conforms(type, to: symbols.primitiveProtoSym, typeParamBounds: typeParamBounds)
        case .error, .intLiteral, .floatLiteral, .metatype, .module:
            return true
        case .primitive(.str), .dynBound:
            return true
        case .nominal(let sym, _) where sym == symbols.spanSym:
            return true
        default:
            return isTrivial(type) && (size(type) ?? 0) - uncountedBytes(type, size: size) <= 64
        }
    }

    /// The canonical size counts a `StrConst` as 8 bytes, as it does a pointer
    /// (§5.2): what a value takes beyond that.
    private func uncountedBytes(_ type: TypeID, depth: Int = 0, size: (TypeID) -> Int?) -> Int {
        if case .primitive(.strConst) = types[type] { return max((size(type) ?? 8) - 8, 0) }
        // What is held without end has no size either.
        if depth > 16 { return 0 }
        func sum(_ parts: [TypeID]) -> Int { parts.reduce(0) { $0 + uncountedBytes($1, depth: depth + 1, size: size) } }
        switch types[type] {
        case .array(let element, let count):
            let (bytes, overflows) = uncountedBytes(element, depth: depth + 1, size: size)
                .multipliedReportingOverflow(by: count.asInt ?? 0)
            return overflows ? 0 : bytes
        case .nominal(let sym, _):
            // Of the payloads of an enum, only the largest takes room.
            if case .enum(let e) = symbols[sym] {
                return e.cases.map { sum($0.payloads.map(\.type)) }.max() ?? 0
            }
            return sum(directHeldTypes(of: type))
        default:
            return sum(directHeldTypes(of: type))
        }
    }

    /// May be moved to another thread or core (SPEC §7.3).
    /// With `bounds`, an abstract type has only what they state.
    public func isSendable(_ typeID: TypeID, visited: Set<TypeID> = [], bounds: [SymbolID: [TypeID]]? = nil) -> Bool {
        isThreadSafe(typeID, asShared: false, visited: visited, bounds: bounds)
    }

    /// May be read concurrently by several threads or cores (SPEC §7.3).
    public func isShareable(_ typeID: TypeID, visited: Set<TypeID> = [], bounds: [SymbolID: [TypeID]]? = nil) -> Bool {
        isThreadSafe(typeID, asShared: true, visited: visited, bounds: bounds)
    }

    private struct ThreadSafetyKey: Hashable { let type: TypeID; let asShared: Bool }

    private func isThreadSafe(_ typeID: TypeID, asShared: Bool, visited: Set<TypeID>, bounds: [SymbolID: [TypeID]]?) -> Bool {
        var seen: Set<ThreadSafetyKey> = Set(visited.map { ThreadSafetyKey(type: $0, asShared: asShared) })
        return isThreadSafe(ThreadSafetyKey(type: typeID, asShared: asShared), seen: &seen, bounds: bounds)
    }

    private func isThreadSafe(_ key: ThreadSafetyKey, seen: inout Set<ThreadSafetyKey>, bounds: [SymbolID: [TypeID]]?) -> Bool {
        let marker = key.asShared ? symbols.shareableProtoSym : symbols.sendableProtoSym
        if assumes(key.type, marker) { return true }
        if isUnknownSelf(key.type) { return false }
        let typeID = key.type
        if let bounds {
            switch types[typeID] {
            case .typeParam(let param):
                if case .genericTypeParam = symbols[param] {
                    return (bounds[param] ?? []).contains { boundImpliesMarker($0, marker: marker) }
                }
            case .someBound(let stated, _):
                return stated.contains { boundImpliesMarker($0, marker: marker) }
            default:
                break
            }
        }
        // A function type says which markers it has, escaping or not (§7.3).
        if case .function = types[typeID] {} else if !isEscapable(typeID) && !isBuiltinView(typeID) { return false }
        if isThreadbound(typeID) { return false }
        // A type that refers back to itself is judged by its other parts.
        if !seen.insert(key).inserted { return true }
        func holds(_ parts: [TypeID], _ asShared: Bool, _ seen: inout Set<ThreadSafetyKey>) -> Bool {
            parts.allSatisfy { isThreadSafe(ThreadSafetyKey(type: $0, asShared: asShared), seen: &seen, bounds: bounds) }
        }
        switch types[typeID] {
        case .error, .primitive, .intLiteral, .floatLiteral, .metatype, .module:
            return true
        case .function(let traits, _, _, _, _, _, _, _):
            // A named function and an `fn` pointer capture nothing.
            return !traits.isDisjoint(with: [key.asShared ? .shareable : .sendable, .pointer, .named])
        case .closure(let index):
            // §7.3: an ordinary closure that changes a capture is neither.
            let info = types.closures[index]
            if info.changesCaptures && !info.isLinear { return false }
            return holds(info.captures.map(\.type), key.asShared, &seen)
        case .nominal(let sym, let args):
            let typeArgs: [TypeID] = args.compactMap { if case .type(let t) = $0 { return t } else { return nil } }
            if sym == symbols.ptrSym || sym == symbols.mutPtrSym || sym == symbols.fiberSym { return false }
            if sym == symbols.rawCellSym { return !key.asShared && holds(typeArgs, false, &seen) }
            if sym == symbols.atomicSym { return holds(typeArgs, false, &seen) }
            if sym == symbols.spanSym { return holds(typeArgs, true, &seen) }
            if sym == symbols.mutSpanSym || sym == symbols.mutChunksSym { return holds(typeArgs, key.asShared, &seen) }
            // A failed test must leave nothing marked as visited.
            func meets(_ needs: [AssertedNeed], _ visited: Set<ThreadSafetyKey>) -> Bool {
                var seen = visited
                return needs.allSatisfy { need in
                    if need.predicate != nil { return meetsPredicate(need, args) }
                    guard need.argument < typeArgs.count else { return false }
                    let argument = typeArgs[need.argument]
                    if need.marker == symbols.sendableProtoSym { return holds([argument], false, &seen) }
                    if need.marker == symbols.shareableProtoSym { return holds([argument], true, &seen) }
                    guard let marker = need.marker else { return true }
                    return conforms(argument, to: marker, typeParamBounds: bounds ?? [:])
                }
            }
            switch symbols[sym] {
            case .struct(let s):
                if (key.asShared ? s.isAssertedShareable : s.isAssertedSendable),
                   meets(key.asShared ? s.assertedShareableNeeds : s.assertedSendableNeeds, seen) { return true }
            case .enum(let e):
                if (key.asShared ? e.isAssertedShareable : e.isAssertedSendable),
                   meets(key.asShared ? e.assertedShareableNeeds : e.assertedSendableNeeds, seen) { return true }
            default:
                break
            }
            // §5.8: for these markers a generic type also holds its type arguments.
            return holds(directHeldTypes(of: typeID), key.asShared, &seen) && holds(typeArgs, key.asShared, &seen)
        default:
            return holds(directHeldTypes(of: typeID), key.asShared, &seen)
        }
    }

    private func isBuiltinView(_ typeID: TypeID) -> Bool {
        if case .nominal(let sym, _) = types[typeID] { return sym == symbols.spanSym || sym == symbols.mutSpanSym || sym == symbols.mutChunksSym }
        return false
    }

    // MARK: - Layout (`TargetLayout` computes it)

    public struct TypeLayout: Equatable, Sendable {
        public let size: Int
        public let align: Int
        public let hasPadding: Bool
    }

    public func layout(of typeID: TypeID) -> TypeLayout? {
        switch types[typeID] {
        case .intLiteral, .floatLiteral:
            return nil
        default:
            // Nothing is kept: a type asked about while declarations are read
            // may not be complete.
            let engine = TargetLayout(target: target, types: types, symbols: symbols, rules: self, asts: [:])
            return engine.layout(of: typeID).map { TypeLayout(size: $0.size, align: $0.alignment, hasPadding: $0.hasPadding) }
        }
    }

    /// Where the field `name` of a type lies (§10).
    public func fieldLayout(of typeID: TypeID, named name: String) -> FieldLayout? {
        TargetLayout(target: target, types: types, symbols: symbols, rules: self, asts: [:])
            .layout(of: typeID)?.fields.first { $0.name == name }
    }

    /// Whether a value of this type holds a `linear` one that is not inside a
    /// `RawCell`, where alone a `static` may keep it (§4.3).
    public func holdsLinearOutsideCell(_ typeID: TypeID, visited: Set<TypeID> = []) -> Bool {
        if conforms(typeID, to: symbols.discardableProtoSym) || visited.contains(typeID) { return false }
        let next = visited.union([typeID])
        if case .nominal(let sym, _) = types[typeID] {
            if sym == symbols.rawCellSym { return false }
            switch symbols[sym] {
            case .struct(let s) where s.modifiers.contains(.linear): return true
            case .enum(let e) where e.modifiers.contains(.linear): return true
            default: break
            }
        }
        let held = directHeldTypes(of: typeID)
        // What is `linear` and holds nothing is so of itself, as a function value is.
        if held.isEmpty { return true }
        return held.contains { holdsLinearOutsideCell($0, visited: next) }
    }

    /// Returns the name of the first struct capability held by value at any depth (§8.3), or `nil`.
    public func firstHeldStructCapability(in typeID: TypeID, visited: Set<TypeID> = []) -> String? {
        if visited.contains(typeID) { return nil }
        var next = visited
        next.insert(typeID)
        if case .nominal(let sym, let args) = types[typeID] {
            if symbols.structCapabilities.contains(sym) {
                return symbols.name(of: sym)
            }
            // §5.8 / §8.3: For struct capabilities, a generic type also holds its type arguments
            // (and Ptr[T]/MutPtr[T] hold T), whether or not any field contains them by value.
            for arg in args {
                if case .type(let argTy) = arg,
                   let found = firstHeldStructCapability(in: argTy, visited: next)
                {
                    return found
                }
            }
        }
        for child in directHeldTypes(of: typeID) {
            if let found = firstHeldStructCapability(in: child, visited: next) {
                return found
            }
        }
        return nil
    }

    // MARK: - 6-Rule `as` Bit-Reinterpretation Validation (SPEC §4.2)

    public func checkBitCast(
        source: TypeID,
        target targetTy: TypeID,
        fromFile: FileID,
        fromModule: ModuleID,
        at span: SourceSpan,
        diagnostics: DiagnosticEngine,
        targetOnly: Bool = false
    ) {
        if source == types.errorType || targetTy == types.errorType { return }

        // Rule 6: Neither type mentions a type parameter or a brand.
        if mentionsTypeParamOrBrand(source) || mentionsTypeParamOrBrand(targetTy) {
            diagnostics.error(
                .invalidCast,
                "`as` bit-cast cannot involve a type parameter or brand (\(types.format(source, symbols: symbols)) as \(types.format(targetTy, symbols: symbols)))",
                at: span
            )
            return
        }

        // Rule 1: Both source and target types are Trivial.
        if !isTrivial(source) {
            diagnostics.error(
                .invalidCast,
                "source type `\(types.format(source, symbols: symbols))` is not `Trivial`",
                at: span
            )
            return
        }
        if !isTrivial(targetTy) {
            diagnostics.error(
                .invalidCast,
                "target type `\(types.format(targetTy, symbols: symbols))` is not `Trivial`",
                at: span
            )
            return
        }

        // Rule 5: Every struct held by value in source or target at any depth must have all fields accessible here.
        if let hidden = firstInaccessibleStructField(in: source, fromFile: fromFile, fromModule: fromModule) {
            diagnostics.error(
                .invalidCast,
                "cannot bit-cast `\(types.format(source, symbols: symbols))`: field `\(hidden.field)` of `\(hidden.structName)` is not visible here",
                at: span
            )
            return
        }
        if let hidden = firstInaccessibleStructField(in: targetTy, fromFile: fromFile, fromModule: fromModule) {
            diagnostics.error(
                .invalidCast,
                "cannot bit-cast to `\(types.format(targetTy, symbols: symbols))`: field `\(hidden.field)` of `\(hidden.structName)` is not visible here",
                at: span
            )
            return
        }

        // Rule 3: Target may not be or contain Bool, enum, Optional, Ptr/MutPtr, or StrConst.
        if let invalidTarget = firstInvalidBitPatternType(in: targetTy) {
            diagnostics.error(
                .invalidCast,
                "target type `\(types.format(targetTy, symbols: symbols))` contains `\(invalidTarget)` which does not accept arbitrary bit patterns",
                at: span
            )
            return
        }

        // Rule 2: a layout the specification fixes. Alignments may differ.
        for side in [source, targetTy] where !hasFixedLayout(side) {
            diagnostics.error(
                .invalidCast,
                "`as` needs a layout the specification fixes, and `\(types.format(side, symbols: symbols))` has none: its parts may be reordered (§6.3)",
                at: span
            )
            return
        }

        // Rules 2 & 4: Identical compile-time size, and source has no padding bytes.
        guard let srcLayout = layout(of: source), let dstLayout = layout(of: targetTy) else {
            diagnostics.error(
                .invalidCast,
                "cannot bit-cast `\(types.format(source, symbols: symbols))` to `\(types.format(targetTy, symbols: symbols))`: compile-time layout is unknown",
                at: span
            )
            return
        }
        if targetOnly { return }
        if holdsUnion(source) {
            diagnostics.error(
                .invalidCast,
                "cannot bit-cast from `\(types.format(source, symbols: symbols))`: it holds a `@repr(union)`, whose bytes may be uninitialized past the active field",
                at: span
            )
            return
        }
        if srcLayout.size != dstLayout.size {
            // `as` keeps the bits. Between two numbers, it is the value that was meant.
            var instead = ""
            if case .primitive(let from) = types[source], case .primitive(let to) = types[targetTy], from != .bool, to != .bool {
                instead = ": `as` keeps the bits; to convert the value, write `x.to[\(to.rawValue)]()`, and give a literal its type where it is bound"
            }
            diagnostics.error(
                .invalidCast,
                "cannot bit-cast `\(types.format(source, symbols: symbols))` (size \(srcLayout.size), align \(srcLayout.align)) to `\(types.format(targetTy, symbols: symbols))` (size \(dstLayout.size), align \(dstLayout.align))\(instead)",
                at: span
            )
            return
        }
        if srcLayout.hasPadding {
            diagnostics.error(
                .invalidCast,
                "cannot bit-cast from `\(types.format(source, symbols: symbols))`: source type contains padding bytes",
                at: span
            )
            return
        }
    }

    /// No tuple of two or more elements, no enum without a raw type, and no struct of
    /// two or more fields unless it is `@repr(C)` or `@repr(packed)`, at any depth.
    private func hasFixedLayout(_ typeID: TypeID) -> Bool {
        switch types[typeID] {
        case .tuple(let elems):
            return elems.count < 2 && elems.allSatisfy { hasFixedLayout($0) }
        case .optional:
            return false
        case .array(let elem, _):
            return hasFixedLayout(elem)
        case .nominal(let sym, _):
            switch symbols[sym] {
            case .struct(let s):
                let ordered = s.isC || s.isPacked || s.isUnion
                if s.fields.count >= 2 && !ordered { return false }
                return directHeldTypes(of: typeID).allSatisfy { hasFixedLayout($0) }
            case .enum(let e):
                return e.rawType != nil
            default:
                return true
            }
        default:
            return true
        }
    }

    /// Whether an argument of an instantiation is fixed: it names no parameter.
    public func isFixed(_ argument: TypeArg) -> Bool {
        switch argument {
        case .type(let t): return !mentionsTypeParamOrBrand(t)
        case .const(let c): return !c.isSymbolic
        case .row(let r): return !r.contains { mentionsTypeParamOrBrand($0.cap) }
        case .errors(let es): return !es.contains { mentionsTypeParamOrBrand($0) }
        case .pin(_, let value): return isFixed(value)
        }
    }

    /// Whether `argument` names `symbol`: of a protocol, in its own declaration, that
    /// is `Self`, until the type that conforms is known.
    public func names(_ argument: TypeArg, _ symbol: SymbolID) -> Bool {
        mentions(argument) { if case .nominal(symbol, _) = types[$0] { return true }; return false }
    }

    /// Whether a type that `argument` is made of is one that `found` says.
    public func mentions(_ argument: TypeArg, _ found: (TypeID) -> Bool) -> Bool {
        func within(_ type: TypeID) -> Bool {
            if found(type) { return true }
            switch types[type] {
            case .nominal(_, let args): return args.contains { mentions($0, found) }
            case .metatype(let inner), .assocType(let inner, _, _), .array(let inner, _), .optional(let inner): return within(inner)
            case .tuple(let parts): return parts.contains(where: within)
            case .errorSet(let members): return members.contains(where: within)
            case .function(_, _, _, _, let params, _, let thrown, let result):
                return params.contains { within($0.type) } || within(result) || (thrown.map(within) ?? false)
            default: return false
            }
        }
        switch argument {
        case .type(let type): return within(type)
        case .errors(let members): return members.contains(where: within)
        case .pin(_, let value): return mentions(value, found)
        case .const, .row: return false
        }
    }

    /// Whether `type` is `Self` in the protocol being checked. It has the markers
    /// that the protocol states, and no other (§7.3).
    private func isUnknownSelf(_ type: TypeID) -> Bool { projectionBounds[type]?.contains(type) == true }

    /// `argument` as it reads in an instantiation that fixes `subst`.
    public func substitute(argument: TypeArg, with subst: [SymbolID: TypeArg]) -> TypeArg {
        switch argument {
        case .type(let t): return .type(substitute(t, with: subst))
        case .const(let c):
            if c.isSymbolic { return .const(c.substituting(subst)) }
            return argument
        case .row(let r): return .row(substituteRow(r, with: subst))
        case .errors(let es): return .errors(types.errorMembers(types.errorSet(es.map { substitute($0, with: subst) })))
        case .pin(let name, let value): return .pin(name, substitute(argument: value, with: subst))
        }
    }

    private func mentionsTypeParamOrBrand(_ typeID: TypeID) -> Bool {
        switch types[typeID] {
        case .typeParam:
            return true
        case .nominal(_, let args):
            return args.contains { arg in
                switch arg {
                case .type(let t): return mentionsTypeParamOrBrand(t)
                case .const(let c): return c.isSymbolic
                case .const: return false
                case .row(let r): return r.contains { mentionsTypeParamOrBrand($0.cap) }
                case .errors(let es): return es.contains { mentionsTypeParamOrBrand($0) }
                case .pin: return true
                }
            }
        case .array(let elem, let count):
            if count.isSymbolic { return true }
            return mentionsTypeParamOrBrand(elem)
        case .optional(let inner):
            return mentionsTypeParamOrBrand(inner)
        case .tuple(let elems):
            return elems.contains { mentionsTypeParamOrBrand($0) }
        case .errorSet(let members):
            return members.contains { mentionsTypeParamOrBrand($0) }
        case .function(_, _, _, let brands, let params, let caps, let th, let ret):
            if !brands.isEmpty { return true }
            return params.contains { mentionsTypeParamOrBrand($0.type) }
                || caps.contains { mentionsTypeParamOrBrand($0.cap) }
                || (th.map { mentionsTypeParamOrBrand($0) } ?? false)
                || mentionsTypeParamOrBrand(ret)
        default:
            return false
        }
    }

    /// Whether every value of `bits` bits, or of the raw type, is a case.
    private func coversEveryPattern(_ e: EnumSymbol, bits: Int?) -> Bool {
        guard let raw = e.rawType, e.cases.allSatisfy({ $0.payloads.isEmpty }) else { return false }
        guard let width = bits ?? layout(of: raw).map({ $0.size * 8 }), width <= 16 else { return false }
        let values = Set(e.cases.compactMap { c -> Int64? in
            if case .int(let n) = c.rawValue { return n }
            return nil
        })
        return (0..<(1 << width)).allSatisfy { values.contains(Int64($0)) }
    }

    private func firstInvalidBitPatternType(in typeID: TypeID, visited: Set<TypeID> = []) -> String? {
        if visited.contains(typeID) { return nil }
        var next = visited
        next.insert(typeID)
        switch types[typeID] {
        case .primitive(.bool): return "Bool"
        case .primitive(.strConst): return "StrConst"
        case .optional: return "Optional"
        // Any bits would be called.
        case .function: return "a function pointer"
        case .nominal(let sym, _):
            if sym == symbols.ptrSym { return "Ptr" }
            if sym == symbols.mutPtrSym { return "MutPtr" }
            if case .enum(let e) = symbols[sym] {
                return coversEveryPattern(e, bits: nil) ? nil : "enum \(e.name)"
            }
            // §4.2: a `@bits(1)` `Bool` or an enum without gaps takes any pattern of its bits.
            if case .struct(let s) = symbols[sym], s.fields.contains(where: { $0.bits != nil }) {
                for field in s.fields {
                    if field.bits == 1 && field.type == types.boolType { continue }
                    if let bits = field.bits, case .nominal(let inner, _) = types[field.type],
                       case .enum(let e) = symbols[inner], coversEveryPattern(e, bits: bits) { continue }
                    if let bad = firstInvalidBitPatternType(in: field.type, visited: next) { return bad }
                }
                return nil
            }
            for child in directHeldTypes(of: typeID) {
                if let bad = firstInvalidBitPatternType(in: child, visited: next) { return bad }
            }
            return nil
        default:
            for child in directHeldTypes(of: typeID) {
                if let bad = firstInvalidBitPatternType(in: child, visited: next) { return bad }
            }
            return nil
        }
    }

    private func holdsUnion(_ typeID: TypeID, visited: Set<TypeID> = []) -> Bool {
        if visited.contains(typeID) { return false }
        if case .nominal(let sym, _) = types[typeID], case .struct(let s) = symbols[sym], s.isUnion { return true }
        return directHeldTypes(of: typeID).contains { holdsUnion($0, visited: visited.union([typeID])) }
    }

    private func firstInaccessibleStructField(
        in typeID: TypeID,
        fromFile: FileID,
        fromModule: ModuleID,
        visited: Set<TypeID> = []
    ) -> (structName: String, field: String)? {
        if visited.contains(typeID) { return nil }
        var next = visited
        next.insert(typeID)

        if case .nominal(let sym, _) = types[typeID], case .struct(let s) = symbols[sym] {
            for field in s.fields {
                if !isAccessible(
                    visibility: field.visibility,
                    declFileID: field.declFileID,
                    declModuleID: field.declModuleID,
                    fromFile: fromFile,
                    fromModule: fromModule
                ) {
                    return (s.name, field.name)
                }
            }
        }
        for child in directHeldTypes(of: typeID) {
            if let hidden = firstInaccessibleStructField(in: child, fromFile: fromFile, fromModule: fromModule, visited: next) {
                return hidden
            }
        }
        return nil
    }
}
