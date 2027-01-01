import VestraCore
import VestraDiagnostics
import VestraSyntax

// Rules of declarations that need every declaration resolved first.
extension TypeChecker {
    func checkDeclarationRules(in ast: SourceFileAST) {
        currentFile = ast.fileID
        currentModule = fileModules[ast.fileID]!
        currentAST = ast
        for declID in ast.declarations {
            checkAttributePlacement(declID)
            switch ast.arena[declID].kind {
            case .struct(let s):
                var members: [(String, SourceSpan)] = []
                for member in s.members {
                    switch member {
                    case .field(let f): members.append((f.name, f.span))
                    case .decl(let id): if let named = memberName(id) { members.append(named) }
                    case .deinit: break
                    }
                }
                checkUnique(members, "member", of: s.name)
                if let sym = declSymbols[ast.fileID]?[declID] { checkFinite(sym, s.name, at: s.span) }
            case .enum(let e):
                checkEnum(e, symbol: declSymbols[ast.fileID]?[declID])
            case .static(let st):
                for attribute in st.attributes where attribute.name == "repr" {
                    guard attribute.args.count == 1, case .call(_, let args) = ast.arena[attribute.args[0].expr].kind,
                          args.count == 1 else { continue }
                    _ = reprBytes(args[0].expr, of: "align", at: attribute.span)
                }
            default:
                break
            }
        }
    }

    /// §5.5: what has a `deinit` holds nothing `linear`. `self` is only read there.
    func checkDeinitBody(_ body: Block, owner: String, at span: SourceSpan) {
        if let selfType = currentSelfType,
           !rules.conforms(selfType, to: symbols.discardableProtoSym, typeParamBounds: typeParamBounds) {
            diagnostics.error(.linearNotConsumed, "`\(owner)` holds a `linear` value, so it may not declare a `deinit` (§5.5)", at: span)
        }
        // What it views may be gone by the time it runs (§5.4). One declared
        // `nonescaping` is reported where it is declared.
        if let selfType = currentSelfType, !declaredNonescaping(selfType),
           !rules.conforms(selfType, to: symbols.escapableProtoSym, typeParamBounds: typeParamBounds) {
            diagnostics.error(.typeMismatch, "`\(owner)` may hold a view, so it may not declare a `deinit`: what it views may be gone when it runs. A type parameter it holds needs `: Escapable` (§5.4)", at: span)
        }
        let savedMode = currentReceiverMode
        currentReceiverMode = .inout
        checkBlockInFreshScope(body, expected: types.unitType)
        currentReceiverMode = savedMode
    }

    private func declaredNonescaping(_ type: TypeID) -> Bool {
        guard case .nominal(let sym, _) = types[type] else { return false }
        switch symbols[sym] {
        case .struct(let s): return s.modifiers.contains(.nonescaping)
        case .enum(let e): return e.modifiers.contains(.nonescaping)
        default: return false
        }
    }

    /// The name of a member; `@when` has already removed what it leaves out.
    private func memberName(_ id: DeclID) -> (String, SourceSpan)? {
        switch currentAST.arena[id].kind {
        case .function(let f): return (f.name, f.span)
        case .const(let c): return (c.name, c.span)
        default: return nil
        }
    }

    private func checkUnique(_ names: [(String, SourceSpan)], _ what: String, of type: String) {
        var seen: Set<String> = []
        for (name, span) in names where !seen.insert(name).inserted {
            diagnostics.error(.typeMismatch, "`\(type)` has two \(what)s named `\(name)`: there is no overloading", at: span)
        }
    }

    private func checkEnum(_ e: EnumDecl, symbol: SymbolID?) {
        var cases: [(String, SourceSpan)] = [], others: [(String, SourceSpan)] = []
        for member in e.members {
            switch member {
            case .case(let c): cases.append((c.name, c.span))
            case .decl(let id): if let named = memberName(id) { others.append(named) }
            case .deinit: break
            }
        }
        checkUnique(cases, "case", of: e.name)
        checkUnique(others, "member", of: e.name)
        guard let symbol, case .enum(let sym) = symbols[symbol] else { return }
        checkFinite(symbol, e.name, at: e.span)
        guard let raw = sym.rawType else {
            for c in sym.cases where c.rawValue != nil {
                diagnostics.error(.typeMismatch, "`\(c.name)` has a raw value, but `\(e.name)` states no raw type", at: c.span)
            }
            return
        }
        guard case .primitive(let p) = types[raw], types.isInteger(raw) else {
            diagnostics.error(.typeMismatch, "the raw type of an enum is an integer type", at: e.span)
            return
        }
        let name = p.rawValue
        if name.hasSuffix("128") {
            checkWideRawValues(e, signed: !name.hasPrefix("UInt"), name: name)
            return
        }
        let width = name.hasSuffix("8") ? 8 : name.hasSuffix("16") ? 16 : name.hasSuffix("32") ? 32 : 64
        let isSigned = !name.hasPrefix("UInt")
        var next: Int64 = 0
        var used: Set<UInt64> = []
        for c in sym.cases {
            if !c.payloads.isEmpty {
                diagnostics.error(.typeMismatch, "a case of an enum with a raw type carries no payload", at: c.span)
            }
            var value = next
            var outOfRange = false
            switch c.rawValue {
            case .int(let v):
                value = v
                if isSigned {
                    let low: Int64 = width == 64 ? .min : -(1 << (width - 1))
                    let high: Int64 = width == 64 ? .max : (1 << (width - 1)) - 1
                    outOfRange = v < low || v > high
                } else {
                    let high: Int64 = width == 64 ? .max : (1 << width) - 1
                    outOfRange = v < 0 || v > high
                }
            case .uint(let u):
                value = Int64(truncatingIfNeeded: u)
                if isSigned {
                    outOfRange = true
                } else {
                    let high: UInt64 = width == 64 ? .max : (1 << width) - 1
                    outOfRange = u > high
                }
            default:
                break
            }
            if outOfRange {
                diagnostics.error(.typeMismatch, "the raw value of `\(c.name)` does not fit `\(name)`", at: c.span)
            }
            if !used.insert(UInt64(bitPattern: value)).inserted {
                diagnostics.error(.typeMismatch, "two cases of `\(e.name)` have the raw value \(isSigned ? "\(value)" : "\(UInt64(bitPattern: value))")", at: c.span)
            }
            next = value &+ 1
        }
    }

    private func checkWideRawValues(_ e: EnumDecl, signed: Bool, name: String) {
        var next = WideLiteral()
        var used: Set<WideLiteral> = []
        for case .case(let c) in e.members {
            let value = c.rawValue.flatMap { WideLiteral($0, in: currentAST) } ?? next
            if let written = c.rawValue, WideLiteral(written, in: currentAST) == nil {
                diagnostics.error(.unimplemented, "a 128-bit raw value that is not written as a number", at: currentAST.arena[written].span)
                continue
            }
            if !c.payloads.isEmpty {
                diagnostics.error(.typeMismatch, "a case of an enum with a raw type carries no payload", at: c.span)
            }
            if !value.fits(signed: signed) {
                diagnostics.error(.typeMismatch, "the raw value of `\(c.name)` does not fit `\(name)`", at: c.span)
            }
            if !used.insert(value).inserted {
                diagnostics.error(.typeMismatch, "two cases of `\(e.name)` have the same raw value", at: c.span)
            }
            next = value.next
        }
    }

    /// A type that holds itself by value has no size.
    private func checkFinite(_ symbol: SymbolID, _ name: String, at span: SourceSpan) {
        var pending = rules.directHeldTypes(of: nominalSelfType(symID: symbol, genericParams: genericParams(of: symbol)))
        var seen: Set<TypeID> = []
        while let type = pending.popLast(), seen.count < 500 {
            guard seen.insert(type).inserted else { continue }
            if case .nominal(symbol, _) = types[type] {
                diagnostics.error(.typeMismatch, "`\(name)` holds itself by value, so it has no size: hold it behind a `Box` or a pointer", at: span)
                return
            }
            pending += rules.directHeldTypes(of: type)
        }
    }
}

extension TypeChecker {
    /// §4.1: a literal fits the type it takes.
    func checkLiteralRange(_ raw: String, negated: Bool, _ type: TypeID, at span: SourceSpan) {
        guard case .primitive(let p) = types[unwrapOptionalIfNeeded(type)], p.isInteger else { return }
        let name = p.rawValue
        if name.hasSuffix("128") { return }
        let width = name.hasSuffix("8") ? 8 : name.hasSuffix("16") ? 16 : name.hasSuffix("32") ? 32 : 64
        let isSigned = !name.hasPrefix("UInt")
        let largest: UInt64 = isSigned ? (UInt64(1) << (width - 1)) - (negated ? 0 : 1)
            : (width == 64 ? .max : (UInt64(1) << width) - 1)
        let magnitude: UInt64?
        switch parseIntConstValue(raw) {
        case .int(let v): magnitude = v.magnitude
        case .uint(let v): magnitude = v
        default: magnitude = nil
        }
        if magnitude.map({ $0 > largest }) ?? true {
            diagnostics.error(.typeMismatch, "`\(negated ? "-" : "")\(raw)` does not fit `\(name)`", at: span)
        }
    }

    /// Whether an integer literal is exactly a value of the float type.
    func floatHolds(_ raw: String, _ type: PrimitiveKind) -> Bool {
        let value: UInt64
        switch parseIntConstValue(raw) {
        case .int(let v): value = v.magnitude
        case .uint(let v): value = v
        default: return false
        }
        if value == 0 { return true }
        let significant = 64 - value.leadingZeroBitCount - value.trailingZeroBitCount
        return significant <= (type.rawValue.hasSuffix("32") ? 24 : type.rawValue.hasSuffix("16") ? 11 : 53)
    }

    /// A shift by an amount out of range, or a division by zero, written out.
    func checkConstantOperand(_ op: BinaryOp, _ type: TypeID, _ rhs: ExprID) {
        if op == .shl || op == .shr { return checkConstantShift(rhs, of: type) }
        guard case .intLiteral(let raw) = currentAST.arena[rhs].kind,
              case .int(let value) = parseIntConstValue(raw), types.isInteger(type) else { return }
        let at = currentAST.arena[rhs].span
        if op == .div || op == .rem {
            if value == 0 { diagnostics.error(.typeMismatch, "division by zero", at: at) }
        }
    }

    /// §12: what may be read or written through a raw pointer, by volatile access or atomically.
    func checkPointerElement(_ element: TypeID, operation: String, at span: SourceSpan) {
        func require(_ proto: SymbolID) {
            if !rules.conforms(element, to: proto, typeParamBounds: typeParamBounds) {
                diagnostics.error(.typeMismatch, "\(operation) needs `\(types.format(element, symbols: symbols))` to be `\(symbols.name(of: proto))` (§12.1)", at: span)
            }
        }
        require(symbols.escapableProtoSym)
        if operation == "`load`" { require(symbols.copyableProtoSym) }
        if operation == "`store`" { require(symbols.discardableProtoSym) }
    }

    func checkAtomicElement(_ element: TypeID, at span: SourceSpan) {
        func isWord(_ type: TypeID) -> Bool {
            switch types[type] {
            case .primitive(let p): return p.isInteger && !p.rawValue.hasSuffix("128") || type == types.boolType
            case .nominal(let sym, _): return sym == symbols.ptrSym || sym == symbols.mutPtrSym
            case .typeParam(let param): atomicParams.insert(param); return true
            case .error: return true
            default: return false
            }
        }
        var allowed = isWord(element)
        if case .optional(let inner) = types[element], case .nominal(let sym, _) = types[inner] {
            allowed = sym == symbols.ptrSym || sym == symbols.mutPtrSym
        }
        if case .array(let elem, let count) = types[element], elem == types.intern(.primitive(.uint)), count.asInt == 2 {
            allowed = true
        }
        if !allowed {
            diagnostics.error(.typeMismatch, "`\(types.format(element, symbols: symbols))` has no `Atomic`: only the lock-free primitives and pointers do (§12.2)", at: span)
        }
    }
}

extension TypeChecker {
    func isVolatileWidth(_ type: TypeID) -> Bool {
        switch types[type] {
        case .primitive(let p): return p.isInteger || p.isFloat
        case .typeParam(let param): volatileParams.insert(param); return true
        case .error: return true
        default: return false
        }
    }

    /// Checks each argument for a type parameter that an atomic or volatile access
    /// is made at, through however many generics pass it on (§12.2).
    /// §6.3: every field of a packed struct is `Trivial`.
    func checkPackedFields() {
        for symbol in symbols.symbols {
            guard case .struct(let s) = symbol, s.isPacked else { continue }
            var bounds = typeParamBounds
            for param in s.genericParams {
                if case .type(let own) = param.kind { bounds[param.symbol] = own }
            }
            for field in s.fields where field.type != types.errorType
                && !rules.conforms(field.type, to: symbols.trivialProtoSym, typeParamBounds: bounds) {
                currentFile = field.declFileID
                diagnostics.error(.typeMismatch, "every field of a packed struct is `Trivial`, and `\(field.name)` is not (§6.3)", at: field.span)
            }
        }
    }

    func checkElementArguments() {
        var uses = typeArgumentUses
        for call in genericCalls {
            for (param, argument) in call.arguments {
                if case .type(let type) = argument { uses.append((param, type, call.span)) }
            }
        }
        var changed = true
        while changed {
            changed = false
            for use in uses {
                guard case .typeParam(let inner) = types[use.argument] else { continue }
                if atomicParams.contains(use.param) && atomicParams.insert(inner).inserted { changed = true }
                if volatileParams.contains(use.param) && volatileParams.insert(inner).inserted { changed = true }
            }
        }
        var reported: Set<SourceSpan> = []
        for use in uses.sorted(by: { ($0.span.fileID.rawValue, $0.span.start) < ($1.span.fileID.rawValue, $1.span.start) }) {
            if case .typeParam = types[use.argument] { continue }
            if atomicParams.contains(use.param), reported.insert(use.span).inserted {
                checkAtomicElement(use.argument, at: use.span)
            }
            if volatileParams.contains(use.param), !isVolatileWidth(use.argument), reported.insert(use.span).inserted {
                diagnostics.error(.typeMismatch, "`\(types.format(use.argument, symbols: symbols))` cannot be loaded or stored volatile: an integer or float (§12.2)", at: use.span)
            }
        }
    }
}

extension TypeChecker {
    /// No protocol refines itself. A cycle is reported and cut, so that what walks
    /// the refinements ends.
    func breakProtocolCycles() {
        for index in 0..<symbols.symbols.count {
            let start = SymbolID(UInt32(index))
            guard case .protocol(let p) = symbols[start] else { continue }
            var seen: Set<SymbolID> = [], work = p.superProtocols
            while let next = work.popLast() {
                guard case .nominal(let symbol, _) = types[next], case .protocol(let parent) = symbols[symbol] else { continue }
                if symbol == start {
                    diagnostics.error(.typeMismatch, "protocol `\(p.name)` refines itself", at: p.span)
                    var cut = p
                    cut.superProtocols = []
                    symbols.updateSymbol(start) { $0 = .protocol(cut) }
                    break
                }
                if seen.insert(symbol).inserted { work += parent.superProtocols }
            }
        }
    }
}

extension TypeChecker {
    /// The bounds of each `some P` written in a type.
    private func opaqueBounds(in type: TypeID) -> [[TypeID]] {
        switch types[type] {
        case .someBound(let bounds, _): return [bounds]
        case .optional(let inner): return opaqueBounds(in: inner)
        case .array(let element, _): return opaqueBounds(in: element)
        case .tuple(let elements): return elements.flatMap { opaqueBounds(in: $0) }
        case .nominal(_, let args):
            return args.flatMap { arg -> [[TypeID]] in
                if case .type(let t) = arg { return opaqueBounds(in: t) }
                return []
            }
        case .function(_, _, _, _, let params, _, _, let result):
            return params.flatMap { opaqueBounds(in: $0.type) } + opaqueBounds(in: result)
        default: return []
        }
    }

    /// The arguments each protocol is asked for by `bound` and what it refines,
    /// where they name no parameter.
    private func gatherArguments(of bound: TypeID, into found: inout [SymbolID: Set<[TypeArg]>], visited: inout Set<TypeID>) {
        guard visited.insert(bound).inserted, case .nominal(let symbol, let args) = types[bound],
              case .protocol(let p) = symbols[symbol] else { return }
        let positional = args.filter { if case .pin = $0 { return false }; return true }
        let concrete = positional.allSatisfy { arg in
            if case .type(let t) = arg { return !mentionsParameter(t) }
            return true
        }
        if !positional.isEmpty, concrete { found[symbol, default: []].insert(positional) }
        let substitution = rules.buildSubstitution(params: p.genericParams, args: positional)
        for parent in p.superProtocols {
            gatherArguments(of: rules.substitute(parent, with: substitution), into: &found, visited: &visited)
        }
    }

    private func mentionsParameter(_ type: TypeID) -> Bool {
        switch types[type] {
        case .typeParam, .assocType, .error: return true
        case .optional(let inner): return mentionsParameter(inner)
        case .array(let element, _): return mentionsParameter(element)
        case .tuple(let elements): return elements.contains { mentionsParameter($0) }
        case .nominal(_, let args):
            return args.contains { arg in
                if case .type(let t) = arg { return mentionsParameter(t) }
                return false
            }
        default: return false
        }
    }

    private func requireSatisfiable(_ bounds: [TypeID], at span: SourceSpan) {
        var found: [SymbolID: Set<[TypeArg]>] = [:], visited: Set<TypeID> = []
        for bound in bounds { gatherArguments(of: bound, into: &found, visited: &visited) }
        for (symbol, arguments) in found where arguments.count > 1 {
            diagnostics.error(.duplicateConformance, "no type meets these bounds: it conforms to `\(symbols.name(of: symbol))` once, whatever the arguments (§7.3)", at: span)
            return
        }
    }

    /// §7.3: bounds that no type can meet are an error, and `some P` is not the
    /// type of a field, a payload or a `static`.
    func checkWrittenBounds() {
        func check(_ generics: [GenericParamInfo], at span: SourceSpan) {
            for param in generics {
                if case .type(let bounds) = param.kind { requireSatisfiable(bounds, at: span) }
            }
        }
        func refuseOpaque(_ type: TypeID, _ what: String, at span: SourceSpan) {
            if !opaqueBounds(in: type).isEmpty {
                diagnostics.error(.typeMismatch, "\(what) may not have a `some` type (§7.3)", at: span)
            }
        }
        for symbol in symbols.symbols {
            switch symbol {
            case .func(let f):
                currentFile = f.declFileID
                check(f.genericParams, at: f.span)
                for type in f.params.map(\.type) + [f.returnType] {
                    for bounds in opaqueBounds(in: type) { requireSatisfiable(bounds, at: f.span) }
                }
            case .struct(let s):
                currentFile = s.declFileID
                check(s.genericParams, at: s.span)
                for field in s.fields { refuseOpaque(field.type, "a field", at: field.span) }
            case .enum(let e):
                currentFile = e.declFileID
                check(e.genericParams, at: e.span)
                for payload in e.cases.flatMap(\.payloads) { refuseOpaque(payload.type, "a payload", at: e.span) }
            case .protocol(let p):
                currentFile = p.declFileID
                check(p.genericParams, at: p.span)
            default:
                break
            }
        }
    }
}

extension TypeChecker {
    /// §7.2: in a chain of instantiations, each needed by the body of the one
    /// before, a generic function occurs with at most 64 lists of arguments, and
    /// no type is nested more than 64 deep.
    func checkInstantiationLimits() {
        var functions: [(span: SourceSpan, symbol: SymbolID)] = []
        for (index, symbol) in symbols.symbols.enumerated() {
            if case .func(let f) = symbol { functions.append((f.span, SymbolID(UInt32(index)))) }
        }
        func contains(_ outer: SourceSpan, _ inner: SourceSpan) -> Bool {
            outer.fileID == inner.fileID && outer.start <= inner.start && inner.end <= outer.end
        }
        // What a `comptime` branch leaves out is not needed, and is not followed.
        var comptime: [SourceSpan] = []
        for ast in allASTs.values {
            for expr in ast.arena.exprs {
                switch expr.kind {
                case .comptimeExpr, .comptimeBlock: comptime.append(expr.span)
                default: break
                }
            }
        }
        var calls: [SymbolID: [GenericCall]] = [:]
        for call in genericCalls where !comptime.contains(where: { contains($0, call.span) }) {
            let owner = functions.filter { contains($0.span, call.span) }.min { $0.span.end - $0.span.start < $1.span.end - $1.span.start }
            if let owner { calls[owner.symbol, default: []].append(call) }
        }

        struct Instance: Hashable { let function: SymbolID; let arguments: [SymbolID: TypeArg] }
        var done: Set<Instance> = []
        var chain: [SymbolID: Set<[SymbolID: TypeArg]>] = [:]
        var failed = false
        var depths: [TypeID: Int] = [:]
        func follow(_ instance: Instance) {
            guard !failed, done.count < 5000, done.insert(instance).inserted else { return }
            for call in calls[instance.function] ?? [] where !failed {
                let arguments = call.arguments.mapValues { rules.substitute(argument: $0, with: instance.arguments) }
                for (parameter, argument) in arguments where lanesNeeded.contains(parameter) {
                    if case .const(let count) = argument, count.asInt == 0 {
                        currentFile = call.span.fileID
                        diagnostics.error(.typeMismatch, "`\(symbols.name(of: call.callee))` takes the least or greatest lane, and there are none here (§11)", at: call.span)
                    }
                }
                let tooDeep = arguments.values.contains { if case .type(let t) = $0 { return depth(of: t, &depths) > 64 } else { return false } }
                let seen = chain[call.callee]?.contains(arguments) ?? false
                if tooDeep || (!seen && (chain[call.callee]?.count ?? 0) >= 64) {
                    failed = true
                    currentFile = call.span.fileID
                    diagnostics.error(.typeMismatch, "this needs `\(symbols.name(of: call.callee))` at larger and larger arguments, without end (§7.2)", at: call.span)
                    return
                }
                if !seen { chain[call.callee, default: []].insert(arguments) }
                follow(Instance(function: call.callee, arguments: instance.arguments.merging(arguments) { _, new in new }))
                if !seen { chain[call.callee]?.remove(arguments) }
            }
        }
        for function in calls.keys.sorted(by: { $0.rawValue < $1.rawValue }) {
            follow(Instance(function: function, arguments: [:]))
        }
    }

    /// How deep a type nests, each type worked out once however often it is
    /// repeated: a tuple of pairs is walked as many times as it has leaves.
    private func depth(of type: TypeID, _ known: inout [TypeID: Int]) -> Int {
        if let found = known[type] { return found }
        known[type] = 1
        let parts: [TypeID]
        switch types[type] {
        case .optional(let inner): parts = [inner]
        case .array(let element, _): parts = [element]
        case .tuple(let elements): parts = elements
        case .nominal(_, let args):
            parts = args.compactMap { if case .type(let t) = $0 { return t } else { return nil } }
        case .function(_, _, _, _, let params, _, _, let result): parts = params.map(\.type) + [result]
        default: parts = []
        }
        let result = parts.map { depth(of: $0, &known) + 1 }.max() ?? 1
        known[type] = result
        return result
    }
}

// §7.3: the standard protocols and the types they use are not declared again.
extension TypeChecker {
    func checkReservedNames(in ast: SourceFileAST) {
        let reserved: Set<String> = ["Eq", "Ord", "Hash", "Clone", "Ordering", "Hasher"]
        func check(_ name: String, _ kind: String, at span: SourceSpan) {
            guard reserved.contains(name) else { return }
            diagnostics.error(.duplicateMember, "`\(name)` is a standard name: no \(kind) is declared under it (§7.3)", at: span)
        }
        func check(_ generics: [GenericParam]) {
            for param in generics {
                switch param.kind {
                case .type(let name, _), .capabilityRow(let name, _), .errorSet(let name, _):
                    check(name, "type parameter", at: param.span)
                case .constant:
                    break
                }
            }
        }
        // No declaration of a module, of any kind, takes one.
        for id in ast.declarations {
            let node = ast.arena[id]
            switch node.kind {
            case .function(let d): check(d.name, "function", at: node.span)
            case .const(let d): check(d.name, "constant", at: node.span)
            case .static(let d): check(d.name, "`static`", at: node.span)
            default: break
            }
        }
        for node in ast.arena.decls {
            switch node.kind {
            case .function(let d): check(d.generics)
            case .struct(let d):
                check(d.name, "type", at: node.span)
                check(d.generics)
            case .enum(let d):
                check(d.name, "type", at: node.span)
                check(d.generics)
            case .protocol(let d):
                check(d.name, "protocol", at: node.span)
                check(d.generics)
                for case .assocType(let name, _, let span) in d.members { check(name, "type", at: span) }
            case .typeAlias(let d):
                check(d.name, "type", at: node.span)
                check(d.generics)
            case .extension(let d): check(d.generics)
            case .derive(let d): check(d.generics)
            default: break
            }
        }
    }
}

/// A number of up to 128 bits as written, for a raw value (§6.2).
    public struct WideLiteral: Hashable {
        var negative = false, high: UInt64 = 0, low: UInt64 = 0, overflowed = false

        /// The value times `factor`, plus `digit`, as a magnitude.
        mutating func append(_ digit: UInt64, radix factor: UInt64) {
            let (carry, product) = low.multipliedFullWidth(by: factor)
            let (sum, lowCarry) = product.addingReportingOverflow(digit)
            let (scaled, tooWide) = high.multipliedReportingOverflow(by: factor)
            let (top, topCarry) = scaled.addingReportingOverflow(carry + (lowCarry ? 1 : 0))
            (high, low) = (top, sum)
            overflowed = overflowed || tooWide || topCarry
        }

        func fits(signed: Bool) -> Bool {
            if overflowed { return false }
            if !signed { return !negative || (high == 0 && low == 0) }
            return high < 1 << 63 || negative && high == 1 << 63 && low == 0
        }

        var next: WideLiteral {
            var value = self
            if negative {
                value.low &-= 1
                if low == 0 { value.high &-= 1 }
                value.negative = value.high != 0 || value.low != 0
            } else {
                value.append(1, radix: 1)
            }
            return value
        }

    /// A literal, negated or not, and nothing else.
    public init?(_ expr: ExprID, in ast: SourceFileAST) {
        switch ast.arena[expr].kind {
        case .intLiteral(let raw):
            self.init(digits: raw, negative: false)
        case .unary(.negate, let inner):
            guard let value = WideLiteral(inner, in: ast) else { return nil }
            self = value
            negative = !value.negative && (value.high != 0 || value.low != 0)
        default:
            return nil
        }
    }

    init() {}

    public init?(digits text: String, negative: Bool) {
        var digits = Substring(text.replacingOccurrences(of: "_", with: ""))
        let radix: UInt64 = digits.hasPrefix("0x") ? 16 : digits.hasPrefix("0o") ? 8 : digits.hasPrefix("0b") ? 2 : 10
        if radix != 10 { digits = digits.dropFirst(2) }
        for digit in digits {
            guard let n = digit.hexDigitValue else { return nil }
            append(UInt64(n), radix: radix)
        }
        self.negative = negative && (high != 0 || low != 0)
    }

    public var tag: Tag {
        guard case .wide(let high, let low) = twosComplement else { return 0 }
        return Tag(low, high: high)
    }

    /// As a tag holds it: a negative one in two's complement.
    public var twosComplement: ConstArgValue {
        if !negative { return .wide(high: high, low: low) }
        return .wide(high: ~high &+ (low == 0 ? 1 : 0), low: 0 &- low)
    }
}
