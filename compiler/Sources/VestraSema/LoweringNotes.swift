import VestraCore
import VestraSyntax

// Recording what code generation reads (`LoweringTables`). Nothing here judges a
// program.
extension TypeChecker {
    /// `from` is used where `to` is expected.
    func noteConversion(_ expr: ExprID, from source: TypeID, to target: TypeID) {
        // Wherever a named function becomes a value: a call argument, a binding,
        // a `return`, a field, an element (§5.4).
        var function = target
        if case .optional(let inner) = types[target] { function = inner }
        if case .function = types[function], source != target {
            checkFunctionValueViewBounds(exprID: expr, targetType: function, at: currentAST.arena[expr].span)
        }
        let isLiteral = source == types.intLiteralType || source == types.floatLiteralType
        var steps = conversionSteps(from: source, to: target)
        // One already made into another view is told of that view from then on,
        // which must not lose how it was made.
        var source = source
        if let old = tables.conversions[currentFile]?[expr], old.source != source, old.steps.first == .formDyn,
           case .dynBound = types[source], otherView(old.source, wanted: old.target) == source {
            if old.target == target { return }
            steps = old.steps.filter { $0 != .wrapOptional } + steps
            source = old.source
        }
        guard !steps.isEmpty || isLiteral && target != source && target != types.errorType else { return }
        tables.conversions[currentFile, default: [:]][expr] = Coercion(source: source, target: target, steps: steps)
    }

    func dropWraps(_ expr: ExprID) {
        if tables.conversions[currentFile]?[expr]?.steps.contains(.wrapOptional) == true {
            tables.conversions[currentFile]?[expr] = nil
        }
    }

    private func optionalLayers(_ type: TypeID) -> Int {
        if case .optional(let inner) = types[type] { return 1 + optionalLayers(inner) }
        return 0
    }

    private func conversionSteps(from source: TypeID, to target: TypeID) -> [Coercion.Step] {
        if source == target || source == types.errorType || source == types.neverType { return [] }
        switch types[target] {
        case .dynBound:
            // A view that has the same table is the same two words.
            if case .dynBound(let have) = types[source] {
                guard otherView(source, wanted: target) != nil, case .dynBound(let wanted) = types[target],
                      tabled(have) != tabled(wanted) else { return [] }
            }
            return [.formDyn]
        case .optional(let inner):
            // An optional is wrapped again where more layers are wanted.
            if optionalLayers(source) >= optionalLayers(target) { return [] }
            return conversionSteps(from: source, to: inner) + [.wrapOptional]
        case .nominal(let sym, _) where sym == symbols.spanSym:
            if case .nominal(let from, _) = types[source], from == symbols.mutSpanSym { return [.viewMutSpanAsSpan] }
            return []
        case .function(let traits, _, let isNonescaping, _, _, _, _, _):
            // Any other function type is a bound, which no value has (§7.2).
            guard isNonescaping || traits.contains(.pointer) else { return [] }
            switch types[source] {
            case .function, .closure: return [.functionValue]
            // What a bound stands for is made into one in each instance.
            case .typeParam, .someBound: return functionBound(of: source) == nil ? [] : [.functionValue]
            default: return []
            }
        default:
            return []
        }
    }

    /// What `base.name` turned out to be. It mirrors the order of `lookupMember`.
    func noteMember(_ expr: ExprID, of base: TypeID, name: String) {
        tables.members[currentFile, default: [:]][expr] = resolvedMember(expr, of: base, name: name)
    }

    private func resolvedMember(_ expr: ExprID, of base: TypeID, name: String) -> MemberResolution? {
        let builtin = BuiltinMember(rawValue: name).map { MemberResolution.builtin($0) }
        func called() -> MemberResolution? {
            guard let symbol = calleeFuncSymbol[expr], case .func(let f) = symbols[symbol] else { return nil }
            return f.isStatic ? .staticMethod(symbol) : .method(symbol)
        }
        var isStaticAccess = false
        var type = base
        switch types[base] {
        case .module(let module):
            return symbols[module].members[name].map { .moduleMember($0) }
        case .metatype(let inner):
            isStaticAccess = true
            type = inner
        default:
            break
        }
        if case .nominal(let owner, _) = types[type] {
            switch symbols[owner] {
            case .struct(let s):
                if isStaticAccess {
                    if let method = s.staticMethods[name] { return .staticMethod(method) }
                    if let constant = s.consts[name] { return .constant(constant) }
                }
                // Also through the name of a capability in scope (§8.1).
                if let index = s.fields.firstIndex(where: { $0.name == name }) { return .field(owner: owner, index: index) }
                if let method = s.methods[name] { return .method(method) }
            case .enum(let e):
                if isStaticAccess {
                    if let index = e.cases.firstIndex(where: { $0.name == name }) { return .enumCase(owner, index: index) }
                    if let method = e.staticMethods[name] { return .staticMethod(method) }
                    if let constant = e.consts[name] { return .constant(constant) }
                } else if let method = e.methods[name] {
                    return .method(method)
                }
            default:
                break
            }
        }
        return called() ?? builtin
    }

    func noteImplicitCase(_ expr: ExprID, _ owner: SymbolID, _ name: String) {
        guard case .enum(let e) = symbols[owner], let index = e.cases.firstIndex(where: { $0.name == name }) else { return }
        tables.members[currentFile, default: [:]][expr] = .enumCase(owner, index: index)
    }

    /// The callee without the arguments written in brackets.
    private func bare(_ callee: ExprID) -> ExprID {
        if case .bracketApply(let inner, _) = currentAST.arena[callee].kind { return inner }
        return callee
    }

    /// The callee of an operation the compiler knows, or `nil` if it has no name.
    func builtinCallee(_ callee: ExprID) -> CallInfo.Callee? {
        let named = bare(callee)
        if case .builtin(let member)? = tables.members[currentFile]?[named] { return .builtin(member) }
        // `volatileLoad` and `volatileStore` are named as functions are.
        if let symbol = calleeFuncSymbol[named] { return .function(symbol) }
        switch currentAST.arena[named].kind {
        case .member(_, let name), .ident(let name): return BuiltinMember(rawValue: name).map { .builtin($0) }
        default: return nil
        }
    }

    func noteCall(
        _ expr: ExprID, _ callee: CallInfo.Callee, substitution: [SymbolID: TypeArg] = [:],
        parameters: [CallInfo.Argument], variadic: [Int] = [], signature: TypeID
    ) {
        tables.calls[currentFile, default: [:]][expr] = CallInfo(
            callee: callee, substitution: substitution, parameters: parameters, variadic: variadic, signature: signature)
    }

    /// A call of a function, a method, a case or a function value.
    func noteFunctionCall(
        _ expr: ExprID, _ signature: TypeID, args: [CallArg], slots: [Int],
        function: FuncSymbol?, substitution: [SymbolID: TypeArg]
    ) {
        guard case .function(_, _, _, _, let params, _, _, _) = types[callableSignature(signature)] else { return }
        var all = substitution
        if let explicit = tables.instantiations[currentFile]?[expr] { all.merge(explicit) { inferred, _ in inferred } }

        let callee: CallInfo.Callee
        switch tables.members[currentFile]?[bare(expr)] {
        case .enumCase(let owner, let index): callee = .enumCase(owner, index: index)
        case .builtin(let name): callee = .builtin(name)
        default:
            if let symbol = calleeFuncSymbol[expr] ?? calleeFuncSymbol[bare(expr)], function != nil {
                callee = function?.ownerType == nil ? .function(symbol) : .method(symbol)
            } else {
                callee = .value(signature)
            }
        }
        let written = Dictionary(slots.enumerated().map { ($0.element, $0.offset) }) { first, _ in first }
        let parameters = params.indices.map { index -> CallInfo.Argument in
            if let argument = written[index], argument < args.count { return .written(argument) }
            if let function, index < function.params.count, function.params[index].hasDefault { return .defaulted }
            return .omitted
        }
        noteCall(
            expr, callee, substitution: all, parameters: parameters,
            variadic: args.indices.filter { slots[$0] >= params.count },
            signature: rules.substitute(signature, with: all))
    }
}
