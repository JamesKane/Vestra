import VestraCore
import VestraDiagnostics
import VestraSyntax

// §4.3: a `@thread_local static` is reached only by `name.access(f)`.

extension TypeChecker {
    /// The thread-local that a name stands for, with its module or without.
    func threadLocal(_ expr: ExprID) -> (symbol: SymbolID, info: StaticSymbol)? {
        let found: SymbolID?
        switch currentAST.arena[expr].kind {
        case .ident(let name) where lookupLocal(name) == nil && genericScope[name] == nil:
            found = symbols[currentModule].members[name]
        case .member(let base, let name):
            // The full name of a module means that, here as anywhere else.
            found = fullModuleName(base, name) != nil ? nil : module(base).flatMap { symbols[$0].members[name] }
        default:
            return nil
        }
        guard let found, case .staticVar(let s) = symbols[found], s.isThreadLocal else { return nil }
        return (found, s)
    }

    /// The module that an expression names. An ambiguous name is left to who
    /// reports it.
    private func module(_ expr: ExprID) -> ModuleID? {
        switch currentAST.arena[expr].kind {
        case .ident(let name):
            guard lookupLocal(name) == nil, genericScope[name] == nil, symbols[currentModule].members[name] == nil,
                  ambiguousImports[currentFile]?[name] == nil else { return nil }
            return fileImports[currentFile]?[name]
        case .member(let base, let name): return fullModuleName(base, name)
        default: return nil
        }
    }

    /// The type of `name.access`, which is `access[R, using C, throws E](f: nonescaping
    /// (T) using C throws(E) -> R) using C throws(E) -> R`.
    func threadLocalAccess(_ symbol: SymbolID, _ info: StaticSymbol, exprID: ExprID) -> TypeID {
        let accessor: SymbolID
        if let found = threadLocalAccessors.first(where: { $0.value == symbol })?.key {
            accessor = found
        } else {
            let result = symbols.addSymbol(.genericTypeParam(name: "R", isBrand: false))
            let row = symbols.addSymbol(.capabilityRowParam(name: "C"))
            let errors = symbols.addSymbol(.genericTypeParam(name: "E", isBrand: false))
            let resultTy = types.intern(.typeParam(result))
            let errorsTy = types.intern(.typeParam(errors))
            let capabilities = [CapEntry(cap: types.intern(.typeParam(row)), isInout: false)]
            let body = types.function(
                isNonescaping: true, params: [FnParamType(mode: .read, type: info.type)],
                capabilities: capabilities, throwsType: errorsTy, returnType: resultTy)
            var f = FuncSymbol(
                name: "access", visibility: .public, attributes: [], isComptime: false, isStatic: false,
                receiverMode: .read, declFileID: info.declFileID, declModuleID: info.declModuleID, ownerType: nil,
                span: info.span, returnType: resultTy, isBuiltin: true)
            f.params = [FuncParamInfo(label: nil, name: "f", mode: .read, type: body, hasDefault: false)]
            f.genericParams = [
                GenericParamInfo(symbol: result, name: "R", kind: .type(bounds: [])),
                GenericParamInfo(symbol: row, name: "C", kind: .capabilityRow(bounds: [])),
                GenericParamInfo(symbol: errors, name: "E", kind: .errorSet(bounds: [])),
            ]
            f.capabilities = capabilities
            f.throwsType = errorsTy
            accessor = symbols.addSymbol(.func(f))
            threadLocalAccessors[accessor] = symbol
        }
        guard case .func(let f) = symbols[accessor] else { return types.errorType }
        calleeFuncSymbol[exprID] = accessor
        pendingGenericFunc[exprID] = (accessor, [])
        return funcType(of: f, subst: [:])
    }

    /// §12.3: integers of at least 32 bits, `Float64` and pointers.
    func checkVariadicArgument(_ ty: TypeID, _ arg: CallArg) {
        if arg.label != nil || arg.isInout {
            diagnostics.error(.typeMismatch, "a variable argument has no label and no `&`", at: arg.span)
        }
        let fits: Bool
        switch types[ty] {
        case .primitive(let p): fits = ["Int", "UInt", "Int64", "UInt64", "Int32", "UInt32", "Float64"].contains(p.rawValue)
        case .nominal(let sym, _): fits = sym == symbols.ptrSym || sym == symbols.mutPtrSym
        // A float literal with no context is a `Float64` (§4.1).
        default: fits = ty == types.errorType || ty == types.floatLiteralType
        }
        if !fits {
            diagnostics.error(.typeMismatch, "a variable argument is an integer of at least 32 bits, a `Float64` or a pointer, not `\(types.format(ty, symbols: symbols))` (§12.3)", at: arg.span)
        }
    }

    /// Neither the result, an error, nor a suspension may carry a view of one
    /// thread's instance to another.
    func checkThreadLocalAccess(_ callee: SymbolID, _ inferred: [SymbolID: TypeArg], at span: SourceSpan) {
        guard threadLocalAccessors[callee] != nil, case .func(let f) = symbols[callee] else { return }
        for param in f.genericParams {
            switch inferred[param.symbol] {
            // An unbounded row parameter may stand for a row with `Suspend` in it.
            case .row(let row) where row.contains(where: { isSuspend($0.cap) || mayHoldSuspend($0.cap) }):
                diagnostics.error(.rowBound, "the function given to `access` may not suspend: a fiber could resume on another thread (§4.3)", at: span)
            case .type(let result) where !rules.conforms(result, to: symbols.escapableProtoSym, typeParamBounds: typeParamBounds):
                diagnostics.error(.viewEscapes, "what `access` returns must be `Escapable`: a view of a thread-local may not leave it (§4.3)", at: span)
            case .errors(let members) where members.contains(where: { !rules.conforms($0, to: symbols.escapableProtoSym, typeParamBounds: typeParamBounds) }):
                diagnostics.error(.viewEscapes, "what `access` throws must be `Escapable` (§4.3)", at: span)
            default:
                break
            }
        }
    }
}

extension TypeChecker {
    private func mayHoldSuspend(_ cap: TypeID) -> Bool {
        // What an associated row stands for is not known here either.
        if case .assocType = types[cap] { return true }
        guard case .typeParam(let param) = types[cap] else { return false }
        return (typeParamBounds[param] ?? []).isEmpty
    }

    func isUnsigned(_ type: TypeID) -> Bool {
        if case .primitive(let p) = types[type] { return p.rawValue.hasPrefix("UInt") }
        return false
    }
}
