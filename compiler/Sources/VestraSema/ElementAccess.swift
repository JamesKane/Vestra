import VestraCore
import VestraDiagnostics
import VestraSyntax

// §9.1: `span.withElement(at:_:)` and `mutSpan.withMutElement(at:_:)`.
extension TypeChecker {
    /// The accessor for one element type, as the generic method it behaves as:
    /// `[R, using C, throws E](at: Int, _ f: nonescaping (T) using C throws(E) -> R) using C throws(E) -> R?`
    func elementAccessor(of element: TypeID, span: TypeID, mutable: Bool) -> (SymbolID, FuncSymbol) {
        let key = ElementAccessorKey(element: element, mutable: mutable, noPanic: isInNoPanicFunction)
        if let id = elementAccessors[key], case .func(let f) = symbols[id] { return (id, f) }
        let result = symbols.addSymbol(.genericTypeParam(name: "R", isBrand: false))
        let row = symbols.addSymbol(.genericTypeParam(name: "C", isBrand: false))
        let errors = symbols.addSymbol(.genericTypeParam(name: "E", isBrand: false))
        errorSetParams.insert(errors)
        let resultTy = types.intern(.typeParam(result))
        let capabilities = [CapEntry(cap: types.intern(.typeParam(row)), isInout: false)]
        let thrown = types.intern(.typeParam(errors))
        let body = types.function(
            isNoPanic: isInNoPanicFunction, isNonescaping: true, params: [FnParamType(mode: mutable ? .inout : .read, type: element)],
            capabilities: capabilities, throwsType: thrown, returnType: resultTy)
        var accessor = FuncSymbol(
            name: mutable ? "withMutElement" : "withElement", visibility: .public, attributes: [], isComptime: false,
            isStatic: false, receiverMode: mutable ? .inout : .read, declFileID: currentFile,
            declModuleID: symbols.coreModuleID, ownerType: mutable ? symbols.mutSpanSym : symbols.spanSym,
            span: SourceSpan(fileID: currentFile, start: 0, end: 0), returnType: types.optional(resultTy), isBuiltin: true)
        accessor.genericParams = [
            GenericParamInfo(symbol: result, name: "R", kind: .type(bounds: [])),
            GenericParamInfo(symbol: row, name: "C", kind: .capabilityRow(bounds: [])),
            GenericParamInfo(symbol: errors, name: "E", kind: .errorSet(bounds: [])),
        ]
        accessor.params = [
            FuncParamInfo(label: "at", name: "at", mode: .read, type: types.intType, hasDefault: false),
            FuncParamInfo(label: nil, name: "f", mode: .read, type: body, hasDefault: false),
        ]
        accessor.capabilities = capabilities
        accessor.throwsType = thrown
        let id = symbols.addSymbol(.func(accessor))
        elementAccessors[key] = id
        return (id, accessor)
    }
}

extension TypeChecker {
    /// `result.mapError(f)`, which takes the result and replaces its error (§9):
    /// `sink func mapError[F, using C](_ f: nonescaping (E) using C -> F) using C -> Result[T, F]`
    func errorMapper(value: TypeID, error: TypeID) -> (SymbolID, FuncSymbol) {
        let key = ElementAccessorKey(element: types.intern(.tuple([value, error])), mutable: false, noPanic: isInNoPanicFunction)
        if let id = elementAccessors[key], case .func(let f) = symbols[id] { return (id, f) }
        let mapped = symbols.addSymbol(.genericTypeParam(name: "F", isBrand: false))
        let row = symbols.addSymbol(.genericTypeParam(name: "C", isBrand: false))
        let mappedTy = types.intern(.typeParam(mapped))
        let capabilities = [CapEntry(cap: types.intern(.typeParam(row)), isInout: false)]
        let body = types.function(
            isNoPanic: isInNoPanicFunction, isNonescaping: true, params: [FnParamType(mode: .sink, type: error)],
            capabilities: capabilities, returnType: mappedTy)
        var mapper = FuncSymbol(
            name: "mapError", visibility: .public, attributes: [], isComptime: false, isStatic: false, receiverMode: .sink,
            declFileID: currentFile, declModuleID: symbols.coreModuleID, ownerType: symbols.resultSym,
            span: SourceSpan(fileID: currentFile, start: 0, end: 0),
            returnType: types.intern(.nominal(symbols.resultSym, [.type(value), .type(mappedTy)])), isBuiltin: true)
        mapper.genericParams = [
            GenericParamInfo(symbol: mapped, name: "F", kind: .type(bounds: [])),
            GenericParamInfo(symbol: row, name: "C", kind: .capabilityRow(bounds: [])),
        ]
        mapper.params = [FuncParamInfo(label: nil, name: "f", mode: .read, type: body, hasDefault: false)]
        mapper.capabilities = capabilities
        let id = symbols.addSymbol(.func(mapper))
        elementAccessors[key] = id
        return (id, mapper)
    }
}

struct ElementAccessorKey: Hashable {
    let element: TypeID
    let mutable: Bool
    /// In a `@nopanic` function what is given must be `@nopanic` too, as then the call is.
    let noPanic: Bool
}
