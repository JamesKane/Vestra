import VestraCore
import VestraSema
import VestraSyntax

// `name.access(f)` (§4.3) is one call of a function that takes the address of
// this thread's instance and calls `f` with it. So a suspending function never
// holds that address, which after a switch could be another thread's
// (docs/10-fibers.md §4).

extension MIRLowering {
    /// The function itself, then what its row passes.
    func threadAccessHeader(_ type: TypeID, span: SourceSpan) -> MIRFunction {
        let unit = program.types.unitType
        guard let shape = functionShape(type) else {
            return MIRFunction(symbolName: "?", convention: .vestra, result: unit, span: span)
        }
        var header = MIRFunction(
            symbolName: "_Vaccess.\(out.functions.count)", convention: .vestra, result: shape.result, span: span)
        header.returnsNever = shape.result == program.types.neverType
        header.locals = [MIRLocal(type: .value(shape.result), kind: .result, span: span),
                         MIRLocal(type: .value(type), kind: .parameter(0), span: span)]
        header.parameters = [MIRParameter(local: 1, byPointer: false)]
        addCapabilities(shape.row, to: &header, span: span)
        return header
    }

    /// The one function of an image through which others reach a thread-local of
    /// it. No method has such a name, as that would have a `.` after the `:`.
    func threadAddressHeader(_ symbol: SymbolID, span: SourceSpan) -> MIRFunction {
        guard case .staticVar(let s) = program.symbols[symbol] else {
            return MIRFunction(symbolName: "?", convention: .vestra, result: program.types.unitType, span: span)
        }
        let pointer = program.types.intern(.nominal(program.symbols.mutPtrSym, [.type(s.type)]))
        var header = MIRFunction(
            symbolName: "_V\(program.symbols[s.declModuleID].fullName).\(s.name):thread", convention: .vestra, result: pointer, span: span)
        header.locals = [MIRLocal(type: .value(pointer), kind: .result, span: span)]
        header.isNoPanic = true
        header.isSynthesized = true
        header.isImported = isThreadLocalElsewhere(s)
        if !header.isImported {
            header.isInterfaceExport = true
            header.isExported = true
            header.visibility = "protected"
        }
        return header
    }

    /// Whether it is known by an interface: also one of C that is declared there,
    /// which the library's own object may have and not show.
    func isThreadLocalElsewhere(_ s: StaticSymbol) -> Bool { program.asts[s.declFileID]?.isInterface == true }

    func lowerThreadAddress(_ symbol: SymbolID, _ id: InstanceID) throws {
        guard !out.functions[id].isImported, let (file, _) = program.symbolDecls[symbol] else { return }
        let span = out.functions[id].span
        let storage = try staticID(symbol, span: span)
        var builder = FunctionBuilder(lowering: self, function: out.functions[id], file: file, arguments: [:])
        builder.open(span)
        builder.emit(.assign(.local(0), .staticAddress(storage)), span)
        builder.terminate(.returnNormally, span)
        out.functions[id] = builder.f
    }

    func lowerThreadAccess(_ symbol: SymbolID, _ type: TypeID, _ id: InstanceID) throws {
        guard let (file, _) = program.symbolDecls[symbol] else { return }
        var builder = FunctionBuilder(lowering: self, function: out.functions[id], file: file, arguments: [:])
        out.functions[id] = try builder.lowerThreadAccess(symbol, type)
    }
}

extension FunctionBuilder {
    mutating func lowerThreadAccess(
        _ variable: SymbolID, _ accessor: SymbolID, _ function: FuncSymbol, _ info: CallInfo, _ expr: ExprID, args: [CallArg],
        into destination: MIRPlace?
    ) throws {
        let span = ast.arena[expr].span
        guard args.count == 1 else { throw Unlowered(span: span, what: "this `access`") }
        let found = try resolve(accessor, function, info, base: nil, span).arguments
        let type = lowering.concrete(function.params[0].type, found)
        guard let shape = lowering.functionShape(type) else { throw Unlowered(span: span, what: "this `access`") }
        let id = lowering.instance(.threadAccess(variable, type), span: span)
        let header = lowering.out.functions[id]
        var operands = [try argument(args[0].expr, mode: .read, byPointer: false, expected: type)]
        operands += try capabilityArguments(lowering.passed(shape.row), span)
        finishCall(Call(callee: id, arguments: operands), header, expr, into: destination, span)
    }

    /// The body: `f(&variable)`.
    mutating func lowerThreadAccess(_ variable: SymbolID, _ type: TypeID) throws -> MIRFunction {
        let span = f.span
        guard let shape = lowering.functionShape(type), shape.parameters.count == 1,
              case .staticVar(let declared) = symbols[variable] else {
            throw Unlowered(span: span, what: "this `access`")
        }
        open(span)
        takeCapabilities(shape.row)
        let held = newLocal(.address(declared.type, writable: false), .temporary, span)
        if lowering.isThreadLocalElsewhere(declared) {
            let home = lowering.instance(.threadAddress(variable), span: span)
            let found = scratch(lowering.out.functions[home].result, span)
            emit(.call(Call(callee: home, arguments: []), destination: .local(found)), span)
            emit(.assign(.local(held), .reinterpret(.copy(.local(found)), declared.type)), span)
        } else {
            let storage = try lowering.staticID(variable, span: span)
            emit(.assign(.local(held), .staticAddress(storage)), span)
        }
        let callee = lowering.instance(.shape(type, environment: true), span: span)
        let header = lowering.out.functions[callee]
        let data = scratch(pointerType, span), code = scratch(pointerType, span)
        emit(.assign(.local(data), .use(.copy(MIRPlace(.local(1), [.word(1)])))), span)
        emit(.assign(.local(code), .use(.copy(MIRPlace(.local(1), [.word(0)])))), span)
        var operands: [Operand] = [.copy(.local(data))]
        operands.append(header.parameters[1].byPointer ? .copy(.local(held)) : .copy(MIRPlace(.pointee(held))))
        operands += try capabilityArguments(lowering.passed(shape.row), span)
        var made = Call(callee: callee, arguments: operands)
        made.code = .copy(.local(code))
        try forwardResult(made, header, span)
        return f
    }
}
