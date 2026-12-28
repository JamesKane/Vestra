import VestraCore
import VestraSema
import VestraSyntax

// The six operations of §12.7 (docs/10-fibers.md). Each is a call of an
// instance that has no body; code generation writes what it does.

extension MIRLowering {
    /// What `body` is, where an operation takes one, is its closure type.
    func fiberHeader(_ operation: FiberOperation, _ body: TypeID, span: SourceSpan) -> MIRFunction {
        let unit = program.types.unitType
        let fiber = program.types.intern(.nominal(program.symbols.fiberSym, []))
        let result: TypeID
        var parameters: [TypeID] = []
        switch operation {
        case .start, .startBorrowed: (result, parameters) = (fiber, [recordType, body])
        case .resume: (result, parameters) = (program.types.optional(fiber), [fiber])
        case .pause: (result, parameters) = (unit, [recordType])
        case .stackAddress: (result, parameters) = (program.types.uintType, [recordType])
        case .stackSize: (result, parameters) = (program.types.intType, [body])
        }
        var header = MIRFunction(
            symbolName: "_Vfiber.\(out.functions.count)", convention: .vestra, result: result, span: span)
        header.isShape = true
        header.isNoPanic = true
        header.fiber = operation
        header.locals = [MIRLocal(type: .value(result), kind: .result, span: span)]
        for (index, type) in parameters.enumerated() {
            header.locals.append(MIRLocal(type: .value(type), kind: .parameter(index), span: span))
            header.parameters.append(MIRParameter(local: index + 1, byPointer: false))
        }
        if operation == .pause || operation == .stackAddress { header.suspendLocal = 1 }
        return header
    }
}

extension FunctionBuilder {
    /// A call of a fiber operation, if this is one.
    mutating func lowerFiber(
        _ expr: ExprID, _ function: FuncSymbol, named: ExprID, args: [CallArg], into destination: MIRPlace?
    ) throws -> Bool {
        let operation: FiberOperation
        if function.ownerType == symbols.fiberSym {
            switch function.name {
            case "start": operation = .start
            case "resume": operation = .resume
            case "pause": operation = .pause
            case "stackAddress": operation = .stackAddress
            case "startBorrowed": operation = .startBorrowed
            default: return false
            }
        } else if function.name == "stackSize" && function.ownerType == nil {
            operation = .stackSize
        } else {
            return false
        }
        let span = ast.arena[expr].span
        var operands: [Operand] = []
        var body = types.unitType
        var entry: InstanceID? = nil
        // A closure written only to be measured, which nothing else consumes.
        var measured: MIRPlace? = nil
        switch operation {
        case .pause, .stackAddress:
            let row = lowering.passed(lowering.substitutedRow(function.capabilities, [:]))
            operands = try capabilityArguments(row, span)
        case .resume:
            guard case .member(let base, _) = ast.arena[named].kind else { throw Unlowered(span: span, what: "this `resume`") }
            operands = [try argument(base, mode: .sink, byPointer: false)]
        case .start:
            operands = [try consume(args[0].expr)]
            body = type(of: args[1].expr)
            entry = try fiberEntry(body, span)
            let held = try unconverted(args[1].expr, body, span)
            operands.append(consumption(held))
        case .startBorrowed:
            operands = [try consume(args[0].expr)]
            // The value is what the code and the captures are found in.
            guard args.count == 2, function.params.count == 2 else { return false }
            body = concrete(function.params[1].type)
            guard properties.isSuspendingValue(body) else {
                throw Unlowered(span: span, what: "a borrowed fiber whose body is not a function value")
            }
            operands.append(try argument(args[1].expr, mode: .sink, byPointer: false, expected: body))
        case .stackSize:
            // Only borrowed.
            body = type(of: args[0].expr)
            if !properties.isSuspendingValue(body) { entry = try fiberEntry(body, span) }
            let named = try place(of: args[0].expr)
            let held = try named ?? unconverted(args[0].expr, body, span)
            if named == nil && properties.isLinear(body) && !properties.needsDrop(body) { measured = held }
            operands = [.copy(held)]
        }
        let id = lowering.instance(.fiber(operation, body: body), span: span)
        lowering.out.functions[id].fiberEntry = entry
        let header = lowering.out.functions[id]
        emitCall(Call(callee: id, arguments: operands), header, into: destination, span)
        if let measured { try drop(measured, span) }
        return true
    }

    /// Where the closure itself is: the operations take it as it is held, not
    /// as the function value their parameter's type would make of it.
    private mutating func unconverted(_ expr: ExprID, _ type: TypeID, _ span: SourceSpan) throws -> MIRPlace {
        if let found = try place(of: expr) { return found }
        let held = temporary(type, span)
        try lowerUnwrapped(expr, into: .local(held))
        return .local(held)
    }

    /// The code that a new fiber runs over the closure's captures: the closure's
    /// own, or an adapter that also ends it.
    private mutating func fiberEntry(_ body: TypeID, _ span: SourceSpan) throws -> InstanceID {
        guard let info = types.closureInfo(body), let inner = lowering.functionShape(info.signature),
              inner.parameters.isEmpty else {
            throw Unlowered(span: span, what: "a fiber whose body is not a closure held by value")
        }
        let shape = types.function(
            traits: .linear, params: [],
            capabilities: [CapEntry(cap: types.intern(.nominal(symbols.builtinCapabilities["Suspend"]!, [])), isInout: false)],
            returnType: types.unitType)
        let code = try closureCode(body, environment: true, span)
        let wanted = lowering.instance(.shape(shape, environment: true), span: span)
        let drops = !info.isLinear && properties.needsDrop(body)
        if !drops && lowering.sameConvention(lowering.out.functions[code], lowering.out.functions[wanted]) { return code }
        let adapter = MIRLowering.Adapter(source: .closure(body, drops: drops), shape: shape, environment: true)
        return lowering.instance(.adapter(adapter), span: span)
    }
}
