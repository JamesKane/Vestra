import VestraComptime
import VestraCore
import VestraSema
import VestraSyntax

extension FunctionBuilder {
    /// `comptime { … }` and `comptime e`: the compiler works it out, and what it
    /// gives is written here (§10).
    mutating func lowerComptimeValue(_ expr: ExprID, into destination: MIRPlace?) throws {
        let type = type(of: expr), span = ast.arena[expr].span
        // A block that gives nothing has been run already, where its instance was checked.
        if type == types.unitType || type == types.neverType, case .comptimeBlock = ast.arena[expr].kind { return }
        if isReflectionValue(type) {
            lowering.diagnostics.error(.typeMismatch, "a `\(types.format(type, symbols: symbols))` exists only at compile time (§10)", at: span)
            return
        }
        guard let value = lowering.evaluator.evaluateValue(
            expr, in: ast.fileID, expected: type, typeSubst: arguments, locals: walkedFields, reading: file) else {
            // The evaluator has said why, unless it could not.
            if lowering.diagnostics.hasErrors { return }
            throw Unlowered(span: span, what: "this `comptime` value")
        }
        if type == types.unitType { return }
        try store(value, of: type, as: nil, into: destination, span)
    }

    /// A `Type`, a `Field` or a `Case`, or a list of them.
    private func isReflectionValue(_ type: TypeID) -> Bool {
        guard case .nominal(let sym, let args) = types[type] else { return false }
        if sym == program.symbols.spanSym, case .type(let element)? = args.first { return isReflectionValue(element) }
        return sym == program.symbols.typeSym || sym == program.symbols.fieldSym || sym == program.symbols.caseSym
    }

    /// A large value that the compiler can work out is copied to its place from
    /// read-only data. Built at run time it would be made on the stack first,
    /// since what builds it might read what it is replacing.
    mutating func lowerConstantAssign(_ value: ExprID, of type: TypeID, to found: LazyPlace, _ span: SourceSpan) throws -> Bool {
        let type = concrete(type)
        guard properties.size(type) > 128, concrete(self.type(of: value)) == type, writesConstant(value),
              let made = lowering.trialEvaluator.evaluateValue(value, in: file, expected: type, typeSubst: arguments),
              let id = try? lowering.constantStorage(nil, type, made, copied: true, span: span) else { return false }
        // The place is found at the store (§5.6).
        let place = try found(&self)
        try drop(place, span)
        let address = newLocal(.address(type, writable: false), .temporary, span)
        emit(.assign(.local(address), .staticAddress(id)), span)
        emit(.assign(place, .use(.copy(MIRPlace(.pointee(address))))), span)
        return true
    }

    /// Whether what is written reads nothing that the program could change:
    /// literals, constants, and what `comptime func`s make of them.
    private func writesConstant(_ expr: ExprID) -> Bool {
        switch ast.arena[expr].kind {
        case .intLiteral, .floatLiteral, .stringLiteral, .byteStringLiteral, .byteCharLiteral, .boolLiteral, .nilLiteral:
            return true
        case .unary(_, let operand):
            return writesConstant(operand)
        case .arrayLiteral(let elements):
            return elements.allSatisfy(writesConstant)
        case .arrayRepeat(let element, _):
            return writesConstant(element)
        case .call(let callee, let args):
            guard args.allSatisfy({ writesConstant($0.expr) }), let info = program.lowering.calls[file]?[callee] else { return false }
            switch info.callee {
            case .construction, .enumCase:
                return true
            case .function(let symbol), .method(let symbol):
                guard case .func(let function) = symbols[symbol], function.isComptime, !function.isBuiltin else { return false }
                return function.isStatic || function.ownerType == nil
            default:
                return false
            }
        default:
            return false
        }
    }

    func isConfiguration(_ expr: ExprID) -> Bool {
        if case .nominal(let sym, _) = types[type(of: expr)] { return sym == program.symbols.cfgSym }
        return false
    }

    /// `cfg.name` read as a value: what this build is, written here (§10).
    mutating func lowerConfigured(_ name: String, of type: TypeID, into destination: MIRPlace?, _ span: SourceSpan) throws {
        guard let value = lowering.evaluator.configured(name, in: span.fileID) else { throw Unlowered(span: span, what: "this part of `cfg`") }
        guard case .enum(_, let wanted, _) = value else {
            return try store(value, of: type, as: nil, into: destination, span)
        }
        guard case .nominal(let sym, _) = types[type], case .enum(let e) = program.symbols[sym],
              let index = e.cases.firstIndex(where: { $0.name == wanted }) else {
            // An `os` of the program's own has no case here (§13.2).
            throw Unlowered(span: span, what: "`cfg.\(name)` as a value where it is `\(wanted)`: ask about it in `comptime if`")
        }
        if let destination { emit(.assign(destination, .aggregate(type, case: index, [])), span) }
    }

    /// Writes a value worked out at compile time. Each use of a `const`, which
    /// `symbol` names, is a fresh copy of its value (§4.3).
    mutating func store(
        _ value: ComptimeValue, of type: TypeID, as symbol: SymbolID?, into destination: MIRPlace?, _ span: SourceSpan
    ) throws {
        let constant: Constant?
        switch value {
        // A constant operand holds 64 bits, extended by the type's sign: one of
        // 128 bits that is not that is copied from read-only data.
        case .int(let v) where types.isInteger(type) && v.hi == (v.isSigned && Int64(bitPattern: v.lo) < 0 ? UInt64.max : 0):
            constant = .int(v.lo, type)
        case .bool(let v) where type == types.boolType: constant = .bool(v)
        case .float32(let v) where primitive(type) == .float32: constant = .float(Double(Float(bitPattern: v)), type)
        case .float64(let v) where primitive(type) == .float64: constant = .float(Double(bitPattern: v), type)
        default: constant = nil
        }
        if let constant {
            if let destination { emit(.assign(destination, .use(.constant(constant))), span) }
            return
        }
        let id = try lowering.constantStorage(symbol, type, value, copied: true, span: span)
        let address = newLocal(.address(type, writable: false), .temporary, span)
        emit(.assign(.local(address), .staticAddress(id)), span)
        if let destination { emit(.assign(destination, .use(consumption(MIRPlace(.pointee(address))))), span) }
    }
}
