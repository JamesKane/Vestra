import VestraCore
import VestraSema
import VestraSyntax

extension FunctionBuilder {
    // MARK: - Types

    /// The type of an expression, a literal's being the one it takes.
    func type(of expr: ExprID) -> TypeID {
        let found = program.exprTypes[file]?[expr] ?? types.unitType
        if found == types.intLiteralType || found == types.floatLiteralType {
            var target = program.lowering.conversions[file]?[expr]?.target
            for step in program.lowering.conversions[file]?[expr]?.steps ?? [] where step == .wrapOptional {
                if let current = target, case .optional(let inner) = types[current] { target = inner }
            }
            if let target { return target }
            return types.intern(.primitive(found == types.intLiteralType ? .int : .float64))
        }
        return found
    }

    private func requireNoConversion(_ expr: ExprID) throws {
        if let steps = program.lowering.conversions[file]?[expr]?.steps, !steps.isEmpty {
            throw Unlowered(span: ast.arena[expr].span, what: "this conversion")
        }
    }

    private func primitive(_ type: TypeID) -> PrimitiveKind? {
        if case .primitive(let p) = types[type] { return p }
        return nil
    }

    // MARK: - Places and operands

    /// The place an expression names, or `nil` where it computes a value.
    mutating func place(of expr: ExprID) throws -> MIRPlace? {
        let node = ast.arena[expr]
        switch node.kind {
        case .ident(let name):
            if program.constantNames[file]?[expr] != nil { return nil }
            guard case .local(let id)? = program.lowering.names[file]?[expr] else { return nil }
            guard let binding = names[id] else { throw Unlowered(span: node.span, what: "the binding `\(name)`") }
            return MIRPlace(binding.isAddress ? .pointee(binding.local) : .local(binding.local))
        case .selfLower:
            guard let receiver else { return nil }
            return MIRPlace(receiver.isAddress ? .pointee(receiver.local) : .local(receiver.local))
        case .member(let base, _):
            guard case .field(_, let index)? = program.lowering.members[file]?[expr] else { return nil }
            return try materialize(base).appending(.field(index))
        default:
            return nil
        }
    }

    /// A place that holds the value: the one named, or a temporary.
    mutating func materialize(_ expr: ExprID) throws -> MIRPlace {
        try requireNoConversion(expr)
        if let place = try place(of: expr) { return place }
        let local = temporary(type(of: expr), ast.arena[expr].span)
        try lower(expr, into: .local(local))
        return .local(local)
    }

    private func constant(_ expr: ExprID) throws -> Constant? {
        let node = ast.arena[expr]
        let type = type(of: expr)
        if let value = program.constantNames[file]?[expr] { return .int(UInt64(bitPattern: value), type) }
        switch node.kind {
        case .intLiteral(let text):
            if let p = primitive(type), p == .float32 || p == .float64 {
                return .float(Double(text.filter { $0 != "_" }) ?? 0, type)
            }
            guard let value = integer(text) else { throw Unlowered(span: node.span, what: "integers of more than 64 bits") }
            return .int(value, type)
        case .byteCharLiteral(let text):
            guard let byte = bytes(of: text, quote: "'").first else { throw Unlowered(span: node.span, what: "this literal") }
            return .int(UInt64(byte), type)
        case .floatLiteral(let text):
            guard let value = Double(text.filter { $0 != "_" }) else { throw Unlowered(span: node.span, what: "this literal") }
            return .float(value, type)
        case .boolLiteral(let value):
            return .bool(value)
        case .unitLiteral:
            return .unit
        case .stringLiteral(let text):
            return .string(bytes(of: text, quote: "\""), type)
        case .unary(.negate, let inner):
            switch try constant(inner) {
            case .int(let v, _)? where types.isInteger(type): return .int(0 &- v, type)
            case .float(let v, _)?: return .float(-v, type)
            default: return nil
            }
        default:
            return nil
        }
    }

    private func integer(_ text: String) -> UInt64? {
        let digits = text.filter { $0 != "_" }
        for (prefix, radix) in [("0x", 16), ("0o", 8), ("0b", 2)] where digits.hasPrefix(prefix) {
            return UInt64(digits.dropFirst(2), radix: radix)
        }
        return UInt64(digits)
    }

    /// The bytes of a literal as written, with its escapes.
    private func bytes(of text: String, quote: Character) -> [UInt8] {
        var body = Substring(text)
        if body.first == "b" { body = body.dropFirst() }
        if body.first == quote { body = body.dropFirst() }
        if body.last == quote { body = body.dropLast() }
        var out: [UInt8] = []
        var rest = body.utf8[...]
        while let byte = rest.popFirst() {
            guard byte == UInt8(ascii: "\\"), let next = rest.popFirst() else { out.append(byte); continue }
            switch next {
            case UInt8(ascii: "n"): out.append(10)
            case UInt8(ascii: "t"): out.append(9)
            case UInt8(ascii: "r"): out.append(13)
            case UInt8(ascii: "0"): out.append(0)
            default: out.append(next)
            }
        }
        return out
    }

    /// A value to compute with, taken now: what follows cannot change it.
    mutating func operand(_ expr: ExprID) throws -> Operand {
        try requireNoConversion(expr)
        if let value = try constant(expr) { return .constant(value) }
        let type = type(of: expr)
        let local = scratch(type, ast.arena[expr].span)
        if let place = try place(of: expr) {
            emit(.assign(.local(local), .use(.copy(place))), ast.arena[expr].span)
        } else {
            if properties.needsDrop(type) { throw Unlowered(span: ast.arena[expr].span, what: "this operand") }
            try lower(expr, into: .local(local))
        }
        return .copy(.local(local))
    }

    /// A value handed over: to a `sink` parameter or into an aggregate.
    mutating func consume(_ expr: ExprID) throws -> Operand {
        try requireNoConversion(expr)
        if let value = try constant(expr) { return .constant(value) }
        let local = temporary(type(of: expr), ast.arena[expr].span)
        try lower(expr, into: .local(local))
        return consumption(.local(local))
    }

    // MARK: - Expressions

    mutating func lower(_ expr: ExprID, into destination: MIRPlace?) throws {
        let node = ast.arena[expr]
        let span = node.span
        try requireNoConversion(expr)
        func store(_ rvalue: Rvalue, _ builder: inout FunctionBuilder) {
            if let destination { builder.emit(.assign(destination, rvalue), span) }
        }
        if let value = try constant(expr) {
            store(.use(.constant(value)), &self)
            return
        }
        switch node.kind {
        case .ident, .selfLower, .member:
            if let place = try place(of: expr) {
                if destination != nil { store(.use(consumption(place)), &self) }
                return
            }
            try lowerName(expr, into: destination)

        case .implicitMember:
            try lowerName(expr, into: destination)

        case .call(let callee, let args):
            try lowerCall(expr, callee: callee, args: args, into: destination)

        case .copy(let inner):
            if let place = try place(of: inner) {
                store(.use(.copy(place)), &self)
            } else {
                try lower(inner, into: destination)
            }

        case .unary(let op, let value):
            let type = type(of: value)
            let inner = try operand(value)
            if op == .negate && types.isInteger(type) {
                let zero = Operand.constant(.int(0, type))
                try check(.overflows(.sub, zero, inner), expected: false, .overflow, span)
                store(.binary(.sub, zero, inner, mode: .wrapping), &self)
            } else {
                store(.unary(op, inner), &self)
            }

        case .binary(let op, let lhs, let rhs):
            try lowerBinary(op, lhs, rhs, into: destination, span)

        case .if(let condition, let thenBlock, let elseBranch):
            guard case .expr(let test) = condition else { throw Unlowered(span: span, what: "`if let`") }
            let value = try lowerCondition(test)
            let then = newBlock(span), otherwise = newBlock(span), after = newBlock(span)
            terminate(.branch(value, then: then, else: otherwise))
            current = then
            try lowerBlock(thenBlock, into: elseBranch == nil ? nil : destination)
            terminate(.goto(after))
            current = otherwise
            switch elseBranch {
            case .block(let block): try lowerBlock(block, into: destination)
            case .expr(let other): try lower(other, into: destination)
            case nil: break
            }
            go(to: after)

        case .match(let isSink, let scrutinee, let arms):
            try scoped(block: false, span) {
                try $0.lowerMatch(expr, isSink: isSink, scrutinee: scrutinee, arms: arms, into: destination, span: span)
            }

        case .tuple(let elements):
            let parts = try elements.map { try consume($0) }
            store(.aggregate(type(of: expr), case: nil, parts), &self)

        case .statement(let id):
            let statement = ast.arena.stmts[Int(id.rawValue)]
            if case .with(let bindings, let body, _) = statement.kind {
                try requireMarkers(bindings)
                try lowerBlock(body, into: destination)
            } else {
                try lowerStatement(id)
            }

        default:
            throw Unlowered(span: span, what: "this expression")
        }
    }

    /// A name or member that is not a place: a case, or a constant.
    private mutating func lowerName(_ expr: ExprID, into destination: MIRPlace?) throws {
        let node = ast.arena[expr]
        let type = type(of: expr)
        var symbol: SymbolID? = nil
        switch program.lowering.members[file]?[expr] {
        case .enumCase(_, let index):
            if let destination { emit(.assign(destination, .aggregate(type, case: index, [])), node.span) }
            return
        case .builtin(.max), .builtin(.min):
            guard types.isInteger(type), case .member(_, let which) = node.kind else { break }
            let bits = properties.size(type) * 8
            let most = UInt64.max >> (64 - bits + (trapRules.isSigned(type) ? 1 : 0))
            let value = which == "max" ? most : trapRules.isSigned(type) ? ~most : 0
            if let destination { emit(.assign(destination, .use(.constant(.int(value, type)))), node.span) }
            return
        case .constant(let found), .moduleMember(let found):
            symbol = found
        case .builtin(.rawValue):
            guard case .member(let base, _) = node.kind else { break }
            let value = try materialize(base)
            if let destination { emit(.assign(destination, .discriminant(value)), node.span) }
            return
        default:
            if case .symbol(let found)? = program.lowering.names[file]?[expr] { symbol = found }
        }
        if let symbol, case .const(let c) = symbols[symbol], let value = c.value {
            let constant: Constant?
            switch value {
            case .int(let v): constant = .int(UInt64(bitPattern: v), type)
            case .uint(let v): constant = .int(v, type)
            case .bool(let v): constant = .bool(v)
            default: constant = nil
            }
            if let constant {
                if let destination { emit(.assign(destination, .use(.constant(constant))), node.span) }
                return
            }
        }
        throw Unlowered(span: node.span, what: "this name")
    }

    // MARK: - Checks and arithmetic (§9.1)

    mutating func check(_ rvalue: Rvalue, expected: Bool, _ kind: TrapKind, _ span: SourceSpan) throws {
        let local = scratch(types.boolType, span)
        emit(.assign(.local(local), rvalue), span)
        let next = newBlock(span)
        terminate(.check(.copy(.local(local)), expected: expected, kind, then: next), span)
        current = next
    }

    /// `a op b` into `destination`, checked unless `operand` says it cannot trap.
    mutating func arithmetic(
        _ op: BinaryOp, _ a: Operand, _ b: Operand, operand: ExprID, type: TypeID,
        into destination: MIRPlace, _ span: SourceSpan
    ) throws {
        if types.isInteger(type) {
            let signed = trapRules.isSigned(type)
            let width = properties.size(type) * 8
            switch op {
            case .add, .sub, .mul:
                try check(.overflows(op, a, b), expected: false, .overflow, span)
            case .div, .rem:
                guard !trapRules.cannotTrap(op, by: operand, of: type) else { break }
                let zero = scratch(types.boolType, span)
                emit(.assign(.local(zero), .binary(.eq, b, .constant(.int(0, type)), mode: .wrapping)), span)
                try check(.use(.copy(.local(zero))), expected: false, .divideByZero, span)
                if signed {
                    let least = scratch(types.boolType, span), minusOne = scratch(types.boolType, span)
                    let minimum = UInt64(bitPattern: width == 64 ? Int64.min : -(Int64(1) << (width - 1)))
                    emit(.assign(.local(least), .binary(.eq, a, .constant(.int(minimum, type)), mode: .wrapping)), span)
                    emit(.assign(.local(minusOne), .binary(.eq, b, .constant(.int(UInt64.max, type)), mode: .wrapping)), span)
                    try check(.binary(.bitAnd, .copy(.local(least)), .copy(.local(minusOne)), mode: .wrapping), expected: false, .overflow, span)
                }
            case .shl, .shr:
                guard !trapRules.cannotTrap(op, by: operand, of: type) else { break }
                // A negative amount is a large unsigned one.
                let word = types.intern(.primitive(.uint64))
                let amount = scratch(word, span)
                emit(.assign(.local(amount), .convert(b, word, saturating: false)), span)
                try check(.binary(.lt, .copy(.local(amount)), .constant(.int(UInt64(width), word)), mode: .wrapping), expected: true, .shiftRange, span)
            default:
                break
            }
        }
        emit(.assign(destination, .binary(op, a, b, mode: .wrapping)), span)
    }

    private mutating func lowerBinary(_ op: BinaryOp, _ lhs: ExprID, _ rhs: ExprID, into destination: MIRPlace?, _ span: SourceSpan) throws {
        if op == .logicalAnd || op == .logicalOr {
            let result = scratch(types.boolType, span)
            try lower(lhs, into: .local(result))
            let more = newBlock(span), after = newBlock(span)
            terminate(.branch(.copy(.local(result)), then: op == .logicalAnd ? more : after, else: op == .logicalAnd ? after : more))
            current = more
            // What the right side makes is destroyed on the path that made it.
            try scoped(block: false, span) { try $0.lower(rhs, into: .local(result)) }
            go(to: after)
            if let destination { emit(.assign(destination, .use(.copy(.local(result)))), span) }
            return
        }
        let type = type(of: lhs)
        guard let kind = primitive(type), kind != .str, kind != .strConst else {
            if case .nominal(let sym, _) = types[type], sym == symbols.ptrSym || sym == symbols.mutPtrSym {} else {
                throw Unlowered(span: span, what: "operators on this type")
            }
            let a = try operand(lhs), b = try operand(rhs)
            if let destination { emit(.assign(destination, .binary(op, a, b, mode: .wrapping)), span) }
            return
        }
        switch op {
        case .rangeClosed, .rangeHalfOpen, .nilCoalesce:
            throw Unlowered(span: span, what: "`\(op.rawValue)` here")
        default:
            break
        }
        let a = try operand(lhs), b = try operand(rhs)
        let result = scratch(self.type(ofResultOf: op, type), span)
        try arithmetic(op, a, b, operand: rhs, type: type, into: .local(result), span)
        if let destination { emit(.assign(destination, .use(.copy(.local(result)))), span) }
    }

    private func type(ofResultOf op: BinaryOp, _ type: TypeID) -> TypeID {
        switch op {
        case .eq, .neq, .lt, .lte, .gt, .gte: return types.boolType
        default: return type
        }
    }

    // MARK: - Calls

    private mutating func lowerCall(_ expr: ExprID, callee: ExprID, args: [CallArg], into destination: MIRPlace?) throws {
        let span = ast.arena[expr].span
        guard let info = program.lowering.calls[file]?[callee] else { throw Unlowered(span: span, what: "this call") }
        var named = callee
        var bracketed = false
        if case .bracketApply(let inner, _) = ast.arena[callee].kind {
            named = inner
            bracketed = true
        }
        switch info.callee {
        case .enumCase(_, let index):
            let parts = try args.map { try consume($0.expr) }
            if let destination { emit(.assign(destination, .aggregate(type(of: expr), case: index, parts)), span) }
        case .construction(let built):
            guard properties.cases(of: built) == nil, case .nominal(let sym, _) = types[built], case .struct = symbols[sym] else {
                throw Unlowered(span: span, what: "constructing this type")
            }
            let parts = try args.map { try consume($0.expr) }
            guard parts.count == properties.fields(of: built).count else { throw Unlowered(span: span, what: "omitted fields") }
            if let destination { emit(.assign(destination, .aggregate(built, case: nil, parts)), span) }
        case .builtin(let member):
            try lowerBuiltin(member, expr, named: named, args: args, into: destination)
        case .function(let symbol), .method(let symbol):
            guard case .func(let function) = symbols[symbol] else { throw Unlowered(span: span, what: "this call") }
            if function.isBuiltin && function.name == "panic" {
                cut(.panic, span)
                return
            }
            if function.isBuiltin { throw Unlowered(span: span, what: "`\(function.name)`") }
            if bracketed || lowering.isGeneric(function) { throw Unlowered(span: span, what: "generic functions") }
            if info.variadic.count > 0 { throw Unlowered(span: span, what: "variadic arguments") }
            var operands: [Operand] = []
            if let receiver = lowering.receiver(of: function) {
                guard case .member(let base, _) = ast.arena[named].kind else { throw Unlowered(span: span, what: "this receiver") }
                operands.append(try argument(base, mode: receiver.mode, declared: receiver.type, byPointerAllowed: true))
            }
            let id = lowering.instance(.function(symbol), span: function.span)
            let external = lowering.out.functions[id].convention == .c
            for (index, source) in info.parameters.enumerated() {
                let parameter = function.params[index]
                switch source {
                case .written(let position):
                    operands.append(try argument(args[position].expr, mode: parameter.mode, declared: parameter.type, byPointerAllowed: !external))
                case .defaulted:
                    operands.append(try defaultArgument(symbol, index, span))
                case .omitted:
                    break
                }
            }
            let call = Call(callee: id, arguments: operands)
            if function.returnType == types.neverType {
                emit(.call(call, destination: nil), span)
                cut(.unreachable, span)
            } else if function.returnType == types.unitType {
                emit(.call(call, destination: nil), span)
            } else if let destination {
                emit(.call(call, destination: destination), span)
            } else {
                let local = temporary(function.returnType, span)
                emit(.call(call, destination: .local(local)), span)
            }
        case .value:
            throw Unlowered(span: span, what: "calls of function values")
        }
    }

    /// One argument, as its parameter takes it (§9.7).
    private mutating func argument(_ expr: ExprID, mode: ParamMode, declared: TypeID, byPointerAllowed: Bool) throws -> Operand {
        let span = ast.arena[expr].span
        let pointer = byPointerAllowed && lowering.byPointer(mode, declared: declared)
        switch mode {
        case .inout:
            try requireNoConversion(expr)
            guard let place = try place(of: expr) else { throw Unlowered(span: span, what: "this `inout` argument") }
            return .copy(.local(addressTemporary(place, writable: true, span)))
        case .sink:
            return try consume(expr)
        case .read:
            if pointer {
                return .copy(.local(addressTemporary(try materialize(expr), writable: false, span)))
            }
            try requireNoConversion(expr)
            if let value = try constant(expr) { return .constant(value) }
            let local = scratch(type(of: expr), span)
            emit(.assign(.local(local), .use(.copy(try materialize(expr)))), span)
            return .copy(.local(local))
        }
    }

    /// An omitted default is evaluated at its parameter's place (§7.2).
    private mutating func defaultArgument(_ symbol: SymbolID, _ index: Int, _ span: SourceSpan) throws -> Operand {
        guard let (declFile, decl) = lowering.bodies[symbol], case .func(let function) = symbols[symbol],
              index < decl.params.count, let value = decl.params[index].defaultValue else {
            throw Unlowered(span: span, what: "this default")
        }
        let saved = file
        file = declFile
        defer { file = saved }
        let parameter = function.params[index]
        return try argument(value, mode: parameter.mode, declared: parameter.type, byPointerAllowed: true)
    }

    private mutating func lowerBuiltin(_ member: BuiltinMember, _ expr: ExprID, named: ExprID, args: [CallArg], into destination: MIRPlace?) throws {
        let span = ast.arena[expr].span
        guard case .member(let base, _) = ast.arena[named].kind else { throw Unlowered(span: span, what: "`\(member.rawValue)`") }
        let source = type(of: base)
        let target = type(of: expr)
        func store(_ rvalue: Rvalue, _ builder: inout FunctionBuilder) {
            if let destination { builder.emit(.assign(destination, rvalue), span) }
        }
        let table = types
        let isNumber = { (t: TypeID) in table.isInteger(t) || table.isFloat(t) }
        guard isNumber(source) else { throw Unlowered(span: span, what: "`\(member.rawValue)`") }
        switch member {
        case .to, .toWrapping, .toSaturating:
            let value = try operand(base)
            if member == .to && types.isInteger(target) && !trapRules.isLossless(from: source, to: target) {
                try check(.fits(value, target), expected: true, .conversion, span)
            }
            store(.convert(value, target, saturating: member == .toSaturating), &self)
        case .addingSaturating, .subtractingSaturating, .multiplyingSaturating,
             .addingChecked, .subtractingChecked, .multiplyingChecked:
            let op: BinaryOp
            switch member {
            case .addingSaturating, .addingChecked: op = .add
            case .subtractingSaturating, .subtractingChecked: op = .sub
            default: op = .mul
            }
            let a = try operand(base), b = try operand(args[0].expr)
            if member == .addingSaturating || member == .subtractingSaturating || member == .multiplyingSaturating {
                store(.binary(op, a, b, mode: .saturating), &self)
            } else {
                let value = scratch(source, span), flag = scratch(types.boolType, span)
                emit(.assign(.local(value), .binary(op, a, b, mode: .wrapping)), span)
                emit(.assign(.local(flag), .overflows(op, a, b)), span)
                store(.aggregate(target, case: nil, [.copy(.local(value)), .copy(.local(flag))]), &self)
            }
        default:
            throw Unlowered(span: span, what: "`\(member.rawValue)`")
        }
    }
}
