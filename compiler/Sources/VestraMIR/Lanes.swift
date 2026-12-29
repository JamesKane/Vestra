import VestraCore
import VestraSema
import VestraSyntax

// §11 and the numeric operations of §4.1 that are not operators.
extension FunctionBuilder {
    /// `select(mask, t, f)`.
    mutating func lowerSelect(_ expr: ExprID, args: [CallArg], into destination: MIRPlace?) throws {
        let span = ast.arena[expr].span
        let whole = type(of: expr)
        guard case .array(let lane, _) = types[whole], isVectorLane(lane) else {
            throw Unlowered(span: span, what: "`select` of values that are not numbers or `Bool`s")
        }
        let parts = try args.map { try operand($0.expr) }
        if let destination { emit(.assign(destination, .lanes(.select, parts)), span) }
    }

    private func isVectorLane(_ type: TypeID) -> Bool {
        types.isInteger(type) || types.isFloat(type) || type == types.boolType
    }

    /// Returns `false` where `member` is something else.
    mutating func lowerNumericBuiltin(
        _ member: BuiltinMember, _ expr: ExprID, base: ExprID, args: [CallArg], into destination: MIRPlace?
    ) throws -> Bool {
        let span = ast.arena[expr].span
        let source = type(of: base)
        var lane = source
        var lanes: Int? = nil
        if case .array(let element, let count) = types[source] {
            lane = element
            lanes = count.substituting(arguments).asInt
        }
        guard types.isInteger(lane) || types.isFloat(lane) else { return false }

        func store(_ op: LaneOp, _ operands: [Operand], _ builder: inout FunctionBuilder) {
            if let destination { builder.emit(.assign(destination, .lanes(op, operands)), span) }
        }
        switch member {
        case .laneEq, .laneNe, .laneLt, .laneLe, .laneGt, .laneGe:
            let op: BinaryOp
            switch member {
            case .laneEq: op = .eq
            case .laneNe: op = .neq
            case .laneLt: op = .lt
            case .laneLe: op = .lte
            case .laneGt: op = .gt
            default: op = .gte
            }
            let a = try operand(base), b = try operand(args[0].expr)
            store(.compare(op), [a, b], &self)
        case .sum, .min, .max:
            // What the least of no values is has no answer in the specification.
            if member != .sum && lanes == 0 { throw Unlowered(span: span, what: "`\(member.rawValue)` of no lanes") }
            let a = try operand(base)
            store(member == .sum ? .sum : member == .min ? .min : .max, [a], &self)
        case .mulAdd:
            let a = try operand(base), b = try operand(args[0].expr), c = try operand(args[1].expr)
            store(.mulAdd, [a, b, c], &self)
        case .addingSaturating, .subtractingSaturating:
            // On a single integer these are lowered as arithmetic.
            guard case .array = types[source] else { return false }
            let a = try operand(base), b = try operand(args[0].expr)
            store(.saturating(member == .addingSaturating ? .add : .sub), [a, b], &self)
        case .shiftedWrapping:
            let left = args[0].label == "left"
            let a = try operand(base), b = try operand(args[0].expr)
            store(.shiftWrapping(left: left), [a, b], &self)
        case .shuffle:
            guard case .call(let callee, _) = ast.arena[expr].kind,
                  let written = program.lowering.shuffles[file]?[callee],
                  case .list(let values) = written.substituting(arguments) else {
                throw Unlowered(span: span, what: "this `shuffle`")
            }
            let positions = values.compactMap(\.asInt)
            guard positions.count == values.count, let width = lanes, positions.allSatisfy({ $0 >= 0 && $0 < width }) else {
                throw Unlowered(span: span, what: "this `shuffle`")
            }
            let a = try operand(base)
            store(.shuffle(positions), [a], &self)
        case .dividingChecked, .remainderChecked:
            let a = try operand(base), b = try operand(args[0].expr)
            let result = destination ?? .local(temporary(type(of: expr), span))
            let fails = scratch(types.boolType, span)
            emit(.assign(.local(fails), .binary(.eq, b, .constant(.int(0, source)), mode: .wrapping)), span)
            if trapRules.isSigned(source) {
                let least = scratch(types.boolType, span), minusOne = scratch(types.boolType, span)
                let both = scratch(types.boolType, span)
                emit(.assign(.local(least), .overflows(.sub, .constant(.int(0, source)), a)), span)
                emit(.assign(.local(minusOne), .binary(.eq, b, .constant(.int(UInt64.max, source)), mode: .wrapping)), span)
                emit(.assign(.local(both), .binary(.bitAnd, .copy(.local(least)), .copy(.local(minusOne)), mode: .wrapping)), span)
                emit(.assign(.local(fails), .binary(.bitOr, .copy(.local(fails)), .copy(.local(both)), mode: .wrapping)), span)
            }
            let none = newBlock(span), some = newBlock(span), after = newBlock(span)
            terminate(.branch(.copy(.local(fails)), then: none, else: some))
            current = none
            emit(.assign(result, .aggregate(type(of: expr), case: 0, [])), span)
            go(to: after)
            current = some
            let value = scratch(source, span)
            emit(.assign(.local(value), .binary(member == .dividingChecked ? .div : .rem, a, b, mode: .wrapping)), span)
            emit(.assign(result, .aggregate(type(of: expr), case: 1, [.copy(.local(value))])), span)
            go(to: after)
            current = after
        case .toChecked:
            guard case .optional(let target) = types[type(of: expr)] else { return false }
            let value = try operand(base)
            let result = destination ?? .local(temporary(type(of: expr), span))
            let after = newBlock(span)
            if types.isInteger(target) && !trapRules.isLossless(from: source, to: target) {
                let fits = scratch(types.boolType, span)
                emit(.assign(.local(fits), .fits(value, target)), span)
                let none = newBlock(span), some = newBlock(span)
                terminate(.branch(.copy(.local(fits)), then: some, else: none))
                current = none
                emit(.assign(result, .aggregate(type(of: expr), case: 0, [])), span)
                go(to: after)
                current = some
            }
            let converted = scratch(target, span)
            emit(.assign(.local(converted), .convert(value, target, saturating: false)), span)
            emit(.assign(result, .aggregate(type(of: expr), case: 1, [.copy(.local(converted))])), span)
            go(to: after)
            current = after
        default:
            return false
        }
        return true
    }
}
