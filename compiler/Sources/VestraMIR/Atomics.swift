import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax

// Atomics and fences (§12.2). An ordering held in a variable is a branch to one
// operation for each ordering, and a trap for those the operation does not take.

/// One atomic access. An ordering is its position in `MemoryOrder`.
public struct AtomicOp: Sendable {
    public enum Kind: String, Sendable {
        case load, store, exchange, fetchAdd, fetchSub, fetchAnd, fetchOr, fetchXor
        case compareExchange, compareExchangeWeak
    }
    public var kind: Kind
    public var place: MIRPlace
    public var value: Operand? = nil
    public var expected: Operand? = nil
    public var order = 4
    public var failure = 4
    public var destination: MIRPlace? = nil
}

extension FunctionBuilder {
    private enum Ordering {
        case fixed(Int)
        case variable(LocalID)
    }

    private static var relaxed: Int { 0 }
    private static var release: Int { 2 }

    private static func position(of name: String) -> Int? {
        ["relaxed", "acquire", "release", "acqRel", "seqCst"].firstIndex(of: name)
    }

    /// A failed compare-exchange's ordering where none is written.
    private static func derivedFailure(_ success: Int) -> Int { [0, 1, 0, 1, 4][success] }

    private static func allows(success: Int, failure: Int) -> Bool {
        let strength = [0, 1, 1, 2, 3]
        if failure == 2 || failure == 3 { return false }
        return strength[failure] <= strength[success] && !(failure == 1 && success == release)
    }

    private mutating func ordering(_ expr: ExprID) throws -> Ordering {
        let span = ast.arena[expr].span
        if program.constantOrderings[file]?.contains(expr) == true {
            var name: String? = nil
            switch ast.arena[expr].kind {
            case .implicitMember(let written): name = written
            case .member(_, let written): name = written
            default:
                if case .symbol(let symbol)? = program.lowering.names[file]?[expr],
                   case .enum(_, let found, _)? = lowering.evaluator.evaluateConst(symID: symbol) {
                    name = found
                }
            }
            guard let name, let found = FunctionBuilder.position(of: name) else {
                throw Unlowered(span: span, what: "this ordering")
            }
            return .fixed(found)
        }
        let value = try materialize(expr)
        let tag = scratch(types.intType, span)
        emit(.assign(.local(tag), .discriminant(value)), span)
        return .variable(tag)
    }

    /// Emits `body` once for each ordering it may be, of those in `valid`.
    private mutating func withOrdering(
        _ order: Ordering, _ valid: [Int], _ span: SourceSpan, _ body: (inout FunctionBuilder, Int) -> Void
    ) {
        switch order {
        case .fixed(let value):
            body(&self, value)
        case .variable(let tag):
            let after = newBlock(span), otherwise = newBlock(span)
            let arms = valid.map { (Tag(UInt64($0)), newBlock(span)) }
            terminate(.switchInt(.copy(.local(tag)), arms, otherwise: otherwise))
            for (value, block) in arms {
                current = block
                body(&self, Int(value.low))
                terminate(.goto(after))
            }
            current = otherwise
            refuse(span)
            terminate(.goto(after))
            current = after
        }
    }

    private mutating func refuse(_ span: SourceSpan) {
        let never = scratch(types.boolType, span)
        emit(.assign(.local(never), .use(.constant(.bool(false)))), span)
        // The check always fails; nothing follows it that runs.
        try? check(.use(.copy(.local(never))), expected: true, .atomicOrder, span)
        cut(.unreachable, span)
    }

    mutating func lowerFence(_ name: String, args: [CallArg], _ span: SourceSpan) throws {
        guard name == "atomicFence" else {
            emit(.fence(nil), span)
            return
        }
        let order = try ordering(args[0].expr)
        withOrdering(order, [1, 2, 3, 4], span) { b, value in b.emit(.fence(value), span) }
    }

    mutating func lowerAtomicBuiltin(
        _ member: BuiltinMember, _ expr: ExprID, base: ExprID, args: [CallArg], into destination: MIRPlace?
    ) throws -> Bool {
        let span = ast.arena[expr].span
        guard case .nominal(let sym, let typeArgs) = types[type(of: base)], sym == symbols.atomicSym,
              case .type(let element)? = typeArgs.first, let kind = AtomicOp.Kind(rawValue: member.rawValue) else { return false }
        // `[2]UInt` needs a double-word compare-and-swap, which only `aarch64`
        // gives without a library's lock (§12.2).
        if case .array = types[element], lowering.architecture != "aarch64" {
            throw Unlowered(span: span, what: "a double-word atomic on a target without a double-word compare-and-swap")
        }
        var op = AtomicOp(kind: kind, place: try materialize(base))
        var success: Ordering = .fixed(4)
        var failure: Ordering? = nil
        for arg in args {
            switch arg.label {
            case "order", "success": success = try ordering(arg.expr)
            case "failure": failure = try ordering(arg.expr)
            case "expected": op.expected = try operand(arg.expr)
            default: op.value = try operand(arg.expr)
            }
        }
        if kind != .store {
            op.destination = destination ?? .local(temporary(type(of: expr), span))
        }
        let isExchange = kind == .compareExchange || kind == .compareExchangeWeak
        let valid = kind == .load ? [0, 1, 4] : kind == .store ? [0, 2, 4] : [0, 1, 2, 3, 4]
        withOrdering(success, valid, span) { b, order in
            var made = op
            made.order = order
            if !isExchange {
                b.emit(.atomic(made), span)
            } else if let failure {
                b.withOrdering(failure, (0...4).filter { FunctionBuilder.allows(success: order, failure: $0) }, span) { b, value in
                    var made = made
                    made.failure = value
                    // A pair of constants is checked where it is written.
                    if FunctionBuilder.allows(success: order, failure: value) { b.emit(.atomic(made), span) } else { b.refuse(span) }
                }
            } else {
                made.failure = FunctionBuilder.derivedFailure(order)
                b.emit(.atomic(made), span)
            }
        }
        return true
    }
}
