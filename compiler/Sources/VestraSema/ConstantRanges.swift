import Foundation
import VestraCore
import VestraDiagnostics
import VestraSyntax

// §4.1: a constant expression that overflows its type is a compile error, wherever
// it is written. In a `comptime` context the evaluator reports it.
extension TypeChecker {
    /// The bounds of a fixed or pointer-sized integer type of at most 64 bits.
    private func bounds(of type: TypeID) -> (low: Decimal, high: Decimal, name: String)? {
        guard case .primitive(let p) = types[type], p.isInteger, !p.rawValue.hasSuffix("128") else { return nil }
        let name = p.rawValue
        let width = name.hasSuffix("8") ? 8 : name.hasSuffix("16") ? 16 : name.hasSuffix("32") ? 32
            : name.hasSuffix("64") ? 64 : target.pointerBits
        let signed = !name.hasPrefix("UInt")
        let span = pow(Decimal(2), signed ? width - 1 : width)
        return (signed ? -span : 0, span - 1, name)
    }

    /// The exact value of an expression made of literals and `const` names.
    func exactValue(_ expr: ExprID) -> Decimal? {
        switch currentAST.arena[expr].kind {
        case .intLiteral(let raw):
            switch parseIntConstValue(raw) {
            case .int(let v): return Decimal(v)
            case .uint(let v): return Decimal(v)
            default: return nil
            }
        case .ident(let name):
            guard lookupLocal(name) == nil, case .int(let v) = evalConstExpr(expr) else { return nil }
            return Decimal(v)
        case .member(let base, let name):
            if case .ident(let of) = currentAST.arena[base].kind, let kind = PrimitiveKind(rawValue: of),
               let range = bounds(of: types.primitive(kind)), name == "max" || name == "min" {
                return name == "max" ? range.high : range.low
            }
            guard case .int(let v) = evalConstExpr(expr) else { return nil }
            return Decimal(v)
        case .unary(.negate, let inner):
            return exactValue(inner).map { -$0 }
        case .call(let callee, let args) where args.count == 1 && args[0].label == nil:
            guard case .ident(let name) = currentAST.arena[callee].kind, PrimitiveKind(rawValue: name) != nil else { return nil }
            return exactValue(args[0].expr)
        case .binary(let op, let lhs, let rhs):
            guard let a = exactValue(lhs), let b = exactValue(rhs) else { return nil }
            switch op {
            case .add: return a + b
            case .sub: return a - b
            case .mul: return a * b
            case .div, .rem:
                guard b != 0 else { return nil }
                var quotient = abs(a) / abs(b), whole = Decimal()
                NSDecimalRound(&whole, &quotient, 0, .down)
                if (a < 0) != (b < 0) { whole = -whole }
                return op == .div ? whole : a - whole * b
            case .shl:
                guard b >= 0, b < 64 else { return nil }
                return a * pow(Decimal(2), NSDecimalNumber(decimal: b).intValue)
            default:
                return nil
            }
        default:
            return nil
        }
    }

    /// `expr`, computed in `type`, when all of it is constant.
    func checkConstantRange(_ expr: ExprID, _ type: TypeID) {
        guard !isInComptimeContext, let range = bounds(of: type) else { return }
        // `MIN % -1` is zero, and overflows nonetheless (§4.1).
        if case .binary(.rem, let lhs, let rhs) = currentAST.arena[expr].kind, range.low < 0,
           exactValue(lhs) == range.low, exactValue(rhs) == -1 {
            diagnostics.error(.typeMismatch, "`MIN % -1` overflows `\(range.name)` (§4.1)", at: currentAST.arena[expr].span)
            return
        }
        guard let value = exactValue(expr), value < range.low || value > range.high else { return }
        diagnostics.error(.typeMismatch, "this constant is \(value), which does not fit `\(range.name)` (§4.1)", at: currentAST.arena[expr].span)
    }

    /// A constant index names an element the array has.
    func checkConstantIndex(_ index: ExprID, of count: Int) {
        guard !isInComptimeContext, let value = exactValue(index), value < 0 || value >= Decimal(count) else { return }
        diagnostics.error(.comptimeAssert, "index \(value) is out of bounds for an array of \(count) (§11)", at: currentAST.arena[index].span)
    }

    /// The amount of a shift, where it is constant.
    func checkConstantShift(_ amount: ExprID, of type: TypeID) {
        guard !isInComptimeContext, case .primitive(let p) = types[type], p.isInteger, let value = exactValue(amount) else { return }
        let width = p.rawValue.hasSuffix("128") ? 128 : bounds(of: type).map {
            Int(NSDecimalNumber(decimal: $0.high - $0.low + 1).doubleValue.binade.exponent)
        } ?? 64
        if value < 0 || value >= Decimal(width) {
            diagnostics.error(.typeMismatch, "a shift amount is below the width, \(width) (§4.1)", at: currentAST.arena[amount].span)
        }
    }
}
