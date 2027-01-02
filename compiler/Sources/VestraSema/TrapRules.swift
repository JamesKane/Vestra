import VestraCore
import VestraSyntax

/// The forms that cannot trap (§9.1), said once for the `@nopanic` check and
/// for code generation: what one finds safe, the other emits no check for.
public struct TrapRules {
    private let program: TypedProgram
    private let ast: SourceFileAST
    private let file: FileID

    public init(program: TypedProgram, file: FileID, ast: SourceFileAST) {
        self.program = program
        self.ast = ast
        self.file = file
    }

    /// The value of an expression made of literals and `const` names.
    public func constantInt(_ expr: ExprID) -> Int64? {
        switch ast.arena[expr].kind {
        case .intLiteral(let text):
            let digits = text.filter { $0 != "_" }
            for (prefix, radix) in [("0x", 16), ("0o", 8), ("0b", 2)] where digits.hasPrefix(prefix) {
                return Int64(digits.dropFirst(2), radix: radix)
            }
            return Int64(digits)
        case .ident:
            return program.constantNames[file]?[expr]
        case .unary(.negate, let inner):
            return constantInt(inner).flatMap { $0 == .min ? nil : -$0 }
        case .binary(let op, let lhs, let rhs):
            guard let a = constantInt(lhs), let b = constantInt(rhs) else { return nil }
            let result: (Int64, Bool)
            switch op {
            case .add: result = a.addingReportingOverflow(b)
            case .sub: result = a.subtractingReportingOverflow(b)
            case .mul: result = a.multipliedReportingOverflow(by: b)
            default: return nil
            }
            return result.1 ? nil : result.0
        default:
            return nil
        }
    }

    /// A shift by a constant in `0..<T.bitWidth` cannot trap, nor a division by
    /// a non-zero constant, other than `-1` for a signed type.
    public func cannotTrap(_ op: BinaryOp, by operand: ExprID, of type: TypeID) -> Bool {
        guard let n = constantInt(operand) else { return false }
        switch op {
        case .shl, .shr:
            guard let layout = program.rules.layout(of: type) else { return false }
            return n >= 0 && n < layout.size * 8
        case .div, .rem:
            return n != 0 && !(isSigned(type) && n == -1)
        default:
            return false
        }
    }

    /// A fixed array indexed by a constant in `0..<N` needs no check.
    public func indexCannotTrap(of base: TypeID, _ args: [BracketArg]) -> Bool {
        guard args.count == 1, case .arg(let index) = args[0].kind else { return false }
        return indexCannotTrap(of: base, index.expr)
    }

    public func indexCannotTrap(of base: TypeID, _ index: ExprID) -> Bool {
        guard case .array(_, let count) = program.types[base], let n = count.asInt,
              let i = constantInt(index) else { return false }
        return i >= 0 && i < n
    }

    /// Every value of `source` fits `target`.
    public func isLossless(from source: TypeID, to target: TypeID) -> Bool {
        guard let from = program.rules.layout(of: source), let to = program.rules.layout(of: target) else { return false }
        if program.types.isFloat(target) {
            if program.types.isFloat(source) { return from.size <= to.size }
            // `UInt128.max` alone of the integers rounds past what `Float32` holds.
            return program.types.isInteger(source) && (isSigned(source) || from.size < 16 || to.size > 4)
        }
        guard program.types.isInteger(source), program.types.isInteger(target) else { return false }
        if isSigned(source) == isSigned(target) { return from.size <= to.size }
        return !isSigned(source) && from.size < to.size
    }

    public func isSigned(_ type: TypeID) -> Bool {
        guard case .primitive(let p) = program.types[type] else { return false }
        return p.rawValue.hasPrefix("Int")
    }
}
