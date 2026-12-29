import VestraCore
import VestraSyntax

extension TypedProgram {
    /// Whether the expression is a byte-string literal, a `const`, or a field or
    /// element of one. A `Span` of it views static data (§5.4): one copy that
    /// lasts as long as the program, not the fresh one that another use gets.
    public func isConstantData(_ expr: ExprID, in file: FileID) -> Bool {
        guard let ast = asts[file] else { return false }
        func constant(_ symbol: SymbolID) -> Bool {
            if case .const = symbols[symbol] { return true }
            return false
        }
        switch ast.arena[expr].kind {
        case .byteStringLiteral:
            return true
        case .ident:
            if case .symbol(let symbol)? = lowering.names[file]?[expr] { return constant(symbol) }
            return false
        case .member(let base, _):
            switch lowering.members[file]?[expr] {
            case .constant(let symbol)?, .moduleMember(let symbol)?: return constant(symbol)
            case .field?: return isConstantData(base, in: file)
            default: return false
            }
        case .bracketApply(let base, _):
            guard let type = exprTypes[file]?[base], case .array = types[type] else { return false }
            return isConstantData(base, in: file)
        default:
            return false
        }
    }
}
