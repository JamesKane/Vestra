import VestraCore
import VestraDiagnostics
import VestraSyntax

// §11: `v.shuffle[[3, 2, 1, 0]]()`, whose lane `i` is lane `I[i]` of `v`.
extension TypeChecker {
    func shuffle(_ element: TypeID, lanes: ConstArgValue, list args: [BracketArg], at span: SourceSpan) -> TypeID {
        var chosen: ConstArgValue?
        if args.count == 1, case .arg(let argument) = args[0].kind {
            chosen = evalConstExpr(argument.expr)
        }
        let count: ConstArgValue
        switch chosen {
        case .list(let positions):
            count = .int(Int64(positions.count))
            for position in positions {
                if let width = lanes.asInt { checkLane(position, within: width, at: span) }
            }
        case .param(let parameter):
            // The list is fixed at each instantiation, and checked there.
            guard case .genericConstParam(_, let type) = symbols[parameter], case .array(_, let n) = types[type] else {
                diagnostics.error(.typeMismatch, "`shuffle` takes a list of lane numbers (§11)", at: span)
                return types.errorType
            }
            count = n
            if let width = lanes.asInt { shuffleWidths[parameter, default: []].append(width) }
        default:
            diagnostics.error(.typeMismatch, "`shuffle` takes a `const` list of lane numbers (§11)", at: span)
            return types.errorType
        }
        return types.function(isNoPanic: true, returnType: types.array(element: element, count: count))
    }

    func checkLane(_ position: ConstArgValue, within width: Int, at span: SourceSpan) {
        if let lane = position.asInt, lane >= 0, lane < width { return }
        diagnostics.error(.comptimeAssert, "there is no lane \(position) in a vector of \(width) (§11)", at: span)
    }
}
