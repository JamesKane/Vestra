import VestraCore
import VestraDiagnostics
import VestraSyntax

// §7.2: what a `where` clause adds to the parameters of its declaration.
extension TypeChecker {
    /// Adds the bounds to their parameters and returns the `const` predicates,
    /// which are checked at each instantiation.
    func applyWhere(_ clauses: [WhereConstraint], to params: inout [GenericParamInfo], at span: SourceSpan) -> [ExprID] {
        var predicates: [ExprID] = []
        let savedScope = genericScope
        defer { genericScope = savedScope }
        for param in params { genericScope[param.name] = param.symbol }
        for clause in clauses {
            switch clause {
            case .predicate(let expr):
                predicates.append(expr)
            case .bound(let subject, let bound):
                if case .named(let path, let args) = currentAST.arena[subject].kind, args.isEmpty, path.parts.count == 1,
                   let index = params.firstIndex(where: { $0.name == path.parts[0] }),
                   case .type(let bounds) = params[index].kind
                {
                    let all = bounds + resolveBounds(bound)
                    params[index] = GenericParamInfo(symbol: params[index].symbol, name: params[index].name, kind: .type(bounds: all))
                    typeParamBounds[params[index].symbol] = all
                } else {
                    unimplemented("a `where` bound on anything but a type parameter of this declaration", at: currentAST.arena[subject].span)
                }
            case .sameType(let subject, let value):
                if !pinSameType(subject, value, in: &params) {
                    unimplemented("this same-type constraint in `where`", at: currentAST.arena[subject].span)
                }
            }
        }
        return predicates
    }

    /// `where T: P`, for a parameter named by itself.
    func whereBounds(_ clauses: [WhereConstraint]) -> [(name: String, bound: TypeExprID)] {
        clauses.compactMap { clause in
            guard case .bound(let subject, let bound) = clause,
                  case .named(let path, let args) = currentAST.arena[subject].kind, args.isEmpty, path.parts.count == 1
            else { return nil }
            return (path.parts[0], bound)
        }
    }

    /// `where I.Element == U8` says what `I: Iterator[Element = U8]` says.
    private func pinSameType(_ subject: TypeExprID, _ value: TypeExprID, in params: inout [GenericParamInfo]) -> Bool {
        guard case .named(let path, let args) = currentAST.arena[subject].kind, args.isEmpty, path.parts.count == 2,
              let index = params.firstIndex(where: { $0.name == path.parts[0] }),
              case .type(var bounds) = params[index].kind,
              let at = bounds.firstIndex(where: {
                  guard case .nominal(let sym, _) = types[$0], case .protocol(let p) = symbols[sym] else { return false }
                  return p.assocTypes[path.parts[1]] != nil
              }),
              case .nominal(let protoSym, let pins) = types[bounds[at]]
        else { return false }
        bounds[at] = types.intern(.nominal(protoSym, pins + [.pin(path.parts[1], .type(resolveType(value)))]))
        params[index] = GenericParamInfo(symbol: params[index].symbol, name: params[index].name, kind: .type(bounds: bounds))
        typeParamBounds[params[index].symbol] = bounds
        return true
    }

    /// Checks `where N > 0` for the arguments of one instantiation.
    func checkPredicates(
        _ predicates: [ExprID], in file: FileID, params: [GenericParamInfo], subst: [SymbolID: TypeArg], at span: SourceSpan
    ) {
        guard !predicates.isEmpty, let ast = allASTs[file] else { return }
        var values: [SymbolID: ConstArgValue] = [:]
        for param in params {
            guard case .constant = param.kind else { continue }
            // An argument that is itself a parameter is checked where it is fixed.
            guard case .const(let value) = subst[param.symbol] else { return }
            if case .param = value { return }
            values[param.symbol] = value
        }
        let savedFile = currentFile, savedAST = currentAST, savedScope = genericScope, savedValues = constBindings
        defer {
            currentFile = savedFile
            currentAST = savedAST
            genericScope = savedScope
            constBindings = savedValues
        }
        currentFile = file
        currentAST = ast
        for param in params { genericScope[param.name] = param.symbol }
        constBindings = values
        for predicate in predicates {
            switch evalConstExpr(predicate) {
            case .bool(true):
                break
            case .bool(false):
                diagnostics.error(.typeMismatch, "these arguments do not satisfy the `where` clause (§7.2)", at: span)
            default:
                unimplemented("this `where` predicate", at: ast.arena[predicate].span)
            }
        }
    }
}
