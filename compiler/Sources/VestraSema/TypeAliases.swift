import VestraCore
import VestraDiagnostics
import VestraSyntax

// §6.1: `typealias Name[Params] = Type` is transparent. It is expanded where it
// is named, in the scope of the file that declares it.
extension TypeChecker {
    func expandAlias(_ symbol: SymbolID, _ arguments: [TypeArg], at span: SourceSpan) -> TypeID {
        guard case .typeAlias(let alias) = symbols[symbol], let ast = allASTs[alias.declFileID] else {
            return types.errorType
        }
        if arguments.count != alias.genericParams.count {
            diagnostics.error(.typeMismatch, "`\(alias.name)` takes \(alias.genericParams.count) argument(s), found \(arguments.count)", at: span)
            return types.errorType
        }
        guard expandingAliases.insert(symbol).inserted else {
            diagnostics.error(.typeMismatch, "`\(alias.name)` is defined in terms of itself", at: span)
            return types.errorType
        }
        let savedFile = currentFile, savedModule = currentModule, savedAST = currentAST
        let savedScope = genericScope, savedSelf = currentSelfType, savedBound = allowsFunctionBound
        defer {
            currentFile = savedFile
            currentModule = savedModule
            currentAST = savedAST
            genericScope = savedScope
            currentSelfType = savedSelf
            allowsFunctionBound = savedBound
            expandingAliases.remove(symbol)
        }
        currentFile = alias.declFileID
        currentModule = alias.declModuleID
        currentAST = ast
        genericScope = [:]
        currentSelfType = nil
        var params = alias.genericParams
        resolveGenericParamTypes(alias.decl.generics, info: &params)
        for param in params { genericScope[param.name] = param.symbol }
        allowsFunctionBound = true
        let aliased = resolveType(alias.decl.type)
        return rules.substitute(aliased, with: rules.buildSubstitution(params: params, args: arguments))
    }
}
