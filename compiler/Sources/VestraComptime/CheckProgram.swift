import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax

/// Type checks a program. Where an array length takes compile-time execution to
/// find, such as a call of a `comptime func` (§10, §11), the program is checked
/// once to have something to execute, and again with what that found.
public func checkProgram(
    libFiles: [SourceFileAST], sourceFiles: [SourceFileAST], diagnostics: DiagnosticEngine,
    target: TargetConfig = .macOSArm64, build: BuildInputs = BuildInputs()
) -> TypedProgram {
    var folded: [FileID: [ExprID: ConstArgValue]] = [:]
    // A length may depend on the layout of a type that holds another.
    var destroyed: Set<SourceSpan> = []
    for round in 0... {
        let found = DiagnosticEngine()
        let checker = TypeChecker(diagnostics: found, target: target)
        checker.build = build
        checker.foldedConstants = folded
        let typed = checker.check(libFiles: libFiles, sourceFiles: sourceFiles)
        var progressed = false
        if round < 4 && !checker.unfoldedLengths.isEmpty {
            // What goes wrong here is reported by the run that checks the whole program.
            let evaluator = ComptimeEvaluator(program: typed, diagnostics: DiagnosticEngine())
            for (file, expr) in checker.unfoldedLengths where folded[file]?[expr] == nil {
                guard let value = evaluator.evaluateInteger(expr, in: file) else { continue }
                folded[file, default: [:]][expr] = .int(value)
                progressed = true
            }
            destroyed.formUnion(evaluator.destroyedAt)
        }
        if !progressed {
            // A length with no value for that reason mismatches every type: the
            // reason is what is said.
            if !destroyed.isEmpty { found.removeAll(where: { $0.message.contains("[len]") }) }
            diagnostics.absorb(found)
            for span in destroyed.sorted(by: { $0.start < $1.start }) {
                diagnostics.error(
                    .comptimeAssert, "a value with a `deinit` would be destroyed at compile time, where none runs (§10)",
                    at: span)
            }
            return typed
        }
    }
    fatalError("unreachable")
}
