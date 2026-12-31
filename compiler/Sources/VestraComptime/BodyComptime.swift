import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax

// §10: every `comptime` block and expression of a body runs where the body is
// checked, however deeply it is nested, and those of a branch that a `comptime
// if` or `match` leaves out do not.
extension ComptimeEvaluator {
    /// Where the body of one function, in one instantiation, is run.
    struct BodyContext {
        let file: FileID
        let ast: SourceFileAST
        let module: ModuleID
        let typeSubst: [SymbolID: TypeArg]
        var selfType: TypeID?
        let label: String?
        var reportAt: SourceSpan? = nil
    }

    /// The blocks of one instance that the program builds, however it was reached:
    /// by a protocol bound, a `dyn` table or a `deinit` as much as by a call.
    public func runInstance(
        of body: Block, in file: FileID, typeSubst: [SymbolID: TypeArg], label: String
    ) {
        guard let ast = program.asts[file], let module = program.fileModules[file] else { return }
        runComptime(in: body, BodyContext(
            file: file, ast: ast, module: module, typeSubst: typeSubst, selfType: nil, label: label))
    }

    func runComptime(in body: Block, _ context: BodyContext) {
        var context = context
        context.selfType = context.selfType ?? enclosingSelf(at: body.span, typeSubst: context.typeSubst)
        let ast = context.ast
        var found: [(ExprID, SourceSpan)] = []
        for (index, node) in ast.arena.exprs.enumerated() {
            switch node.kind {
            case .comptimeBlock, .comptimeExpr:
                if within(node.span, body.span) { found.append((ExprID(UInt32(index)), node.span)) }
            default:
                continue
            }
        }
        // Outermost first.
        found.sort { $0.1.start != $1.1.start ? $0.1.start < $1.1.start : $0.1.end > $1.1.end }
        /// What has run, with all that it holds, and what is left out.
        var done: [SourceSpan] = []
        for (expr, span) in found {
            if done.contains(where: { within(span, $0) }) { continue }
            switch ast.arena[expr].kind {
            case .comptimeBlock(let block):
                done.append(span)
                runTopLevelComptimeBlock(
                    block, fileID: context.file, ast: ast, moduleID: context.module, typeSubst: context.typeSubst,
                    selfType: context.selfType, instantiationLabel: context.label, reportSpanOverride: context.reportAt)
            case .comptimeExpr(let inner):
                switch ast.arena[inner].kind {
                case .if(.expr, _, _), .match:
                    done += leftOut(by: inner, context)
                default:
                    done.append(span)
                    guard let type = program.exprTypes[context.file]?[expr] else { continue }
                    _ = evaluateValue(
                        expr, in: context.file, expected: program.rules.substitute(type, with: context.typeSubst),
                        typeSubst: context.typeSubst)
                }
            default:
                break
            }
        }
    }

    private func within(_ inner: SourceSpan, _ outer: SourceSpan) -> Bool {
        inner.fileID == outer.fileID && outer.start <= inner.start && inner.end <= outer.end
    }

    /// The branches of a `comptime if` or `match`, and of each `else if` after
    /// it, that are not taken. A condition that fails is reported.
    private func leftOut(by expr: ExprID, _ context: BodyContext) -> [SourceSpan] {
        let ast = context.ast
        // A walk's field is not known here: its copies are checked one by one.
        if program.lowering.fieldChoices[context.file]?[expr] != nil { return [] }
        guard let choice = evaluateChoice(
            of: expr, in: context.file, typeSubst: context.typeSubst, selfType: context.selfType) else { return [] }
        switch ast.arena[expr].kind {
        case .if(_, let thenBlock, let otherwise):
            var spans: [SourceSpan] = []
            if choice == 0 {
                switch otherwise {
                case .block(let block): spans.append(block.span)
                case .expr(let other): spans.append(ast.arena[other].span)
                case nil: break
                }
            } else {
                spans.append(thenBlock.span)
                if case .expr(let other) = otherwise { spans += leftOut(by: other, context) }
            }
            return spans
        case .match(_, _, let arms):
            return arms.enumerated().filter { $0.offset != choice }.map { $0.element.span }
        default:
            return []
        }
    }
}
