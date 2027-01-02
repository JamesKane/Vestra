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
        var label: String?
        var reportAt: SourceSpan? = nil
        /// In a walk, the field that it is at, by the name it is bound to, and
        /// those of the walks around it.
        var walked: [String: ComptimeValue]? = nil
        /// Where the tables of that field's check are.
        var reading: FileID? = nil
    }

    /// The blocks of one instance that the program builds, however it was reached:
    /// by a protocol bound, a `dyn` table or a `deinit` as much as by a call.
    public func runInstance(
        of body: Block, in file: FileID, typeSubst: [SymbolID: TypeArg], label: String
    ) {
        guard let ast = program.asts[file], let module = program.fileModules[file] else { return }
        var label = label
        let owner = protocolAround(body.span)
        if let owner, case .type(let adopting)? = typeSubst[owner] {
            label += " for \(program.types.format(adopting, symbols: program.symbols))"
        }
        runComptime(in: body, BodyContext(
            file: file, ast: ast, module: module, typeSubst: typeSubst, selfType: nil, label: label))
        if owner != nil { checkUsesOfSelf(in: body, file: file, ast: ast, typeSubst: typeSubst, label: label) }
    }

    func runComptime(in body: Block, _ context: BodyContext) {
        var context = context
        context.selfType = context.selfType ?? enclosingSelf(at: body.span, typeSubst: context.typeSubst)
        runComptime(within: body.span, context)
    }

    private func runComptime(within body: SourceSpan, _ context: BodyContext) {
        let ast = context.ast
        // The body of a walk is there once for each field (§10).
        let walks = self.walks(within: body, of: ast)
        // In a default whose type is not known, what depends on that waits for it.
        let waiting = context.selfType == nil ? protocolAround(body) : nil
        var found: [(ExprID, SourceSpan)] = []
        for (index, node) in ast.arena.exprs.enumerated() {
            switch node.kind {
            case .comptimeBlock, .comptimeExpr:
                if within(node.span, body) { found.append((ExprID(UInt32(index)), node.span)) }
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
            if let walk = walks.first(where: { within(span, $0.body) }) {
                done.append(walk.body)
                if context.selfType == nil { continue }
                runWalk(walk, context)
                continue
            }
            switch ast.arena[expr].kind {
            case .comptimeBlock(let block):
                done.append(span)
                if let waiting, names(waiting, span, ast) { continue }
                runTopLevelComptimeBlock(
                    block, fileID: context.file, ast: ast, moduleID: context.module, typeSubst: context.typeSubst,
                    selfType: context.selfType, instantiationLabel: context.label, reportSpanOverride: context.reportAt,
                    locals: context.walked ?? [:], reading: context.reading)
            case .comptimeExpr(let inner):
                switch ast.arena[inner].kind {
                case .if(.expr, _, _), .match:
                    if let waiting, names(waiting, span, ast) { done.append(span) } else { done += leftOut(by: inner, context) }
                default:
                    done.append(span)
                    if let waiting, names(waiting, span, ast) { continue }
                    guard let type = program.exprTypes[context.reading ?? context.file]?[expr] else { continue }
                    _ = evaluateValue(
                        expr, in: context.file, expected: program.rules.substitute(type, with: context.typeSubst),
                        typeSubst: context.typeSubst, locals: context.walked ?? [:], reading: context.reading)
                }
            default:
                break
            }
        }
    }

    /// Whether what is written at `span` names `Self`, `self`, or something else
    /// that is known only with the type that conforms to the protocol `owner`.
    private func names(_ owner: SymbolID, _ span: SourceSpan, _ ast: SourceFileAST) -> Bool {
        guard case .protocol(let p) = program.symbols[owner] else { return false }
        let unknown = Set(p.genericParams.map(\.name) + p.assocTypes.keys + ["Self", "self"])
        for node in ast.arena.types where within(node.span, span) {
            if case .named(let path, _) = node.kind, unknown.contains(path.parts[0]) { return true }
        }
        for node in ast.arena.exprs where within(node.span, span) {
            switch node.kind {
            case .selfUpper, .selfLower: return true
            case .ident(let name): if unknown.contains(name) { return true }
            default: continue
            }
        }
        return false
    }

    /// A walk of the fields of `Self`, and the name that each is bound to.
    private struct Walk {
        let name: String?
        let body: SourceSpan
    }

    /// `for f in Type.of(Self).fields { ... }` and `Self.make({ f => ... })`.
    private func walks(within span: SourceSpan, of ast: SourceFileAST) -> [Walk] {
        var found: [Walk] = []
        for node in ast.arena.stmts where within(node.span, span) {
            guard case .for(_, let pattern, _, let iterable, let body) = node.kind, isFieldsOfSelf(iterable, of: ast) else { continue }
            found.append(Walk(name: ast.arena.boundName(of: pattern), body: body.span))
        }
        for node in ast.arena.exprs where within(node.span, span) {
            guard case .call(let callee, let args) = node.kind, args.count == 1,
                  case .member(let base, "make") = ast.arena[callee].kind,
                  ast.arena[base].kind == .selfUpper || ast.arena[base].kind == .ident("Self"),
                  case .closure(_, let params, let body) = ast.arena[args[0].expr].kind else { continue }
            found.append(Walk(name: params.first, body: body.span))
        }
        return found
    }

    private func runWalk(_ walk: Walk, _ context: BodyContext) {
        guard let owner = context.selfType, let fields = layout.layout(of: owner)?.fields else { return }
        for field in fields {
            var copy = context
            copy.walked = context.walked ?? [:]
            if let name = walk.name { copy.walked?[name] = .fieldValue(ownerType: owner, field: field) }
            copy.reading = context.walked != nil ? context.reading : self.copy(for: field, of: owner, at: walk.body) ?? context.reading
            copy.label = context.label.map { "\($0), field \(field.name)" }
            let reported = diagnostics.diagnostics.count
            runComptime(within: walk.body, copy)
            // What is wrong for one field is often so for all: it is said once.
            if diagnostics.diagnostics.count > reported { return }
        }
    }

    private func within(_ inner: SourceSpan, _ outer: SourceSpan) -> Bool {
        inner.fileID == outer.fileID && outer.start <= inner.start && inner.end <= outer.end
    }

    /// The branches of a `comptime if` or `match`, and of each `else if` after
    /// it, that are not taken. A condition that fails is reported.
    private func leftOut(by expr: ExprID, _ context: BodyContext) -> [SourceSpan] {
        let ast = context.ast
        // Outside a walk of its own this is one copy's answer, not each one's.
        if context.walked == nil, program.lowering.fieldChoices[context.file]?[expr] != nil { return [] }
        guard let choice = evaluateChoice(
            of: expr, in: context.file, typeSubst: context.typeSubst, selfType: context.selfType,
            locals: context.walked ?? [:], reading: context.reading) else { return [] }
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
