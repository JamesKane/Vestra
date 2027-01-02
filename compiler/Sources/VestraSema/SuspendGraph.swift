import VestraCore
import VestraDiagnostics
import VestraSyntax

// §12.7: recursion among suspending functions is an error, since the stack they
// need would have no bound. That includes recursion through a closure.
//
// Sema records what each body calls and which function values go where; this
// works out which parameters are called on the caller's stack and looks for a
// cycle of suspending calls. A call through a budget, whose body is unknown, adds
// no edge: the budget is checked instead.

/// A body that runs on a stack.
enum SuspendNode: Hashable {
    case function(SymbolID)
    case closure(FileID, ExprID)
}

/// A function value, where it can be told which.
enum FlowValue: Hashable {
    case body(SuspendNode)
    case parameter(SymbolID, Int)
}

struct FlowEvent {
    enum Kind {
        case call(SymbolID)
        case invoke(FlowValue)
        case pass(to: SymbolID, index: Int, value: FlowValue)
    }
    let from: SuspendNode
    let kind: Kind
    let span: SourceSpan
}

extension TypeChecker {
    /// What an expression is, as a function value.
    func flowValue(_ expr: ExprID) -> FlowValue? {
        switch currentAST.arena[expr].kind {
        case .closure:
            return .body(.closure(currentFile, expr))
        case .ident(let name):
            if lookupLocal(name) != nil { return localFunctions[name] }
            if let sym = calleeFuncSymbol[expr] { return .body(.function(sym)) }
            return nil
        default:
            return nil
        }
    }

    func noteFlow(_ calleeExpr: ExprID, _ calleeTy: TypeID, _ args: [CallArg], at span: SourceSpan) {
        noteNeed(calleeExpr, calleeTy, args, at: span)
        guard let from = currentNode else { return }
        func add(_ kind: FlowEvent.Kind) { flowEvents.append(FlowEvent(from: from, kind: kind, span: span)) }
        if let callee = calleeFuncSymbol[calleeExpr] {
            add(.call(callee))
            for (i, arg) in args.enumerated() {
                if let value = flowValue(arg.expr) { add(.pass(to: callee, index: i, value: value)) }
            }
        } else {
            // A function value, or a field or `dyn` method: what it is given may be called.
            if let value = flowValue(calleeExpr) { add(.invoke(value)) }
            for arg in args {
                if let value = flowValue(arg.expr) { add(.invoke(value)) }
            }
        }
    }

    /// What the call needs of the stack, and what its arguments must fit in.
    private func noteNeed(_ calleeExpr: ExprID, _ calleeTy: TypeID, _ args: [CallArg], at span: SourceSpan) {
        let function = calleeFuncSymbol[calleeExpr]
        var parameters: [FnParamType] = []
        if case .function(_, _, _, _, let p, _, _, _) = types[callableSignature(calleeTy)] { parameters = p }
        for (arg, parameter) in zip(args, parameters) {
            var type = parameter.type
            if case .optional(let inner) = types[type] { type = inner }
            guard case .function(let traits, _, _, _, _, _, _, _) = types[type], let bytes = traits.budget,
                  case .body(.function(let value)) = flowValue(arg.expr), case .func(let f) = symbols[value] else { continue }
            budgetObligations.append(BudgetObligation(function: f.span, bytes: bytes))
        }

        guard suspendingCalls.contains(span) else { return }
        // A closure that is lent to the call may be run by it, on this stack.
        for (arg, parameter) in zip(args, parameters) {
            guard case .closure = currentAST.arena[arg.expr].kind,
                  case .function(_, _, let isNonescaping, _, _, _, _, _) = types[parameter.type], isNonescaping else { continue }
            closureArguments[span, default: []].append(currentAST.arena[arg.expr].span)
        }
        // Through a generic bound the need is the implementation's, not the budget.
        var isStatic = false
        if case .member(let receiver, _) = currentAST.arena[calleeExpr].kind, let type = exprTypes[currentFile]?[receiver] {
            switch types[type] {
            case .typeParam, .assocType: isStatic = true
            default: break
            }
        }
        if let function, case .func(let f) = symbols[function] {
            // Within an image a function's own need counts, whatever its budget.
            var isProtocols = false
            if let owner = f.ownerType, case .protocol = symbols[owner] { isProtocols = true }
            if let bytes = f.stackBudget, !isStatic, isProtocols || f.isOpaque {
                suspendCallees[span] = .budget(bytes)
            } else {
                suspendCallees[span] = .direct(function)
            }
        } else if case .function(let traits, _, _, _, _, _, _, _) = types[callableSignature(calleeTy)], let bytes = traits.budget {
            suspendCallees[span] = .budget(bytes)
        } else {
            suspendCallees[span] = .unknown
        }
    }

    /// A body whose row has a variable may hold `asm`, itself or through what it
    /// calls, and then no instantiation of it may suspend.
    private func checkConditional(
        _ found: [SuspendNode: SourceSpan], _ tag: DiagnosticTag, _ message: String, _ target: (FlowEvent) -> FlowValue?
    ) {
        var holds = found
        var changed = true
        while changed {
            changed = false
            for event in flowEvents where maybeSuspendingCalls.contains(event.span) && holds[event.from] == nil {
                if case .body(let to) = target(event), let asm = holds[to] {
                    holds[event.from] = asm
                    changed = true
                }
            }
        }
        var reported: Set<SourceSpan> = []
        for event in flowEvents where suspendingCalls.contains(event.span) {
            if case .body(let to) = target(event), holds[to] != nil, reported.insert(event.span).inserted {
                diagnostics.error(tag, message, at: event.span)
            }
        }
    }

    func checkSuspendingRecursion() {
        // The parameters each node calls on its own stack, its closures included.
        var called: [SuspendNode: Set<FlowValue>] = [:]
        func invokes(_ function: SymbolID, _ index: Int) -> Bool {
            // No built-in calls a function it is given on the caller's stack:
            // `Fiber.start` gives it one of its own and `stackSize` only measures it.
            if case .func(let f) = symbols[function], f.isBuiltin { return false }
            // Without a body, what it is given is taken to be called.
            if !functionsWithBody.contains(function) { return true }
            return called[.function(function), default: []].contains(.parameter(function, index))
        }
        /// What a call or a value leads to on the same stack.
        func target(_ event: FlowEvent) -> FlowValue? {
            switch event.kind {
            case .call(let callee): return .body(.function(callee))
            case .invoke(let value): return value
            case .pass(let callee, let index, let value): return invokes(callee, index) ? value : nil
            }
        }
        defer {
            checkConditional(conditionalAsm, .asmInSuspending, "this call suspends, into a function that holds an `asm` block (§12.7)", target)
            checkConditional(
                conditionalHolds, .typeMismatch,
                "this call suspends, into a function that keeps a `nonescaping` function in a field, element or payload (§7.4)", target)
        }
        var changed = true
        while changed {
            changed = false
            for event in flowEvents {
                var found: Set<FlowValue> = []
                switch target(event) {
                case .parameter(let f, let i): found = [.parameter(f, i)]
                case .body(.closure(let file, let expr)): found = called[.closure(file, expr)] ?? []
                default: break
                }
                for value in found where called[event.from, default: []].insert(value).inserted {
                    changed = true
                }
            }
        }

        func suspends(_ span: SourceSpan) -> Bool { suspendingCalls.contains(span) || defaultSuspendCalls[span] != nil }
        var edges: [SuspendNode: [(to: SuspendNode, span: SourceSpan)]] = [:]
        var order: [SuspendNode] = []
        for event in flowEvents {
            guard suspends(event.span) || maybeSuspendingCalls.contains(event.span),
                  case .body(let to) = target(event) else { continue }
            if edges[event.from] == nil { order.append(event.from) }
            edges[event.from, default: []].append((to, event.span))
        }

        func describe(_ node: SuspendNode) -> String {
            if case .function(let sym) = node, case .func(let f) = symbols[sym] { return "`\(f.name)`" }
            return "a closure"
        }
        // Whether some instantiation runs the cycle suspending: a suspending call
        // leads into it, directly or through calls that pass their row on.
        func isEnteredSuspending(_ cycle: Set<SuspendNode>) -> Bool {
            var leadingIn = cycle
            var changed = true
            while changed {
                changed = false
                for event in flowEvents where maybeSuspendingCalls.contains(event.span) && !leadingIn.contains(event.from) {
                    if case .body(let to) = target(event), leadingIn.contains(to) {
                        leadingIn.insert(event.from)
                        changed = true
                    }
                }
            }
            return flowEvents.contains { event in
                guard suspends(event.span), case .body(let to) = target(event) else { return false }
                return leadingIn.contains(to)
            }
        }

        var done: Set<SuspendNode> = []
        var path: [(node: SuspendNode, span: SourceSpan?)] = []
        var reported: Set<SourceSpan> = []
        func visit(_ node: SuspendNode, via span: SourceSpan?) {
            path.append((node, span))
            for edge in edges[node] ?? [] {
                if let start = path.firstIndex(where: { $0.node == edge.to }) {
                    guard reported.insert(edge.span).inserted else { continue }
                    let chain = (path[start...].map { describe($0.node) } + [describe(edge.to)]).joined(separator: " → ")
                    let spans = path[(start + 1)...].compactMap(\.span) + [edge.span]
                    if spans.allSatisfy(suspends) {
                        diagnostics.error(.suspendingRecursion, "suspending functions may not recurse: \(chain) (§12.7)", at: edge.span)
                    } else if isEnteredSuspending(Set(path[start...].map(\.node))) {
                        diagnostics.error(.suspendingRecursion, "an instantiation that suspends recurses: \(chain) (§12.7)", at: edge.span)
                    }
                } else if !done.contains(edge.to) {
                    visit(edge.to, via: edge.span)
                }
            }
            path.removeLast()
            done.insert(node)
        }
        // Functions first, in the order they call, so that the report is stable.
        for node in order where !done.contains(node) {
            if case .function = node { visit(node, via: nil) }
        }
        for node in order where !done.contains(node) { visit(node, via: nil) }
    }
}
