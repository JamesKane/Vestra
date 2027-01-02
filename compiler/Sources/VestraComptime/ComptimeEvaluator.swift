import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax

/// Result of running Phase 4 (`VestraComptime`) over a `TypedProgram`.
public struct ComptimeResult: Sendable {
    public let evaluatedConsts: [SymbolID: ComptimeValue]
    public let expandedDerives: [ExpandedDerive]

    public init(evaluatedConsts: [SymbolID: ComptimeValue], expandedDerives: [ExpandedDerive]) {
        self.evaluatedConsts = evaluatedConsts
        self.expandedDerives = expandedDerives
    }
}

/// Record of a `derive(P) for T` expansion validated by `VestraComptime` (§10).
public struct ExpandedDerive: Equatable, Sendable {
    public let targetType: TypeID
    public let protocolSym: SymbolID
    public let methodNames: [String]
    public let fieldNames: [String]
    public let span: SourceSpan

    public init(targetType: TypeID, protocolSym: SymbolID, methodNames: [String], fieldNames: [String], span: SourceSpan) {
        self.targetType = targetType
        self.protocolSym = protocolSym
        self.methodNames = methodNames
        self.fieldNames = fieldNames
        self.span = span
    }
}

/// Deterministic, sandboxed compile-time interpreter & reflection engine (§10).
public final class ComptimeEvaluator {
    public let program: TypedProgram
    public let layout: TargetLayout
    public let diagnostics: DiagnosticEngine
    public let stepBudget: Int
    public let cfgProfile: String
    public let cfgFeatures: Set<String>
    public let cfgOptions: [String: String]
    private var hasRoom = false
    private var checkedTypes: Set<TypeID> = []
    private var usesOfSelf: [SourceSpan: (types: [(TypeID, SourceSpan)], calls: [GenericCall])] = [:]
    private var protocolSpans: [FileID: [(SourceSpan, SymbolID)]]?
    /// The instance of a default that is being checked, for what is said of it.
    private var instanceChecked: String?
    private var closures: [ClosureValue] = []
    /// How many values that have a `deinit` the evaluation under way has made.
    private var deinitMade = 0
    /// That of the evaluation under way: the package it is written in sets it (§13.2).
    private var budget = 0

    private func startSteps(in file: FileID) {
        steps = 0
        deinitMade = 0
        budget = program.build.packages[file]?.comptimeSteps ?? stepBudget
    }

    private var steps: Int = 0
    /// Each call nests the interpreter, so how deep calls go is bounded before
    /// the compiler's own stack is.
    public var maxCallDepth = 2000
    /// Where an integer was refused because working it out destroys a value with
    /// a `deinit`: the caller reports it, since it may discard what else is said.
    public private(set) var destroyedAt: Set<SourceSpan> = []
    /// How many elements one array may have at compile time.
    static let maxElements = 1 << 24
    private var callDepth = 0
    private var constCache: [SymbolID: ComptimeValue] = [:]
    private var constEvaluating: Set<SymbolID> = []
    private var expandedDerives: [ExpandedDerive] = []

    enum EvalSignal: Error {
        case returnValue(ComptimeValue)
        case breakLoop(label: String?)
        case continueLoop(label: String?)
        case fail(tag: DiagnosticTag, message: String, span: SourceSpan)
        /// An error on its way to a `catch` (§9).
        case thrown(ComptimeValue, span: SourceSpan)
    }

    final class EvalScope {
        var values: [String: ComptimeValue]
        /// The names that stand for a place elsewhere: what is bound `inout`.
        var aliases: [String: Place] = [:]
        init(_ values: [String: ComptimeValue] = [:]) { self.values = values }
    }

    final class EvalFrame {
        let fileID: FileID
        /// The file number under which the tables of the check are: that of a
        /// field's copy in a walk of a reflective default (§10), else `fileID`.
        var reading: FileID
        /// Whether this is in a walk. What a walk within it does is read as the
        /// outer one's field has it: only that field is known to the check.
        var isWalking = false
        let ast: SourceFileAST
        let moduleID: ModuleID
        var locals: [EvalScope]
        var typeSubst: [SymbolID: TypeArg]
        var selfType: TypeID?
        var instantiationLabel: String?
        /// What a receiver before `?.` holds, while the call after it runs.
        var chained: [ExprID: (value: ComptimeValue, type: TypeID?, place: Place?)] = [:]
        /// Whether the last call through `?.` found `nil`.
        var chainWasNil = false

        init(
            fileID: FileID,
            reading: FileID? = nil,
            ast: SourceFileAST,
            moduleID: ModuleID,
            typeSubst: [SymbolID: TypeArg] = [:],
            selfType: TypeID? = nil,
            instantiationLabel: String? = nil
        ) {
            self.fileID = fileID
            self.reading = reading ?? fileID
            self.ast = ast
            self.moduleID = moduleID
            self.locals = [EvalScope()]
            self.typeSubst = typeSubst
            self.selfType = selfType
            self.instantiationLabel = instantiationLabel
        }

        func pushScope() { locals.append(EvalScope()) }
        func popScope() { if locals.count > 1 { locals.removeLast() } }

        func bind(_ name: String, _ value: ComptimeValue) {
            locals[locals.count - 1].aliases[name] = nil
            locals[locals.count - 1].values[name] = value
        }

        func alias(_ name: String, _ place: Place) {
            locals[locals.count - 1].values[name] = nil
            locals[locals.count - 1].aliases[name] = place
        }

        func scope(of name: String) -> EvalScope? {
            locals.last { $0.values[name] != nil || $0.aliases[name] != nil }
        }

    }

    /// A closure's code and what it captured.
    struct ClosureValue {
        let fileID: FileID
        let reading: FileID
        let isWalking: Bool
        let ast: SourceFileAST
        let moduleID: ModuleID
        let typeSubst: [SymbolID: TypeArg]
        let selfType: TypeID?
        let label: String?
        let params: [String]
        let body: Block
        /// What it only reads, as it was.
        let copied: [String: ComptimeValue]
        /// What it changes, where that lives.
        let shared: [(String, EvalScope)]
    }

    /// Somewhere a value can be stored: a local, or a part of one.
    struct Place {
        enum Step {
            case field(String)
            case index(Int)
            case unwrap
            /// The payload of the case an enum value is.
            case payload(Int)
        }
        let scope: EvalScope
        let name: String
        var path: [Step] = []
    }

    public init(
        program: TypedProgram,
        diagnostics: DiagnosticEngine,
        stepBudget: Int = 1_000_000,
        cfgProfile: String? = nil,
        cfgFeatures: Set<String>? = nil,
        cfgOptions: [String: String]? = nil
    ) {
        self.program = program
        self.layout = TargetLayout(program: program)
        self.diagnostics = diagnostics
        self.stepBudget = stepBudget
        self.cfgProfile = cfgProfile ?? program.build.profile
        self.cfgFeatures = cfgFeatures ?? program.build.features
        self.cfgOptions = cfgOptions ?? program.build.options
    }

    /// An evaluation nests the interpreter for each call, so it runs where
    /// `maxCallDepth` of them fit, whatever thread asks.
    private func withRoom<T>(_ body: () -> T) -> T {
        if hasRoom { return body() }
        hasRoom = true
        defer { hasRoom = false }
        // One level of `comptime` calls is a dozen of the interpreter's frames;
        // the memory is only reserved until it is used.
        return onLargeStack(size: 1 << 30, body)
    }

    /// Runs all Phase 4 compile-time checks, layout validations, assertions, and derive expansions.
    @discardableResult
    public func runAll() -> ComptimeResult {
        withRoom { runChecks() }
    }

    private func runChecks() -> ComptimeResult {
        // 1. Validate @repr and @bits layout attributes on all user declarations.
        layout.validateAllDeclarations(diagnostics: diagnostics)

        // 2. Evaluate module-scope `const` declarations.
        for fileID in program.fileOrder {
            guard let ast = program.asts[fileID] else { continue }
            for declID in ast.declarations {
                if case .const = ast.arena[declID].kind,
                   let symID = program.declSymbols[fileID]?[declID]
                {
                    _ = evaluateConst(symID: symID)
                }
            }
        }

        // A `static`'s initializer is a constant too. `build` evaluates it again to
        // write it out; here it is so that `check` refuses what `build` would.
        for fileID in program.fileOrder {
            guard let ast = program.asts[fileID] else { continue }
            for declID in ast.declarations {
                guard case .static(let decl) = ast.arena[declID].kind, let value = decl.value,
                      let symID = program.declSymbols[fileID]?[declID],
                      case .staticVar(let symbol) = program.symbols[symID],
                      !symbol.isExtern, !symbol.isNoInit else { continue }
                _ = evaluateValue(value, in: fileID, expected: symbol.type)
            }
        }

        // 3. Evaluate module-scope `comptime { ... }` blocks (e.g., E15).
        for fileID in program.fileOrder {
            guard let ast = program.asts[fileID],
                  let modID = program.fileModules[fileID] else { continue }
            for declID in ast.declarations {
                if case .comptimeBlock(let block) = ast.arena[declID].kind {
                    runTopLevelComptimeBlock(
                        block,
                        fileID: fileID,
                        ast: ast,
                        moduleID: modID,
                        typeSubst: [:],
                        selfType: nil,
                        instantiationLabel: nil
                    )
                }
            }
        }

        // 4. Evaluate `comptime { ... }` blocks inside non-generic functions and methods.
        for fileID in program.fileOrder {
            guard let ast = program.asts[fileID],
                  let modID = program.fileModules[fileID] else { continue }
            for declID in ast.declarations {
                collectAndRunNonGenericComptimeBlocks(declID: declID, fileID: fileID, ast: ast, moduleID: modID)
            }
        }

        for obligation in program.predicateObligations {
            checkPredicates([obligation.predicate], in: obligation.file,
                            typeSubst: obligation.values.mapValues { .const($0) }, at: obligation.span)
        }

        checkTypePredicates()

        // 5. Evaluate `comptime { ... }` blocks inside every concrete generic instantiation (e.g., E11, E14).
        checkInstantiations(program.genericInstantiations, runningBlocks: true)

        // 6. Evaluate protocol `comptime { ... }` conformance requirements (§7.3, §10).
        // Those of a generic target run with its instantiations, in `checkType`.
        for check in program.protocolComptimeChecks where program.rules.isFixed(.type(check.targetType)) {
            runRequirements(check, of: check.targetType, at: check.span)
        }

        // 7. Expand & validate `derive(P) for T` declarations (§10).
        expandDerives()

        return ComptimeResult(evaluatedConsts: constCache, expandedDerives: expandedDerives)
    }

    /// Checks what `first` instantiates, and what that does in turn: a generic body
    /// instantiates what it calls with its own arguments.
    private func checkInstantiations(_ first: [GenericInstantiation], runningBlocks: Bool) {
        var seenInstantiations: Set<String> = []
        var pending = first.map { (inst: $0, depth: 0) }
        var next = 0
        while next < pending.count {
            let (inst, depth) = pending[next]
            next += 1
            // What the default of a protocol gives its own `Self` waits for the type,
            // and what it gives the value of a field, for the field.
            let given = inst.typeArgs + inst.ownerArgs
            if let owner = protocolAround(inst.span), given.contains(where: { program.rules.names($0, owner) }) { continue }
            if given.contains(where: { program.rules.mentions($0) { $0 == program.types.errorType } }) { continue }
            guard case .func(let fSym) = program.symbols[inst.symbol],
                  let (declFileID, declID) = program.symbolDecls[inst.symbol],
                  let ast = program.asts[declFileID],
                  case .function(let fnDecl) = ast.arena[declID].kind,
                  let body = fnDecl.body else { continue }

            let key = "\(inst.symbol.rawValue):\(inst.ownerArgs):\(inst.typeArgs)"
            if !seenInstantiations.insert(key).inserted { continue }

            var subst: [SymbolID: TypeArg] = [:]
            var selfTy: TypeID? = nil
            if let owner = fSym.ownerType {
                switch program.symbols[owner] {
                case .struct(let s):
                    subst.merge(program.rules.buildSubstitution(params: s.genericParams, args: inst.ownerArgs)) { _, n in n }
                    selfTy = program.types.intern(.nominal(owner, inst.ownerArgs))
                case .enum(let e):
                    subst.merge(program.rules.buildSubstitution(params: e.genericParams, args: inst.ownerArgs)) { _, n in n }
                    selfTy = program.types.intern(.nominal(owner, inst.ownerArgs))
                default:
                    break
                }
            }
            subst.merge(program.rules.buildSubstitution(params: fSym.genericParams, args: inst.typeArgs)) { _, n in n }
            checkPredicates(fSym.wherePredicates, in: declFileID, typeSubst: subst, at: inst.span)
            // In a default without its type, what names `Self` waits for it.
            var unknown: SymbolID? = nil
            if let owner = fSym.ownerType, case .protocol = program.symbols[owner] { unknown = owner }
            func waits(_ argument: TypeArg) -> Bool { unknown.map { program.rules.names(argument, $0) } ?? false }
            for type in typesWithin(fnDecl.span, of: declFileID, ast: ast) + fSym.params.map(\.type) + [fSym.returnType] where !waits(.type(type)) {
                checkType(program.rules.substitute(type, with: subst), at: inst.span)
            }

            // The bound stops a function that instantiates itself at ever larger types.
            if depth < 32 {
                for call in program.genericCalls
                where call.span.fileID == fnDecl.span.fileID && fnDecl.span.start <= call.span.start && call.span.end <= fnDecl.span.end {
                    if call.arguments.values.contains(where: waits) { continue }
                    if let made = instantiation(of: call, subst, at: inst.span) { pending.append((made, depth + 1)) }
                }
            }

            if !runningBlocks { continue }
            let argDesc = inst.typeArgs.map { formatTypeArg($0) }.joined(separator: ", ")
            let label = "\(fSym.name)[\(argDesc)]"
            runComptime(in: body, BodyContext(
                file: declFileID, ast: ast, module: fSym.declModuleID, typeSubst: subst, selfType: selfTy,
                label: label, reportAt: inst.span))
        }
    }

    /// In the default of a protocol, what names `Self` or the protocol's parameters
    /// is checked only here, where the type that conforms is known. The blocks run
    /// with each instance.
    func checkUsesOfSelf(in body: Block, file: FileID, ast: SourceFileAST, typeSubst: [SymbolID: TypeArg], label: String) {
        let saved = instanceChecked
        instanceChecked = label
        defer { instanceChecked = saved }
        let uses = usesOfSelf(in: body, file: file, ast: ast)
        for (type, span) in uses.types { checkType(program.rules.substitute(type, with: typeSubst), at: span) }
        checkInstantiations(uses.calls.compactMap { instantiation(of: $0, typeSubst, at: $0.span) }, runningBlocks: false)
    }

    /// The types and the calls of a default that depend on who adopts it. They are
    /// the same for each, so they are looked for once.
    private func usesOfSelf(in body: Block, file: FileID, ast: SourceFileAST) -> (types: [(TypeID, SourceSpan)], calls: [GenericCall]) {
        if let known = usesOfSelf[body.span] { return known }
        let owner = protocolAround(body.span)
        func depends(_ argument: TypeArg) -> Bool {
            !program.rules.isFixed(argument) || owner.map { program.rules.names(argument, $0) } ?? false
        }
        var types: [(TypeID, SourceSpan)] = []
        var seen: Set<TypeID> = []
        for (expr, type) in (program.exprTypes[file] ?? [:]).sorted(by: { $0.key.rawValue < $1.key.rawValue }) {
            let span = ast.arena[expr].span
            guard body.span.start <= span.start, span.end <= body.span.end else { continue }
            var named = type
            if case .metatype(let inner) = program.types[type] { named = inner }
            if depends(.type(named)), seen.insert(named).inserted { types.append((named, span)) }
        }
        let calls = program.genericCalls.filter {
            $0.span.fileID == file && body.span.start <= $0.span.start && $0.span.end <= body.span.end && $0.arguments.values.contains(where: depends)
        }
        usesOfSelf[body.span] = (types, calls)
        return (types, calls)
    }

    /// The protocol in whose declaration `span` is. Its `Self` is unknown there.
    func protocolAround(_ span: SourceSpan) -> SymbolID? {
        if protocolSpans == nil {
            var found: [FileID: [(SourceSpan, SymbolID)]] = [:]
            for (symbol, (file, decl)) in program.symbolDecls {
                guard case .protocol = program.symbols[symbol], let ast = program.asts[file] else { continue }
                found[file, default: []].append((ast.arena[decl].span, symbol))
            }
            protocolSpans = found
        }
        return protocolSpans?[span.fileID]?.first { $0.0.start <= span.start && span.end <= $0.0.end }?.1
    }

    /// What `call` instantiates in a body whose own arguments are `subst`, if that
    /// is known.
    private func instantiation(of call: GenericCall, _ subst: [SymbolID: TypeArg], at span: SourceSpan) -> GenericInstantiation? {
        let arguments = call.arguments.mapValues { program.rules.substitute(argument: $0, with: subst) }
        guard arguments.values.allSatisfy({ program.rules.isFixed($0) }),
              case .func(let callee) = program.symbols[call.callee] else { return nil }
        var ownerParams: [GenericParamInfo] = []
        if let owner = callee.ownerType {
            if case .struct(let s) = program.symbols[owner] { ownerParams = s.genericParams }
            if case .enum(let e) = program.symbols[owner] { ownerParams = e.genericParams }
        }
        let typeArgs = callee.genericParams.compactMap { arguments[$0.symbol] }
        let ownerArgs = ownerParams.compactMap { arguments[$0.symbol] }
        guard typeArgs.count == callee.genericParams.count, ownerArgs.count == ownerParams.count else { return nil }
        return GenericInstantiation(symbol: call.callee, typeArgs: typeArgs, ownerArgs: ownerArgs, span: span)
    }

    // MARK: - Top-Level Entry Helpers

    private func collectAndRunNonGenericComptimeBlocks(
        declID: DeclID,
        fileID: FileID,
        ast: SourceFileAST,
        moduleID: ModuleID
    ) {
        switch ast.arena[declID].kind {
        case .function(let fn):
            if fn.generics.isEmpty, let body = fn.body {
                runComptime(in: body, BodyContext(
                    file: fileID, ast: ast, module: moduleID, typeSubst: [:], selfType: nil, label: fn.name))
            }
        case .struct(let s):
            guard s.generics.isEmpty, let symID = program.declSymbols[fileID]?[declID] else { return }
            let selfTy = program.types.intern(.nominal(symID, []))
            for m in s.members {
                if case .decl(let mDeclID) = m, case .function(let fn) = ast.arena[mDeclID].kind, fn.generics.isEmpty, let body = fn.body {
                    runComptime(in: body, BodyContext(
                    file: fileID, ast: ast, module: moduleID, typeSubst: [:], selfType: selfTy, label: "\(s.name).\(fn.name)"))
                }
            }
        case .enum(let e):
            guard e.generics.isEmpty, let symID = program.declSymbols[fileID]?[declID] else { return }
            let selfTy = program.types.intern(.nominal(symID, []))
            for m in e.members {
                if case .decl(let mDeclID) = m, case .function(let fn) = ast.arena[mDeclID].kind, fn.generics.isEmpty, let body = fn.body {
                    runComptime(in: body, BodyContext(
                    file: fileID, ast: ast, module: moduleID, typeSubst: [:], selfType: selfTy, label: "\(e.name).\(fn.name)"))
                }
            }
        case .extension(let ext):
            // Run non-generic extension method comptime blocks
            if case .named(_, let gargs) = ast.arena[ext.targetType].kind, gargs.isEmpty {
                for m in ext.members {
                    if case .decl(let mDeclID) = m, case .function(let fn) = ast.arena[mDeclID].kind, fn.generics.isEmpty, let body = fn.body {
                        runComptime(in: body, BodyContext(
                    file: fileID, ast: ast, module: moduleID, typeSubst: [:], selfType: nil, label: fn.name))
                    }
                }
            }
        default:
            break
        }
    }

    /// The `where` of every concrete type the program writes or builds (§7.2).
    private func runRequirements(_ check: ProtocolComptimeCheck, of type: TypeID, at span: SourceSpan) {
        guard case .protocol(let proto) = program.symbols[check.protocolSym] else { return }
        for req in proto.comptimeRequirements {
            guard let ast = program.asts[req.fileID],
                  let modID = program.fileModules[req.fileID] else { continue }
            let label = "conformance of `\(program.types.format(type, symbols: program.symbols))` to `\(proto.name)`"
            runTopLevelComptimeBlock(
                req.block,
                fileID: req.fileID,
                ast: ast,
                moduleID: modID,
                typeSubst: [check.protocolSym: .type(type)],
                selfType: type,
                instantiationLabel: label,
                reportSpanOverride: span
            )
        }
    }

    private func checkTypePredicates() {
        for fileID in program.fileOrder {
            guard let ast = program.asts[fileID], let types = program.exprTypes[fileID] else { continue }
            for (expr, type) in types.sorted(by: { $0.key.rawValue < $1.key.rawValue }) {
                checkType(type, at: ast.arena[expr].span)
            }
        }
        for symbol in program.symbols.symbols {
            switch symbol {
            case .func(let f) where !f.isBuiltin:
                for type in f.params.map(\.type) + [f.returnType] { checkType(type, at: f.span) }
            case .struct(let s):
                for field in s.fields { checkType(field.type, at: field.span) }
            case .enum(let e):
                for one in e.cases { for payload in one.payloads { checkType(payload.type, at: one.span) } }
            default:
                break
            }
        }
    }

    private func typesWithin(_ span: SourceSpan, of file: FileID, ast: SourceFileAST) -> [TypeID] {
        (program.exprTypes[file] ?? [:]).sorted { $0.key.rawValue < $1.key.rawValue }.compactMap { expr, type in
            let at = ast.arena[expr].span
            return span.start <= at.start && at.end <= span.end ? type : nil
        }
    }

    /// The predicates of `type`, and of what it holds under its arguments.
    private func checkType(_ type: TypeID, at span: SourceSpan, depth: Int = 0) {
        // The bound stops a type that holds ever larger instantiations of itself.
        guard depth < 32, !checkedTypes.contains(type) else { return }
        switch program.types[type] {
        case .array(let element, let count):
            // A length worked out from `const` parameters is known only here.
            if count == .unevaluated("overflow") || (count.asInt ?? 0) < 0,
               !diagnostics.diagnostics.contains(where: { $0.primarySpan == span }) {
                diagnostics.error(.typeMismatch, "an array length here is negative or does not fit (§11)", at: span)
            }
            checkType(element, at: span, depth: depth + 1)
        case .optional(let inner): checkType(inner, at: span, depth: depth + 1)
        case .tuple(let elements): for element in elements { checkType(element, at: span, depth: depth + 1) }
        case .nominal(let symbol, let args):
            guard args.allSatisfy({ program.rules.isFixed($0) }) else { return }
            if let owner = protocolAround(span), args.contains(where: { program.rules.names($0, owner) }) { return }
            checkedTypes.insert(type)
            for case .type(let argument) in args { checkType(argument, at: span, depth: depth + 1) }
            let params: [GenericParamInfo], predicates: [ExprID], file: FileID, held: [TypeID]
            switch program.symbols[symbol] {
            case .struct(let s):
                (params, predicates, file, held) = (s.genericParams, s.wherePredicates, s.declFileID, s.fields.map(\.type))
            case .enum(let e):
                (params, predicates, file, held) = (e.genericParams, e.wherePredicates, e.declFileID, e.cases.flatMap { $0.payloads.map(\.type) })
            default:
                return
            }
            let subst = program.rules.buildSubstitution(params: params, args: args)
            checkPredicates(predicates, in: file, typeSubst: subst, at: span)
            // §7.3: each instantiation that conforms is a conformance.
            for check in program.protocolComptimeChecks where !program.rules.isFixed(.type(check.targetType)) {
                guard case .nominal(symbol, _) = program.types[check.targetType],
                      program.rules.conforms(type, to: check.protocolSym) else { continue }
                runRequirements(check, of: type, at: span)
            }
            for type in held { checkType(program.rules.substitute(type, with: subst), at: span, depth: depth + 1) }
        default:
            break
        }
    }

    /// `where` predicates, for one instantiation (§7.2).
    private func checkPredicates(_ predicates: [ExprID], in file: FileID, typeSubst: [SymbolID: TypeArg], at span: SourceSpan) {
        guard !predicates.isEmpty, let ast = program.asts[file], let moduleID = program.fileModules[file] else { return }
        for predicate in predicates {
            startSteps(in: file)
            let frame = EvalFrame(
                fileID: file, ast: ast, moduleID: moduleID, typeSubst: typeSubst, selfType: nil, instantiationLabel: nil)
            do {
                let holds = try evalExpr(predicate, frame: frame, expectedType: program.types.boolType)
                try checkDestroyed(holds, at: ast.arena[predicate].span)
                guard case .bool(false) = holds,
                      !diagnostics.diagnostics.contains(where: { $0.primarySpan == span }) else { continue }
                diagnostics.error(.typeMismatch, "these arguments do not satisfy the `where` clause\(instanceChecked.map { " in `\($0)`" } ?? "") (§7.2)", at: span)
            } catch EvalSignal.fail(let tag, let message, let inner) {
                diagnostics.error(tag, message, at: span, labels: [DiagnosticLabel(span: inner, message: "evaluated here")])
            } catch {
                // Unexpected control flow in a predicate
            }
        }
    }

    func runTopLevelComptimeBlock(
        _ block: Block,
        fileID: FileID,
        ast: SourceFileAST,
        moduleID: ModuleID,
        typeSubst: [SymbolID: TypeArg],
        selfType: TypeID?,
        instantiationLabel: String?,
        reportSpanOverride: SourceSpan? = nil,
        locals: [String: ComptimeValue] = [:],
        reading: FileID? = nil
    ) {
        startSteps(in: fileID)
        let frame = EvalFrame(
            fileID: fileID,
            reading: reading,
            ast: ast,
            moduleID: moduleID,
            typeSubst: typeSubst,
            selfType: selfType,
            instantiationLabel: instantiationLabel
        )
        for (name, value) in locals { frame.bind(name, value) }
        frame.isWalking = !locals.isEmpty
        do {
            let value = try evalBlock(block, frame: frame)
            try checkDestroyed(value, at: block.span)
        } catch EvalSignal.fail(let tag, let message, let span) {
            let primary = reportSpanOverride ?? span
            var labels: [DiagnosticLabel] = []
            if let override = reportSpanOverride, override != span {
                labels.append(DiagnosticLabel(span: span, message: "assertion failed here"))
            }
            labels.append(DiagnosticLabel(span: block.span, message: "evaluated here"))
            diagnostics.error(tag, message, at: primary, labels: labels)
        } catch {
            // Unexpected control flow at top level
        }
    }

    /// Which way the `if` or `match` after a `comptime` goes in one instantiation:
    /// 0 for `then`, 1 for `else`, or the arm. `nil` if it cannot be told.
    /// A condition that fails to evaluate is reported. `locals` are the constants
    /// of the code around it: the field that a walk is at (§10).
    public func evaluateChoice(
        of expr: ExprID, in fileID: FileID, typeSubst: [SymbolID: TypeArg], selfType: TypeID? = nil,
        locals: [String: ComptimeValue] = [:], reading: FileID? = nil
    ) -> Int? {
        withRoom { choice(of: expr, in: fileID, typeSubst: typeSubst, selfType: selfType, locals: locals, reading: reading) }
    }

    private func choice(
        of expr: ExprID, in fileID: FileID, typeSubst: [SymbolID: TypeArg], selfType: TypeID?, locals: [String: ComptimeValue],
        reading: FileID?
    ) -> Int? {
        guard let ast = program.asts[fileID], let module = program.fileModules[fileID] else { return nil }
        startSteps(in: fileID)
        let frame = EvalFrame(
            fileID: fileID, reading: reading, ast: ast, moduleID: module, typeSubst: typeSubst,
            selfType: selfType ?? enclosingSelf(at: ast.arena[expr].span, typeSubst: typeSubst))
        for (name, value) in locals { frame.bind(name, value) }
        frame.isWalking = !locals.isEmpty
        func reported(_ head: ExprID, _ expected: TypeID?) -> ComptimeValue? {
            do {
                let value = try evalExpr(head, frame: frame, expectedType: expected)
                // Only which branch is taken is kept, so nothing made here is.
                try checkDestroyed(.unit, at: ast.arena[head].span)
                return value
            } catch EvalSignal.fail(let tag, let message, let span) {
                diagnostics.error(tag, message, at: span)
            } catch {
                diagnostics.error(.comptimeAssert, "this `comptime` condition cannot be evaluated (§10)", at: ast.arena[head].span)
            }
            return nil
        }
        switch ast.arena[expr].kind {
        case .if(.expr(let condition), _, _):
            guard case .bool(let value)? = reported(condition, program.types.boolType) else { return nil }
            return value ? 0 : 1
        case .match(_, let scrutinee, let arms):
            guard let value = reported(scrutinee, nil) else { return nil }
            for (index, arm) in arms.enumerated() {
                if arm.guardExpr != nil { return nil }
                if arm.isDefault || (try? arm.patterns.contains(where: { try matchPattern($0, against: value, frame: frame, bindVariables: false) })) == true {
                    return index
                }
            }
            return nil
        default:
            return nil
        }
    }

    /// What `Self` is at `span`: the owner of the method written around it.
    func enclosingSelf(at span: SourceSpan, typeSubst: [SymbolID: TypeArg]) -> TypeID? {
        for (symbol, (file, declID)) in program.symbolDecls where file == span.fileID {
            guard case .func(let f) = program.symbols[symbol], let owner = f.ownerType,
                  let ast = program.asts[file], case .function(let decl) = ast.arena[declID].kind,
                  let body = decl.body, body.span.start <= span.start, span.end <= body.span.end else { continue }
            let params: [GenericParamInfo]
            switch program.symbols[owner] {
            case .struct(let s): params = s.genericParams
            case .enum(let e): params = e.genericParams
            case .protocol:
                // A default is written for the type that conforms.
                guard case .type(let adopting)? = typeSubst[owner] else { return nil }
                return adopting
            default:
                return PrimitiveKind(rawValue: program.symbols.name(of: owner)).map { program.types.primitive($0) }
            }
            let args = params.compactMap { typeSubst[$0.symbol] }
            guard args.count == params.count else { return nil }
            return program.types.intern(.nominal(owner, args))
        }
        return nil
    }

    /// What `Self` is in a field or an associated `const` at `span`: the type
    /// declared around it, if it takes no arguments.
    private func enclosingType(at span: SourceSpan) -> TypeID? {
        guard let ast = program.asts[span.fileID] else { return nil }
        for decl in ast.declarations {
            let around = ast.arena[decl].span
            guard around.start <= span.start, span.end <= around.end else { continue }
            switch ast.arena[decl].kind {
            case .struct(let s) where s.generics.isEmpty: break
            case .enum(let e) where e.generics.isEmpty: break
            default: return nil
            }
            return program.declSymbols[span.fileID]?[decl].map { program.types.intern(.nominal($0, [])) }
        }
        return nil
    }

    /// The value of an integer expression written in a file, such as an array length.
    public func evaluateInteger(_ expr: ExprID, in fileID: FileID) -> Int64? {
        withRoom { integer(expr, in: fileID) }
    }

    private func integer(_ expr: ExprID, in fileID: FileID) -> Int64? {
        guard let ast = program.asts[fileID], let module = program.fileModules[fileID] else { return nil }
        startSteps(in: fileID)
        let frame = EvalFrame(
            fileID: fileID, ast: ast, moduleID: module, selfType: enclosingType(at: ast.arena[expr].span))
        guard case .int(let value)? = try? evalExpr(expr, frame: frame, expectedType: nil) else { return nil }
        do {
            try checkDestroyed(.int(value), at: ast.arena[expr].span)
        } catch {
            destroyedAt.insert(ast.arena[expr].span)
            return nil
        }
        guard value.hi == (value.isNegative ? UInt64.max : 0) else { return nil }
        return Int64(bitPattern: value.lo)
    }

    /// What a `static`'s initializer writes into it (§4.3).
    public func evaluateValue(
        _ expr: ExprID, in fileID: FileID, expected: TypeID, typeSubst: [SymbolID: TypeArg] = [:],
        locals: [String: ComptimeValue] = [:], reading: FileID? = nil
    ) -> ComptimeValue? {
        withRoom { value(of: expr, in: fileID, expected: expected, typeSubst: typeSubst, locals: locals, reading: reading) }
    }

    private func value(
        of expr: ExprID, in fileID: FileID, expected: TypeID, typeSubst: [SymbolID: TypeArg], locals: [String: ComptimeValue],
        reading: FileID?
    ) -> ComptimeValue? {
        guard let ast = program.asts[fileID], let module = program.fileModules[fileID] else { return nil }
        startSteps(in: fileID)
        let frame = EvalFrame(
            fileID: fileID, reading: reading, ast: ast, moduleID: module, typeSubst: typeSubst,
            selfType: enclosingSelf(at: ast.arena[expr].span, typeSubst: typeSubst))
        for (name, value) in locals { frame.bind(name, value) }
        frame.isWalking = !locals.isEmpty
        do {
            let value = try evalExpr(expr, frame: frame, expectedType: expected)
            try checkDestroyed(value, at: ast.arena[expr].span)
            return value
        } catch EvalSignal.fail(let tag, let message, let span) {
            diagnostics.error(tag, message, at: span)
            return nil
        } catch EvalSignal.thrown(_, let span) {
            diagnostics.error(.comptimeAssert, "an error is thrown here and nothing catches it", at: span)
            return nil
        } catch {
            return nil
        }
    }

    /// Evaluates and memoizes a `const` declaration.
    public func evaluateConst(symID: SymbolID) -> ComptimeValue? {
        if let cached = constCache[symID] { return cached }
        return withRoom { constant(symID) }
    }

    private func constant(_ symID: SymbolID) -> ComptimeValue? {
        if let cached = constCache[symID] { return cached }
        guard case .const(let cSym) = program.symbols[symID] else { return nil }
        if constEvaluating.contains(symID) {
            diagnostics.error(.comptimeAssert, "cyclic `const` evaluation involving `\(cSym.name)`", at: cSym.span)
            return nil
        }
        guard let (fileID, declID) = program.symbolDecls[symID],
              let ast = program.asts[fileID],
              case .const(let cDecl) = ast.arena[declID].kind else {
            // Fallback to simple ConstArgValue if no AST decl (e.g., built-in `cfg`).
            if cSym.name == "cfg" {
                constCache[symID] = .cfgValue
                return .cfgValue
            }
            if let simple = cSym.value {
                let v = constArgToValue(simple, expectedType: cSym.type)
                constCache[symID] = v
                return v
            }
            return nil
        }

        constEvaluating.insert(symID)
        defer { constEvaluating.remove(symID) }

        let savedSteps = steps, savedBudget = budget, savedMade = deinitMade
        startSteps(in: cSym.declFileID)
        let frame = EvalFrame(
            fileID: fileID, ast: ast, moduleID: cSym.declModuleID, selfType: enclosingType(at: cSym.span))
        defer { steps = savedSteps; budget = savedBudget; deinitMade = savedMade }
        do {
            let val = held(try evalExpr(cDecl.value, frame: frame, expectedType: cSym.type), as: cSym.type)
            try checkDestroyed(val, at: cSym.span)
            constCache[symID] = val
            return val
        } catch EvalSignal.fail(let tag, let msg, let span) {
            diagnostics.error(tag, msg, at: span, labels: [DiagnosticLabel(span: cSym.span, message: "evaluated here")])
            return nil
        } catch {
            return nil
        }
    }

    /// A value as `type` holds it: a `T` given where a `T?` is wanted is held
    /// by one, whether or not the conversion was written down. One that was
    /// written down may name the type of a literal, which is set right here.
    private func held(_ value: ComptimeValue, as type: TypeID) -> ComptimeValue {
        guard case .optional(let inner) = program.types[type] else { return value }
        if case .optional(_, let box) = value {
            return .optional(innerType: inner, value: box.map { Box(held($0.value, as: inner)) })
        }
        return .optional(innerType: inner, value: Box(held(value, as: inner)))
    }

    // MARK: - Values with a `deinit`

    private func deinitCount(_ value: ComptimeValue) -> Int {
        func sum(_ values: [ComptimeValue]) -> Int { values.reduce(0) { $0 + deinitCount($1) } }
        switch value {
        case .struct(let type, let fields): return (hasDeinit(type) ? 1 : 0) + sum(Array(fields.values))
        case .enum(let type, _, let payloads): return (hasDeinit(type) ? 1 : 0) + sum(payloads)
        case .array(_, let elements): return sum(elements)
        case .tuple(let elements): return sum(elements)
        case .optional(_, let held): return held.map { deinitCount($0.value) } ?? 0
        default: return 0
        }
    }

    private func hasDeinit(_ type: TypeID) -> Bool {
        guard let (symbol, _) = nominal(type) else { return false }
        switch program.symbols[symbol] {
        case .struct(let s): return s.hasDeinit
        case .enum(let e): return e.hasDeinit
        default: return false
        }
    }

    private func made(_ value: ComptimeValue, of type: TypeID) -> ComptimeValue {
        if hasDeinit(type) { deinitMade += 1 }
        return value
    }

    /// The compiler runs no `deinit`, so each value with one that was made must
    /// be in what the evaluation gives.
    private func checkDestroyed(_ result: ComptimeValue, at span: SourceSpan) throws {
        guard deinitMade > deinitCount(result) else { return }
        throw EvalSignal.fail(
            tag: .comptimeAssert, message: "a value with a `deinit` would be destroyed at compile time, where none runs (§10)",
            span: span)
    }

    /// The kind of a callee, `a?.f` being `a.f` once `a` is known to be held.
    func calleeKind(_ expr: ExprID, _ frame: EvalFrame) -> ExprKind {
        let kind = frame.ast.arena[expr].kind
        if case .optionalMember(let base, let name) = kind, frame.chained[base] != nil { return .member(base: base, name: name) }
        return kind
    }

    private func isResult(_ type: TypeID) -> Bool {
        if case .nominal(program.symbols.resultSym, _) = program.types[type] { return true }
        return false
    }

    /// Whether a callee is a function written with `throws`.
    private func throwsErrors(_ callee: ExprID, _ frame: EvalFrame) -> Bool {
        guard let symbol = program.calleeFuncSymbols[frame.reading]?[callee],
              case .func(let f) = program.symbols[symbol] else { return false }
        return f.throwsType != nil
    }

    func staticType(of expr: ExprID, frame: EvalFrame) -> TypeID? {
        if let held = frame.chained[expr] { return held.type }
        return program.exprTypes[frame.reading]?[expr].map { substitute($0, frame: frame) }
    }

    func unsupported(_ what: String, at span: SourceSpan) -> EvalSignal {
        .fail(tag: .comptimeAssert, message: "\(what) cannot be evaluated at compile time (§10)", span: span)
    }

    // MARK: - Step Budget

    private func tick(at span: SourceSpan, frame: EvalFrame) throws {
        steps += 1
        if steps > budget {
            let ctx = frame.instantiationLabel.map { " in `\($0)`" } ?? ""
            throw EvalSignal.fail(
                tag: .comptimeAssert,
                message: "comptime evaluation\(ctx) exceeded step budget of \(budget) steps (§10)",
                span: span
            )
        }
    }

    // MARK: - Block & Statement Evaluation

    private func evalBlock(_ block: Block, frame: EvalFrame) throws -> ComptimeValue {
        let entry = frame.locals.count
        frame.pushScope()
        defer { frame.locals.removeSubrange(entry...) }
        var last: ComptimeValue = .unit
        // Each `defer` sees what was bound before it.
        var deferred: [(block: Block, depth: Int)] = []
        func runDeferred() throws {
            while let next = deferred.popLast() {
                let saved = frame.locals
                frame.locals = Array(saved.prefix(next.depth))
                defer { frame.locals = saved }
                _ = try evalBlock(next.block, frame: frame)
            }
        }
        do {
            for stmtID in block.statements {
                if case .defer(let body) = frame.ast.arena[stmtID].kind {
                    deferred.append((body, frame.locals.count))
                    frame.pushScope()
                    last = .unit
                    continue
                }
                last = try evalStmt(stmtID, frame: frame)
            }
        } catch let signal as EvalSignal {
            if case .fail = signal { throw signal }
            try runDeferred()
            throw signal
        }
        try runDeferred()
        return last
    }

    private func evalStmt(_ stmtID: StmtID, frame: EvalFrame) throws -> ComptimeValue {
        let node = frame.ast.arena[stmtID]
        try tick(at: node.span, frame: frame)

        switch node.kind {
        case .binding(_, let pat, _, let valueExpr):
            let expTy = staticType(of: valueExpr, frame: frame)
            let val = try evalExpr(valueExpr, frame: frame, expectedType: expTy)
            guard try matchPattern(pat, against: val, frame: frame, bindVariables: true, type: expTy) else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "irrefutable binding pattern failed at compile time", span: node.span)
            }
            return .unit

        case .expr(let exprID):
            return try evalExpr(exprID, frame: frame, expectedType: nil)

        case .discard(let exprID):
            _ = try evalExpr(exprID, frame: frame, expectedType: nil)
            return .unit

        case .return(let exprID):
            let v: ComptimeValue
            if let exprID {
                let expTy = program.exprTypes[frame.reading]?[exprID].map { substitute($0, frame: frame) }
                v = try evalExpr(exprID, frame: frame, expectedType: expTy)
            } else {
                v = .unit
            }
            throw EvalSignal.returnValue(v)

        case .break(let label):
            throw EvalSignal.breakLoop(label: label)

        case .continue(let label):
            throw EvalSignal.continueLoop(label: label)

        case .while(let label, let cond, let body):
            switch cond {
            case .expr(let condExpr):
                while true {
                    try tick(at: node.span, frame: frame)
                    let condVal = try evalExpr(condExpr, frame: frame, expectedType: program.types.boolType)
                    guard case .bool(let b) = condVal else {
                        throw EvalSignal.fail(tag: .comptimeAssert, message: "`while` condition did not evaluate to `Bool`", span: frame.ast.arena[condExpr].span)
                    }
                    if !b { break }
                    do {
                        _ = try evalBlock(body, frame: frame)
                    } catch EvalSignal.breakLoop(let bLabel) {
                        if bLabel == nil || bLabel == label { break }
                        throw EvalSignal.breakLoop(label: bLabel)
                    } catch EvalSignal.continueLoop(let cLabel) {
                        if cLabel == nil || cLabel == label { continue }
                        throw EvalSignal.continueLoop(label: cLabel)
                    }
                }
            case .let(let pat, _, let scrutExpr):
                while true {
                    try tick(at: node.span, frame: frame)
                    let entry = frame.locals.count
                    defer { frame.locals.removeSubrange(entry...) }
                    frame.pushScope()
                    if !(try matchCondition(pat, scrutExpr, frame: frame)) { break }
                    do {
                        _ = try evalBlock(body, frame: frame)
                    } catch EvalSignal.breakLoop(let bLabel) {
                        if bLabel == nil || bLabel == label { break }
                        throw EvalSignal.breakLoop(label: bLabel)
                    } catch EvalSignal.continueLoop(let cLabel) {
                        if cLabel == nil || cLabel == label { continue }
                        throw EvalSignal.continueLoop(label: cLabel)
                    }
                }
            }
            return .unit

        case .for(let label, let pat, _, let iterExpr, let body):
            /// One turn of the loop: whether to go on.
            func turn(_ bind: () throws -> Bool, after: () throws -> Void) throws -> Bool {
                try tick(at: node.span, frame: frame)
                let entry = frame.locals.count
                defer { frame.locals.removeSubrange(entry...) }
                frame.pushScope()
                guard try bind() else { throw unsupported("this `for` pattern", at: node.span) }
                do {
                    _ = try evalBlock(body, frame: frame)
                } catch EvalSignal.breakLoop(let bLabel) {
                    try after()
                    if bLabel == nil || bLabel == label { return false }
                    throw EvalSignal.breakLoop(label: bLabel)
                } catch EvalSignal.continueLoop(let cLabel) {
                    try after()
                    if cLabel == nil || cLabel == label { return true }
                    throw EvalSignal.continueLoop(label: cLabel)
                } catch let signal as EvalSignal {
                    try after()
                    throw signal
                }
                try after()
                return true
            }

            let iterType = staticType(of: iterExpr, frame: frame)
            var elementType: TypeID?
            if let iterType, case .array(let element, _) = program.types[iterType] { elementType = element }

            // `for inout x`: `x` stands for each element in turn.
            if case .inoutBinding(let inner) = frame.ast.arena[pat].kind {
                let name: String
                switch frame.ast.arena[inner].kind {
                case .ident(let n), .letBinding(let n): name = n
                default: throw unsupported("this `for inout` pattern", at: node.span)
                }
                guard let place = try resolvePlace(iterExpr, frame: frame),
                      case .array(_, let initial) = try load(place, at: node.span) else {
                    throw unsupported("this `for inout`", at: node.span)
                }
                for index in initial.indices {
                    var element = place
                    element.path.append(.index(index))
                    let goOn = try turn({
                        frame.alias(name, element)
                        return true
                    }, after: {})
                    if !goOn { break }
                }
                return .unit
            }

            let iterVal = try evalExpr(iterExpr, frame: frame, expectedType: nil)
            switch iterVal {
            case .array(_, let elements):
                // The body of a walk is checked once for each field (§10).
                let outer = frame.reading, wasWalking = frame.isWalking
                defer { (frame.reading, frame.isWalking) = (outer, wasWalking) }
                let isWalk = !wasWalking && isFieldsOfSelf(iterExpr, of: frame.ast)
                if isWalk { frame.isWalking = true }
                for element in elements {
                    if isWalk, case .fieldValue(let owner, let field) = element {
                        frame.reading = copy(for: field, of: owner, at: body.span) ?? outer
                    }
                    if !(try turn({
                        try matchPattern(pat, against: element, frame: frame, bindVariables: true, type: elementType)
                    }, after: {})) { break }
                }
            case .range(let start, let end, let inclusive):
                var cur = start
                let one = TargetInt(signed: 1, kind: start.kind, pointerBits: layout.target.pointerBits)
                while inclusive ? (cur.compare(to: end) <= 0) : (cur.compare(to: end) < 0) {
                    if !(try turn({
                        try matchPattern(pat, against: .int(cur), frame: frame, bindVariables: true)
                    }, after: {})) { break }
                    guard let next = cur.adding(one, wrapping: false, pointerBits: layout.target.pointerBits) else { break }
                    cur = next
                }
            default:
                throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot iterate over value in `comptime` `for` loop", span: frame.ast.arena[iterExpr].span)
            }
            return .unit

        case .assign(let lhsExpr, let op, let rhsExpr):
            try assign(lhsExpr, op: op, rhsExpr, frame: frame, span: node.span)
            return .unit

        case .with, .asm, .defer, .declare:
            throw EvalSignal.fail(tag: .comptimeAssert, message: "statement is not permitted in `comptime` evaluation (§10)", span: node.span)
        }
    }

    // MARK: - Places

    /// The place an expression names, its indices evaluated once. `nil` where
    /// it names none.
    private func resolvePlace(_ expr: ExprID, frame: EvalFrame) throws -> Place? {
        // Worked out once, before the call: its indices are not evaluated again.
        if let held = frame.chained[expr] {
            var place = held.place
            place?.path.append(.unwrap)
            return place
        }
        let node = frame.ast.arena[expr]
        switch node.kind {
        case .ident(let name):
            return frame.scope(of: name).map { $0.aliases[name] ?? Place(scope: $0, name: name) }
        case .selfLower:
            return frame.scope(of: "self").map { $0.aliases["self"] ?? Place(scope: $0, name: "self") }
        case .member(let base, let name):
            guard var place = try resolvePlace(base, frame: frame) else { return nil }
            place.path.append(.field(name))
            return place
        case .forceUnwrap(let base):
            guard var place = try resolvePlace(base, frame: frame) else { return nil }
            place.path.append(.unwrap)
            return place
        case .bracketApply(let base, let args):
            guard args.count == 1, case .arg(let index) = args[0].kind,
                  var place = try resolvePlace(base, frame: frame) else { return nil }
            switch try evalExpr(index.expr, frame: frame, expectedType: nil) {
            case .int(let value):
                guard let i = value.asInt else { throw unsupported("this index", at: node.span) }
                place.path.append(.index(i))
            case .fieldValue(_, let field):
                place.path.append(.field(field.name))
            default:
                return nil
            }
            return place
        default:
            return nil
        }
    }

    /// The part of `value` one step away.
    private func part(_ value: ComptimeValue, _ step: Place.Step, at span: SourceSpan) throws -> ComptimeValue {
        switch (step, value) {
        case (.field(let name), .struct(_, let fields)):
            if let found = fields[name] { return found }
        case (.field(let name), .tuple(let elements)):
            if let i = Int(name), elements.indices.contains(i) { return elements[i] }
        case (.index(let i), .array(_, let elements)):
            guard elements.indices.contains(i) else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "comptime array index \(i) out of bounds for length \(elements.count)", span: span)
            }
            return elements[i]
        case (.unwrap, .optional(_, let held)):
            guard let held else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "force-unwrap (`!`) of `nil` in `comptime`", span: span)
            }
            return held.value
        case (.unwrap, _):
            return value
        case (.payload(let i), .enum(_, _, let payloads)):
            if payloads.indices.contains(i) { return payloads[i] }
        default:
            break
        }
        throw unsupported("this place", at: span)
    }

    private func replacing(
        _ value: ComptimeValue, _ path: ArraySlice<Place.Step>, with new: ComptimeValue, at span: SourceSpan
    ) throws -> ComptimeValue {
        guard let step = path.first else { return new }
        // A union holds the field written last, whatever it held before.
        if case .field(let name) = step, path.count == 1, case .struct(let type, var fields) = value,
           let (symbol, _) = nominal(type), case .struct(let s) = program.symbols[symbol] {
            if let field = s.fields.first(where: { $0.name == name }) { try checkBits(new, field, at: span) }
            if s.isUnion { return .struct(typeID: type, fields: [name: new]) }
            fields[name] = new
            return .struct(typeID: type, fields: fields)
        }
        let inner = try replacing(try part(value, step, at: span), path.dropFirst(), with: new, at: span)
        switch (step, value) {
        case (.field(let name), .struct(let type, var fields)):
            fields[name] = inner
            return .struct(typeID: type, fields: fields)
        case (.field(let name), .tuple(var elements)):
            elements[Int(name)!] = inner
            return .tuple(elements)
        case (.index(let i), .array(let type, var elements)):
            elements[i] = inner
            return .array(elementType: type, elements: elements)
        case (.unwrap, .optional(let type, _)):
            return .optional(innerType: type, value: Box(inner))
        case (.unwrap, _):
            return inner
        case (.payload(let i), .enum(let type, let name, var payloads)):
            payloads[i] = inner
            return .enum(typeID: type, caseName: name, payloads: payloads)
        default:
            throw unsupported("this place", at: span)
        }
    }

    /// What `name` holds, read through to its place if it is bound `inout`.
    private func lookup(_ name: String, _ frame: EvalFrame) -> ComptimeValue? {
        guard let scope = frame.scope(of: name) else { return nil }
        if let place = scope.aliases[name] { return try? load(place, at: SourceSpan(fileID: frame.fileID, start: 0, end: 0)) }
        return scope.values[name]
    }

    private func bindsInout(_ pattern: PatternID, _ frame: EvalFrame) -> Bool {
        switch frame.ast.arena[pattern].kind {
        case .inoutBinding: return true
        case .enumCase(_, let parts), .tuple(let parts): return parts.contains { bindsInout($0, frame) }
        case .structPattern(_, let fields, _): return fields.contains { bindsInout($0.pattern, frame) }
        case .optionalSome(let inner): return bindsInout(inner, frame)
        default: return false
        }
    }

    private func load(_ place: Place, at span: SourceSpan) throws -> ComptimeValue {
        guard var value = place.scope.values[place.name] else { throw unsupported("this place", at: span) }
        for step in place.path { value = try part(value, step, at: span) }
        return value
    }

    private func store(_ place: Place, _ value: ComptimeValue, at span: SourceSpan) throws {
        guard let root = place.scope.values[place.name] else { throw unsupported("this place", at: span) }
        place.scope.values[place.name] = try replacing(root, place.path[...], with: value, at: span)
    }

    /// An integer stored in a `@bits(N)` field must fit (§9.1).
    private func checkBits(_ value: ComptimeValue, _ field: FieldInfo, at span: SourceSpan) throws {
        guard let width = field.bits, case .int(let n) = value, width < n.bitWidth else { return }
        let pointerBits = layout.target.pointerBits
        let shift = TargetInt(signed: Int64(n.bitWidth - width), kind: .int, pointerBits: pointerBits)
        if n.shiftedLeft(by: shift, pointerBits: pointerBits)?.shiftedRight(by: shift, pointerBits: pointerBits) == n { return }
        throw EvalSignal.fail(tag: .comptimeAssert, message: "`\(n)` does not fit in `@bits(\(width))` field `\(field.name)`", span: span)
    }

    private func assign(_ lhs: ExprID, op: AssignOp, _ rhs: ExprID, frame: EvalFrame, span: SourceSpan) throws {
        let type = staticType(of: lhs, frame: frame)
        guard let place = try resolvePlace(lhs, frame: frame) else {
            throw EvalSignal.fail(tag: .comptimeAssert, message: "unsupported assignment target in `comptime`", span: span)
        }
        let binary: BinaryOp
        switch op {
        case .assign:
            let value = try evalExpr(rhs, frame: frame, expectedType: type)
            // What the place held is destroyed.
            if place.path.isEmpty, let old = place.scope.values[place.name], deinitCount(old) > 0 {
                throw unsupported("replacing a value with a `deinit`", at: span)
            }
            try store(place, value, at: span)
            return
        case .addAssign: binary = .add
        case .subAssign: binary = .sub
        case .mulAssign: binary = .mul
        case .divAssign: binary = .div
        case .remAssign: binary = .rem
        case .bitAndAssign: binary = .bitAnd
        case .bitOrAssign: binary = .bitOr
        case .bitXorAssign: binary = .bitXor
        case .shlAssign: binary = .shl
        case .shrAssign: binary = .shr
        case .wrapAddAssign: binary = .wrapAdd
        case .wrapSubAssign: binary = .wrapSub
        case .wrapMulAssign: binary = .wrapMul
        }
        let current = try load(place, at: span)
        let shifts = binary == .shl || binary == .shr
        let value = try evalExpr(rhs, frame: frame, expectedType: shifts ? nil : type)
        try store(place, try evalBinaryOp(binary, current, value, frame: frame, span: span), at: span)
    }

    // MARK: - Expression Evaluation

    /// A present Optional is the value it holds, except in an Optional of an
    /// Optional, where it is boxed so that it differs from `nil` (§9). The boxes
    /// are made where the checker recorded a `T` being made a `T?`.
    func evalExpr(_ exprID: ExprID, frame: EvalFrame, expectedType: TypeID?) throws -> ComptimeValue {
        let wraps = program.lowering.conversions[frame.reading]?[exprID]?.steps.filter { $0 == .wrapOptional }.count ?? 0
        guard wraps > 0, var type = staticType(of: exprID, frame: frame) else {
            return try evalUnwrapped(exprID, frame: frame, expectedType: expectedType)
        }
        var value = try evalUnwrapped(exprID, frame: frame, expectedType: type)
        for _ in 0..<wraps {
            // A wrap recorded on an expression and on one inside it makes one box.
            if case .optional = program.types[type] {
                if case .optional(type, .some) = value {} else { value = .optional(innerType: type, value: Box(value)) }
            }
            type = program.types.optional(type)
        }
        return value
    }

    private func evalUnwrapped(_ exprID: ExprID, frame: EvalFrame, expectedType: TypeID?) throws -> ComptimeValue {
        if let held = frame.chained[exprID] { return held.value }
        let node = frame.ast.arena[exprID]
        try tick(at: node.span, frame: frame)

        let exprTy = staticType(of: exprID, frame: frame)
        // A parameter's type that says less than the checker found is not the one wanted.
        let wanted = expectedType.flatMap { program.rules.isFixed(.type($0)) ? $0 : nil }
        var targetTy = wanted ?? exprTy ?? expectedType

        switch node.kind {
        case .unitLiteral:
            return .unit

        case .boolLiteral(let b):
            return .bool(b)

        case .nilLiteral:
            let inner: TypeID
            if let t = targetTy, case .optional(let i) = program.types[t] { inner = i } else { inner = program.types.errorType }
            return .optional(innerType: inner, value: nil)

        case .intLiteral(let text):
            // A literal of a float type is a float (§4.1).
            if let float = floatKind(targetTy) { return try parseFloat(text, float, negated: false, span: node.span) }
            let kind = resolveIntKind(from: targetTy)
            return try parseTargetInt(text, kind: kind, span: node.span)

        case .floatLiteral(let text):
            if let t = targetTy, case .optional(let inner) = program.types[t] { targetTy = inner }
            let cleaned = text.replacingOccurrences(of: "_", with: "")
            let isF32: Bool
            if let t = targetTy, case .primitive(.float32) = program.types[t] { isF32 = true } else { isF32 = false }
            if isF32 {
                guard let f = Float(cleaned) else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "invalid Float32 literal `\(text)`", span: node.span)
                }
                return .float32(f.bitPattern)
            } else {
                guard let d = Double(cleaned) else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "invalid Float64 literal `\(text)`", span: node.span)
                }
                return .float64(d.bitPattern)
            }

        case .stringLiteral(let raw):
            return .string(decodeStringLiteral(raw))

        case .byteStringLiteral(let raw):
            let bytes = decodeBytes(raw).map { ComptimeValue.int(TargetInt(unsigned: UInt64($0), kind: .uint8, pointerBits: layout.target.pointerBits)) }
            return .array(elementType: program.types.uint8Type, elements: bytes)

        case .byteCharLiteral(let raw):
            let byte = decodeBytes(raw).first ?? 0
            return .int(TargetInt(unsigned: UInt64(byte), kind: .uint8, pointerBits: layout.target.pointerBits))

        case .selfLower:
            if let v = lookup("self", frame) { return v }
            throw EvalSignal.fail(tag: .comptimeAssert, message: "`self` is not available in this `comptime` context", span: node.span)

        case .selfUpper:
            if let st = frame.selfType { return .typeValue(st) }
            throw EvalSignal.fail(tag: .comptimeAssert, message: "`Self` is not available in this `comptime` context", span: node.span)

        case .implicitMember(let caseName):
            let ty = targetTy ?? program.types.errorType
            return made(.enum(typeID: ty, caseName: caseName, payloads: []), of: ty)

        case .ident(let name):
            if case .constParameter(let symbol)? = program.lowering.names[frame.reading]?[exprID], frame.typeSubst[symbol] == nil {
                throw unsupported("`\(name)`, which is not known here,", at: node.span)
            }
            return try evalIdent(name, frame: frame, expectedType: targetTy, span: node.span)

        case .copy(let inner):
            return try evalExpr(inner, frame: frame, expectedType: targetTy)

        case .unary(let op, let operand):
            // Special case: negated int literal like `-128` for Int8!
            if op == .negate, case .intLiteral(let text) = frame.ast.arena[operand].kind {
                if let float = floatKind(targetTy) { return try parseFloat(text, float, negated: true, span: node.span) }
                let kind = resolveIntKind(from: targetTy)
                return try parseTargetInt("-" + text, kind: kind, span: node.span)
            }
            let val = try evalExpr(operand, frame: frame, expectedType: targetTy)
            switch op {
            case .negate:
                switch val {
                case .int(let ti):
                    guard let neg = ti.negated(pointerBits: layout.target.pointerBits) else {
                        throw EvalSignal.fail(tag: .comptimeAssert, message: "integer overflow in unary `-`", span: node.span)
                    }
                    return .int(neg)
                case .float32(let bits):
                    return .float32(bits ^ (1 << 31))
                case .float64(let bits):
                    return .float64(bits ^ (1 << 63))
                default:
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot negate non-numeric value in `comptime`", span: node.span)
                }
            case .logicalNot:
                guard case .bool(let b) = val else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "`!` requires `Bool`", span: node.span)
                }
                return .bool(!b)
            case .bitNot:
                guard case .int(let ti) = val else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "`~` requires an integer", span: node.span)
                }
                return .int(TargetInt(lo: ~ti.lo, hi: ~ti.hi, kind: ti.kind, pointerBits: layout.target.pointerBits))
            }

        case .binary(let op, let lhsExpr, let rhsExpr):
            // Short-circuiting operators
            if op == .logicalAnd {
                let lv = try evalExpr(lhsExpr, frame: frame, expectedType: program.types.boolType)
                guard case .bool(let lb) = lv else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "`&&` requires `Bool`", span: node.span)
                }
                if !lb { return .bool(false) }
                return try evalExpr(rhsExpr, frame: frame, expectedType: program.types.boolType)
            }
            if op == .logicalOr {
                let lv = try evalExpr(lhsExpr, frame: frame, expectedType: program.types.boolType)
                guard case .bool(let lb) = lv else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "`||` requires `Bool`", span: node.span)
                }
                if lb { return .bool(true) }
                return try evalExpr(rhsExpr, frame: frame, expectedType: program.types.boolType)
            }
            if op == .nilCoalesce {
                let lv = try evalExpr(lhsExpr, frame: frame, expectedType: nil)
                if case .optional(_, let inner) = lv {
                    if let someVal = inner { return someVal.value }
                    return try evalExpr(rhsExpr, frame: frame, expectedType: targetTy)
                }
                return lv
            }

            let lhsTy = program.exprTypes[frame.reading]?[lhsExpr].map { substitute($0, frame: frame) }
            let rhsTy = program.exprTypes[frame.reading]?[rhsExpr].map { substitute($0, frame: frame) }
            let isCmp = (op == .eq || op == .neq || op == .lt || op == .lte || op == .gt || op == .gte)
            let unifiedOpTy: TypeID? = isCmp ? (lhsTy ?? rhsTy) : (targetTy ?? lhsTy ?? rhsTy)

            let lv = try evalExpr(lhsExpr, frame: frame, expectedType: unifiedOpTy)
            let rv = try evalExpr(rhsExpr, frame: frame, expectedType: (op == .shl || op == .shr) ? rhsTy : inferRhsType(lhsVal: lv, fallback: unifiedOpTy))
            return try evalBinaryOp(op, lv, rv, frame: frame, span: node.span)

        case .arrayLiteral(let elemExprs):
            let elemExpected: TypeID?
            if let t = targetTy, case .array(let e, _) = program.types[t] { elemExpected = e } else { elemExpected = nil }
            var elems: [ComptimeValue] = []
            elems.reserveCapacity(elemExprs.count)
            for e in elemExprs {
                elems.append(try evalExpr(e, frame: frame, expectedType: elemExpected))
            }
            let finalElemTy = elemExpected ?? (elemExprs.first.flatMap { program.exprTypes[frame.reading]?[$0] }.map { substitute($0, frame: frame) }) ?? program.types.errorType
            return .array(elementType: finalElemTy, elements: elems)

        case .arrayRepeat(let valExpr, let countExpr):
            let elemExpected: TypeID?
            if let t = targetTy, case .array(let e, _) = program.types[t] { elemExpected = e } else { elemExpected = nil }
            let before = frame.locals.map(\.values)
            let madeBefore = deinitMade
            let v = try evalExpr(valExpr, frame: frame, expectedType: elemExpected)
            // A value that is not copied is evaluated anew for each element (§11),
            // which is the same as once where evaluating it changes nothing.
            guard before == frame.locals.map(\.values) else {
                throw unsupported("a repeat value that changes what is around it", at: node.span)
            }
            let perValue = deinitMade - madeBefore
            let cVal = try evalExpr(countExpr, frame: frame, expectedType: program.types.intType)
            guard case .int(let ti) = cVal, let n = ti.asInt, n >= 0 else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "array repeat count must be a non-negative integer", span: node.span)
            }
            // Every element is held while the evaluation runs, so how many
            // there may be is bounded before any room is asked for.
            func elements(_ value: ComptimeValue) -> Int {
                func total(_ parts: [ComptimeValue]) -> Int {
                    parts.reduce(0) { min($0 + elements($1), Self.maxElements + 1) }
                }
                switch value {
                case .array(_, let held):
                    let (all, over) = held.count.multipliedReportingOverflow(by: held.first.map(elements) ?? 1)
                    return over ? Self.maxElements + 1 : max(all, 1)
                case .struct(_, let fields): return max(total(Array(fields.values)), 1)
                case .tuple(let parts): return max(total(parts), 1)
                default: return 1
                }
            }
            let (total, overflow) = n.multipliedReportingOverflow(by: elements(v))
            guard !overflow, total <= Self.maxElements else {
                throw EvalSignal.fail(
                    tag: .comptimeAssert,
                    message: "an array of more than \(Self.maxElements) elements cannot be evaluated at compile time (§10)",
                    span: node.span)
            }
            let finalElemTy = elemExpected ?? program.types.errorType
            deinitMade += perValue * max(n - 1, 0)
            return .array(elementType: finalElemTy, elements: Array(repeating: v, count: n))

        case .tuple(let exprs):
            var vals: [ComptimeValue] = []
            vals.reserveCapacity(exprs.count)
            for e in exprs {
                vals.append(try evalExpr(e, frame: frame, expectedType: nil))
            }
            return .tuple(vals)

        case .typeOf(let tyExpr):
            return .typeValue(resolveTypeExpr(tyExpr, frame: frame))

        case .closure(_, let params, let body):
            return makeClosure(exprID, params: params, body: body, frame: frame)

        case .member(let baseExpr, let name):
            return try evalMemberAccess(baseExpr: baseExpr, name: name, frame: frame, span: node.span)

        case .optionalMember(let baseExpr, let name):
            var base = try evalExpr(baseExpr, frame: frame, expectedType: nil)
            var held: TypeID? = nil
            if let made = exprTy, case .optional(let inner) = program.types[made] { held = inner }
            if case .optional(_, let value) = base {
                guard let value else { return held.map { .optional(innerType: $0, value: nil) } ?? base }
                base = value.value
            }
            if case .struct(let owner, let fields) = base, let found = fields[name] {
                // As a `T?` field of a generic type gives where `T` is an Optional.
                if let held, case .optional = program.types[held],
                   layout.layout(of: owner)?.fields.first(where: { $0.name == name })?.type == held {
                    return .optional(innerType: held, value: Box(found))
                }
                return found
            }
            throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot evaluate optional chaining `?.` in `comptime`", span: node.span)

        case .bracketApply(let baseExpr, let args):
            return try evalIndexOrInstantiate(baseExpr: baseExpr, args: args, frame: frame, span: node.span)

        case .call(let calleeExpr, let args):
            // A `throws(E)` function called without `try` gives a `Result` (§9); one
            // that is written to return a `Result` makes it itself.
            if let type = exprTy, isResult(type), throwsErrors(calleeExpr, frame) {
                do {
                    let value = try evalCall(calleeExpr: calleeExpr, args: args, frame: frame, expectedType: nil, span: node.span)
                    return .enum(typeID: type, caseName: "ok", payloads: [value])
                } catch EvalSignal.thrown(let error, _) {
                    return .enum(typeID: type, caseName: "err", payloads: [error])
                }
            }
            // Through `?.` it is that `Result`, or `nil` where nothing was called.
            if let t = exprTy, case .optional(let inner) = program.types[t], isResult(inner),
               throwsErrors(calleeExpr, frame) {
                do {
                    let value = try evalCall(calleeExpr: calleeExpr, args: args, frame: frame, expectedType: nil, span: node.span)
                    if frame.chainWasNil { return value }
                    return .enum(typeID: inner, caseName: "ok", payloads: [value])
                } catch EvalSignal.thrown(let error, _) {
                    return .enum(typeID: inner, caseName: "err", payloads: [error])
                }
            }
            return try evalCall(
                calleeExpr: calleeExpr, args: args, frame: frame, expectedType: targetTy, span: node.span, exprTy: exprTy)

        case .throw(let value):
            throw EvalSignal.thrown(try evalExpr(value, frame: frame, expectedType: nil), span: node.span)

        case .try(let kind, let operand):
            var called: (callee: ExprID, args: [CallArg])?
            if case .call(let callee, let args) = frame.ast.arena[operand].kind,
               !(staticType(of: operand, frame: frame).map(isResult) ?? false) {
                called = (callee, args)
            }
            try tick(at: node.span, frame: frame)
            var hint = targetTy
            if kind == .optional, let t = targetTy, case .optional(let inner) = program.types[t] { hint = inner }
            func attempt() throws -> ComptimeValue {
                if let called {
                    return try evalCall(
                        calleeExpr: called.callee, args: called.args, frame: frame, expectedType: hint, span: node.span)
                }
                guard case .enum(_, let name, let payloads) = try evalExpr(operand, frame: frame, expectedType: nil),
                      let payload = payloads.first, name == "ok" || name == "err" else {
                    throw unsupported("`try` of this", at: node.span)
                }
                if name == "err" { throw EvalSignal.thrown(payload, span: node.span) }
                return payload
            }
            switch kind {
            case .propagate:
                return try attempt()
            case .optional:
                do {
                    let value = try attempt()
                    // What succeeds with an Optional is boxed to differ from `nil`.
                    if let made = exprTy, case .optional(let inner) = program.types[made], case .optional = program.types[inner] {
                        return .optional(innerType: inner, value: Box(value))
                    }
                    return value
                } catch EvalSignal.thrown {
                    return .optional(innerType: hint ?? program.types.errorType, value: nil)
                }
            case .force:
                do { return try attempt() } catch EvalSignal.thrown {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "`try!` of an error in `comptime`", span: node.span)
                }
            }

        case .do(let body, let catches):
            do {
                return try evalBlock(body, frame: frame)
            } catch EvalSignal.thrown(let error, let at) {
                for clause in catches {
                    let entry = frame.locals.count
                    defer { frame.locals.removeSubrange(entry...) }
                    frame.pushScope()
                    if let pattern = clause.pattern, !(try catches_(pattern, error, frame: frame)) { continue }
                    return try evalBlock(clause.body, frame: frame)
                }
                throw EvalSignal.thrown(error, span: at)
            }

        case .if(let cond, let thenBlock, let elseBranch):
            switch cond {
            case .expr(let condExpr):
                let cv = try evalExpr(condExpr, frame: frame, expectedType: program.types.boolType)
                guard case .bool(let b) = cv else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "`if` condition must be `Bool`", span: frame.ast.arena[condExpr].span)
                }
                if b {
                    return try evalBlock(thenBlock, frame: frame)
                } else if let elseBranch {
                    switch elseBranch {
                    case .block(let eb): return try evalBlock(eb, frame: frame)
                    case .expr(let ee): return try evalExpr(ee, frame: frame, expectedType: targetTy)
                    }
                }
                return .unit
            case .let(let pat, _, let scrutExpr):
                do {
                    let entry = frame.locals.count
                    defer { frame.locals.removeSubrange(entry...) }
                    frame.pushScope()
                    if try matchCondition(pat, scrutExpr, frame: frame) {
                        return try evalBlock(thenBlock, frame: frame)
                    }
                }
                if let elseBranch {
                    switch elseBranch {
                    case .block(let eb): return try evalBlock(eb, frame: frame)
                    case .expr(let ee): return try evalExpr(ee, frame: frame, expectedType: targetTy)
                    }
                }
                return .unit
            }

        case .match(_, let scrutExpr, let arms):
            var place: Place?
            let sv: ComptimeValue
            if frame.ast.arena.inoutMatches.contains(exprID) {
                guard let found = try resolvePlace(scrutExpr, frame: frame) else {
                    throw unsupported("`match inout` of this", at: node.span)
                }
                place = found
                sv = try load(found, at: node.span)
            } else {
                sv = try evalExpr(scrutExpr, frame: frame, expectedType: nil)
            }
            let scrutineeType = staticType(of: scrutExpr, frame: frame)
            for arm in arms {
                let entry = frame.locals.count
                defer { frame.locals.removeSubrange(entry...) }
                frame.pushScope()
                var matched = arm.isDefault
                for pattern in arm.patterns where !matched {
                    matched = try matchPattern(pattern, against: sv, frame: frame, bindVariables: true, type: scrutineeType, place: place)
                }
                guard matched else { continue }
                if let guardExpr = arm.guardExpr {
                    guard case .bool(true) = try evalExpr(guardExpr, frame: frame, expectedType: program.types.boolType) else { continue }
                }
                switch arm.body {
                case .block(let b): return try evalBlock(b, frame: frame)
                case .stmt(let s): return try evalStmt(s, frame: frame)
                }
            }
            throw EvalSignal.fail(tag: .comptimeAssert, message: "non-exhaustive `match` in `comptime`", span: node.span)

        case .comptimeBlock(let b):
            return try evalBlock(b, frame: frame)

        case .comptimeExpr(let e):
            return try evalExpr(e, frame: frame, expectedType: targetTy)

        case .forceUnwrap(let inner):
            let v = try evalExpr(inner, frame: frame, expectedType: nil)
            if case .optional(_, let opt) = v {
                guard let some = opt else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "force-unwrap (`!`) of `nil` in `comptime`", span: node.span)
                }
                return some.value
            }
            return v

        case .bitCast(let operand, let targetTyExpr):
            let v = try evalExpr(operand, frame: frame, expectedType: nil)
            let dstTy = resolveTypeExpr(targetTyExpr, frame: frame)
            return try evalBitCast(v, to: dstTy, span: node.span)

        default:
            throw EvalSignal.fail(tag: .comptimeAssert, message: "expression cannot be evaluated at compile time (§10)", span: node.span)
        }
    }

    // MARK: - Paths & Member Access & Reflection

    /// Each use of a `const` writes its value out (§4.3).
    private func reading(_ value: ComptimeValue) -> ComptimeValue {
        deinitMade += deinitCount(value)
        return value
    }

    private func evalIdent(
        _ name: String,
        frame: EvalFrame,
        expectedType: TypeID?,
        span: SourceSpan
    ) throws -> ComptimeValue {
        if name == "cfg" { return .cfgValue }
        if let local = lookup(name, frame) { return local }
        // Check generic const parameters in active typeSubst
        for (symID, arg) in frame.typeSubst {
            if case .genericConstParam(let pName, let pTy) = program.symbols[symID], pName == name {
                if case .const(let cv) = arg {
                    return constArgToValue(cv, expectedType: pTy)
                }
            }
        }
        // Check module-level const or type
        if let sym = lookupSymbol(name: name, in: frame) {
            switch program.symbols[sym] {
            case .const:
                if let v = evaluateConst(symID: sym) { return reading(v) }
            case .struct, .enum:
                return .typeValue(program.types.intern(.nominal(sym, [])))
            default:
                break
            }
        }
        throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot resolve `\(name)` in `comptime`", span: span)
    }

    private func evalMemberAccess(
        baseExpr: ExprID,
        name: String,
        frame: EvalFrame,
        span: SourceSpan
    ) throws -> ComptimeValue {
        // Static primitive members (e.g. `UInt32.max`, `Int.bitWidth`) or imported module members (e.g. `model.CONST`)
        if case .ident(let baseName) = frame.ast.arena[baseExpr].kind {
            if let prim = PrimitiveKind(rawValue: baseName), prim.isInteger {
                switch name {
                case "min": return .int(TargetInt.minValue(kind: prim, pointerBits: layout.target.pointerBits))
                case "max": return .int(TargetInt.maxValue(kind: prim, pointerBits: layout.target.pointerBits))
                case "bitWidth":
                    return .int(TargetInt(signed: Int64(TargetInt.width(of: prim, pointerBits: layout.target.pointerBits)), kind: .int, pointerBits: layout.target.pointerBits))
                default: break
                }
            }
            if let targetMod = program.fileImports[frame.fileID]?[baseName],
               let sym = program.symbols[targetMod].members[name]
            {
                switch program.symbols[sym] {
                case .const:
                    if let v = evaluateConst(symID: sym) { return reading(v) }
                case .struct, .enum:
                    return .typeValue(program.types.intern(.nominal(sym, [])))
                default:
                    break
                }
            }
            if let sym = lookupSymbol(name: baseName, in: frame) {
                switch program.symbols[sym] {
                case .enum:
                    let type = program.types.intern(.nominal(sym, []))
                    return made(.enum(typeID: type, caseName: name, payloads: []), of: type)
                case .struct(let s):
                    if let cSym = s.consts[name], let v = evaluateConst(symID: cSym) { return reading(v) }
                default:
                    break
                }
            }
        }

        // A member of a module whose name is in several parts.
        if case .member = frame.ast.arena[baseExpr].kind,
           let targetMod = moduleNamed(baseExpr, frame),
           let sym = program.symbols[targetMod].members[name] {
            switch program.symbols[sym] {
            case .const:
                if let v = evaluateConst(symID: sym) { return reading(v) }
            case .struct, .enum:
                return .typeValue(program.types.intern(.nominal(sym, [])))
            default:
                break
            }
        }

        // The same of another module's type: `mod.Enum.case`, `mod.Struct.CONST`. By
        // the name, since a type's value has members of its own (§10).
        if case .member(let owner, let typeName) = frame.ast.arena[baseExpr].kind,
           let targetMod = moduleNamed(owner, frame),
           let sym = program.symbols[targetMod].members[typeName] {
            switch program.symbols[sym] {
            case .enum:
                let type = program.types.intern(.nominal(sym, []))
                return made(.enum(typeID: type, caseName: name, payloads: []), of: type)
            case .struct(let s):
                if let cSym = s.consts[name], let v = evaluateConst(symID: cSym) { return reading(v) }
            default:
                break
            }
        }

        let baseVal = try evalExpr(baseExpr, frame: frame, expectedType: nil)
        switch baseVal {
        case .int(let value) where ["countOnes", "leadingZeros", "trailingZeros", "byteSwapped"].contains(name):
            return .int(value.bits(name, pointerBits: layout.target.pointerBits))

        case .struct(_, let fields):
            guard let v = fields[name] else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "struct value has no field `\(name)`", span: span)
            }
            return v

        case .tuple(let elems):
            guard let idx = Int(name), idx >= 0, idx < elems.count else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "invalid tuple index `.\(name)`", span: span)
            }
            return elems[idx]

        case .array(_, let elems):
            if name == "count" {
                return .int(TargetInt(signed: Int64(elems.count), kind: .int, pointerBits: layout.target.pointerBits))
            }
            throw EvalSignal.fail(tag: .comptimeAssert, message: "array has no comptime member `.\(name)`", span: span)

        case .string(let text) where name == "count":
            return .int(TargetInt(signed: Int64(text.utf8.count), kind: .int, pointerBits: layout.target.pointerBits))

        case .typeValue(let ty):
            return try evalTypeReflectionMember(ty, name: name, span: span)

        case .fieldValue(_, let field):
            switch name {
            case "name": return .string(field.name)
            case "type": return .typeValue(field.type)
            case "offset", "size", "bitOffset", "bitSize":
                // A `@bits` field has only its place in bits (§10).
                if field.bitWidth != nil && (name == "offset" || name == "size") {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "`\(field.name)` is a `@bits` field: it has `.bitOffset` and `.bitSize` only", span: span)
                }
                let value: Int
                switch name {
                case "offset": value = field.offset
                case "size": value = field.size
                case "bitOffset": value = field.bitOffset ?? field.offset * 8
                default: value = field.bitWidth ?? field.size * 8
                }
                return .int(TargetInt(signed: Int64(value), kind: .int, pointerBits: layout.target.pointerBits))
            default:
                throw EvalSignal.fail(tag: .comptimeAssert, message: "`Field` has no member `.\(name)`", span: span)
            }

        case .caseValue(let ownerTy, let caseName, let fields):
            switch name {
            case "name": return .string(caseName)
            case "fields":
                let fieldTy = program.types.intern(.nominal(program.symbols.fieldSym, []))
                return .array(elementType: fieldTy, elements: fields.map { .fieldValue(ownerType: ownerTy, field: $0) })
            default:
                throw EvalSignal.fail(tag: .comptimeAssert, message: "`Case` has no member `.\(name)`", span: span)
            }

        case .cfgValue:
            return try evalCfgMember(name: name, span: span)

        case .enum(let typeID, let caseName, _) where name == "rawValue":
            guard case .nominal(let sym, _) = program.types[typeID], case .enum(let e) = program.symbols[sym],
                  let raw = e.rawType else { fallthrough }
            return try rawValue(of: caseName, in: e, raw)

        default:
            throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot access member `.\(name)` in `comptime`", span: span)
        }
    }

    /// Evaluates `.kind`, `.name`, `.size`, `.alignment`, `.fields`, `.cases`, `.element`, `.count` on `Type.of(T)` (§10).
    private func evalTypeReflectionMember(_ typeID: TypeID, name: String, span: SourceSpan) throws -> ComptimeValue {
        let ptrBits = layout.target.pointerBits
        let typeKindTy = program.types.intern(.nominal(program.symbols.typeKindSym, []))
        let fieldTy = program.types.intern(.nominal(program.symbols.fieldSym, []))
        let caseTy = program.types.intern(.nominal(program.symbols.caseSym, []))

        switch name {
        case "kind":
            let kindCase = reflectionTypeKindCase(of: typeID)
            return .enum(typeID: typeKindTy, caseName: kindCase, payloads: [])

        case "name":
            return .string(program.types.format(typeID, symbols: program.symbols))

        case "signature":
            return .string(program.signature(of: typeID))

        case "size":
            guard let l = layout.layout(of: typeID) else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "type `\(program.types.format(typeID, symbols: program.symbols))` has no compile-time size", span: span)
            }
            return .int(TargetInt(signed: Int64(l.size), kind: .int, pointerBits: ptrBits))

        case "alignment":
            guard let l = layout.layout(of: typeID) else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "type `\(program.types.format(typeID, symbols: program.symbols))` has no compile-time alignment", span: span)
            }
            return .int(TargetInt(signed: Int64(l.alignment), kind: .int, pointerBits: ptrBits))

        case "fields":
            guard let l = layout.layout(of: typeID) else {
                return .array(elementType: fieldTy, elements: [])
            }
            return .array(elementType: fieldTy, elements: l.fields.map { .fieldValue(ownerType: typeID, field: $0) })

        case "cases":
            if case .nominal(let sym, let args) = program.types[typeID] {
                if sym == program.symbols.resultSym, args.count == 2,
                   case .type(let okTy) = args[0], case .type(let errTy) = args[1]
                {
                    let okSize = layout.layout(of: okTy)?.size ?? 0
                    let errSize = layout.layout(of: errTy)?.size ?? 0
                    // `Result[T, Never]` is laid out as `T` (§9); otherwise the tag comes first.
                    let align = max(layout.layout(of: okTy)?.alignment ?? 1, layout.layout(of: errTy)?.alignment ?? 1)
                    let start = errTy == program.types.neverType ? 0 : align
                    let c1 = ComptimeValue.caseValue(ownerType: typeID, caseName: "ok", fields: [FieldLayout(name: "0", type: okTy, offset: start, size: okSize, declIndex: 0)])
                    let c2 = ComptimeValue.caseValue(ownerType: typeID, caseName: "err", fields: [FieldLayout(name: "0", type: errTy, offset: start, size: errSize, declIndex: 0)])
                    return .array(elementType: caseTy, elements: [c1, c2])
                }
                if case .enum(let e) = program.symbols[sym] {
                    let cases = e.cases.enumerated().map { (idx, c) in
                        ComptimeValue.caseValue(
                            ownerType: typeID,
                            caseName: c.name,
                            fields: layout.caseFieldsInValue(enumType: typeID, caseIndex: idx)
                        )
                    }
                    return .array(elementType: caseTy, elements: cases)
                }
            }
            return .array(elementType: caseTy, elements: [])

        case "members":
            guard case .errorSet(let members) = program.types[typeID] else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "type `\(program.types.format(typeID, symbols: program.symbols))` has no `.members`", span: span)
            }
            let typeTy = program.types.intern(.nominal(program.symbols.typeSym, []))
            return .array(elementType: typeTy, elements: members.map { .typeValue($0) })

        case "element":
            switch program.types[typeID] {
            case .array(let elem, _): return .typeValue(elem)
            case .optional(let inner): return .typeValue(inner)
            case .primitive(.str), .primitive(.strConst): return .typeValue(program.types.uint8Type)
            case .nominal(let sym, let args):
                if sym == program.symbols.ptrSym || sym == program.symbols.mutPtrSym
                    || sym == program.symbols.spanSym || sym == program.symbols.mutSpanSym
                    || sym == program.symbols.mutChunksSym || sym == program.symbols.rawCellSym || sym == program.symbols.atomicSym,
                   case .type(let elem) = args.first
                {
                    return .typeValue(elem)
                }
                throw EvalSignal.fail(tag: .comptimeAssert, message: "type `\(program.types.format(typeID, symbols: program.symbols))` has no `.element`", span: span)
            default:
                throw EvalSignal.fail(tag: .comptimeAssert, message: "type `\(program.types.format(typeID, symbols: program.symbols))` has no `.element`", span: span)
            }

        case "count":
            if case .array(_, let count) = program.types[typeID], let n = count.asInt {
                return .int(TargetInt(signed: Int64(n), kind: .int, pointerBits: ptrBits))
            }
            throw EvalSignal.fail(tag: .comptimeAssert, message: "type `\(program.types.format(typeID, symbols: program.symbols))` has no `.count`", span: span)

        default:
            throw EvalSignal.fail(tag: .comptimeAssert, message: "`Type` has no member `.\(name)`", span: span)
        }
    }

    /// Maps any `TypeID` to its exact SPEC §10 12-case `TypeKind` enum case name.
    public func reflectionTypeKindCase(of typeID: TypeID) -> String {
        program.symbols.reflectionKind(of: typeID, in: program.types)
    }

    /// What `cfg.name` is in the configuration being built, for code that
    /// reads it when it runs.
    public func configured(_ name: String, in file: FileID) -> ComptimeValue? {
        try? evalCfgMember(name: name, span: SourceSpan(fileID: file, start: 0, end: 0))
    }

    private func evalCfgMember(name: String, span: SourceSpan) throws -> ComptimeValue {
        switch name {
        case "arch":
            return .enum(typeID: program.types.intern(.nominal(program.symbols.cfgArchSym, [])), caseName: layout.target.archName, payloads: [])
        case "os":
            return .enum(typeID: program.types.intern(.nominal(program.symbols.cfgOsSym, [])), caseName: layout.target.osName, payloads: [])
        case "endian":
            return .enum(typeID: program.types.intern(.nominal(program.symbols.cfgEndianSym, [])), caseName: layout.target.endianness.rawValue, payloads: [])
        case "pointerBits":
            return .int(TargetInt(signed: Int64(layout.target.pointerBits), kind: .int, pointerBits: layout.target.pointerBits))
        case "profile":
            return .enum(typeID: program.types.intern(.nominal(program.symbols.cfgProfileSym, [])), caseName: program.build.packages[span.fileID]?.profile ?? cfgProfile, payloads: [])
        default:
            throw EvalSignal.fail(tag: .comptimeAssert, message: "`cfg` has no member `.\(name)`", span: span)
        }
    }

    // MARK: - Indexing & Calls

    private func evalIndexOrInstantiate(
        baseExpr: ExprID,
        args: [BracketArg],
        frame: EvalFrame,
        span: SourceSpan
    ) throws -> ComptimeValue {
        guard let first = args.first, case .arg(let idxArg) = first.kind else {
            throw EvalSignal.fail(tag: .comptimeAssert, message: "unsupported bracket expression in `comptime`", span: span)
        }
        let baseVal = try evalExpr(baseExpr, frame: frame, expectedType: nil)
        let idxVal = try evalExpr(idxArg.expr, frame: frame, expectedType: nil)

        // Reflective `self[f]` field access (§10)
        if case .struct(_, let fields) = baseVal, case .fieldValue(_, let field) = idxVal {
            guard let v = fields[field.name] else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "reflective field `\(field.name)` not found on struct value", span: span)
            }
            return v
        }

        guard case .array(_, let elems) = baseVal, case .int(let ti) = idxVal, let idx = ti.asInt else {
            throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot index value in `comptime`", span: span)
        }
        guard idx >= 0 && idx < elems.count else {
            throw EvalSignal.fail(tag: .comptimeAssert, message: "comptime array index \(idx) out of bounds for length \(elems.count)", span: span)
        }
        return elems[idx]
    }

    private func evalCall(
        calleeExpr: ExprID,
        args: [CallArg],
        frame: EvalFrame,
        expectedType: TypeID?,
        span: SourceSpan,
        exprTy: TypeID? = nil
    ) throws -> ComptimeValue {
        // `embedBytes(path)` and `embedSize(path)` (§10).
        if case .ident(let name) = frame.ast.arena[calleeExpr].kind, name == "embedBytes" || name == "embedSize",
           args.count == 1, case .string(let path) = try evalExpr(args[0].expr, frame: frame, expectedType: program.types.strConstType),
           let bytes = program.embedded["\(frame.fileID.rawValue):\(path)"] {
            let bits = layout.target.pointerBits
            if name == "embedSize" { return .int(TargetInt(signed: Int64(bytes.count), kind: .int, pointerBits: bits)) }
            return .array(
                elementType: program.types.uint8Type,
                elements: bytes.map { .int(TargetInt(unsigned: UInt64($0), kind: .uint8, pointerBits: bits)) })
        }

        // A closure held in a local, or by a value of a function type.
        var local = false
        if case .ident(let name) = frame.ast.arena[calleeExpr].kind, frame.scope(of: name) != nil { local = true }
        var isValue = false
        if case .value? = program.lowering.calls[frame.reading]?[calleeExpr]?.callee { isValue = true }
        if local || isValue {
            guard case .closure(let id) = try evalExpr(calleeExpr, frame: frame, expectedType: nil) else {
                throw unsupported("a call of this function value", at: span)
            }
            return try callClosure(id, args: args, frame: frame, span: span)
        }
        // `a?.f(x)`: nothing more happens where `a` is `nil` (§9); otherwise the
        // call runs on what it holds, which `a` then stands for.
        var chained = calleeExpr
        if case .bracketApply(let inner, _) = frame.ast.arena[chained].kind { chained = inner }
        if case .optionalMember(let base, _) = frame.ast.arena[chained].kind, frame.chained[base] == nil {
            var type = staticType(of: base, frame: frame)
            if let t = type, case .optional(let inner) = program.types[t] { type = inner }
            var value: ComptimeValue
            let place = try resolvePlace(base, frame: frame)
            if let place {
                value = try load(place, at: span)
            } else {
                value = try evalExpr(base, frame: frame, expectedType: nil)
            }
            if case .optional(_, let held) = value {
                guard let held else {
                    var result = expectedType ?? program.types.errorType
                    if case .optional(let inner) = program.types[result] { result = inner }
                    frame.chainWasNil = true
                    return .optional(innerType: result, value: nil)
                }
                value = held.value
            }
            frame.chained[base] = (value, type, place)
            defer { frame.chained[base] = nil }
            let result = try evalCall(calleeExpr: calleeExpr, args: args, frame: frame, expectedType: expectedType, span: span, exprTy: exprTy)
            frame.chainWasNil = false
            return result
        }

        // `take`, `put` and `replace` of an Optional (§4).
        if case .builtin(let member)? = program.lowering.calls[frame.reading]?[calleeExpr]?.callee,
           member == .take || member == .put || member == .replace,
           case .member(let base, _) = calleeKind(calleeExpr, frame),
           let type = staticType(of: base, frame: frame), case .optional(let held) = program.types[type] {
            return try changeOptional(member, base, held: held, args: args, frame: frame, span: span)
        }

        // `result.mapError(f)` takes the result and replaces its error (§9).
        if case .member(let base, "mapError") = calleeKind(calleeExpr, frame), args.count == 1,
           let type = staticType(of: base, frame: frame), isResult(type) {
            let taken = try evalExpr(base, frame: frame, expectedType: nil)
            guard case .enum(_, let caseName, let payloads) = taken, let payload = payloads.first else {
                throw unsupported("`mapError` of this", at: span)
            }
            guard case .closure(let id) = try evalExpr(args[0].expr, frame: frame, expectedType: nil) else {
                throw unsupported("`mapError` with this function", at: span)
            }
            var wanted = exprTy ?? expectedType
            if let t = wanted, case .optional(let inner) = program.types[t] { wanted = inner }
            guard let made = wanted else { throw unsupported("`mapError` here", at: span) }
            if caseName == "ok" { return .enum(typeID: made, caseName: "ok", payloads: payloads) }
            return .enum(typeID: made, caseName: "err", payloads: [try runClosure(id, [payload], span: span).value])
        }

        // 1. Built-in `assert(cond, msg?)`
        if case .ident("assert") = frame.ast.arena[calleeExpr].kind {
            guard !args.isEmpty else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "`assert` requires a condition", span: span)
            }
            let condVal = try evalExpr(args[0].expr, frame: frame, expectedType: program.types.boolType)
            guard case .bool(let ok) = condVal else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "`assert` condition did not evaluate to `Bool`", span: span)
            }
            if !ok {
                var msg = "compile-time assertion failed"
                if args.count >= 2, case .string(let s) = try evalExpr(args[1].expr, frame: frame, expectedType: program.types.strConstType) {
                    msg = s
                }
                if let label = frame.instantiationLabel {
                    msg += " (in instantiation `\(label)`)"
                }
                throw EvalSignal.fail(tag: .comptimeAssert, message: msg, span: span)
            }
            return .unit
        }

        // `Type.of(T).field("name")` is that field, or an error (§10).
        if case .member(let baseExpr, "field") = calleeKind(calleeExpr, frame), args.count == 1,
           case .typeValue(let owner) = try evalExpr(baseExpr, frame: frame, expectedType: nil) {
            guard case .string(let wanted) = try evalExpr(args[0].expr, frame: frame, expectedType: program.types.strConstType),
                  let field = layout.layout(of: owner)?.fields.first(where: { $0.name == wanted }) else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "`\(program.types.format(owner, symbols: program.symbols))` has no such field", span: span)
            }
            return .fieldValue(ownerType: owner, field: field)
        }

        // 2. Built-in `Type.of(T)` (legacy call fallback if not parsed as `.typeOf`)
        if case .member(let baseExpr, let mName) = calleeKind(calleeExpr, frame),
           mName == "of",
           case .ident("Type") = frame.ast.arena[baseExpr].kind
        {
            guard let firstArg = args.first else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "`Type.of` requires a type argument", span: span)
            }
            let resolvedTy = resolveExprAsType(firstArg.expr, frame: frame)
            return .typeValue(resolvedTy)
        }

        // 2b. Reflective `Self.make({ f => ... })` (§10)
        if case .member(let baseExpr, let mName) = calleeKind(calleeExpr, frame),
           mName == "make",
           case .selfUpper = frame.ast.arena[baseExpr].kind,
           let selfTy = frame.selfType,
           let firstArg = args.first
        {
            let closureVal = try evalExpr(firstArg.expr, frame: frame, expectedType: nil)
            guard case .closure(let id) = closureVal, let selfLayout = layout.layout(of: selfTy) else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "`Self.make` requires a closure argument over a record type", span: span)
            }
            var constructedFields: [String: ComptimeValue] = [:]
            for field in selfLayout.fields {
                constructedFields[field.name] = try runClosure(id, [.fieldValue(ownerType: selfTy, field: field)], span: span,
                    reading: copy(for: field, of: selfTy, at: frame.ast.arena[firstArg.expr].span)).value
            }
            return made(.struct(typeID: selfTy, fields: constructedFields), of: selfTy)
        }

        // 3. `cfg.has("...")` / `cfg.option("...")`
        if case .member(let baseExpr, let mName) = calleeKind(calleeExpr, frame),
           case .ident("cfg") = frame.ast.arena[baseExpr].kind
        {
            if mName == "has", let a0 = args.first, case .string(let key) = try evalExpr(a0.expr, frame: frame, expectedType: program.types.strConstType) {
                return .bool((program.build.packages[frame.fileID]?.features ?? cfgFeatures).contains(key))
            }
            if mName == "option", let a0 = args.first, case .string(let key) = try evalExpr(a0.expr, frame: frame, expectedType: program.types.strConstType) {
                if let val = program.build.packages[frame.fileID].map({ $0.options[key] }) ?? cfgOptions[key] {
                    return .string(val)
                }
                throw EvalSignal.fail(
                    tag: .comptimeAssert, message: "`cfg.option(\"\(key)\")` has no value: give it one with `--option`", span: span)
            }
        }

        // The read-only views that make a `Str` or are made from one (§4.4, §5.4).
        // A value here is never changed through them, so a copy stands for each.
        if case .member(let baseExpr, let view) = calleeKind(calleeExpr, frame), args.isEmpty,
           ["span", "bytes", "str"].contains(view), let baseTy = staticType(of: baseExpr, frame: frame) {
            switch program.types[baseTy] {
            case .array where view == "span", .primitive(.strConst), .primitive(.str):
                let value = try evalExpr(baseExpr, frame: frame, expectedType: baseTy)
                if case .array = value, view == "span" { return value }
                if case .string(let text) = value {
                    if view == "str" { return value }
                    if view == "bytes" {
                        return .array(elementType: program.types.uint8Type, elements: text.utf8.map {
                            .int(TargetInt(unsigned: UInt64($0), kind: .uint8, pointerBits: layout.target.pointerBits))
                        })
                    }
                }
            default:
                break
            }
        }

        // `Str.from(utf8:)` (§4.4).
        if case .member(let baseExpr, "from") = calleeKind(calleeExpr, frame), args.count == 1,
           let baseTy = staticType(of: baseExpr, frame: frame),
           case .metatype(let inner) = program.types[baseTy], case .primitive(.str) = program.types[inner]
        {
            let input = try evalExpr(args[0].expr, frame: frame, expectedType: nil)
            guard case .array(_, let elements) = input else {
                throw unsupported("`Str.from(utf8:)` of these bytes", at: span)
            }
            let bytes = elements.compactMap { element -> UInt8? in
                if case .int(let n) = element { return UInt8(truncatingIfNeeded: n.lo) }
                return nil
            }
            // Swift's decoder refuses what §4.4 does: overlong forms, surrogates
            // and what is above U+10FFFF. It puts U+FFFD in their place, so the
            // bytes come back changed.
            let decoded = String(decoding: bytes, as: UTF8.self)
            let text = bytes.count == elements.count && decoded.utf8.elementsEqual(bytes) ? decoded : nil
            return .optional(innerType: inner, value: text.map { Box(.string($0)) })
        }

        // `E.from(raw:)` on a raw-value enum (§6.3).
        if case .member(let baseExpr, "from") = calleeKind(calleeExpr, frame), args.count == 1,
           let baseTy = staticType(of: baseExpr, frame: frame),
           case .metatype(let inner) = program.types[baseTy],
           case .nominal(let sym, _) = program.types[inner],
           case .enum(let e) = program.symbols[sym], let raw = e.rawType
        {
            let input = try evalExpr(args[0].expr, frame: frame, expectedType: raw)
            for c in e.cases {
                let candidate = try rawValue(of: c.name, in: e, raw)
                if candidate == input {
                    return .optional(innerType: inner, value: Box(.enum(typeID: inner, caseName: c.name, payloads: [])))
                }
            }
            return .optional(innerType: inner, value: nil)
        }

        if let value = try evalNumericMethod(calleeExpr: calleeExpr, args: args, frame: frame, span: span) {
            return value
        }

        // The checked, saturating and wrapping methods of an integer (§4.2).
        if let value = try evalIntegerMethod(calleeExpr: calleeExpr, args: args, frame: frame, span: span) {
            return value
        }

        // 5. Primitive literal constructor `UInt32(42)` / `Int64(-1)`
        if case .ident(let pName) = frame.ast.arena[calleeExpr].kind,
           let prim = PrimitiveKind(rawValue: pName), prim.isNumeric, let a0 = args.first
        {
            let value = try evalExpr(a0.expr, frame: frame, expectedType: program.types.intern(.primitive(prim)))
            switch value {
            case .int(let n) where n.kind == prim: return value
            case .float32 where prim == .float32: return value
            case .float64 where prim == .float64: return value
            default: throw unsupported("this conversion to `\(prim.rawValue)`", at: span)
            }
        }

        // `Atomic(v)` and `RawCell(v)` hold `v` and nothing else (§12.1).
        if case .ident(let name) = frame.ast.arena[unbracketed(calleeExpr, frame)].kind, name == "Atomic" || name == "RawCell",
           lookupSymbol(name: name, in: frame) != nil, args.count == 1 {
            var inner: TypeID? = nil
            if let expectedType, case .nominal(_, let typeArgs) = program.types[expectedType], case .type(let t)? = typeArgs.first {
                inner = t
            }
            return try evalExpr(args[0].expr, frame: frame, expectedType: inner)
        }

        // A case with payloads, as the checker recorded it.
        if case .enumCase(let owner, let index)? = program.lowering.calls[frame.reading]?[calleeExpr]?.callee,
           case .enum(let e) = program.symbols[owner] {
            var typeArgs: [TypeArg] = []
            if let expectedType, case .nominal(owner, let found) = program.types[expectedType] { typeArgs = found }
            let type = expectedType.flatMap { nominal($0)?.symbol == owner ? $0 : nil }
                ?? program.types.intern(.nominal(owner, typeArgs))
            let subst = program.rules.buildSubstitution(params: e.genericParams, args: typeArgs)
            var payloads: [ComptimeValue] = []
            for (i, arg) in args.enumerated() {
                let wanted = i < e.cases[index].payloads.count
                    ? substitute(program.rules.substitute(e.cases[index].payloads[i].type, with: subst), frame: frame) : nil
                payloads.append(try evalExpr(arg.expr, frame: frame, expectedType: wanted))
            }
            return made(.enum(typeID: type, caseName: e.cases[index].name, payloads: payloads), of: type)
        }

        // 6. Struct memberwise construction `Win(base: ..., size: ...)` or `model.Win(...)`
        if let constructedStructSym = resolveStructConstructor(calleeExpr: calleeExpr, frame: frame),
           case .struct(let sSym) = program.symbols[constructedStructSym]
        {
            // The type the checker found has the type's own arguments, which
            // its fields are read with, written in the call or inferred.
            var expected = expectedType
            if let t = expected, case .optional(let inner) = program.types[t] { expected = inner }
            var structTy = program.types.intern(.nominal(constructedStructSym, []))
            var typeArgs: [TypeArg] = []
            if let expected, case .nominal(constructedStructSym, let found) = program.types[expected] {
                (structTy, typeArgs) = (expected, found)
            }
            let subst = program.rules.buildSubstitution(params: sSym.genericParams, args: typeArgs)
            var fieldMap: [String: ComptimeValue] = [:]
            for (i, arg) in args.enumerated() {
                let field = arg.label.flatMap { lbl in sSym.fields.first { $0.name == lbl } } ?? (i < sSym.fields.count ? sSym.fields[i] : nil)
                if let field {
                    let fTy = substitute(program.rules.substitute(field.type, with: subst), frame: frame)
                    let value = try evalExpr(arg.expr, frame: frame, expectedType: fTy)
                    try checkBits(value, field, at: frame.ast.arena[arg.expr].span)
                    fieldMap[field.name] = value
                }
            }
            guard fieldMap.count == (sSym.isUnion ? 1 : sSym.fields.count) else {
                throw unsupported("this initializer", at: span)
            }
            return made(.struct(typeID: structTy, fields: fieldMap), of: structTy)
        }

        // 7. User `comptime func` call (including generic functions like `model.machineOk(WINDOWS)` and recursive `isPlain`)
        if let (fnSym, explicitArgs, receiverExpr) = try resolveComptimeFuncCall(calleeExpr: calleeExpr, frame: frame) {
            // A requirement of a standard protocol: what the value's type has for it.
            if let receiverExpr, case .func(let f) = program.symbols[fnSym], let above = f.ownerType,
               [program.symbols.eqProtoSym, program.symbols.ordProtoSym, program.symbols.cloneProtoSym,
                program.symbols.hashProtoSym].contains(above) {
                let receiverVal = try evalExpr(receiverExpr, frame: frame, expectedType: nil)
                if f.name == "hash", args.count == 1 {
                    guard let hasher = try resolvePlace(args[0].expr, frame: frame) else {
                        throw unsupported("this hasher", at: span)
                    }
                    try feed(receiverVal, staticType(of: receiverExpr, frame: frame), into: hasher, frame: frame, span: span)
                    return .unit
                }
                let others = try args.map { try evalExpr($0.expr, frame: frame, expectedType: nil) }
                switch (f.name, others.count) {
                case ("eq", 1):
                    return .bool(try equal(receiverVal, others[0], frame: frame, span: span))
                case ("compare", 1):
                    let order = try compare(receiverVal, others[0], frame: frame, span: span)
                    let ordering = program.symbols.orderingSym
                    return .enum(
                        typeID: program.types.intern(.nominal(ordering, [])),
                        caseName: order < 0 ? "less" : order > 0 ? "greater" : "equal", payloads: [])
                case ("clone", 0):
                    return try clone(receiverVal, frame: frame, span: span)
                default:
                    throw EvalSignal.fail(
                        tag: .unimplemented, message: "this compiler does not run `\(f.name)` at compile time", span: span)
                }
            }
            // A requirement of any other: what the type itself has for it, and
            // the protocol's default only where the type has nothing (§10).
            let written = try writtenWitness(of: fnSym, calleeExpr: calleeExpr, frame: frame, span: span)
            return try invokeComptimeFunc(
                calleeExpr: calleeExpr, fnSym: written?.method ?? fnSym, requirement: written == nil ? nil : fnSym,
                ownerSubstitution: written?.substitution ?? [:], explicitTypeArgs: explicitArgs,
                receiverExpr: receiverExpr, args: args, callerFrame: frame, span: span)
        }

        throw EvalSignal.fail(tag: .comptimeAssert, message: "unsupported call in `comptime` evaluation", span: span)
    }

    /// `nil` where the callee is not one of these methods of an integer.
    private func evalIntegerMethod(
        calleeExpr: ExprID, args: [CallArg], frame: EvalFrame, span: SourceSpan
    ) throws -> ComptimeValue? {
        func isInteger(_ type: TypeID) -> Bool {
            if case .primitive(let p) = program.types[type] { return p.isInteger }
            return false
        }
        let bits = layout.target.pointerBits

        let names: Set<String> = [
            "addingChecked", "subtractingChecked", "multiplyingChecked",
            "addingSaturating", "subtractingSaturating", "multiplyingSaturating",
            "dividingChecked", "remainderChecked", "shiftedWrapping",
        ]
        guard case .member(let receiver, let name) = calleeKind(calleeExpr, frame), names.contains(name),
              args.count == 1, let type = staticType(of: receiver, frame: frame), isInteger(type) else { return nil }
        guard case .int(let a) = try evalExpr(receiver, frame: frame, expectedType: type),
              case .int(let b) = try evalExpr(
                  args[0].expr, frame: frame,
                  expectedType: name == "shiftedWrapping" ? program.types.intType : type) else {
            throw unsupported("this `.\(name)`", at: span)
        }

        if name == "shiftedWrapping" {
            // The amount is taken modulo the width, which is a power of two.
            let amount = TargetInt(unsigned: b.lo & UInt64(a.bitWidth - 1), kind: .int, pointerBits: bits)
            let shifted = args[0].label == "right"
                ? a.shiftedRight(by: amount, pointerBits: bits) : a.shiftedLeft(by: amount, pointerBits: bits)
            guard let shifted else { throw unsupported("this shift", at: span) }
            return .int(shifted)
        }
        if name == "dividingChecked" || name == "remainderChecked" {
            let result = name == "dividingChecked"
                ? a.divided(by: b, pointerBits: bits) : a.remainder(dividingBy: b, pointerBits: bits)
            return .optional(innerType: type, value: result.map { Box(.int($0)) })
        }

        func applied(wrapping: Bool) -> TargetInt? {
            if name.hasPrefix("adding") { return a.adding(b, wrapping: wrapping, pointerBits: bits) }
            if name.hasPrefix("subtracting") { return a.subtracting(b, wrapping: wrapping, pointerBits: bits) }
            return a.multiplying(b, wrapping: wrapping, pointerBits: bits)
        }
        let exact = applied(wrapping: false)
        if name.hasSuffix("Checked") {
            guard let wrapped = applied(wrapping: true) else { throw unsupported("this `.\(name)`", at: span) }
            return .tuple([.int(exact ?? wrapped), .bool(exact == nil)])
        }
        if let exact { return .int(exact) }
        // Which end the true result is past.
        let below: Bool
        if !a.isSigned {
            below = name.hasPrefix("subtracting")
        } else if name.hasPrefix("adding") {
            below = b.isNegative
        } else if name.hasPrefix("subtracting") {
            below = !b.isNegative
        } else {
            below = a.isNegative != b.isNegative
        }
        return .int(below
            ? TargetInt.minValue(kind: a.kind, pointerBits: bits) : TargetInt.maxValue(kind: a.kind, pointerBits: bits))
    }

    /// Where `symbol` is a requirement and the type it is called on has a
    /// method of its own for it, that method and what its owner's parameters
    /// are. `nil` where the protocol's default is what stands.
    private func writtenWitness(
        of symbol: SymbolID, calleeExpr: ExprID, frame: EvalFrame, span: SourceSpan
    ) throws -> (method: SymbolID, substitution: [SymbolID: TypeArg])? {
        guard case .func(let requirement) = program.symbols[symbol], let proto = requirement.ownerType,
              case .protocol = program.symbols[proto] else { return nil }
        var callee = calleeExpr
        if case .bracketApply(let inner, _) = frame.ast.arena[callee].kind { callee = inner }
        var type: TypeID? = nil
        if case .member(let base, _) = calleeKind(callee, frame), let written = staticType(of: base, frame: frame) {
            if case .metatype(let inner) = program.types[written] { type = substitute(inner, frame: frame) }
            else { type = written }
        }
        // `Self` in a requirement or a default is the type that was asked about.
        if let found = type, case .nominal(proto, _) = program.types[found] { type = frame.selfType }
        if type == nil { type = frame.selfType }
        guard let type else { throw unsupported("this requirement's receiver", at: span) }

        var owner: SymbolID? = nil
        var typeArguments: [TypeArg] = []
        var candidate: SymbolID? = nil
        let target: ConformanceTarget
        switch program.types[type] {
        case .nominal(let sym, let args):
            (owner, typeArguments, target) = (sym, args, .nominal(sym))
            switch program.symbols[sym] {
            case .struct(let s): candidate = requirement.isStatic ? s.staticMethods[requirement.name] : s.methods[requirement.name]
            case .enum(let e): candidate = requirement.isStatic ? e.staticMethods[requirement.name] : e.methods[requirement.name]
            default: break
            }
        case .primitive(let p):
            target = .primitive(p)
            candidate = program.symbols.primitiveMethods[p]?[requirement.name]
        default:
            throw unsupported("this requirement's receiver", at: span)
        }
        if candidate == nil {
            candidate = program.symbols.conformances[ConformanceKey(target: target, protocolSym: proto)]?.methods[requirement.name]
        }
        guard let candidate, candidate != symbol, case .func(let chosen) = program.symbols[candidate],
              chosen.ownerType != proto else { return nil }
        var params: [GenericParamInfo] = []
        switch owner.map({ program.symbols[$0] }) {
        case .struct(let s): params = s.genericParams
        case .enum(let e): params = e.genericParams
        default: break
        }
        return (candidate, program.rules.buildSubstitution(params: params, args: typeArguments))
    }

    /// The function a callee names, and the expression its receiver is.
    private func resolveComptimeFuncCall(
        calleeExpr: ExprID,
        frame: EvalFrame
    ) throws -> (SymbolID, [TypeArg], ExprID?)? {
        // Explicit generic call: `f[T, 4](...)`
        if case .bracketApply(let innerCallee, let bArgs) = frame.ast.arena[calleeExpr].kind {
            if let (fnSym, _, recv) = try resolveComptimeFuncCall(calleeExpr: innerCallee, frame: frame) {
                let resolved = try bArgs.map { try resolveBracketArgAsTypeArg($0, frame: frame) }
                return (fnSym, resolved, recv)
            }
        }
        // Recorded callee symbol from Sema
        if let sym = program.calleeFuncSymbols[frame.reading]?[calleeExpr] {
            var recv: ExprID? = nil
            if case .member(let baseExpr, _) = calleeKind(calleeExpr, frame),
               let baseTy = program.exprTypes[frame.reading]?[baseExpr] {
                switch program.types[baseTy] {
                case .module, .metatype: break
                default: recv = baseExpr
                }
            }
            return (sym, [], recv)
        }
        // Fallback ident/member lookup (e.g., `model.machineOk` or `isPlain`)
        if case .ident(let fnName) = frame.ast.arena[calleeExpr].kind {
            if let sym = lookupSymbol(name: fnName, in: frame), case .func = program.symbols[sym] {
                return (sym, [], nil)
            }
        }
        if case .member(let baseExpr, let mName) = calleeKind(calleeExpr, frame) {
            if let modID = moduleNamed(baseExpr, frame),
               let sym = program.symbols[modID].members[mName],
               case .func = program.symbols[sym]
            {
                return (sym, [], nil)
            }
        }
        return nil
    }

    private func invokeComptimeFunc(
        calleeExpr: ExprID,
        fnSym: SymbolID,
        requirement: SymbolID?,
        ownerSubstitution: [SymbolID: TypeArg],
        explicitTypeArgs: [TypeArg],
        receiverExpr: ExprID?,
        args: [CallArg],
        callerFrame: EvalFrame,
        span: SourceSpan
    ) throws -> ComptimeValue {
        guard case .func(let fSym) = program.symbols[fnSym] else {
            throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot invoke function in `comptime`", span: span)
        }
        guard fSym.isComptime else {
            throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot call non-`comptime` function `\(fSym.name)` during `comptime` evaluation (§10)", span: span)
        }
        let info = program.lowering.calls[callerFrame.reading]?[calleeExpr]

        // What an `inout` parameter leaves is written back.
        var writeBack: [(name: String, place: Place)] = []
        var receiver: ComptimeValue?
        if let receiverExpr {
            if fSym.receiverMode == .inout {
                guard let place = try resolvePlace(receiverExpr, frame: callerFrame) else {
                    throw unsupported("an `inout` method on this receiver", at: span)
                }
                receiver = try load(place, at: span)
                writeBack.append(("self", place))
            } else {
                receiver = try evalExpr(receiverExpr, frame: callerFrame, expectedType: nil)
            }
        }

        // Evaluate arguments in caller frame, in the order written.
        var values: [Int: ComptimeValue] = [:]
        for (i, arg) in args.enumerated() {
            let index = info?.parameters.firstIndex(of: .written(i)) ?? i
            guard index < fSym.params.count else { throw unsupported("this argument", at: span) }
            let param = fSym.params[index]
            let type = substitute(param.type, frame: callerFrame)
            if param.mode == .inout {
                guard let place = try resolvePlace(arg.expr, frame: callerFrame) else {
                    throw unsupported("this `inout` argument", at: callerFrame.ast.arena[arg.expr].span)
                }
                values[index] = try load(place, at: span)
                writeBack.append((param.name, place))
            } else {
                values[index] = try evalExpr(arg.expr, frame: callerFrame, expectedType: type)
            }
        }

        // Build callee generic substitution (explicit + inferred from array/struct args)
        var calleeSubst = program.rules.buildSubstitution(params: fSym.genericParams, args: explicitTypeArgs)
        for (i, param) in fSym.params.enumerated() {
            if let value = values[i] { inferGenericArgsFromValue(paramType: param.type, value: value, into: &calleeSubst) }
        }
        for (symbol, argument) in info?.substitution ?? [:] {
            let found = program.rules.substitute(argument: argument, with: callerFrame.typeSubst)
            if program.rules.isFixed(found) { calleeSubst[symbol] = found }
        }
        // A method's own parameters are the requirement's, in order.
        if let requirement, case .func(let asked) = program.symbols[requirement] {
            for (mine, theirs) in zip(fSym.genericParams, asked.genericParams) {
                if let found = calleeSubst[theirs.symbol] { calleeSubst[mine.symbol] = found }
            }
        }
        calleeSubst.merge(ownerSubstitution) { _, owners in owners }

        // What `Self` stands for in the callee: the type it is called on.
        var owner: TypeID? = nil
        if case .member(let base, _) = calleeKind(unbracketed(calleeExpr, callerFrame), callerFrame), let baseTy = program.exprTypes[callerFrame.reading]?[base] {
            if case .metatype(let inner) = program.types[baseTy] { owner = substitute(inner, frame: callerFrame) }
            else if receiver != nil { owner = substitute(baseTy, frame: callerFrame) }
        }
        if case .struct(let typeID, _) = receiver { owner = typeID }

        var outs: [String: ComptimeValue] = [:]
        func finish() throws {
            for (name, place) in writeBack {
                if let value = outs[name] { try store(place, value, at: span) }
            }
        }
        let result: ComptimeValue
        do {
            result = try run(
                fnSym, substitution: calleeSubst, selfType: owner ?? callerFrame.selfType, receiver: receiver,
                arguments: values, label: callerFrame.instantiationLabel, span: span,
                writtenBack: writeBack.map(\.name), into: &outs)
        } catch EvalSignal.thrown(let error, let at) {
            try finish()
            throw EvalSignal.thrown(error, span: at)
        }
        try finish()
        return result
    }

    /// Runs a `comptime func` on values already worked out, by parameter. `outs`
    /// takes what the parameters named in `writtenBack` hold at the end.
    private func run(
        _ fnSym: SymbolID, substitution: [SymbolID: TypeArg], selfType: TypeID?, receiver: ComptimeValue?,
        arguments: [Int: ComptimeValue], label: String?, span: SourceSpan,
        writtenBack: [String], into outs: inout [String: ComptimeValue]
    ) throws -> ComptimeValue {
        guard case .func(let fSym) = program.symbols[fnSym],
              let (declFileID, declID) = program.symbolDecls[fnSym],
              let declAST = program.asts[declFileID],
              case .function(let fnDecl) = declAST.arena[declID].kind,
              let body = fnDecl.body else {
            throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot invoke function in `comptime`", span: span)
        }
        // In a default, `Self` is written as the protocol.
        var substitution = substitution
        if let owner = fSym.ownerType, case .protocol = program.symbols[owner], let selfType { substitution[owner] = .type(selfType) }
        let calleeFrame = EvalFrame(
            fileID: declFileID,
            ast: declAST,
            moduleID: fSym.declModuleID,
            typeSubst: substitution,
            selfType: selfType,
            instantiationLabel: label
        )
        if let receiver {
            calleeFrame.bind("self", receiver)
        }
        for (i, param) in fSym.params.enumerated() {
            if let value = arguments[i] {
                calleeFrame.bind(param.name, value)
            } else if param.hasDefault, i < fnDecl.params.count, let written = fnDecl.params[i].defaultValue {
                calleeFrame.bind(param.name, try evalExpr(
                    written, frame: calleeFrame, expectedType: substitute(param.type, frame: calleeFrame)))
            } else {
                throw unsupported("a call without `\(param.name)`", at: span)
            }
        }

        guard callDepth < maxCallDepth else {
            throw EvalSignal.fail(
                tag: .comptimeAssert, message: "`comptime` calls are nested more than \(maxCallDepth) deep in `\(fSym.name)`", span: span)
        }
        callDepth += 1
        let parameters = calleeFrame.locals[0]
        defer {
            callDepth -= 1
            for name in writtenBack { outs[name] = parameters.values[name] }
        }
        do {
            return try evalBlock(body, frame: calleeFrame)
        } catch EvalSignal.returnValue(let rv) {
            return rv
        }
    }

    // MARK: - Closures

    private func makeClosure(_ expr: ExprID, params: [String], body: Block, frame: EvalFrame) -> ComptimeValue {
        let changed = Set((program.lowering.closureCaptures[frame.reading]?[expr] ?? []).filter(\.isMutated).map(\.name))
        closures.append(ClosureValue(
            fileID: frame.fileID, reading: frame.reading, isWalking: frame.isWalking, ast: frame.ast, moduleID: frame.moduleID, typeSubst: frame.typeSubst,
            selfType: frame.selfType, label: frame.instantiationLabel, params: params, body: body,
            copied: Set(frame.locals.flatMap { Array($0.values.keys) + Array($0.aliases.keys) })
                .reduce(into: [:]) { all, name in all[name] = lookup(name, frame) },
            shared: changed.sorted().compactMap { name in frame.scope(of: name).map { (name, $0) } }))
        return .closure(id: closures.count - 1)
    }

    /// Runs a closure, and gives what its parameters hold at the end too.
    private func runClosure(
        _ id: Int, _ arguments: [ComptimeValue], span: SourceSpan, reading: FileID? = nil
    ) throws -> (value: ComptimeValue, parameters: [String: ComptimeValue]) {
        let closure = closures[id]
        let frame = EvalFrame(
            fileID: closure.fileID, reading: reading ?? closure.reading, ast: closure.ast, moduleID: closure.moduleID, typeSubst: closure.typeSubst,
            selfType: closure.selfType, instantiationLabel: closure.label)
        frame.isWalking = closure.isWalking || reading != nil
        let captured = EvalScope(closure.copied)
        for (name, origin) in closure.shared {
            if let place = origin.aliases[name] {
                captured.values[name] = nil
                captured.aliases[name] = place
            } else {
                captured.values[name] = origin.values[name]
            }
        }
        let parameters = EvalScope()
        for (name, value) in zip(closure.params, arguments) { parameters.values[name] = value }
        frame.locals = [captured, parameters]
        guard callDepth < maxCallDepth else {
            throw EvalSignal.fail(
                tag: .comptimeAssert, message: "`comptime` calls are nested more than \(maxCallDepth) deep", span: span)
        }
        callDepth += 1
        defer {
            callDepth -= 1
            for (name, origin) in closure.shared where origin.aliases[name] == nil { origin.values[name] = captured.values[name] }
        }
        do {
            return (try evalBlock(closure.body, frame: frame), parameters.values)
        } catch EvalSignal.returnValue(let value) {
            return (value, parameters.values)
        }
    }

    private func changeOptional(
        _ member: BuiltinMember, _ base: ExprID, held: TypeID, args: [CallArg], frame: EvalFrame, span: SourceSpan
    ) throws -> ComptimeValue {
        // The receiver, then the argument, as written.
        var given: ComptimeValue? = nil
        // What is changed must be found: a copy of it, as of `a?.b`, is not it.
        guard let place = try resolvePlace(base, frame: frame) else { throw unsupported("this `.\(member)`", at: span) }
        if member != .take {
            guard args.count == 1 else { throw unsupported("this `.\(member)`", at: span) }
            var value = try evalExpr(args[0].expr, frame: frame, expectedType: held)
            // A present Optional of an Optional is boxed, as where it is made.
            if case .optional = program.types[held] { value = .optional(innerType: held, value: Box(value)) }
            given = value
        }
        let old = try load(place, at: span)
        var isNil = false
        if case .optional(_, nil) = old { isNil = true }
        if member == .put && !isNil {
            throw EvalSignal.fail(tag: .comptimeAssert, message: "`put` on an Optional that holds a value", span: span)
        }
        try store(place, given ?? .optional(innerType: held, value: nil), at: span)
        return member == .put ? .unit : old
    }

    private func callClosure(_ id: Int, args: [CallArg], frame: EvalFrame, span: SourceSpan) throws -> ComptimeValue {
        var places: [(String, Place)] = []
        var values: [ComptimeValue] = []
        for (i, arg) in args.enumerated() {
            if arg.isInout {
                guard let place = try resolvePlace(arg.expr, frame: frame), i < closures[id].params.count else {
                    throw unsupported("this `inout` argument", at: span)
                }
                values.append(try load(place, at: span))
                places.append((closures[id].params[i], place))
            } else {
                values.append(try evalExpr(arg.expr, frame: frame, expectedType: nil))
            }
        }
        let outcome = try runClosure(id, values, span: span)
        for (name, place) in places {
            if let value = outcome.parameters[name] { try store(place, value, at: span) }
        }
        return outcome.value
    }

    // MARK: - Errors

    /// Whether a `catch` with this pattern takes the error, binding what it binds.
    private func catches_(_ pattern: PatternID, _ error: ComptimeValue, frame: EvalFrame) throws -> Bool {
        if case .typedMember(let path, _, let sub) = frame.ast.arena[pattern].kind {
            guard let type = valueType(of: error), let (symbol, _) = nominal(type),
                  program.symbols.name(of: symbol) == path.parts.last else { return false }
            return try matchPattern(sub, against: error, frame: frame, bindVariables: true, type: type)
        }
        return try matchPattern(pattern, against: error, frame: frame, bindVariables: true, type: valueType(of: error))
    }

    // MARK: - Hashing

    /// Feeds `value` to the hasher at `hasher` (§7.3, "What is hashed").
    private func feed(
        _ value: ComptimeValue, _ type: TypeID?, into hasher: Place, frame: EvalFrame, span: SourceSpan
    ) throws {
        try tick(at: span, frame: frame)
        let pointerBits = layout.target.pointerBits
        func write(_ bytes: [UInt8]) throws {
            let receiver = try load(hasher, at: span)
            guard let type = valueType(of: receiver),
                  let found = writtenMethod("write", of: program.symbols.hasherProtoSym, on: type),
                  case .func(let f) = program.symbols[found.0], f.isComptime else {
                throw EvalSignal.fail(
                    tag: .typeMismatch, message: "the `write` of this hasher is not `comptime`, so it cannot be called here (§10)",
                    span: span)
            }
            let elements = bytes.map { ComptimeValue.int(TargetInt(unsigned: UInt64($0), kind: .uint8, pointerBits: pointerBits)) }
            var outs: [String: ComptimeValue] = [:]
            _ = try run(
                found.0, substitution: found.1, selfType: type, receiver: receiver,
                arguments: [0: .array(elementType: program.types.uint8Type, elements: elements)],
                label: frame.instantiationLabel, span: span, writtenBack: ["self"], into: &outs)
            if let after = outs["self"] { try store(hasher, after, at: span) }
        }
        func word(_ n: Int) -> ComptimeValue { .int(TargetInt(signed: Int64(n), kind: .int, pointerBits: pointerBits)) }
        func number(_ n: TargetInt) throws {
            try write((0..<n.bitWidth / 8).map { UInt8(truncatingIfNeeded: $0 < 8 ? n.lo >> (8 * $0) : n.hi >> (8 * ($0 - 8))) })
        }
        if let type, case .optional(let inner) = program.types[type] {
            var held: ComptimeValue? = value
            if case .optional(_, let box) = value { held = box?.value }
            try feed(word(held == nil ? 0 : 1), nil, into: hasher, frame: frame, span: span)
            if let held { try feed(held, inner, into: hasher, frame: frame, span: span) }
            return
        }
        switch value {
        case .unit:
            break
        case .bool(let b):
            try write([b ? 1 : 0])
        case .int(let n):
            try number(n)
        case .string(let text):
            try write(Array(text.utf8))
            try feed(word(text.utf8.count), nil, into: hasher, frame: frame, span: span)
        case .array(let element, let elements):
            for one in elements { try feed(one, element, into: hasher, frame: frame, span: span) }
        case .tuple(let elements):
            var types: [TypeID] = []
            if let type, case .tuple(let found) = program.types[type] { types = found }
            for (i, one) in elements.enumerated() {
                try feed(one, i < types.count ? types[i] : nil, into: hasher, frame: frame, span: span)
            }
        case .struct(let own, let fields):
            if let found = writtenMethod("hash", of: program.symbols.hashProtoSym, on: own),
               case .func(let f) = program.symbols[found.0], let name = f.params.first?.name {
                guard f.isComptime else {
                    throw EvalSignal.fail(
                        tag: .typeMismatch, message: "this `hash` is not `comptime`, so it cannot be called here (§10)", span: span)
                }
                var substitution = found.1
                if let type = valueType(of: try load(hasher, at: span)) {
                    for parameter in f.genericParams { substitution[parameter.symbol] = .type(type) }
                }
                var outs: [String: ComptimeValue] = [:]
                _ = try run(
                    found.0, substitution: substitution, selfType: own, receiver: value,
                    arguments: [0: try load(hasher, at: span)], label: frame.instantiationLabel, span: span,
                    writtenBack: [name], into: &outs)
                if let after = outs[name] { try store(hasher, after, at: span) }
                return
            }
            guard let (symbol, arguments) = nominal(own), case .struct(let s) = program.symbols[symbol] else {
                throw unsupported("hashing this value", at: span)
            }
            let subst = program.rules.buildSubstitution(params: s.genericParams, args: arguments)
            for field in s.fields {
                guard let one = fields[field.name] else { throw unsupported("hashing this value", at: span) }
                try feed(one, program.rules.substitute(field.type, with: subst), into: hasher, frame: frame, span: span)
            }
        case .enum(let own, let name, let payloads):
            guard let (symbol, arguments) = nominal(own), case .enum(let e) = program.symbols[symbol],
                  let index = e.cases.firstIndex(where: { $0.name == name }),
                  writtenMethod("hash", of: program.symbols.hashProtoSym, on: own) == nil else {
                throw unsupported("hashing this enum", at: span)
            }
            if let raw = e.rawType {
                try feed(try rawValue(of: name, in: e, raw), raw, into: hasher, frame: frame, span: span)
            } else {
                try feed(word(index), nil, into: hasher, frame: frame, span: span)
            }
            let subst = program.rules.buildSubstitution(params: e.genericParams, args: arguments)
            for (i, one) in payloads.enumerated() {
                try feed(one, program.rules.substitute(e.cases[index].payloads[i].type, with: subst),
                         into: hasher, frame: frame, span: span)
            }
        default:
            throw unsupported("hashing this value", at: span)
        }
    }

    /// A case without a value has the one after the case before it.
    private func rawValue(of name: String, in e: EnumSymbol, _ raw: TypeID) throws -> ComptimeValue {
        var next: Int64 = 0
        for c in e.cases {
            let arg: ConstArgValue
            switch c.rawValue {
            case .int(let v): arg = .int(v); next = v &+ 1
            case .uint(let v): arg = .uint(v); next = Int64(truncatingIfNeeded: v &+ 1)
            case .wide(let high, let low): arg = .wide(high: high, low: low)
            default: arg = .int(next); next = next &+ 1
            }
            if c.name == name { return constArgToValue(arg, expectedType: raw) }
        }
        return .unit
    }

    private func inferGenericArgsFromValue(
        paramType: TypeID,
        value: ComptimeValue,
        into subst: inout [SymbolID: TypeArg]
    ) {
        switch (program.types[paramType], value) {
        case (.array(let elemParam, let countParam), .array(let elemTy, let elems)):
            if case .param(let sym) = countParam, subst[sym] == nil {
                subst[sym] = .const(.int(Int64(elems.count)))
            }
            if case .typeParam(let sym) = program.types[elemParam], subst[sym] == nil {
                subst[sym] = .type(elemTy)
            }
        case (.typeParam(let sym), _):
            if subst[sym] == nil, let vTy = valueType(of: value) {
                subst[sym] = .type(vTy)
            }
        default:
            break
        }
    }

    private func valueType(of value: ComptimeValue) -> TypeID? {
        switch value {
        case .unit: return program.types.unitType
        case .bool: return program.types.boolType
        case .int(let ti): return program.types.intern(.primitive(ti.kind))
        case .float32: return program.types.intern(.primitive(.float32))
        case .float64: return program.types.intern(.primitive(.float64))
        case .string: return program.types.strConstType
        case .struct(let ty, _): return ty
        case .enum(let ty, _, _): return ty
        case .array(let elemTy, let elems): return program.types.array(element: elemTy, count: .int(Int64(elems.count)))
        case .optional(let inner, _): return program.types.optional(inner)
        case .typeValue: return program.types.intern(.nominal(program.symbols.typeSym, []))
        case .fieldValue: return program.types.intern(.nominal(program.symbols.fieldSym, []))
        case .caseValue: return program.types.intern(.nominal(program.symbols.caseSym, []))
        default: return nil
        }
    }

    // MARK: - Binary Ops & Bit-Cast

    func evalBinaryOp(
        _ op: BinaryOp,
        _ lhs: ComptimeValue,
        _ rhs: ComptimeValue,
        frame: EvalFrame,
        span: SourceSpan
    ) throws -> ComptimeValue {
        let ptrBits = layout.target.pointerBits

        // `==` and the comparisons of structs and enums are calls, as at run time (§7.3).
        if op == .eq || op == .neq { return .bool(try equal(lhs, rhs, frame: frame, span: span) == (op == .eq)) }
        if op == .lt || op == .lte || op == .gt || op == .gte {
            switch lhs {
            case .struct, .enum, .bool, .string:
                let order = try compare(lhs, rhs, frame: frame, span: span)
                return .bool(op == .lt ? order < 0 : op == .lte ? order <= 0 : op == .gt ? order > 0 : order >= 0)
            default:
                break
            }
        }

        // Integer ops
        if case .int(let a) = lhs, case .int(let bRaw) = rhs {
            let b = (a.kind == bRaw.kind) ? bRaw : TargetInt(lo: bRaw.lo, hi: bRaw.hi, kind: a.kind, pointerBits: ptrBits)
            switch op {
            case .add:
                guard let r = a.adding(b, wrapping: false, pointerBits: ptrBits) else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "integer overflow in `\(a) + \(b)` (`\(a.kind.rawValue)`)", span: span)
                }
                return .int(r)
            case .sub:
                guard let r = a.subtracting(b, wrapping: false, pointerBits: ptrBits) else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "integer overflow in `\(a) - \(b)` (`\(a.kind.rawValue)`)", span: span)
                }
                return .int(r)
            case .mul:
                guard let r = a.multiplying(b, wrapping: false, pointerBits: ptrBits) else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "integer overflow in `\(a) * \(b)` (`\(a.kind.rawValue)`)", span: span)
                }
                return .int(r)
            case .wrapAdd:
                return .int(a.adding(b, wrapping: true, pointerBits: ptrBits)!)
            case .wrapSub:
                return .int(a.subtracting(b, wrapping: true, pointerBits: ptrBits)!)
            case .wrapMul:
                return .int(a.multiplying(b, wrapping: true, pointerBits: ptrBits)!)
            case .div:
                guard let r = a.divided(by: b, pointerBits: ptrBits) else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "integer division error (divide by zero or overflow)", span: span)
                }
                return .int(r)
            case .rem:
                guard let r = a.remainder(dividingBy: b, pointerBits: ptrBits) else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "integer remainder error (divide by zero or overflow)", span: span)
                }
                return .int(r)
            case .shl:
                guard let r = a.shiftedLeft(by: bRaw, pointerBits: ptrBits) else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "shift amount `\(bRaw)` out of range for `\(a.kind.rawValue)`", span: span)
                }
                return .int(r)
            case .shr:
                guard let r = a.shiftedRight(by: bRaw, pointerBits: ptrBits) else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "shift amount `\(bRaw)` out of range for `\(a.kind.rawValue)`", span: span)
                }
                return .int(r)
            case .bitAnd:
                return .int(TargetInt(lo: a.lo & b.lo, hi: a.hi & b.hi, kind: a.kind, pointerBits: ptrBits))
            case .bitOr:
                return .int(TargetInt(lo: a.lo | b.lo, hi: a.hi | b.hi, kind: a.kind, pointerBits: ptrBits))
            case .bitXor:
                return .int(TargetInt(lo: a.lo ^ b.lo, hi: a.hi ^ b.hi, kind: a.kind, pointerBits: ptrBits))
            case .lt: return .bool(a.compare(to: b) < 0)
            case .lte: return .bool(a.compare(to: b) <= 0)
            case .gt: return .bool(a.compare(to: b) > 0)
            case .gte: return .bool(a.compare(to: b) >= 0)
            case .rangeHalfOpen: return .range(start: a, end: b, inclusive: false)
            case .rangeClosed: return .range(start: a, end: b, inclusive: true)
            default: break
            }
        }

        // IEEE-754 Float ops
        if case .float32(let aBits) = lhs, case .float32(let bBits) = rhs {
            let a = Float(bitPattern: aBits)
            let b = Float(bitPattern: bBits)
            switch op {
            case .add: return float32(a + b)
            case .sub: return float32(a - b)
            case .mul: return float32(a * b)
            case .div: return float32(a / b)
            case .rem: return float32(a.truncatingRemainder(dividingBy: b))
            case .lt: return .bool(a < b)
            case .lte: return .bool(a <= b)
            case .gt: return .bool(a > b)
            case .gte: return .bool(a >= b)
            default: break
            }
        }

        // IEEE-754 Double ops
        if case .float64(let aBits) = lhs, case .float64(let bBits) = rhs {
            let a = Double(bitPattern: aBits)
            let b = Double(bitPattern: bBits)
            switch op {
            case .add: return float64(a + b)
            case .sub: return float64(a - b)
            case .mul: return float64(a * b)
            case .div: return float64(a / b)
            case .rem: return float64(a.truncatingRemainder(dividingBy: b))
            case .lt: return .bool(a < b)
            case .lte: return .bool(a <= b)
            case .gt: return .bool(a > b)
            case .gte: return .bool(a >= b)
            default: break
            }
        }

        // Lane by lane (§11).
        if case .array(let element, let a) = lhs, case .array(_, let b) = rhs, a.count == b.count {
            return .array(elementType: element, elements: try zip(a, b).map {
                try evalBinaryOp(op, $0, $1, frame: frame, span: span)
            })
        }

        throw EvalSignal.fail(tag: .comptimeAssert, message: "unsupported binary operator `\(op)` in `comptime`", span: span)
    }

    // MARK: - The standard protocols (§7.3, §10)

    /// The struct or enum a value is of, as far as it says.
    private func nominal(_ type: TypeID) -> (symbol: SymbolID, arguments: [TypeArg])? {
        switch program.types[type] {
        case .optional(let inner): return nominal(inner)
        case .nominal(let symbol, let arguments): return (symbol, arguments)
        default: return nil
        }
    }

    /// The method the type writes for itself, where it does not leave `name` to
    /// the compiler.
    private func writtenMethod(_ name: String, of protocolSym: SymbolID, on type: TypeID) -> (SymbolID, [SymbolID: TypeArg])? {
        guard let (symbol, arguments) = nominal(type) else { return nil }
        var candidate: SymbolID?
        let generics: [GenericParamInfo]
        switch program.symbols[symbol] {
        case .struct(let s): (candidate, generics) = (s.methods[name], s.genericParams)
        case .enum(let e): (candidate, generics) = (e.methods[name], e.genericParams)
        default: return nil
        }
        candidate = candidate ?? program.symbols.conformances[
            ConformanceKey(target: .nominal(symbol), protocolSym: protocolSym)]?.methods[name]
        guard let candidate, case .func(let f) = program.symbols[candidate], f.ownerType != protocolSym, !f.isStatic,
              f.params.count == (name == "clone" ? 0 : 1), let (file, decl) = program.symbolDecls[candidate],
              let ast = program.asts[file], case .function(let written) = ast.arena[decl].kind, f.isOpaque || written.body != nil else { return nil }
        return (candidate, program.rules.buildSubstitution(params: generics, args: arguments))
    }

    private func callWritten(
        _ found: (SymbolID, [SymbolID: TypeArg]), on type: TypeID, receiver: ComptimeValue, arguments: [ComptimeValue],
        frame: EvalFrame, span: SourceSpan
    ) throws -> ComptimeValue {
        guard case .func(let f) = program.symbols[found.0] else { return .unit }
        guard f.isComptime else {
            let owner = program.types.format(type, symbols: program.symbols)
            throw EvalSignal.fail(
                tag: .typeMismatch,
                message: "`\(f.name)` of `\(owner)` is not `comptime`, so neither it nor its operator may be used at compile time (§10)",
                span: span)
        }
        var outs: [String: ComptimeValue] = [:]
        return try run(
            found.0, substitution: found.1, selfType: type, receiver: receiver,
            arguments: Dictionary(uniqueKeysWithValues: arguments.enumerated().map { ($0.offset, $0.element) }),
            label: frame.instantiationLabel, span: span, writtenBack: [], into: &outs)
    }

    /// `a == b`: a call of `eq` where the type writes one, and else part by part.
    private func equal(_ a: ComptimeValue, _ b: ComptimeValue, frame: EvalFrame, span: SourceSpan) throws -> Bool {
        try tick(at: span, frame: frame)
        func all(_ x: [ComptimeValue], _ y: [ComptimeValue]) throws -> Bool {
            guard x.count == y.count else { return false }
            for (l, r) in zip(x, y) where !(try equal(l, r, frame: frame, span: span)) { return false }
            return true
        }
        let protocolSym = program.symbols.eqProtoSym
        switch (a, b) {
        case (.optional(_, let x), .optional(_, let y)):
            guard let x, let y else { return x == nil && y == nil }
            return try equal(x.value, y.value, frame: frame, span: span)
        case (.optional(_, let held), _):
            return try held.map { try equal($0.value, b, frame: frame, span: span) } ?? false
        case (_, .optional):
            return try equal(b, a, frame: frame, span: span)
        case (.struct(let type, let x), .struct(_, let y)):
            if let found = writtenMethod("eq", of: protocolSym, on: type) {
                return try callWritten(found, on: type, receiver: a, arguments: [b], frame: frame, span: span) == .bool(true)
            }
            let names = fieldNames(type) ?? x.keys.sorted()
            return try all(names.compactMap { x[$0] }, names.compactMap { y[$0] })
        case (.enum(let left, let c1, let p1), .enum(let right, let c2, let p2)):
            let type = nominal(left) != nil ? left : right
            if let found = writtenMethod("eq", of: protocolSym, on: type) {
                return try callWritten(found, on: type, receiver: a, arguments: [b], frame: frame, span: span) == .bool(true)
            }
            return try c1 == c2 && all(p1, p2)
        case (.array(_, let x), .array(_, let y)):
            return try all(x, y)
        case (.tuple(let x), .tuple(let y)):
            return try all(x, y)
        default:
            return valuesEqual(a, b)
        }
    }

    private func fieldNames(_ type: TypeID) -> [String]? {
        guard let (symbol, _) = nominal(type), case .struct(let s) = program.symbols[symbol] else { return nil }
        return s.fields.map(\.name)
    }

    /// Below zero, zero or above, as `compare` gives it (§10 for the provided one).
    private func compare(_ a: ComptimeValue, _ b: ComptimeValue, frame: EvalFrame, span: SourceSpan) throws -> Int {
        try tick(at: span, frame: frame)
        func parts(_ x: [ComptimeValue], _ y: [ComptimeValue]) throws -> Int {
            for (l, r) in zip(x, y) {
                let order = try compare(l, r, frame: frame, span: span)
                if order != 0 { return order }
            }
            return 0
        }
        /// The written `compare`'s answer, as a number.
        func written(_ type: TypeID) throws -> Int? {
            guard let found = writtenMethod("compare", of: program.symbols.ordProtoSym, on: type) else { return nil }
            guard case .enum(_, let name, _) = try callWritten(
                found, on: type, receiver: a, arguments: [b], frame: frame, span: span) else { return 0 }
            return name == "less" ? -1 : name == "greater" ? 1 : 0
        }
        switch (a, b) {
        case (.bool(let x), .bool(let y)):
            return x == y ? 0 : y ? -1 : 1
        case (.int(let x), .int(let y)):
            return x.compare(to: y)
        case (.float32(let x), .float32(let y)):
            let (l, r) = (Float(bitPattern: x), Float(bitPattern: y))
            return l < r ? -1 : r < l ? 1 : 0
        case (.float64(let x), .float64(let y)):
            let (l, r) = (Double(bitPattern: x), Double(bitPattern: y))
            return l < r ? -1 : r < l ? 1 : 0
        case (.string(let x), .string(let y)):
            return x.utf8.lexicographicallyPrecedes(y.utf8) ? -1 : x.utf8.elementsEqual(y.utf8) ? 0 : 1
        case (.struct(let type, let x), .struct(_, let y)):
            if let order = try written(type) { return order }
            let names = fieldNames(type) ?? []
            return try parts(names.compactMap { x[$0] }, names.compactMap { y[$0] })
        case (.enum(let left, let c1, let p1), .enum(let right, let c2, let p2)):
            let type = nominal(left) != nil ? left : right
            if let order = try written(type) { return order }
            if c1 == c2 { return try parts(p1, p2) }
            guard let (symbol, _) = nominal(type), case .enum(let e) = program.symbols[symbol] else { break }
            // Cases rank by raw value if they have one, and else in the order declared.
            if let raw = e.rawType, case .int(let x) = try rawValue(of: c1, in: e, raw),
               case .int(let y) = try rawValue(of: c2, in: e, raw) {
                if x.isSigned && (x.hi >> 63) != (y.hi >> 63) { return x.hi >> 63 == 1 ? -1 : 1 }
                return (x.hi, x.lo) < (y.hi, y.lo) ? -1 : 1
            }
            func rank(_ name: String) -> Int { e.cases.firstIndex { $0.name == name } ?? 0 }
            return rank(c1) < rank(c2) ? -1 : 1
        default:
            break
        }
        throw EvalSignal.fail(tag: .comptimeAssert, message: "these values cannot be ordered at compile time", span: span)
    }

    private func clone(_ value: ComptimeValue, frame: EvalFrame, span: SourceSpan) throws -> ComptimeValue {
        try tick(at: span, frame: frame)
        func each(_ parts: [ComptimeValue]) throws -> [ComptimeValue] {
            try parts.map { try clone($0, frame: frame, span: span) }
        }
        let protocolSym = program.symbols.cloneProtoSym
        switch value {
        case .struct(let type, let fields):
            if let found = writtenMethod("clone", of: protocolSym, on: type) {
                return try callWritten(found, on: type, receiver: value, arguments: [], frame: frame, span: span)
            }
            return made(.struct(typeID: type, fields: try fields.mapValues { try clone($0, frame: frame, span: span) }), of: type)
        case .enum(let type, let name, let payloads):
            if let found = writtenMethod("clone", of: protocolSym, on: type) {
                return try callWritten(found, on: type, receiver: value, arguments: [], frame: frame, span: span)
            }
            return made(.enum(typeID: type, caseName: name, payloads: try each(payloads)), of: type)
        case .array(let element, let elements):
            return .array(elementType: element, elements: try each(elements))
        case .tuple(let elements):
            return .tuple(try each(elements))
        default:
            return value
        }
    }

    private func valuesEqual(_ a: ComptimeValue, _ b: ComptimeValue) -> Bool {
        switch (a, b) {
        case (.optional(_, let held), .string), (.optional(_, let held), .int), (.optional(_, let held), .bool):
            return held.map { valuesEqual($0.value, b) } ?? false
        case (.string, .optional), (.int, .optional), (.bool, .optional):
            return valuesEqual(b, a)
        case (.int(let x), .int(let y)):
            return x.lo == y.lo && x.hi == y.hi && x.isNegative == y.isNegative
        // By bytes, not as Unicode says two texts are the same.
        case (.string(let x), .string(let y)):
            return x.utf8.elementsEqual(y.utf8)
        case (.float32(let x), .float32(let y)):
            return Float(bitPattern: x) == Float(bitPattern: y)
        case (.float64(let x), .float64(let y)):
            return Double(bitPattern: x) == Double(bitPattern: y)
        case (.enum(_, let c1, let p1), .enum(_, let c2, let p2)):
            guard c1 == c2 && p1.count == p2.count else { return false }
            return zip(p1, p2).allSatisfy { valuesEqual($0, $1) }
        default:
            return a == b
        }
    }

    private func evalBitCast(_ value: ComptimeValue, to dstTy: TypeID, span: SourceSpan) throws -> ComptimeValue {
        let ptrBits = layout.target.pointerBits
        if case .primitive(let p) = program.types[dstTy] {
            let width = TargetInt.width(of: p, pointerBits: ptrBits)
            switch value {
            case .int(let ti) where p.isInteger && ti.bitWidth == width:
                return .int(TargetInt(lo: ti.lo, hi: ti.hi, kind: p, pointerBits: ptrBits))
            case .int(let ti) where p == .float32 && ti.bitWidth == 32:
                return .float32(UInt32(truncatingIfNeeded: ti.lo))
            case .int(let ti) where p == .float64 && ti.bitWidth == 64:
                return .float64(ti.lo)
            case .float32(let bits) where p.isInteger && width == 32:
                return .int(TargetInt(unsigned: UInt64(bits), kind: p, pointerBits: ptrBits))
            case .float64(let bits) where p.isInteger && width == 64:
                return .int(TargetInt(unsigned: bits, kind: p, pointerBits: ptrBits))
            case .float32 where p == .float32, .float64 where p == .float64:
                return value
            default:
                break
            }
        }
        throw unsupported("this `as`", at: span)
    }

    // MARK: - Pattern Matching

    /// `if let` and `while let`: an Optional must hold a value, which is what
    /// the pattern takes (§5.6).
    private func matchCondition(_ pattern: PatternID, _ scrutinee: ExprID, frame: EvalFrame) throws -> Bool {
        var place: Place?
        var value: ComptimeValue
        if bindsInout(pattern, frame) {
            let span = frame.ast.arena[scrutinee].span
            guard let found = try resolvePlace(scrutinee, frame: frame) else { throw unsupported("this `inout` binding", at: span) }
            place = found
            value = try load(found, at: span)
        } else {
            value = try evalExpr(scrutinee, frame: frame, expectedType: nil)
        }
        var type = staticType(of: scrutinee, frame: frame)
        if let t = type, case .optional(let inner) = program.types[t] {
            if case .optional(_, let held) = value {
                guard let held else { return false }
                value = held.value
            }
            type = inner
            place?.path.append(.unwrap)
        }
        return try matchPattern(pattern, against: value, frame: frame, bindVariables: true, type: type, place: place)
    }

    private func matchPattern(
        _ patID: PatternID,
        against value: ComptimeValue,
        frame: EvalFrame,
        bindVariables: Bool,
        type: TypeID? = nil,
        place: Place? = nil
    ) throws -> Bool {
        let pat = frame.ast.arena[patID]
        // What an Optional holds, or `nil`; any other value is held.
        var held: ComptimeValue? = value
        if case .optional(_, let box) = value { held = box?.value }
        var inner: TypeID?
        if let type, case .optional(let found) = program.types[type] { inner = found }
        func match(_ sub: PatternID, _ part: ComptimeValue, _ type: TypeID?, _ step: Place.Step) throws -> Bool {
            var at = place
            if case .optional = value { at?.path.append(.unwrap) }
            at?.path.append(step)
            return try matchPattern(sub, against: part, frame: frame, bindVariables: bindVariables, type: type, place: at)
        }
        // A constant is compared as `==` compares it (§6.2), and binds nothing.
        if case .constant(let symbol)? = program.lowering.patternReferences[frame.reading]?[patID],
           let constant = evaluateConst(symID: symbol) {
            return try equal(value, constant, frame: frame, span: pat.span)
        }
        switch pat.kind {
        case .wildcard:
            return true
        case .letBinding(let name):
            if bindVariables { frame.bind(name, value) }
            return true
        case .ident(let name):
            if bindVariables { frame.bind(name, value); return true }
            if let sym = lookupSymbol(name: name, in: frame), case .const = program.symbols[sym],
               let cv = evaluateConst(symID: sym) {
                return valuesEqual(value, cv)
            }
            return false
        case .inoutBinding(let target):
            let name: String
            switch frame.ast.arena[target].kind {
            case .ident(let n), .letBinding(let n): name = n
            default: throw unsupported("this `inout` pattern", at: pat.span)
            }
            guard let place else { throw unsupported("this `inout` binding", at: pat.span) }
            if bindVariables { frame.alias(name, place) }
            return true
        case .nilLiteral:
            return held == nil
        case .optionalSome(let sub):
            guard let held else { return false }
            return try matchPattern(sub, against: held, frame: frame, bindVariables: bindVariables, type: inner,
                                    place: place.map { var at = $0; at.path.append(.unwrap); return at })
        case .enumCase(let caseName, let subPats):
            var isCase = false
            if case .enum(let own, _, _) = value, let (symbol, _) = nominal(own),
               case .enum(let e) = program.symbols[symbol] {
                isCase = e.cases.contains { $0.name == caseName }
            }
            if inner != nil || !isCase {
                if caseName == "none", subPats.isEmpty { return held == nil }
                if caseName == "some", subPats.count == 1 {
                    guard let held else { return false }
                    return try matchPattern(subPats[0], against: held, frame: frame, bindVariables: bindVariables, type: inner,
                                            place: place.map { var at = $0; at.path.append(.unwrap); return at })
                }
            }
            guard let held, case .enum(let own, let vCase, let payloads) = held else {
                if held == nil { return false }
                throw unsupported("this pattern", at: pat.span)
            }
            guard vCase == caseName, payloads.count == subPats.count else { return false }
            var types: [TypeID?] = payloads.map { _ in nil }
            if let (symbol, arguments) = nominal(own), case .enum(let e) = program.symbols[symbol],
               let found = e.cases.first(where: { $0.name == vCase }), found.payloads.count == types.count {
                let subst = program.rules.buildSubstitution(params: e.genericParams, args: arguments)
                types = found.payloads.map { program.rules.substitute($0.type, with: subst) }
            }
            for (i, sub) in subPats.enumerated() where !(try match(sub, payloads[i], types[i], .payload(i))) { return false }
            return true
        default:
            break
        }
        // The rest take what the Optional holds.
        guard let held else { return false }
        switch pat.kind {
        case .floatLiteral(let text):
            // As `==` compares them: a `NaN` matches nothing, and `-0.0` is `0.0`.
            let written = text.filter { $0 != "_" }
            if case .float32(let bits) = held, let wanted = Float(written) { return Float(bitPattern: bits) == wanted }
            if case .float64(let bits) = held, let wanted = Double(written) { return Double(bitPattern: bits) == wanted }
        case .boolLiteral(let b):
            if case .bool(let v) = held { return v == b }
        case .intLiteral(let text, let isNeg):
            if case .int(let ti) = held {
                let full = isNeg ? "-" + text : text
                if let parsed = try? parseTargetInt(full, kind: ti.kind, span: pat.span),
                   case .int(let pti) = parsed {
                    return ti == pti
                }
                return false
            }
        case .byteCharLiteral(let raw):
            if case .int(let ti) = held { return ti.lo == UInt64(decodeBytes(raw).first ?? 0) }
        case .stringLiteral(let raw):
            if case .string(let s) = held { return s.utf8.elementsEqual(decodeStringLiteral(raw).utf8) }
        case .tuple(let subPats):
            if case .tuple(let elems) = held, elems.count == subPats.count {
                var types: [TypeID] = []
                if let type = inner ?? type, case .tuple(let found) = program.types[type] { types = found }
                for (i, sub) in subPats.enumerated() where !(try match(sub, elems[i], i < types.count ? types[i] : nil, .field(String(i)))) {
                    return false
                }
                return true
            }
        case .structPattern(_, let fields, _):
            if case .struct(let own, let valFields) = held {
                var symbolFields: [FieldInfo] = []
                var subst: [SymbolID: TypeArg] = [:]
                if let (symbol, arguments) = nominal(own), case .struct(let s) = program.symbols[symbol] {
                    symbolFields = s.fields
                    subst = program.rules.buildSubstitution(params: s.genericParams, args: arguments)
                }
                for f in fields {
                    guard let fv = valFields[f.name] else { throw unsupported("this pattern", at: pat.span) }
                    let type = symbolFields.first { $0.name == f.name }.map { program.rules.substitute($0.type, with: subst) }
                    if !(try match(f.pattern, fv, type, .field(f.name))) { return false }
                }
                return true
            }
        case .path(let path):
            if case .enum(_, let vCase, let payloads) = held, payloads.isEmpty,
               case .enumCase? = program.lowering.patternReferences[frame.reading]?[patID] {
                return vCase == path.parts.last
            }
        default:
            break
        }
        throw unsupported("this pattern", at: pat.span)
    }

    // MARK: - Reflective `derive` Expansion (§10)

    /// Where the tables are that the walk at `span` was checked with for `field`.
    func copy(for field: FieldLayout, of owner: TypeID, at span: SourceSpan) -> FileID? {
        guard case .nominal(let target, _) = program.types[owner] else { return nil }
        for (key, copies) in program.reflectiveCopies where key.target == target {
            guard let found = copies[field.declIndex], case .protocol(let proto) = program.symbols[key.protocolSym],
                  let adopted = proto.reflectiveDefaults[key.name], adopted.fileID == span.fileID,
                  let whole = program.asts[adopted.fileID]?.arena[adopted.declID].span,
                  whole.start <= span.start, span.end <= whole.end else { continue }
            return found
        }
        return nil
    }

    /// Whether `expr` is `Type.of(Self).fields`.
    func isFieldsOfSelf(_ expr: ExprID, of ast: SourceFileAST) -> Bool {
        guard case .member(let typeOf, "fields") = ast.arena[expr].kind, case .typeOf(let type) = ast.arena[typeOf].kind,
              case .named(let path, let args) = ast.arena[type].kind else { return false }
        return path.joined == "Self" && args.isEmpty
    }

    private func expandDerives() {
        for site in program.deriveSites {
            guard let targetLayout = layout.layout(of: site.targetType) else { continue }
            let fieldNames = targetLayout.fields.map(\.name)

            for protoSym in site.protocolSyms {
                guard case .protocol(let proto) = program.symbols[protoSym] else { continue }
                var methodNames: [String] = []

                if protoSym == program.symbols.eqProtoSym {
                    methodNames = ["eq"]
                } else if protoSym == program.symbols.hashProtoSym {
                    methodNames = ["hash"]
                } else if protoSym == program.symbols.cloneProtoSym {
                    methodNames = ["clone"]
                } else if protoSym == program.symbols.ordProtoSym {
                    methodNames = ["compare"]
                } else {
                    // User protocol with `comptime func` reflective defaults (§10)
                    methodNames = Array(proto.reflectiveDefaults.keys).sorted()
                }

                expandedDerives.append(ExpandedDerive(
                    targetType: site.targetType,
                    protocolSym: protoSym,
                    methodNames: methodNames,
                    fieldNames: fieldNames,
                    span: site.span
                ))
            }
        }
    }

    // MARK: - Helpers

    private func substitute(_ ty: TypeID, frame: EvalFrame) -> TypeID {
        frame.typeSubst.isEmpty ? ty : program.rules.substitute(ty, with: frame.typeSubst)
    }

    func lookupSymbol(name: String, in frame: EvalFrame) -> SymbolID? {
        if let sym = program.symbols[frame.moduleID].members[name] { return sym }
        if let sym = program.symbols[program.symbols.coreModuleID].members[name] { return sym }
        return nil
    }

    /// The callee without the type arguments written in brackets.
    private func unbracketed(_ callee: ExprID, _ frame: EvalFrame) -> ExprID {
        if case .bracketApply(let inner, _) = frame.ast.arena[callee].kind { return inner }
        return callee
    }

    private func resolveStructConstructor(calleeExpr: ExprID, frame: EvalFrame) -> SymbolID? {
        let calleeExpr = unbracketed(calleeExpr, frame)
        switch frame.ast.arena[calleeExpr].kind {
        case .ident(let name):
            if let sym = lookupSymbol(name: name, in: frame), case .struct = program.symbols[sym] {
                return sym
            }
        case .member(let baseExpr, let name):
            if let modID = moduleNamed(baseExpr, frame),
               let sym = program.symbols[modID].members[name],
               case .struct = program.symbols[sym]
            {
                return sym
            }
        default:
            break
        }
        return nil
    }

    /// The imported module `exprID` names, as `mod` or in full as `a.b` (§10).
    private func moduleNamed(_ exprID: ExprID, _ frame: EvalFrame) -> ModuleID? {
        var parts: [String] = []
        var current = exprID
        while case .member(let base, let name) = frame.ast.arena[current].kind {
            parts.append(name)
            current = base
        }
        guard case .ident(let first) = frame.ast.arena[current].kind else { return nil }
        parts.append(first)
        return program.fileImports[frame.fileID]?[parts.reversed().joined(separator: ".")]
    }

    private func resolveExprAsType(_ exprID: ExprID, frame: EvalFrame) -> TypeID {
        switch frame.ast.arena[exprID].kind {
        case .selfUpper:
            return frame.selfType ?? program.types.errorType
        case .ident(let name):
            if let prim = PrimitiveKind(rawValue: name) {
                return program.types.intern(.primitive(prim))
            }
            // Check generic type param in frame.typeSubst
            for (symID, arg) in frame.typeSubst {
                if case .genericTypeParam(let pName, _) = program.symbols[symID], pName == name,
                   case .type(let t) = arg {
                    return t
                }
            }
            if let sym = lookupSymbol(name: name, in: frame) {
                return program.types.intern(.nominal(sym, []))
            }
        case .member(let baseExpr, let member):
            if let modID = moduleNamed(baseExpr, frame),
               let sym = program.symbols[modID].members[member]
            {
                return program.types.intern(.nominal(sym, []))
            }
        default:
            break
        }
        if let ty = program.exprTypes[frame.reading]?[exprID] {
            let sub = substitute(ty, frame: frame)
            if case .metatype(let inner) = program.types[sub] { return inner }
            return sub
        }
        return program.types.errorType
    }

    private func resolveTypeExpr(_ tyExprID: TypeExprID, frame: EvalFrame) -> TypeID {
        switch frame.ast.arena[tyExprID].kind {
        case .named(let path, let gargs):
            if path.parts.count == 1 {
                let name = path.parts[0]
                if name == "Self" {
                    return frame.selfType ?? program.types.errorType
                }
                if let prim = PrimitiveKind(rawValue: name) {
                    return program.types.intern(.primitive(prim))
                }
                for (symID, arg) in frame.typeSubst {
                    if case .genericTypeParam(let pName, _) = program.symbols[symID], pName == name,
                       case .type(let t) = arg {
                        return t
                    }
                }
                if let sym = lookupSymbol(name: name, in: frame) {
                    let resolvedArgs: [TypeArg] = gargs.map { garg in
                        switch garg.kind {
                        case .type(let t): return .type(resolveTypeExpr(t, frame: frame))
                        case .expr(let e):
                            if let v = try? evalExpr(e, frame: frame, expectedType: nil), case .int(let ti) = v, let i64 = ti.asInt64 {
                                return .const(.int(i64))
                            }
                            return .const(.unevaluated("const"))
                        case .assocBinding(_, let t): return .type(resolveTypeExpr(t, frame: frame))
                        case .errorSet(let members): return .errors(resolveErrorMembers(members, frame: frame))
                        case .row, .assocRow, .assocSet: return .type(program.types.errorType)
                        }
                    }
                    return program.types.intern(.nominal(sym, resolvedArgs))
                }
            } else if let modID = program.fileImports[frame.fileID]?[path.parts.dropLast().joined(separator: ".")],
                      let sym = program.symbols[modID].members[path.parts[path.parts.count - 1]]
            {
                let resolvedArgs: [TypeArg] = gargs.map { garg in
                    switch garg.kind {
                    case .type(let t): return .type(resolveTypeExpr(t, frame: frame))
                    case .expr(let e):
                        if let v = try? evalExpr(e, frame: frame, expectedType: nil), case .int(let ti) = v, let i64 = ti.asInt64 {
                            return .const(.int(i64))
                        }
                        return .const(.unevaluated("const"))
                    case .assocBinding(_, let t): return .type(resolveTypeExpr(t, frame: frame))
                    case .errorSet(let members): return .errors(resolveErrorMembers(members, frame: frame))
                    case .row, .assocRow, .assocSet: return .type(program.types.errorType)
                    }
                }
                return program.types.intern(.nominal(sym, resolvedArgs))
            }
            return program.types.errorType
        case .optional(let inner):
            return program.types.optional(resolveTypeExpr(inner, frame: frame))
        case .tuple(let es):
            return program.types.intern(.tuple(es.map { resolveTypeExpr($0, frame: frame) }))
        case .array(let countExpr, let elemExpr):
            let elem = resolveTypeExpr(elemExpr, frame: frame)
            if let v = try? evalExpr(countExpr, frame: frame, expectedType: program.types.intType), case .int(let ti) = v, let i64 = ti.asInt64 {
                return program.types.array(element: elem, count: .int(i64))
            }
            return program.types.array(element: elem, count: .unevaluated("count"))
        case .errorSet(let members):
            return program.types.errorSet(resolveErrorMembers(members, frame: frame)) ?? program.types.neverType
        default:
            return program.types.errorType
        }
    }

    /// The members of a written error set, with a `throws E` parameter replaced
    /// by the set that stands for it.
    private func resolveErrorMembers(_ members: [TypeExprID], frame: EvalFrame) -> [TypeID] {
        let resolved = members.flatMap { member -> [TypeID] in
            if case .named(let path, _) = frame.ast.arena[member].kind, path.parts.count == 1 {
                for (symbol, argument) in frame.typeSubst {
                    if case .errors(let set) = argument, case .genericTypeParam(let name, _) = program.symbols[symbol],
                       name == path.parts[0] { return set }
                }
            }
            return [resolveTypeExpr(member, frame: frame)]
        }
        return program.types.errorMembers(program.types.errorSet(resolved))
    }

    func resolveBracketArgAsType(_ arg: BracketArg, frame: EvalFrame) -> TypeID {
        switch arg.kind {
        case .type(let t): return resolveTypeExpr(t, frame: frame)
        case .arg(let a): return resolveExprAsType(a.expr, frame: frame)
        case .assocBinding(_, let t): return resolveTypeExpr(t, frame: frame)
        case .row, .errorSet, .assocRow, .assocSet: return program.types.errorType
        }
    }

    private func resolveBracketArgAsTypeArg(_ arg: BracketArg, frame: EvalFrame) throws -> TypeArg {
        switch arg.kind {
        case .type(let t):
            return .type(resolveTypeExpr(t, frame: frame))
        case .assocBinding(_, let t):
            return .type(resolveTypeExpr(t, frame: frame))
        case .errorSet(let members):
            return .errors(resolveErrorMembers(members, frame: frame))
        case .row, .assocRow, .assocSet:
            return .type(program.types.errorType)
        case .arg(let a):
            if let val = try? evalExpr(a.expr, frame: frame, expectedType: nil) {
                switch val {
                case .int(let ti):
                    if let i64 = ti.asInt64 { return .const(.int(i64)) }
                    if let u64 = ti.asUInt64 { return .const(.uint(u64)) }
                case .bool(let b): return .const(.bool(b))
                case .typeValue(let t): return .type(t)
                default: break
                }
            }
            return .type(resolveExprAsType(a.expr, frame: frame))
        }
    }

    private func floatKind(_ typeID: TypeID?) -> PrimitiveKind? {
        guard let typeID else { return nil }
        if case .optional(let inner) = program.types[typeID] { return floatKind(inner) }
        if case .primitive(let p) = program.types[typeID], p == .float32 || p == .float64 { return p }
        return nil
    }

    private func parseFloat(_ text: String, _ kind: PrimitiveKind, negated: Bool, span: SourceSpan) throws -> ComptimeValue {
        var digits = Substring(text.filter { $0 != "_" })
        var radix: Int?
        for (prefix, base) in [("0x", 16), ("0o", 8), ("0b", 2)] where digits.lowercased().hasPrefix(prefix) {
            radix = base
            digits = digits.dropFirst(2)
        }
        let written = radix.map { base in UInt64(digits, radix: base).map(String.init) } ?? String(digits)
        let sign = negated ? "-" : ""
        if let written {
            if kind == .float32, let f = Float(sign + written) { return .float32(f.bitPattern) }
            if kind == .float64, let d = Double(sign + written) { return .float64(d.bitPattern) }
        }
        throw EvalSignal.fail(tag: .comptimeAssert, message: "invalid \(kind.rawValue) literal `\(text)`", span: span)
    }

    private func resolveIntKind(from typeID: TypeID?) -> PrimitiveKind {
        if let t = typeID {
            if case .optional(let inner) = program.types[t] { return resolveIntKind(from: inner) }
            if case .primitive(let p) = program.types[t], p.isInteger { return p }
        }
        return .int
    }

    private func inferRhsType(lhsVal: ComptimeValue, fallback: TypeID?) -> TypeID? {
        if case .int(let ti) = lhsVal {
            return program.types.intern(.primitive(ti.kind))
        }
        return fallback
    }

    private func constArgToValue(_ cv: ConstArgValue, expectedType: TypeID) -> ComptimeValue {
        let ptrBits = layout.target.pointerBits
        switch cv {
        case .int(let i):
            let kind = resolveIntKind(from: expectedType)
            return .int(TargetInt(signed: i, kind: kind, pointerBits: ptrBits))
        case .uint(let u):
            let kind = resolveIntKind(from: expectedType)
            return .int(TargetInt(unsigned: u, kind: kind, pointerBits: ptrBits))
        case .wide(let high, let low):
            let kind = resolveIntKind(from: expectedType)
            return .int(TargetInt(lo: low, hi: high, kind: kind, pointerBits: ptrBits))
        case .bool(let b):
            return .bool(b)
        case .list(let values):
            var element = program.types.intType
            if case .array(let held, _) = program.types[expectedType] { element = held }
            return .array(elementType: element, elements: values.map { constArgToValue($0, expectedType: element) })
        case .string(let bytes):
            return .string(String(decoding: bytes, as: UTF8.self))
        case .param, .op, .unevaluated:
            return .unit
        }
    }

    private func parseTargetInt(_ text: String, kind: PrimitiveKind, span: SourceSpan) throws -> ComptimeValue {
        let ptrBits = layout.target.pointerBits
        let cleaned = text.replacingOccurrences(of: "_", with: "")
        let isNeg = cleaned.hasPrefix("-")
        let body = isNeg ? String(cleaned.dropFirst()) : cleaned

        let radix: Int
        let digits: String
        if body.hasPrefix("0x") || body.hasPrefix("0X") { radix = 16; digits = String(body.dropFirst(2)) }
        else if body.hasPrefix("0o") || body.hasPrefix("0O") { radix = 8; digits = String(body.dropFirst(2)) }
        else if body.hasPrefix("0b") || body.hasPrefix("0B") { radix = 2; digits = String(body.dropFirst(2)) }
        else { radix = 10; digits = body }

        if isNeg {
            guard kind.isSignedInteger else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "negative literal `\(text)` out of range for unsigned `\(kind.rawValue)`", span: span)
            }
            guard let (magLo, magHi) = parseUnsigned128(digits, radix: radix) else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "integer literal `\(text)` out of range for `\(kind.rawValue)`", span: span)
            }
            let minV = TargetInt.minValue(kind: kind, pointerBits: ptrBits)
            // Compute two's-complement negation of magnitude
            let (negLo, c1) = (~magLo).addingReportingOverflow(1)
            let negHi = (~magHi) &+ (c1 ? 1 : 0)
            let ti = TargetInt(lo: negLo, hi: negHi, kind: kind, pointerBits: ptrBits)
            if ti.lo != negLo || ti.hi != negHi {
                // Allow exact MIN value
                if !(magLo == minV.lo && (kind == .int128 ? magHi == (1 << 63) : magHi == 0)) {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "integer literal `\(text)` out of range for `\(kind.rawValue)`", span: span)
                }
            }
            return .int(ti)
        } else {
            guard let (uLo, uHi) = parseUnsigned128(digits, radix: radix) else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "integer literal `\(text)` out of range for `\(kind.rawValue)`", span: span)
            }
            let ti = TargetInt(lo: uLo, hi: uHi, kind: kind, pointerBits: ptrBits)
            if ti.isNegative || ti.lo != uLo || ti.hi != uHi {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "integer literal `\(text)` out of range for `\(kind.rawValue)`", span: span)
            }
            return .int(ti)
        }
    }

    private func parseUnsigned128(_ digits: String, radix: Int) -> (UInt64, UInt64)? {
        guard !digits.isEmpty else { return nil }
        var lo: UInt64 = 0
        var hi: UInt64 = 0
        let base = UInt64(radix)
        for ch in digits {
            guard let d = Int(String(ch), radix: radix) else { return nil }
            let (pHi, pLo) = lo.multipliedFullWidth(by: base)
            let (hiMul, ovf1) = hi.multipliedReportingOverflow(by: base)
            let (hiSum, ovf2) = hiMul.addingReportingOverflow(pHi)
            let (newLo, carry) = pLo.addingReportingOverflow(UInt64(d))
            let (newHi, ovf3) = hiSum.addingReportingOverflow(carry ? 1 : 0)
            if ovf1 || ovf2 || ovf3 { return nil }
            lo = newLo
            hi = newHi
        }
        return (lo, hi)
    }

    /// The bytes of `b"…"` or `b'…'`, where `\xNN` is the byte itself.
    private func decodeBytes(_ raw: String) -> [UInt8] {
        decodeStringLiteral(raw).unicodeScalars.flatMap { scalar -> [UInt8] in
            raw.contains("\\x") && scalar.value < 256 ? [UInt8(scalar.value)] : Array(String(scalar).utf8)
        }
    }

    private func decodeStringLiteral(_ raw: String) -> String {
        var s = raw
        if s.hasPrefix("b\"") && s.hasSuffix("\"") {
            s = String(s.dropFirst(2).dropLast())
        } else if s.hasPrefix("b'") && s.hasSuffix("'") {
            s = String(s.dropFirst(2).dropLast())
        } else if s.hasPrefix("\"") && s.hasSuffix("\"") {
            s = String(s.dropFirst().dropLast())
        }
        var out = ""
        var i = s.startIndex
        while i < s.endIndex {
            let ch = s[i]
            if ch == "\\" {
                let next = s.index(after: i)
                if next < s.endIndex {
                    switch s[next] {
                    case "n": out.append("\n"); i = s.index(after: next); continue
                    case "r": out.append("\r"); i = s.index(after: next); continue
                    case "t": out.append("\t"); i = s.index(after: next); continue
                    case "0": out.append("\0"); i = s.index(after: next); continue
                    case "\\": out.append("\\"); i = s.index(after: next); continue
                    case "\"": out.append("\""); i = s.index(after: next); continue
                    case "'": out.append("'"); i = s.index(after: next); continue
                    case "x":
                        let h1 = s.index(after: next)
                        if h1 < s.endIndex {
                            let h2 = s.index(after: h1)
                            if h2 < s.endIndex {
                                let end = s.index(after: h2)
                                if let byte = UInt32(s[h1..<end], radix: 16), let scalar = Unicode.Scalar(byte) {
                                    out.append(Character(scalar))
                                    i = end
                                    continue
                                }
                            }
                        }
                    case "u":
                        let brace = s.index(after: next)
                        if brace < s.endIndex && s[brace] == "{",
                           let close = s[brace...].firstIndex(of: "}")
                        {
                            let hexStart = s.index(after: brace)
                            if let code = UInt32(s[hexStart..<close], radix: 16), let scalar = Unicode.Scalar(code) {
                                out.append(Character(scalar))
                                i = s.index(after: close)
                                continue
                            }
                        }
                    default:
                        out.append(s[next]); i = s.index(after: next); continue
                    }
                }
            }
            out.append(ch)
            i = s.index(after: i)
        }
        return out
    }

    private func formatTypeArg(_ arg: TypeArg) -> String {
        switch arg {
        case .type(let t): return program.types.format(t, symbols: program.symbols)
        case .row(let r):
            return "using (" + r.map { program.types.format($0.cap, symbols: program.symbols) }.joined(separator: ", ") + ")"
        case .pin(let n, let value):
            return "\(n) = \(formatTypeArg(value))"
        case .errors(let es):
            return "throws (" + es.map { program.types.format($0, symbols: program.symbols) }.joined(separator: " | ") + ")"
        case .const(let c):
            switch c {
            case .int(let i): return "\(i)"
            case .uint(let u): return "\(u)"
            case .bool(let b): return "\(b)"
            case .param(let s): return program.symbols.name(of: s)
            case .unevaluated(let s): return s
            case .string: return c.description
            case .list, .op, .wide: return c.description
            }
        }
    }
}
