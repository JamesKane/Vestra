import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax

/// A construct that code generation does not handle yet.
struct Unlowered: Error {
    let span: SourceSpan
    let what: String
}

/// Lowers a checked program to MIR, one instance at a time (§9.2). It runs only
/// when every check has passed, and reads what the checker recorded.
public final class MIRLowering {
    /// What a generic body's parameters are in one instance (§9.2).
    typealias Arguments = [SymbolID: TypeArg]

    enum InstanceKey: Hashable {
        case function(SymbolID, Arguments)
        case deinitBody(SymbolID, Arguments)
        case dropGlue(TypeID)
        case comparison(BinaryOp, TypeID)
        case clone(TypeID)
        case hash(TypeID, hasher: TypeID)
        /// A closure's body, with or without the address of its captures.
        case closure(FileID, ExprID, Arguments, environment: Bool)
        /// The signature of calls through values of a function type.
        case shape(TypeID, environment: Bool)
        case adapter(Adapter)
        case witness(Witness)
        /// The signature of a requirement as a method table holds it.
        case requirement(SymbolID, TypeID)
        /// `access` of a `@thread_local static`, given a function of the type.
        case threadAccess(SymbolID, TypeID)
        /// Where this thread's instance of a `@thread_local static` is, for other
        /// images than that which has it (§13.1).
        case threadAddress(SymbolID)
        /// A fiber operation; `body` is the closure's type where it has one.
        case fiber(FiberOperation, body: TypeID)
    }

    let program: TypedProgram
    public let properties: TypeProperties
    let diagnostics: DiagnosticEngine
    var out = MIRProgram()
    /// What each instance of a written body was made from.
    public enum Origin: Hashable, Sendable {
        case function(SymbolID)
        case deinitBody(SymbolID)
    }
    var staticIDs: [SymbolID: Int] = [:]
    var copiedIDs: [SymbolID: Int] = [:]
    /// The image can be loaded at any address (§13.2).
    public var positionIndependent = false
    /// The items that other images use, by the interface of their package.
    public var exported = Exports()

    public struct Exports: Sendable {
        public var functions: Set<SymbolID> = []
        public var statics: Set<SymbolID> = []
        public var deinits: Set<SymbolID> = []
        public init() {}
        public var isEmpty: Bool { functions.isEmpty && statics.isEmpty && deinits.isEmpty }
    }

    /// Whether this is one of several images of Vestra (§13.1), which agree on
    /// the names of what they share.
    public var isOneOfSeveral = false
    /// Where each closure type's literal is.
    lazy var closureLiterals: [TypeID: (file: FileID, expr: ExprID)] = findClosureLiterals()
    /// What a closure type made for an instance was made from.
    var closureInstances: [TypeID: (origin: TypeID, arguments: Arguments)] = [:]
    var closureTypes: [ClosureKey: TypeID] = [:]
    var tableIDs: [TableKey: Int] = [:]
    /// The signature of a closure literal written as an argument.
    var literalSignatures: [LiteralKey: TypeID] = [:]
    /// The parts that a borrowing closure is given of a variable of which the
    /// closure around it holds no more, with their types.
    /// Whether a borrowing closure was given the receiver where it was written.
    var receiverPassed: [LiteralKey: Bool] = [:]
    /// `moved` is for a part that a closure which runs once owns.
    var closureParts: [LiteralKey: [BindingID: [(path: [CaptureStep], type: TypeID, moved: Bool)]]] = [:]
    lazy var evaluator = ComptimeEvaluator(program: program, diagnostics: diagnostics)
    /// For what is worked out early only where it can be: what it cannot do is
    /// done at run time instead, and nothing is said of it.
    lazy var trialEvaluator = ComptimeEvaluator(program: program, diagnostics: DiagnosticEngine())
    public private(set) var origins: [InstanceID: Origin] = [:]
    public private(set) var arguments: [InstanceID: [SymbolID: TypeArg]] = [:]
    private var instances: [InstanceKey: InstanceID] = [:]
    private var pending: [(InstanceKey, InstanceID)] = []

    /// Where each function and each `deinit` is written.
    var bodies: [SymbolID: (file: FileID, decl: FuncDecl)] = [:]
    var deinits: [SymbolID: (file: FileID, body: Block, attributes: [Attribute], span: SourceSpan)] = [:]

    public init(program: TypedProgram, diagnostics: DiagnosticEngine) {
        self.program = program
        self.properties = TypeProperties(program: program)
        self.diagnostics = diagnostics
        index()
    }

    private func index() {
        for file in program.fileOrder {
            guard let ast = program.asts[file], let symbolsOfFile = program.declSymbols[file] else { continue }
            func function(_ id: DeclID) {
                if case .function(let decl) = ast.arena.decls[Int(id.rawValue)].kind, let symbol = symbolsOfFile[id] {
                    bodies[symbol] = (file, decl)
                }
            }
            for id in ast.declarations {
                switch ast.arena.decls[Int(id.rawValue)].kind {
                case .function:
                    function(id)
                case .struct(let s):
                    for member in s.members {
                        if case .decl(let m) = member { function(m) }
                        if case .deinit(let attributes, _, let body, let span) = member, let owner = symbolsOfFile[id] {
                            deinits[owner] = (file, body, attributes, span)
                        }
                    }
                case .enum(let e):
                    for member in e.members {
                        if case .decl(let m) = member { function(m) }
                        if case .deinit(let attributes, _, let body, let span) = member, let owner = symbolsOfFile[id] {
                            deinits[owner] = (file, body, attributes, span)
                        }
                    }
                case .extension(let e):
                    for member in e.members { if case .decl(let m) = member { function(m) } }
                // A reflective default is the one body a protocol has (§10).
                case .protocol(let p):
                    for member in p.members { if case .decl(let m) = member { function(m) } }
                default:
                    break
                }
            }
        }
    }

    /// Where lowering gave up on instances without end.
    private var endless: SourceSpan?
    /// How many types one type of an instance may be written with.
    private static let largestInstance = 100_000
    private static let endlessMessage = "this needs instances at larger and larger arguments, without end (§7.2)"

    /// The instance whose body is being lowered, and which body asked for each.
    private var current: InstanceID?
    private var parents: [InstanceID: InstanceID] = [:]
    private var closures: Set<InstanceID> = []
    private var instanceCounts: [SymbolID: Int] = [:]
    private var extents: [TypeID: (depth: Int, size: Int)] = [:]

    /// §7.2: instances at ever larger arguments never end. What the checker does
    /// not see that way, a table, a closure or a `deinit` may. Where `key` is one
    /// such, the instance to stand for it while lowering stops.
    private func runaway(_ key: InstanceKey, at span: SourceSpan) -> InstanceID? {
        let symbol: SymbolID
        let found: [SymbolID: TypeArg]
        switch key {
        case .function(let s, let a), .deinitBody(let s, let a): (symbol, found) = (s, a)
        default: return nil
        }
        guard !found.isEmpty else { return nil }
        // The same function, however far back along the chain that asked.
        var chain = 0
        var nearest: InstanceID?
        var step = current
        var sizes: [Int] = [largest(found)]
        while let id = step {
            sizes.append(largest(arguments[id] ?? [:]))
            if case .function(let s)? = origins[id], s == symbol { chain += 1; nearest = nearest ?? id }
            if case .deinitBody(let s)? = origins[id], s == symbol { chain += 1; nearest = nearest ?? id }
            step = parents[id]
        }
        instanceCounts[symbol, default: 0] += 1
        let size = sizes[0]
        let tooLarge = size > 10_000 || found.values.contains {
            guard case .type(let type) = $0 else { return false }
            return extent(of: type).depth > 64
        }
        // How often the chain, from its root to here, made the types larger.
        var growth = 0
        var most = 0
        for one in sizes.reversed() {
            if one > most {
                if most > 0 { growth += 1 }
                most = one
            }
        }
        // Without a chain, however large or however many, the instances end: a
        // large type handed on unchanged is not growth.
        let growing = tooLarge && (chain >= 8 || growth >= 3 || size >= 1_000_000)
        // A type of this size is written by sharing its parts, and no name can be
        // given to it. Where no function has come round yet, as in a long ring of
        // them through tables, there is nothing to stand in: lowering stops after
        // the body in hand.
        if size >= Self.largestInstance && nearest == nil { endless = span }
        guard chain >= 64 || growing || chain >= 8 && instanceCounts[symbol, default: 0] > 4096 else { return nil }
        // The same function, so of the same shape, stands in while lowering stops.
        return nearest
    }

    private func largest(_ arguments: [SymbolID: TypeArg]) -> Int {
        arguments.values.reduce(0) {
            guard case .type(let type) = $1 else { return $0 }
            return max($0, extent(of: type).size)
        }
    }

    /// How deep a type nests and how many types it is written with, each counted
    /// once however often it is repeated.
    private func extent(of type: TypeID) -> (depth: Int, size: Int) {
        if let known = extents[type] { return known }
        extents[type] = (1, 1)
        let parts: [TypeID]
        switch program.types[type] {
        case .optional(let inner): parts = [inner]
        case .array(let element, _): parts = [element]
        case .tuple(let elements): parts = elements
        case .nominal(_, let args): parts = args.compactMap { if case .type(let t) = $0 { return t } else { return nil } }
        case .function(_, _, _, _, let params, _, let thrown, let result):
            parts = params.map(\.type) + [result] + (thrown.map { [$0] } ?? [])
        case .errorSet(let members): parts = Array(members)
        default: parts = []
        }
        var result = (depth: 1, size: 1)
        for part in parts {
            let inner = extent(of: part)
            result = (max(result.depth, inner.depth + 1), min(result.size + inner.size, 1_000_000))
        }
        extents[type] = result
        return result
    }

    /// §10: a `comptime` block in a generic body runs for every instantiation.
    /// The instances are those that lowering found, so `lower` comes first.
    public func checkInstances(into found: DiagnosticEngine) {
        if let endless, found !== diagnostics { found.error(.typeMismatch, Self.endlessMessage, at: endless) }
        checkThreadbound(into: found)
        let evaluator = ComptimeEvaluator(program: program, diagnostics: found)
        for (id, origin) in origins.sorted(by: { $0.key < $1.key }) {
            guard let substitution = arguments[id], !substitution.isEmpty else { continue }
            switch origin {
            case .function(let symbol):
                guard let (file, decl) = bodies[symbol], let body = decl.body else { continue }
                var given = ""
                if case .func(let f) = program.symbols[symbol] {
                    let types = f.genericParams.compactMap { param -> String? in
                        if case .type(let type)? = substitution[param.symbol] { return program.types.format(type, symbols: program.symbols) }
                        return nil
                    }
                    if !types.isEmpty { given = "[\(types.joined(separator: ", "))]" }
                }
                evaluator.runInstance(of: body, in: file, typeSubst: substitution, label: path(symbol) + given)
            case .deinitBody(let owner):
                guard let (file, body, _, _) = deinits[owner] else { continue }
                evaluator.runInstance(of: body, in: file, typeSubst: substitution, label: "\(path(owner)).deinit")
            default:
                continue
            }
        }
    }

    /// §12.7: what a function holds across a suspension may be abstract, and a
    /// table or a bound reaches it without a call that names its arguments.
    private func checkThreadbound(into found: DiagnosticEngine) {
        // An instance whose rows leave it nothing to suspend with holds nothing
        // across, unless a closure it makes does: the checker counts that too.
        var suspending: Set<InstanceID> = []
        for (id, function) in out.functions.enumerated() where function.suspendLocal != nil {
            var step = id
            while suspending.insert(step).inserted, closures.contains(step), let parent = parents[step] { step = parent }
        }
        for (id, origin) in origins.sorted(by: { $0.key < $1.key }) {
            guard case .function(let symbol) = origin, let substitution = arguments[id], !substitution.isEmpty,
                  let held = program.threadboundObligations[symbol],
                  suspending.contains(id) else { continue }
            // Where only a closure suspends, what the function's own frame holds is not held across.
            let idle = out.functions[id].suspendLocal == nil ? program.threadboundOwnOnly[symbol] ?? [] : []
            for abstract in held.subtracting(idle).sorted(by: { $0.rawValue < $1.rawValue }) {
                let type = program.rules.substitute(abstract, with: substitution)
                guard program.rules.isThreadbound(type) else { continue }
                found.error(
                    .threadboundSuspend,
                    "`\(program.types.format(type, symbols: program.symbols))` is `@threadbound`, and `\(path(symbol))` holds it across a suspending call (§12.7)",
                    at: out.functions[id].span)
                return
            }
        }
    }

    /// Lowers the roots and whatever they reach. `main` is a function of the
    /// program, where it starts.
    public func lower(files: [FileID], main: SymbolID?) -> MIRProgram {
        if let main { out.main = instance(.function(main, [:]), span: span(of: main)) }
        let files = files.filter { program.asts[$0]?.isInterface != true }
        let roots = bodies.filter { files.contains($0.value.file) }.keys.sorted { $0.rawValue < $1.rawValue }
        for symbol in roots {
            guard case .func(let f) = program.symbols[symbol], !isGeneric(f), !f.isComptime else { continue }
            let id = instance(.function(symbol, [:]), span: f.span)
            if f.attributes.contains(where: { $0.name == "panic_handler" }) { out.panicHandler = id }
        }
        // Who uses such a type destroys it with this, whether it is ever done here.
        for owner in exported.deinits.sorted(by: { $0.rawValue < $1.rawValue }) {
            guard let found = deinits[owner], files.contains(found.file) else { continue }
            _ = instance(.deinitBody(owner, [:]), span: found.span)
        }
        for symbol in exported.statics.sorted(by: { $0.rawValue < $1.rawValue }) {
            guard case .staticVar(let s) = program.symbols[symbol], s.isThreadLocal, files.contains(s.declFileID) else { continue }
            _ = instance(.threadAddress(symbol), span: s.span)
        }
        for file in files {
            for (declID, symbol) in (program.declSymbols[file] ?? [:]).sorted(by: { $0.key.rawValue < $1.key.rawValue }) {
                guard let ast = program.asts[file], case .static(let decl) = ast.arena.decls[Int(declID.rawValue)].kind else { continue }
                do {
                    _ = try staticID(symbol, span: decl.span)
                } catch let error as Unlowered {
                    diagnostics.error(.unimplemented, "code generation does not yet handle \(error.what)", at: error.span)
                } catch {
                    diagnostics.error(.unimplemented, "code generation failed: \(error)")
                }
            }
        }
        for file in files {
            guard let ast = program.asts[file] else { continue }
            for declID in ast.declarations {
                guard case .moduleAsm(let stmt) = ast.arena.decls[Int(declID.rawValue)].kind else { continue }
                do {
                    try moduleAssembly(stmt, in: file)
                } catch let error as Unlowered {
                    diagnostics.error(.unimplemented, "code generation does not yet handle \(error.what)", at: error.span)
                } catch {
                    diagnostics.error(.unimplemented, "code generation failed: \(error)")
                }
            }
        }
        while let (key, id) = pending.popLast() {
            current = id
            do {
                switch key {
                case .function(let symbol, let arguments): try lowerFunction(symbol, id, arguments)
                case .deinitBody(let owner, let arguments): try lowerDeinit(owner, id, arguments)
                case .dropGlue(let type): lowerGlue(type, id)
                case .comparison(let op, let type): try lowerComparison(op, type, id)
                case .clone(let type): try lowerClone(type, id)
                case .hash(let type, let hasher): try lowerHash(type, hasher: hasher, id)
                case .closure(let file, let expr, let arguments, _): try lowerClosureBody(file, expr, id, arguments)
                case .adapter(let adapter): try lowerAdapter(adapter, id)
                case .threadAccess(let symbol, let type): try lowerThreadAccess(symbol, type, id)
                case .threadAddress(let symbol): try lowerThreadAddress(symbol, id)
                case .witness(let witness): try lowerWitness(witness, id)
                // A signature has no body.
                case .shape, .requirement, .fiber: break
                }
                requireConcrete(id)
            } catch let error as Unlowered {
                diagnostics.error(.unimplemented, "code generation does not yet handle \(error.what)", at: error.span)
            } catch {
                diagnostics.error(.unimplemented, "code generation failed: \(error)")
            }
            if let endless {
                diagnostics.error(.typeMismatch, Self.endlessMessage, at: endless)
                pending.removeAll()
                return out
            }
        }
        if let endless { diagnostics.error(.typeMismatch, Self.endlessMessage, at: endless) }
        // What the checker found a budget for, in every instance of it.
        for obligation in program.budgetObligations {
            for (id, origin) in origins.sorted(by: { $0.key < $1.key }) {
                guard case .function(let symbol) = origin, case .func(let f) = program.symbols[symbol],
                      f.span == obligation.function, out.functions[id].suspendLocal != nil,
                      !out.functions[id].blocks.isEmpty || out.functions[id].isImported else { continue }
                out.budgets.append(BudgetCheck(instance: id, bytes: obligation.bytes, span: f.span))
            }
        }
        // Once every callee's parameters are known.
        for function in out.functions { requireKnownNeeds(function) }
        return out
    }

    /// The need of a suspending function reached through a table or an `fn` is
    /// not computed yet (§12.7), and each other call's need must be told.
    private func requireKnownNeeds(_ function: MIRFunction) {
        guard function.suspendLocal != nil else { return }
        let needs = SuspendingValues(function, functions: out.functions, properties: properties)
        for block in function.blocks {
            for (statement, span) in block.statements {
                guard case .call(let call, _) = statement, out.functions[call.callee].fiber == nil,
                      out.functions[call.callee].suspendLocal != nil, needs.need(of: call) == nil else { continue }
                diagnostics.error(
                    .unimplemented, "code generation does not yet handle the stack need of this call", at: span)
            }
        }
    }

    /// A type that the checker's record leaves open, such as that of a `nil`
    /// given to a generic construction, cannot be lowered.
    private func requireConcrete(_ id: InstanceID) {
        let verifier = MIRVerifier(properties: properties)
        let function = out.functions[id]
        guard !function.blocks.isEmpty,
              let open = function.locals.first(where: { !verifier.isConcrete($0.type.type) }) else { return }
        diagnostics.error(
            .unimplemented,
            "code generation does not yet handle the type `\(program.types.format(open.type.type, symbols: program.symbols))` here",
            at: open.span)
        // What was made of it is not MIR.
        out.functions[id].blocks = []
    }

    private func span(of symbol: SymbolID) -> SourceSpan {
        if case .func(let f) = program.symbols[symbol] { return f.span }
        return SourceSpan(fileID: program.fileOrder[0], start: 0, end: 0)
    }

    func isGeneric(_ f: FuncSymbol) -> Bool {
        if !f.genericParams.isEmpty || holdsUnboundSome(f, [:]) { return true }
        guard let owner = f.ownerType else { return false }
        switch program.symbols[owner] {
        case .struct(let s): return !s.genericParams.isEmpty
        case .enum(let e): return !e.genericParams.isEmpty
        default: return true
        }
    }

    // MARK: - Instances and signatures (§9.7)

    func instance(_ key: InstanceKey, span: SourceSpan) -> InstanceID {
        if let known = instances[key] { return known }
        // Before anything walks or names the types of an instance without end.
        if let enough = runaway(key, at: span) { endless = span; return enough }
        let id = out.functions.count
        if let current { parents[id] = current }
        if case .closure = key { closures.insert(id) }
        instances[key] = id
        switch key {
        case .function(let symbol, let found):
            origins[id] = .function(symbol)
            arguments[id] = found
        case .deinitBody(let owner, let found):
            origins[id] = .deinitBody(owner)
            arguments[id] = found
        case .closure(_, _, let found, _):
            arguments[id] = found
        case .witness(let witness):
            arguments[id] = witness.arguments
        case .dropGlue, .comparison, .clone, .hash, .shape, .adapter, .requirement, .fiber, .threadAccess, .threadAddress: break
        }
        out.functions.append(header(key, span: span))
        pending.append((key, id))
        return id
    }

    /// The function that destroys a value of `type`.
    func glue(_ type: TypeID, span: SourceSpan) -> InstanceID {
        let id = instance(.dropGlue(type), span: span)
        out.dropGlue[type] = id
        return id
    }

    private func path(_ symbol: SymbolID) -> String {
        let module: ModuleID, owner: SymbolID?, name: String
        switch program.symbols[symbol] {
        case .func(let f): (module, owner, name) = (f.declModuleID, f.ownerType, f.name)
        case .struct(let s): (module, owner, name) = (s.declModuleID, nil, s.name)
        case .enum(let e): (module, owner, name) = (e.declModuleID, nil, e.name)
        default: return "s\(symbol.rawValue)"
        }
        let ownerName = owner.map { "\(program.symbols.name(of: $0))." } ?? ""
        return "\(program.symbols[module].fullName).\(ownerName)\(name)"
    }

    /// The symbol that the source itself gives to an item, which does not carry
    /// the name of its package.
    public func writtenSymbol(_ symbol: SymbolID) -> String? {
        switch program.symbols[symbol] {
        case .func(let f):
            if let named = f.attributes.first(where: { $0.name == "symbol" }) { return string(of: named, in: f.declFileID) }
            return f.attributes.contains { $0.name == "extern" } ? f.name : nil
        case .staticVar(let s):
            guard let (file, id) = program.symbolDecls[symbol], let ast = program.asts[file],
                  case .static(let decl) = ast.arena[id].kind else { return nil }
            return decl.attributes.first { $0.name == "symbol" }.flatMap { string(of: $0, in: file) } ?? (s.isExtern ? s.name : nil)
        default: return nil
        }
    }

    /// Whether whoever uses a function compiles its body (§13.1), or there is none
    /// here to call. The others are compiled once, in the image of their package.
    public func isCompiledByUsers(_ symbol: SymbolID) -> Bool {
        guard case .func(let f) = program.symbols[symbol], !f.isComptime, !f.isForeign, !isGeneric(f),
              bodies[symbol]?.decl.body != nil else { return true }
        return f.attributes.contains { one in
            guard one.name == "inline", let ast = program.asts[f.declFileID], let arg = one.args.first,
                  case .implicitMember("always") = ast.arena[arg.expr].kind else { return false }
            return true
        }
    }

    /// The symbol of an item that other images name. No two items share one: a
    /// `:` stands before the type of a method, which has its module with it if
    /// that is another. In such an image all methods are named so, as one of the
    /// image's own could otherwise take the name of a `static` of a module.
    private func interfaceName(_ f: FuncSymbol, _ symbol: SymbolID) -> String {
        let module = program.symbols[f.declModuleID].fullName
        guard let owner = f.ownerType else { return "_V\(module).\(f.name)" }
        // The types that the language has share one owner.
        if owner == program.symbols.typeSym, let target = program.lowering.extensionSelfTypes[symbol] {
            // Such as `A?`: which `A` it is follows in braces.
            let homes = properties.homes(in: target)
            return "_V\(module):core.\(program.types.format(target, symbols: program.symbols))"
                + (homes.isEmpty ? "" : "{\(homes.joined(separator: ","))}") + ".\(f.name)"
        }
        let home = home(of: owner) ?? f.declModuleID
        let place = home == f.declModuleID ? "" : "\(program.symbols[home].fullName)."
        return "_V\(module):\(place)\(program.symbols.name(of: owner)).\(f.name)"
    }

    private func home(of owner: SymbolID) -> ModuleID? {
        switch program.symbols[owner] {
        case .struct(let s): return s.declModuleID
        case .enum(let e): return e.declModuleID
        default: return nil
        }
    }

    /// A type as it is in an instance: parameters, associated types and `some`
    /// results are what the arguments make them.
    func concrete(_ type: TypeID, _ arguments: Arguments) -> TypeID {
        let own = arguments.isEmpty ? type : instantiateClosures(type, arguments)
        return revealed(program.rules.substitute(own, with: arguments), depth: 0)
    }

    /// The hidden type in the place of each `some` result (§7.3).
    private func revealed(_ type: TypeID, depth: Int) -> TypeID {
        if depth > 64 { return type }
        let types = program.types
        func inner(_ t: TypeID) -> TypeID { revealed(t, depth: depth + 1) }
        switch types[type] {
        // A brand names no layout and no code (§7.4).
        case .typeParam(let symbol):
            if case .genericTypeParam(_, true) = program.symbols[symbol] { return program.types.unitType }
            return type
        case .function(let traits, let noPanic, let nonescaping, _, let params, let row, let thrown, let result):
            return types.function(
                traits: traits, isNoPanic: noPanic, isNonescaping: nonescaping,
                params: params.map { FnParamType(mode: $0.mode, type: inner($0.type)) },
                capabilities: row.map { CapEntry(cap: inner($0.cap), isInout: $0.isInout) },
                throwsType: thrown.map(inner), returnType: inner(result))
        case .someBound(_, let origin?):
            guard let hidden = program.rules.hiddenDefinition(of: origin) else { return type }
            return inner(concrete(hidden.type, hidden.substitution))
        case .nominal(let sym, let args):
            return types.intern(.nominal(sym, args.map { if case .type(let t) = $0 { return .type(inner(t)) }; return $0 }))
        case .array(let element, let count): return types.array(element: inner(element), count: count)
        case .optional(let wrapped): return types.optional(inner(wrapped))
        case .tuple(let elements): return types.intern(.tuple(elements.map(inner)))
        default: return type
        }
    }

    /// The generic parameters of a type declaration.
    func genericParams(of symbol: SymbolID) -> [GenericParamInfo] {
        switch program.symbols[symbol] {
        case .struct(let s): return s.genericParams
        case .enum(let e): return e.genericParams
        case .protocol(let p): return p.genericParams
        default: return []
        }
    }

    /// A nominal type as written inside its own declaration.
    func selfType(of owner: SymbolID, _ arguments: Arguments) -> TypeID {
        if case .type(let given) = arguments[owner] { return given }
        let params = genericParams(of: owner).map { param -> TypeArg in
            if let given = arguments[param.symbol] { return given }
            let named = program.types.intern(.typeParam(param.symbol))
            switch param.kind {
            case .type: return .type(named)
            case .constant: return .const(.param(param.symbol))
            case .capabilityRow: return .row([CapEntry(cap: named, isInout: false)])
            case .errorSet: return .errors([named])
            }
        }
        return program.types.intern(.nominal(owner, params))
    }

    /// The receiver's type as written and its mode, for a method.
    /// `symbol` is that of `f`: what `self` is in an extension of a type with
    /// no declaration of its own is recorded for the method.
    func receiver(of f: FuncSymbol, _ symbol: SymbolID? = nil) -> (mode: ParamMode, type: TypeID)? {
        guard let owner = f.ownerType, !f.isStatic else { return nil }
        if owner == program.symbols.typeSym, let symbol, let target = program.lowering.extensionSelfTypes[symbol] {
            return (f.receiverMode ?? .read, target)
        }
        return (f.receiverMode ?? .read, selfType(of: owner, [:]))
    }

    /// Whether the type as written leaves the layout to the instance (§9.7).
    private func isAbstract(_ type: TypeID) -> Bool {
        switch program.types[type] {
        case .typeParam, .assocType, .someBound: return true
        case .nominal(let sym, let args):
            if case .protocol = program.symbols[sym] { return true }
            return args.contains {
                switch $0 {
                case .type(let t): return isAbstract(t)
                case .const(let c): return c.isSymbolic
                default: return false
                }
            }
        case .tuple(let elements): return elements.contains { isAbstract($0) }
        case .optional(let inner): return isAbstract(inner)
        case .array(let element, let count): return count.isSymbolic || isAbstract(element)
        default: return false
        }
    }

    /// Whether a parameter is passed as an address. `declared` is the type as written.
    func byPointer(_ mode: ParamMode, declared: TypeID, actual: TypeID, result: TypeID) -> Bool {
        let size = properties.size(actual), words = 2 * program.target.pointerBytes
        switch mode {
        case .inout:
            // What cannot be assigned as a whole goes as its two words (§13).
            if case .dynBound = program.types[declared] { return !program.rules.isEscapable(result) }
            return true
        case .sink: return size > words
        case .read:
            switch program.types[declared] {
            case .primitive, .function, .dynBound: return false
            case .nominal(let sym, _) where sym == program.symbols.ptrSym || sym == program.symbols.mutPtrSym
                || sym == program.symbols.spanSym:
                return false
            default:
                return isAbstract(declared) || !(properties.isCopyable(actual) && size <= words)
                    || !program.rules.isEscapable(result)
            }
        }
    }

    private func header(_ key: InstanceKey, span: SourceSpan) -> MIRFunction {
        let unit = program.types.unitType
        switch key {
        case .function(let symbol, let arguments):
            guard case .func(let f) = program.symbols[symbol] else {
                return MIRFunction(symbolName: "?", convention: .vestra, result: unit, span: span)
            }
            let result = resultType(concrete(f.returnType, arguments), throws: f.throwsType.map { concrete($0, arguments) })
            let external = f.attributes.first { $0.name == "extern" }
            let linkName = f.attributes.first { $0.name == "symbol" }.flatMap { string(of: $0, in: f.declFileID) }
            var header = MIRFunction(
                symbolName: linkName ?? (external != nil ? f.name : unique(
                    (isOneOfSeveral ? interfaceName(f, symbol) : "_V\(path(symbol))") + mangled(f, arguments))),
                convention: external != nil ? .c : .vestra, result: result, span: f.span)
            header.returnsNever = result == program.types.neverType
            header.isNoPanic = f.attributes.contains { $0.name == "nopanic" } || bodies[symbol]?.decl.body == nil && !f.isOpaque
            header.isExported = external != nil || linkName != nil
            header.isPanicHandler = f.attributes.contains { $0.name == "panic_handler" }
            apply(f.attributes, of: f.declFileID, to: &header, span: f.span)
            // The name is the same in every build, which a number is not.
            if (f.isOpaque || exported.functions.contains(symbol)) && external == nil && linkName == nil {
                header.symbolName = interfaceName(f, symbol)
            }
            if f.isOpaque {
                header.isImported = true
                header.budget = f.stackBudget
                // What these ask is asked where it is defined.
                header.section = nil
                header.visibility = nil
                header.isWeak = false
            }
            if exported.functions.contains(symbol) {
                header.isInterfaceExport = true
                header.isExported = true
                header.visibility = "protected"
            }
            header.isLibraryExport = external != nil && f.visibility == .public && header.visibility != "hidden"
            if let external {
                let written = string(of: external, in: f.declFileID) ?? "C"
                header.isNamedConvention = written != "C"
                header.isVariadic = f.isVariadic
                header.foreign = foreignConvention(written)
            }
            var types: [(ParamMode, TypeID, String)] = []
            if let receiver = receiver(of: f, symbol) { types.append((receiver.mode, receiver.type, "self")) }
            types += f.params.map { ($0.mode, $0.type, $0.name) }
            let receivers = types.count - f.params.count
            header.locals.append(MIRLocal(type: .value(result), kind: .result, span: f.span))
            for (index, (mode, declared, _)) in types.enumerated() {
                let given = index < receivers ? declared : givenSomes(declared, parameter: index - receivers, arguments)
                let type = concrete(given, arguments)
                // C takes an `inout` as a pointer and all else by value (§12.3).
                let pointer = external == nil ? byPointer(mode, declared: declared, actual: type, result: result) : mode == .inout
                header.parameters.append(MIRParameter(local: index + 1, byPointer: pointer))
                // A `sink` parameter is the callee's own, however it arrives.
                let local: MIRType = pointer && mode != .sink ? .address(type, writable: mode == .inout) : .value(type)
                header.locals.append(MIRLocal(type: local, kind: .parameter(index), span: f.span))
            }
            addCapabilities(substitutedRow(f.capabilities, arguments), to: &header, span: f.span)
            return header
        case .closure(let file, let expr, let arguments, let environment):
            let signature = closureSignature(file, expr, arguments)
            return functionHeader("_Vclosure.\(out.functions.count)", signature, environment: environment, span: span)
        case .shape(let type, let environment):
            var header = functionHeader("_Vshape.\(out.functions.count)", type, environment: environment, span: span)
            header.isShape = true
            return header
        case .adapter(let adapter):
            var header = functionHeader(
                "_Vadapt.\(out.functions.count)", adapter.shape, environment: adapter.environment, span: span)
            header.isNoPanic = isNoPanicAdapter(adapter)
            header.isSynthesized = true
            return header
        case .witness(let witness):
            var header = requirementHeader(witness.requirement, witness.dynType, name: "_Vmethod.\(out.functions.count)", span: span)
            header.isNoPanic = isNoPanicMethod(witness.symbol)
            header.isSynthesized = true
            return header
        case .requirement(let symbol, let dynType):
            var header = requirementHeader(symbol, dynType, name: "_Vrequirement.\(out.functions.count)", span: span)
            header.isShape = true
            return header
        case .deinitBody(let owner, let arguments):
            let type = selfType(of: owner, arguments)
            let suffix = genericParams(of: owner).isEmpty ? "" : "[\(out.functions.count)]"
            var header = MIRFunction(symbolName: "_V\(path(owner)).deinit\(suffix)", convention: .vestra, result: unit, span: span)
            header.isNoPanic = deinits[owner]?.attributes.contains { $0.name == "nopanic" } ?? false
            if suffix.isEmpty && isOneOfSeveral {
                header.symbolName = "_V\(program.symbols[home(of: owner)!].fullName):\(program.symbols.name(of: owner)).deinit"
                header.isImported = deinits[owner].map { program.asts[$0.file]?.isInterface == true } ?? false
                if exported.deinits.contains(owner) {
                    header.isInterfaceExport = true
                    header.isExported = true
                    header.visibility = "protected"
                }
            }
            header.locals = [MIRLocal(type: .value(unit), kind: .result, span: span),
                             MIRLocal(type: .address(type, writable: true), kind: .parameter(0), span: span)]
            header.parameters = [MIRParameter(local: 1, byPointer: true)]
            return header
        case .comparison(_, let type):
            var header = MIRFunction(
                symbolName: "_Vcmp.\(out.functions.count)", convention: .vestra, result: program.types.boolType, span: span)
            header.isNoPanic = runsNoPanic("eq", type) && runsNoPanic("compare", type)
            header.locals = [MIRLocal(type: .value(program.types.boolType), kind: .result, span: span),
                             MIRLocal(type: .address(type, writable: false), kind: .parameter(0), span: span),
                             MIRLocal(type: .address(type, writable: false), kind: .parameter(1), span: span)]
            header.parameters = [MIRParameter(local: 1, byPointer: true), MIRParameter(local: 2, byPointer: true)]
            return header
        case .clone(let type):
            var header = MIRFunction(symbolName: "_Vclone.\(out.functions.count)", convention: .vestra, result: type, span: span)
            header.isNoPanic = runsNoPanic("clone", type)
            header.locals = [MIRLocal(type: .value(type), kind: .result, span: span),
                             MIRLocal(type: .address(type, writable: false), kind: .parameter(0), span: span)]
            header.parameters = [MIRParameter(local: 1, byPointer: true)]
            return header
        case .hash(let type, let hasher):
            var header = MIRFunction(symbolName: "_Vhash.\(out.functions.count)", convention: .vestra, result: unit, span: span)
            header.isNoPanic = runsNoPanic("hash", type) && writesNoPanic(hasher, span: span)
            header.locals = [MIRLocal(type: .value(unit), kind: .result, span: span),
                             MIRLocal(type: .address(type, writable: false), kind: .parameter(0), span: span),
                             MIRLocal(type: .address(hasher, writable: true), kind: .parameter(1), span: span)]
            header.parameters = [MIRParameter(local: 1, byPointer: true), MIRParameter(local: 2, byPointer: true)]
            return header
        case .threadAccess(_, let type):
            return threadAccessHeader(type, span: span)
        case .threadAddress(let symbol):
            return threadAddressHeader(symbol, span: span)
        case .fiber(let operation, let body):
            return fiberHeader(operation, body, span: span)
        case .dropGlue(let type):
            var header = MIRFunction(symbolName: "_Vdrop.\(out.functions.count)", convention: .vestra, result: unit, span: span)
            header.isNoPanic = dropsWithoutPanic(type, [])
            header.locals = [MIRLocal(type: .value(unit), kind: .result, span: span),
                             MIRLocal(type: .address(type, writable: true), kind: .parameter(0), span: span)]
            header.parameters = [MIRParameter(local: 1, byPointer: true)]
            return header
        }
    }

    /// What the attributes of a function ask of its symbol and its code.
    private func apply(_ attributes: [Attribute], of file: FileID, to header: inout MIRFunction, span: SourceSpan) {
        header.section = attribute("section", attributes, in: file)
        header.visibility = visibility(attributes, in: file)
        for one in attributes {
            switch one.name {
            case "weak": header.isWeak = true
            case "naked": header.isNaked = true
            case "interrupt": header.isInterrupt = true
            case "nofp":
                header.usesNoFloat = true
                switch architecture {
                case "aarch64": header.features += ["-fp-armv8", "-neon"]
                case "riscv64": header.features += ["-f", "-d"]
                default: header.features += ["-x87", "-sse", "-mmx"]
                }
            case "cpu":
                guard let ast = program.asts[file] else { break }
                for arg in one.args {
                    if case .stringLiteral(let text) = ast.arena[arg.expr].kind { header.features.append("+" + MIRLowering.text(text)) }
                }
            case "inline":
                guard let ast = program.asts[file], let arg = one.args.first,
                      case .implicitMember(let kind) = ast.arena[arg.expr].kind else { header.inline = "hint"; break }
                header.inline = kind
            default:
                break
            }
        }
        if header.section != nil || header.isWeak || header.isNaked || header.isInterrupt { header.isExported = true }
    }

    /// The arguments as a symbol name shows them.
    private func mangled(_ f: FuncSymbol, _ arguments: Arguments) -> String {
        let params = (f.ownerType.map { genericParams(of: $0) } ?? []) + f.genericParams
        var written = params.compactMap { arguments[$0.symbol].map { describe($0) } }
        if let owner = f.ownerType, case .type(let given) = arguments[owner] {
            written.insert(program.types.format(given, symbols: program.symbols), at: 0)
        }
        return written.isEmpty ? "" : "[\(written.joined(separator: ","))]"
    }

    private func describe(_ argument: TypeArg) -> String {
        switch argument {
        case .type(let t): return program.types.format(t, symbols: program.symbols)
        case .const(let c): return "\(c)"
        case .row(let r): return "(\(r.map { program.types.format($0.cap, symbols: program.symbols) }.joined(separator: " ")))"
        case .errors(let e): return "(\(e.map { program.types.format($0, symbols: program.symbols) }.joined(separator: "|")))"
        case .pin(_, let value): return describe(value)
        }
    }

    /// Two types may be written alike, so a name already taken is numbered.
    private func unique(_ name: String) -> String {
        out.functions.contains { $0.symbolName == name } ? "\(name).\(out.functions.count)" : name
    }

    func dropsWithoutPanic(_ type: TypeID, _ seen: Set<TypeID>) -> Bool {
        if seen.contains(type) { return true }
        if case .nominal(let sym, _) = program.types[type], properties.hasDeinit(type),
           deinits[sym]?.attributes.contains(where: { $0.name == "nopanic" }) != true { return false }
        return program.rules.directHeldTypes(of: type).allSatisfy { dropsWithoutPanic($0, seen.union([type])) }
    }

    func string(of attribute: Attribute, in file: FileID) -> String? {
        guard let ast = program.asts[file], let arg = attribute.args.first,
              case .stringLiteral(let text) = ast.arena[arg.expr].kind else { return nil }
        return String(text.drop { $0 == "\"" }.prefix { $0 != "\"" })
    }

    // MARK: - Bodies

    private func lowerFunction(_ symbol: SymbolID, _ id: InstanceID, _ arguments: Arguments) throws {
        guard case .func(let f) = program.symbols[symbol] else { return }
        if f.isBuiltin { throw Unlowered(span: out.functions[id].span, what: "`\(f.name)`") }
        if holdsUnboundSome(f, arguments) {
            throw Unlowered(span: f.span, what: "a `some` parameter of a function used this way")
        }
        if out.functions[id].convention == .c && out.functions[id].foreign == nil {
            throw Unlowered(span: f.span, what: "this calling convention")
        }
        // What the hardware enters saves what it uses; only `riscv64` vectors can
        // enter compiled code. With a frame it is an ordinary function (§12.3).
        if out.functions[id].isInterrupt && !out.functions[id].isNaked && out.functions[id].parameters.isEmpty
            && architecture != "riscv64" {
            throw Unlowered(span: f.span, what: "an `@interrupt` handler that the hardware enters on this target")
        }
        // A declaration of something defined elsewhere.
        guard let (file, decl) = bodies[symbol], let body = decl.body else { return }
        let reflection = reflection(of: symbol, arguments)
        // What is outside its walks reads as in the first field's copy.
        var builder = FunctionBuilder(
            lowering: self, function: out.functions[id], file: reflection?.copies[0] ?? file, arguments: arguments)
        builder.reflection = reflection
        out.functions[id] = try builder.lower(body: body, symbol: f)
    }

    private func lowerDeinit(_ owner: SymbolID, _ id: InstanceID, _ arguments: Arguments) throws {
        guard let (file, body, _, span) = deinits[owner] else { return }
        // That of a type that is not generic is in the image of its package (§13.1).
        if program.asts[file]?.isInterface == true && genericParams(of: owner).isEmpty { return }
        var builder = FunctionBuilder(lowering: self, function: out.functions[id], file: file, arguments: arguments)
        out.functions[id] = try builder.lowerDeinit(body: body, span: span)
    }

    /// The `deinit`, then the parts, in reverse (§5.5).
    private func lowerGlue(_ type: TypeID, _ id: InstanceID) {
        var f = out.functions[id]
        let span = f.span
        let value = MIRPlace(.pointee(1))
        f.blocks = [MIRBlock(span: span)]
        if case .nominal(let sym, let args) = program.types[type], properties.hasDeinit(type) {
            let substitution = program.rules.buildSubstitution(params: genericParams(of: sym), args: args)
            let body = instance(.deinitBody(sym, substitution), span: span)
            f.blocks[0].statements.append((.call(Call(callee: body, arguments: [.copy(.local(1))]), destination: nil), span))
        }
        func drops(_ parts: [(MIRPlace, TypeID)]) -> [(Statement, SourceSpan)] {
            parts.reversed().filter { properties.needsDrop($0.1) }.map { place, partType in
                _ = glue(partType, span: span)
                return (.drop(place), span)
            }
        }
        if case .nominal(let sym, let args) = program.types[type], sym == program.symbols.rawCellSym,
           case .type(let held)? = args.first {
            // Destroying a cell destroys what is where the cell is (§12.4).
            let address = f.locals.count
            f.locals.append(MIRLocal(type: .address(held, writable: true), kind: .temporary, span: span))
            _ = glue(held, span: span)
            f.blocks[0].statements.append((.assign(.local(address), .reinterpret(.copy(.local(1)), held)), span))
            f.blocks[0].statements.append((.drop(MIRPlace(.pointee(address))), span))
            f.blocks[0].terminator = .returnNormally
        } else if let (element, count) = properties.array(type) {
            // Last element first (§5.5).
            let word = program.types.intern(.primitive(.uint64))
            let next = f.locals.count, done = f.locals.count + 1
            f.locals.append(MIRLocal(type: .value(word), kind: .temporary, span: span))
            f.locals.append(MIRLocal(type: .value(program.types.boolType), kind: .temporary, span: span))
            _ = glue(element, span: span)
            f.blocks += [MIRBlock(span: span), MIRBlock(span: span), MIRBlock(span: span)]
            f.blocks[0].statements.append((.assign(.local(next), .use(.constant(.int(UInt64(count), word)))), span))
            f.blocks[0].terminator = .goto(1)
            f.blocks[1].statements.append((.assign(.local(done), .binary(.eq, .copy(.local(next)), .constant(.int(0, word)), mode: .wrapping)), span))
            f.blocks[1].terminator = .branch(.copy(.local(done)), then: 3, else: 2)
            f.blocks[2].statements.append((.assign(.local(next), .binary(.sub, .copy(.local(next)), .constant(.int(1, word)), mode: .wrapping)), span))
            f.blocks[2].statements.append((.drop(value.appending(.index(next))), span))
            f.blocks[2].terminator = .goto(1)
            f.blocks[3].terminator = .returnNormally
        } else if let cases = properties.cases(of: type) {
            if cases.contains(where: { $0.contains { properties.needsDrop($0) } }) {
                let tag = f.locals.count
                f.locals.append(MIRLocal(type: .value(properties.tagWord(of: type)), kind: .temporary, span: span))
                f.blocks[0].statements.append((.assign(.local(tag), .discriminant(value)), span))
                var targets: [(Tag, BlockID)] = []
                let end = 1
                f.blocks.append(MIRBlock(span: span))
                f.blocks[end].terminator = .returnNormally
                for (index, payloads) in cases.enumerated() where payloads.contains(where: { properties.needsDrop($0) }) {
                    var block = MIRBlock(span: span)
                    block.statements = drops(payloads.enumerated().map { (value.appending(.payload(case: index, field: $0.offset)), $0.element) })
                    block.terminator = .goto(end)
                    targets.append((properties.tags(of: type)[index], f.blocks.count))
                    f.blocks.append(block)
                }
                f.blocks[0].terminator = .switchInt(.copy(.local(tag)), targets, otherwise: end)
            } else {
                f.blocks[0].terminator = .returnNormally
            }
        } else if program.types.closureInfo(type) != nil {
            // The captures, the one the body names first destroyed last (§9.4).
            let captured = properties.fields(of: type)
            f.blocks[0].statements += drops(captureOrder(type).map { (value.appending(.tupleElement($0)), captured[$0]) })
            f.blocks[0].terminator = .returnNormally
        } else {
            let isTuple: Bool
            if case .tuple = program.types[type] { isTuple = true } else { isTuple = false }
            f.blocks[0].statements += drops(properties.fields(of: type).enumerated().map {
                (value.appending(isTuple ? .tupleElement($0.offset) : .field($0.offset)), $0.element)
            })
            f.blocks[0].terminator = .returnNormally
        }
        out.functions[id] = f
    }

    /// A marker, or a capability struct of no size, is not passed (§9.7).
    func isErased(_ capability: TypeID) -> Bool {
        guard case .nominal(let sym, _) = program.types[capability] else { return false }
        if program.symbols.builtinCapabilities.values.contains(sym) {
            return sym != program.symbols.builtinCapabilities["Suspend"]
        }
        if case .struct = program.symbols[sym] { return properties.size(capability) == 0 }
        return false
    }
}
