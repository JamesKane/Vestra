import VestraCore
import VestraDiagnostics
import VestraSyntax

/// Two-pass module loader, name resolver, and bidirectional core type checker (Phase 2).
public final class TypeChecker {
    let diagnostics: DiagnosticEngine
    let target: TargetConfig
    let types = TypeTable()
    let symbols: SymbolTable
    var rules: SemaRules

    var allASTs: [FileID: SourceFileAST] = [:]
    var fileModules: [FileID: ModuleID] = [:]
    var fileImports: [FileID: [String: ModuleID]] = [:]
    /// Short names that two imports of a file share, with the modules they could mean.
    var ambiguousImports: [FileID: [String: [String]]] = [:]
    var fileForbids: [FileID: Set<TypeID>] = [:]
    var moduleForbids: [ModuleID: Set<TypeID>] = [:]
    var declSymbols: [FileID: [DeclID: SymbolID]] = [:]
    var symbolDecls: [SymbolID: (fileID: FileID, declID: DeclID)] = [:]
    var exprTypes: [FileID: [ExprID: TypeID]] = [:]
    /// The integers that names of `const` declarations stand for.
    var constantNames: [FileID: [ExprID: Int64]] = [:]
    var allCalleeFuncSymbols: [FileID: [ExprID: SymbolID]] = [:]
    var genericInstantiations: [GenericInstantiation] = []
    var suspendingCalls: Set<SourceSpan> = []
    var maybeSuspendingCalls: Set<SourceSpan> = []
    var genericCalls: [GenericCall] = []
    var opaqueArguments: [OpaqueArgument] = []
    var closureArguments: [SourceSpan: [SourceSpan]] = [:]
    /// The labels of the case that a callee `E.name` builds.
    var caseLabels: [ExprID: [String?]] = [:]
    /// The type written on `volatileLoad[T]` or `volatileStore[T]`, by callee.
    var writtenElements: [ExprID: TypeID] = [:]
    /// Type parameters that stand for what an `Atomic` holds, or what is loaded or
    /// stored volatile: each argument for one is checked (§12.2).
    var atomicParams: Set<SymbolID> = []
    var volatileParams: Set<SymbolID> = []
    var typeArgumentUses: [(param: SymbolID, argument: TypeID, span: SourceSpan)] = []
    var trappingStores: Set<SourceSpan> = []
    /// What each call of a standard method that was not written runs (§7.3).
    var standardCallees: [FileID: [ExprID: [FuncSymbol?]]] = [:]
    /// What the parts of a value hashed by a provided `hash` call, until the
    /// call shows the hasher.
    var hashReceivers: [ExprID: [FuncSymbol?]] = [:]
    /// Where a value is wrapped in an `Optional` or viewed as a `dyn P` or a
    /// `Span`, and the type it takes there.
    var coercions: [FileID: [ExprID: TypeID]] = [:]
    /// What is wanted of an array or tuple literal while parameters in that type
    /// are still to be inferred from it: `[0; N]` for a `[N]UInt8` (§7.2).
    var partlyExpected: [ExprID: (type: TypeID, unknown: Set<SymbolID>)] = [:]
    var suspendCallees: [SourceSpan: SuspendCallee] = [:]
    var budgetObligations: [BudgetObligation] = []
    var handledThreadbound: Set<SourceSpan> = []
    var deriveSites: [DeriveSite] = []
    var protocolComptimeChecks: [ProtocolComptimeCheck] = []

    // Active checking context
    var currentFile: FileID = FileID(0)
    var currentModule: ModuleID = ModuleID(0)
    var currentAST: SourceFileAST!
    var currentSelfType: TypeID? = nil
    var currentReceiverMode: ParamMode? = nil
    var isInStaticMethod: Bool = false
    var isInInterruptHandler: Bool = false
    /// The `@cpu` features of the function being checked.
    var cpuFeatures: Set<String> = []
    var isInNoPanicFunction = false
    var isInNoFloatFunction = false
    var reportedFloat = false
    var isInComptimeContext: Bool = false
    /// Checking the initializer of a `static`, outside any closure written in it.
    var isInStaticInitializer = false
    var isInReflectiveDefault: Bool = false
    /// The field type a reflective default is being checked for (§10).
    var reflectedField: TypeID?
    /// What each field of an adopting type reads in the default it adopts.
    var reflectiveCopies: [ReflectiveDefaultKey: [Int: FileID]] = [:]
    var reflectiveAdopters: [ReflectiveDefaultKey: (type: TypeID, bounds: [SymbolID: [TypeID]])] = [:]
    var copies: [ReflectiveCopy] = []
    /// The binding that holds the field the walk of `Self` is at: the only one
    /// `value[field]` takes. A walk within a walk has none, since one field's type
    /// stands for both.
    var walk: (scope: Int, name: String)?
    var walkDepth = 0
    /// The closure handed to `Self.make`, which is such a walk.
    var makeClosure: ExprID?
    /// The records that adopt each protocol's reflective defaults, and where.
    var adoptions: [(protocolSym: SymbolID, target: TypeID, bounds: [SymbolID: [TypeID]], span: SourceSpan)] = []
    var headerScopes: Set<Int> = []
    /// Where each associated `const` is written.
    var assocConstDecls: [SymbolID: (fileID: FileID, declID: DeclID)] = [:]
    var pendingExtensions: [(file: FileID, module: ModuleID, ast: SourceFileAST, decl: ExtensionDecl)] = []
    /// The names the earlier alternatives of a `case` have bound.
    var alternativeNames: Set<String> = []
    var pendingDerives: [(file: FileID, module: ModuleID, ast: SourceFileAST, decl: DeriveDecl)] = []
    var currentReturnType: TypeID
    /// The aliases being expanded, to catch one defined in terms of itself.
    var expandingAliases: Set<SymbolID> = []
    /// The atomic orderings that are constants, however written (§12.2).
    var constantOrderings: [FileID: Set<ExprID>] = [:]
    /// The names that stand for a `static`, which nothing can be moved out of.
    var staticNames: [FileID: Set<ExprID>] = [:]
    /// The iterables of `for` loops that go over an `Iterator`, by what each yields.
    var iteratorLoops: [FileID: [ExprID: TypeID]] = [:]
    var boundCapabilities: [SourceSpan: TypeID] = [:]
    /// The values of `const` parameters while a `where` predicate is evaluated.
    var constBindings: [SymbolID: ConstArgValue] = [:]
    /// Names that are read as types: a callee, or the base of a static member.
    var typeNames: Set<ExprID> = []
    var callTargets: Set<ExprID> = []
    /// The literal about to be negated, and the place about to be assigned.
    var negatedLiteral: ExprID?
    var panicHandler: SourceSpan?
    var readDynBindings: Set<String> = []
    var assignedPlace: ExprID?
    /// Set while the patterns of a `match` arm are bound: there a bare identifier
    /// names a constant or a payload-free case (§6.2), and these are those.
    var inCasePattern = false
    /// Set while the patterns of `match inout`, `if inout`, `while inout` or
    /// `for inout` are bound, where `inout x` may be written (§5.6).
    var inInoutPattern = false
    var caseReferences: [FileID: Set<PatternID>] = [:]
    var boundByPattern: [String: TypeID] = [:]
    /// Inside a closure whose result is still to be inferred: whether it is, and what
    /// its first `return` gave.
    var isReturnOpen = false
    var returnedType: TypeID?
    var currentThrowsType: TypeID? = nil
    /// The capabilities in scope, each with whether it is bound `inout`.
    var activeCapabilities: [TypeID: Bool] = [:]
    /// What the body has used, for the warning on the rest of its row (§8.1).
    var usedCapabilities: Set<TypeID> = []
    var typeParamBounds: [SymbolID: [TypeID]] = [:]
    var activeSkolems: Set<SymbolID> = []
    var protocolAssocScope: [String: (protocolSym: SymbolID, selfType: TypeID)] = [:]
    var captureStack: [[String: (type: TypeID, span: SourceSpan)]] = []
    /// Where each capture is named, for each closure being checked.
    var captureUses: [[String: Set<SourceSpan>]] = []
    /// The chains of fields and constant elements that start at a name.
    var fieldChains: [FileID: [ExprID: (root: SourceSpan, path: [CaptureStep])]] = [:]
    /// The longest such chain from the name written at each span.
    var namedPlaces: [SourceSpan: (path: [CaptureStep], type: TypeID)] = [:]
    var mutatedCaptureStack: [[String: SourceSpan]] = []
    var scopeDepthAtClosure: [Int] = []
    /// What the `try`s of the innermost `do` propagate; `nil` outside a `do`.
    var doErrors: [TypeID]? = nil
    /// Set in a closure whose row, or error set, is being inferred from its body.
    var inferredRow: [CapEntry]? = nil
    /// What the default of each parameter needs of the row where it is evaluated (§7.1).
    var defaultRows: [SymbolID: [Int: [CapEntry]]] = [:]
    /// Calls that leave defaults to be evaluated, judged once every default is checked.
    var omittedDefaults: [(function: SymbolID, parameters: [Int], active: [TypeID: Bool], promises: Promises, written: [Int], node: SuspendNode?, span: SourceSpan)] = []
    /// The default being checked, and the calls in each default that omit defaults of their own.
    var currentDefault: (function: SymbolID, parameter: Int)? = nil
    var nestedDefaults: [SymbolID: [Int: [(function: SymbolID, parameters: [Int])]]] = [:]
    var isCheckingDefaultsOnly = false
    /// What an omitted default calls that suspends, by the call that omits it.
    var defaultSuspendCalls: [SourceSpan: [SymbolID]] = [:]
    /// Calls at which an omitted argument suspends (§7.1), with the number of
    /// written arguments that are evaluated after it.
    var suspendingDefaults: [SourceSpan: Int] = [:]
    /// What each parameter's default calls, to be held to the caller's promises.
    var defaultCallees: [SymbolID: [Int: [SymbolID]]] = [:]
    var inferredErrors: [TypeID]? = nil
    /// The closure literal whose body those belong to.
    var openClosure: ExprID? = nil
    /// Set while resolving a bound, where a function type needs no `nonescaping`.
    var allowsFunctionBound = false
    /// The `@without` promises of the body being checked.
    var currentWithout: [TypeID] = []
    var handledWithout: Set<SourceSpan> = []
    var handledStack: Set<SourceSpan> = []
    /// The `asm` blocks of the closure being checked (§12.7).
    var asmHere: [SourceSpan] = []
    /// The built-in `access` of each `@thread_local static`.
    var threadLocalAccessors: [SymbolID: SymbolID] = [:]
    /// What is bound where the closure being checked is written.
    var outerCapabilities: [TypeID: Bool] = [:]
    /// What `SuspendGraph` is built from.
    var flowEvents: [FlowEvent] = []
    var currentNode: SuspendNode? = nil
    var localFunctions: [String: FlowValue] = [:]
    var functionsWithBody: Set<SymbolID> = []
    /// Where a protocol is used as `dyn P` or as a capability (§7.3).
    var dynamicUses: [(protocolSym: SymbolID, pinned: Set<String>, suspending: Set<String>, span: SourceSpan)] = []
    var handledDisjoint: Set<SourceSpan> = []
    /// Signatures to hold to the rule for results that can write, once types are known.
    var pendingWritableResults: [(SymbolID, FuncDecl, FileID)] = []
    /// Set once the body has a value whose destruction cannot be checked against them.
    var errorSetParams: Set<SymbolID> = []
    /// Whether an error-set parameter may be named here.
    var allowsErrorSetParam = false
    /// What the build is given besides its sources.
    public var build = BuildInputs() {
        didSet { types.allNoFloat = build.noFloat }
    }
    /// Values that compile-time execution found for expressions this pass cannot
    /// fold, and those it could not fold itself: array lengths, and what was read
    /// off the layout of a type before its parts were known (`checkProgram`).
    public var foldedConstants: [FileID: [ExprID: ConstArgValue]] = [:]
    public internal(set) var unfoldedLengths: [(file: FileID, expr: ExprID)] = []
    var embedded: [String: [UInt8]] = [:]
    var predicateObligations: [PredicateObligation] = []
    var allowsRowProjection = false
    /// The conditions of `comptime if` and `comptime match`.
    var comptimeHeads: Set<ExprID> = []
    /// The one branch checked of a `comptime if` or `match` that the type of a
    /// walk's field decides.
    var decidedIfs: [ExprID: Bool] = [:]
    var decidedArms: [ExprID: Int] = [:]
    /// The `@when` guards that `cfg` and literals do not decide.
    var undecidedGuards: Set<SourceSpan> = []
    /// The constraints a method or an extension's method adds to parameters declared
    /// further out, by method.
    var methodConstraints: [SymbolID: [WhereRequirement]] = [:]
    /// The vector widths a `const` list of lanes is shuffled within.
    var shuffleWidths: [SymbolID: [Int]] = [:]
    /// The `const` parameters that are the lane count of a `.min()` or `.max()`.
    var lanesNeeded: Set<SymbolID> = []
    var foreignSignatures: [ForeignSignature] = []
    /// The `asm` of a body that suspends only for some instantiations (§12.7).
    var conditionalAsm: [SuspendNode: SourceSpan] = [:]
    /// The same of a body that holds a `nonescaping` function whose row may
    /// suspend (§7.4), and what has been said.
    var conditionalHolds: [SuspendNode: SourceSpan] = [:]
    var reportedKept: Set<SourceSpan> = []
    var facts = TypeFacts()
    /// What the walk over rows has found wrong, whether or not it was said again.
    var rowProblems = 0
    var whereRequirements: [SymbolID: [WhereRequirement]] = [:]
    var elementAccessors: [ElementAccessorKey: SymbolID] = [:]
    /// Inside a `defer` block: how many loops enclose it (§5.5).
    var sealedLoopBase: Int? = nil
    /// What kind of block that is the base of.
    var sealedBlock = ""
    /// Whether the function being checked is written out once, so that an `asm`
    /// block in it may name its labels (§12.3).
    var namedAsmLabels = false
    /// Types an enclosing `catch` arm has shown an error-set parameter to contain (§9).
    var shownInErrorSet: [TypeID] = []
    /// Type parameters of a call that its closure arguments may still determine.
    var openResultParams: Set<SymbolID> = []
    /// Captures each enclosing closure moves out of: it calls them, or passes them as `sink`.
    var movedCaptureStack: [Set<String>] = []
    var catchTypes: [FileID: [PatternID: TypeID]] = [:]
    var loopStack: [String?] = []
    /// Positions in `loopStack` that a `break` has left.
    var brokenLoops: Set<Int> = []
    /// The `while true` statements that no `break` leaves.
    var endlessLoops: [FileID: Set<StmtID>] = [:]
    /// The types of locals declared without a value.
    var declaredTypes: [FileID: [StmtID: TypeID]] = [:]
    /// Names declared without a value, in the scope that declares them (§4).
    var lateNames: [(scope: Int, name: String)] = []
    var genericScope: [String: SymbolID] = [:]
    var scopes: [[String: (type: TypeID, isMutable: Bool, isOwned: Bool, id: BindingID)]] = []
    /// Set while the pattern of a loop that owns what it is given is bound (§7.5).
    var bindsOwned = false
    /// Scopes below this one hold run-time values, which a `comptime` expression cannot read.
    var comptimeFloor = 0

    /// Tracks special built-in method calls like `.to[T]()` / `.toWrapping[T]()` / `Type.of`.
    enum PendingBuiltinCall {
        case none
        case numericConvert(targetType: TypeID?)
        case typeOf
        case loadAs
        case asFunction
        case shuffle(element: TypeID, lanes: ConstArgValue)
        case ptrFromAddress(ptrSym: SymbolID, elemType: TypeID)
        case rawMemoryOp(params: [FnParamType], returnType: TypeID, opName: String)
        case volatileLoad(explicitType: TypeID?)
        case volatileStore(explicitType: TypeID?)
        case ptrCast(ptrSym: SymbolID)
        /// `Span.of(place)` / `MutSpan.of(&place)`.
        case viewOf(isMutable: Bool)
        case atomicOp(name: String, params: [AtomicParam], returnType: TypeID)
    }
    struct AtomicParam {
        let label: String?
        let type: TypeID
        let required: Bool
    }

    var pendingBuiltinCalls: [ExprID: PendingBuiltinCall] = [:]
    var pendingGenericFunc: [ExprID: (SymbolID, [TypeArg])] = [:]
    /// The generic type whose arguments a callee leaves to be inferred, by callee.
    var pendingOwner: [ExprID: SymbolID] = [:]
    /// The function whose `some` result is being checked, and what each one's is.
    var opaqueOwner: SymbolID? = nil
    var opaqueDefinitions: [OpaqueSlot: (type: TypeID, span: SourceSpan)] = [:]
    /// Every type given to each `some` of the body being checked (§7.3).
    var hiddenBindings: [Int: [HiddenBinding]] = [:]
    /// The generic arguments the function's own `some`s are written at.
    var hiddenArguments: [TypeArg] = []
    /// The types of the body's parameters that have a `some`, in order.
    var hiddenParameterTypes: [TypeArg] = []
    /// The slot of the next `some` written on a local.
    var nextHiddenSlot = 0
    /// Where the value now being converted is written.
    var conversionSpan: SourceSpan?
    /// What asks whether a type conforms waits until every conformance has been
    /// read, so that the order declarations are written in does not matter (§13).
    var deferredChecks: [() -> Void] = []
    var isResolvingDeclarations = false
    /// The `struct`s and `enum`s whose fields or cases are not filled in yet, so
    /// that nothing that holds one has a layout.
    var unresolvedShapes: Set<SymbolID> = []
    /// The constants whose types wait for the signatures they are written with.
    var pendingConstTypes: [SymbolID: () -> Void] = [:]
    /// Constants whose declared type and value have not been asked for yet.
    var unresolvedConsts: [SymbolID: () -> Void] = [:]
    var resolvingConsts: Set<SymbolID> = []
    var constOrder: [SymbolID] = []
    var typingConsts: Set<SymbolID> = []
    var constCycles: [(symbol: SymbolID, span: SourceSpan)] = []
    var calleeFuncSymbol: [ExprID: SymbolID] = [:]
    var tables = LoweringTables()

    public init(diagnostics: DiagnosticEngine, target: TargetConfig = .macOSArm64) {
        self.diagnostics = diagnostics
        self.target = target
        self.symbols = SymbolTable(types: types)
        self.rules = SemaRules(types: types, symbols: symbols, target: target)
        self.currentReturnType = types.unitType
        rules.predicateHolds = { [weak self] predicate, file, values in
            self?.conformancePredicateHolds(predicate, in: file, values: values) ?? true
        }
    }

    public func check(libFiles: [SourceFileAST], sourceFiles: [SourceFileAST]) -> TypedProgram {
        onLargeStack { checkProgram(libFiles: libFiles, sourceFiles: sourceFiles) }
    }

    private func checkProgram(libFiles: [SourceFileAST], sourceFiles: [SourceFileAST]) -> TypedProgram {
        symbols.updateSymbol(symbols.cfgOsSym) { kind in
            guard case .enum(var systems) = kind else { return }
            for name in build.systems where !systems.cases.contains(where: { $0.name == name }) {
                systems.cases.append(EnumCaseInfo(name: name, payloads: [], rawValue: nil, span: systems.cases[0].span))
            }
            kind = .enum(systems)
        }
        for file in libFiles + sourceFiles {
            currentFile = file.fileID
            currentAST = file
            readEmbeddedFiles(file)
        }

        // A declaration whose `@when` is false is not there.
        var libFiles = libFiles, sourceFiles = sourceFiles
        var gated: [FileID: [[Attribute]]] = [:]
        var prunedDecls: [FileID: [SourceSpan]] = [:]
        func prune(_ ast: inout SourceFileAST) {
            currentFile = ast.fileID
            currentModule = symbols.coreModuleID
            currentAST = ast
            let arena = ast.arena
            let fileGates = ast.fileGates
            // The file's own guard is checked where the file declares nothing, too.
            if !fileGates.isEmpty { gated[currentFile, default: []].append(fileGates) }
            for gate in fileGates where gate.args.count == 1 && evalGate(gate.args[0].expr) == nil { undecidedGuards.insert(gate.args[0].span) }
            let fileIsOut = fileGates.contains { $0.args.count == 1 && evalGate($0.args[0].expr) == false }
            let topLevel = Set(ast.declarations)
            func isOut(_ decl: DeclID) -> Bool {
                if fileIsOut && topLevel.contains(decl) {
                    prunedDecls[ast.fileID, default: []].append(arena[decl].span)
                    return true
                }
                let gates = (arena.gates[decl] ?? []) + arena[decl].kind.attributes.filter { $0.name == "when" }
                if gates.isEmpty { return false }
                gated[currentFile, default: []].append(gates)
                for gate in gates where gate.args.count == 1 && evalGate(gate.args[0].expr) == nil { undecidedGuards.insert(gate.args[0].span) }
                if gates.contains(where: { $0.args.count == 1 && evalGate($0.args[0].expr) == false }) {
                    prunedDecls[ast.fileID, default: []].append(arena[decl].span)
                    return true
                }
                return false
            }
            ast.declarations.removeAll(where: isOut)
            for decl in ast.declarations {
                if let kept = withoutMembers(arena[decl].kind, where: isOut) {
                    ast.arena.replaceDecl(decl, with: DeclNode(kind: kept, span: arena[decl].span))
                }
            }
        }
        for index in libFiles.indices { prune(&libFiles[index]) }
        for index in sourceFiles.indices { prune(&sourceFiles[index]) }

        // Pass 1: Register modules (enforcing closed-module boundaries) and collect top-level decls.
        for ast in libFiles {
            registerFile(ast, isLibrary: true)
        }
        for ast in sourceFiles {
            registerFile(ast, isLibrary: false)
        }

        let allFiles = libFiles + sourceFiles
        for ast in allFiles {
            allASTs[ast.fileID] = ast
        }

        for (file, package) in build.packages {
            if let module = fileModules[file] { rules.modulePackage[module] = package.name }
        }

        // Pass 2a: Resolve imports for every file.
        for ast in allFiles {
            resolveImports(for: ast)
            currentFile = ast.fileID
            checkReservedNames(in: ast)
        }
        // Pass 2b: Resolve consts, nominal fields/cases, function signatures, and extensions.
        isResolvingDeclarations = true
        for ast in allFiles {
            for decl in ast.declarations {
                guard let symbol = declSymbols[ast.fileID]?[decl] else { continue }
                switch ast.arena[decl].kind {
                case .struct, .enum: unresolvedShapes.insert(symbol)
                default: break
                }
            }
        }
        // Every `const` is known by name before any declaration is resolved, so
        // that one is found whatever order the files and declarations are in.
        for ast in allFiles {
            declareConsts(in: ast)
        }
        // After every type has its own, which an extension may not repeat.
        for ast in allFiles {
            declareExtensionConsts(in: ast)
        }
        for ast in allFiles {
            resolveDeclarations(in: ast)
        }
        for ext in pendingExtensions {
            currentFile = ext.file
            currentModule = ext.module
            currentAST = ext.ast
            resolveExtensionDecl(ext.decl)
        }
        for derive in pendingDerives {
            currentFile = derive.file
            currentModule = derive.module
            currentAST = derive.ast
            resolveDeriveDecl(derive.decl)
        }
        breakProtocolCycles()
        isResolvingDeclarations = false
        unresolvedShapes = []
        for constant in constOrder where pendingConstTypes[constant] != nil {
            if case .const(let c) = symbols[constant] { resolvePendingConst(constant, at: c.span) }
        }
        for (symbol, span) in constCycles {
            diagnostics.error(.typeMismatch, "`\(symbols.name(of: symbol))` is defined in terms of itself", at: span)
        }
        while !deferredChecks.isEmpty {
            let checks = deferredChecks
            deferredChecks = []
            for check in checks { check() }
        }
        for ast in allFiles {
            checkDeclarationRules(in: ast)
        }

        // Guards may name a `const`, whose type is now known.
        for ast in allFiles {
            currentFile = ast.fileID
            currentModule = fileModules[ast.fileID]!
            currentAST = ast
            for gates in gated[ast.fileID] ?? [] { validateWhenAttributes(gates) }
        }

        // Pass 3: Type-check all function/method/extension/comptime bodies.
        // What each default needs is known before any body is judged.
        isCheckingDefaultsOnly = true
        for ast in allFiles {
            checkBodies(in: ast)
        }
        isCheckingDefaultsOnly = false
        for ast in allFiles {
            checkBodies(in: ast)
        }
        checkAdoptedDefaults(in: allFiles)
        checkOmittedDefaults()
        checkOpaqueCycles()

        var astMap: [FileID: SourceFileAST] = [:]
        var fileOrder: [FileID] = []
        for ast in allFiles {
            astMap[ast.fileID] = ast
            fileOrder.append(ast.fileID)
        }
        for (fid, mapping) in declSymbols {
            for (did, sid) in mapping {
                symbolDecls[sid] = (fid, did)
            }
        }

        checkUnhandledWithout(allFiles)
        checkForeignSignatures()
        checkStackPlacement(allFiles)
        checkSuspendingHolders()
        rules.hiddenTypes = opaqueDefinitions.mapValues(\.type)
        checkThreadboundPlacement(allFiles)
        checkWritableResults(allFiles)
        checkSuspendingRequirementsHaveBudgets()
        checkSuspendingRecursion()
        checkElementArguments()
        checkFoundTypes()
        checkPackedFields()
        checkWrittenBounds()
        checkInstantiationLimits()

        // Each copy of a reflective default reads tables of its own, under a
        // file that only they name. No pass walks these: `fileOrder` omits them.
        for copy in copies {
            astMap[copy.file] = astMap[copy.source]
            fileModules[copy.file] = fileModules[copy.source]
            fileImports[copy.file] = fileImports[copy.source]
            declSymbols[copy.file] = declSymbols[copy.source]
            install(copy)
        }

        let program = TypedProgram(
            target: target,
            types: types,
            symbols: symbols,
            rules: rules,
            asts: astMap,
            fileOrder: fileOrder,
            fileModules: fileModules,
            fileImports: fileImports,
            declSymbols: declSymbols,
            symbolDecls: symbolDecls,
            exprTypes: exprTypes,
            constantNames: constantNames,
            constantOrderings: constantOrderings,
            staticNames: staticNames,
            iteratorLoops: iteratorLoops,
            declaredTypes: declaredTypes,
            catchTypes: catchTypes,
            calleeFuncSymbols: allCalleeFuncSymbols,
            genericInstantiations: genericInstantiations,
            suspendingCalls: suspendingCalls,
            suspendingDefaults: suspendingDefaults,
            defaultSuspendCalls: defaultSuspendCalls,
            maybeSuspendingCalls: maybeSuspendingCalls,
            genericCalls: genericCalls,
            trappingStores: trappingStores,
            standardCallees: standardCallees.mapValues { Set($0.keys) },
            coercions: coercions,
            suspendCallees: suspendCallees,
            budgetObligations: budgetObligations,
            deriveSites: deriveSites,
            protocolComptimeChecks: protocolComptimeChecks
        )
        program.build = build
        program.prunedDecls = prunedDecls
        for ast in sourceFiles + libFiles {
            for branch in CfgBranch.collect(ast) where !takes(branch, in: ast) {
                program.untakenBranches[ast.fileID, default: []].append(branch.span)
            }
        }
        program.lowering = tables
        program.reflectiveCopies = reflectiveCopies
        program.reflectiveAdopters = reflectiveAdopters
        program.predicateObligations = predicateObligations
        program.threadLocalAccessors = threadLocalAccessors
        program.embedded = embedded
        program.boundCapabilities = boundCapabilities
        program.opaqueArguments = opaqueArguments
        program.closureArguments = closureArguments
        return program
    }
}

/// What a body promises not to do.
struct Promises {
    var without: [TypeID]
    var noFloat: Bool
    var noPanic: Bool
}
