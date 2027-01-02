import VestraCore
import VestraDiagnostics
import VestraSyntax

/// A concrete generic function or method instantiation recorded during type checking
/// so `VestraComptime` can execute `comptime { assert(...) }` on every instantiation (§10).
/// A call of something generic, with what its parameters stand for there, which
/// may name the caller's own parameters.
public struct GenericCall: Sendable {
    public let callee: SymbolID
    public let arguments: [SymbolID: TypeArg]
    public let span: SourceSpan
}

/// An argument given to a `some` parameter, whose type the callee does not see.
public struct OpaqueArgument: Sendable {
    public let callee: SymbolID
    public let argument: TypeID
    public let span: SourceSpan
}

/// What a suspending call needs of the stack beyond its caller's frame (§12.7).
public enum SuspendCallee: Sendable {
    /// Computed from the body, if the compiler has it.
    case direct(SymbolID)
    /// The declared budget of a requirement or an `fn` type.
    case budget(UInt64)
    case unknown
}

/// A function that must fit in a budget, and where that was asked of it.
public struct BudgetObligation: Sendable {
    public let function: SourceSpan
    public let bytes: UInt64
}

public struct GenericInstantiation: Hashable, Sendable {
    public let symbol: SymbolID
    public let typeArgs: [TypeArg]
    public let ownerArgs: [TypeArg]
    public let span: SourceSpan

    public init(symbol: SymbolID, typeArgs: [TypeArg], ownerArgs: [TypeArg] = [], span: SourceSpan) {
        self.symbol = symbol
        self.typeArgs = typeArgs
        self.ownerArgs = ownerArgs
        self.span = span
    }
}

/// A `derive(P1, P2) for T` site validated by Sema and expanded by `VestraComptime` (§10).
public struct DeriveSite: Sendable {
    public let fileID: FileID
    public let moduleID: ModuleID
    public let protocolSyms: [SymbolID]
    public let targetType: TypeID
    public let span: SourceSpan

    public init(fileID: FileID, moduleID: ModuleID, protocolSyms: [SymbolID], targetType: TypeID, span: SourceSpan) {
        self.fileID = fileID
        self.moduleID = moduleID
        self.protocolSyms = protocolSyms
        self.targetType = targetType
        self.span = span
    }
}

/// A conformance to a protocol that declares `comptime { ... }` requirements (§7.3, §10).
public struct ProtocolComptimeCheck: Sendable {
    public let protocolSym: SymbolID
    public let targetType: TypeID
    public let span: SourceSpan

    public init(protocolSym: SymbolID, targetType: TypeID, span: SourceSpan) {
        self.protocolSym = protocolSym
        self.targetType = targetType
        self.span = span
    }
}

/// Side-table output of semantic analysis (Phase 2+), consumed by Comptime (Phase 4) and VIL (Phase 5).
public final class TypedProgram {
    public var predicateObligations: [PredicateObligation] = []
    /// What code generation reads of each expression and pattern.
    public var lowering = LoweringTables()
    /// For each field of a type that adopted a reflective default, the file
    /// number under which the tables of that field's copy are (§10).
    public var reflectiveCopies: [ReflectiveDefaultKey: [Int: FileID]] = [:]
    /// The type that adopted each, and the bounds of its parameters there.
    public var reflectiveAdopters: [ReflectiveDefaultKey: (type: TypeID, bounds: [SymbolID: [TypeID]])] = [:]
    public var build = BuildInputs()
    /// The modules of a `loadable` image's own packages, and what tells its types
    /// from those of any other image (§13.4).
    public var ownModules: Set<String> = []
    public var ownMark = ""
    /// Spans of declarations removed by `@when` for this target.
    public var prunedDecls: [FileID: [SourceSpan]] = [:]
    /// The arms of a `comptime if` or `comptime match` that `cfg` does not take.
    public var untakenBranches: [FileID: [SourceSpan]] = [:]
    /// The files `embedBytes` and `embedSize` name, by path.
    public var embedded: [String: [UInt8]] = [:]
    public let target: TargetConfig
    public let types: TypeTable
    public let symbols: SymbolTable
    public let rules: SemaRules
    public let asts: [FileID: SourceFileAST]
    public let fileOrder: [FileID]
    public let fileModules: [FileID: ModuleID]
    public let fileImports: [FileID: [String: ModuleID]]
    public let declSymbols: [FileID: [DeclID: SymbolID]]
    public let symbolDecls: [SymbolID: (fileID: FileID, declID: DeclID)]
    public let exprTypes: [FileID: [ExprID: TypeID]]
    public let constantNames: [FileID: [ExprID: Int64]]
    public let constantOrderings: [FileID: Set<ExprID>]
    public let staticNames: [FileID: Set<ExprID>]
    public let iteratorLoops: [FileID: [ExprID: TypeID]]
    /// The capability each `with` binding names.
    public var boundCapabilities: [SourceSpan: TypeID] = [:]
    public let declaredTypes: [FileID: [StmtID: TypeID]]
    /// The type of the error each `catch` pattern matches.
    public let catchTypes: [FileID: [PatternID: TypeID]]
    public let calleeFuncSymbols: [FileID: [ExprID: SymbolID]]
    public let genericInstantiations: [GenericInstantiation]
    /// Calls whose row holds `Suspend` (§12.7).
    public let suspendingCalls: Set<SourceSpan>
    /// The arguments the ownership checks take to be copied out (§5.6), which
    /// code generation therefore copies. The checks fill it in.
    public var copiedArguments: Set<SourceSpan> = []
    /// Calls at which an omitted argument suspends, with the number of written
    /// arguments evaluated after it.
    public let suspendingDefaults: [SourceSpan: Int]
    public let defaultSuspendCalls: [SourceSpan: [SymbolID]]
    /// Calls whose row has a row parameter, which may hold it.
    public let maybeSuspendingCalls: Set<SourceSpan>
    public let genericCalls: [GenericCall]
    public var opaqueArguments: [OpaqueArgument] = []
    /// The abstract types each function holds across a suspending call, filled by
    /// the VIL passes (§12.7).
    public var threadboundObligations: [SymbolID: Set<TypeID>] = [:]
    /// Those of them that only the function's own frame holds, not a closure in it.
    public var threadboundOwnOnly: [SymbolID: Set<TypeID>] = [:]
    /// The suspending closures a suspending call is given to run (§12.7).
    public var closureArguments: [SourceSpan: [SourceSpan]] = [:]
    /// Values stored into a `@bits` field that are checked when the program runs.
    public let trappingStores: Set<SourceSpan>
    /// The callees that name a standard method no one wrote: what such a call
    /// promises is in the callee's type and not on the requirement (§7.3).
    public let standardCallees: [FileID: Set<ExprID>]
    public let coercions: [FileID: [ExprID: TypeID]]
    public let suspendCallees: [SourceSpan: SuspendCallee]
    public let budgetObligations: [BudgetObligation]
    /// The `access` of each `@thread_local static` that is reached (§4.3).
    public internal(set) var threadLocalAccessors: [SymbolID: SymbolID] = [:]
    public let deriveSites: [DeriveSite]
    public let protocolComptimeChecks: [ProtocolComptimeCheck]

    public init(
        target: TargetConfig,
        types: TypeTable,
        symbols: SymbolTable,
        rules: SemaRules,
        asts: [FileID: SourceFileAST],
        fileOrder: [FileID],
        fileModules: [FileID: ModuleID],
        fileImports: [FileID: [String: ModuleID]],
        declSymbols: [FileID: [DeclID: SymbolID]],
        symbolDecls: [SymbolID: (fileID: FileID, declID: DeclID)],
        exprTypes: [FileID: [ExprID: TypeID]],
        constantNames: [FileID: [ExprID: Int64]],
        constantOrderings: [FileID: Set<ExprID>],
        staticNames: [FileID: Set<ExprID>],
        iteratorLoops: [FileID: [ExprID: TypeID]],
        declaredTypes: [FileID: [StmtID: TypeID]],
        catchTypes: [FileID: [PatternID: TypeID]] = [:],
        calleeFuncSymbols: [FileID: [ExprID: SymbolID]],
        genericInstantiations: [GenericInstantiation],
        suspendingCalls: Set<SourceSpan> = [],
        suspendingDefaults: [SourceSpan: Int] = [:],
        defaultSuspendCalls: [SourceSpan: [SymbolID]] = [:],
        maybeSuspendingCalls: Set<SourceSpan> = [],
        genericCalls: [GenericCall] = [],
        trappingStores: Set<SourceSpan> = [],
        standardCallees: [FileID: Set<ExprID>] = [:],
        coercions: [FileID: [ExprID: TypeID]] = [:],
        suspendCallees: [SourceSpan: SuspendCallee] = [:],
        budgetObligations: [BudgetObligation] = [],
        deriveSites: [DeriveSite],
        protocolComptimeChecks: [ProtocolComptimeCheck]
    ) {
        self.target = target
        self.types = types
        self.symbols = symbols
        self.rules = rules
        self.asts = asts
        self.fileOrder = fileOrder
        self.fileModules = fileModules
        self.fileImports = fileImports
        self.declSymbols = declSymbols
        self.symbolDecls = symbolDecls
        self.exprTypes = exprTypes
        self.constantNames = constantNames
        self.constantOrderings = constantOrderings
        self.staticNames = staticNames
        self.iteratorLoops = iteratorLoops
        self.declaredTypes = declaredTypes
        self.catchTypes = catchTypes
        self.calleeFuncSymbols = calleeFuncSymbols
        self.genericInstantiations = genericInstantiations
        self.suspendingCalls = suspendingCalls
        self.suspendingDefaults = suspendingDefaults
        self.defaultSuspendCalls = defaultSuspendCalls
        self.maybeSuspendingCalls = maybeSuspendingCalls
        self.genericCalls = genericCalls
        self.trappingStores = trappingStores
        self.standardCallees = standardCallees
        self.coercions = coercions
        self.suspendCallees = suspendCallees
        self.budgetObligations = budgetObligations
        self.deriveSites = deriveSites
        self.protocolComptimeChecks = protocolComptimeChecks
    }
}

/// A type that was put where a `some` stands, and where it was written (§7.3).
struct HiddenBinding {
    let type: TypeID
    let span: SourceSpan?
}
