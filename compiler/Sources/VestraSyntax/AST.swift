import VestraCore

// MARK: - Typed Arena Handles

public struct DeclID: Hashable, Sendable, CustomStringConvertible {
    public let rawValue: UInt32
    public init(_ rawValue: UInt32) { self.rawValue = rawValue }
    public var description: String { "decl#\(rawValue)" }
}

public struct StmtID: Hashable, Sendable, CustomStringConvertible {
    public let rawValue: UInt32
    public init(_ rawValue: UInt32) { self.rawValue = rawValue }
    public var description: String { "stmt#\(rawValue)" }
}

public struct ExprID: Hashable, Sendable, CustomStringConvertible {
    public let rawValue: UInt32
    public init(_ rawValue: UInt32) { self.rawValue = rawValue }
    public var description: String { "expr#\(rawValue)" }
}

public struct TypeExprID: Hashable, Sendable, CustomStringConvertible {
    public let rawValue: UInt32
    public init(_ rawValue: UInt32) { self.rawValue = rawValue }
    public var description: String { "type#\(rawValue)" }
}

public struct PatternID: Hashable, Sendable, CustomStringConvertible {
    public let rawValue: UInt32
    public init(_ rawValue: UInt32) { self.rawValue = rawValue }
    public var description: String { "pat#\(rawValue)" }
}

// MARK: - Supporting Syntax Structs

public enum Visibility: String, Equatable, Hashable, Sendable {
    case `private`
    case `internal`
    case package
    case `public`
}

public enum ParamMode: String, Equatable, Hashable, Sendable {
    case read
    case `inout`
    case sink
}

public enum StructModifier: String, Equatable, Hashable, Sendable {
    case linear
    case unique
    case nonescaping
    case capability
}

public struct DottedName: Equatable, Hashable, Sendable {
    public let parts: [String]
    public let span: SourceSpan

    public init(parts: [String], span: SourceSpan) {
        self.parts = parts
        self.span = span
    }

    public var joined: String { parts.joined(separator: ".") }
}

public struct Attribute: Equatable, Sendable {
    public let name: String
    public let args: [CallArg]
    public let span: SourceSpan

    public init(name: String, args: [CallArg], span: SourceSpan) {
        self.name = name
        self.args = args
        self.span = span
    }
}

public struct CallArg: Equatable, Sendable {
    public let label: String?
    public let isInout: Bool
    public let expr: ExprID
    public let span: SourceSpan

    public init(label: String?, isInout: Bool, expr: ExprID, span: SourceSpan) {
        self.label = label
        self.isInout = isInout
        self.expr = expr
        self.span = span
    }
}

public enum BracketArgKind: Equatable, Sendable {
    case arg(CallArg)
    case type(TypeExprID)
    case assocBinding(name: String, type: TypeExprID)
    case row([RowItem])
    case errorSet([TypeExprID])
    case assocRow(name: String, items: [RowItem])
    case assocSet(name: String, types: [TypeExprID])
}

public struct BracketArg: Equatable, Sendable {
    public let kind: BracketArgKind
    public let span: SourceSpan

    public init(kind: BracketArgKind, span: SourceSpan) {
        self.kind = kind
        self.span = span
    }
}

public struct AsmOperand: Equatable, Sendable {
    public let register: String
    public let isRegisterString: Bool
    public let isInout: Bool
    public let expr: ExprID
    public let span: SourceSpan

    public init(register: String, isRegisterString: Bool, isInout: Bool, expr: ExprID, span: SourceSpan) {
        self.register = register
        self.isRegisterString = isRegisterString
        self.isInout = isInout
        self.expr = expr
        self.span = span
    }
}

public enum AsmArgKind: Equatable, Sendable {
    case volatile(Bool)
    case input([AsmOperand])
    case output([AsmOperand])
    case `inout`([AsmOperand])
    case clobbers([String])
    case lateOutput([AsmOperand])
    case constant([AsmOperand])
    case symbol([AsmOperand])
    case options([String])
}

public struct AsmArg: Equatable, Sendable {
    public let kind: AsmArgKind
    public let span: SourceSpan

    public init(kind: AsmArgKind, span: SourceSpan) {
        self.kind = kind
        self.span = span
    }
}

public enum GenericParamKind: Equatable, Sendable {
    case type(name: String, bound: TypeExprID?)
    case constant(name: String, type: TypeExprID)
    case capabilityRow(name: String, bound: TypeExprID?)
    case errorSet(name: String, bound: TypeExprID?)
}

public struct GenericParam: Equatable, Sendable {
    public let kind: GenericParamKind
    public let span: SourceSpan

    public init(kind: GenericParamKind, span: SourceSpan) {
        self.kind = kind
        self.span = span
    }
}

public enum GenericArgKind: Equatable, Sendable {
    case type(TypeExprID)
    case expr(ExprID)
    case assocBinding(name: String, type: TypeExprID)
    case row([RowItem])
    case errorSet([TypeExprID])
    case assocRow(name: String, items: [RowItem])
    case assocSet(name: String, types: [TypeExprID])
}

public struct GenericArg: Equatable, Sendable {
    public let kind: GenericArgKind
    public let span: SourceSpan

    public init(kind: GenericArgKind, span: SourceSpan) {
        self.kind = kind
        self.span = span
    }
}

/// One item of a capability row: `inout? type` (SPEC §8.2).
public struct RowItem: Equatable, Sendable {
    public let isInout: Bool
    public let type: TypeExprID

    public init(isInout: Bool, type: TypeExprID) {
        self.isInout = isInout
        self.type = type
    }
}

/// Type information written in a closure head (SPEC §14 `closure-head`).
public struct ClosureHead: Equatable, Sendable {
    public let paramModes: [ParamMode?]
    public let paramTypes: [TypeExprID?]
    public let capturedRow: [RowItem]?
}

public enum WhereConstraint: Equatable, Sendable {
    case bound(TypeExprID, TypeExprID)
    case sameType(TypeExprID, TypeExprID)
    case predicate(ExprID)
}

public struct EffectClause: Equatable, Sendable {
    public let capabilities: [TypeExprID]
    /// Parallel to `capabilities`: whether the item was written `inout`.
    public let inoutCapabilities: [Bool]
    /// A single error type, or a `.errorSet` node for `throws(A | B)`.
    public let throwsType: TypeExprID?

    public init(capabilities: [TypeExprID] = [], inoutCapabilities: [Bool] = [], throwsType: TypeExprID? = nil) {
        self.capabilities = capabilities
        self.inoutCapabilities = inoutCapabilities
        self.throwsType = throwsType
    }
}

public struct FuncParam: Equatable, Sendable {
    public let label: String?       // nil means omitted (`_`), otherwise external label
    public let name: String
    public let mode: ParamMode
    public let type: TypeExprID
    public let defaultValue: ExprID?
    public let span: SourceSpan

    public init(
        label: String?,
        name: String,
        mode: ParamMode,
        type: TypeExprID,
        defaultValue: ExprID?,
        span: SourceSpan
    ) {
        self.label = label
        self.name = name
        self.mode = mode
        self.type = type
        self.defaultValue = defaultValue
        self.span = span
    }
}

public struct FnTypeParam: Equatable, Sendable {
    public let mode: ParamMode
    public let type: TypeExprID

    public init(mode: ParamMode, type: TypeExprID) {
        self.mode = mode
        self.type = type
    }
}

public struct Block: Equatable, Sendable {
    public let statements: [StmtID]
    public let span: SourceSpan

    public init(statements: [StmtID], span: SourceSpan) {
        self.statements = statements
        self.span = span
    }
}

public struct WithBinding: Equatable, Sendable {
    public let capability: TypeExprID
    public let value: ExprID?
    /// Written `with Cap = &place`.
    public let isInout: Bool
    public let span: SourceSpan

    public init(capability: TypeExprID, value: ExprID?, isInout: Bool = false, span: SourceSpan) {
        self.capability = capability
        self.value = value
        self.isInout = isInout
        self.span = span
    }
}

public struct CatchClause: Equatable, Sendable {
    public let pattern: PatternID?
    public let body: Block
    public let span: SourceSpan

    public init(pattern: PatternID?, body: Block, span: SourceSpan) {
        self.pattern = pattern
        self.body = body
        self.span = span
    }
}

public struct MatchArm: Equatable, Sendable {
    public let patterns: [PatternID] // empty if isDefault
    public let isDefault: Bool
    public let guardExpr: ExprID?
    public let body: MatchArmBody
    public let span: SourceSpan

    public enum MatchArmBody: Equatable, Sendable {
        case stmt(StmtID)
        case block(Block)
    }

    public init(
        patterns: [PatternID],
        isDefault: Bool,
        guardExpr: ExprID?,
        body: MatchArmBody,
        span: SourceSpan
    ) {
        self.patterns = patterns
        self.isDefault = isDefault
        self.guardExpr = guardExpr
        self.body = body
        self.span = span
    }
}

public struct FieldPattern: Equatable, Sendable {
    public let name: String
    public let pattern: PatternID
    public let span: SourceSpan

    public init(name: String, pattern: PatternID, span: SourceSpan) {
        self.name = name
        self.pattern = pattern
        self.span = span
    }
}

public struct EnumCasePayload: Equatable, Sendable {
    public let label: String?
    public let type: TypeExprID
    public let span: SourceSpan

    public init(label: String?, type: TypeExprID, span: SourceSpan) {
        self.label = label
        self.type = type
        self.span = span
    }
}

public struct EnumCaseDecl: Equatable, Sendable {
    public let name: String
    public let payloads: [EnumCasePayload]
    public let rawValue: ExprID?
    public let span: SourceSpan

    public init(name: String, payloads: [EnumCasePayload], rawValue: ExprID?, span: SourceSpan) {
        self.name = name
        self.payloads = payloads
        self.rawValue = rawValue
        self.span = span
    }
}

public struct FieldDecl: Equatable, Sendable {
    public let attributes: [Attribute]
    public let visibility: Visibility
    public let isMutable: Bool
    public let name: String
    public let type: TypeExprID
    public let span: SourceSpan

    public init(
        attributes: [Attribute],
        visibility: Visibility,
        isMutable: Bool,
        name: String,
        type: TypeExprID,
        span: SourceSpan
    ) {
        self.attributes = attributes
        self.visibility = visibility
        self.isMutable = isMutable
        self.name = name
        self.type = type
        self.span = span
    }
}

public enum StructMember: Equatable, Sendable {
    case field(FieldDecl)
    case decl(DeclID)
    case `deinit`(attributes: [Attribute], visibility: Visibility, body: Block, span: SourceSpan)
}

public enum EnumMember: Equatable, Sendable {
    case `case`(EnumCaseDecl)
    case decl(DeclID)
    case `deinit`(attributes: [Attribute], visibility: Visibility, body: Block, span: SourceSpan)
}

public enum ProtocolMember: Equatable, Sendable {
    case assocType(name: String, bound: TypeExprID?, span: SourceSpan)
    case decl(DeclID)
    case comptimeRequirement(Block, span: SourceSpan)
    case assocRow(name: String, bound: TypeExprID?, span: SourceSpan)
    case assocSet(name: String, bound: TypeExprID?, span: SourceSpan)
}

public enum ExtensionMember: Equatable, Sendable {
    case assocTypeBinding(name: String, type: TypeExprID, span: SourceSpan)
    case assocRowBinding(name: String, items: [RowItem], span: SourceSpan)
    case assocSetBinding(name: String, types: [TypeExprID], span: SourceSpan)
    case decl(DeclID)
}

// MARK: - Declarations

public struct FuncDecl: Equatable, Sendable {
    public let attributes: [Attribute]
    public let visibility: Visibility
    public let isComptime: Bool
    public let isStatic: Bool
    public let receiverMode: ParamMode?
    public let name: String
    public let generics: [GenericParam]
    public let params: [FuncParam]
    public let effects: EffectClause
    public let returnType: TypeExprID?
    public let whereClause: [WhereConstraint]
    public let body: Block?
    public let safetyComment: String?
    public let span: SourceSpan
    /// Ends in `...`: a foreign C function with variable arguments (§12.3).
    public var isVariadic = false
    /// In the interface of a package: the body is in another image (§13.1).
    public var isOpaque = false

    public init(
        attributes: [Attribute],
        visibility: Visibility,
        isComptime: Bool,
        isStatic: Bool,
        receiverMode: ParamMode?,
        name: String,
        generics: [GenericParam],
        params: [FuncParam],
        effects: EffectClause,
        returnType: TypeExprID?,
        whereClause: [WhereConstraint],
        body: Block?,
        safetyComment: String?,
        span: SourceSpan
    ) {
        self.attributes = attributes
        self.visibility = visibility
        self.isComptime = isComptime
        self.isStatic = isStatic
        self.receiverMode = receiverMode
        self.name = name
        self.generics = generics
        self.params = params
        self.effects = effects
        self.returnType = returnType
        self.whereClause = whereClause
        self.body = body
        self.safetyComment = safetyComment
        self.span = span
    }
}

public struct StructDecl: Equatable, Sendable {
    public let attributes: [Attribute]
    public let visibility: Visibility
    public let modifiers: [StructModifier]
    public let name: String
    public let generics: [GenericParam]
    public let whereClause: [WhereConstraint]
    public let members: [StructMember]
    public let span: SourceSpan
}

public struct EnumDecl: Equatable, Sendable {
    public let attributes: [Attribute]
    public let visibility: Visibility
    public let modifiers: [StructModifier]
    public let name: String
    public let generics: [GenericParam]
    public let rawType: TypeExprID?
    public let whereClause: [WhereConstraint]
    public let members: [EnumMember]
    public let span: SourceSpan
}

public struct ProtocolDecl: Equatable, Sendable {
    public let attributes: [Attribute]
    public let visibility: Visibility
    public let name: String
    public let generics: [GenericParam]
    public let superProtocols: [TypeExprID]
    public let whereClause: [WhereConstraint]
    public let members: [ProtocolMember]
    public let span: SourceSpan
}

public struct ExtensionDecl: Equatable, Sendable {
    public let attributes: [Attribute]
    public let visibility: Visibility
    public let generics: [GenericParam]
    public let targetType: TypeExprID
    public let conformances: [TypeExprID]
    public let whereClause: [WhereConstraint]
    public let members: [ExtensionMember]
    public let safetyComment: String?
    public let span: SourceSpan
}

public struct ConstDecl: Equatable, Sendable {
    public let attributes: [Attribute]
    public let visibility: Visibility
    public let name: String
    public let type: TypeExprID?
    public let value: ExprID
    public let span: SourceSpan
}

public struct StaticDecl: Equatable, Sendable {
    public let attributes: [Attribute]
    public let visibility: Visibility
    public let name: String
    public let type: TypeExprID
    public let value: ExprID?
    public let span: SourceSpan
}

public struct DeriveDecl: Equatable, Sendable {
    public let attributes: [Attribute]
    public let visibility: Visibility
    public let generics: [GenericParam]
    public let protocols: [TypeExprID]
    public let targetType: TypeExprID
    public let whereClause: [WhereConstraint]
    public let span: SourceSpan
}

public enum DeclKind: Equatable, Sendable {
    case function(FuncDecl)
    case `struct`(StructDecl)
    case `enum`(EnumDecl)
    case `protocol`(ProtocolDecl)
    case `extension`(ExtensionDecl)
    case `const`(ConstDecl)
    case `static`(StaticDecl)
    case derive(DeriveDecl)
    case comptimeBlock(Block)
    case typeAlias(TypeAliasDecl)
    case moduleAsm(StmtID)

    /// Those written on it. A `comptime` block's and an `asm`'s are in `ASTArena.gates`.
    public var attributes: [Attribute] {
        switch self {
        case .function(let d): return d.attributes
        case .struct(let d): return d.attributes
        case .enum(let d): return d.attributes
        case .protocol(let d): return d.attributes
        case .extension(let d): return d.attributes
        case .const(let d): return d.attributes
        case .static(let d): return d.attributes
        case .derive(let d): return d.attributes
        case .typeAlias(let d): return d.attributes
        case .comptimeBlock, .moduleAsm: return []
        }
    }
}

public struct TypeAliasDecl: Equatable, Sendable {
    public let attributes: [Attribute]
    public let visibility: Visibility
    public let name: String
    public let generics: [GenericParam]
    public let type: TypeExprID
    public let span: SourceSpan
}

public struct DeclNode: Equatable, Sendable {
    public let kind: DeclKind
    public let span: SourceSpan

    public init(kind: DeclKind, span: SourceSpan) {
        self.kind = kind
        self.span = span
    }
}

// MARK: - Type Expressions

public enum TypeExprKind: Equatable, Sendable {
    case named(path: DottedName, genericArgs: [GenericArg])
    case array(count: ExprID, element: TypeExprID)
    case optional(TypeExprID)
    case function(
        attributes: [Attribute],
        isNonescaping: Bool,
        isLinear: Bool,
        isFnPointer: Bool,
        brands: [String],
        params: [FnTypeParam],
        effects: EffectClause,
        returnType: TypeExprID
    )
    case tuple([TypeExprID])
    case someBound([TypeExprID])
    case dynBound([TypeExprID])
    case composition([TypeExprID]) // P1 & P2 in generic bounds
    case errorSet([TypeExprID]) // A | B
    case handlerPointer(attributes: [Attribute]) // `fn` with no signature
}

public struct TypeExprNode: Equatable, Sendable {
    public let kind: TypeExprKind
    public let span: SourceSpan

    public init(kind: TypeExprKind, span: SourceSpan) {
        self.kind = kind
        self.span = span
    }
}

// MARK: - Patterns

public enum PatternKind: Equatable, Sendable {
    case wildcard
    case intLiteral(String, isNegative: Bool)
    case floatLiteral(String)
    case stringLiteral(String)
    case byteCharLiteral(String)
    case boolLiteral(Bool)
    case nilLiteral
    case letBinding(String)
    case ident(String)
    case enumCase(name: String, subpatterns: [PatternID])
    case structPattern(path: DottedName, fields: [FieldPattern], hasRest: Bool)
    case tuple([PatternID])
    case inoutBinding(PatternID)
    case path(DottedName) // `Type.CONST` or `Enum.case`
    case typedMember(path: DottedName, genericArgs: [GenericArg], subpattern: PatternID)
    /// `p?`: an Optional that holds a match of `p`.
    case optionalSome(PatternID)
}

public struct PatternNode: Equatable, Sendable {
    public let kind: PatternKind
    public let span: SourceSpan

    public init(kind: PatternKind, span: SourceSpan) {
        self.kind = kind
        self.span = span
    }
}

// MARK: - Statements

public enum AssignOp: String, Equatable, Hashable, Sendable {
    case assign = "="
    case addAssign = "+="
    case subAssign = "-="
    case mulAssign = "*="
    case divAssign = "/="
    case remAssign = "%="
    case bitAndAssign = "&="
    case bitOrAssign = "|="
    case bitXorAssign = "^="
    case shlAssign = "<<="
    case shrAssign = ">>="
    case wrapAddAssign = "&+="
    case wrapSubAssign = "&-="
    case wrapMulAssign = "&*="
}

public enum StmtKind: Equatable, Sendable {
    case binding(isMutable: Bool, pattern: PatternID, type: TypeExprID?, value: ExprID)
    case discard(ExprID) // _ = expr
    case assign(target: ExprID, op: AssignOp, value: ExprID)
    case expr(ExprID)
    case `return`(ExprID?)
    case `break`(label: String?)
    case `continue`(label: String?)
    case `for`(label: String?, pattern: PatternID, isSink: Bool, iterable: ExprID, body: Block)
    case `while`(label: String?, condition: WhileCondition, body: Block)
    case with(bindings: [WithBinding], body: Block, safetyComment: String?)
    case asm(args: [AsmArg], templates: [String])
    case `defer`(Block)
    case declare(isMutable: Bool, name: String, type: TypeExprID)
}

public enum WhileCondition: Equatable, Sendable {
    case expr(ExprID)
    case `let`(pattern: PatternID, isSink: Bool, scrutinee: ExprID)
}

public struct StmtNode: Equatable, Sendable {
    public let kind: StmtKind
    public let span: SourceSpan

    public init(kind: StmtKind, span: SourceSpan) {
        self.kind = kind
        self.span = span
    }
}

// MARK: - Expressions

public enum UnaryOp: String, Equatable, Hashable, Sendable {
    case negate = "-"
    case logicalNot = "!"
    case bitNot = "~"
}

public enum BinaryOp: String, Equatable, Hashable, Sendable {
    case mul = "*"
    case div = "/"
    case rem = "%"
    case wrapMul = "&*"
    case add = "+"
    case sub = "-"
    case wrapAdd = "&+"
    case wrapSub = "&-"
    case shl = "<<"
    case shr = ">>"
    case bitAnd = "&"
    case bitXor = "^"
    case bitOr = "|"
    case rangeClosed = ".."
    case rangeHalfOpen = "..<"
    case eq = "=="
    case neq = "!="
    case lt = "<"
    case lte = "<="
    case gt = ">"
    case gte = ">="
    case logicalAnd = "&&"
    case logicalOr = "||"
    case nilCoalesce = "??"
}

public enum TryKind: String, Equatable, Hashable, Sendable {
    case propagate = "try"
    case optional = "try?"
    case force = "try!"
}

public enum IfCondition: Equatable, Sendable {
    case expr(ExprID)
    case `let`(pattern: PatternID, isSink: Bool, scrutinee: ExprID)
}

public enum ElseBranch: Equatable, Sendable {
    case block(Block)
    case expr(ExprID)
}

public enum ExprKind: Equatable, Sendable {
    case intLiteral(String)
    case floatLiteral(String)
    case stringLiteral(String)
    case byteStringLiteral(String)
    case byteCharLiteral(String)
    case boolLiteral(Bool)
    case nilLiteral
    case unitLiteral
    case ident(String)
    case selfLower
    case selfUpper
    case implicitMember(String) // .foo
    case member(base: ExprID, name: String)
    case optionalMember(base: ExprID, name: String)
    case call(callee: ExprID, args: [CallArg])
    /// Context-free `e[args]`; disambiguated to generic instantiation or index in Sema (§3).
    case bracketApply(base: ExprID, args: [BracketArg])
    case forceUnwrap(ExprID)
    case unary(UnaryOp, ExprID)
    case binary(BinaryOp, ExprID, ExprID)
    case bitCast(ExprID, TypeExprID) // expr as Type
    case `if`(condition: IfCondition, thenBlock: Block, elseBranch: ElseBranch?)
    case match(isSink: Bool, scrutinee: ExprID, arms: [MatchArm])
    case closure(brands: [String], params: [String], body: Block)
    case comptimeBlock(Block)
    case comptimeExpr(ExprID)
    case `try`(TryKind, ExprID)
    case `do`(body: Block, catches: [CatchClause])
    case copy(ExprID)
    case `throw`(ExprID)
    case addr(path: DottedName, index: ExprID?)
    case typeOf(TypeExprID)
    case arrayLiteral([ExprID])
    case arrayRepeat(value: ExprID, count: ExprID)
    case tuple([ExprID])
    /// `with` or `asm` in expression position; the statement holds the body.
    case statement(StmtID)
}

public struct ExprNode: Equatable, Sendable {
    public let kind: ExprKind
    public let span: SourceSpan

    public init(kind: ExprKind, span: SourceSpan) {
        self.kind = kind
        self.span = span
    }
}

// MARK: - Top-Level File & Arena

public struct ForbidDecl: Equatable, Sendable {
    public let capabilities: [TypeExprID]
    public let span: SourceSpan

    public init(capabilities: [TypeExprID], span: SourceSpan) {
        self.capabilities = capabilities
        self.span = span
    }
}

public struct ImportDecl: Equatable, Sendable {
    public let attributes: [Attribute]
    public let path: DottedName
    public let span: SourceSpan

    public init(attributes: [Attribute], path: DottedName, span: SourceSpan) {
        self.attributes = attributes
        self.path = path
        self.span = span
    }
}

public struct SourceFileAST: Sendable {
    public let fileID: FileID
    public let moduleName: DottedName?
    public let forbids: [ForbidDecl]
    public let imports: [ImportDecl]
    public var declarations: [DeclID]
    public var arena: ASTArena
    /// Every attribute written in the file, wherever it stands.
    public let allAttributes: [Attribute]
    /// The `@when`s before the `module` line, which gate everything in the file (§10).
    public var fileGates: [Attribute] = []
    /// All of the file, where it is gated.
    public var gatedSpan: SourceSpan?
    /// Read from an interface file: a function, `deinit` or `static` without its
    /// body or value is in another image (§13.1).
    public var isInterface = false

    public init(
        fileID: FileID,
        moduleName: DottedName?,
        forbids: [ForbidDecl],
        imports: [ImportDecl],
        declarations: [DeclID],
        arena: ASTArena,
        allAttributes: [Attribute] = []
    ) {
        self.fileID = fileID
        self.allAttributes = allAttributes
        self.moduleName = moduleName
        self.forbids = forbids
        self.imports = imports
        self.declarations = declarations
        self.arena = arena
    }
}

/// Arena storing all AST nodes for a single parsed file in flat `ContiguousArray` buffers.
public struct ASTArena: Sendable {
    public private(set) var decls: ContiguousArray<DeclNode> = []
    public private(set) var stmts: ContiguousArray<StmtNode> = []
    public private(set) var exprs: ContiguousArray<ExprNode> = []
    public private(set) var types: ContiguousArray<TypeExprNode> = []
    public private(set) var patterns: ContiguousArray<PatternNode> = []
    public var closureHeads: [ExprID: ClosureHead] = [:]
    /// The `@when` of each module-level `comptime` block and `asm` that has one.
    public var gates: [DeclID: [Attribute]] = [:]
    /// The module-level `asm` declarations that have a `// Safety:` comment.
    public var commentedDecls: Set<DeclID> = []
    /// `match inout e` expressions.
    public var inoutMatches: Set<ExprID> = []

    public init() {}

    /// The name that a pattern binds the whole value to, if it is only that.
    public func boundName(of pattern: PatternID) -> String? {
        switch self[pattern].kind {
        case .ident(let name), .letBinding(let name): return name
        default: return nil
        }
    }

    /// For the removal of members that `@when` leaves out.
    public mutating func replaceDecl(_ id: DeclID, with node: DeclNode) {
        decls[Int(id.rawValue)] = node
    }

    public mutating func addDecl(_ node: DeclNode) -> DeclID {
        let id = DeclID(UInt32(decls.count))
        decls.append(node)
        return id
    }

    public mutating func addStmt(_ node: StmtNode) -> StmtID {
        let id = StmtID(UInt32(stmts.count))
        stmts.append(node)
        return id
    }

    public mutating func addExpr(_ node: ExprNode) -> ExprID {
        let id = ExprID(UInt32(exprs.count))
        exprs.append(node)
        return id
    }

    public mutating func addType(_ node: TypeExprNode) -> TypeExprID {
        let id = TypeExprID(UInt32(types.count))
        types.append(node)
        return id
    }

    public mutating func addPattern(_ node: PatternNode) -> PatternID {
        let id = PatternID(UInt32(patterns.count))
        patterns.append(node)
        return id
    }

    public subscript(_ id: DeclID) -> DeclNode { decls[Int(id.rawValue)] }
    public subscript(_ id: StmtID) -> StmtNode { stmts[Int(id.rawValue)] }
    public subscript(_ id: ExprID) -> ExprNode { exprs[Int(id.rawValue)] }
    public subscript(_ id: TypeExprID) -> TypeExprNode { types[Int(id.rawValue)] }
    public subscript(_ id: PatternID) -> PatternNode { patterns[Int(id.rawValue)] }
}

/// `kind` without the members `isOut` picks, if it has any of them.
public func withoutMembers(_ kind: DeclKind, where isOut: (DeclID) -> Bool) -> DeclKind? {
    func keep(_ id: DeclID) -> Bool { !isOut(id) }
    switch kind {
    case .struct(let s):
        let members = s.members.filter { if case .decl(let id) = $0 { return keep(id) } else { return true } }
        return members.count < s.members.count ? .struct(StructDecl(
            attributes: s.attributes, visibility: s.visibility, modifiers: s.modifiers, name: s.name,
            generics: s.generics, whereClause: s.whereClause, members: members, span: s.span)) : nil
    case .enum(let e):
        let members = e.members.filter { if case .decl(let id) = $0 { return keep(id) } else { return true } }
        return members.count < e.members.count ? .enum(EnumDecl(
            attributes: e.attributes, visibility: e.visibility, modifiers: e.modifiers, name: e.name,
            generics: e.generics, rawType: e.rawType, whereClause: e.whereClause, members: members, span: e.span)) : nil
    case .protocol(let p):
        let members = p.members.filter { if case .decl(let id) = $0 { return keep(id) } else { return true } }
        return members.count < p.members.count ? .protocol(ProtocolDecl(
            attributes: p.attributes, visibility: p.visibility, name: p.name, generics: p.generics,
            superProtocols: p.superProtocols, whereClause: p.whereClause, members: members, span: p.span)) : nil
    case .extension(let x):
        let members = x.members.filter { if case .decl(let id) = $0 { return keep(id) } else { return true } }
        return members.count < x.members.count ? .extension(ExtensionDecl(
            attributes: x.attributes, visibility: x.visibility, generics: x.generics, targetType: x.targetType,
            conformances: x.conformances, whereClause: x.whereClause, members: members,
            safetyComment: x.safetyComment, span: x.span)) : nil
    default:
        return nil
    }
}
