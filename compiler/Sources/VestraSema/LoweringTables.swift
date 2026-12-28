import VestraCore
import VestraSyntax

// What code generation needs to know of each expression and pattern, which the
// checker works out and would otherwise forget (docs/09-backend.md §9.8).
// Tables are per file, keyed by the file's own numbers, and what they hold is
// written in terms of the generic parameters in scope.

/// What a name, written as an expression, stands for.
public enum NameResolution: Hashable, Sendable {
    case local(String)
    case constParameter(SymbolID)
    case typeParameter(SymbolID)
    /// A function, static, constant, type, alias or protocol.
    case symbol(SymbolID)
    case module(ModuleID)
    case primitiveType(PrimitiveKind)
    /// A capability in scope, used as its value (§8.1).
    case capability(TypeID)
}

/// What `a.name`, or `.name`, stands for.
public enum MemberResolution: Hashable, Sendable {
    case field(owner: SymbolID, index: Int)
    /// An instance method, or a requirement reached through a bound.
    case method(SymbolID)
    case staticMethod(SymbolID)
    case enumCase(SymbolID, index: Int)
    case constant(SymbolID)
    case moduleMember(SymbolID)
    /// A member the compiler knows, by name: `count`, `rawValue`, `to`, `span`.
    case builtin(String)
}

/// A call, keyed by its callee expression.
public struct CallInfo: Sendable, Equatable {
    public enum Callee: Sendable, Equatable {
        case function(SymbolID)
        /// A method, or a requirement reached through a bound.
        case method(SymbolID)
        case enumCase(SymbolID, index: Int)
        case construction(TypeID)
        /// A function value of this type.
        case value(TypeID)
        /// An operation the compiler knows, by name.
        case builtin(String)
    }
    public enum Argument: Sendable, Equatable {
        /// The position of the argument as written.
        case written(Int)
        case defaulted
        /// The `...` of a foreign function, with nothing in it.
        case omitted
    }
    public let callee: Callee
    /// The owner's and the callee's own parameters, rows and error sets too.
    public let substitution: [SymbolID: TypeArg]
    /// One for each parameter or field, in order.
    public let parameters: [Argument]
    /// Written arguments beyond the parameters of a variadic function.
    public let variadic: [Int]
    /// The function type as instantiated.
    public let signature: TypeID
}

/// A value of one type used where another is expected (§9).
public struct Coercion: Sendable, Equatable {
    public enum Step: Sendable, Equatable {
        case wrapOptional
        case formDyn
        case viewMutSpanAsSpan
        /// Between function values: an adapter may be needed (§8.2, §9).
        case functionValue
    }
    public let source: TypeID
    public let target: TypeID
    /// Innermost first. A literal's `source` has no width of its own: it takes
    /// the type that is left of `target` under the steps.
    public let steps: [Step]
}

/// A name a pattern binds.
public struct PatternBinding: Sendable, Equatable {
    public let type: TypeID
    public let isMutable: Bool
    public let isOwned: Bool
    public let inInoutPattern: Bool
}

/// What a name or dotted name in a pattern refers to, where it binds nothing.
public enum PatternReference: Sendable, Equatable {
    case enumCase(SymbolID, index: Int)
    case constant(SymbolID)
}

/// What a closure captures.
public struct Capture: Sendable, Equatable {
    public let name: String
    public let type: TypeID
    public let isMutated: Bool
    public let isMoved: Bool
}

public struct LoweringTables: Sendable {
    public var names: [FileID: [ExprID: NameResolution]] = [:]
    public var members: [FileID: [ExprID: MemberResolution]] = [:]
    public var calls: [FileID: [ExprID: CallInfo]] = [:]
    /// The arguments of a generic function named outside a call, or in brackets.
    public var instantiations: [FileID: [ExprID: [SymbolID: TypeArg]]] = [:]
    public var conversions: [FileID: [ExprID: Coercion]] = [:]
    public var patternBindings: [FileID: [PatternID: PatternBinding]] = [:]
    public var patternReferences: [FileID: [PatternID: PatternReference]] = [:]
    /// In the order the body first names them, which is that of destruction (§5.5).
    public var closureCaptures: [FileID: [ExprID: [Capture]]] = [:]
    /// The row a closure's head captures (§8.2).
    public var capturedRows: [FileID: [ExprID: [TypeID]]] = [:]

    public init() {}
}
