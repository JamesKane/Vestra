import VestraCore
import VestraSyntax

// What code generation needs to know of each expression and pattern, which the
// checker works out and would otherwise forget (docs/09-backend.md §9.8).
// Tables are per file, keyed by the file's own numbers, and what they hold is
// written in terms of the generic parameters in scope.

/// The members and operations the compiler knows. Closed: a name that is not
/// here and resolves to nothing else is recorded as nothing, which the
/// coverage test reports.
public enum BuiltinMember: String, Hashable, Sendable, CaseIterable {
    case address, to, toWrapping, toChecked, toSaturating, mulAdd, addingChecked, subtractingChecked, multiplyingChecked, addingSaturating, subtractingSaturating, multiplyingSaturating, dividingChecked, remainderChecked, shiftedWrapping, str, count, bytes, baseAddress, laneEq, laneNe, laneLt, laneLe, laneGt, laneGe, sum, min, max, shuffle, span, mutSpan, take, put, replace, isNil, asFunction, kind, name, element, members, field, fields, cases, size, alignment, type, offset, bitOffset, bitSize, arch, os, endian, pointerBits, profile, has, option, load, store, initialize, loadUnaligned, storeUnaligned, byteOffset, cast, loadAs, pointer, get, slice, split, chunks, next, unwrap, ptr, rawValue, mapError, withElement, withMutElement, countOnes, leadingZeros, trailingZeros, byteSwapped, compareExchange, compareExchangeWeak, exchange, fetchAdd, fetchAnd, fetchOr, fetchSub, fetchXor, of, fromAddress, typeOf, volatileLoad, volatileStore, raw, bitWidth, make, from
}

/// What declares a local: the pattern or statement, or the parameter's place.
public enum BindingID: Hashable, Sendable {
    case pattern(PatternID)
    /// A `var x: T` without a value.
    case declaration(StmtID)
    /// The index among the declared parameters of the function being checked;
    /// the receiver is not one.
    case parameter(Int)
    case closureParameter(ExprID, Int)
    /// `self`, which no scope binds.
    case receiver
}

/// What a name, written as an expression, stands for.
public enum NameResolution: Hashable, Sendable {
    case local(BindingID)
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
    case builtin(BuiltinMember)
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
        case builtin(BuiltinMember)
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
    public let root: BindingID
    public let name: String
    public let type: TypeID
    public let isMutated: Bool
    /// Whether the body moves out of it. The checker sees only some moves; for
    /// a closure that runs once, the VIL builder, which sees them all, writes this.
    public var isMoved: Bool
    /// The parts moved, where a closure that runs once moves less than the whole.
    /// The VIL builder writes this.
    public var movedParts: [[CaptureStep]] = []
    /// The other parts of such a variable that the body uses, which the closure
    /// borrows. The VIL builder writes this.
    public var borrowedParts: [[CaptureStep]] = []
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
    /// The branch that a `comptime if` or `match` on a field's kind takes, in a
    /// copy of a reflective default: 0 for `then`, or the arm.
    public var fieldChoices: [FileID: [ExprID: Int]] = [:]
    /// The same for a `comptime if` or `match` that the configuration and the
    /// constants decide. Only that branch is active (§10).
    public var cfgChoices: [FileID: [ExprID: Int]] = [:]
    /// The type that each `Type.of` names.
    public var namedTypes: [FileID: [ExprID: TypeID]] = [:]
    /// The lane list of each `shuffle[I]` (§11), keyed by the bracketed expression.
    public var shuffles: [FileID: [ExprID: ConstArgValue]] = [:]
    /// What the call itself gives, by the callee, where it is made through `?.`.
    public var chainedResults: [FileID: [ExprID: TypeID]] = [:]
    /// What `self` is in each method that an `extension` adds.
    public var extensionSelfTypes: [SymbolID: TypeID] = [:]

    public init() {}
}
