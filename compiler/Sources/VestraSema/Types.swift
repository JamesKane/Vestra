import VestraCore
import VestraSyntax

/// Interned type handle into `TypeTable`.
public struct TypeID: Hashable, Sendable, Comparable, CustomStringConvertible {
    public let rawValue: UInt32
    public init(_ rawValue: UInt32) { self.rawValue = rawValue }
    public static func < (lhs: TypeID, rhs: TypeID) -> Bool { lhs.rawValue < rhs.rawValue }
    public var description: String { "ty#\(rawValue)" }
}

/// Built-in primitive types (SPEC §2, §4.1, §4.4).
public enum PrimitiveKind: String, Hashable, Sendable, CaseIterable {
    case int8 = "Int8"
    case int16 = "Int16"
    case int32 = "Int32"
    case int64 = "Int64"
    case int128 = "Int128"
    case int = "Int"
    case uint8 = "UInt8"
    case uint16 = "UInt16"
    case uint32 = "UInt32"
    case uint64 = "UInt64"
    case uint128 = "UInt128"
    case uint = "UInt"
    case float32 = "Float32"
    case float64 = "Float64"
    case bool = "Bool"
    case unit = "Unit"
    case never = "Never"
    case strConst = "StrConst"
    case str = "Str"

    public var isInteger: Bool {
        switch self {
        case .int8, .int16, .int32, .int64, .int128, .int,
             .uint8, .uint16, .uint32, .uint64, .uint128, .uint:
            return true
        default:
            return false
        }
    }

    public var isSignedInteger: Bool {
        switch self {
        case .int8, .int16, .int32, .int64, .int128, .int: return true
        default: return false
        }
    }

    public var isFloat: Bool {
        self == .float32 || self == .float64
    }

    public var isNumeric: Bool {
        isInteger || isFloat
    }

    public func byteSize(pointerBytes: Int) -> Int {
        switch self {
        case .int8, .uint8, .bool: return 1
        case .int16, .uint16: return 2
        case .int32, .uint32, .float32: return 4
        case .int64, .uint64, .float64: return 8
        case .int128, .uint128: return 16
        case .int, .uint: return pointerBytes
        case .unit, .never: return 0
        case .strConst, .str: return pointerBytes * 2
        }
    }

    public func alignment(pointerBytes: Int) -> Int {
        switch self {
        case .unit, .never: return 1
        case .strConst, .str: return pointerBytes
        default: return byteSize(pointerBytes: pointerBytes)
        }
    }
}

/// The number in an enum's tag, in two's complement (§9.6).
public struct Tag: Hashable, Sendable, ExpressibleByIntegerLiteral {
    public let low: UInt64, high: UInt64
    public init(_ low: UInt64, high: UInt64 = 0) { (self.low, self.high) = (low, high) }
    public init(integerLiteral value: UInt64) { self.init(value) }
}

/// Compile-time constant value used in const-generic arguments and array lengths.
public indirect enum ConstArgValue: Hashable, Sendable, CustomStringConvertible {
    case int(Int64)
    case uint(UInt64)
    /// The raw value of a 128-bit enum, in two's complement (§6.2).
    case wide(high: UInt64, low: UInt64)
    case bool(Bool)
    case param(SymbolID)
    case list([ConstArgValue])
    case unevaluated(String)
    /// The bytes of a `StrConst` argument.
    case string([UInt8])
    /// Arithmetic over `const` parameters, worked out once they are fixed (§7.2).
    case op(String, PrimitiveKind, [ConstArgValue])

    /// Whether it waits for a `const` parameter.
    public var isSymbolic: Bool {
        switch self {
        case .param, .op: return true
        default: return false
        }
    }

    public func mentions(_ parameters: Set<SymbolID>) -> Bool {
        switch self {
        case .param(let symbol): return parameters.contains(symbol)
        case .op(_, _, let operands): return operands.contains { $0.mentions(parameters) }
        default: return false
        }
    }

    /// The value in `kind`, if that holds it.
    public func integer(as kind: PrimitiveKind, pointerBits: Int) -> TargetInt? {
        switch self {
        case .int(let v):
            let value = TargetInt(signed: v, kind: kind, pointerBits: pointerBits)
            return value.asInt64 == v ? value : nil
        case .uint(let v):
            let value = TargetInt(unsigned: v, kind: kind, pointerBits: pointerBits)
            return value.asUInt64 == v ? value : nil
        default:
            return nil
        }
    }

    public init?(_ value: TargetInt) {
        if let v = value.asInt64 { self = .int(v) } else if let v = value.asUInt64 { self = .uint(v) } else { return nil }
    }

    /// `op` applied in `kind` to integers or to what will be integers; `nil` if it
    /// has no value. `kind` is never pointer-sized.
    public static func applying(_ op: String, _ kind: PrimitiveKind, _ operands: [ConstArgValue]) -> ConstArgValue? {
        if operands.contains(where: \.isSymbolic) { return .op(op, kind, operands) }
        let ints = operands.compactMap { $0.integer(as: kind, pointerBits: 64) }
        guard ints.count == operands.count, let l = ints.first else { return nil }
        if ints.count == 1 { return op == "neg" ? l.negated(pointerBits: 64).flatMap { ConstArgValue($0) } : nil }
        guard let binary = BinaryOp(rawValue: op) else { return nil }
        return l.applying(binary, ints[1], pointerBits: 64).flatMap { ConstArgValue($0) }
    }

    public func substituting(_ subst: [SymbolID: TypeArg]) -> ConstArgValue {
        switch self {
        case .param(let symbol):
            if case .const(let value) = subst[symbol] { return value }
            return self
        case .op(let op, let kind, let operands):
            return .applying(op, kind, operands.map { $0.substituting(subst) }) ?? .unevaluated("overflow")
        default:
            return self
        }
    }

    public var asInt: Int? {
        switch self {
        case .int(let v): return Int(v)
        case .uint(let v): return v <= UInt64(Int.max) ? Int(v) : nil
        default: return nil
        }
    }

    public var description: String {
        switch self {
        case .int(let v): return "\(v)"
        case .wide(let high, let low): return high == 0 ? "\(low)" : "0x" + String(high, radix: 16) + String(repeating: "0", count: 16 - String(low, radix: 16).count) + String(low, radix: 16)
        case .uint(let v): return "\(v)"
        case .bool(let b): return b ? "true" : "false"
        case .param(let sym): return "const#\(sym.rawValue)"
        case .op(let op, _, let operands):
            return operands.count == 1 ? "-\(operands[0])" : "(\(operands.map(\.description).joined(separator: " \(op) ")))"
        case .unevaluated(let s): return s
        case .string(let bytes): return "\"\(String(decoding: bytes, as: UTF8.self))\""
        case .list(let values): return "[\(values.map(\.description).joined(separator: ", "))]"
        }
    }
}

/// Argument to a generic nominal type (`TypeID` or `ConstArgValue`).
public indirect enum TypeArg: Hashable, Sendable {
    case type(TypeID)
    case const(ConstArgValue)
    /// The argument of a `using C` parameter.
    case row([CapEntry])
    /// The argument of a `throws E` parameter.
    case errors([TypeID])
    /// A pinned associated member of a protocol, after its ordinary arguments (§7.3).
    case pin(String, TypeArg)
}

public struct FnParamType: Hashable, Sendable {
    public let mode: ParamMode
    public let type: TypeID

    public init(mode: ParamMode, type: TypeID) {
        self.mode = mode
        self.type = type
    }
}

/// One entry of a `using` row (SPEC §8.2). A row parameter is an entry whose
/// capability is its type parameter.
public struct CapEntry: Hashable, Sendable {
    public let cap: TypeID
    public let isInout: Bool

    public init(cap: TypeID, isInout: Bool) {
        self.cap = cap
        self.isInout = isInout
    }

    /// Rows are sets: order and repetition do not matter, and `inout` wins.
    public static func row(_ entries: [CapEntry]) -> [CapEntry] {
        var modes: [TypeID: Bool] = [:]
        for e in entries { modes[e.cap] = (modes[e.cap] ?? false) || e.isInout }
        return modes.keys.sorted().map { CapEntry(cap: $0, isInout: modes[$0]!) }
    }
}

/// What a function type says beyond its signature.
public struct FnTraits: OptionSet, Hashable, Sendable {
    public let rawValue: UInt64
    public init(rawValue: UInt64) { self.rawValue = rawValue }
    /// An `@stack(max:)` budget (§12.7), kept above the flags, as one more than it is.
    public var budget: UInt64? { rawValue >> 24 == 0 ? nil : (rawValue >> 24) - 1 }
    public static func budgeted(_ bytes: UInt64) -> FnTraits { FnTraits(rawValue: (min(bytes, 1 << 39) + 1) << 24) }
    /// Which of the table's `@without` lists is part of the type (§8.5); 0 is none.
    public var withoutIndex: Int { Int(rawValue >> 8 & 0xfff) }
    /// The calling convention of an `@extern fn` type (§12.3); 0 is Vestra's own.
    public var convention: Int { Int(rawValue >> 20 & 0xf) }
    public static func convention(_ index: Int) -> FnTraits { FnTraits(rawValue: UInt64(index) << 20) }
    public static func without(index: Int) -> FnTraits { FnTraits(rawValue: UInt64(index) << 8) }
    public static let sendable = FnTraits(rawValue: 1)
    public static let linear = FnTraits(rawValue: 2)
    /// `fn(...)`: a code address with no captures.
    public static let pointer = FnTraits(rawValue: 4)
    /// The type of a named function used as a value.
    public static let named = FnTraits(rawValue: 8)
    /// `@interrupt fn`: the address of a handler, which only the hardware enters.
    public static let interrupt = FnTraits(rawValue: 16)
    public static let nofp = FnTraits(rawValue: 32)
    public static let shareable = FnTraits(rawValue: 64)
}

/// The type of an escaping closure literal (SPEC §7.4): anonymous, holding its captures.
/// One step from a captured variable towards the place a closure holds (§7.4).
public enum CaptureStep: Hashable, Sendable {
    case field(name: String, index: Int)
    case element(Int)
}

/// What an escaping closure holds: the place its body names, `a.r` and not `a`.
public struct ClosureCapture: Sendable {
    public let name: String
    public let path: [CaptureStep]
    public let type: TypeID
    /// The type of the variable the place is in.
    public let rootType: TypeID

    public init(name: String, path: [CaptureStep], type: TypeID, rootType: TypeID) {
        self.name = name
        self.path = path
        self.type = type
        self.rootType = rootType
    }
}

public struct ClosureInfo: Sendable {
    public let signature: TypeID
    public let captures: [ClosureCapture]
    public let isLinear: Bool
    public let changesCaptures: Bool

    public init(signature: TypeID, captures: [ClosureCapture], isLinear: Bool, changesCaptures: Bool) {
        self.signature = signature
        self.captures = captures
        self.isLinear = isLinear
        self.changesCaptures = changesCaptures
    }
}

/// The function a `some` result belongs to, at the arguments it is called with.
public struct OpaqueOrigin: Hashable, Sendable {
    public let function: SymbolID
    public let arguments: [TypeArg]
    /// Set for a `some` parameter seen from inside its function: each is its own type.
    public var parameter: Int? = nil
    /// Which `some` of the function's result or locals this is: each occurrence
    /// is a type of its own.
    public var slot: Int = 0

    public var key: OpaqueSlot { OpaqueSlot(function: function, slot: slot) }
}

public struct OpaqueSlot: Hashable, Sendable {
    public let function: SymbolID
    public let slot: Int
}

public enum TypeKind: Hashable, Sendable {
    case error
    case primitive(PrimitiveKind)
    case nominal(SymbolID, [TypeArg])
    case array(element: TypeID, count: ConstArgValue)
    case optional(TypeID)
    case tuple([TypeID])
    case function(
        traits: FnTraits,
        isNoPanic: Bool,
        isNonescaping: Bool,
        brands: [String],
        params: [FnParamType],
        capabilities: [CapEntry],
        throwsType: TypeID?,
        returnType: TypeID
    )
    /// Two or more error types (SPEC §9). One is that type itself and none is no
    /// error set at all, so build it with `TypeTable.errorSet`.
    case errorSet([TypeID])
    case closure(Int)
    case typeParam(SymbolID)
    case assocType(base: TypeID, protocolSym: SymbolID, name: String)
    /// `some P`; a function's result also says whose it is (§7.3).
    case someBound([TypeID], of: OpaqueOrigin?)
    case dynBound([TypeID])
    case intLiteral
    case floatLiteral
    case metatype(TypeID)
    case module(ModuleID)
}

/// Interns all canonical types into dense `TypeID` handles.
public final class TypeTable {
    private var kinds: ContiguousArray<TypeKind> = []
    private var table: [TypeKind: TypeID] = [:]

    // Pre-interned common types
    public let errorType: TypeID
    public let unitType: TypeID
    public let neverType: TypeID
    public let boolType: TypeID
    public let intType: TypeID
    public let uintType: TypeID
    public let int8Type: TypeID
    public let int16Type: TypeID
    public let int32Type: TypeID
    public let int64Type: TypeID
    public let uint8Type: TypeID
    public let uint16Type: TypeID
    public let uint32Type: TypeID
    public let uint64Type: TypeID
    public let float32Type: TypeID
    public let float64Type: TypeID
    public let strConstType: TypeID
    public let strType: TypeID
    public let intLiteralType: TypeID
    public let floatLiteralType: TypeID

    public init() {
        func pre(_ kind: TypeKind, _ kinds: inout ContiguousArray<TypeKind>, _ table: inout [TypeKind: TypeID]) -> TypeID {
            let id = TypeID(UInt32(kinds.count))
            kinds.append(kind)
            table[kind] = id
            return id
        }
        var k: ContiguousArray<TypeKind> = []
        var t: [TypeKind: TypeID] = [:]
        self.errorType = pre(.error, &k, &t)
        self.unitType = pre(.primitive(.unit), &k, &t)
        self.neverType = pre(.primitive(.never), &k, &t)
        self.boolType = pre(.primitive(.bool), &k, &t)
        self.intType = pre(.primitive(.int), &k, &t)
        self.uintType = pre(.primitive(.uint), &k, &t)
        self.int8Type = pre(.primitive(.int8), &k, &t)
        self.int16Type = pre(.primitive(.int16), &k, &t)
        self.int32Type = pre(.primitive(.int32), &k, &t)
        self.int64Type = pre(.primitive(.int64), &k, &t)
        self.uint8Type = pre(.primitive(.uint8), &k, &t)
        self.uint16Type = pre(.primitive(.uint16), &k, &t)
        self.uint32Type = pre(.primitive(.uint32), &k, &t)
        self.uint64Type = pre(.primitive(.uint64), &k, &t)
        self.float32Type = pre(.primitive(.float32), &k, &t)
        self.float64Type = pre(.primitive(.float64), &k, &t)
        self.strConstType = pre(.primitive(.strConst), &k, &t)
        self.strType = pre(.primitive(.str), &k, &t)
        self.intLiteralType = pre(.intLiteral, &k, &t)
        self.floatLiteralType = pre(.floatLiteral, &k, &t)
        self.kinds = k
        self.table = t
    }

    /// The one place a function type is built, so that its shape can grow without
    /// touching every caller.
    /// Where the whole build is `@nofp`, so is every function type (§12.3).
    public var allNoFloat = false

    public func function(
        traits: FnTraits = [],
        isNoPanic: Bool = false,
        isNonescaping: Bool = false,
        brands: [String] = [],
        params: [FnParamType] = [],
        capabilities: [CapEntry] = [],
        throwsType: TypeID? = nil,
        returnType: TypeID
    ) -> TypeID {
        intern(.function(
            traits: allNoFloat ? traits.union(.nofp) : traits,
            isNoPanic: isNoPanic,
            isNonescaping: isNonescaping,
            brands: brands,
            params: params,
            capabilities: CapEntry.row(capabilities),
            throwsType: throwsType,
            returnType: returnType
        ))
    }

    /// The members of the error set that `type` stands for; `nil` is the empty set.
    public func errorMembers(_ type: TypeID?) -> [TypeID] {
        guard let type else { return [] }
        if case .errorSet(let members) = self[type] { return members }
        return type == neverType ? [] : [type]
    }

    /// A set from any mix of types and sets. Order and repetition do not matter.
    public func errorSet(_ types: [TypeID]) -> TypeID? {
        let members = Set(types.flatMap { errorMembers($0) }).sorted()
        if members.count > 1 { return intern(.errorSet(members)) }
        return members.first
    }

    private var withoutSets: [Set<TypeID>] = [[]]

    /// The traits that carry `@without` of these capabilities.
    public func withoutTraits(_ capabilities: [TypeID]) -> FnTraits {
        let set = Set(capabilities)
        if let index = withoutSets.firstIndex(of: set) { return .without(index: index) }
        withoutSets.append(set)
        return .without(index: withoutSets.count - 1)
    }

    public func without(of traits: FnTraits) -> Set<TypeID> { withoutSets[traits.withoutIndex] }

    public func without(ofType type: TypeID) -> Set<TypeID> {
        if case .function(let traits, _, _, _, _, _, _, _) = self[type] { return without(of: traits) }
        return []
    }

    public private(set) var closures: [ClosureInfo] = []

    public func closure(_ info: ClosureInfo) -> TypeID {
        closures.append(info)
        return intern(.closure(closures.count - 1))
    }

    public func closureInfo(_ id: TypeID) -> ClosureInfo? {
        if case .closure(let index) = self[id] { return closures[index] }
        return nil
    }

    public func intern(_ kind: TypeKind) -> TypeID {
        if let existing = table[kind] {
            return existing
        }
        let id = TypeID(UInt32(kinds.count))
        kinds.append(kind)
        table[kind] = id
        return id
    }

    public subscript(_ id: TypeID) -> TypeKind {
        kinds[Int(id.rawValue)]
    }

    public func primitive(_ kind: PrimitiveKind) -> TypeID {
        intern(.primitive(kind))
    }

    public func optional(_ inner: TypeID) -> TypeID {
        intern(.optional(inner))
    }

    public func array(element: TypeID, count: ConstArgValue) -> TypeID {
        intern(.array(element: element, count: count))
    }

    public func metatype(_ inner: TypeID) -> TypeID {
        intern(.metatype(inner))
    }

    public func isInteger(_ id: TypeID) -> Bool {
        switch self[id] {
        case .primitive(let p): return p.isInteger
        case .intLiteral: return true
        default: return false
        }
    }

    public func isFloat(_ id: TypeID) -> Bool {
        switch self[id] {
        case .primitive(let p): return p.isFloat
        case .floatLiteral: return true
        default: return false
        }
    }

    public func isNumeric(_ id: TypeID) -> Bool {
        isInteger(id) || isFloat(id)
    }

    /// Resolves untyped literal types (`intLiteral` -> `Int`, `floatLiteral` -> `Float64`).
    public func defaultLiteralType(_ id: TypeID) -> TypeID {
        switch self[id] {
        case .intLiteral: return intType
        case .floatLiteral: return float64Type
        default: return id
        }
    }

    public func format(_ id: TypeID, symbols: SymbolTable) -> String {
        switch self[id] {
        case .error: return "<error>"
        case .primitive(let p): return p.rawValue
        case .nominal(let sym, let args):
            let name = symbols.name(of: sym)
            if args.isEmpty { return name }
            func written(_ arg: TypeArg) -> String {
                switch arg {
                case .pin(let n, let value): return "\(n) = \(written(value))"
                case .type(let t): return format(t, symbols: symbols)
                case .const(let c): return c.description
                case .row(let r): return "using (" + r.map { format($0.cap, symbols: symbols) }.joined(separator: ", ") + ")"
                case .errors(let es): return "throws (" + es.map { format($0, symbols: symbols) }.joined(separator: " | ") + ")"
                }
            }
            let formatted = args.map(written).joined(separator: ", ")
            return "\(name)[\(formatted)]"
        case .array(let elem, let count):
            return "[\(count)]\(format(elem, symbols: symbols))"
        case .optional(let inner):
            return "\(format(inner, symbols: symbols))?"
        case .tuple(let elems):
            return "(\(elems.map { format($0, symbols: symbols) }.joined(separator: ", ")))"
        case .closure(let index):
            return "closure \(format(closures[index].signature, symbols: symbols))"
        case .function(let traits, let nopanic, let nonesc, let brands, let params, let row, let throwsTy, let ret):
            var prefix = ""
            if let budget = traits.budget { prefix += "@stack(max: \(budget)) " }
            if traits.contains(.interrupt) { prefix += "@interrupt " }
            if traits.contains(.sendable) { prefix += "@sendable " }
            if traits.contains(.shareable) { prefix += "@shareable " }
            if traits.convention != 0 { prefix += "@extern " }
            if traits.contains(.nofp) { prefix += "@nofp " }
            for capability in without(of: traits).sorted() { prefix += "@without(\(format(capability, symbols: symbols))) " }
            if nopanic { prefix += "@nopanic " }
            if nonesc { prefix += "nonescaping " }
            if traits.contains(.linear) { prefix += "linear " }
            if traits.contains(.pointer) { prefix += "fn" }
            if !brands.isEmpty { prefix += "[\(brands.joined(separator: ", "))]" }
            let ps = params.map { p -> String in
                let m = p.mode == .read ? "" : "\(p.mode.rawValue) "
                return "\(m)\(format(p.type, symbols: symbols))"
            }.joined(separator: ", ")
            let th = throwsTy.map { " throws(\(format($0, symbols: symbols)))" } ?? ""
            let using = row.isEmpty ? "" : " using " + row.map { "\($0.isInout ? "inout " : "")\(format($0.cap, symbols: symbols))" }.joined(separator: ", ")
            return "\(prefix)(\(ps))\(using)\(th) -> \(format(ret, symbols: symbols))"
        case .errorSet(let members):
            return members.map { format($0, symbols: symbols) }.joined(separator: " | ")
        case .typeParam(let sym):
            return symbols.name(of: sym)
        case .assocType(let base, _, let name):
            return "\(format(base, symbols: symbols)).\(name)"
        case .someBound(let bs, _):
            return "some \(bs.map { format($0, symbols: symbols) }.joined(separator: " & "))"
        case .dynBound(let bs):
            return "dyn \(bs.map { format($0, symbols: symbols) }.joined(separator: " & "))"
        case .intLiteral: return "{integer}"
        case .floatLiteral: return "{float}"
        case .metatype(let inner): return "Type<\(format(inner, symbols: symbols))>"
        case .module(let mod): return "module \(symbols.modules[Int(mod.rawValue)].fullName)"
        }
    }
}
