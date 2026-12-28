import VestraCore
import VestraSema
import VestraSyntax

/// Runtime value inside the sandboxed `comptime` interpreter (§10).
public enum ComptimeValue: Equatable, Sendable {
    case unit
    case bool(Bool)
    case int(TargetInt)
    case float32(UInt32)
    case float64(UInt64)
    case string(String)
    case array(elementType: TypeID, elements: [ComptimeValue])
    case tuple([ComptimeValue])
    case `struct`(typeID: TypeID, fields: [String: ComptimeValue])
    case `enum`(typeID: TypeID, caseName: String, payloads: [ComptimeValue])
    case optional(innerType: TypeID, value: Box<ComptimeValue>?)
    /// Compile-time `Type` reflection value (`Type.of(T)`).
    case typeValue(TypeID)
    /// Compile-time `Field` reflection value (`Type.of(T).fields[i]`).
    case fieldValue(ownerType: TypeID, field: FieldLayout)
    /// Compile-time `Case` reflection value (`Type.of(T).cases[i]`).
    case caseValue(ownerType: TypeID, caseName: String, fields: [FieldLayout])
    /// Compile-time `cfg` constant.
    case cfgValue
    /// Compile-time `Range` (`a..<b` or `a..b`).
    case range(start: TargetInt, end: TargetInt, inclusive: Bool)
    /// Compile-time closure (e.g. passed to `Self.make({ f => ... })`).
    case closure(id: Int)
}

/// Simple value-semantic reference box for recursive `ComptimeValue` cases.
public final class Box<T: Equatable & Sendable>: Equatable, Sendable {
    public let value: T
    public init(_ value: T) { self.value = value }
    public static func == (lhs: Box<T>, rhs: Box<T>) -> Bool { lhs.value == rhs.value }
}
