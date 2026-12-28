import VestraCore
import VestraSema

/// The questions of §5 that lowering, the verifier and drop elaboration ask of
/// a concrete type.
public final class TypeProperties {
    public let program: TypedProgram
    public let layout: TargetLayout
    private var dropCache: [TypeID: Bool] = [:]

    public init(program: TypedProgram) {
        self.program = program
        self.layout = TargetLayout(program: program)
    }

    public var types: TypeTable { program.types }
    public var symbols: SymbolTable { program.symbols }

    public func hasDeinit(_ type: TypeID) -> Bool {
        guard case .nominal(let sym, _) = types[type] else { return false }
        switch symbols[sym] {
        case .struct(let s): return s.hasDeinit
        case .enum(let e): return e.hasDeinit
        default: return false
        }
    }

    /// Whether ending a value of the type runs any code (§9.4).
    public func needsDrop(_ type: TypeID) -> Bool {
        if let known = dropCache[type] { return known }
        dropCache[type] = false
        let result: Bool
        switch types[type] {
        case .primitive, .function, .dynBound: result = false
        case .nominal(let sym, _) where sym == symbols.ptrSym || sym == symbols.mutPtrSym
            || sym == symbols.spanSym || sym == symbols.mutSpanSym:
            result = false
        default:
            result = hasDeinit(type) || program.rules.directHeldTypes(of: type).contains { needsDrop($0) }
        }
        dropCache[type] = result
        return result
    }

    public func isLinear(_ type: TypeID) -> Bool { !program.rules.isDiscardable(type) }
    public func isCopyable(_ type: TypeID) -> Bool { program.rules.isCopyable(type) }
    public func size(_ type: TypeID) -> Int { layout.layout(of: type)?.size ?? 0 }

    /// The fields of a struct, as instantiated, in declaration order.
    public func fields(of type: TypeID) -> [TypeID] {
        switch types[type] {
        case .tuple(let elements): return elements
        case .nominal(let sym, let args):
            guard case .struct(let s) = symbols[sym] else { return [] }
            let subst = program.rules.buildSubstitution(params: s.genericParams, args: args)
            return s.fields.map { program.rules.substitute($0.type, with: subst) }
        default: return []
        }
    }

    /// The element and count of a fixed array.
    public func array(_ type: TypeID) -> (element: TypeID, count: Int)? {
        guard case .array(let element, let count) = types[type], let n = count.asInt else { return nil }
        return (element, n)
    }

    /// The element of a span, and whether it may be written through.
    public func span(_ type: TypeID) -> (element: TypeID, isMutable: Bool)? {
        guard case .nominal(let sym, let args) = types[type], sym == symbols.spanSym || sym == symbols.mutSpanSym,
              case .type(let element)? = args.first else { return nil }
        return (element, sym == symbols.mutSpanSym)
    }

    /// The distance between two elements (§11).
    public func stride(_ element: TypeID) -> Int {
        guard let found = layout.layout(of: element) else { return 0 }
        let align = max(1, found.alignment)
        return (found.size + align - 1) / align * align
    }

    /// The payload types of each case, or `nil` where the type is not an enum.
    public func cases(of type: TypeID) -> [[TypeID]]? {
        // An Optional is the two cases `nil` and some (§9).
        if case .optional(let inner) = types[type] { return [[], [inner]] }
        guard case .nominal(let sym, let args) = types[type], case .enum(let e) = symbols[sym] else { return nil }
        let subst = program.rules.buildSubstitution(params: e.genericParams, args: args)
        return e.cases.map { c in c.payloads.map { program.rules.substitute($0.type, with: subst) } }
    }

    /// The tag of each case: its raw value, or its index (§9.6).
    public func tags(of type: TypeID) -> [UInt64] {
        if case .optional = types[type] { return [0, 1] }
        guard case .nominal(let sym, _) = types[type], case .enum(let e) = symbols[sym] else { return [] }
        return e.cases.enumerated().map { index, c in
            if e.rawType != nil, case .int(let value)? = c.rawValue { return UInt64(bitPattern: Int64(value)) }
            return UInt64(index)
        }
    }

    public func type(of projection: Projection, in type: TypeID) -> TypeID {
        switch projection {
        case .field(let i), .tupleElement(let i): return fields(of: type)[i]
        case .payload(let c, let i): return cases(of: type)![c][i]
        case .index: return array(type)!.element
        case .element: return type
        }
    }

    public func type(of place: MIRPlace, in function: MIRFunction) -> TypeID {
        var result = function.locals[place.localID].type.type
        for step in place.path { result = type(of: step, in: result) }
        return result
    }
}
