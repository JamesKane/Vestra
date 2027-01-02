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
        case .closure(let index): return types.closures[index].captures.map(\.type)
        case .nominal(let sym, let args):
            guard case .struct(let s) = symbols[sym] else { return [] }
            let subst = program.rules.buildSubstitution(params: s.genericParams, args: args)
            return s.fields.map { program.rules.substitute($0.type, with: subst) }
        default: return []
        }
    }

    public func isFunctionPointer(_ type: TypeID) -> Bool {
        if case .function(let traits, _, _, _, _, _, _, _) = types[type] { return traits.contains(.pointer) }
        return false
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

    /// The members of an error set, in the order of their tags: that of their
    /// qualified names (§9.6). `Never` has none, and any other type is one.
    public func members(_ type: TypeID) -> [TypeID] {
        if case .errorSet(let members) = types[type] {
            return members.map { (orderName($0), $0) }.sorted { $0 < $1 }.map(\.1)
        }
        return type == types.neverType ? [] : [type]
    }

    /// A type's qualified name and arguments, which order what has no other order.
    /// Every image of a program has the same order (§13.1), so the modules of
    /// the arguments decide where the names are equal, and no number does.
    func orderName(_ type: TypeID) -> String { ([qualified(type)] + homes(in: type)).joined(separator: " ") }

    /// The modules of the declared types in a type, in the order it names them.
    func homes(in type: TypeID) -> [String] {
        func written(_ argument: TypeArg) -> [String] {
            switch argument {
            case .pin(_, let value): return written(value)
            case .type(let t): return homes(in: t)
            case .const: return []
            case .row(let r): return r.flatMap { homes(in: $0.cap) }
            case .errors(let e): return e.flatMap { homes(in: $0) }
            }
        }
        switch types[type] {
        case .nominal(let symbol, let arguments):
            let own: [String]
            switch symbols[symbol] {
            case .struct(let s): own = [symbols[s.declModuleID].fullName]
            case .enum(let e): own = [symbols[e.declModuleID].fullName]
            case .protocol(let p): own = [symbols[p.declModuleID].fullName]
            default: own = []
            }
            return own + arguments.flatMap(written)
        case .array(let element, _): return homes(in: element)
        case .optional(let inner): return homes(in: inner)
        case .tuple(let elements): return elements.flatMap { homes(in: $0) }
        case .function(_, _, _, _, let parameters, let row, let error, let result):
            return parameters.flatMap { homes(in: $0.type) } + row.flatMap { homes(in: $0.cap) }
                + (error.map { homes(in: $0) } ?? []) + homes(in: result)
        default: return []
        }
    }

    private func qualified(_ type: TypeID) -> String {
        var module = ""
        if case .nominal(let sym, _) = types[type] {
            switch symbols[sym] {
            case .struct(let s): module = symbols[s.declModuleID].fullName
            case .enum(let e): module = symbols[e.declModuleID].fullName
            case .protocol(let p): module = symbols[p.declModuleID].fullName
            default: break
            }
        }
        return "\(module).\(types.format(type, symbols: symbols))"
    }

    /// The two sides of a `Result`.
    public func result(_ type: TypeID) -> (ok: TypeID, error: TypeID)? {
        guard case .nominal(let sym, let args) = types[type], sym == symbols.resultSym, args.count == 2,
              case .type(let ok) = args[0], case .type(let error) = args[1] else { return nil }
        return (ok, error)
    }

    /// The payload types of each case, or `nil` where the type is not an enum.
    public func cases(of type: TypeID) -> [[TypeID]]? {
        // An Optional is the two cases `nil` and some (§9).
        if case .optional(let inner) = types[type] { return [[], [inner]] }
        if case .errorSet = types[type] { return members(type).map { [$0] } }
        guard case .nominal(let sym, let args) = types[type], case .enum(let e) = symbols[sym] else { return nil }
        let subst = program.rules.buildSubstitution(params: e.genericParams, args: args)
        return e.cases.map { c in c.payloads.map { program.rules.substitute($0.type, with: subst) } }
    }

    /// The type a tag of `type` is read into: a word, or the raw type where that
    /// is wider (§9.6).
    public func tagWord(of type: TypeID) -> TypeID {
        guard case .nominal(let sym, _) = types[type], case .enum(let e) = symbols[sym], let raw = e.rawType,
              isWide(raw) else { return types.intType }
        return raw
    }

    public func isWide(_ type: TypeID) -> Bool {
        if case .primitive(let p) = types[type] { return p == .int128 || p == .uint128 }
        return false
    }

    /// A number in a tag, as a constant of `type`.
    public func constant(_ tag: Tag, _ type: TypeID) -> Constant {
        isWide(type) ? .wide(tag, type) : .int(tag.low, type)
    }

    /// The tag of each case: its raw value, or its index (§9.6).
    public func tags(of type: TypeID) -> [Tag] {
        if case .optional = types[type] { return [0, 1] }
        if case .errorSet = types[type] { return members(type).indices.map { Tag(UInt64($0)) } }
        guard case .nominal(let sym, _) = types[type], case .enum(let e) = symbols[sym] else { return [] }
        return e.cases.enumerated().map { index, c in
            if e.rawType != nil {
                switch c.rawValue {
                case .int(let value): return Tag(UInt64(bitPattern: value), high: value < 0 ? .max : 0)
                case .uint(let value): return Tag(value)
                case .wide(let high, let low): return Tag(low, high: high)
                default: break
                }
            }
            return Tag(UInt64(index))
        }
    }

    func isFunctionValue(_ type: TypeID) -> Bool {
        if case .function = types[type] { return true }
        return false
    }

    public func type(of projection: Projection, in type: TypeID) -> TypeID {
        switch projection {
        case .field(let i), .tupleElement(let i): return fields(of: type)[i]
        case .payload(let c, let i): return cases(of: type)![c][i]
        case .index: return array(type)!.element
        case .element: return type
        case .word: return types.intern(.nominal(symbols.mutPtrSym, [.type(types.uint8Type)]))
        }
    }

    public func type(of place: MIRPlace, in function: MIRFunction) -> TypeID {
        var result = function.locals[place.localID].type.type
        for step in place.path { result = type(of: step, in: result) }
        return result
    }
}
