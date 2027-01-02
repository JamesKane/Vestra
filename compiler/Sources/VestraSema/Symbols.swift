import VestraCore
import VestraSyntax

/// Compact handle for a compilation module.
public struct ModuleID: Hashable, Sendable, Comparable, CustomStringConvertible {
    public let rawValue: UInt32
    public init(_ rawValue: UInt32) { self.rawValue = rawValue }
    public static func < (lhs: ModuleID, rhs: ModuleID) -> Bool { lhs.rawValue < rhs.rawValue }
    public var description: String { "mod#\(rawValue)" }
}

/// Compact handle for any named declaration or binding in `SymbolTable`.
public struct SymbolID: Hashable, Sendable, Comparable, CustomStringConvertible {
    public let rawValue: UInt32
    public init(_ rawValue: UInt32) { self.rawValue = rawValue }
    public static func < (lhs: SymbolID, rhs: SymbolID) -> Bool { lhs.rawValue < rhs.rawValue }
    public var description: String { "sym#\(rawValue)" }
}

public struct FieldInfo: Sendable {
    public let name: String
    public let visibility: Visibility
    public let isMutable: Bool
    public var type: TypeID
    public let attributes: [Attribute]
    public let declFileID: FileID
    public let declModuleID: ModuleID
    public let span: SourceSpan
    /// The `N` of `@bits(N)`.
    public var bits: Int? = nil

    public init(
        name: String,
        visibility: Visibility,
        isMutable: Bool,
        type: TypeID,
        attributes: [Attribute] = [],
        declFileID: FileID,
        declModuleID: ModuleID,
        span: SourceSpan
    ) {
        self.name = name
        self.visibility = visibility
        self.isMutable = isMutable
        self.type = type
        self.attributes = attributes
        self.declFileID = declFileID
        self.declModuleID = declModuleID
        self.span = span
    }
}

public struct EnumCaseInfo: Sendable {
    public let name: String
    public var payloads: [(label: String?, type: TypeID)]
    public let rawValue: ConstArgValue?
    public let span: SourceSpan
}

public struct FuncParamInfo: Sendable {
    public let label: String?
    public let name: String
    public let mode: ParamMode
    public let type: TypeID
    public let hasDefault: Bool
}

/// The parameter each argument is for. A parameter with a default may be left
/// out, so an argument passes over defaulted parameters its label does not name (§7.2).
public func argumentSlots(labels: [String?], params: [FuncParamInfo]) -> [Int] {
    var next = 0
    return labels.map { label in
        var slot = next
        while slot < params.count && params[slot].label != label && params[slot].hasDefault { slot += 1 }
        // A label no parameter takes is reported where it stands.
        if slot >= params.count || params[slot].label != label { slot = next }
        next = slot + 1
        return slot
    }
}

public struct GenericParamInfo: Sendable {
    public enum Kind: Sendable {
        case type(bounds: [TypeID])
        case constant(TypeID)
        case capabilityRow(bounds: [TypeID])
        case errorSet(bounds: [TypeID])
    }
    public let symbol: SymbolID
    public let name: String
    public let kind: Kind
}

public enum ConformanceTarget: Hashable, Sendable {
    case nominal(SymbolID)
    case primitive(PrimitiveKind)
}

public struct ConformanceKey: Hashable, Sendable {
    public let target: ConformanceTarget
    public let protocolSym: SymbolID

    public init(target: ConformanceTarget, protocolSym: SymbolID) {
        self.target = target
        self.protocolSym = protocolSym
    }
}

public struct ConformanceInfo: Sendable {
    public let declFileID: FileID
    public let declModuleID: ModuleID
    public let isRetroactive: Bool
    public let assocBindings: [String: TypeID]
    public let methods: [String: SymbolID]
    public let span: SourceSpan
    /// What a generic extension asks of the target's arguments (§7.2).
    public var needs: [AssertedNeed] = []
    /// The target's parameters, which the associated types may mention.
    public var genericParams: [GenericParamInfo] = []
    public var rowBindings: [String: [CapEntry]] = [:]
    public var setBindings: [String: [TypeID]] = [:]
    /// The arguments of a protocol that takes type parameters (§7.2).
    public var protocolArgs: [TypeArg] = []
}

public struct StructSymbol: Sendable {
    /// `where` predicates over `const` parameters (§7.2).
    public var wherePredicates: [ExprID] = []
    public let name: String
    public let visibility: Visibility
    public let modifiers: [StructModifier]
    public let attributes: [Attribute]
    public let declFileID: FileID
    public let declModuleID: ModuleID
    public let span: SourceSpan
    public var genericParams: [GenericParamInfo] = []
    public var fields: [FieldInfo] = []
    public var methods: [String: SymbolID] = [:]
    public var staticMethods: [String: SymbolID] = [:]
    public var consts: [String: SymbolID] = [:]
    public var hasDeinit: Bool = false
    public var isDeinitNoPanic: Bool = false
    public var deinitWithout: [TypeID] = []
    public var isDeinitNoFloat: Bool = false
    /// Declared `@repr(packed)`.
    public var isUnion: Bool = false
    public var isPacked: Bool = false
    /// The `N` of `@repr(packed(N))`, 1 for `packed`.
    public var packLimit: Int = 1
    /// The `N` of `@repr(align(N))`.
    public var minAlign: Int = 1
    public var isC: Bool = false
    public var isAssertedSendable: Bool = false
    public var isAssertedShareable: Bool = false
    public var assertedSendableNeeds: [AssertedNeed] = []
    public var assertedShareableNeeds: [AssertedNeed] = []
    public var isBuiltin: Bool = false
}

/// A bound an `@asserted` conformance puts on one of the type's arguments (§7.3).
public struct AssertedNeed: Sendable {
    public let argument: Int
    public let marker: SymbolID?
    /// The members of the argument the need is about, and the type one must be.
    public var steps: [(protocolSym: SymbolID, name: String)] = []
    public var equals: TypeID? = nil
    /// The function type a function-type bound asks the argument to fit (§7.4).
    public var signature: TypeID? = nil
    /// A `const` predicate, and the argument each parameter it may name stands for.
    public var predicate: ExprID? = nil
    public var file: FileID? = nil
    public var positions: [SymbolID: Int] = [:]
}

/// What a protocol's `where` says of a member further down.
public struct ProtocolWhereRequirement: Sendable {
    public let steps: [(protocolSym: SymbolID, name: String)]
    public let bounds: [TypeID]
    public let equals: TypeID?
}

public struct EnumSymbol: Sendable {
    /// `where` predicates over `const` parameters (§7.2).
    public var wherePredicates: [ExprID] = []
    public let name: String
    public let visibility: Visibility
    public let modifiers: [StructModifier]
    public let attributes: [Attribute]
    public let declFileID: FileID
    public let declModuleID: ModuleID
    public let span: SourceSpan
    public var genericParams: [GenericParamInfo] = []
    public var rawType: TypeID? = nil
    public var cases: [EnumCaseInfo] = []
    public var methods: [String: SymbolID] = [:]
    public var staticMethods: [String: SymbolID] = [:]
    public var consts: [String: SymbolID] = [:]
    public var isAssertedSendable: Bool = false
    public var isAssertedShareable: Bool = false
    public var assertedSendableNeeds: [AssertedNeed] = []
    public var assertedShareableNeeds: [AssertedNeed] = []
    public var isBuiltin: Bool = false
    public var hasDeinit: Bool = false
    public var isDeinitNoPanic: Bool = false
    public var deinitWithout: [TypeID] = []
    public var isDeinitNoFloat: Bool = false
}

public struct ProtocolSymbol: Sendable {
    public var whereRequirements: [ProtocolWhereRequirement] = []
    public var wherePredicates: [ExprID] = []
    public let name: String
    public let visibility: Visibility
    public let attributes: [Attribute]
    public let declFileID: FileID
    public let declModuleID: ModuleID
    public let span: SourceSpan
    public var genericParams: [GenericParamInfo] = []
    public var superProtocols: [TypeID] = []
    public var assocTypes: [String: [TypeID]] = [:]
    /// `using Name` and `throws Name` members, with their bounds (§7.3).
    public var assocRows: [String: [TypeID]] = [:]
    public var assocSets: [String: [TypeID]] = [:]
    public var methods: [String: SymbolID] = [:]
    public var comptimeRequirements: [(fileID: FileID, block: Block, span: SourceSpan)] = []
    public var reflectiveDefaults: [String: (fileID: FileID, declID: DeclID, symID: SymbolID)] = [:]
    public var isSealed: Bool { attributes.contains { $0.name == "sealed" } }
    public var isBuiltin: Bool = false
}

public struct FuncSymbol: Sendable {
    /// `where` predicates over `const` parameters (§7.2).
    public var wherePredicates: [ExprID] = []
    public let name: String
    public let visibility: Visibility
    public let attributes: [Attribute]
    public let isComptime: Bool
    public let isStatic: Bool
    public let receiverMode: ParamMode?
    public let declFileID: FileID
    public let declModuleID: ModuleID
    public let ownerType: SymbolID?
    public let span: SourceSpan
    public var genericParams: [GenericParamInfo] = []
    public var params: [FuncParamInfo] = []
    public var capabilities: [CapEntry] = []
    /// What `@without(...)` promises the whole call does not use (SPEC §8.5).
    public var without: [TypeID] = []
    public var throwsType: TypeID? = nil
    public var returnType: TypeID
    /// The `@stack(max:)` of a protocol requirement (§12.7).
    public var stackBudget: UInt64? = nil
    public var isVariadic: Bool = false
    /// `@extern` and declared without a body: calling it needs `Extern` (§12).
    public var isForeign: Bool = false
    /// Its body is in another image, and only its interface is here (§13.1).
    public var isOpaque: Bool = false
    /// The bounds the generic `extension` that declares a method adds to the
    /// target's parameters, which hold in its body and are asked of a caller.
    public var extensionBounds: [SymbolID: [TypeID]] = [:]
    /// What that `extension` writes outright: the method is of `Box[Int]` alone.
    public var extensionArguments: [SymbolID: TypeID] = [:]
    public var isBuiltin: Bool = false
}

public struct ConstSymbol: Sendable {
    public let name: String
    public let visibility: Visibility
    public let declFileID: FileID
    public let declModuleID: ModuleID
    public let span: SourceSpan
    public var type: TypeID
    public var value: ConstArgValue? = nil
}

public struct StaticSymbol: Sendable {
    public let name: String
    public let visibility: Visibility
    public let isNoInit: Bool
    public let declFileID: FileID
    public let declModuleID: ModuleID
    public let span: SourceSpan
    public var type: TypeID
    /// Declared `@thread_local`.
    public var isThreadLocal: Bool = false
    public var isExtern: Bool = false
    /// `@weak`: the symbol may be missing, so its address is an Optional (§4.3).
    public var isWeak: Bool = false
    /// Its storage is in another image (§13.1).
    public var isOpaque: Bool = false
}

public struct TypeAliasSymbol: Sendable {
    public let name: String
    public let visibility: Visibility
    public let declFileID: FileID
    public let declModuleID: ModuleID
    public let decl: TypeAliasDecl
    public var genericParams: [GenericParamInfo] = []
}

public enum SymbolKind: Sendable {
    case typeAlias(TypeAliasSymbol)
    case `struct`(StructSymbol)
    case `enum`(EnumSymbol)
    case `protocol`(ProtocolSymbol)
    case `func`(FuncSymbol)
    case `const`(ConstSymbol)
    case `staticVar`(StaticSymbol)
    case genericTypeParam(name: String, isBrand: Bool)
    case genericConstParam(name: String, type: TypeID)
    case capabilityRowParam(name: String)
    case builtinCapability(name: String)
}

public struct ModuleInfo: Sendable {
    public let id: ModuleID
    public let fullName: String
    public let shortName: String
    public let isLibrary: Bool
    public var files: [FileID] = []
    public var members: [String: SymbolID] = [:]
}

/// Central table of modules, symbols, and compiler-known core types.
public final class SymbolTable {
    public private(set) var modules: [ModuleInfo] = []
    private var moduleByName: [String: ModuleID] = [:]
    public private(set) var symbols: [SymbolKind] = []
    public private(set) var conformances: [ConformanceKey: ConformanceInfo] = [:]
    public private(set) var primitiveMethods: [PrimitiveKind: [String: SymbolID]] = [:]
    /// Struct symbols that appear in any `using` capability row anywhere in the program (§8.3).
    public private(set) var structCapabilities: Set<SymbolID> = []

    // Core built-in handles
    public let coreModuleID: ModuleID
    public let optionalSym: SymbolID
    public let resultSym: SymbolID
    public let ptrSym: SymbolID
    public let mutPtrSym: SymbolID
    public let spanSym: SymbolID
    public let mutSpanSym: SymbolID
    /// The sequence `MutSpan.chunks` gives: a writable view of the whole, piece by piece.
    public let mutChunksSym: SymbolID
    public let rawCellSym: SymbolID
    /// What `a..<b` and `a..b` make (§7.5). No program can write its name.
    public let rangeSym: SymbolID
    public let fiberSym: SymbolID
    /// The lane type of `select` (§11).
    public let selectLaneParam: SymbolID
    public let atomicSym: SymbolID
    public let memoryOrderSym: SymbolID
    public let typeSym: SymbolID
    public let fieldSym: SymbolID
    public let caseSym: SymbolID
    public let typeKindSym: SymbolID
    public let cfgSym: SymbolID
    public let cfgArchSym: SymbolID
    public let cfgOsSym: SymbolID
    public let cfgEndianSym: SymbolID
    public let cfgProfileSym: SymbolID
    public let embedBytesSym: SymbolID

    // Built-in marker protocols
    public let primitiveProtoSym: SymbolID
    public let trivialProtoSym: SymbolID
    public let copyableProtoSym: SymbolID
    public let discardableProtoSym: SymbolID
    public let escapableProtoSym: SymbolID
    public let sendableProtoSym: SymbolID
    public let shareableProtoSym: SymbolID

    // Built-in standard derivable protocols (§10)
    public let eqProtoSym: SymbolID
    public let hashProtoSym: SymbolID
    public let cloneProtoSym: SymbolID
    public let ordProtoSym: SymbolID
    public let hasherProtoSym: SymbolID
    public let orderingSym: SymbolID
    public let iteratorProtoSym: SymbolID

    // Built-in capabilities
    public private(set) var builtinCapabilities: [String: SymbolID] = [:]

    // Built-in intrinsics
    public let volatileLoadSym: SymbolID
    public let volatileStoreSym: SymbolID
    public let assertSym: SymbolID

    public init(types: TypeTable) {
        let coreMod = ModuleID(0)
        self.coreModuleID = coreMod
        var mods: [ModuleInfo] = [ModuleInfo(id: coreMod, fullName: "core", shortName: "core", isLibrary: true)]
        let modByName: [String: ModuleID] = ["core": coreMod]
        var syms: [SymbolKind] = []
        var caps: [String: SymbolID] = [:]

        let dummySpan = SourceSpan(fileID: FileID(0), start: 0, end: 0)
        let dummyFile = FileID(0)

        func addSym(_ kind: SymbolKind) -> SymbolID {
            let id = SymbolID(UInt32(syms.count))
            syms.append(kind)
            return id
        }

        func addBuiltinStruct(_ name: String, modifiers: [StructModifier] = [], typeParams: [String] = []) -> SymbolID {
            var s = StructSymbol(
                name: name,
                visibility: .public,
                modifiers: modifiers,
                attributes: [],
                declFileID: dummyFile,
                declModuleID: coreMod,
                span: dummySpan,
                isBuiltin: true
            )
            for tp in typeParams {
                let tpSym = addSym(.genericTypeParam(name: tp, isBrand: false))
                s.genericParams.append(GenericParamInfo(symbol: tpSym, name: tp, kind: .type(bounds: [])))
            }
            let id = addSym(.struct(s))
            mods[0].members[name] = id
            return id
        }

        func addBuiltinEnum(_ name: String, cases: [String], typeParams: [String] = []) -> SymbolID {
            var e = EnumSymbol(
                name: name,
                visibility: .public,
                modifiers: [],
                attributes: [],
                declFileID: dummyFile,
                declModuleID: coreMod,
                span: dummySpan,
                isBuiltin: true
            )
            for tp in typeParams {
                let tpSym = addSym(.genericTypeParam(name: tp, isBrand: false))
                e.genericParams.append(GenericParamInfo(symbol: tpSym, name: tp, kind: .type(bounds: [])))
            }
            e.cases = cases.map { EnumCaseInfo(name: $0, payloads: [], rawValue: nil, span: dummySpan) }
            let id = addSym(.enum(e))
            mods[0].members[name] = id
            return id
        }

        func addBuiltinProto(_ name: String) -> SymbolID {
            let p = ProtocolSymbol(
                name: name,
                visibility: .public,
                attributes: [],
                declFileID: dummyFile,
                declModuleID: coreMod,
                span: dummySpan,
                isBuiltin: true
            )
            let id = addSym(.protocol(p))
            mods[0].members[name] = id
            return id
        }

        let optionalSym = addBuiltinEnum("Optional", cases: ["none", "some"], typeParams: ["T"])
        let resultSym = addBuiltinEnum("Result", cases: ["ok", "err"], typeParams: ["T", "E"])
        // `ok(T)` and `err(E)` (§9).
        if case .enum(var result) = syms[Int(resultSym.rawValue)] {
            result.cases = zip(result.cases, result.genericParams).map { c, param in
                EnumCaseInfo(name: c.name, payloads: [(nil, types.intern(.typeParam(param.symbol)))], rawValue: nil, span: dummySpan)
            }
            syms[Int(resultSym.rawValue)] = .enum(result)
        }
        let ptrSym = addBuiltinStruct("Ptr", typeParams: ["T"])
        let mutPtrSym = addBuiltinStruct("MutPtr", typeParams: ["T"])
        let spanSym = addBuiltinStruct("Span", modifiers: [.nonescaping], typeParams: ["T"])
        let mutSpanSym = addBuiltinStruct("MutSpan", modifiers: [.unique, .nonescaping], typeParams: ["T"])
        let mutChunksSym = addBuiltinStruct("MutChunks", modifiers: [.unique, .nonescaping], typeParams: ["T"])
        let rawCellSym = addBuiltinStruct("RawCell", typeParams: ["T"])
        let rangeSym = addBuiltinStruct("$Range", typeParams: ["T"])
        if case .struct(var range) = syms[Int(rangeSym.rawValue)], let param = range.genericParams.first {
            range.fields = ["lower", "upper"].map {
                FieldInfo(name: $0, visibility: .private, isMutable: false, type: types.intern(.typeParam(param.symbol)),
                          declFileID: dummyFile, declModuleID: coreMod, span: dummySpan)
            }
            syms[Int(rangeSym.rawValue)] = .struct(range)
        }
        let atomicSym = addBuiltinStruct("Atomic", modifiers: [.unique], typeParams: ["T"])
        let memoryOrderSym = addBuiltinEnum("MemoryOrder", cases: ["relaxed", "acquire", "release", "acqRel", "seqCst"])
        let typeKindSym = addBuiltinEnum(
            "TypeKind",
            cases: ["primitive", "record", "sum", "tuple", "array", "optional", "pointer", "view", "cell", "atomic", "function", "fiber", "errors", "existential"]
        )
        let typeSym = addBuiltinStruct("Type")
        let fieldSym = addBuiltinStruct("Field")
        let caseSym = addBuiltinStruct("Case")
        let cfgSym = addBuiltinStruct("Cfg")
        let cfgArchSym = addBuiltinEnum("CfgArch", cases: ["aarch64", "x86_64", "riscv64", "arm", "wasm32"])
        let cfgOsSym = addBuiltinEnum("CfgOs", cases: ["freestanding", "macos", "linux", "windows", "uefi"])
        let cfgEndianSym = addBuiltinEnum("CfgEndian", cases: ["little", "big"])
        let cfgProfileSym = addBuiltinEnum("CfgProfile", cases: ["debug", "release"])
        let cfgConstSym = addSym(.const(ConstSymbol(
            name: "cfg",
            visibility: .public,
            declFileID: dummyFile,
            declModuleID: coreMod,
            span: dummySpan,
            type: types.intern(.nominal(cfgSym, [])),
            value: nil
        )))
        mods[0].members["cfg"] = cfgConstSym

        // Marker protocols
        let primitiveProtoSym = addBuiltinProto("Primitive")
        let trivialProtoSym = addBuiltinProto("Trivial")
        let copyableProtoSym = addBuiltinProto("Copyable")
        let discardableProtoSym = addBuiltinProto("Discardable")
        let escapableProtoSym = addBuiltinProto("Escapable")
        let sendableProtoSym = addBuiltinProto("Sendable")
        let shareableProtoSym = addBuiltinProto("Shareable")

        // Standard protocols and the types they use (§7.3)
        let eqProtoSym = addBuiltinProto("Eq")
        let hashProtoSym = addBuiltinProto("Hash")
        let cloneProtoSym = addBuiltinProto("Clone")
        let ordProtoSym = addBuiltinProto("Ord")

        /// Gives a standard protocol its requirements. Conformances to it are then
        /// checked like those to any other.
        func declare(_ proto: SymbolID, refining supers: [SymbolID] = [], _ requirements: [(String, SymbolID)]) {
            guard case .protocol(var p) = syms[Int(proto.rawValue)] else { return }
            p.isBuiltin = false
            p.superProtocols = supers.map { types.intern(.nominal($0, [])) }
            p.methods = Dictionary(uniqueKeysWithValues: requirements)
            syms[Int(proto.rawValue)] = .protocol(p)
        }
        func requirement(
            _ name: String, of owner: SymbolID, receiver: ParamMode? = nil,
            generics: [GenericParamInfo] = [], params: [FuncParamInfo] = [], returns: TypeID
        ) -> (String, SymbolID) {
            var f = FuncSymbol(
                name: name, visibility: .public, attributes: [], isComptime: false, isStatic: false, receiverMode: receiver,
                declFileID: dummyFile, declModuleID: coreMod, ownerType: owner, span: dummySpan, returnType: returns)
            f.genericParams = generics
            f.params = params
            return (name, addSym(.func(f)))
        }
        func selfType(_ proto: SymbolID) -> TypeID { types.intern(.nominal(proto, [])) }
        func other(_ proto: SymbolID) -> [FuncParamInfo] {
            [FuncParamInfo(label: nil, name: "other", mode: .read, type: selfType(proto), hasDefault: false)]
        }

        let orderingSym = addBuiltinEnum("Ordering", cases: [])
        if case .enum(var ordering) = syms[Int(orderingSym.rawValue)] {
            ordering.rawType = types.int8Type
            ordering.cases = [("less", -1), ("equal", 0), ("greater", 1)].map {
                EnumCaseInfo(name: $0.0, payloads: [], rawValue: .int(Int64($0.1)), span: dummySpan)
            }
            syms[Int(orderingSym.rawValue)] = .enum(ordering)
        }
        let hasherProtoSym = addBuiltinProto("Hasher")
        let bytes = FuncParamInfo(
            label: nil, name: "bytes", mode: .read, type: types.intern(.nominal(spanSym, [.type(types.uint8Type)])), hasDefault: false)
        declare(hasherProtoSym, [
            requirement("write", of: hasherProtoSym, receiver: .inout, params: [bytes], returns: types.unitType),
            requirement("finish", of: hasherProtoSym, returns: types.uint64Type),
        ])
        declare(eqProtoSym, [requirement("eq", of: eqProtoSym, params: other(eqProtoSym), returns: types.boolType)])
        declare(ordProtoSym, refining: [eqProtoSym], [
            requirement("compare", of: ordProtoSym, params: other(ordProtoSym), returns: types.intern(.nominal(orderingSym, []))),
        ])
        let hasher = addSym(.genericTypeParam(name: "H", isBrand: false))
        declare(hashProtoSym, refining: [eqProtoSym], [
            requirement(
                "hash", of: hashProtoSym,
                generics: [GenericParamInfo(symbol: hasher, name: "H", kind: .type(bounds: [selfType(hasherProtoSym)]))],
                params: [FuncParamInfo(label: "into", name: "hasher", mode: .inout, type: types.intern(.typeParam(hasher)), hasDefault: false)],
                returns: types.unitType),
        ])
        declare(cloneProtoSym, [requirement("clone", of: cloneProtoSym, returns: selfType(cloneProtoSym))])

        // `protocol Iterator { type Element; inout func next() -> Element? }` (§7.5).
        let iteratorProtoSym = addBuiltinProto("Iterator")
        let iteratorSelf = types.intern(.nominal(iteratorProtoSym, []))
        var nextFn = FuncSymbol(
            name: "next", visibility: .public, attributes: [], isComptime: false, isStatic: false, receiverMode: .inout,
            declFileID: dummyFile, declModuleID: coreMod, ownerType: iteratorProtoSym, span: dummySpan,
            returnType: types.optional(types.intern(.assocType(base: iteratorSelf, protocolSym: iteratorProtoSym, name: "Element"))))
        nextFn.params = []
        let nextSym = addSym(.func(nextFn))
        if case .protocol(var iterator) = syms[Int(iteratorProtoSym.rawValue)] {
            // Conformances to it are checked like those to any other protocol.
            iterator.isBuiltin = false
            iterator.assocTypes = ["Element": []]
            iterator.methods = ["next": nextSym]
            syms[Int(iteratorProtoSym.rawValue)] = .protocol(iterator)
        }

        // Built-in capabilities
        for capName in ["RawMemory", "Mmio", "Asm", "Extern", "Alloc", "Io", "Clock", "Suspend"] {
            let capSym = addSym(.builtinCapability(name: capName))
            caps[capName] = capSym
            mods[0].members[capName] = capSym
        }

        // Fibers (§12.7): a one-word `linear` type and six operations.
        let fiberSym = addBuiltinStruct("Fiber", modifiers: [.linear])
        let rawMemory = CapEntry(cap: types.intern(.nominal(caps["RawMemory"]!, [])), isInout: false)
        let suspend = CapEntry(cap: types.intern(.nominal(caps["Suspend"]!, [])), isInout: false)
        let fiberTy = types.intern(.nominal(fiberSym, []))
        let stackTy = types.intern(.nominal(mutPtrSym, [.type(types.uint8Type)]))
        /// `linear () using Suspend -> Unit`, escaping or not.
        func body(nonescaping: Bool) -> TypeID {
            types.function(
                traits: .linear, isNonescaping: nonescaping, params: [], capabilities: [suspend], returnType: types.unitType)
        }
        func operation(
            _ name: String, receiver: ParamMode? = nil, params: [FuncParamInfo] = [],
            row: CapEntry? = nil, returns: TypeID, isStatic: Bool, owner: SymbolID?
        ) -> SymbolID {
            var f = FuncSymbol(
                name: name, visibility: .public, attributes: [], isComptime: false, isStatic: isStatic,
                receiverMode: receiver, declFileID: dummyFile, declModuleID: coreMod, ownerType: owner,
                span: dummySpan, returnType: returns, isBuiltin: true)
            f.params = params
            f.capabilities = row.map { [$0] } ?? []
            return addSym(.func(f))
        }
        func param(_ label: String?, _ name: String, _ mode: ParamMode, _ type: TypeID) -> FuncParamInfo {
            FuncParamInfo(label: label, name: name, mode: mode, type: type, hasDefault: false)
        }
        let stack = param(nil, "stack", .read, stackTy)
        let start = operation(
            "start", params: [stack, param(nil, "body", .sink, body(nonescaping: false))],
            row: rawMemory, returns: fiberTy, isStatic: true, owner: fiberSym)
        let startBorrowed = operation(
            "startBorrowed", params: [stack, param(nil, "body", .sink, body(nonescaping: true))],
            row: rawMemory, returns: fiberTy, isStatic: true, owner: fiberSym)
        let resume = operation(
            "resume", receiver: .sink, row: rawMemory, returns: types.optional(fiberTy), isStatic: false, owner: fiberSym)
        let pause = operation("pause", row: suspend, returns: types.unitType, isStatic: true, owner: fiberSym)
        let stackAddress = operation("stackAddress", row: suspend, returns: types.uintType, isStatic: true, owner: fiberSym)
        if case .struct(var s) = syms[Int(fiberSym.rawValue)] {
            s.methods = ["resume": resume]
            s.staticMethods = ["start": start, "startBorrowed": startBorrowed, "pause": pause, "stackAddress": stackAddress]
            syms[Int(fiberSym.rawValue)] = .struct(s)
        }
        mods[0].members["stackSize"] = operation(
            "stackSize", params: [param("of", "body", .read, body(nonescaping: true))],
            returns: types.intType, isStatic: false, owner: nil)

        // `select(mask, t, f)`, lane by lane (§11).
        let tSelect = addSym(.genericTypeParam(name: "T", isBrand: false))
        let nSelect = addSym(.genericConstParam(name: "N", type: types.intType))
        let laneTy = types.intern(.typeParam(tSelect))
        let lanesTy = types.array(element: laneTy, count: .param(nSelect))
        var selectFn = FuncSymbol(
            name: "select", visibility: .public, attributes: [], isComptime: false, isStatic: false, receiverMode: nil,
            declFileID: dummyFile, declModuleID: coreMod, ownerType: nil, span: dummySpan, returnType: lanesTy,
            isBuiltin: true)
        selectFn.genericParams = [
            GenericParamInfo(symbol: tSelect, name: "T", kind: .type(bounds: [])),
            GenericParamInfo(symbol: nSelect, name: "N", kind: .constant(types.intType)),
        ]
        selectFn.params = [
            param(nil, "mask", .read, types.array(element: types.boolType, count: .param(nSelect))),
            param(nil, "t", .read, lanesTy), param(nil, "f", .read, lanesTy),
        ]
        mods[0].members["select"] = addSym(.func(selectFn))

        // Built-in intrinsics
        let tParamLoad = addSym(.genericTypeParam(name: "T", isBrand: false))
        let tLoadTy = types.intern(.typeParam(tParamLoad))
        let ptrT = types.intern(.nominal(ptrSym, [.type(tLoadTy)]))
        var vLoad = FuncSymbol(
            name: "volatileLoad",
            visibility: .public,
            attributes: [],
            isComptime: false,
            isStatic: false,
            receiverMode: nil,
            declFileID: dummyFile,
            declModuleID: coreMod,
            ownerType: nil,
            span: dummySpan,
            returnType: tLoadTy,
            isBuiltin: true
        )
        vLoad.genericParams = [GenericParamInfo(symbol: tParamLoad, name: "T", kind: .type(bounds: []))]
        vLoad.params = [FuncParamInfo(label: nil, name: "ptr", mode: .read, type: ptrT, hasDefault: false)]
        let volatileLoadSym = addSym(.func(vLoad))
        mods[0].members["volatileLoad"] = volatileLoadSym

        let tParamStore = addSym(.genericTypeParam(name: "T", isBrand: false))
        let tStoreTy = types.intern(.typeParam(tParamStore))
        let mutPtrT = types.intern(.nominal(mutPtrSym, [.type(tStoreTy)]))
        var vStore = FuncSymbol(
            name: "volatileStore",
            visibility: .public,
            attributes: [],
            isComptime: false,
            isStatic: false,
            receiverMode: nil,
            declFileID: dummyFile,
            declModuleID: coreMod,
            ownerType: nil,
            span: dummySpan,
            returnType: types.unitType,
            isBuiltin: true
        )
        vStore.genericParams = [GenericParamInfo(symbol: tParamStore, name: "T", kind: .type(bounds: []))]
        vStore.params = [
            FuncParamInfo(label: nil, name: "ptr", mode: .read, type: mutPtrT, hasDefault: false),
            FuncParamInfo(label: nil, name: "value", mode: .read, type: tStoreTy, hasDefault: false),
        ]
        let volatileStoreSym = addSym(.func(vStore))
        mods[0].members["volatileStore"] = volatileStoreSym

        var panicFn = FuncSymbol(
            name: "panic",
            visibility: .public,
            attributes: [],
            isComptime: false,
            isStatic: false,
            receiverMode: nil,
            declFileID: dummyFile,
            declModuleID: coreMod,
            ownerType: nil,
            span: dummySpan,
            returnType: types.neverType,
            isBuiltin: true
        )
        panicFn.params = [FuncParamInfo(label: nil, name: "msg", mode: .read, type: types.strConstType, hasDefault: false)]
        mods[0].members["panic"] = addSym(.func(panicFn))

        // §12.2
        var compilerFenceFn = FuncSymbol(
            name: "compilerFence", visibility: .public, attributes: [], isComptime: false, isStatic: false, receiverMode: nil,
            declFileID: dummyFile, declModuleID: coreMod, ownerType: nil, span: dummySpan, returnType: types.unitType,
            isBuiltin: true)
        compilerFenceFn.params = []
        mods[0].members["compilerFence"] = addSym(.func(compilerFenceFn))
        var atomicFenceFn = FuncSymbol(
            name: "atomicFence", visibility: .public, attributes: [], isComptime: false, isStatic: false, receiverMode: nil,
            declFileID: dummyFile, declModuleID: coreMod, ownerType: nil, span: dummySpan, returnType: types.unitType,
            isBuiltin: true)
        atomicFenceFn.params = [FuncParamInfo(label: nil, name: "order", mode: .read, type: types.intern(.nominal(memoryOrderSym, [])), hasDefault: false)]
        mods[0].members["atomicFence"] = addSym(.func(atomicFenceFn))

        var assertFn = FuncSymbol(
            name: "assert",
            visibility: .public,
            attributes: [],
            isComptime: true,
            isStatic: false,
            receiverMode: nil,
            declFileID: dummyFile,
            declModuleID: coreMod,
            ownerType: nil,
            span: dummySpan,
            returnType: types.unitType,
            isBuiltin: true
        )
        assertFn.params = [
            FuncParamInfo(label: nil, name: "cond", mode: .read, type: types.boolType, hasDefault: false),
            FuncParamInfo(label: nil, name: "msg", mode: .read, type: types.strConstType, hasDefault: true),
        ]
        let assertSym = addSym(.func(assertFn))
        mods[0].members["assert"] = assertSym

        // §10: `embedBytes(path)` and `embedSize(path)`. The first is typed at the call.
        var embedded: [SymbolID] = []
        for name in ["embedBytes", "embedSize"] {
            var fn = FuncSymbol(
                name: name, visibility: .public, attributes: [], isComptime: true, isStatic: false, receiverMode: nil,
                declFileID: dummyFile, declModuleID: coreMod, ownerType: nil, span: dummySpan, returnType: types.intType,
                isBuiltin: true)
            fn.params = [FuncParamInfo(label: nil, name: "path", mode: .read, type: types.strConstType, hasDefault: false)]
            embedded.append(addSym(.func(fn)))
            mods[0].members[name] = embedded.last
        }
        embedBytesSym = embedded[0]

        self.modules = mods
        self.moduleByName = modByName
        self.symbols = syms
        self.optionalSym = optionalSym
        self.resultSym = resultSym
        self.ptrSym = ptrSym
        self.mutPtrSym = mutPtrSym
        self.spanSym = spanSym
        self.mutSpanSym = mutSpanSym
        self.mutChunksSym = mutChunksSym
        self.rawCellSym = rawCellSym
        self.rangeSym = rangeSym
        self.fiberSym = fiberSym
        self.selectLaneParam = tSelect
        self.atomicSym = atomicSym
        self.memoryOrderSym = memoryOrderSym
        self.typeKindSym = typeKindSym
        self.typeSym = typeSym
        self.fieldSym = fieldSym
        self.caseSym = caseSym
        self.cfgSym = cfgSym
        self.cfgArchSym = cfgArchSym
        self.cfgOsSym = cfgOsSym
        self.cfgEndianSym = cfgEndianSym
        self.cfgProfileSym = cfgProfileSym
        self.primitiveProtoSym = primitiveProtoSym
        self.trivialProtoSym = trivialProtoSym
        self.copyableProtoSym = copyableProtoSym
        self.discardableProtoSym = discardableProtoSym
        self.escapableProtoSym = escapableProtoSym
        self.sendableProtoSym = sendableProtoSym
        self.shareableProtoSym = shareableProtoSym
        self.eqProtoSym = eqProtoSym
        self.hashProtoSym = hashProtoSym
        self.cloneProtoSym = cloneProtoSym
        self.ordProtoSym = ordProtoSym
        self.hasherProtoSym = hasherProtoSym
        self.orderingSym = orderingSym
        self.iteratorProtoSym = iteratorProtoSym
        self.builtinCapabilities = caps
        self.volatileLoadSym = volatileLoadSym
        self.volatileStoreSym = volatileStoreSym
        self.assertSym = assertSym
        // `derive(Eq, Ord, Hash, Clone) for Ordering`.
        for proto in [eqProtoSym, ordProtoSym, hashProtoSym, cloneProtoSym] {
            _ = registerConformance(
                key: ConformanceKey(target: .nominal(orderingSym), protocolSym: proto),
                info: ConformanceInfo(
                    declFileID: dummyFile, declModuleID: coreMod, isRetroactive: false, assocBindings: [:], methods: [:],
                    span: dummySpan, needs: [], protocolArgs: []))
        }
    }

    public func getOrCreateModule(fullName: String, isLibrary: Bool) -> ModuleID {
        if let existing = moduleByName[fullName] {
            return existing
        }
        let id = ModuleID(UInt32(modules.count))
        let shortName = fullName.split(separator: ".").last.map(String.init) ?? fullName
        modules.append(ModuleInfo(id: id, fullName: fullName, shortName: shortName, isLibrary: isLibrary))
        moduleByName[fullName] = id
        return id
    }

    public func findModule(fullName: String) -> ModuleID? {
        moduleByName[fullName]
    }

    public func addFile(_ fileID: FileID, to moduleID: ModuleID) {
        modules[Int(moduleID.rawValue)].files.append(fileID)
    }

    @discardableResult
    public func addSymbol(_ kind: SymbolKind) -> SymbolID {
        let id = SymbolID(UInt32(symbols.count))
        symbols.append(kind)
        return id
    }

    public func register(_ sym: SymbolID, named name: String, in moduleID: ModuleID) {
        modules[Int(moduleID.rawValue)].members[name] = sym
    }

    /// How often a `struct` or an `enum` has changed.
    public private(set) var shapeVersion = 0

    public func updateSymbol(_ id: SymbolID, _ transform: (inout SymbolKind) -> Void) {
        transform(&symbols[Int(id.rawValue)])
        switch symbols[Int(id.rawValue)] {
        case .struct, .enum: shapeVersion += 1
        default: break
        }
    }

    public func registerConformance(key: ConformanceKey, info: ConformanceInfo) -> Bool {
        if conformances[key] != nil { return false }
        conformances[key] = info
        return true
    }

    public func registerPrimitiveMethod(_ prim: PrimitiveKind, name: String, sym: SymbolID) {
        primitiveMethods[prim, default: [:]][name] = sym
    }

    public func markStructCapability(_ sym: SymbolID) {
        structCapabilities.insert(sym)
    }

    public subscript(_ id: SymbolID) -> SymbolKind {
        symbols[Int(id.rawValue)]
    }

    public subscript(_ id: ModuleID) -> ModuleInfo {
        modules[Int(id.rawValue)]
    }

    public func name(of id: SymbolID) -> String {
        switch symbols[Int(id.rawValue)] {
        case .typeAlias(let a): return a.name
        case .struct(let s): return s.name
        case .enum(let e): return e.name
        case .protocol(let p): return p.name
        case .func(let f): return f.name
        case .const(let c): return c.name
        case .staticVar(let s): return s.name
        case .genericTypeParam(let n, _): return n
        case .genericConstParam(let n, _): return n
        case .capabilityRowParam(let n): return n
        case .builtinCapability(let n): return n
        }
    }

    public func visibilityAndOrigin(of id: SymbolID) -> (Visibility, FileID, ModuleID)? {
        switch symbols[Int(id.rawValue)] {
        case .typeAlias(let a): return (a.visibility, a.declFileID, a.declModuleID)
        case .struct(let s): return (s.visibility, s.declFileID, s.declModuleID)
        case .enum(let e): return (e.visibility, e.declFileID, e.declModuleID)
        case .protocol(let p): return (p.visibility, p.declFileID, p.declModuleID)
        case .func(let f): return (f.visibility, f.declFileID, f.declModuleID)
        case .const(let c): return (c.visibility, c.declFileID, c.declModuleID)
        case .staticVar(let s): return (s.visibility, s.declFileID, s.declModuleID)
        default: return nil
        }
    }
}

extension SymbolTable {
    /// The case of `TypeKind` that `Type.of(T).kind` is (§10).
    public func reflectionKind(of typeID: TypeID, in types: TypeTable) -> String {
        switch types[typeID] {
        case .primitive(let p):
            return p == .str || p == .strConst ? "view" : "primitive"
        case .array: return "array"
        case .optional: return "optional"
        case .tuple: return "tuple"
        case .function, .closure: return "function"
        case .dynBound: return "existential"
        case .errorSet: return "errors"
        case .nominal(let sym, _):
            if sym == ptrSym || sym == mutPtrSym { return "pointer" }
            if sym == spanSym || sym == mutSpanSym || sym == mutChunksSym { return "view" }
            if sym == fiberSym { return "fiber" }
            if sym == rawCellSym { return "cell" }
            if sym == atomicSym { return "atomic" }
            if sym == resultSym { return "sum" }
            if case .enum = self[sym] { return "sum" }
            return "record"
        default:
            return "primitive"
        }
    }
}
