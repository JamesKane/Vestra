import VestraCore
import VestraSema
import VestraSyntax

// The executable IR (docs/09-backend.md §9.3): monomorphic, with every
// destruction and every check written out.

public typealias LocalID = Int
public typealias BlockID = Int
public typealias InstanceID = Int

public enum MIRType: Hashable, Sendable {
    case value(TypeID)
    /// Where a value of that type is.
    case address(TypeID, writable: Bool)

    public var type: TypeID {
        switch self {
        case .value(let t), .address(let t, _): return t
        }
    }
}

public struct MIRLocal: Sendable {
    public enum Kind: Hashable, Sendable {
        case result
        case parameter(Int)
        case binding(String)
        case temporary
        case flag
    }
    public let type: MIRType
    public let kind: Kind
    public let span: SourceSpan
}

public enum Projection: Hashable, Sendable {
    /// By declaration index.
    case field(Int)
    case tupleElement(Int)
    case payload(case: Int, field: Int)
    /// An element of a fixed array, at an index checked beforehand.
    case index(LocalID)
    /// The element of a span so many after the one `pointee` names.
    case element(LocalID)
    /// A word of a `dyn P` or of a `nonescaping` function value, as a pointer:
    /// the data or code, then the table or environment.
    case word(Int)
}

public struct MIRPlace: Hashable, Sendable {
    public enum Base: Hashable, Sendable {
        case local(LocalID)
        case pointee(LocalID)
    }
    public var base: Base
    public var path: [Projection]

    public init(_ base: Base, _ path: [Projection] = []) {
        self.base = base
        self.path = path
    }
    public static func local(_ id: LocalID) -> MIRPlace { MIRPlace(.local(id)) }
    public func appending(_ p: Projection) -> MIRPlace { MIRPlace(base, path + [p]) }
    /// Whether it is the whole of a local's own storage.
    public var isLocal: Bool {
        if case .local = base { return path.isEmpty }
        return false
    }
    public var localID: LocalID {
        switch base {
        case .local(let l), .pointee(let l): return l
        }
    }
}

public enum Constant: Hashable, Sendable {
    /// The low bits of the value, in two's complement.
    case int(UInt64, TypeID)
    /// One of a 128-bit type that 64 bits do not carry.
    case wide(Tag, TypeID)
    case float(Double, TypeID)
    case bool(Bool)
    case unit
    case string([UInt8], TypeID)
}

public enum Operand: Hashable, Sendable {
    case copy(MIRPlace)
    case move(MIRPlace)
    case constant(Constant)

    public var place: MIRPlace? {
        switch self {
        case .copy(let p), .move(let p): return p
        case .constant: return nil
        }
    }
}

public enum ArithMode: String, Hashable, Sendable {
    case wrapping
    case saturating
}

public enum LaneOp: Hashable, Sendable {
    /// Wrapping arithmetic, float arithmetic, division and bitwise operators.
    case binary(BinaryOp)
    /// `[N]Bool`.
    case compare(BinaryOp)
    /// By amounts of any integer type, modulo the width of a lane.
    case shiftWrapping(left: Bool)
    /// `+` or `-`, clamped to the ends of the type (§11).
    case saturating(BinaryOp)
    /// §4.1, of single values too.
    case countOnes, leadingZeros, trailingZeros, byteSwapped
    /// `mask`, `t`, `f`.
    case select
    case sum, min, max
    case shuffle([Int])
    case mulAdd
    /// Whether any divisor lane is zero.
    case anyZeroDivisor
    /// Whether any lane divides the least signed value by -1.
    case anyDivisionOverflow
    /// Whether any lane of the two differs, as `!=` of the lanes has it.
    case anyDiffers
}

public enum Rvalue: Sendable {
    case use(Operand)
    case unary(UnaryOp, Operand)
    case binary(BinaryOp, Operand, Operand, mode: ArithMode)
    /// Whether `a op b` overflows, for `+`, `-` and `*`.
    case overflows(BinaryOp, Operand, Operand)
    /// Whether the value of an integer or float fits the integer type.
    case fits(Operand, TypeID)
    case convert(Operand, TypeID, saturating: Bool)
    /// A tuple, a struct, or the payloads of an enum case, in declaration order.
    case aggregate(TypeID, case: Int?, [Operand])
    case addressOf(MIRPlace)
    /// The case of an enum, as its tag.
    case discriminant(MIRPlace)
    case volatileLoad(MIRPlace)
    case loadUnaligned(MIRPlace)
    case staticAddress(Int)
    case functionAddress(InstanceID)
    /// Lane by lane, on fixed arrays of one length (§11). The numeric
    /// operations apply to single values too.
    case lanes(LaneOp, [Operand])
    /// The value written `count` times, as a fixed array.
    case repeatElement(Operand, count: Int)
    /// Whether the bytes of a span are well-formed UTF-8 (§4.4).
    case validUTF8(MIRPlace)
    /// The same bytes as a value of another type of the same layout.
    case reinterpret(Operand, TypeID)
    /// The data pointer of a span or `Str`, as an address.
    case spanData(MIRPlace)
    /// The second word of a span or `Str`.
    case length(MIRPlace)
    /// How two texts are ordered by their bytes: less than, equal to or more
    /// than zero.
    case textOrder(MIRPlace, MIRPlace)
    /// A span of `count` values from where `data` is.
    case makeView(data: MIRPlace, count: Operand)
    /// A `nonescaping` function value: the code and the address of its captures,
    /// and where it suspends the stack a call of it needs. `captured` holds the
    /// suspending function values that the code reaches through its captures.
    case makeFunction(InstanceID, FunctionEnvironment, captured: [MIRPlace])
    /// A `dyn P`: the address of a value and the table of its methods.
    case makeDyn(data: MIRPlace, table: Int)
    /// The method at `index` in the table that `table` points to.
    case tableSlot(Operand, index: Int)
}

public enum FunctionEnvironment: Sendable {
    case none
    case place(MIRPlace)
    /// What is there now belongs to the function value, which runs once (§7.4).
    case moved(MIRPlace)
    case pointer(Operand)
}

public enum TrapKind: String, Hashable, Sendable {
    case overflow, divideByZero, shiftRange, conversion, nilUnwrap, occupied, bounds, splitRange, tryForce, atomicOrder
}

public struct Call: Sendable {
    /// The function called, or, with `code`, the one whose signature the call has.
    public let callee: InstanceID
    public var arguments: [Operand]
    /// The address of the code, for a call through a value or a table.
    public var code: Operand? = nil
    /// The `nonescaping` function value that is called.
    public var value: MIRPlace? = nil
    /// A `linear` function value that this call runs, and so ends.
    public var consumed: MIRPlace? = nil
}

public enum Statement: Sendable {
    /// Into storage that holds no live value; it destroys nothing.
    case assign(MIRPlace, Rvalue)
    case call(Call, destination: MIRPlace?)
    /// Destroy what is initialized there.
    case drop(MIRPlace)
    /// The value ends here without its `deinit`; its parts live on (§5.7).
    case dissolve(MIRPlace)
    /// A `linear` place the checker proved consumed (§5.5).
    case forget(MIRPlace)
    case scopeEnd([LocalID])
    case volatileStore(MIRPlace, Operand)
    case storeUnaligned(MIRPlace, Operand)
    case atomic(AtomicOp)
    case asm(InlineAsm)
    /// Without an ordering, only the compiler is ordered.
    case fence(Int?)
}

public enum Terminator: Sendable {
    case goto(BlockID)
    case branch(Operand, then: BlockID, else: BlockID)
    case switchInt(Operand, [(Tag, BlockID)], otherwise: BlockID)
    /// A trap of §9.1: panic unless the operand is `expected`.
    case check(Operand, expected: Bool, TrapKind, then: BlockID)
    case panic
    case returnNormally
    case unreachable

    public var successors: [BlockID] {
        switch self {
        case .goto(let b): return [b]
        case .branch(_, let a, let b): return [a, b]
        case .switchInt(_, let cases, let other): return cases.map(\.1) + [other]
        case .check(_, _, _, let next): return [next]
        case .panic, .returnNormally, .unreachable: return []
        }
    }
}

public struct MIRBlock: Sendable {
    public var statements: [(Statement, SourceSpan)] = []
    public var terminator: Terminator = .unreachable
    public var span: SourceSpan
    public init(span: SourceSpan) { self.span = span }
}

public struct MIRParameter: Sendable {
    public let local: LocalID
    /// Passed as an address. A `sink` one is copied into the local on entry.
    public let byPointer: Bool
}

/// A fiber operation of §12.7, as a call's callee (docs/10-fibers.md).
public enum FiberOperation: Hashable, Sendable {
    case start, startBorrowed, resume, pause, stackAddress, stackSize
}

/// One thing that the stack need of a call may be; a need is the largest of
/// several (§12.7).
public indirect enum NeedTerm: Sendable {
    /// The need of the function's own source of that number.
    case source(Int)
    /// The need of a function, given those of its sources in their order.
    case of(InstanceID, [[NeedTerm]])
    /// A declared budget, in bytes before the profile's factor, plus the
    /// largest need among the suspending values passed to the call.
    case budget(UInt64, [[NeedTerm]])
}

/// A function whose need must fit a declared budget, and where it says so.
public struct BudgetCheck: Sendable {
    public let instance: InstanceID
    public let bytes: UInt64
    public let span: SourceSpan
}

public struct MIRFunction: Sendable {
    public enum Convention: Sendable { case vestra, c }
    public enum ForeignConvention: Sendable { case aapcs64, sysv64, win64, riscv64 }
    public var symbolName: String
    public var convention: Convention
    public var parameters: [MIRParameter] = []
    public var result: TypeID
    public var returnsNever = false
    public var locals: [MIRLocal] = []
    /// Block 0 is the entry. A function declared elsewhere has none.
    public var blocks: [MIRBlock] = []
    public var isNoPanic = false
    /// A `public` function with a C convention that is not hidden, which a
    /// `c-library` of its package exports (§13).
    public var isLibraryExport = false
    /// An item of an interface that the image offers to others (§13.1).
    public var isInterfaceExport = false
    /// Defined in another image (§13.1).
    public var isImported = false
    public var isExported = false
    public var isPanicHandler = false
    /// The C ABI that `convention` `.c` follows.
    public var foreign: ForeignConvention? = nil
    /// Written by name, such as `@extern("sysv64")`, rather than the platform's.
    public var isNamedConvention = false
    public var isVariadic = false
    public var section: String? = nil
    public var visibility: String? = nil
    public var isWeak = false
    public var isNaked = false
    public var isInterrupt = false
    public var inline: String? = nil
    /// LLVM's `target-features`, from `@cpu` and `@nofp`.
    public var features: [String] = []
    public var usesNoFloat = false
    /// Only the signature of calls through values, not a function.
    public var isShape = false
    /// Where the record of the fiber is: the word that `Suspend` is. A function
    /// has one exactly if it may suspend.
    public var suspendLocal: LocalID? = nil
    /// Made by the compiler around what is written, so that nothing in it is
    /// counted beyond its frame (§12.7).
    public var isSynthesized = false
    /// The locals of a closure's body or an adapter that hold, or are where,
    /// the suspending function values its captures reach.
    public var capturedNeeds: [LocalID] = []
    /// The `@stack(max:)` of a signature that calls go through.
    public var budget: UInt64? = nil
    /// Not a function: what code generation does for a call of it.
    public var fiber: FiberOperation? = nil
    /// The code a new fiber runs, whose need `start` and `stackSize` take.
    public var fiberEntry: InstanceID? = nil
    public var span: SourceSpan

    public init(symbolName: String, convention: Convention, result: TypeID, span: SourceSpan) {
        self.symbolName = symbolName
        self.convention = convention
        self.result = result
        self.span = span
    }
}

/// Storage that holds its value before anything runs (§4.3).
public struct MIRStatic: Sendable {
    /// Where `std.process` finds what the program was started with (§13.2).
    public static let argumentWords: Set<String> = ["vestra_argc", "vestra_argv"]

    /// The pointer and count of a string that the value holds.
    public struct StringReference: Sendable {
        public let offset: Int
        public let bytes: [UInt8]
    }
    public var symbolName: String
    public var size: Int
    public var alignment: Int
    /// What a declared `static` is; `nil` for what the compiler makes.
    public var type: TypeID? = nil
    /// Empty where nothing is written here: `@noinit`, or defined elsewhere.
    public var bytes: [UInt8] = []
    public var strings: [StringReference] = []
    public var isConstant = false
    /// A `const` that a `pie` image copies and that holds addresses: the data
    /// holds none, and they are written into each copy (§13.2).
    public var isCopiedWithoutAddresses = false
    public var isExternal = false
    /// As for a function.
    public var isInterfaceExport = false
    /// Defined in another image (§13.1).
    public var isImported = false
    public var isExported = false
    public var isWeak = false
    public var isThreadLocal = false
    public var section: String? = nil
    public var visibility: String? = nil

    public init(symbolName: String, size: Int, alignment: Int) {
        self.symbolName = symbolName
        self.size = size
        self.alignment = alignment
    }
}

/// The methods of one type as one `dyn` type has them (§7.3, §9.7).
public struct MIRWitnessTable: Sendable {
    public var symbolName: String
    public var methods: [InstanceID] = []
    /// The tables of the same type for the protocols this one refines, which
    /// follow the methods.
    public var parents: [Int] = []
}

public struct MIRProgram: Sendable {
    public var functions: [MIRFunction] = []
    public var statics: [MIRStatic] = []
    /// Module-level assembly, in the order written (§12.3).
    public var assembly: [String] = []
    /// The function that destroys a value of each type that needs it.
    public var dropGlue: [TypeID: InstanceID] = [:]
    public var witnessTables: [MIRWitnessTable] = []
    public var budgets: [BudgetCheck] = []
    public var main: InstanceID? = nil
    public var panicHandler: InstanceID? = nil
    public init() {}
}

public enum MIRPrinter {
    public static func print(_ f: MIRFunction, types: TypeTable, symbols: SymbolTable) -> String {
        func name(_ t: MIRType) -> String {
            switch t {
            case .value(let t): return types.format(t, symbols: symbols)
            case .address(let t, let writable): return "&\(writable ? "mut " : "")\(types.format(t, symbols: symbols))"
            }
        }
        func place(_ p: MIRPlace) -> String {
            var out: String
            switch p.base {
            case .local(let l): out = "_\(l)"
            case .pointee(let l): out = "(*_\(l))"
            }
            for step in p.path {
                switch step {
                case .field(let i): out += ".\(i)"
                case .tupleElement(let i): out += ".t\(i)"
                case .payload(let c, let i): out += ".case\(c).\(i)"
                case .index(let l): out += "[_\(l)]"
                case .element(let l): out += "[+_\(l)]"
                case .word(let i): out += ".word\(i)"
                }
            }
            return out
        }
        func operand(_ o: Operand) -> String {
            switch o {
            case .copy(let p): return "copy \(place(p))"
            case .move(let p): return "move \(place(p))"
            case .constant(let c): return "\(c)"
            }
        }
        func rvalue(_ r: Rvalue) -> String {
            switch r {
            case .use(let a): return operand(a)
            case .unary(let op, let a): return "\(op.rawValue)\(operand(a))"
            case .binary(let op, let a, let b, let mode): return "\(mode) \(operand(a)) \(op.rawValue) \(operand(b))"
            case .overflows(let op, let a, let b): return "overflows(\(operand(a)) \(op.rawValue) \(operand(b)))"
            case .fits(let a, let t): return "fits(\(operand(a)), \(types.format(t, symbols: symbols)))"
            case .convert(let a, let t, let saturating): return "\(saturating ? "saturate" : "convert")(\(operand(a)), \(types.format(t, symbols: symbols)))"
            case .aggregate(let t, let c, let parts):
                return "\(types.format(t, symbols: symbols))\(c.map { ".case\($0)" } ?? "")(\(parts.map(operand).joined(separator: ", ")))"
            case .addressOf(let p): return "&\(place(p))"
            case .discriminant(let p): return "discriminant(\(place(p)))"
            case .volatileLoad(let p): return "volatile \(place(p))"
            case .loadUnaligned(let p): return "unaligned \(place(p))"
            case .staticAddress(let id): return "&static\(id)"
            case .functionAddress(let id): return "&#\(id)"
            case .lanes(let op, let a): return "lanes.\(op)(\(a.map(operand).joined(separator: ", ")))"
            case .repeatElement(let a, let n): return "[\(operand(a)); \(n)]"
            case .reinterpret(let a, let t): return "\(operand(a)) as \(types.format(t, symbols: symbols))"
            case .spanData(let p): return "data(\(place(p)))"
            case .length(let p): return "length(\(place(p)))"
            case .textOrder(let a, let b): return "textOrder(\(place(a)), \(place(b)))"
            case .validUTF8(let a): return "validUTF8(\(place(a)))"
            case .makeView(let p, let n): return "view(&\(place(p)), \(operand(n)))"
            case .makeFunction(let id, let environment, _):
                switch environment {
                case .none: return "function #\(id)"
                case .place(let p): return "function #\(id) over &\(place(p))"
                case .moved(let p): return "function #\(id) over move &\(place(p))"
                case .pointer(let p): return "function #\(id) over \(operand(p))"
                }
            case .makeDyn(let p, let t): return "dyn(&\(place(p)), table\(t))"
            case .tableSlot(let t, let i): return "\(operand(t))[\(i)]"
            }
        }
        var out = "func \(f.symbolName) {\n"
        for (i, local) in f.locals.enumerated() { out += "  let _\(i): \(name(local.type))  // \(local.kind)\n" }
        for (i, block) in f.blocks.enumerated() {
            out += "bb\(i):\n"
            for (statement, _) in block.statements {
                switch statement {
                case .assign(let p, let r): out += "  \(place(p)) = \(rvalue(r))\n"
                case .call(let c, let d):
                    out += "  \(d.map { "\(place($0)) = " } ?? "")call \(c.code.map(operand) ?? "#\(c.callee)")"
                    out += "(\(c.arguments.map(operand).joined(separator: ", ")))\(c.consumed.map { " consuming \(place($0))" } ?? "")\n"
                case .drop(let p): out += "  drop \(place(p))\n"
                case .dissolve(let p): out += "  dissolve \(place(p))\n"
                case .forget(let p): out += "  forget \(place(p))\n"
                case .volatileStore(let p, let v): out += "  volatile \(place(p)) = \(operand(v))\n"
                case .storeUnaligned(let p, let v): out += "  unaligned \(place(p)) = \(operand(v))\n"
                case .atomic(let a):
                    out += "  \(a.destination.map { place($0) + " = " } ?? "")atomic \(a.kind.rawValue) \(place(a.place))"
                    out += [a.expected, a.value].compactMap { $0 }.map { " " + operand($0) }.joined() + " \(a.order) \(a.failure)\n"
                case .asm(let a):
                    out += "  \(a.outputs.map { place($0) }.joined(separator: ", ")) asm \(a.template.debugDescription) \(a.constraints)\n"
                case .fence(let order): out += "  fence \(order.map(String.init) ?? "compiler")\n"
                case .scopeEnd(let ls): out += "  end \(ls.map { "_\($0)" }.joined(separator: ", "))\n"
                }
            }
            switch block.terminator {
            case .goto(let b): out += "  goto bb\(b)\n"
            case .branch(let c, let a, let b): out += "  branch \(operand(c)) ? bb\(a) : bb\(b)\n"
            case .switchInt(let v, let cases, let other):
                out += "  switch \(operand(v)) [\(cases.map { "\($0.0): bb\($0.1)" }.joined(separator: ", "))] else bb\(other)\n"
            case .check(let c, let expected, let kind, let next): out += "  check \(operand(c)) == \(expected) else \(kind), then bb\(next)\n"
            case .panic: out += "  panic\n"
            case .returnNormally: out += "  return\n"
            case .unreachable: out += "  unreachable\n"
            }
        }
        return out + "}\n"
    }
}

extension Rvalue {
    /// The places it reads, whether by copy, by move or by address.
    public var places: [MIRPlace] {
        var found = operands.compactMap(\.place)
        switch self {
        case .addressOf(let p), .volatileLoad(let p), .loadUnaligned(let p), .discriminant(let p), .spanData(let p),
             .length(let p), .validUTF8(let p), .makeView(let p, _), .makeDyn(let p, _), .makeFunction(_, .place(let p), _):
            found.append(p)
        case .textOrder(let a, let b):
            found += [a, b]
        default:
            break
        }
        return found
    }
}
