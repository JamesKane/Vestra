import VestraCore
import VestraSema
import VestraSyntax

/// Compact basic block identifier within a `VILFunction`.
public struct BlockID: Hashable, Sendable, Comparable, CustomStringConvertible {
    public let rawValue: Int
    public init(_ rawValue: Int) { self.rawValue = rawValue }
    public static func < (lhs: BlockID, rhs: BlockID) -> Bool { lhs.rawValue < rhs.rawValue }
    public var description: String { "bb\(rawValue)" }
}

/// Compact local/parameter/temporary identifier within a `VILFunction`.
public struct LocalID: Hashable, Sendable, Comparable, CustomStringConvertible {
    public let rawValue: Int
    public init(_ rawValue: Int) { self.rawValue = rawValue }
    public static func < (lhs: LocalID, rhs: LocalID) -> Bool { lhs.rawValue < rhs.rawValue }
    public var description: String { "%\(rawValue)" }
}

/// Compact borrow token identifier within a `VILFunction`.
public struct BorrowID: Hashable, Sendable, Comparable, CustomStringConvertible {
    public let rawValue: Int
    public init(_ rawValue: Int) { self.rawValue = rawValue }
    public static func < (lhs: BorrowID, rhs: BorrowID) -> Bool { lhs.rawValue < rhs.rawValue }
    public var description: String { "b#\(rawValue)" }
}

public enum BorrowMode: String, Equatable, Hashable, Sendable {
    case read
    case inoutMut = "inout"
}

public enum PlaceProjection: Equatable, Hashable, Sendable, CustomStringConvertible {
    case field(name: String, index: Int)
    case constIndex(Int)
    case dynIndex
    case deref

    public var description: String {
        switch self {
        case .field(let name, _): return ".\(name)"
        case .constIndex(let i): return "[\(i)]"
        case .dynIndex: return "[*]"
        case .deref: return ".*"
        }
    }
}

/// A memory location rooted at a local/parameter plus a projection chain (§5.3, §5.7).
public struct Place: Equatable, Hashable, Sendable, CustomStringConvertible {
    public let root: LocalID
    public let projections: [PlaceProjection]

    public init(root: LocalID, projections: [PlaceProjection] = []) {
        self.root = root
        self.projections = projections
    }

    public func appending(_ proj: PlaceProjection) -> Place {
        Place(root: root, projections: projections + [proj])
    }

    public var parent: Place? {
        guard !projections.isEmpty else { return nil }
        return Place(root: root, projections: Array(projections.dropLast()))
    }

    public func isPrefix(of other: Place) -> Bool {
        guard root == other.root, projections.count <= other.projections.count else { return false }
        for i in 0..<projections.count {
            if projections[i] != other.projections[i] { return false }
        }
        return true
    }

    /// §5.3 Rule 4: Two places overlap if they share a root and agree up to the shorter length
    /// (treating `.dynIndex` as overlapping any index into the same array, and `@repr(union)` fields as overlapping).
    public func overlaps(_ other: Place, isUnionAt: ((Place) -> Bool)? = nil) -> Bool {
        guard root == other.root else { return false }
        let minLen = min(projections.count, other.projections.count)
        for i in 0..<minLen {
            let a = projections[i]
            let b = other.projections[i]
            if a == b { continue }
            switch (a, b) {
            case (.dynIndex, .constIndex), (.constIndex, .dynIndex), (.dynIndex, .dynIndex):
                continue
            case (.field, .field):
                if let isUnionAt, isUnionAt(Place(root: root, projections: Array(projections.prefix(i)))) {
                    return true
                }
                return false
            default:
                return false
            }
        }
        return true
    }

    public var description: String {
        "\(root)" + projections.map(\.description).joined()
    }
}

/// Parsed `@bounded(by: p)` or `@bounded(through: p)` entry on a function signature (§5.4).
public struct BoundedEntry: Equatable, Hashable, Sendable {
    public enum Kind: String, Equatable, Hashable, Sendable {
        case by
        case through
    }
    public let kind: Kind
    public let paramName: String
    public let span: SourceSpan

    public init(kind: Kind, paramName: String, span: SourceSpan) {
        self.kind = kind
        self.paramName = paramName
        self.span = span
    }
}

public enum LocalKind: Equatable, Sendable {
    case param(mode: ParamMode)
    case local
    case temp
    case borrowedPattern(source: Place?)
    /// Storage that this function only looks at: a `static`, an element, or
    /// what `?.` reaches. What it names is said in a diagnostic. It `ends` with
    /// its statement where it is a temporary's, and else outlives the function
    /// or lasts as long as the view it was reached through.
    case lent(String, ends: Bool)
    /// An `inout` binding of a pattern: the storage is the scrutinee's (§5.6).
    case inoutPattern(source: Place)
    case closureCapture(outerName: String, isMutable: Bool, outerType: TypeID)
    case dropFlag
}

public struct LocalInfo: Sendable {
    public let id: LocalID
    public let name: String
    public let type: TypeID
    public let isMutable: Bool
    public var kind: LocalKind
    public let scopeDepth: Int
    public let declSpan: SourceSpan
    public let isLinear: Bool
    public let isNonescaping: Bool
    public let isWritableView: Bool
    public let isImplicitlyCopyable: Bool
    public let isCopyable: Bool
    public let hasDeinit: Bool
    public var dropFlagLocal: LocalID?

    public init(
        id: LocalID,
        name: String,
        type: TypeID,
        isMutable: Bool,
        kind: LocalKind,
        scopeDepth: Int,
        declSpan: SourceSpan,
        isLinear: Bool,
        isNonescaping: Bool,
        isWritableView: Bool,
        isImplicitlyCopyable: Bool,
        isCopyable: Bool,
        hasDeinit: Bool,
        dropFlagLocal: LocalID? = nil
    ) {
        self.id = id
        self.name = name
        self.type = type
        self.isMutable = isMutable
        self.kind = kind
        self.scopeDepth = scopeDepth
        self.declSpan = declSpan
        self.isLinear = isLinear
        self.isNonescaping = isNonescaping
        self.isWritableView = isWritableView
        self.isImplicitlyCopyable = isImplicitlyCopyable
        self.isCopyable = isCopyable
        self.hasDeinit = hasDeinit
        self.dropFlagLocal = dropFlagLocal
    }
}

public enum VILOperand: Equatable, Sendable, CustomStringConvertible {
    case place(Place)
    case local(LocalID)
    case constant(String)
    case nilConst
    case unit

    public var description: String {
        switch self {
        case .place(let p): return p.description
        case .local(let l): return l.description
        case .constant(let s): return s
        case .nilConst: return "nil"
        case .unit: return "()"
        }
    }
}

public struct VILCallArg: Equatable, Sendable {
    public let mode: ParamMode
    public let operand: VILOperand
    public let borrowID: BorrowID?
    public let span: SourceSpan

    public init(mode: ParamMode, operand: VILOperand, borrowID: BorrowID? = nil, span: SourceSpan) {
        self.mode = mode
        self.operand = operand
        self.borrowID = borrowID
        self.span = span
    }
}

/// Whether a parameter gives a call's result its sources (§5.4).
public enum Contribution: Equatable, Sendable {
    case none
    /// What the argument views, and the place it is in.
    case by
    /// Only what the argument views.
    case through
}

public struct LoanArg: Equatable, Sendable {
    public let mode: ParamMode
    /// The value passed with `sink`, or the borrow made of a `read` or `inout` argument.
    public let value: LocalID?
    /// The local the argument is, or is in.
    public let root: LocalID?
    public let declaredType: TypeID
    public let isView: Bool
    public let contribution: Contribution
    public var words = CapabilityWords.none
}

/// How an argument stands to the two words of a protocol capability, which belong
/// to the block that bound it (§8.2).
public enum CapabilityWords: Equatable, Sendable {
    case none
    /// The callee takes the words, and may view them where they are.
    case taken
    /// A method of the capability, whose receiver is what the words point at.
    case behind
}

/// What a nonescaping closure borrows of one place (§7.4).
public struct LoanCapture: Equatable, Sendable {
    public let place: Place
    public let mode: BorrowMode
}

/// VIL SSA/place-based instruction inside a `BasicBlock`.
public enum VILInstruction: Sendable {
    // Storage & initialization
    /// A local that begins without a value.
    case declarePlace(LocalID, span: SourceSpan)
    case initPlace(Place, value: VILOperand, isNilInit: Bool, span: SourceSpan)
    case assignPlace(Place, value: VILOperand, isNilAssign: Bool, span: SourceSpan)
    case readPlace(Place, isMut: Bool = false, span: SourceSpan)
    case movePlace(Place, dest: LocalID?, span: SourceSpan)
    case copyPlace(Place, explicit: Bool, dest: LocalID?, span: SourceSpan)
    case destructure(Place, span: SourceSpan)
    case discardValue(LocalID, type: TypeID, span: SourceSpan)
    case arrayInitElement(Place, isNil: Bool, span: SourceSpan)

    // Optional slot state
    case optTake(Place, dest: LocalID?, span: SourceSpan)
    case optPut(Place, value: VILOperand, span: SourceSpan)
    case optReplace(Place, value: VILOperand, dest: LocalID?, span: SourceSpan)
    case assumeKnownNil(Place, span: SourceSpan)
    /// What is known of a value's parts goes with it into an aggregate (§5.7).
    case carryKnownNil(from: VILOperand, to: Place, span: SourceSpan)
    case clearKnownNil(Place, span: SourceSpan)

    // Borrows & views
    case beginBorrow(BorrowID, Place, mode: BorrowMode, span: SourceSpan)
    case endBorrow(BorrowID, span: SourceSpan)

    // Loans (`LoanAnalysis`)
    /// `dest` now views `place`.
    case loanBorrow(dest: LocalID, place: Place, mode: BorrowMode, span: SourceSpan)
    /// `dest` now views what the values in `from` view.
    case loanDerive(dest: LocalID, from: [LocalID], span: SourceSpan)
    /// A value is stored at `dest`, which may be reached through a view.
    case loanStore(dest: Place, value: LocalID?, span: SourceSpan)
    /// `dest` is a nonescaping closure that holds these borrows.
    case loanClosure(dest: LocalID, captures: [LoanCapture], closure: Written)
    /// `dest` was made field by field, from what the closure at `closure` gave.
    case loanMade(dest: LocalID, closure: Written, captures: [LoanCapture])
    /// A function value is used, which is an `inout` access to the place that holds it.
    case loanLend(dest: LocalID, place: Place, span: SourceSpan)
    /// The result of a call takes its sources from the arguments.
    /// The arguments of a call begin to be evaluated (§5.6).
    case callOpen(Int, span: SourceSpan)
    /// An argument that is copied out: its value, borrowed so that it may not be
    /// moved, and nothing more (§5.6).
    case loanCopy(dest: LocalID, place: Place, span: SourceSpan)
    /// `value` is an argument of the call `call`: what was borrowed to make it,
    /// since the call was opened, is that call's own.
    case loanOwn(call: Int, value: LocalID, span: SourceSpan)
    /// `call` and `parent` are those of `callOpen`, where the call has one.
    case loanCall(args: [LoanArg], dest: LocalID?, resultType: TypeID, span: SourceSpan, call: Int? = nil, parent: Int? = nil)
    /// A value that must still be usable here.
    case loanUse(LocalID, span: SourceSpan)
    /// The temporaries of a statement end.
    case tempEnd([LocalID], span: SourceSpan)

    // Calls & operations
    case call(
        calleeSym: SymbolID?,
        calleeName: String,
        isNoPanic: Bool,
        isIndirect: Bool,
        args: [VILCallArg],
        dest: LocalID?,
        span: SourceSpan
    )
    case checkedArith(op: BinaryOp, span: SourceSpan)
    case checkedUnaryNeg(span: SourceSpan)
    case wrappingArith(op: BinaryOp, span: SourceSpan)
    case checkedCast(span: SourceSpan)
    case bitsStore(span: SourceSpan)
    case boundsCheck(span: SourceSpan)
    case forceUnwrap(span: SourceSpan)
    case tryForce(span: SourceSpan)
    case splitOrChunks(span: SourceSpan)
    case atomicOp(isDynamicOrder: Bool, span: SourceSpan)
    case panicCall(span: SourceSpan)
    /// A call, or an `asm`, that does not return: what of `locals` is live is stranded (§5.5).
    case neverReturns(locals: [LocalID], span: SourceSpan)

    // Scope, loop, and deinit markers
    case scopeExit(locals: [LocalID], span: SourceSpan)
    case loopHead(id: Int, span: SourceSpan)
    case consumingLoopBegin(place: Place, span: SourceSpan)
    case consumingLoopEnd(span: SourceSpan)
    case deinitCall(local: LocalID, guardedByFlag: LocalID?, span: SourceSpan)
}

public enum VILTerminator: Equatable, Sendable {
    case br(BlockID)
    case condBr(thenBlock: BlockID, elseBlock: BlockID)
    case switchEnum(targets: [BlockID])
    case returnValue(VILOperand?, span: SourceSpan)
    case throwErr(VILOperand?, span: SourceSpan)
    case panic(span: SourceSpan)
    case unreachable
}

public final class BasicBlock {
    public let id: BlockID
    public let label: String
    public var instructions: [VILInstruction] = []
    public var terminator: VILTerminator = .unreachable
    public var predecessors: [BlockID] = []

    public init(id: BlockID, label: String) {
        self.id = id
        self.label = label
    }

    public var successors: [BlockID] {
        switch terminator {
        case .br(let t): return [t]
        case .condBr(let t, let e): return [t, e]
        case .switchEnum(let ts): return ts
        case .returnValue, .throwErr, .panic, .unreachable: return []
        }
    }
}

/// Complete CFG representation of a Vestra function, method, or closure.
public final class VILFunction {
    public let name: String
    public let symbol: SymbolID?
    public let fileID: FileID
    public let moduleID: ModuleID
    public let isClosure: Bool
    public let isNoPanic: Bool
    public let isPanicHandler: Bool
    /// The capabilities of `@without`.
    public var without: [TypeID] = []
    public var isNoFloat = false
    /// Whether this is a reflective default as one type that adopts it has it.
    public var isAdopted = false
    /// The closures given to `Self.make` here.
    public var makeClosures: Set<Written> = []
    /// Temporaries whose value became part of another, so that nothing is left to destroy.
    public var consumedTemps: Set<LocalID> = []
    /// Temporaries whose value goes on as that of an `if`, a `match` or a `do`;
    /// read by the comparison with the executable IR.
    public var forwardedTemps: Set<LocalID> = []
    /// What a `with` binds: each is live to the end of its block (§12.7).
    public var boundCapabilities: Set<LocalID> = []
    /// The borrows that hold a scrutinee while the guards of its `match` run.
    public var guardedScrutinees: Set<LocalID> = []
    /// What a `with` binds to a place: the capability is that place, so a view of
    /// it is a view of the place.
    public var capabilityHolders: Set<LocalID> = []
    /// The locals that are the capabilities of the row.
    public var rowParams: Set<LocalID> = []
    public let isInterrupt: Bool
    public let returnType: TypeID
    public let throwsType: TypeID?
    public let boundedEntries: [BoundedEntry]
    public let span: SourceSpan

    public var locals: [LocalInfo] = []
    public var blocks: [BasicBlock] = []
    public var nestedClosures: [VILFunction] = []
    /// Bounds of the generic parameters in scope, for marker questions about them.
    public var typeParamBounds: [SymbolID: [TypeID]] = [:]

    /// Records outer places borrowed by this closure (if `isClosure == true`) so caller can emit borrows!
    /// The captures a closure owns, having moved or copied them in: each by its
    /// local here, with the name and the local it was taken from (§7.4).
    public var ownedCaptures: [LocalID: (name: String, outer: LocalID)] = [:]
    /// Of such a capture, the parts that are owned, where not the whole is: the
    /// rest is borrowed, and is not this function's to consume (§7.4).
    public var ownedParts: [LocalID: [[PlaceProjection]]] = [:]
    public var capturedOuterAccesses: [(outerName: String, mode: BorrowMode, isMoved: Bool, span: SourceSpan)] = []

    public var entryBlock: BlockID { BlockID(0) }
    /// What a `loanClosure` of this closure names.
    var written: Written { Written(span, in: fileID) }

    public init(
        name: String,
        symbol: SymbolID?,
        fileID: FileID,
        moduleID: ModuleID,
        isClosure: Bool = false,
        isNoPanic: Bool = false,
        isPanicHandler: Bool = false,
        isInterrupt: Bool = false,
        returnType: TypeID,
        throwsType: TypeID?,
        boundedEntries: [BoundedEntry] = [],
        span: SourceSpan
    ) {
        self.name = name
        self.symbol = symbol
        self.fileID = fileID
        self.moduleID = moduleID
        self.isClosure = isClosure
        self.isNoPanic = isNoPanic
        self.isPanicHandler = isPanicHandler
        self.isInterrupt = isInterrupt
        self.returnType = returnType
        self.throwsType = throwsType
        self.boundedEntries = boundedEntries
        self.span = span
    }

    @discardableResult
    public func addLocal(_ info: LocalInfo) -> LocalID {
        locals.append(info)
        return info.id
    }

    @discardableResult
    public func addBlock(label: String) -> BlockID {
        let id = BlockID(blocks.count)
        blocks.append(BasicBlock(id: id, label: label))
        return id
    }

    public func computePredecessors() {
        for b in blocks { b.predecessors.removeAll() }
        for b in blocks {
            for succ in b.successors {
                if !blocks[succ.rawValue].predecessors.contains(b.id) {
                    blocks[succ.rawValue].predecessors.append(b.id)
                }
            }
        }
    }
}

/// Deterministic textual printer for `vestrac dump-vil` and snapshot tests.
public enum VILPrinter {
    public static func printFunction(_ fn: VILFunction, types: TypeTable, symbols: SymbolTable) -> String {
        var out = ""
        let nopanicStr = fn.isNoPanic ? "@nopanic " : ""
        out += "\(nopanicStr)vil func \(fn.name) -> \(types.format(fn.returnType, symbols: symbols)) {\n"
        for l in fn.locals {
            let flags = [
                l.isMutable ? "var" : "let",
                l.isLinear ? "linear" : nil,
                l.isNonescaping ? "nonescaping" : nil,
                l.hasDeinit ? "deinit" : nil,
            ].compactMap { $0 }.joined(separator: " ")
            out += "  local \(l.id) (\(l.name)): \(types.format(l.type, symbols: symbols)) [\(flags)]\n"
        }
        for bb in fn.blocks {
            out += " \(bb.id) (\(bb.label)):\n"
            for inst in bb.instructions {
                out += "    \(formatInst(inst))\n"
            }
            out += "    \(formatTerm(bb.terminator))\n"
        }
        out += "}\n"
        for c in fn.nestedClosures {
            out += printFunction(c, types: types, symbols: symbols)
        }
        return out
    }

    private static func formatInst(_ inst: VILInstruction) -> String {
        switch inst {
        case .initPlace(let p, let v, let isNil, _): return "init \(p) = \(v)\(isNil ? " [nil]" : "")"
        case .declarePlace(let local, _): return "declare %\(local.rawValue)"
        case .assignPlace(let p, let v, let isNil, _): return "assign \(p) = \(v)\(isNil ? " [nil]" : "")"
        case .readPlace(let p, let isMut, _): return "\(isMut ? "inout_read" : "read") \(p)"
        case .movePlace(let p, let d, _): return "move \(p)\(d.map { " -> \($0)" } ?? "")"
        case .copyPlace(let p, let exp, let d, _): return "\(exp ? "copy" : "implicit_copy") \(p)\(d.map { " -> \($0)" } ?? "")"
        case .destructure(let p, _): return "destructure \(p)"
        case .discardValue(let l, _, _): return "discard \(l)"
        case .arrayInitElement(let p, let isNil, _): return "array_init \(p)\(isNil ? " [nil]" : "")"
        case .optTake(let p, let d, _): return "opt_take \(p)\(d.map { " -> \($0)" } ?? "")"
        case .optPut(let p, let v, _): return "opt_put \(p), \(v)"
        case .optReplace(let p, let v, let d, _): return "opt_replace \(p), \(v)\(d.map { " -> \($0)" } ?? "")"
        case .carryKnownNil(let value, let place, _): return "carry_known_nil \(value) -> \(place)"
        case .assumeKnownNil(let p, _): return "assume_nil \(p)"
        case .clearKnownNil(let p, _): return "clear_nil \(p)"
        case .beginBorrow(let b, let p, let m, _): return "begin_borrow \(b) \(m.rawValue) \(p)"
        case .endBorrow(let b, _): return "end_borrow \(b)"
        case .loanBorrow(let d, let p, let m, _): return "loan_borrow \(d) = \(m.rawValue) \(p)"
        case .loanDerive(let d, let from, _): return "loan_derive \(d) <- [\(from.map(\.description).joined(separator: ", "))]"
        case .loanStore(let d, let v, _): return "loan_store \(d) <- \(v.map(\.description) ?? "-")"
        case .loanClosure(let d, let cs, _):
            return "loan_closure \(d) <- [\(cs.map { "\($0.mode.rawValue) \($0.place)" }.joined(separator: ", "))]"
        case .loanMade(let d, _, _): return "loan_made \(d)"
        case .loanLend(let d, let p, _): return "loan_lend \(d) = \(p)"
        case .callOpen(let call, _): return "call_open \(call)"
        case .loanCopy(let d, let p, _): return "loan_copy \(d) = \(p)"
        case .loanOwn(let call, let value, _): return "loan_own \(call) \(value)"
        case .loanCall(let args, let d, _, _, _, _):
            return "loan_call \(d.map(\.description) ?? "-") <- [\(args.map { $0.value?.description ?? "-" }.joined(separator: ", "))]"
        case .loanUse(let l, _): return "loan_use \(l)"
        case .tempEnd(let ls, _): return "temp_end [\(ls.map(\.description).joined(separator: ", "))]"
        case .call(_, let name, _, _, let args, let d, _):
            let aStr = args.map { "\($0.mode.rawValue) \($0.operand)" }.joined(separator: ", ")
            return "\(d.map { "\($0) = " } ?? "")call \(name)(\(aStr))"
        case .checkedArith(let op, _): return "checked_arith \(op.rawValue)"
        case .checkedUnaryNeg: return "checked_neg"
        case .wrappingArith(let op, _): return "wrapping_arith \(op.rawValue)"
        case .checkedCast: return "checked_cast"
        case .bitsStore: return "bits_store"
        case .boundsCheck: return "bounds_check"
        case .forceUnwrap: return "force_unwrap"
        case .tryForce: return "try_force"
        case .splitOrChunks: return "split_or_chunks"
        case .atomicOp(let dyn, _): return "atomic_op\(dyn ? " [dynamic_order]" : "")"
        case .panicCall: return "panic_call"
        case .neverReturns(let ls, _): return "never_returns [\(ls.map(\.description).joined(separator: ", "))]"
        case .scopeExit(let ls, _): return "scope_exit [\(ls.map(\.description).joined(separator: ", "))]"
        case .loopHead(let id, _): return "loop_head #\(id)"
        case .consumingLoopBegin(let p, _): return "consuming_loop_begin \(p)"
        case .consumingLoopEnd: return "consuming_loop_end"
        case .deinitCall(let l, let flag, _): return "deinit \(l)\(flag.map { " if \($0)" } ?? "")"
        }
    }

    private static func formatTerm(_ term: VILTerminator) -> String {
        switch term {
        case .br(let b): return "br \(b)"
        case .condBr(let t, let e): return "cond_br \(t), \(e)"
        case .switchEnum(let ts): return "switch_enum [\(ts.map(\.description).joined(separator: ", "))]"
        case .returnValue(let v, _): return "return\(v.map { " \($0)" } ?? "")"
        case .throwErr(let v, _): return "throw\(v.map { " \($0)" } ?? "")"
        case .panic: return "panic"
        case .unreachable: return "unreachable"
        }
    }
}
