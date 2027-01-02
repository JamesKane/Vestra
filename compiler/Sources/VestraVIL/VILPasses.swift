import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax

/// Orchestrates the VIL safety verification & lowering passes (§5, §9.1).
public final class VILVerifier {
    public let program: TypedProgram
    public let diagnostics: DiagnosticEngine

    public init(program: TypedProgram, diagnostics: DiagnosticEngine) {
        self.program = program
        self.diagnostics = diagnostics
    }

    /// The `stack-factor` of the profile being built.
    public var stackFactor: UInt64 = 1

    /// Runs the passes on every function (and recursively on every nested closure).
    public func verifyAll(_ functions: [VILFunction]) {
        for fn in functions {
            let count = diagnostics.diagnostics.count
            verify(fn)
            if fn.isAdopted { diagnostics.dropRepeats(from: count) }
        }
        checkInstantiations(functions)
        program.threadboundObligations = obligations
        program.threadboundOwnOnly = ownHeld.reduce(into: [:]) { $0[$1.key] = $1.value.subtracting(closureHeld[$1.key] ?? []) }
        checkBudgets(functions)
    }

    /// The type parameters each function, its closures included, needs not to be
    /// thread-bound.
    private var obligations: [SymbolID: Set<TypeID>] = [:]
    private var ownHeld: [SymbolID: Set<TypeID>] = [:]
    private var closureHeld: [SymbolID: Set<TypeID>] = [:]
    private var opaqueHolders: Set<SymbolID> = []
    private var verifying: SymbolID? = nil

    private var keptAcross: [SymbolID: [SourceSpan: Int]] = [:]
    private var closureKept: [SourceSpan: [SourceSpan: Int]] = [:]

    /// §12.7: a lower bound on what each budgeted function needs. A frame that
    /// makes a suspending call is at least a byte, and holds what lives across it.
    /// What passes this may still be too large; only generated code can tell.
    private func checkBudgets(_ functions: [VILFunction]) {
        func scaled(_ budget: UInt64) -> UInt64 {
            let (bytes, overflow) = budget.multipliedReportingOverflow(by: stackFactor)
            return overflow ? .max : bytes
        }
        var known: [SymbolID: (bytes: UInt64, at: SourceSpan?)] = [:]
        var visiting: Set<SymbolID> = []
        /// The deepest of the suspending calls a frame makes, with what it holds there.
        func deepest(_ calls: [SourceSpan: Int]) -> (bytes: UInt64, at: SourceSpan?) {
            var most: (bytes: UInt64, at: SourceSpan?) = (0, nil)
            for (span, kept) in calls.sorted(by: { $0.key.start < $1.key.start }) {
                var callee: UInt64
                switch program.suspendCallees[span] {
                case .direct(let sym): callee = need(sym).bytes
                case .budget(let bytes): callee = scaled(bytes)
                case .unknown, nil: callee = 0
                }
                // A closure lent to the call is run below it.
                callee &+= (program.closureArguments[span] ?? []).reduce(0) { max($0, deepest(closureKept[$1] ?? [:]).bytes) }
                // An omitted default is run here too.
                let below = (program.defaultSuspendCalls[span] ?? []).reduce(callee) { max($0, need($1).bytes) }
                let total = UInt64(max(kept, 1)) &+ below
                if total > most.bytes { most = (total, span) }
            }
            return most
        }
        func need(_ function: SymbolID) -> (bytes: UInt64, at: SourceSpan?) {
            if let found = known[function] { return found }
            guard visiting.insert(function).inserted else { return (0, nil) }
            let most = deepest(keptAcross[function] ?? [:])
            visiting.remove(function)
            known[function] = most
            return most
        }
        var reported: Set<SourceSpan> = []
        for obligation in program.budgetObligations {
            for fn in functions {
                guard let sym = fn.symbol, case .func(let f) = program.symbols[sym], f.span == obligation.function else { continue }
                let found = need(sym)
                guard found.bytes > scaled(obligation.bytes), let at = found.at, reported.insert(at).inserted else { continue }
                diagnostics.error(
                    .stackBudget,
                    "`\(f.name)` needs at least \(found.bytes) bytes of stack here, and its budget is \(scaled(obligation.bytes)) (§12.7)",
                    at: at)
            }
        }
    }

    /// §12.7: where a type is abstract, the check is made at each instantiation.
    private func checkInstantiations(_ functions: [VILFunction]) {
        var reported: Set<SourceSpan> = []
        var changed = true
        func enclosing(_ span: SourceSpan) -> SymbolID? {
            functions.first(where: {
                $0.span.fileID == span.fileID && $0.span.start <= span.start && span.end <= $0.span.end
            })?.symbol
        }
        func holdsOpaque(_ type: TypeID) -> Bool {
            switch program.types[type] {
            case .someBound(_, let origin): return origin == nil || origin?.parameter != nil
            case .nominal(_, let args):
                return args.contains { if case .type(let t) = $0 { return holdsOpaque(t) }; return false }
            case .optional(let inner), .array(let inner, _): return holdsOpaque(inner)
            case .tuple(let elements): return elements.contains { holdsOpaque($0) }
            default: return false
            }
        }
        // Whether what stands for an abstract type here must itself not be threadbound.
        func passOn(_ argument: TypeID, _ span: SourceSpan) {
            guard let caller = enclosing(span) else { return }
            if holdsOpaque(argument), opaqueHolders.insert(caller).inserted { changed = true }
            for inner in typeParameters(of: argument) where obligations[caller, default: []].insert(inner).inserted {
                changed = true
            }
        }
        func refuse(_ argument: TypeID, _ span: SourceSpan) {
            guard reported.insert(span).inserted else { return }
            diagnostics.error(
                .threadboundSuspend,
                "`\(program.types.format(argument, symbols: program.symbols))` is `@threadbound`, and what is called holds it across a suspending call (§12.7)",
                at: span)
        }
        while changed {
            changed = false
            for given in program.opaqueArguments where opaqueHolders.contains(given.callee) {
                if program.rules.isThreadbound(given.argument) { refuse(given.argument, given.span) }
                else { passOn(given.argument, given.span) }
            }
            for call in program.genericCalls {
                for abstract in (obligations[call.callee] ?? []).sorted(by: { $0.rawValue < $1.rawValue }) {
                    let argument = program.rules.substitute(abstract, with: call.arguments)
                    // What the call does not fix is its own callee's still.
                    guard argument != abstract else { continue }
                    if program.rules.isThreadbound(argument) { refuse(argument, call.span) }
                    else { passOn(argument, call.span) }
                }
            }
        }
    }

    /// The abstract types that `type` is or holds.
    private func typeParameters(of type: TypeID, _ seen: Set<TypeID> = []) -> Set<TypeID> {
        if seen.contains(type) { return [] }
        let next = seen.union([type])
        var found: Set<TypeID> = []
        switch program.types[type] {
        case .typeParam, .assocType: found.insert(type)
        case .nominal(_, let args):
            for case .type(let argument) in args { found.formUnion(typeParameters(of: argument, next)) }
        default: break
        }
        for held in program.rules.directHeldTypes(of: type) { found.formUnion(typeParameters(of: held, next)) }
        return found
    }

    public func verify(_ fn: VILFunction) {
        verify(fn, isLent: false)
    }

    private func loanAnalysis(of fn: VILFunction, reporting diagnostics: DiagnosticEngine) -> LoanAnalysis {
        LoanAnalysis(
            fn: fn, program: program, diagnostics: diagnostics,
            allowedReturn: computeAllowedReturnViewSources(for: fn),
            isUnionPlace: { self.isUnionPlace($0, in: fn) },
            typeOfPlace: { self.resolvePlaceType($0, in: fn) })
    }

    /// Where each closure that is lent in `fn` is written.
    private func lentClosures(of fn: VILFunction) -> Set<Written> {
        Set(fn.blocks.flatMap(\.instructions).compactMap { inst -> Written? in
            if case .loanClosure(_, _, let closure) = inst { return closure }
            return nil
        })
    }

    private func captureStores(lentIn fn: VILFunction) -> [Written: [CaptureStore]] {
        let lent = lentClosures(of: fn)
        var stores: [Written: [CaptureStore]] = [:]
        for closure in fn.nestedClosures where lent.contains(closure.written) {
            closure.computePredecessors()
            var inner = loanAnalysis(of: closure, reporting: DiagnosticEngine())
            inner.isLent = true
            inner.lentStores = captureStores(lentIn: closure)
            inner.lentOwned = owned(lentIn: closure)
            inner.run()
            stores[closure.written, default: []] += inner.captureStores
        }
        return stores
    }

    private func owned(lentIn fn: VILFunction) -> [Written: [String: LocalID]] {
        var owned: [Written: [String: LocalID]] = [:]
        for closure in fn.nestedClosures {
            for capture in closure.ownedCaptures.values { owned[closure.written, default: [:]][capture.name] = capture.outer }
        }
        return owned
    }

    private func verify(_ fn: VILFunction, isLent: Bool) {
        if !fn.isClosure { verifying = fn.symbol }
        fn.computePredecessors()
        let pass1 = runPass1InitAndMove(fn)
        runPass2Linearity(fn, stateAtInst: pass1)
        // The closures lent here are analysed first, for what they store into
        // their captures; what else is wrong in them is reported below.
        let lent = lentClosures(of: fn)
        var loans = loanAnalysis(of: fn, reporting: diagnostics)
        loans.isLent = isLent
        loans.lentStores = captureStores(lentIn: fn)
        loans.lentOwned = owned(lentIn: fn)
        loans.run()
        var suspend = SuspendCheck(
            fn: fn, program: program, diagnostics: diagnostics, loansAtCall: loans.loansAtCall,
            isHeld: { local, block, index in
                guard let states = pass1.stateBefore[block], index < states.count else { return true }
                switch states[index].initState(of: Place(root: local)) {
                case .initialized, .maybeInit: return true
                case .uninit, .moved: return false
                }
            }
        )
        suspend.run()
        if let verifying {
            obligations[verifying, default: []].formUnion(suspend.mustNotBeThreadbound)
            if fn.isClosure {
                closureHeld[verifying, default: []].formUnion(suspend.mustNotBeThreadbound)
            } else {
                ownHeld[verifying, default: []].formUnion(suspend.mustNotBeThreadbound)
            }
        }
        if let verifying, suspend.holdsOpaque { opaqueHolders.insert(verifying) }
        // Of the copies of a reflective default, the most that one of them keeps.
        if !fn.isClosure, let sym = fn.symbol { keptAcross[sym, default: [:]].merge(suspend.keptAcross) { max($0, $1) } }
        if fn.isClosure { closureKept[fn.span, default: [:]].merge(suspend.keptAcross) { max($0, $1) } }
        runPass5NoPanicAndDeinit(fn, stateAtInst: pass1)

        for closure in fn.nestedClosures {
            verify(closure, isLent: lent.contains(closure.written))
        }
    }

    // MARK: - Pass 1: Definite Initialization, Partial Moves & Known-`nil` (§5.2, §5.7)

    public enum InitState: Equatable, Sendable {
        case uninit
        case initialized
        case maybeInit
        case moved(SourceSpan)

        func joined(with other: InitState) -> InitState {
            if self == other { return self }
            switch (self, other) {
            case (.initialized, _), (_, .initialized): return .maybeInit
            case (.maybeInit, _), (_, .maybeInit): return .maybeInit
            case (.moved(let s), .uninit), (.uninit, .moved(let s)): return .moved(s)
            case (.moved(let s1), .moved): return .moved(s1)
            default: return .maybeInit
            }
        }
    }

    public enum NilState: Equatable, Sendable {
        case knownNil
        case unknown

        func joined(with other: NilState) -> NilState {
            (self == .knownNil && other == .knownNil) ? .knownNil : .unknown
        }
    }

    public struct DataflowState: Equatable, Sendable {
        public var initMap: [Place: InitState] = [:]
        public var nilMap: [Place: NilState] = [:]

        func joined(with other: DataflowState) -> DataflowState {
            var res = DataflowState()
            let allInitKeys = Set(initMap.keys).union(other.initMap.keys)
            for k in allInitKeys {
                let a = initState(of: k)
                let b = other.initState(of: k)
                res.initMap[k] = a.joined(with: b)
            }
            // §5.7: Known-nil holds at a join point only if it holds on EVERY incoming path.
            for (k, v) in nilMap where v == .knownNil {
                if other.nilMap[k] == .knownNil {
                    res.nilMap[k] = .knownNil
                }
            }
            return res
        }

        func initState(of place: Place) -> InitState {
            if let exact = initMap[place] { return exact }
            // Inherit from nearest ancestor prefix
            var cur = place.parent
            while let p = cur {
                if let st = initMap[p] { return st }
                cur = p.parent
            }
            return .uninit
        }

        func movedChild(of place: Place) -> (Place, SourceSpan)? {
            for (k, v) in initMap where place.isPrefix(of: k) && k != place {
                if case .moved(let s) = v { return (k, s) }
            }
            return nil
        }

        mutating func setInitialized(_ place: Place) {
            initMap[place] = .initialized
            // Clear any moved/uninit states on descendant fields
            for k in Array(initMap.keys) where place.isPrefix(of: k) && k != place {
                initMap[k] = .initialized
            }
        }

        mutating func setMoved(_ place: Place, at span: SourceSpan) {
            initMap[place] = .moved(span)
            for k in Array(initMap.keys) where place.isPrefix(of: k) && k != place {
                initMap[k] = .moved(span)
            }
        }

        /// Only a constant index names one element (§5.7).
        mutating func setKnownNil(_ place: Place) {
            if !place.projections.contains(.dynIndex) { nilMap[place] = .knownNil }
        }

        /// What is known of a value and of its fields goes with it to its new place (§5.7).
        mutating func carryNil(from operand: VILOperand, to dest: Place) {
            let source: Place
            switch operand {
            case .place(let p): source = p
            case .local(let l): source = Place(root: l)
            default: return
            }
            for (k, v) in nilMap where v == .knownNil && source.isPrefix(of: k) {
                var moved = dest
                for projection in k.projections.dropFirst(source.projections.count) { moved = moved.appending(projection) }
                setKnownNil(moved)
            }
        }

        mutating func clearNilOverlapping(_ place: Place) {
            for k in Array(nilMap.keys) where k.overlaps(place) {
                nilMap.removeValue(forKey: k)
            }
        }
    }

    private struct Pass1Result {
        var stateBefore: [BlockID: [DataflowState]]
        var stateAtEnd: [BlockID: DataflowState]
    }

    private func runPass1InitAndMove(_ fn: VILFunction) -> Pass1Result {
        var blockIn: [BlockID: DataflowState] = [:]
        var blockOut: [BlockID: DataflowState] = [:]
        var visited: Set<BlockID> = []

        // Fixed-point iteration over CFG
        var changed = true
        var iterations = 0
        while changed && iterations < 64 {
            changed = false
            iterations += 1
            for bb in fn.blocks {
                let inState: DataflowState
                if bb.id == fn.entryBlock {
                    inState = DataflowState()
                } else {
                    let predOuts = bb.predecessors.compactMap { blockOut[$0] }
                    if predOuts.isEmpty { continue }
                    inState = predOuts.dropFirst().reduce(predOuts[0]) { $0.joined(with: $1) }
                }
                if !visited.contains(bb.id) || blockIn[bb.id] != inState {
                    visited.insert(bb.id)
                    blockIn[bb.id] = inState
                    var cur = inState
                    for inst in bb.instructions {
                        transferPass1(inst, state: &cur, fn: fn, emitDiagnostics: false)
                    }
                    if blockOut[bb.id] != cur {
                        blockOut[bb.id] = cur
                        changed = true
                    }
                }
            }
        }

        // Final diagnostic & snapshot pass using converged blockIn states
        var stateBefore: [BlockID: [DataflowState]] = [:]
        var stateAtEnd: [BlockID: DataflowState] = [:]
        for bb in fn.blocks {
            guard var cur = blockIn[bb.id] else { continue }
            var instStates: [DataflowState] = []
            instStates.reserveCapacity(bb.instructions.count)
            for inst in bb.instructions {
                instStates.append(cur)
                transferPass1(inst, state: &cur, fn: fn, emitDiagnostics: true)
            }
            stateBefore[bb.id] = instStates
            stateAtEnd[bb.id] = cur

            // §5.7: `inout` parameters must be whole at every return/throw exit.
            switch bb.terminator {
            case .returnValue, .throwErr:
                for local in fn.locals {
                    if case .param(mode: .inout) = local.kind {
                        let p = Place(root: local.id)
                        if case .moved(let mSpan) = cur.initState(of: p) {
                            diagnostics.error(
                                .useAfterMove,
                                "`inout` parameter `\(local.name)` must be re-initialized before function exit (§5.7)",
                                at: fn.span,
                                labels: [DiagnosticLabel(span: mSpan, message: "moved here")]
                            )
                        } else if let (child, mSpan) = cur.movedChild(of: p) {
                            diagnostics.error(
                                .useAfterMove,
                                "field `\(formatPlace(child, in: fn))` of `inout` parameter `\(local.name)` must be re-initialized before function exit (§5.7)",
                                at: fn.span,
                                labels: [DiagnosticLabel(span: mSpan, message: "moved here")]
                            )
                        }
                    }
                }
            default:
                break
            }
        }

        return Pass1Result(stateBefore: stateBefore, stateAtEnd: stateAtEnd)
    }

    private func transferPass1(
        _ inst: VILInstruction,
        state: inout DataflowState,
        fn: VILFunction,
        emitDiagnostics: Bool
    ) {
        switch inst {
        case .initPlace(let p, let value, let isNil, _):
            state.setInitialized(p)
            state.clearNilOverlapping(p)
            if isNil {
                state.setKnownNil(p)
            } else {
                state.carryNil(from: value, to: p)
            }

        case .scopeExit(let locals, let span):
            // §5.7: an `inout` binding is whole when its arm or body is left.
            if emitDiagnostics {
                for id in locals {
                    guard case .inoutPattern = fn.locals[id.rawValue].kind else { continue }
                    let p = Place(root: id), st = state.initState(of: p)
                    if st != .initialized || state.movedChild(of: p) != nil {
                        diagnostics.error(.useAfterMove, "`inout` binding `\(fn.locals[id.rawValue].name)` must be re-initialized before it is left (§5.7)", at: span)
                    }
                }
            }

        case .declarePlace(let local, _):
            let root = Place(root: local)
            for k in Array(state.initMap.keys) where root.isPrefix(of: k) { state.initMap[k] = nil }
            for k in Array(state.nilMap.keys) where root.isPrefix(of: k) { state.nilMap[k] = nil }
            state.initMap[root] = .uninit

        case .loanClosure(_, let captures, let closure):
            let span = closure.span
            if emitDiagnostics {
                // Places nothing has been said about are the closure's own.
                for capture in captures where state.initMap[Place(root: capture.place.root)] != nil {
                    checkPlaceInitialized(capture.place, state: state, fn: fn, at: span)
                }
            }
            // §5.7: a closure that borrows a place `inout` may fill it.
            for capture in captures where capture.mode == .inoutMut { state.clearNilOverlapping(capture.place) }

        case .assignPlace(let p, let value, let isNil, let span):
            if emitDiagnostics {
                let info = fn.locals[p.root.rawValue]
                let rootState = state.initState(of: Place(root: p.root))
                // A part of a value that was moved away whole is nowhere to write to.
                var gone = false
                var prefix = p.parent
                while let q = prefix {
                    if case .moved = state.initState(of: q) { gone = true }
                    prefix = q.parent
                }
                if gone {
                    diagnostics.error(.useAfterMove, "`\(formatPlace(p, in: fn))` is part of a value that was moved: give it a whole value first (§5.7)", at: span)
                } else if !p.projections.isEmpty && (rootState == .uninit || rootState == .maybeInit) {
                    diagnostics.error(.useBeforeInit, "`\(info.name)` has no value yet: give it one whole before its parts (§5.7)", at: span)
                } else if case .local = info.kind, !info.isMutable, p.projections.isEmpty, rootState != .uninit {
                    diagnostics.error(.typeMismatch, "`let` `\(info.name)` is assigned more than once (§5.7)", at: span)
                }
                let pType = resolvePlaceType(p, in: fn)
                let curInit = state.initState(of: p)
                let isLive = (curInit == .initialized || curInit == .maybeInit)
                if isLive {
                    if case .optional(let inner) = program.types[pType], !program.rules.conforms(inner, to: program.symbols.discardableProtoSym, typeParamBounds: fn.typeParamBounds) {
                        if state.nilMap[p] != .knownNil {
                            diagnostics.error(
                                .slotNotEmpty,
                                "cannot assign over `Optional` linear slot `\(formatPlace(p, in: fn))` unless it is known `nil`; use `.put(...)` or `.replace(...)` (§5.5, §5.7)",
                                at: span
                            )
                        }
                    } else if !program.rules.conforms(pType, to: program.symbols.discardableProtoSym, typeParamBounds: fn.typeParamBounds)
                        && !isEmptied(p, type: pType, state: state, fn: fn, atExit: false) {
                        diagnostics.error(
                            .linearNotConsumed,
                            "cannot assign over live `linear` place `\(formatPlace(p, in: fn))` (§5.5)",
                            at: span
                        )
                    }
                }
            }
            state.setInitialized(p)
            state.clearNilOverlapping(p)
            if isNil {
                state.setKnownNil(p)
            } else {
                state.carryNil(from: value, to: p)
            }

        case .readPlace(let p, _, let span):
            if emitDiagnostics {
                checkPlaceInitialized(p, state: state, fn: fn, at: span)
            }

        case .movePlace(let p, let dest, let span):
            if emitDiagnostics {
                let rootInfo = fn.locals[p.root.rawValue]
                switch rootInfo.kind {
                case .closureCapture(let oName, _, _):
                    diagnostics.error(
                        .moveOutOfCapture,
                        "cannot move out of captured variable `\(oName)` inside a closure (§5.7, §7.4)",
                        at: span
                    )
                case .borrowedPattern:
                    diagnostics.error(
                        .moveOutOfBorrow,
                        "cannot move out of borrowed pattern binding `\(rootInfo.name)` (§5.6, §6.2): to take what is matched, where it is yours to give up, write `sink` before it, as in `if let x = sink slot`",
                        at: span
                    )
                case .lent(let what, _):
                    diagnostics.error(.moveOutOfBorrow, "cannot move out of \(what) (§5.7)", at: span)
                case .param(mode: .read):
                    diagnostics.error(
                        .moveOutOfBorrow,
                        "cannot move out of `read` parameter `\(rootInfo.name)` (§5.7)",
                        at: span
                    )
                default:
                    if !p.projections.isEmpty {
                        // No step of the path may be taken into a value that runs
                        // its own `deinit`. One that only holds such a value may.
                        var step = Place(root: p.root)
                        for projection in p.projections {
                            if declaresDeinit(resolvePlaceType(step, in: fn)) {
                                diagnostics.error(
                                    .useAfterMove,
                                    "cannot partially move out of `\(formatPlace(step, in: fn))` because its type declares `deinit` (§5.7)",
                                    at: span
                                )
                                break
                            }
                            step = step.appending(projection)
                        }
                        if p.projections.contains(where: { projection in
                            switch projection {
                            case .constIndex, .dynIndex: return true
                            default: return false
                            }
                        }) {
                            diagnostics.error(
                                .useAfterMove,
                                "cannot move out of dynamically indexed element of `\(rootInfo.name)`; use `.take()` or a consuming loop (§5.7)",
                                at: span
                            )
                        }
                    }
                    checkPlaceInitialized(p, state: state, fn: fn, at: span)
                }
            }
            state.setMoved(p, at: span)
            if let dest {
                state.setInitialized(Place(root: dest))
                state.carryNil(from: .place(p), to: Place(root: dest))
            }

        case .copyPlace(let p, let explicit, let dest, let span):
            if emitDiagnostics {
                checkPlaceInitialized(p, state: state, fn: fn, at: span)
                if explicit {
                    let pTy = resolvePlaceType(p, in: fn)
                    if !program.rules.conforms(pTy, to: program.symbols.copyableProtoSym, typeParamBounds: fn.typeParamBounds) {
                        diagnostics.error(
                            .copyOfMoveOnly,
                            "cannot `copy` move-only value `\(formatPlace(p, in: fn))` of type `\(program.types.format(pTy, symbols: program.symbols))` (§5.2)",
                            at: span
                        )
                    }
                }
            }
            if let dest {
                state.setInitialized(Place(root: dest))
                state.carryNil(from: .place(p), to: Place(root: dest))
            }

        case .destructure(let p, let span):
            if emitDiagnostics {
                checkPlaceInitialized(p, state: state, fn: fn, at: span)
            }
            state.setMoved(p, at: span)

        case .optTake(let p, let dest, let span):
            if emitDiagnostics {
                checkPlaceInitialized(p, state: state, fn: fn, at: span)
            }
            state.setKnownNil(p)
            if let dest {
                state.setInitialized(Place(root: dest))
            }

        case .optPut(let p, _, let span):
            if emitDiagnostics {
                checkPlaceInitialized(p, state: state, fn: fn, at: span)
            }
            state.clearNilOverlapping(p)

        case .optReplace(let p, _, let dest, let span):
            if emitDiagnostics {
                checkPlaceInitialized(p, state: state, fn: fn, at: span)
            }
            state.clearNilOverlapping(p)
            if let dest {
                state.setInitialized(Place(root: dest))
            }

        case .arrayInitElement(let p, let isNil, _):
            // An element written `nil` holds nothing, wherever the array goes (§5.7).
            state.clearNilOverlapping(p)
            if isNil { state.setKnownNil(p) }

        case .carryKnownNil(let value, let p, _):
            state.carryNil(from: value, to: p)

        case .assumeKnownNil(let p, _):
            state.setKnownNil(p)

        case .clearKnownNil(let p, _):
            state.clearNilOverlapping(p)

        // §5.7: a writable view of `p` may fill it.
        case .loanBorrow(_, let p, .inoutMut, _):
            state.clearNilOverlapping(p)

        case .beginBorrow(_, let p, let mode, let span):
            if emitDiagnostics {
                checkPlaceInitialized(p, state: state, fn: fn, at: span)
            }
            if mode == .inoutMut {
                // §5.7: Any `inout` access overlapping `p` ends known-nil!
                state.clearNilOverlapping(p)
            }

        case .consumingLoopBegin(let p, let span):
            state.setMoved(p, at: span)

        case .call(_, _, _, _, _, let dest, _):
            if let dest {
                state.setInitialized(Place(root: dest))
            }

        default:
            break
        }
    }

    private func checkPlaceInitialized(_ p: Place, state: DataflowState, fn: VILFunction, at span: SourceSpan) {
        let st = state.initState(of: p)
        switch st {
        case .moved(let mSpan):
            diagnostics.error(
                .useAfterMove,
                "use of moved value `\(formatPlace(p, in: fn))` (§5.2, §5.7)",
                at: span,
                labels: [DiagnosticLabel(span: mSpan, message: "value moved here")]
            )
            return
        case .uninit:
            diagnostics.error(
                .useAfterMove,
                "use of uninitialized value `\(formatPlace(p, in: fn))` (§5.7)",
                at: span
            )
            return
        case .maybeInit:
            diagnostics.error(
                .useAfterMove,
                "use of possibly-moved value `\(formatPlace(p, in: fn))` (§5.7)",
                at: span
            )
            return
        case .initialized:
            break
        }
        if let (child, mSpan) = state.movedChild(of: p) {
            diagnostics.error(
                .useAfterMove,
                "use of partially moved value `\(formatPlace(p, in: fn))` (field `\(formatPlace(child, in: fn))` was moved) (§5.7)",
                at: span,
                labels: [DiagnosticLabel(span: mSpan, message: "field moved here")]
            )
        }
    }

    // MARK: - Pass 2: Linear Resource Consumption (§5.5)

    private func runPass2Linearity(_ fn: VILFunction, stateAtInst: Pass1Result) {
        var reportedLocals: Set<LocalID> = []
        for bb in fn.blocks {
            guard let states = stateAtInst.stateBefore[bb.id] else { continue }
            for (idx, inst) in bb.instructions.enumerated() {
                let st = states[idx]
                switch inst {
                case .discardValue(_, let ty, let span):
                    if !program.rules.conforms(ty, to: program.symbols.discardableProtoSym, typeParamBounds: fn.typeParamBounds) {
                        diagnostics.error(
                            .linearNotConsumed,
                            "cannot discard `linear` value of type `\(program.types.format(ty, symbols: program.symbols))` (§5.5)",
                            at: span
                        )
                    }

                case .scopeExit(let locals, let span), .neverReturns(let locals, let span):
                    var ending = "before scope exit"
                    if case .neverReturns = inst { ending = "before a call that does not return" }
                    for lid in locals {
                        guard !reportedLocals.contains(lid) else { continue }
                        let info = fn.locals[lid.rawValue]
                        guard info.isLinear else { continue }
                        switch info.kind {
                        case .borrowedPattern, .inoutPattern, .closureCapture, .dropFlag:
                            continue
                        case .param(mode: .read), .param(mode: .inout):
                            continue
                        default:
                            break
                        }
                        let place = Place(root: lid)
                        let initSt = st.initState(of: place)
                        guard initSt == .initialized || initSt == .maybeInit else { continue }

                        // §5.5 rule 3: Optional[Linear] known to be `nil` is consumed!
                        if case .optional = program.types[info.type], st.nilMap[place] == .knownNil {
                            continue
                        }
                        if initSt == .initialized && isEmptied(place, type: info.type, state: st, fn: fn, atExit: true) {
                            continue
                        }
                        reportedLocals.insert(lid)
                        diagnostics.error(
                            .linearNotConsumed,
                            "`linear` binding `\(info.name)` of type `\(program.types.format(info.type, symbols: program.symbols))` is not consumed \(ending) (§5.5)",
                            at: span,
                            labels: [DiagnosticLabel(span: info.declSpan, message: "linear value created here")]
                        )
                    }

                default:
                    break
                }
            }
        }
    }

    /// §5.5: a struct, tuple or array that is linear only through what it holds is
    /// consumed once every linear part has been moved out of it, or holds nothing.
    private func isEmptied(_ place: Place, type: TypeID, state: DataflowState, fn: VILFunction, atExit: Bool) -> Bool {
        // A part that a closure only borrows is its writer's to consume, and so
        // is not one to leave. Writing over it still loses what it holds.
        if atExit, let owned = fn.ownedParts[place.root],
           !owned.contains(where: { place.projections.starts(with: $0) || $0.starts(with: place.projections) }) {
            return true
        }
        let parts: [(PlaceProjection, TypeID)]
        switch program.types[type] {
        case .nominal(let sym, let args):
            // A built-in such as `RawCell` holds what no field of it names.
            guard sym != program.symbols.rawCellSym,
                  case .struct(let s) = program.symbols[sym], !s.modifiers.contains(.linear), !s.hasDeinit else { return false }
            let subst = program.rules.buildSubstitution(params: s.genericParams, args: args)
            parts = s.fields.enumerated().map { (.field(name: $1.name, index: $0), program.rules.substitute($1.type, with: subst)) }
        case .tuple(let elements):
            parts = elements.enumerated().map { (.field(name: "\($0)", index: $0), $1) }
        case .array(let element, let count):
            guard let n = count.asInt, n <= 4096 else { return false }
            parts = (0..<Int(n)).map { (.constIndex($0), element) }
        default:
            return false
        }
        return parts.allSatisfy { projection, partType in
            if program.rules.conforms(partType, to: program.symbols.discardableProtoSym, typeParamBounds: fn.typeParamBounds) { return true }
            let part = place.appending(projection)
            if case .moved = state.initState(of: part) { return true }
            if case .optional = program.types[partType], state.nilMap[part] == .knownNil { return true }
            return isEmptied(part, type: partType, state: state, fn: fn, atExit: atExit)
        }
    }

    private func isUnionPlace(_ place: Place, in fn: VILFunction) -> Bool {
        let ty = resolvePlaceType(place, in: fn)
        if case .nominal(let sym, _) = program.types[ty],
           case .struct(let s) = program.symbols[sym],
           let ast = program.asts[s.declFileID]
        {
            for attr in s.attributes where attr.name == "repr" {
                for arg in attr.args {
                    if case .ident("union") = ast.arena[arg.expr].kind { return true }
                }
            }
        }
        return false
    }

    // MARK: - What a result may view (§5.4)

    struct AllowedReturnSources {
        var allowedPlaces: Set<LocalID> = []
        var allowedParamBounds: Set<LocalID> = []
        var allowUnattached: Bool = false
    }

    func computeAllowedReturnViewSources(for fn: VILFunction) -> AllowedReturnSources {
        var allowed = AllowedReturnSources()

        if !fn.boundedEntries.isEmpty {
            // §5.4: `@bounded` replaces the default completely!
            for entry in fn.boundedEntries {
                guard let param = fn.locals.first(where: { $0.name == entry.paramName && isParam($0.kind) }) else {
                    continue
                }
                switch entry.kind {
                case .by:
                    if !isCopyOfCaller(param, in: fn) { allowed.allowedPlaces.insert(param.id) }
                    allowed.allowedParamBounds.insert(param.id)
                    allowed.allowUnattached = true
                case .through:
                    // `through: p` allows ONLY `p`'s own bound, NOT `p`'s inline storage (`A25`)!
                    allowed.allowedParamBounds.insert(param.id)
                }
            }
            return allowed
        }

        // Default signature rule (§5.4)
        let bounds = fn.typeParamBounds
        let holdsFunction = ([fn.returnType] + (fn.throwsType.map { [$0] } ?? [])).contains {
            program.rules.mayHoldFunctionValue($0, typeParamBounds: bounds)
        }
        for local in fn.locals {
            guard case .param(let mode) = local.kind else { continue }
            if !holdsFunction && program.rules.isFunctionValue(local.type, typeParamBounds: bounds) { continue }
            switch mode {
            case .read:
                let exempt = isDeclaredTypeExempt(local.type)
                if !exempt {
                    if !isCopyOfCaller(local, in: fn) { allowed.allowedPlaces.insert(local.id) }
                    allowed.allowedParamBounds.insert(local.id)
                    allowed.allowUnattached = true
                }
            case .inout:
                allowed.allowedPlaces.insert(local.id)
                allowed.allowedParamBounds.insert(local.id)
                allowed.allowUnattached = true
            case .sink:
                if local.isNonescaping {
                    allowed.allowedParamBounds.insert(local.id)
                    allowed.allowUnattached = true
                }
            }
        }
        return allowed
    }

    /// A `read` parameter that is passed by value whatever the result is (§13):
    /// its place is the callee's own, so only what it views can leave (§5.4).
    private func isCopyOfCaller(_ param: LocalInfo, in fn: VILFunction) -> Bool {
        guard case .param(.read) = param.kind, !fn.rowParams.contains(param.id) else { return false }
        switch program.types[param.type] {
        case .primitive, .dynBound: return true
        case .nominal(let sym, _):
            return sym == program.symbols.spanSym || sym == program.symbols.ptrSym || sym == program.symbols.mutPtrSym
        case .function(let traits, _, _, _, _, _, _, _): return traits.contains(.pointer)
        default: return false
        }
    }

    private func isParam(_ kind: LocalKind) -> Bool {
        if case .param = kind { return true }
        return false
    }

    private func isDeclaredTypeExempt(_ ty: TypeID) -> Bool {
        switch program.types[ty] {
        case .primitive(let p): return p != .str
        case .nominal(let sym, _): return sym == program.symbols.ptrSym || sym == program.symbols.mutPtrSym
        default: return false
        }
    }

    // MARK: - Pass 5: `@nopanic` Verification & Reverse-Order `deinit` Lowering (§9.1, §5.5)

    /// §9.1: destroying a value runs its `deinit` and those of what it holds, at
    /// scope exit, of a temporary, or by assignment over a live value.
    /// What a `deinit` run by a function must also promise.
    private enum Promise {
        case noPanic, noFloat, without(TypeID)
    }

    private func checkDestruction(_ fn: VILFunction, stateAtInst: Pass1Result, promise: Promise) {
        var reported: Set<SourceSpan> = []
        // A temporary whose value went somewhere else has nothing left to destroy.
        var handedOn = fn.consumedTemps
        func note(_ operand: VILOperand?) {
            if case .local(let id) = operand, fn.locals[id.rawValue].kind == .temp { handedOn.insert(id) }
        }
        for block in fn.blocks {
            for inst in block.instructions {
                switch inst {
                case .initPlace(_, let value, _, _), .assignPlace(_, let value, _, _),
                     .optPut(_, let value, _), .optReplace(_, let value, _, _):
                    note(value)
                case .call(_, _, _, _, let args, _, _):
                    for arg in args where arg.mode == .sink { note(arg.operand) }
                default:
                    break
                }
            }
            if case .returnValue(let value, _) = block.terminator { note(value) }
            if case .throwErr(let value, _) = block.terminator { note(value) }
        }
        for block in fn.blocks {
            guard let states = stateAtInst.stateBefore[block.id] else { continue }
            for (index, inst) in block.instructions.enumerated() where index < states.count {
                func isLive(_ place: Place) -> Bool {
                    switch states[index].initState(of: place) {
                    case .initialized, .maybeInit: return true
                    case .uninit, .moved: return false
                    }
                }
                func check(_ type: TypeID, at span: SourceSpan) {
                    guard destructionMayBreak(type, in: fn, promise: promise), reported.insert(span).inserted else { return }
                    let name = program.types.format(type, symbols: program.symbols)
                    switch promise {
                    case .without(let capability):
                        diagnostics.error(.forbiddenCapability, "destroying a `\(name)` here may use `\(program.types.format(capability, symbols: program.symbols))`, which `\(fn.name)` is `@without` (§8.5)", at: span)
                    case .noFloat:
                        diagnostics.error(.typeMismatch, "destroying a `\(name)` here runs a `deinit` that is not `@nofp`, as `\(fn.name)` is (§12.3)", at: span)
                    case .noPanic:
                        diagnostics.error(.noPanicViolation, "destroying a `\(name)` here can panic, which `@nopanic` function `\(fn.name)` must not (§9.1)", at: span)
                    }
                }
                switch inst {
                case .assignPlace(let place, _, _, let span) where isLive(place):
                    check(resolvePlaceType(place, in: fn), at: span)
                case .scopeExit(let locals, let span), .tempEnd(let locals, let span):
                    for id in locals where !handedOn.contains(id) {
                        switch fn.locals[id.rawValue].kind {
                        case .borrowedPattern, .inoutPattern, .closureCapture, .dropFlag, .param(mode: .read), .param(mode: .inout): continue
                        default: break
                        }
                        if isLive(Place(root: id)) { check(fn.locals[id.rawValue].type, at: span) }
                    }
                case .discardValue(_, let type, let span):
                    check(type, at: span)
                default:
                    break
                }
            }
        }
    }

    private func destructionMayBreak(_ type: TypeID, in fn: VILFunction, promise: Promise, _ seen: Set<TypeID> = []) -> Bool {
        if seen.contains(type) { return false }
        switch program.types[type] {
        case .typeParam, .assocType, .someBound, .dynBound:
            return !program.rules.conforms(type, to: program.symbols.trivialProtoSym, typeParamBounds: fn.typeParamBounds)
        case .nominal(let sym, _):
            func keeps(_ noPanic: Bool, _ without: [TypeID], _ noFloat: Bool) -> Bool {
                switch promise {
                case .noPanic: return noPanic
                case .noFloat: return noFloat
                case .without(let capability): return without.contains(capability)
                }
            }
            if case .struct(let s) = program.symbols[sym], s.hasDeinit,
               !keeps(s.isDeinitNoPanic, s.deinitWithout, s.isDeinitNoFloat) { return true }
            if case .enum(let e) = program.symbols[sym], e.hasDeinit,
               !keeps(e.isDeinitNoPanic, e.deinitWithout, e.isDeinitNoFloat) { return true }
        default:
            break
        }
        return program.rules.directHeldTypes(of: type).contains {
            destructionMayBreak($0, in: fn, promise: promise, seen.union([type]))
        }
    }

    private func runPass5NoPanicAndDeinit(_ fn: VILFunction, stateAtInst: Pass1Result) {
        // `@without` covers what destruction runs (§8.5).
        for capability in fn.without { checkDestruction(fn, stateAtInst: stateAtInst, promise: .without(capability)) }
        if fn.isNoFloat { checkDestruction(fn, stateAtInst: stateAtInst, promise: .noFloat) }

        // 5a. `@nopanic` verification (§9.1)
        if fn.isNoPanic {
            checkDestruction(fn, stateAtInst: stateAtInst, promise: .noPanic)
            for bb in fn.blocks {
                for inst in bb.instructions {
                    switch inst {
                    case .checkedArith(let op, let span):
                        diagnostics.error(.noPanicViolation, "trapping operator `\(op.rawValue)` is forbidden in `@nopanic` function `\(fn.name)` (§9.1)", at: span)
                    case .checkedUnaryNeg(let span):
                        diagnostics.error(.noPanicViolation, "trapping unary `-` is forbidden in `@nopanic` function `\(fn.name)` (§9.1)", at: span)
                    case .checkedCast(let span):
                        diagnostics.error(.noPanicViolation, "trapping `.to[T]()` is forbidden in `@nopanic` function `\(fn.name)`; use `.toWrapping[T]()` (§9.1)", at: span)
                    case .boundsCheck(let span):
                        diagnostics.error(.noPanicViolation, "bounds-checked indexing is forbidden in `@nopanic` function `\(fn.name)`; read with `.get(i)`, write with `.withMutElement(at:)` (§9.1)", at: span)
                    case .forceUnwrap(let span):
                        diagnostics.error(.noPanicViolation, "force-unwrap `!` is forbidden in `@nopanic` function `\(fn.name)` (§9.1)", at: span)
                    case .tryForce(let span):
                        diagnostics.error(.noPanicViolation, "`try!` is forbidden in `@nopanic` function `\(fn.name)` (§9.1)", at: span)
                    case .splitOrChunks(let span):
                        diagnostics.error(.noPanicViolation, "trapping `split`/`chunks` is forbidden in `@nopanic` function `\(fn.name)` (§9.1)", at: span)
                    case .optPut( _, _, let span):
                        diagnostics.error(.noPanicViolation, "trapping `.put(...)` is forbidden in `@nopanic` function `\(fn.name)` (§9.1)", at: span)
                    case .atomicOp(let isDyn, let span) where isDyn:
                        diagnostics.error(.noPanicViolation, "dynamic `MemoryOrder` in `Atomic` op can trap and is forbidden in `@nopanic` function `\(fn.name)` (§9.1)", at: span)
                    case .bitsStore(let span):
                        diagnostics.error(.noPanicViolation, "storing a value not seen to fit a `@bits` field can trap and is forbidden in `@nopanic` function `\(fn.name)` (§9.1)", at: span)
                    case .panicCall(let span):
                        diagnostics.error(.noPanicViolation, "`panic` cannot be called from `@nopanic` function `\(fn.name)` (§9.1)", at: span)
                    case .call(_, let calleeName, let isNP, _, _, _, let span) where !isNP:
                        diagnostics.error(.noPanicViolation, "\(calleeName.isEmpty ? "this call is to a function that is not `@nopanic`, which" : "call to non-`@nopanic` function `\(calleeName)`") is forbidden in `@nopanic` function `\(fn.name)` (§9.1)", at: span)
                    default:
                        break
                    }
                }
                if case .panic(let span) = bb.terminator {
                    diagnostics.error(.noPanicViolation, "`panic` is forbidden in `@nopanic` function `\(fn.name)` (§9.1)", at: span)
                }
            }
        }

        // 5b. Deterministic reverse-order `deinit` lowering with conditional drop flags (§5.5, §5.7)
        for bb in fn.blocks {
            // §5.5: `panic` is terminal and runs no `deinit`s.
            if case .panic = bb.terminator { continue }
            guard let states = stateAtInst.stateBefore[bb.id] else { continue }

            var rewritten: [VILInstruction] = []
            rewritten.reserveCapacity(bb.instructions.count)
            for (idx, inst) in bb.instructions.enumerated() {
                if case .scopeExit(let locals, let span) = inst {
                    let st = states[idx]
                    // Reverse declaration order!
                    for lid in locals.reversed() {
                        let info = fn.locals[lid.rawValue]
                        guard info.hasDeinit else { continue }
                        switch info.kind {
                        case .borrowedPattern, .inoutPattern, .closureCapture, .dropFlag, .param(mode: .read), .param(mode: .inout):
                            continue
                        default:
                            break
                        }
                        let initSt = st.initState(of: Place(root: lid))
                        switch initSt {
                        case .initialized:
                            rewritten.append(.deinitCall(local: lid, guardedByFlag: nil, span: span))
                        case .maybeInit:
                            let flagID = getOrCreateDropFlag(for: lid, in: fn)
                            rewritten.append(.deinitCall(local: lid, guardedByFlag: flagID, span: span))
                        case .uninit, .moved:
                            break
                        }
                    }
                }
                rewritten.append(inst)
            }
            bb.instructions = rewritten
        }
    }

    private func getOrCreateDropFlag(for localID: LocalID, in fn: VILFunction) -> LocalID {
        if let existing = fn.locals[localID.rawValue].dropFlagLocal {
            return existing
        }
        let flagID = LocalID(fn.locals.count)
        let flagInfo = LocalInfo(
            id: flagID,
            name: "_drop_\(fn.locals[localID.rawValue].name)",
            type: program.types.boolType,
            isMutable: true,
            kind: .dropFlag,
            scopeDepth: 0,
            declSpan: fn.locals[localID.rawValue].declSpan,
            isLinear: false,
            isNonescaping: false,
            isWritableView: false,
            isImplicitlyCopyable: true,
            isCopyable: true,
            hasDeinit: false
        )
        fn.addLocal(flagInfo)
        fn.locals[localID.rawValue].dropFlagLocal = flagID
        return flagID
    }

    // MARK: - Formatting & Type Resolution Helpers

    private func resolvePlaceType(_ place: Place, in fn: VILFunction) -> TypeID {
        var cur = fn.locals[place.root.rawValue].type
        for proj in place.projections {
            // `p![0]` and `p!.field` are places in what is there.
            if proj != .deref, case .optional(let wrapped) = program.types[cur] { cur = wrapped }
            switch proj {
            case .field(let name, _):
                if case .tuple(let elements) = program.types[cur], let i = Int(name), elements.indices.contains(i) {
                    cur = elements[i]
                } else if case .nominal(let sym, let args) = program.types[cur],
                   case .struct(let s) = program.symbols[sym],
                   let f = s.fields.first(where: { $0.name == name })
                {
                    let subst = program.rules.buildSubstitution(params: s.genericParams, args: args)
                    cur = program.rules.substitute(f.type, with: subst)
                }
            case .constIndex, .dynIndex:
                if case .array(let elem, _) = program.types[cur] {
                    cur = elem
                } else if case .nominal(let sym, let args) = program.types[cur],
                          (sym == program.symbols.spanSym || sym == program.symbols.mutSpanSym),
                          case .type(let elem) = args.first
                {
                    cur = elem
                }
            case .deref:
                break
            }
        }
        return cur
    }

    private func declaresDeinit(_ type: TypeID) -> Bool {
        guard case .nominal(let sym, _) = program.types[type] else { return false }
        switch program.symbols[sym] {
        case .struct(let s): return s.hasDeinit
        case .enum(let e): return e.hasDeinit
        default: return false
        }
    }

    private func formatPlace(_ place: Place, in fn: VILFunction) -> String {
        fn.locals[place.root.rawValue].name + place.projections.map(\.description).joined()
    }
}
