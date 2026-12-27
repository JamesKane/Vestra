import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax

/// Orchestrates all five VIL safety verification & lowering passes (§5, §9.1).
public final class VILVerifier {
    public let program: TypedProgram
    public let diagnostics: DiagnosticEngine

    public init(program: TypedProgram, diagnostics: DiagnosticEngine) {
        self.program = program
        self.diagnostics = diagnostics
    }

    /// Runs Passes 1–5 on every function (and recursively on every nested closure).
    public func verifyAll(_ functions: [VILFunction]) {
        for fn in functions {
            verify(fn)
        }
    }

    public func verify(_ fn: VILFunction) {
        fn.computePredecessors()
        let pass1 = runPass1InitAndMove(fn)
        runPass2Linearity(fn, stateAtInst: pass1)
        runPass3Exclusivity(fn)
        runPass4ViewLifetimes(fn, stateAtInst: pass1)
        var loans = LoanAnalysis(
            fn: fn, program: program, diagnostics: diagnostics,
            allowedReturn: computeAllowedReturnViewSources(for: fn),
            isUnionPlace: { self.isUnionPlace($0, in: fn) },
            typeOfPlace: { self.resolvePlaceType($0, in: fn) })
        loans.run()
        runPass5NoPanicAndDeinit(fn, stateAtInst: pass1)

        for closure in fn.nestedClosures {
            verify(closure)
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
                                "field `\(child)` of `inout` parameter `\(local.name)` must be re-initialized before function exit (§5.7)",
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
        case .initPlace(let p, _, let isNil, _):
            state.setInitialized(p)
            if isNil {
                state.nilMap[p] = .knownNil
            } else {
                state.clearNilOverlapping(p)
            }

        case .assignPlace(let p, _, let isNil, let span):
            if emitDiagnostics {
                let pType = resolvePlaceType(p, in: fn)
                let curInit = state.initState(of: p)
                let isLive = (curInit == .initialized || curInit == .maybeInit)
                if isLive {
                    if case .optional(let inner) = program.types[pType], !program.rules.isDiscardable(inner) {
                        if state.nilMap[p] != .knownNil {
                            diagnostics.error(
                                .slotNotEmpty,
                                "cannot assign over `Optional` linear slot `\(formatPlace(p, in: fn))` unless it is known `nil`; use `.put(...)` or `.replace(...)` (§5.5, §5.7)",
                                at: span
                            )
                        }
                    } else if !program.rules.isDiscardable(pType) {
                        diagnostics.error(
                            .linearNotConsumed,
                            "cannot assign over live `linear` place `\(formatPlace(p, in: fn))` (§5.5)",
                            at: span
                        )
                    }
                }
            }
            state.setInitialized(p)
            if isNil {
                state.nilMap[p] = .knownNil
            } else {
                state.clearNilOverlapping(p)
            }

        case .readPlace(let p, let span):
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
                        "cannot move out of borrowed pattern binding `\(rootInfo.name)` (§5.6, §6.2)",
                        at: span
                    )
                case .param(mode: .read):
                    diagnostics.error(
                        .moveOutOfBorrow,
                        "cannot move out of `read` parameter `\(rootInfo.name)` (§5.7)",
                        at: span
                    )
                default:
                    if !p.projections.isEmpty {
                        if rootInfo.hasDeinit {
                            diagnostics.error(
                                .useAfterMove,
                                "cannot partially move out of `\(rootInfo.name)` because its type declares `deinit` (§5.7)",
                                at: span
                            )
                        }
                        if p.projections.contains(.dynIndex) {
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
                if state.nilMap[p] == .knownNil {
                    state.nilMap[Place(root: dest)] = .knownNil
                }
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
            state.nilMap[p] = .knownNil
            if let dest {
                state.setInitialized(Place(root: dest))
            }

        case .optPut(let p, _, let span):
            if emitDiagnostics {
                checkPlaceInitialized(Place(root: p.root), state: state, fn: fn, at: span)
            }
            state.clearNilOverlapping(p)

        case .optReplace(let p, _, let dest, let span):
            if emitDiagnostics {
                checkPlaceInitialized(Place(root: p.root), state: state, fn: fn, at: span)
            }
            state.clearNilOverlapping(p)
            if let dest {
                state.setInitialized(Place(root: dest))
            }

        case .assumeKnownNil(let p, _):
            state.nilMap[p] = .knownNil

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
                    if !program.rules.isDiscardable(ty) {
                        diagnostics.error(
                            .linearNotConsumed,
                            "cannot discard `linear` value of type `\(program.types.format(ty, symbols: program.symbols))` (§5.5)",
                            at: span
                        )
                    }

                case .scopeExit(let locals, let span):
                    for lid in locals {
                        guard !reportedLocals.contains(lid) else { continue }
                        let info = fn.locals[lid.rawValue]
                        guard info.isLinear else { continue }
                        switch info.kind {
                        case .borrowedPattern, .closureCapture, .dropFlag:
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
                        // Fixed array of Optional[Linear] where every element is known nil is consumed!
                        if case .array(let elem, let count) = program.types[info.type],
                           case .optional = program.types[elem],
                           let n = count.asInt
                        {
                            let allNil = (0..<n).allSatisfy { st.nilMap[Place(root: lid, projections: [.constIndex($0)])] == .knownNil }
                            if allNil { continue }
                        }

                        reportedLocals.insert(lid)
                        diagnostics.error(
                            .linearNotConsumed,
                            "`linear` binding `\(info.name)` of type `\(program.types.format(info.type, symbols: program.symbols))` is not consumed before scope exit (§5.5)",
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

    // MARK: - Pass 3: Transitive Law of Exclusivity (§5.3, §5.6)

    private func runPass3Exclusivity(_ fn: VILFunction) {
        let liveness = computeBackwardLiveness(fn)

        typealias Borrows = [(id: BorrowID, place: Place, mode: BorrowMode, span: SourceSpan)]
        typealias Views = [LocalID: (sources: Set<Place>, splitGroupID: Int?, span: SourceSpan)]
        var atEnd: [BlockID: (Borrows, Views)] = [:]

        for bb in fn.blocks {
            var activeBorrows: Borrows = []
            // Track writable views created in this block: (localID, sources, splitGroupID, span)
            var writableViews: Views = [:]
            if let previous = bb.continues, let carried = atEnd[previous] {
                (activeBorrows, writableViews) = carried
            }
            defer { atEnd[bb.id] = (activeBorrows, writableViews) }

            for (idx, inst) in bb.instructions.enumerated() {
                let liveAfter = liveness[bb.id]?[idx] ?? []

                switch inst {
                case .beginBorrow(let bid, let place, let mode, let span):
                    if isInteriorMutablePlace(place, in: fn) {
                        activeBorrows.append((bid, place, mode, span))
                        continue
                    }
                    for other in activeBorrows {
                        if place.overlaps(other.place, isUnionAt: { self.isUnionPlace($0, in: fn) }) && (mode == .inoutMut || other.mode == .inoutMut) {
                            diagnostics.error(
                                .exclusivity,
                                "conflicting `\(mode.rawValue)` access to `\(formatPlace(place, in: fn))` while `\(other.mode.rawValue)` borrow is active (§5.3, §5.6)",
                                at: span,
                                labels: [DiagnosticLabel(span: other.span, message: "previous `\(other.mode.rawValue)` borrow started here")]
                            )
                            break
                        }
                    }
                    activeBorrows.append((bid, place, mode, span))

                    // §5.3 rule 6 (A27): Check if accessing a writable view that shares a source with another live writable view!
                    if let myInfo = writableViews[place.root] {
                        for (otherLocal, otherInfo) in writableViews where otherLocal != place.root && liveAfter.contains(otherLocal) {
                            if let g1 = myInfo.splitGroupID, let g2 = otherInfo.splitGroupID, g1 == g2 {
                                continue // Disjoint pieces from compiler-known `split` / `chunks` (§5.3 rule 5)
                            }
                            let sharesSource = myInfo.sources.contains { s1 in otherInfo.sources.contains { s2 in s1.overlaps(s2) } }
                            if sharesSource {
                                diagnostics.error(
                                    .exclusivity,
                                    "cannot use writable view `\(fn.locals[place.root.rawValue].name)` while overlapping writable view `\(fn.locals[otherLocal.rawValue].name)` is still live (§5.3 rule 6)",
                                    at: span,
                                    labels: [DiagnosticLabel(span: otherInfo.span, message: "overlapping writable view created here")]
                                )
                                break
                            }
                        }
                    }

                case .endBorrow(let bid, _):
                    activeBorrows.removeAll { $0.id == bid }

                case .movePlace(let place, _, let span):
                    if isInteriorMutablePlace(place, in: fn) { continue }
                    for other in activeBorrows {
                        if place.overlaps(other.place, isUnionAt: { self.isUnionPlace($0, in: fn) }) {
                            diagnostics.error(
                                .exclusivity,
                                "cannot move `\(formatPlace(place, in: fn))` while `\(other.mode.rawValue)` borrow is active (§5.3, §5.6)",
                                at: span,
                                labels: [DiagnosticLabel(span: other.span, message: "active `\(other.mode.rawValue)` borrow started here")]
                            )
                            break
                        }
                    }

                case .mintView(let dest, let srcs, let isWritable, _, let splitGroupID, let span):
                    if isWritable {
                        let placeSet = Set(srcs.compactMap { src -> Place? in
                            if case .place(let p, _) = src { return p }
                            return nil
                        })
                        writableViews[dest] = (sources: placeSet, splitGroupID: splitGroupID, span: span)
                    }

                default:
                    break
                }
            }
        }
    }

    private func isInteriorMutablePlace(_ place: Place, in fn: VILFunction) -> Bool {
        let ty = resolvePlaceType(place, in: fn)
        if case .nominal(let sym, _) = program.types[ty] {
            return sym == program.symbols.rawCellSym || sym == program.symbols.atomicSym
        }
        return false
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

    // MARK: - Pass 4: Non-Escaping View Bounds & Clean Release (§5.4)

    private func runPass4ViewLifetimes(_ fn: VILFunction, stateAtInst: Pass1Result) {
        let liveness = computeBackwardLiveness(fn)

        // Collect all view sources for every local across the function
        var viewSources: [LocalID: Set<ViewSource>] = [:]
        var viewMintSpan: [LocalID: SourceSpan] = [:]
        for local in fn.locals {
            if case .param = local.kind, local.isNonescaping {
                viewSources[local.id] = [.paramBound(local.id)]
                viewMintSpan[local.id] = local.declSpan
            }
        }
        for bb in fn.blocks {
            for inst in bb.instructions {
                if case .mintView(let dest, let srcs, _, _, _, let span) = inst {
                    viewSources[dest, default: []].formUnion(srcs)
                    if viewMintSpan[dest] == nil { viewMintSpan[dest] = span }
                }
            }
        }

        // Compute allowed return view sources from function signature & `@bounded` (§5.4)
        let allowedReturnSources = computeAllowedReturnViewSources(for: fn)

        for bb in fn.blocks {
            let instStates = stateAtInst.stateBefore[bb.id]
            for (idx, inst) in bb.instructions.enumerated() {
                let liveAfter = liveness[bb.id]?[idx] ?? []

                // Track named linear nonescaping views that are currently initialized/unconsumed (they stay live until consumed, A26!)
                var liveViews = liveAfter
                if let st = instStates?[idx] {
                    for local in fn.locals where local.isLinear && local.isNonescaping && local.kind != .temp {
                        let initSt = st.initState(of: Place(root: local.id))
                        if (initSt == .initialized || initSt == .maybeInit) && viewSources[local.id] != nil {
                            liveViews.insert(local.id)
                        }
                    }
                }

                switch inst {
                case .movePlace(let p, _, let span):
                    checkSourceNotBorrowedByLiveViews(
                        mutatedPlace: p,
                        liveViews: liveViews,
                        viewSources: viewSources,
                        viewMintSpan: viewMintSpan,
                        fn: fn,
                        action: "move",
                        at: span
                    )

                case .assignPlace(let p, _, _, let span):
                    checkSourceNotBorrowedByLiveViews(
                        mutatedPlace: p,
                        liveViews: liveViews,
                        viewSources: viewSources,
                        viewMintSpan: viewMintSpan,
                        fn: fn,
                        action: "assign to",
                        at: span
                    )

                case .optTake(let p, _, let span):
                    checkSourceNotBorrowedByLiveViews(
                        mutatedPlace: p,
                        liveViews: liveViews,
                        viewSources: viewSources,
                        viewMintSpan: viewMintSpan,
                        fn: fn,
                        action: "take from",
                        at: span
                    )

                case .storeView(let destPlace, let valLocal, let isThroughView, let span):
                    // §5.4 "Storing a view" (A20):
                    // If destination is caller-visible (a parameter, reached through a view from a parameter, or a capture),
                    // the stored view must be static data or derived from the destination's own bound!
                    let destRoot = fn.locals[destPlace.root.rawValue]
                    let destSources = viewSources[destPlace.root] ?? []
                    let isCallerVisible: Bool
                    switch destRoot.kind {
                    case .param(mode: .read), .param(mode: .inout), .closureCapture:
                        isCallerVisible = true
                    case .param(mode: .sink):
                        isCallerVisible = isThroughView || destRoot.isNonescaping
                    default:
                        isCallerVisible = isThroughView && destSources.contains { src in
                            if case .paramBound = src { return true }
                            if case .place(let sp, _) = src, case .param = fn.locals[sp.root.rawValue].kind { return true }
                            return false
                        }
                    }

                    if isCallerVisible {
                        let valSources = viewSources[valLocal] ?? []
                        for vs in valSources {
                            if vs == .staticData { continue }
                            if destSources.contains(vs) { continue }
                            diagnostics.error(
                                .viewEscapes,
                                "cannot store `nonescaping` view into caller-visible destination `\(formatPlace(destPlace, in: fn))`: view source `\(vs)` is not guaranteed to outlive destination (§5.4)",
                                at: span
                            )
                            break
                        }
                    }

                default:
                    break
                }
            }

            // Check return / throw view escapes (§5.4: A18, A19, A21, A25, X4, X5)
            switch bb.terminator {
            case .returnValue(let op, let span):
                if !program.rules.isEscapable(fn.returnType), let op {
                    checkReturnedViewEscapes(
                        operand: op,
                        viewSources: viewSources,
                        allowed: allowedReturnSources,
                        fn: fn,
                        at: span
                    )
                }
            case .throwErr(let op, let span):
                if let th = fn.throwsType, !program.rules.isEscapable(th), let op {
                    checkReturnedViewEscapes(
                        operand: op,
                        viewSources: viewSources,
                        allowed: allowedReturnSources,
                        fn: fn,
                        at: span
                    )
                }
            default:
                break
            }
        }
    }

    private func checkSourceNotBorrowedByLiveViews(
        mutatedPlace: Place,
        liveViews: Set<LocalID>,
        viewSources: [LocalID: Set<ViewSource>],
        viewMintSpan: [LocalID: SourceSpan],
        fn: VILFunction,
        action: String,
        at span: SourceSpan
    ) {
        for viewLocal in liveViews {
            if viewLocal == mutatedPlace.root { continue }
            guard let srcs = viewSources[viewLocal] else { continue }
            for s in srcs {
                if case .place(let srcPlace, _) = s, srcPlace.overlaps(mutatedPlace) {
                    var labels: [DiagnosticLabel] = []
                    if let mSpan = viewMintSpan[viewLocal] {
                        labels.append(DiagnosticLabel(span: mSpan, message: "view `\(fn.locals[viewLocal.rawValue].name)` created here"))
                    }
                    diagnostics.error(
                        .movedWhileBorrowed,
                        "cannot \(action) `\(formatPlace(mutatedPlace, in: fn))` while `nonescaping` view `\(fn.locals[viewLocal.rawValue].name)` is still live (§5.4)",
                        at: span,
                        labels: labels
                    )
                    return
                }
            }
        }
    }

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
                    allowed.allowedPlaces.insert(param.id)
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
        for local in fn.locals {
            guard case .param(let mode) = local.kind else { continue }
            switch mode {
            case .read:
                let exempt = isDeclaredTypeExempt(local.type)
                if !exempt {
                    allowed.allowedPlaces.insert(local.id)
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
                }
            }
        }
        return allowed
    }

    private func checkReturnedViewEscapes(
        operand: VILOperand,
        viewSources: [LocalID: Set<ViewSource>],
        allowed: AllowedReturnSources,
        fn: VILFunction,
        at span: SourceSpan
    ) {
        let srcs: Set<ViewSource>
        switch operand {
        case .local(let lid):
            srcs = viewSources[lid] ?? []
        case .place(let p):
            if p.projections.isEmpty, let s = viewSources[p.root] {
                srcs = s
            } else {
                srcs = [.place(p, mode: .read)]
            }
        case .nilConst, .constant, .unit:
            // `nil`, fieldless enum cases, static literals have empty/static bound (X5)
            return
        }

        for src in srcs {
            switch src {
            case .staticData:
                continue
            case .scope:
                if !allowed.allowUnattached {
                    diagnostics.error(
                        .viewEscapes,
                        "cannot return unattached `nonescaping` view from `\(fn.name)`: signature provides no `by:` source (§5.4)",
                        at: span
                    )
                    return
                }
            case .paramBound(let lid):
                if !allowed.allowedParamBounds.contains(lid) {
                    diagnostics.error(
                        .viewEscapes,
                        "returned `nonescaping` view escapes through `\(fn.locals[lid.rawValue].name)` which is not permitted by `\(fn.name)`'s signature (§5.4)",
                        at: span
                    )
                    return
                }
            case .place(let p, _):
                if !allowed.allowedPlaces.contains(p.root) {
                    let name = fn.locals[p.root.rawValue].name
                    diagnostics.error(
                        .viewEscapes,
                        "returned `nonescaping` view borrows `\(name)` which does not outlive `\(fn.name)` (or is not listed as `by:` in `@bounded`) (§5.4)",
                        at: span
                    )
                    return
                }
            }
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

    // MARK: - Backward Liveness for View Last-Use Release (§5.4)

    private func computeBackwardLiveness(_ fn: VILFunction) -> [BlockID: [Set<LocalID>]] {
        var liveIn: [BlockID: Set<LocalID>] = [:]
        var liveOut: [BlockID: Set<LocalID>] = [:]

        var changed = true
        var iters = 0
        while changed && iters < 64 {
            changed = false
            iters += 1
            for bb in fn.blocks.reversed() {
                var outSet: Set<LocalID> = []
                for succ in bb.successors {
                    outSet.formUnion(liveIn[succ] ?? [])
                }
                // Terminator uses
                switch bb.terminator {
                case .returnValue(let op, _), .throwErr(let op, _):
                    if let op { addOperandUses(op, to: &outSet) }
                default:
                    break
                }
                liveOut[bb.id] = outSet

                var cur = outSet
                for inst in bb.instructions.reversed() {
                    updateLivenessBackward(inst, live: &cur)
                }
                if liveIn[bb.id] != cur {
                    liveIn[bb.id] = cur
                    changed = true
                }
            }
        }

        var result: [BlockID: [Set<LocalID>]] = [:]
        for bb in fn.blocks {
            var cur = liveOut[bb.id] ?? []
            var perInst = [Set<LocalID>](repeating: [], count: bb.instructions.count)
            for idx in stride(from: bb.instructions.count - 1, through: 0, by: -1) {
                perInst[idx] = cur
                updateLivenessBackward(bb.instructions[idx], live: &cur)
            }
            result[bb.id] = perInst
        }
        return result
    }

    private func updateLivenessBackward(_ inst: VILInstruction, live: inout Set<LocalID>) {
        switch inst {
        case .initPlace(let p, let v, _, _):
            if p.projections.isEmpty { live.remove(p.root) }
            addOperandUses(v, to: &live)
        case .assignPlace(let p, let v, _, _):
            if p.projections.isEmpty { live.remove(p.root) } else { live.insert(p.root) }
            addOperandUses(v, to: &live)
        case .readPlace(let p, _), .movePlace(let p, _, _), .copyPlace(let p, _, _, _),
             .destructure(let p, _), .optTake(let p, _, _), .beginBorrow(_, let p, _, _):
            live.insert(p.root)
        case .optPut(let p, let v, _), .optReplace(let p, let v, _, _):
            live.insert(p.root)
            addOperandUses(v, to: &live)
        case .storeView(let dst, let val, _, _):
            live.insert(dst.root)
            live.insert(val)
        case .call(_, _, _, _, let args, let dest, _):
            if let d = dest { live.remove(d) }
            for a in args { addOperandUses(a.operand, to: &live) }
        case .mintView(let dest, _, _, _, _, _):
            live.remove(dest)
        default:
            break
        }
    }

    private func addOperandUses(_ op: VILOperand, to set: inout Set<LocalID>) {
        switch op {
        case .local(let l): set.insert(l)
        case .place(let p): set.insert(p.root)
        default: break
        }
    }

    // MARK: - Pass 5: `@nopanic` Verification & Reverse-Order `deinit` Lowering (§9.1, §5.5)

    private func runPass5NoPanicAndDeinit(_ fn: VILFunction, stateAtInst: Pass1Result) {
        // 5a. `@nopanic` verification (§9.1)
        if fn.isNoPanic {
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
                        diagnostics.error(.noPanicViolation, "bounds-checked indexing is forbidden in `@nopanic` function `\(fn.name)`; use `.get(i)` (§9.1)", at: span)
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
                    case .panicCall(let span):
                        diagnostics.error(.noPanicViolation, "`panic` cannot be called from `@nopanic` function `\(fn.name)` (§9.1)", at: span)
                    case .call(_, let calleeName, let isNP, _, _, _, let span) where !isNP:
                        diagnostics.error(.noPanicViolation, "call to non-`@nopanic` function `\(calleeName)` is forbidden in `@nopanic` function `\(fn.name)` (§9.1)", at: span)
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
                        case .borrowedPattern, .closureCapture, .dropFlag, .param(mode: .read), .param(mode: .inout):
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
            switch proj {
            case .field(let name, _):
                if case .nominal(let sym, let args) = program.types[cur],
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

    private func formatPlace(_ place: Place, in fn: VILFunction) -> String {
        fn.locals[place.root.rawValue].name + place.projections.map(\.description).joined()
    }
}
