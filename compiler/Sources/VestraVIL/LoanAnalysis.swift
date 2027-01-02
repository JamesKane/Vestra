import VestraCore
import VestraDiagnostics
import VestraSema

// The forward loan analysis of §5.3-§5.5, after `experiments/calculus/core.py`.
//
// Every local that holds a view has a bound: what it views. An access to a place
// spoils every holder of that place that it conflicts with, and a spoiled value
// may not be used. Liveness is never computed.

enum LoanSource: Hashable {
    case place(Place)
    /// Whatever a parameter already viewed when the function was called.
    case own(LocalID)
}

struct Held: Hashable {
    let source: LoanSource
    let access: BorrowMode
    /// The innermost call whose arguments were being evaluated when this was
    /// borrowed exclusively.
    var born: Int? = nil
    /// The call that was given this exclusive hold, while it is one of that
    /// call's own (§5.6).
    var by: Int? = nil
    /// The calls whose own holds a read passed, to make this view. It must be
    /// dead when each of them begins.
    var under: Set<Int> = []
    /// Only the value of the place was taken: a move or a write of the place
    /// conflicts, and an access formed for the call does not.
    var copied = false
}

struct Spoil: Equatable {
    enum Cause { case read, written, moved, gone, frameGone }
    let cause: Cause
    let place: Place
    let at: SourceSpan
}

struct LocalLoans: Equatable {
    var bound: Set<Held> = []
    var spoiled: Spoil? = nil
}

/// What each local holds. A local that is absent holds nothing.
struct LoanState: Equatable {
    var locals: [LocalID: LocalLoans] = [:]
    /// The calls whose arguments are being evaluated, the innermost last.
    var calls: [Int] = []
    /// Where each of them last formed an exclusive hold, to say so.
    var formedAt: [Int: SourceSpan] = [:]

    mutating func join(_ other: LoanState) {
        // A path that leaves a call half made has no part in it any more.
        calls = Array(zip(calls, other.calls).prefix { $0 == $1 }.map(\.0))
        formedAt.merge(other.formedAt) { mine, _ in mine }
        for (id, loans) in other.locals {
            var mine = locals[id] ?? LocalLoans()
            mine.bound.formUnion(loans.bound)
            mine.spoiled = mine.spoiled ?? loans.spoiled
            locals[id] = mine
        }
    }
}

/// What a lent closure stores into a view it captured: it may, where the function
/// around it already has each source within that view's bound (§5.4). Without a
/// destination, it is what the closure returns or throws: a copy of what was
/// captured, which may leave only where that views static data.
struct CaptureStore {
    enum Source {
        /// A place inside a captured variable.
        case place(name: String, projections: [PlaceProjection], access: BorrowMode)
        /// What a captured view already viewed.
        case own(name: String)
    }
    let into: String?
    let from: [Source]
    let span: SourceSpan
}

struct LoanAnalysis {
    let fn: VILFunction
    let program: TypedProgram
    let diagnostics: DiagnosticEngine
    let allowedReturn: VILVerifier.AllowedReturnSources
    let isUnionPlace: (Place) -> Bool
    let typeOfPlace: (Place) -> TypeID

    /// Whether the closure is lent where it is written, so that the function around
    /// it judges what it stores into its captures.
    var isLent = false
    private(set) var captureStores: [CaptureStore] = []
    /// Those of the closures lent in this function, by where each is written.
    var lentStores: [Written: [CaptureStore]] = [:]
    /// What each of them owns of this function's locals, by the name captured.
    var lentOwned: [Written: [String: LocalID]] = [:]
    private var state = LoanState()
    private var reporting = false
    private var reported: Set<LocalID> = []
    /// The state before each call that suspends or may, for `SuspendCheck`.
    private(set) var loansAtCall: [SourceSpan: LoanState] = [:]

    init(
        fn: VILFunction, program: TypedProgram, diagnostics: DiagnosticEngine,
        allowedReturn: VILVerifier.AllowedReturnSources, isUnionPlace: @escaping (Place) -> Bool,
        typeOfPlace: @escaping (Place) -> TypeID
    ) {
        self.fn = fn
        self.program = program
        self.diagnostics = diagnostics
        self.allowedReturn = allowedReturn
        self.isUnionPlace = isUnionPlace
        self.typeOfPlace = typeOfPlace
    }

    mutating func run() {
        guard !fn.blocks.isEmpty else { return }
        var entry = LoanState()
        for local in fn.locals where local.isNonescaping {
            // A capture that was moved in views what it viewed where it was.
            var kind = local.kind
            if fn.ownedCaptures[local.id] != nil { kind = .param(mode: .sink) }
            switch kind {
            case .param, .closureCapture:
                let access: BorrowMode = local.isWritableView ? .inoutMut : .read
                entry.locals[local.id] = LocalLoans(bound: [Held(source: .own(local.id), access: access)])
            default:
                break
            }
        }

        // The lattice is finite and every transfer is monotone, so this ends.
        var atEntry: [BlockID: LoanState] = [fn.entryBlock: entry]
        var work: [BlockID] = [fn.entryBlock]
        while let id = work.popLast() {
            let block = fn.blocks[id.rawValue]
            state = atEntry[id] ?? LoanState()
            for inst in block.instructions { transfer(inst) }
            for successor in block.successors {
                var next = atEntry[successor] ?? LoanState(calls: state.calls)
                next.join(state)
                if atEntry[successor] != next {
                    atEntry[successor] = next
                    work.append(successor)
                }
            }
        }

        reporting = true
        for block in fn.blocks {
            guard let start = atEntry[block.id] else { continue }
            state = start
            for inst in block.instructions { transfer(inst) }
            switch block.terminator {
            case .returnValue(let value, let span): leave(value, fn.returnType, at: span)
            case .throwErr(let value, let span): leave(value, fn.throwsType, at: span)
            default: break
            }
        }
    }

    // MARK: - Transfer

    private mutating func transfer(_ inst: VILInstruction) {
        switch inst {
        case .readPlace(let p, let isMut, let span):
            access(p, isMut ? .inoutMut : .read, forming: isMut, at: span)
        case .copyPlace(let p, _, _, let span):
            access(p, .read, at: span)
        case .movePlace(let p, _, let span):
            access(p, .inoutMut, cause: .moved, at: span)
        case .destructure(let p, let span), .optTake(let p, _, let span):
            access(p, .inoutMut, at: span)
        case .assignPlace(let p, _, _, let span), .optReplace(let p, _, _, let span):
            // Writing an `inout` binding uses it: its storage is borrowed.
            access(p, .inoutMut, overwrite: p.projections.isEmpty && !isInoutPattern(p.root), at: span)
        case .optPut(let p, _, let span):
            // `put` looks at the slot, so it uses what the slot holds (§5.5).
            access(p, .inoutMut, at: span)
        case .loanBorrow(let dest, let place, let mode, let span):
            let passed = access(place, mode, forming: true, at: span)
            state.locals[dest] = LocalLoans(bound: formed(held(place, mode), at: place, mode, past: passed))
            if mode == .inoutMut, let call = state.calls.last { state.formedAt[call] = span }
        case .loanCopy(let dest, let place, let span):
            access(place, .read, at: span)
            state.locals[dest] = LocalLoans(bound: [Held(source: .place(place), access: .read, copied: true)])
        case .callOpen(let call, _):
            // Calls are numbered as they are opened, so what an earlier time here
            // left has this number or a later one, and is no longer anyone's.
            retag {
                if let born = $0.born, born >= call { $0.born = nil }
                if $0.by == call { $0.by = nil }
            }
            state.calls.append(call)
        case .loanOwn(let call, let value, _):
            own(call, value)
        case .loanDerive(let dest, let from, let span):
            var bound: Set<Held> = []
            for source in from {
                use(source, at: span)
                bound.formUnion(copiedOut(of: source, into: dest))
            }
            state.locals[dest] = LocalLoans(bound: bound)
        case .loanClosure(let dest, let captures, let closure):
            let span = closure.span
            var bound: Set<Held> = []
            for capture in captures {
                let passed = access(capture.place, capture.mode, forming: true, at: span)
                bound.formUnion(formed(held(capture.place, capture.mode), at: capture.place, capture.mode, past: passed))
            }
            // A closure cannot change what another of its captures views,
            // whichever of the two its body names first.
            for capture in captures { use(capture.place.root, at: span) }
            for store in lentStores[closure] ?? [] where !isMadeOf(store, by: closure, captures) { check(store, captures, at: closure) }
            state.locals[dest] = LocalLoans(bound: bound)
        case .loanMade(let dest, let closure, let captures):
            for store in lentStores[closure] ?? [] where isMadeOf(store, by: closure, captures) {
                for source in store.from {
                    guard case .own(let name) = source, let root = captured(name, captures, by: closure) else { continue }
                    state.locals[dest, default: LocalLoans()].bound.formUnion(state.locals[root]?.bound ?? [])
                }
            }
        case .loanLend(let dest, let place, let span):
            if !place.projections.isEmpty && !fn.locals[place.root.rawValue].isMutable && !goesThroughView(place) {
                if reporting && !diagnostics.diagnostics.contains(where: { $0.primarySpan == span }) {
                    diagnostics.error(.exclusivity, "a `nonescaping` function value held in a field may be used only where that place can be borrowed `inout` (§7.4)", at: span)
                }
            }
            let passed = access(place, .inoutMut, forming: true, at: span)
            state.locals[dest] = LocalLoans(bound: formed(held(place, .inoutMut), at: place, .inoutMut, past: passed))
        case .loanUse(let id, let span):
            use(id, at: span)
        case .loanStore(let dest, let value, let span):
            store(dest, value, at: span)
        case .loanCall(let args, let dest, let resultType, let span, let made, let parent):
            if reporting && (program.suspendingCalls.contains(span) || program.maybeSuspendingCalls.contains(span)
                || program.suspendingDefaults[span] != nil) {
                loansAtCall[span, default: LoanState()].join(state)
            }
            if let made { begin(made, at: span) }
            call(args, dest, resultType, at: span)
            if let made { end(made, parent: parent, result: dest) }
        case .call(_, _, _, _, let args, _, let span):
            for arg in args {
                if case .local(let id) = arg.operand { use(id, at: span) }
            }
        case .scopeExit(let locals, let span), .tempEnd(let locals, let span):
            for id in locals { drop(id, at: span) }
        default:
            break
        }
    }

    /// An exclusive borrow of a place says during which call it was made, and a
    /// view made past a call's own hold says so.
    private func formed(_ bound: Set<Held>, at place: Place, _ mode: BorrowMode, past: Set<Int>) -> Set<Held> {
        var result: Set<Held> = []
        for var held in bound {
            if mode == .inoutMut && held.born == nil && held.source == .place(place) { held.born = state.calls.last }
            held.under.formUnion(past)
            result.insert(held)
        }
        return result
    }

    private mutating func retag(_ change: (inout Held) -> Void) {
        for (id, var loans) in state.locals where loans.bound.contains(where: { $0.born != nil || $0.by != nil || !$0.under.isEmpty }) {
            loans.bound = Set(loans.bound.map { held in
                var held = held
                change(&held)
                return held
            })
            state.locals[id] = loans
        }
    }

    /// `value` is an argument of the call. What it holds that was borrowed since
    /// the call was opened is the call's own, in it and in the temporaries it was
    /// made through; a variable that holds the same keeps it for itself.
    private mutating func own(_ call: Int, _ value: LocalID) {
        let given = Set((state.locals[value]?.bound ?? []).filter { ($0.born ?? 0) >= call }.map(\.source))
        guard !given.isEmpty else { return }
        for (id, var loans) in state.locals where fn.locals[id.rawValue].kind == .temp {
            loans.bound = Set(loans.bound.map { held in
                var held = held
                if let born = held.born, born >= call, given.contains(held.source) { held.by = call }
                return held
            })
            state.locals[id] = loans
        }
    }

    /// The call begins: a view that was made past one of its own holds, and is
    /// still wanted, sees what the call may change (§5.6).
    private mutating func begin(_ call: Int, at span: SourceSpan) {
        for (id, loans) in state.locals where loans.spoiled == nil {
            for held in loans.bound where held.under.contains(call) {
                guard case .place(let place) = held.source else { continue }
                state.locals[id]?.spoiled = Spoil(cause: .written, place: place, at: state.formedAt[call] ?? span)
                break
            }
        }
        retag { $0.under.remove(call) }
    }

    /// The call is over. What its result still holds is the holding of the call
    /// it is an argument of.
    private mutating func end(_ call: Int, parent: Int?, result: LocalID?) {
        if let i = state.calls.lastIndex(of: call) { state.calls.removeSubrange(i...) }
        if let result, var loans = state.locals[result] {
            // The result is handed on: it is for the outer call to take.
            loans.bound = Set(loans.bound.map { held in
                var held = held
                if let born = held.born, born >= call { held.born = parent }
                held.by = nil
                return held
            })
            state.locals[result] = loans
        }
        retag { if $0.by == call { $0.by = nil } }
    }

    /// An access to a place: every live holder it conflicts with is spoiled.
    /// `forming` says that it begins a borrow, and writes nothing itself. The
    /// calls whose own holds a read passes are returned (§5.6).
    @discardableResult
    private mutating func access(
        _ p: Place, _ mode: BorrowMode, overwrite: Bool = false, cause: Spoil.Cause? = nil, forming: Bool = false,
        at span: SourceSpan
    ) -> Set<Int> {
        if !overwrite { use(p.root, at: span) }
        let p = widened(p)
        var passed: Set<Int> = []
        for (id, loans) in state.locals where loans.spoiled == nil {
            var conflicts = false
            for held in loans.bound {
                guard case .place(let q) = held.source,
                      (mode == .inoutMut || held.access == .inoutMut) && p.overlaps(widened(q), isUnionAt: isUnionPlace)
                else { continue }
                if held.copied {
                    if !forming { conflicts = true }
                } else if mode == .read, let by = held.by, state.calls.contains(by), fn.locals[id.rawValue].kind == .temp {
                    passed.insert(by)
                } else {
                    conflicts = true
                }
            }
            if conflicts, fn.locals[id.rawValue].name.hasPrefix("$cap") {
                // No later use is needed: the block itself is the use.
                if reporting && !diagnostics.diagnostics.contains(where: { $0.primarySpan == span }) {
                    diagnostics.error(.exclusivity, "`\(fn.locals[p.root.rawValue].name)` is bound as a capability for this `with` block (§8.2)", at: span)
                }
                continue
            }
            if conflicts {
                let why = cause ?? (mode == .inoutMut ? .written : .read)
                state.locals[id]?.spoiled = Spoil(cause: why, place: p, at: span)
            }
        }
        return passed
    }

    /// The bound of a borrow of `p`: the place, and what the value there views.
    private func held(_ p: Place, _ mode: BorrowMode) -> Set<Held> {
        let root = fn.locals[p.root.rawValue]
        // A view of lent storage lasts as long as what it was reached through,
        // and one of a `static` for good. A temporary's ends with it.
        if case .lent(_, let ends) = root.kind {
            var bound = state.locals[p.root]?.bound ?? []
            if ends { bound.insert(Held(source: .place(p), access: mode)) }
            return bound
        }
        var bound: Set<Held> = []
        // What is reached through a `Span` is copied out of its view, not borrowed from the `Span`.
        if !reachesThroughSpan(p) {
            // What a read binding reaches through a view it holds is no storage
            // of the binding's: it is kept alive by what the binding borrows.
            if case .borrowedPattern(let source?) = root.kind, goesThroughView(p) {
                bound.formUnion(held(source, mode))
            } else {
                bound.insert(Held(source: .place(p), access: mode))
            }
        }
        // A field that can hold no view is borrowed without what its struct views (§5.4).
        let plainField = !p.projections.isEmpty && !goesThroughView(p)
            && !mayBeView(typeOfPlace(p))
        if (root.isNonescaping && !plainField) || p.projections.contains(.deref) || isInoutPattern(p.root) {
            bound.formUnion(state.locals[p.root]?.bound ?? [])
        }
        if fn.capabilityHolders.contains(p.root) {
            // The view holds the place as the capability did (§8.2).
            bound.formUnion(state.locals[p.root]?.bound ?? [])
        }
        return bound
    }

    /// Whether the first view on the way to `p` is a `Span`, which is copied and
    /// not borrowed (§5.4).
    private func reachesThroughSpan(_ p: Place) -> Bool {
        var prefix = Place(root: p.root)
        for projection in p.projections {
            let type = unwrapped(typeOfPlace(prefix))
            if isSpan(type) { return true }
            if isMutSpan(type) { return false }
            prefix = prefix.appending(projection)
        }
        return false
    }

    private mutating func store(_ dest: Place, _ value: LocalID?, at span: SourceSpan) {
        let whole = dest.projections.isEmpty
        access(dest, .inoutMut, overwrite: whole, at: span)
        var bound: Set<Held> = []
        if let value {
            use(value, at: span)
            bound = state.locals[value]?.bound ?? []
        }
        // An `inout` binding is another name for part of a place: what is stored
        // through it is stored there.
        if case .inoutPattern(let source) = fn.locals[dest.root.rawValue].kind {
            if let value { storeThroughBinding(dest, source: source, value: value, bound: bound, at: span) }
            return
        }
        if whole {
            checkStore(bound, into: dest.root, at: span, direct: true)
            state.locals[dest.root] = LocalLoans(bound: bound)
        } else if !bound.isEmpty {
            // A store through a view is a store into what that view views.
            var destinations: [LocalID] = [dest.root]
            if goesThroughView(dest) {
                // An element taken out of a piece is held on the piece's storage
                // too, which a view of this type cannot be looking at.
                if let value, cannotView(fn.locals[value.rawValue].type, elementsOf: fn.locals[dest.root.rawValue].type) {
                    let owned = Set(bound.compactMap { held -> LocalID? in
                        if case .own(let param) = held.source { return param }
                        return nil
                    })
                    // Nor the very array of such elements that the view is of: it is
                    // where the value was read from, not what the value views.
                    let slots = Set((state.locals[dest.root]?.bound ?? []).compactMap { held -> Place? in
                        if case .place(let q) = held.source, isArray(typeOfPlace(q), of: fn.locals[dest.root.rawValue].type) { return q }
                        return nil
                    })
                    bound = bound.filter {
                        // Only a reborrow of a whole `MutSpan` parameter is dropped: a
                        // view of something inside it is what the value views.
                        if case .place(let q) = $0.source {
                            let reborrow = q.projections.isEmpty && owned.contains(q.root) && isMutSpan(fn.locals[q.root.rawValue].type)
                            return !reborrow && !slots.contains(q)
                        }
                        return true
                    }
                }
                for held in state.locals[dest.root]?.bound ?? [] {
                    switch held.source {
                    case .own(let param):
                        refuseStore(bound, through: param, at: span)
                    case .place(let q):
                        if fn.locals[q.root.rawValue].isNonescaping && !destinations.contains(q.root) {
                            destinations.append(q.root)
                        }
                    }
                }
            }
            for id in destinations {
                checkStore(bound, into: id, at: span, direct: !goesThroughView(dest))
                state.locals[id, default: LocalLoans()].bound.formUnion(bound)
            }
        }
    }

    /// The bound of an `inout` binding names every place it may be part of.
    private mutating func storeThroughBinding(_ dest: Place, source: Place, value: LocalID, bound: Set<Held>, at span: SourceSpan) {
        let held = state.locals[dest.root]?.bound ?? []
        // Behind a view a parameter brought, even what the binding already holds
        // may be in the wrong part of it (`m[1] = m[0]`).
        if goesThroughView(dest) || goesThroughView(source) || isMutSpan(unwrapped(typeOfPlace(source))) {
            let stored = bound.filter { one in
                if case .place = one.source { return !held.contains { $0.source == one.source } }
                return true
            }
            for had in held {
                if case .own(let param) = had.source { refuseStore(stored, through: param, at: span) }
            }
        }
        // What the binding already held goes back where it was.
        let new = bound.filter { one in !held.contains { $0.source == one.source } }
        guard !new.isEmpty else { return }
        var destinations: [LocalID] = [source.root]
        for had in held {
            switch had.source {
            case .place(let q):
                if q.root != dest.root && fn.locals[q.root.rawValue].isNonescaping && !destinations.contains(q.root) {
                    destinations.append(q.root)
                }
            case .own:
                break
            }
        }
        for id in destinations {
            if case .inoutPattern(let outer) = fn.locals[id.rawValue].kind, id != dest.root {
                storeThroughBinding(Place(root: id), source: outer, value: value, bound: bound, at: span)
                continue
            }
            checkStore(new, into: id, at: span)
            state.locals[id, default: LocalLoans()].bound.formUnion(new)
        }
        state.locals[dest.root, default: LocalLoans()].bound.formUnion(new)
    }

    /// What `dest`, derived from `source`, views. A `Str` or `Span` copied out of
    /// a binding views what the value did, not where the value is: that
    /// is what the same copy out of the place itself would view.
    private func copiedOut(of source: LocalID, into dest: LocalID) -> Set<Held> {
        let bound = state.locals[source]?.bound ?? []
        let type = fn.locals[dest.rawValue].type
        let part: Place?
        switch fn.locals[source.rawValue].kind {
        case .inoutPattern(let p): part = p
        case .borrowedPattern(let p): part = p
        default: part = nil
        }
        guard let place = part, isSpan(type) || program.types[type] == .primitive(.str) else { return bound }
        return bound.filter {
            if case .place(let q) = $0.source { return q.root != place.root }
            return true
        }.union(copiedOut(of: place.root, into: dest))
    }

    /// A store through a view that `param` brought: it may go back only where it
    /// must have come from.
    private mutating func refuseStore(_ bound: Set<Held>, through param: LocalID, at span: SourceSpan) {
        let type = fn.locals[param.rawValue].type
        // Nothing is stored through a `Str` or a `Span`, so a parameter with no
        // other view has nowhere behind it that could be confused with it.
        let views = outerViews(type)
        let flat = !views.isEmpty && views.allSatisfy { isSpan($0) || program.types[$0] == .primitive(.str) }
        refuse(flat || hasOneRoute(type) ? bound.filter { $0.source != .own(param) } : bound, at: span)
    }

    /// §5.4 "Storing a view": what the caller sees may only be given what it already views.
    private mutating func checkStore(_ bound: Set<Held>, into id: LocalID, at span: SourceSpan, direct: Bool = false) {
        if bound.contains(where: { if case .place(let p) = $0.source { return p.root == id }; return false }) {
            refuse(bound, at: span)
        }
        switch fn.locals[id.rawValue].kind {
        case .closureCapture(let name, _, _) where isLent && direct:
            let foreign = bound.filter { $0.source != .own(id) }
            guard reporting, !foreign.isEmpty else { break }
            let sources = foreign.compactMap { captureSource($0, besides: id) }
            if sources.count == foreign.count {
                captureStores.append(CaptureStore(into: name, from: sources, span: span))
            } else {
                refuse(foreign, at: span)
            }
        case .param(mode: .read), .param(mode: .inout), .closureCapture:
            refuse(bound.filter { $0.source != .own(id) }, at: span)
        default:
            break
        }
    }

    private func captureSource(_ held: Held, besides dest: LocalID) -> CaptureStore.Source? {
        switch held.source {
        case .place(let p):
            guard p.root != dest, case .closureCapture(let name, _, _) = fn.locals[p.root.rawValue].kind else { return nil }
            return .place(name: name, projections: p.projections, access: held.access)
        case .own(let id):
            guard let name = captureName(id) else { return nil }
            return .own(name: name)
        }
    }

    /// The name by which the function around this closure knows the local.
    private func captureName(_ id: LocalID) -> String? {
        if case .closureCapture(let name, _, _) = fn.locals[id.rawValue].kind { return name }
        return fn.ownedCaptures[id]?.name
    }

    /// Whether all that the store names is captured here too, so that the function
    /// around this closure can judge it.
    private func isPassedOn(_ store: CaptureStore, _ captured: (String) -> LocalID?) -> Bool {
        func isCapture(_ name: String) -> Bool {
            guard let id = captured(name), captureName(id) != nil else { return false }
            return true
        }
        return isLent && store.into.map(isCapture) != false && store.from.allSatisfy { source in
            switch source {
            case .place(let name, _, _), .own(let name): return isCapture(name)
            }
        }
    }

    /// The store a closure lent here makes: each source is in the destination's bound.
    private mutating func check(_ store: CaptureStore, _ captures: [LoanCapture], at closure: Written) {
        guard let into = store.into else { return checkLeaving(store, captures, at: closure) }
        func captured(_ name: String) -> LocalID? {
            captures.first { fn.locals[$0.place.root.rawValue].name == name }?.place.root
        }
        func isWithin(_ held: Held, _ bound: Set<Held>) -> Bool {
            bound.contains { had in
                guard had.access == .inoutMut || held.access == .read else { return false }
                if had.source == held.source { return true }
                guard case .place(let q) = had.source, case .place(let p) = held.source else { return false }
                return p.root == q.root && p.projections.starts(with: q.projections)
            }
        }
        let allowed = captured(into).map { state.locals[$0]?.bound ?? [] } ?? []
        let isMet = store.from.allSatisfy { source in
            switch source {
            case .place(let name, let projections, let access):
                guard let root = captured(name) else { return false }
                return isWithin(Held(source: .place(Place(root: root, projections: projections)), access: access), allowed)
            case .own(let name):
                guard let root = captured(name) else { return false }
                return (state.locals[root]?.bound ?? []).allSatisfy { isWithin($0, allowed) }
            }
        }
        if isMet { return }
        if !isPassedOn(store, captured) {
            refuse(at: store.span)
        } else if reporting {
            captureStores.append(store)
        }
    }

    private func captured(_ name: String, _ captures: [LoanCapture], by closure: Written) -> LocalID? {
        captures.first(where: { fn.locals[$0.place.root.rawValue].name == name })?.place.root ?? lentOwned[closure]?[name]
    }

    /// Whether `store` is what the closure of a `Self.make` gives for a field, and
    /// may be: what captured views view, as the bound of what is made. The closure
    /// runs once for each field, so a view that could write would be there twice (§10).
    private func isMadeOf(_ store: CaptureStore, by closure: Written, _ captures: [LoanCapture]) -> Bool {
        guard store.into == nil, fn.makeClosures.contains(closure),
              let body = fn.nestedClosures.first(where: { $0.written == closure }) else { return false }
        return (body.returnType == program.types.errorType || program.rules.conforms(body.returnType, to: program.symbols.copyableProtoSym, typeParamBounds: fn.typeParamBounds))
            && store.from.allSatisfy {
                if case .own(let name) = $0 { return captured(name, captures, by: closure) != nil }
                return false
            }
    }

    /// A closure lent here returns or throws what it captured, or a copy of it:
    /// each captured view has to view static data, so that nothing is left in its
    /// bound, or be a capture of this closure's in turn.
    private mutating func checkLeaving(_ store: CaptureStore, _ captures: [LoanCapture], at closure: Written) {
        var passedOn: [CaptureStore.Source] = []
        var isMet = true
        for source in store.from {
            guard case .own(let name) = source,
                  let root = captures.first(where: { fn.locals[$0.place.root.rawValue].name == name })?.place.root
                    ?? lentOwned[closure]?[name]
            else { isMet = false; break }
            for held in state.locals[root]?.bound ?? [] {
                if case .own(let param) = held.source, isLent, let outer = captureName(param) {
                    passedOn.append(.own(name: outer))
                } else {
                    isMet = false
                }
            }
        }
        if !isMet {
            refuseLeaving(at: store.span)
        } else if !passedOn.isEmpty && reporting {
            captureStores.append(CaptureStore(into: nil, from: passedOn, span: store.span))
        }
    }

    private func refuseLeaving(at span: SourceSpan) {
        guard reporting, !diagnostics.diagnostics.contains(where: { $0.primarySpan == span }) else { return }
        diagnostics.error(.viewEscapes, "the result views something that this closure's signature does not let it (§5.4)", at: span)
    }

    private func refuse(_ bound: Set<Held>, at span: SourceSpan) {
        guard !bound.isEmpty else { return }
        refuse(at: span)
    }

    private func refuse(at span: SourceSpan) {
        guard reporting, !diagnostics.diagnostics.contains(where: { $0.primarySpan == span }) else { return }
        diagnostics.error(.viewEscapes, "this view cannot be stored here: it may not live as long as where it would be put (§5.4)", at: span)
    }

    /// A constant index through a view names no element apart from the others.
    private func widened(_ place: Place) -> Place {
        var prefix = Place(root: place.root), result = Place(root: place.root)
        for projection in place.projections {
            let type = typeOfPlace(prefix)
            prefix = prefix.appending(projection)
            if case .constIndex = projection, isSpan(type) || isMutSpan(type) {
                result = result.appending(.dynIndex)
            } else {
                result = result.appending(projection)
            }
        }
        return result
    }

    private func isArray(_ type: TypeID, of view: TypeID) -> Bool {
        guard case .array(let element, _) = program.types[type], case .nominal(_, let args) = program.types[view],
              case .type(let viewed) = args.first else { return false }
        return element == viewed
    }

    /// A string, or a span of something else: it cannot be a view of the elements
    /// of the view it is stored through.
    private func cannotView(_ value: TypeID, elementsOf view: TypeID) -> Bool {
        guard isMutSpan(view), case .nominal(_, let args) = program.types[view], case .type(let element) = args.first else { return false }
        if case .primitive(.str) = program.types[value] { return true }
        guard isSpan(value) || isMutSpan(value), case .nominal(_, let own) = program.types[value], case .type(let viewed) = own.first else { return false }
        return viewed != element
    }

    /// Whether a value of this type may view: an abstract type does unless its
    /// bounds say `Escapable` (§5.4).
    private func mayBeView(_ type: TypeID) -> Bool {
        !program.rules.conforms(type, to: program.symbols.escapableProtoSym, typeParamBounds: fn.typeParamBounds)
    }

    private func isAbstract(_ type: TypeID) -> Bool {
        switch program.types[type] {
        case .typeParam, .assocType, .someBound: return true
        default: return false
        }
    }

    private func unwrapped(_ type: TypeID) -> TypeID {
        if case .optional(let inner) = program.types[type] { return inner }
        return type
    }

    private func isInoutPattern(_ id: LocalID) -> Bool {
        if case .inoutPattern = fn.locals[id.rawValue].kind { return true }
        return false
    }

    private func goesThroughView(_ place: Place) -> Bool {
        var prefix = Place(root: place.root)
        for projection in place.projections {
            let type = unwrapped(typeOfPlace(prefix))
            if projection == .deref || isSpan(type) || isMutSpan(type) { return true }
            prefix = prefix.appending(projection)
        }
        return false
    }

    /// The views a value holds itself, not those behind one. An array holds several.
    private func outerViews(_ type: TypeID, _ seen: Set<TypeID> = []) -> [TypeID] {
        if isSpan(type) || isMutSpan(type) { return [type] }
        switch program.types[type] {
        case .function, .closure, .dynBound, .primitive(.str): return [type]
        default: break
        }
        if isAbstract(type) { return mayBeView(type) ? [type] : [] }
        if seen.contains(type) { return [type, type] }
        let inner = program.rules.directHeldTypes(of: type).flatMap { outerViews($0, seen.union([type])) }
        if case .array = program.types[type] { return inner + inner }
        return inner
    }

    /// Whether something that holds a view can be stored through a value of this type.
    private func plants(_ type: TypeID, _ seen: Set<TypeID> = []) -> Bool {
        if seen.contains(type) { return true }
        return outerViews(type).contains { view in
            guard case .nominal(_, let args) = program.types[view], case .type(let element) = args.first else { return false }
            if isMutSpan(view) && mayBeView(element) { return true }
            // Nothing is stored through what is reached through a `Span` (§5.3 rule 3).
            return isMutSpan(view) && plants(element, seen.union([type]))
        }
    }

    /// Whether all that can be stored through it is one place, so that a view found
    /// in there may go back in there.
    private func hasOneRoute(_ type: TypeID) -> Bool {
        let views = outerViews(type)
        guard views.count == 1, let view = views.first else { return false }
        guard case .nominal(_, let args) = program.types[view], case .type(let element) = args.first else { return true }
        return !plants(element)
    }

    /// The arguments are used together, and the result views what its signature lets it view.
    private mutating func call(_ args: [LoanArg], _ dest: LocalID?, _ resultType: TypeID, at span: SourceSpan) {
        for arg in args {
            if let value = arg.value { use(value, at: span) }
        }
        guard let dest else { return }
        var bound: Set<Held> = []
        if fn.locals[dest.rawValue].isNonescaping {
            for arg in args where arg.contribution != .none {
                guard let value = arg.value else { continue }
                let given = state.locals[value]?.bound ?? []
                if arg.mode == .sink {
                    if arg.isView { bound.formUnion(given) }
                    continue
                }
                let own = arg.isView ? arg.root.flatMap { state.locals[$0]?.bound } ?? [] : []
                bound.formUnion(own)
                // A read-only view is passed on as it is. A temporary `MutSpan` counts
                // only if the result can view the span itself.
                let readOnly = arg.mode == .read && isReadOnlyView(arg.declaredType)
                let unnamed = arg.root.map { fn.locals[$0.rawValue].kind == .temp } ?? true
                let lost = unnamed && isMutSpan(arg.declaredType) && !viewsAView(resultType)
                if arg.contribution == .by && !readOnly && !lost {
                    bound.formUnion(given.subtracting(own))
                }
                // The callee may view a capability's words where they are, if what
                // it gives back can view a view.
                if arg.words != .none {
                    let words = given.filter { held in
                        if case .place(let q) = held.source { return q.root == arg.root }
                        return false
                    }
                    if arg.words == .taken && viewsAView(resultType) { bound.formUnion(words) } else { bound.subtract(words) }
                }
            }
        }
        state.locals[dest] = LocalLoans(bound: bound)
    }

    /// At an exit, after the scopes have ended: the result may only view what outlives the call.
    private mutating func leave(_ value: VILOperand?, _ type: TypeID?, at span: SourceSpan) {
        for local in fn.locals where local.isNonescaping && local.kind == .param(mode: .inout) {
            use(local.id, at: span)
        }
        guard let type,
            mayBeView(type),
            case .local(let result) = value
        else { return }
        // A result that is already spoiled outlived what it views, unless it is a raw
        // mint leaving its discharge block, which takes the signature's bound.
        if let spoil = state.locals[result]?.spoiled, isRawMint(spoil.place.root) || isUnattached(spoil.place.root), allowedReturn.allowUnattached {
            state.locals[result]?.spoiled = nil
        }
        use(result, at: span, escaping: true)
        var captured: [CaptureStore.Source] = []
        defer {
            if !captured.isEmpty { captureStores.append(CaptureStore(into: nil, from: captured, span: span)) }
        }
        for held in state.locals[result]?.bound ?? [] {
            let allowed: Bool
            switch held.source {
            case .own(let id): allowed = allowedReturn.allowedParamBounds.contains(id)
            case .place(let p):
                allowed = allowedReturn.allowedPlaces.contains(p.root)
                    || (isUnattached(p.root) || isRawMint(p.root)) && allowedReturn.allowUnattached
            }
            // What a capture viewed is for the function around a lent closure to judge.
            if !allowed, isLent, case .own(let id) = held.source, let name = captureName(id) {
                captured.append(.own(name: name))
                continue
            }
            if !allowed && reporting && !diagnostics.diagnostics.contains(where: { $0.primarySpan == span }) {
                // A closure has no name of its own to say, and no `@bounded` to write.
                let message = fn.name.contains(".$closure")
                    ? "the closure returns a view of something that it may not: return an index or a copy (§5.4)"
                    : "the result views something that `\(fn.name)`'s signature does not let it (§5.4)"
                diagnostics.error(.viewEscapes, message, at: span)
            }
        }
    }

    private func isUnattached(_ id: LocalID) -> Bool {
        fn.locals[id.rawValue].name.hasPrefix("$unattached")
    }

    private func isRawMint(_ id: LocalID) -> Bool {
        fn.locals[id.rawValue].name.hasPrefix("$with")
    }

    private func isReadOnlyView(_ ty: TypeID) -> Bool {
        switch program.types[ty] {
        case .primitive(.str), .dynBound: return true
        default: return isSpan(ty)
        }
    }

    private func isDynBound(_ ty: TypeID) -> Bool {
        if case .dynBound = program.types[ty] { return true }
        return false
    }

    private func isMutSpan(_ ty: TypeID) -> Bool {
        if case .nominal(let sym, _) = program.types[ty] { return sym == program.symbols.mutSpanSym || sym == program.symbols.mutChunksSym }
        return false
    }

    /// Whether a value of this type may view a place that itself holds a view.
    private func viewsAView(_ ty: TypeID, _ seen: Set<TypeID> = []) -> Bool {
        if seen.contains(ty) { return false }
        let next = seen.union([ty])
        // An abstract type may hold a view of anything.
        if isAbstract(ty) { return mayBeView(ty) }
        if case .nominal(let sym, let args) = program.types[ty],
           sym == program.symbols.spanSym || sym == program.symbols.mutSpanSym || sym == program.symbols.mutChunksSym,
           case .type(let element) = args.first
        {
            return mayBeView(element) || viewsAView(element, next)
        }
        return program.rules.directHeldTypes(of: ty).contains { viewsAView($0, next) }
    }

    private mutating func drop(_ id: LocalID, at span: SourceSpan) {
        // A `read` or `inout` parameter's storage is the caller's, as is a capture's.
        switch fn.locals[id.rawValue].kind {
        case .param(mode: .read), .param(mode: .inout), .closureCapture: return
        default: break
        }
        let dying = Place(root: id)
        let cause: Spoil.Cause = fn.locals[id.rawValue].name.hasPrefix("$frame") ? .frameGone : .gone
        for (other, loans) in state.locals where loans.spoiled == nil && other != id {
            let views = loans.bound.contains { held in
                if case .place(let q) = held.source { return q.root == id }
                return false
            }
            // A protocol capability's words are the block's own, whatever is
            // bound, so a view of them ends with it (§8.2).
            if views && fn.capabilityHolders.contains(id), !isDynBound(fn.locals[id.rawValue].type) {
                // The capability's place lives on, and the view holds it too.
                state.locals[other]?.bound = loans.bound.filter { held in
                    if case .place(let q) = held.source { return q.root != id }
                    return true
                }
            } else if views {
                state.locals[other]?.spoiled = Spoil(cause: cause, place: dying, at: span)
            }
        }
        state.locals[id] = nil
    }

    private mutating func use(_ id: LocalID, at span: SourceSpan, escaping: Bool = false) {
        guard reporting, let spoil = state.locals[id]?.spoiled, reported.insert(id).inserted else { return }
        // Another pass may have said so already.
        if diagnostics.diagnostics.contains(where: { $0.primarySpan == span }) { return }
        let name = displayName(id)
        let targetName = displayName(spoil.place.root)
        let target = targetName.isEmpty ? "a temporary" : "`\(targetName)`"
        let tag: DiagnosticTag
        let what: String
        switch spoil.cause {
        case .read: (tag, what) = (.exclusivity, "\(target) was read")
        case .written: (tag, what) = (.exclusivity, "\(target) was changed")
        case .moved:
            // Between two arguments of one call, it is the call that breaks exclusivity.
            let argument = fn.locals[id.rawValue].kind == .temp
            (tag, what) = (argument ? .exclusivity : .movedWhileBorrowed, "\(target) was moved")
        case .gone: (tag, what) = (.viewEscapes, "\(target) is gone")
        case .frameGone: (tag, what) = (.exclusivity, "the block that wrote a closure in it ended")
        }
        if fn.guardedScrutinees.contains(id) {
            diagnostics.error(
                .exclusivity,
                "a guard cannot change or move \(target) while it is being matched (§5.6)",
                at: spoil.at)
            return
        }
        // A call's argument, spoiled from inside the same call, is two arguments
        // that need one value at once.
        if !escaping, fn.locals[id.rawValue].kind == .temp, !targetName.isEmpty,
           spoil.cause == .read || spoil.cause == .written,
           spoil.at.fileID == span.fileID, spoil.at.start >= span.start, spoil.at.end <= span.end {
            let other = spoil.cause == .read ? "reads" : "changes"
            diagnostics.error(
                tag,
                "one argument of this call views \(target) while another \(other) it (§5.4)",
                at: span,
                labels: [DiagnosticLabel(span: spoil.at, message: "the other argument \(other) \(target) here: take what it needs into a local first")]
            )
            return
        }
        if escaping, spoil.cause == .gone, isUnattached(spoil.place.root) {
            diagnostics.error(
                .viewEscapes,
                "the result cannot leave the function: it is `nonescaping` and was made without a view, so it stays in the block that built it (§5.4)",
                at: span,
                labels: [DiagnosticLabel(span: spoil.at, message: "that block ends here; a case of an `enum` that is not declared `nonescaping` may leave if it holds no view")])
            return
        }
        diagnostics.error(
            escaping ? .viewEscapes : tag,
            escaping
                ? "the result cannot leave the function: \(what) while the result viewed it (§5.4)"
                : "cannot use \(name.isEmpty ? "this view" : "`\(name)`"): \(what) while it was viewed (§5.4)",
            at: span,
            labels: [DiagnosticLabel(span: spoil.at, message: "\(what) here")]
        )
    }

    private func displayName(_ id: LocalID) -> String {
        let local = fn.locals[id.rawValue]
        if case .lent = local.kind, local.name.hasPrefix("$lent") { return "" }
        return local.kind == .temp ? "" : local.name
    }

    private func isSpan(_ ty: TypeID) -> Bool {
        if case .nominal(let sym, _) = program.types[ty] { return sym == program.symbols.spanSym }
        return false
    }
}
