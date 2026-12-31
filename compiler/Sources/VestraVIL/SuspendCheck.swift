import VestraCore
import VestraDiagnostics
import VestraSema

// §12.7: no `@threadbound` value is live across a suspending call.
//
// A value is live while it may still be used, which for one with a `deinit` is up
// to the end of its scope, and while a live view has it as a source. What views
// what comes from the loan analysis; what is still used is worked out here.

struct SuspendCheck {
    let fn: VILFunction
    let program: TypedProgram
    let diagnostics: DiagnosticEngine
    /// The loans in force just before each call that suspends or may.
    let loansAtCall: [SourceSpan: LoanState]
    /// Whether a local may hold a value just before an instruction.
    let isHeld: (LocalID, BlockID, Int) -> Bool
    /// Type parameters and associated types a value of which is live at a
    /// suspending call: what stands for them must not be `@threadbound`.
    var mustNotBeThreadbound: Set<TypeID> = []
    /// The same of what is given to a `some` parameter.
    var holdsOpaque = false
    /// The bytes of this frame's locals that are live across each suspending call.
    var keptAcross: [SourceSpan: Int] = [:]

    mutating func run() {
        guard !loansAtCall.isEmpty else { return }
        var liveAtEntry = [Set<LocalID>](repeating: [], count: fn.blocks.count)
        var changed = true
        while changed {
            changed = false
            for block in fn.blocks.reversed() {
                var live = liveAtExit(of: block, liveAtEntry)
                for inst in block.instructions.reversed() { transfer(inst, &live) }
                if live != liveAtEntry[block.id.rawValue] {
                    liveAtEntry[block.id.rawValue] = live
                    changed = true
                }
            }
        }

        var reported: Set<SourceSpan> = []
        for block in fn.blocks {
            var live = liveAtExit(of: block, liveAtEntry)
            for (index, inst) in block.instructions.enumerated().reversed() {
                if case .loanCall(let args, let dest, _, let span, _, _) = inst, let loans = loansAtCall[span] {
                    var across = live
                    if let dest { across.remove(dest) }
                    // What the call borrows is held for as long as it runs.
                    for arg in args where arg.mode != .sink {
                        across.formUnion([arg.value, arg.root].compactMap { $0 })
                    }
                    // What it takes is the callee's to answer for.
                    // A default that suspends does so while the earlier ones are held.
                    let held = program.suspendingDefaults[span].map { args.dropLast($0).count } ?? 0
                    for (position, arg) in args.enumerated() {
                        if position < held {
                            across.formUnion([arg.value, arg.root].compactMap { $0 })
                        } else if arg.mode == .sink, let value = arg.value, fn.locals[value.rawValue].kind == .temp {
                            across.remove(value)
                        }
                    }
                    if program.suspendingCalls.contains(span) || program.suspendingDefaults[span] != nil {
                        keptAcross[span] = max(keptAcross[span] ?? 0, bytes(across, loans, block.id, index))
                    }
                    if !reported.contains(span), let name = threadbound(across, loans, block.id, index) {
                        reported.insert(span)
                        report(name, at: span)
                    }
                }
                transfer(inst, &live)
            }
        }
    }

    /// The size of the variables that must still be in the frame: those used later,
    /// and those a live view views.
    private func bytes(_ live: Set<LocalID>, _ loans: LoanState, _ block: BlockID, _ index: Int) -> Int {
        var kept: Set<LocalID> = []
        for id in live where isHeld(id, block, index) {
            kept.insert(id)
            for case .place(let place) in (loans.locals[id]?.bound ?? []).map(\.source) { kept.insert(place.root) }
        }
        // A temporary that only stands for a borrow of something is no storage of
        // its own. Any other counts until it is taken over or destroyed (§12.7).
        let borrows = Set(fn.blocks.flatMap(\.instructions).compactMap { inst -> LocalID? in
            if case .loanBorrow(let dest, _, _, _) = inst { return dest }
            return nil
        })
        return kept.reduce(0) { total, id in
            let local = fn.locals[id.rawValue]
            switch local.kind {
            // A `read` or `inout` parameter is the caller's storage.
            case .param(mode: .read), .param(mode: .inout), .closureCapture: return total
            case .temp where borrows.contains(id): return total
            default: return total + (program.rules.layout(of: local.type)?.size ?? 0)
            }
        }
    }

    /// The first thread-bound value that is live, by the name to report.
    private mutating func threadbound(_ live: Set<LocalID>, _ loans: LoanState, _ block: BlockID, _ index: Int) -> String? {
        var candidates = live
        // What is borrowed from the caller is held throughout.
        for local in fn.locals {
            switch local.kind {
            case .param(mode: .read), .param(mode: .inout), .closureCapture: candidates.insert(local.id)
            default: break
            }
        }
        for id in candidates.sorted(by: { $0.rawValue < $1.rawValue }) {
            let local = fn.locals[id.rawValue]
            if local.kind != .temp && !isHeld(id, block, index) { continue }
            if program.rules.isThreadbound(local.type) { return displayName(id) }
            noteParameters(of: local.type)
            for held in loans.locals[id]?.bound ?? [] {
                let source: LocalID
                switch held.source {
                case .place(let place): source = place.root
                case .own(let param): source = param
                }
                if program.rules.isThreadbound(fn.locals[source.rawValue].type) { return displayName(source) }
                noteParameters(of: fn.locals[source.rawValue].type)
            }
        }
        return nil
    }

    private mutating func noteParameters(of type: TypeID, _ seen: Set<TypeID> = []) {
        if seen.contains(type) { return }
        let next = seen.union([type])
        switch program.types[type] {
        case .typeParam, .assocType: mustNotBeThreadbound.insert(type)
        case .someBound(_, let origin) where origin == nil || origin?.parameter != nil: holdsOpaque = true
        case .someBound(_, let origin?):
            if let hidden = program.rules.hiddenDefinition(of: origin) {
                noteParameters(of: program.rules.substitute(hidden.type, with: hidden.substitution), next)
            }
        case .nominal(_, let args):
            for case .type(let argument) in args { noteParameters(of: argument, next) }
        default: break
        }
        for held in program.rules.directHeldTypes(of: type) { noteParameters(of: held, next) }
    }

    private func report(_ name: String, at span: SourceSpan) {
        let what = name.isEmpty ? "a temporary" : "`\(name)`"
        if program.suspendingCalls.contains(span) || program.suspendingDefaults[span] != nil {
            diagnostics.error(.threadboundSuspend, "\(what) is `@threadbound` and live across this suspending call (§12.7)", at: span)
        } else {
            diagnostics.error(.unimplemented, "\(what) is `@threadbound` and live across a call that may suspend, which this compiler does not check at each instantiation", at: span)
        }
    }

    private func displayName(_ id: LocalID) -> String {
        let local = fn.locals[id.rawValue]
        return local.kind == .temp ? "" : local.name
    }

    // MARK: - Liveness

    private func liveAtExit(of block: BasicBlock, _ liveAtEntry: [Set<LocalID>]) -> Set<LocalID> {
        var live: Set<LocalID> = []
        for successor in block.successors { live.formUnion(liveAtEntry[successor.rawValue]) }
        switch block.terminator {
        case .returnValue(.some(let value), _), .throwErr(.some(let value), _): use(value, &live)
        default: break
        }
        return live
    }

    private func use(_ operand: VILOperand, _ live: inout Set<LocalID>) {
        switch operand {
        case .local(let id): live.insert(id)
        case .place(let place): live.insert(place.root)
        default: break
        }
    }

    /// Ending a value that has a `deinit`, in it or under it, is a use of it.
    private func runsCode(_ type: TypeID, _ seen: Set<TypeID> = []) -> Bool {
        if seen.contains(type) { return false }
        switch program.types[type] {
        // An abstract type may have a `deinit`: what it is instantiated with decides.
        case .typeParam, .assocType: return true
        case .someBound(_, let origin) where origin == nil || origin?.parameter != nil: return true
        case .someBound(_, let origin?) where program.rules.isThreadbound(type) && origin.parameter == nil: return true
        default: break
        }
        if case .nominal(let sym, let args) = program.types[type] {
            if case .struct(let s) = program.symbols[sym], s.hasDeinit { return true }
            if case .enum(let e) = program.symbols[sym], e.hasDeinit { return true }
            if args.contains(where: { if case .type(let t) = $0 { return runsCode(t, seen.union([type])) }; return false }) {
                return true
            }
        }
        return program.rules.directHeldTypes(of: type).contains { runsCode($0, seen.union([type])) }
    }

    private func transfer(_ inst: VILInstruction, _ live: inout Set<LocalID>) {
        func define(_ place: Place) {
            if place.projections.isEmpty { live.remove(place.root) } else { live.insert(place.root) }
        }
        switch inst {
        case .initPlace(let p, let value, _, _), .assignPlace(let p, let value, _, _):
            define(p)
            use(value, &live)
        case .readPlace(let p, _, _), .destructure(let p, _), .consumingLoopBegin(let p, _), .beginBorrow(_, let p, _, _):
            live.insert(p.root)
        case .movePlace(let p, let dest, _), .copyPlace(let p, _, let dest, _), .optTake(let p, let dest, _):
            if let dest { live.remove(dest) }
            live.insert(p.root)
        case .optPut(let p, let value, _):
            live.insert(p.root)
            use(value, &live)
        case .optReplace(let p, let value, let dest, _):
            if let dest { live.remove(dest) }
            live.insert(p.root)
            use(value, &live)
        case .discardValue(let id, _, _), .loanUse(let id, _), .deinitCall(let id, _, _):
            live.insert(id)
        case .loanBorrow(let dest, let place, _, _), .loanLend(let dest, let place, _):
            live.remove(dest)
            live.insert(place.root)
        case .loanCopy(let dest, let place, _):
            live.remove(dest)
            live.insert(place.root)
        case .loanDerive(let dest, let from, _):
            live.remove(dest)
            live.formUnion(from)
        case .loanStore(let dest, let value, _):
            live.insert(dest.root)
            if let value { live.insert(value) }
        case .loanClosure(let dest, let captures, _):
            live.remove(dest)
            live.formUnion(captures.map(\.place.root))
        case .loanCall(let args, let dest, _, _, _, _):
            if let dest { live.remove(dest) }
            for arg in args { live.formUnion([arg.value, arg.root].compactMap { $0 }) }
        case .call(_, _, _, _, let args, _, _):
            for arg in args { use(arg.operand, &live) }
        case .scopeExit(let locals, _):
            // A capability bound by `with` is live to the end of its block.
            for id in locals where fn.boundCapabilities.contains(id) || runsCode(fn.locals[id.rawValue].type) {
                live.insert(id)
            }
        case .tempEnd(let locals, _):
            // A temporary is live to where it ends, whether or not ending it
            // runs anything.
            for id in locals
            where runsCode(fn.locals[id.rawValue].type) || program.rules.isThreadbound(fn.locals[id.rawValue].type) {
                live.insert(id)
            }
        default:
            break
        }
    }
}
