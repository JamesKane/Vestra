// Where the storage of a local of an ordinary function begins and ends, in an
// optimized build, so that LLVM may give locals that never exist together the
// same room. MIR's `scopeEnd` says where one is over (docs/10-fibers.md §3); a
// suspending function has an analysis of its own (FrameStorage.swift).

import VestraMIR

struct ScopeStorage {
    /// Before which statements a local begins, and after which it ends.
    fileprivate(set) var starts: [BlockID: [Int: [LocalID]]] = [:]
    fileprivate(set) var ends: [BlockID: [Int: [LocalID]]] = [:]

    /// What may be so of a local's storage at a point: both, where ways meet.
    fileprivate struct State: OptionSet, Equatable {
        let rawValue: UInt8
        static let live = State(rawValue: 1)
        static let ended = State(rawValue: 2)
    }
}

extension CodeGenerator {
    func scopeStorage(_ f: MIRFunction, _ inPlace: [LocalID: InPlace]) -> ScopeStorage {
        var found = ScopeStorage()
        /// The local whose room `local` is in.
        func room(_ local: LocalID) -> LocalID {
            var one = local, seen: Set<LocalID> = []
            while let next = inPlace[one], seen.insert(one).inserted { one = next.parent }
            return one
        }
        // Declared variables that some scope ends, and that are more than LLVM keeps
        // in registers. The checker holds every view of a variable within its
        // scope. It does not so hold what the compiler makes: the environment of a
        // closure, or a copy passed to a call, can be pointed at after the
        // `scopeEnd` MIR gives it, so none of those is marked.
        var candidates: Set<LocalID> = []
        for block in f.blocks {
            for case (.scopeEnd(let locals), _) in block.statements { candidates.formUnion(locals) }
        }
        let parameters = Set(f.parameters.map(\.local))
        candidates = candidates.filter { local in
            guard local != 0, !parameters.contains(local), inPlace[local] == nil,
                  case .binding = f.locals[local].kind,
                  case .value(let type) = f.locals[local].type else { return false }
            return properties.size(type) > 2 * pointerBytes
        }
        if candidates.isEmpty { return found }

        /// The locals a statement names, and those it writes whatever they held.
        func access(_ statement: Statement) -> (all: Set<LocalID>, defines: Set<LocalID>) {
            var all: Set<LocalID> = []
            for place in places(of: statement) { all.formUnion(FrameStorage.locals(place).map(room)) }
            var read: Set<LocalID> = []
            let written: MIRPlace?
            switch statement {
            case .assign(let place, let rvalue):
                for one in rvalue.places { read.formUnion(FrameStorage.locals(one).map(room)) }
                written = keepsSome(rvalue) ? nil : place
            case .call(let call, let destination):
                for one in [call.value].compactMap({ $0 }) + call.arguments.compactMap(\.place) {
                    read.formUnion(FrameStorage.locals(one).map(room))
                }
                written = destination
            default:
                written = nil
            }
            // A temporary built in place is the first thing written of its room.
            guard let written, written.isLocal, !read.contains(room(written.localID)) else { return (all, []) }
            return (all, [room(written.localID)])
        }

        var refused: Set<LocalID> = []
        var entry = [[LocalID: ScopeStorage.State]?](repeating: nil, count: f.blocks.count)
        entry[0] = Dictionary(uniqueKeysWithValues: candidates.map { ($0, .ended) })
        var work: [BlockID] = [0]
        /// Runs a block from `state`, saying what it does to whoever asks.
        func run(_ id: BlockID, _ state: inout [LocalID: ScopeStorage.State], record: Bool) {
            for (index, (statement, _)) in f.blocks[id].statements.enumerated() {
                if case .scopeEnd(let locals) = statement {
                    for local in locals where candidates.contains(local) {
                        if record { found.ends[id, default: [:]][index, default: []].append(local) }
                        state[local] = .ended
                    }
                    continue
                }
                let (all, defines) = access(statement)
                for local in all.sorted() where candidates.contains(local) {
                    let before = state[local]!
                    if record && before.contains(.ended) {
                        // Only a whole write of what has surely ended begins it.
                        if defines.contains(local) && before == .ended {
                            found.starts[id, default: [:]][index, default: []].append(local)
                        } else {
                            refused.insert(local)
                        }
                    }
                    state[local] = .live
                }
            }
            for place in f.blocks[id].terminator.operands.compactMap(\.place) {
                for local in FrameStorage.locals(place).map(room) where candidates.contains(local) {
                    if record && state[local]!.contains(.ended) { refused.insert(local) }
                }
            }
        }
        while let id = work.popLast() {
            var state = entry[id]!
            run(id, &state, record: false)
            for next in f.blocks[id].terminator.successors {
                var merged = state
                if let had = entry[next] { merged.merge(had) { $0.union($1) } }
                if merged != entry[next] {
                    entry[next] = merged
                    work.append(next)
                }
            }
        }
        for id in f.blocks.indices {
            guard var state = entry[id] else { continue }
            run(id, &state, record: true)
        }

        func kept(_ marks: [BlockID: [Int: [LocalID]]]) -> [BlockID: [Int: [LocalID]]] {
            marks.mapValues { $0.mapValues { $0.filter { !refused.contains($0) } } }
        }
        found.starts = kept(found.starts)
        found.ends = kept(found.ends)
        return found
    }
}
