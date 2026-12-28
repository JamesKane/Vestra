// What the need of a suspending function counts of its frame whatever a build
// does with it (§12.7, docs/10-fibers.md §5.2): a variable live across a
// suspension as written, and a temporary from its creation until it is taken
// over or destroyed.

public enum FrameFloor {
    /// The locals that count, over all the suspensions of a function. `keeps`
    /// is as `FrameStorage` takes it.
    public static func locals(of f: MIRFunction, program: MIRProgram, keeps: (Rvalue) -> Bool) -> [LocalID] {
        guard f.suspendLocal != nil, !f.isSynthesized, !f.blocks.isEmpty else { return [] }
        let accesses = f.blocks.map { block in
            block.statements.map { FrameStorage.access($0.0, keeps: keeps) }
        }
        let live = Liveness(f, accesses)
        let addressTaken = FrameStorage.addresses(f, program)
        let held = entries(f)
        var counted: Set<LocalID> = []
        for (id, block) in f.blocks.enumerated() {
            guard var state = held[id] else { continue }
            var after = [Set<LocalID>](repeating: [], count: block.statements.count)
            var next = live.out(id)
            for index in block.statements.indices.reversed() {
                after[index] = next
                next = Liveness.before(accesses[id][index], next)
            }
            for (index, (statement, _)) in block.statements.enumerated() {
                if FrameStorage.suspends(statement, program) {
                    let moved = Set(statement.operands.compactMap(wholeMove))
                    for local in state.subtracting(moved) where local != f.suspendLocal {
                        guard case .value = f.locals[local].type else { continue }
                        switch f.locals[local].kind {
                        case .flag:
                            continue
                        case .temporary:
                            counted.insert(local)
                        case .binding, .parameter, .result:
                            if after[index].contains(local) || accesses[id][index].uses.contains(local)
                                || addressTaken.contains(local) {
                                counted.insert(local)
                            }
                        }
                    }
                }
                apply(statement, to: &state)
            }
        }
        return counted.sorted()
    }

    private static func wholeMove(_ operand: Operand) -> LocalID? {
        guard case .move(let place) = operand, place.isLocal else { return nil }
        return place.localID
    }

    /// What may hold a value after a statement, given what did before it.
    private static func apply(_ statement: Statement, to held: inout Set<LocalID>) {
        for case let local? in statement.operands.map(wholeMove) { held.remove(local) }
        func write(_ place: MIRPlace) {
            if case .local(let l) = place.base { held.insert(l) }
        }
        switch statement {
        case .assign(let place, _): write(place)
        case .call(_, let destination): if let destination { write(destination) }
        case .drop(let place), .dissolve(let place), .forget(let place):
            if place.isLocal { held.remove(place.localID) }
        case .scopeEnd(let locals): held.subtract(locals)
        case .volatileStore(let place, _), .storeUnaligned(let place, _): write(place)
        case .atomic(let op): if let destination = op.destination { write(destination) }
        case .asm(let body): body.outputs.forEach(write)
        case .fence: break
        }
    }

    /// What may hold a value on entry to each block that is reached.
    private static func entries(_ f: MIRFunction) -> [Set<LocalID>?] {
        var found = [Set<LocalID>?](repeating: nil, count: f.blocks.count)
        found[0] = Set(f.parameters.map(\.local))
        var work: [BlockID] = [0]
        while let id = work.popLast() {
            var state = found[id]!
            for (statement, _) in f.blocks[id].statements { apply(statement, to: &state) }
            if case .switchInt(let operand, _, _) = f.blocks[id].terminator, let local = wholeMove(operand) {
                state.remove(local)
            }
            for next in f.blocks[id].terminator.successors {
                let merged = found[next]?.union(state) ?? state
                if merged != found[next] {
                    found[next] = merged
                    work.append(next)
                }
            }
        }
        return found
    }
}
