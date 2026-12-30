import VestraSema

// What the storage of each local of a suspending function has to be in an
// optimized build (docs/10-fibers.md §13). §12.7 counts at full size what is
// live across a suspending call or a pause; the rest may share room.

public struct FrameStorage: Sendable {
    /// Class A: what may be live across a suspension.
    public private(set) var pinned: Set<LocalID> = []
    /// What has had its address taken in a way that may outlast the statement.
    /// The MIR says nothing of where a scope ends, so such a local is taken to
    /// live as long as the function.
    public private(set) var addressTaken: Set<LocalID> = []
    /// The locals of class B whose storage is needed only in parts of the
    /// function: before and after which statements it begins and ends.
    public private(set) var starts: [BlockID: [Int: [LocalID]]] = [:]
    public private(set) var ends: [BlockID: [Int: [LocalID]]] = [:]
    /// Those whose storage has ended when a block is entered.
    public private(set) var endsOnEntry: [BlockID: [LocalID]] = [:]

    struct Access {
        /// What is read, or written in part.
        var uses: Set<LocalID> = []
        /// What is written whole, whatever it held.
        var defines: LocalID? = nil
        var all: Set<LocalID> { defines.map { uses.union([$0]) } ?? uses }
    }

    /// `keeps` says whether an assignment leaves some of what its destination
    /// held, so that it is not a write of the whole.
    public init(function f: MIRFunction, program: MIRProgram, keeps: (Rvalue) -> Bool) {
        let accesses = f.blocks.map { block in
            block.statements.map { Self.access($0.0, keeps: keeps) }
        }
        addressTaken = Self.addresses(f, program)

        let live = Liveness(f, accesses)
        let liveIn = live.liveIn
        func liveOut(_ id: BlockID) -> Set<LocalID> { live.out(id) }
        func before(_ access: Access, _ after: Set<LocalID>) -> Set<LocalID> { Liveness.before(access, after) }

        // What may have been accessed, forwards.
        var touched = [Set<LocalID>?](repeating: nil, count: f.blocks.count)
        touched[0] = Set(f.parameters.map(\.local))
        var work: [BlockID] = [0]
        while let id = work.popLast() {
            let made = accesses[id].reduce(into: touched[id]!) { $0.formUnion($1.all) }
            for next in f.blocks[id].terminator.successors {
                let merged = touched[next]?.union(made) ?? made
                if merged != touched[next] {
                    touched[next] = merged
                    work.append(next)
                }
            }
        }

        // Class A.
        for (id, block) in f.blocks.enumerated() {
            var seen = touched[id] ?? []
            var after = [Set<LocalID>](repeating: [], count: block.statements.count)
            var live = liveOut(id)
            for index in block.statements.indices.reversed() {
                after[index] = live
                live = before(accesses[id][index], live)
            }
            for (index, (statement, _)) in block.statements.enumerated() {
                let access = accesses[id][index]
                if Self.suspends(statement, program) {
                    var across = after[index]
                    if let defined = access.defines { across.remove(defined) }
                    pinned.formUnion(across.subtracting(addressTaken))
                    // Its own arguments by address are held while it runs.
                    pinned.formUnion(addressTaken.intersection(seen.union(access.uses)))
                }
                seen.formUnion(access.all)
            }
        }

        // Where the storage of what is left begins and ends. A local that may be
        // read before it is written whole has no beginning to mark.
        let parameters = Set(f.parameters.map(\.local))
        let markable = Set(f.locals.indices).subtracting(pinned).subtracting(addressTaken)
            .subtracting(parameters).subtracting(liveIn.first ?? []).subtracting([0])
        var finals = [Set<LocalID>](repeating: [], count: f.blocks.count)
        for (id, block) in f.blocks.enumerated() {
            var live = liveOut(id)
            finals[id] = live
            for index in block.statements.indices.reversed() {
                let access = accesses[id][index]
                let after = live
                live = before(access, after)
                if let defined = access.defines, markable.contains(defined), !live.contains(defined) {
                    starts[id, default: [:]][index] = [defined]
                }
                let over = access.all.intersection(markable).subtracting(after)
                if !over.isEmpty { ends[id, default: [:]][index] = over.sorted() }
            }
        }
        for (id, block) in f.blocks.enumerated() {
            for next in block.terminator.successors {
                let over = finals[id].intersection(markable).subtracting(liveIn[next])
                if !over.isEmpty { endsOnEntry[next] = Set(endsOnEntry[next] ?? []).union(over).sorted() }
            }
        }
    }

    public static func locals(_ place: MIRPlace) -> [LocalID] {
        [place.localID] + place.path.compactMap {
            switch $0 {
            case .index(let l), .element(let l): return l
            default: return nil
            }
        }
    }

    static func suspends(_ statement: Statement, _ program: MIRProgram) -> Bool {
        guard case .call(let call, _) = statement else { return false }
        let callee = program.functions[call.callee]
        if let operation = callee.fiber { return operation == .pause }
        return callee.suspendLocal != nil
    }

    static func access(_ statement: Statement, keeps: (Rvalue) -> Bool) -> Access {
        var access = Access()
        func use(_ place: MIRPlace) { access.uses.formUnion(locals(place)) }
        for operand in statement.operands { if let place = operand.place { use(place) } }
        /// A write of `place`, which defines the local if it is all of it.
        func write(_ place: MIRPlace, whole: Bool) {
            if whole, case .local(let l) = place.base, place.path.isEmpty, !access.uses.contains(l) {
                access.defines = l
            } else {
                use(place)
            }
        }
        switch statement {
        case .assign(let place, let rvalue):
            rvalue.places.forEach(use)
            if case .makeFunction(_, _, let captured) = rvalue { captured.forEach(use) }
            write(place, whole: !keeps(rvalue))
        case .call(let call, let destination):
            if let value = call.value { use(value) }
            if let destination { write(destination, whole: true) }
        case .drop(let place), .dissolve(let place), .forget(let place):
            use(place)
        case .volatileStore(let place, _), .storeUnaligned(let place, _):
            use(place)
        case .atomic(let op):
            use(op.place)
            if let destination = op.destination { use(destination) }
        case .asm(let body):
            body.outputs.forEach(use)
        case .scopeEnd, .fence:
            break
        }
        return access
    }

    /// What has had its address taken anywhere in the function.
    static func addresses(_ f: MIRFunction, _ program: MIRProgram) -> Set<LocalID> {
        var found: Set<LocalID> = []
        for block in f.blocks {
            for (statement, _) in block.statements { noteAddresses(statement, f, program, into: &found) }
        }
        return found
    }

    private static func noteAddresses(
        _ statement: Statement, _ f: MIRFunction, _ program: MIRProgram, into addressTaken: inout Set<LocalID>
    ) {
        func take(_ place: MIRPlace) {
            if case .local(let l) = place.base { addressTaken.insert(l) }
        }
        switch statement {
        case .assign(_, let rvalue):
            switch rvalue {
            case .addressOf(let p), .makeView(let p, _), .makeDyn(let p, _): take(p)
            case .makeFunction(_, let environment, let captured):
                captured.forEach(take)
                switch environment {
                case .place(let p), .moved(let p): take(p)
                case .none, .pointer: break
                }
            default: break
            }
        case .call(let call, _):
            // What is passed by address may be held by a view that comes back.
            let callee = program.functions[call.callee]
            for (parameter, argument) in zip(callee.parameters, call.arguments) where parameter.byPointer {
                guard let place = argument.place, case .local(let l) = place.base else { continue }
                // An address local passes the address it holds, not its own.
                if case .address = f.locals[l].type, place.path.isEmpty { continue }
                addressTaken.insert(l)
            }
        default:
            break
        }
    }
}

/// Which locals may still be read, block by block.
struct Liveness {
    private let f: MIRFunction
    private let exits: [Set<LocalID>]
    private(set) var liveIn: [Set<LocalID>]

    static func before(_ access: FrameStorage.Access, _ after: Set<LocalID>) -> Set<LocalID> {
        var live = after
        if let defined = access.defines { live.remove(defined) }
        return live.union(access.uses)
    }

    init(_ f: MIRFunction, _ accesses: [[FrameStorage.Access]]) {
        self.f = f
        exits = f.blocks.map { block -> Set<LocalID> in
            var used = Set(block.terminator.operands.compactMap(\.place).flatMap(FrameStorage.locals))
            if case .returnNormally = block.terminator { used.insert(0) }
            return used
        }
        liveIn = Array(repeating: [], count: f.blocks.count)
        var changed = true
        while changed {
            changed = false
            for id in f.blocks.indices.reversed() {
                let made = accesses[id].reversed().reduce(out(id)) { Self.before($1, $0) }
                if made != liveIn[id] {
                    liveIn[id] = made
                    changed = true
                }
            }
        }
    }

    func out(_ id: BlockID) -> Set<LocalID> {
        f.blocks[id].terminator.successors.reduce(into: exits[id]) { $0.formUnion(liveIn[$1]) }
    }
}
