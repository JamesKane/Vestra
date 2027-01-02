import VestraCore
import VestraSema

// The rules of docs/09-backend.md §9.9, read before drop elaboration. A failure
// is a bug in the compiler.

public struct MIRViolation: CustomStringConvertible, Sendable {
    public let rule: Int
    public let function: String
    public let message: String
    public var description: String { "MIR rule \(rule) in `\(function)`: \(message)" }
}

public struct MIRVerifier {
    private let properties: TypeProperties

    public init(properties: TypeProperties) { self.properties = properties }

    public func verify(_ program: MIRProgram) -> [MIRViolation] {
        program.functions.flatMap { verify($0, in: program) }
    }

    public func verify(_ f: MIRFunction, in program: MIRProgram) -> [MIRViolation] {
        var found: [MIRViolation] = []
        func fail(_ rule: Int, _ message: String) { found.append(MIRViolation(rule: rule, function: f.symbolName, message: message)) }
        guard !f.blocks.isEmpty else { return [] }
        let types = properties.types

        // 1. Every type is concrete.
        for (i, local) in f.locals.enumerated() where !isConcrete(local.type.type) {
            fail(1, "_\(i) has the type `\(types.format(local.type.type, symbols: properties.symbols))`")
        }

        // 3. Every target exists.
        for (i, block) in f.blocks.enumerated() {
            for next in block.terminator.successors where !f.blocks.indices.contains(next) {
                fail(3, "bb\(i) goes to bb\(next)")
            }
        }
        if !found.isEmpty { return found }

        // 10. Nothing that owns anything is moved out of a `static`. The checker
        // answers for this; here its answer is checked again.
        var statics: Set<LocalID> = []
        var grew = true
        while grew {
            grew = false
            for block in f.blocks {
                for (statement, _) in block.statements {
                    guard case .assign(let p, let r) = statement, case .local(let l) = p.base, p.path.isEmpty,
                          !statics.contains(l) else { continue }
                    switch r {
                    // The image of a constant is no `static`: its user has a copy of it.
                    case .staticAddress(let id): if program.statics[id].symbolName.hasPrefix("_Vconst.") { continue }
                    case .addressOf(let q):
                        guard case .pointee(let x) = q.base, statics.contains(x) else { continue }
                    default: continue
                    }
                    statics.insert(l)
                    grew = true
                }
            }
        }
        for block in f.blocks {
            let operands = block.statements.flatMap { $0.0.operands } + block.terminator.operands
            for operand in operands {
                guard case .move(let q) = operand, case .pointee(let l) = q.base, statics.contains(l), isValid(q, f) else { continue }
                let type = properties.type(of: q, in: f)
                if properties.needsDrop(type) || properties.isLinear(type) { fail(10, "a move out of a `static`, through _\(l)") }
            }
        }

        // 2. Places and calls are well formed.
        for block in f.blocks {
            var places: [MIRPlace] = []
            for (statement, _) in block.statements {
                places += statement.operands.compactMap(\.place)
                switch statement {
                case .assign(let p, let r):
                    places.append(p)
                    if case .addressOf(let q) = r { places.append(q) }
                    switch r {
                    case .volatileLoad(let q), .loadUnaligned(let q), .discriminant(let q), .spanData(let q), .length(let q), .makeView(let q, _),
                         .makeDyn(let q, _), .makeFunction(_, .place(let q), _), .makeFunction(_, .moved(let q), _),
                         .validUTF8(let q):
                        places.append(q)
                    case .textOrder(let a, let b):
                        places += [a, b]
                    default: break
                    }
                    if case .use(let value) = r, isValid(p, f), let source = value.place, isValid(source, f),
                       properties.type(of: p, in: f) != properties.type(of: source, in: f) {
                        fail(2, "an assignment between two types")
                    }
                    // A function value that was not converted would be called in
                    // another way than it is made.
                    if case .aggregate(let type, let number, let parts) = r {
                        let held = number.flatMap { properties.cases(of: type)?[$0] } ?? properties.fields(of: type)
                        for (part, wanted) in zip(parts, held) where held.count == parts.count {
                            guard let source = part.place, isValid(source, f) else { continue }
                            let given = properties.type(of: source, in: f)
                            if given != wanted, properties.isFunctionValue(given) || properties.isFunctionValue(wanted) {
                                fail(2, "a part of another function type")
                            }
                        }
                    }
                case .call(let call, let destination):
                    if let destination { places.append(destination) }
                    if !program.functions.indices.contains(call.callee) {
                        fail(2, "a call of no function")
                    } else if program.functions[call.callee].parameters.count > call.arguments.count {
                        fail(2, "a call with too few arguments")
                    }
                case .drop(let p), .dissolve(let p), .forget(let p):
                    places.append(p)
                case .volatileStore(let p, _), .storeUnaligned(let p, _):
                    places.append(p)
                case .atomic(let a):
                    places.append(a.place)
                    if let p = a.destination { places.append(p) }
                case .asm(let a):
                    places += a.outputs
                case .scopeEnd, .fence:
                    break
                }
            }
            places += block.terminator.operands.compactMap(\.place)
            for place in places where !isValid(place, f) { fail(2, "no such place _\(place.localID)") }
        }
        if !found.isEmpty { return found }

        // 8. A `@nopanic` instance.
        if f.isNoPanic {
            for block in f.blocks {
                if case .check(_, _, let kind, _) = block.terminator { fail(8, "a check for \(kind)") }
                if case .panic = block.terminator { fail(8, "a panic") }
                for (statement, _) in block.statements {
                    if case .call(let call, _) = statement, !program.functions[call.callee].isNoPanic {
                        fail(8, "a call of `\(program.functions[call.callee].symbolName)`")
                    }
                    if case .drop(let p) = statement,
                       let glue = program.dropGlue[properties.type(of: p, in: f)], !program.functions[glue].isNoPanic {
                        fail(8, "a drop that may panic")
                    }
                }
            }
        }

        // 9. What suspends is called only where the function itself does, and
        // such a function has no `asm` (docs/10-fibers.md §8).
        if let record = f.suspendLocal, !f.parameters.contains(where: { $0.local == record }) { fail(9, "a `Suspend` word that is no parameter") }
        for block in f.blocks {
            for (statement, _) in block.statements {
                if case .asm = statement, f.suspendLocal != nil { fail(9, "`asm` in a suspending function") }
                guard case .call(let call, _) = statement, f.suspendLocal == nil else { continue }
                let callee = program.functions[call.callee]
                if callee.fiber == .pause || callee.fiber == .stackAddress
                    || (callee.fiber == nil && callee.suspendLocal != nil) {
                    fail(9, "a suspending call of `\(callee.symbolName)` from a function that does not suspend")
                }
            }
        }

        // 7. `drop` is never of a `linear` value.
        for block in f.blocks {
            for (statement, _) in block.statements {
                if case .drop(let p) = statement, properties.isLinear(properties.type(of: p, in: f)) {
                    fail(7, "a drop of a `linear` value")
                }
                if case .forget(let p) = statement, !properties.isLinear(properties.type(of: p, in: f)) {
                    fail(7, "a `forget` of a value that is not `linear`")
                }
            }
        }

        // Parts that need dropping are moved out right after `dissolve`.
        for block in f.blocks {
            for (i, (statement, _)) in block.statements.enumerated() {
                guard case .dissolve(let p) = statement else { continue }
                let type = properties.type(of: p, in: f)
                guard properties.cases(of: type) == nil else { continue }
                let after = block.statements[(i + 1)...].flatMap { s -> [MIRPlace] in
                    if case .dissolve(let q) = s.0 { return [q] }
                    return s.0.operands.compactMap { if case .move(let q) = $0 { return q }; return nil }
                }
                for (field, fieldType) in properties.fields(of: type).enumerated() where properties.needsDrop(fieldType) {
                    if !after.contains(p.appending(.field(field))) { fail(6, "field \(field) is left in a dissolved value") }
                }
            }
        }

        // 10. Nothing is read once its storage has ended.
        for local in readAfterEnd(f) { fail(10, "_\(local) is read after its storage has ended") }

        // 4, 5, 6: initialization.
        let tree = MoveTree(function: f, properties: properties)
        let flow = InitFlow(function: f, tree: tree)
        let roots = addressRoots(f)
        var dead: Set<PathKey> = []
        for block in f.blocks {
            for (statement, _) in block.statements { if case .dissolve(let p) = statement { dead.insert(PathKey(p)) } }
        }
        func underDissolved(_ place: MIRPlace) -> Bool {
            var key = PathKey(place)
            while !key.path.isEmpty {
                key.path.removeLast()
                if dead.contains(key) { return true }
            }
            return false
        }
        for (id, block) in f.blocks.enumerated() {
            guard var state = flow.entry[id] else { continue }
            func read(_ place: MIRPlace) {
                guard let (node, _) = tree.find(place), !underDissolved(place) else { return }
                if flow.state(of: node, in: state).contains(.maybeUninit) {
                    fail(4, "_\(place.localID) is used where it may hold no value (bb\(id))")
                }
            }
            func written(_ place: MIRPlace) {
                guard let (node, exact) = tree.find(place), exact else { return }
                if flow.state(of: node, in: state).contains(.maybeInit), properties.needsDrop(tree.nodes[node].type) {
                    fail(5, "_\(place.localID) is assigned over a value that is not dropped (bb\(id))")
                }
            }
            for (statement, _) in block.statements {
                var moving = state
                for operand in statement.operands {
                    guard let place = operand.place else { continue }
                    read(place)
                    if case .move = operand { flow.uninitialize(place, in: &state) }
                }
                moving = state
                switch statement {
                case .assign(let p, let r):
                    if case .addressOf(let q) = r, q.path.isEmpty == false { read(q) }
                    switch r {
                    case .discriminant(let q), .spanData(let q), .length(let q), .makeView(let q, _), .makeDyn(let q, _),
                         .makeFunction(_, .place(let q), _), .validUTF8(let q): read(q)
                    case .textOrder(let a, let b): read(a); read(b)
                    default: break
                    }
                    written(p)
                case .call(let call, let p?):
                    written(p)
                    // 11. A callee may build its result where it goes, so
                    // nothing it is given may reach there (§9.7).
                    let given = statement.operands.compactMap(\.place) + [call.value, call.consumed].compactMap { $0 }
                    for place in given where place.localID == p.localID || roots[place.localID]?.contains(p.localID) == true {
                        fail(11, "_\(p.localID) is the destination of a call that can reach it (bb\(id))")
                        break
                    }
                case .dissolve(let p):
                    read(p)
                case .scopeEnd(let locals):
                    for local in locals { leak(local) }
                case .atomic(let a):
                    if let p = a.destination { written(p) }
                case .asm(let a):
                    a.outputs.forEach(written)
                case .call, .drop, .forget, .volatileStore, .storeUnaligned, .fence:
                    break
                }
                state = moving
                flow.apply(statement, to: &state)
            }
            func leak(_ local: LocalID) {
                guard case .value = f.locals[local].type,
                      let (node, _) = tree.find(.local(local)) else { return }
                var pending = [node]
                while let next = pending.popLast() {
                    let n = tree.nodes[next]
                    // An Optional that is `nil` may be left (§5.6), and which it
                    // is, is not seen here; the checker answers for that.
                    if case .optional = properties.types[n.type] { continue }
                    guard flow.state(of: next, in: state).contains(.maybeInit),
                          properties.needsDrop(n.type) || properties.isLinear(n.type) else { continue }
                    if n.children.isEmpty || properties.hasDeinit(n.type) {
                        fail(6, "_\(local) is left holding a value (bb\(id))")
                        return
                    }
                    pending += n.children
                }
            }
            for operand in block.terminator.operands { if let p = operand.place { read(p) } }
            if case .returnNormally = block.terminator {
                for (node, n) in tree.nodes.enumerated() where n.parent == nil {
                    if n.key.local == 0 && !n.key.deref && properties.size(n.type) > 0 && flow.state(of: node, in: state).contains(.maybeUninit) {
                        fail(6, "the result is not written (bb\(id))")
                    }
                }
                for (local, info) in f.locals.enumerated() where local != 0 && info.kind != .flag { leak(local) }
            }
        }
        return found
    }

    /// The locals that may be read after `scopeEnd` and before a whole write.
    private func readAfterEnd(_ f: MIRFunction) -> [LocalID] {
        var bad: Set<LocalID> = []
        // A drop of what is certainly not there is taken out later, and reads
        // nothing: an exit may leave before a temporary is written.
        let tree = MoveTree(function: f, properties: properties)
        let flow = InitFlow(function: f, tree: tree)
        var entry = [Set<LocalID>?](repeating: nil, count: f.blocks.count)
        entry[0] = []
        var work: [BlockID] = [0]
        while let id = work.popLast() {
            var ended = entry[id]!
            var state = flow.entry[id] ?? []
            func dropped(_ place: MIRPlace) {
                if !state.isEmpty, let (node, _) = tree.find(place), !flow.state(of: node, in: state).contains(.maybeInit) { return }
                read([place])
            }
            func read(_ places: [MIRPlace]) {
                for place in places { bad.formUnion(ended.intersection(FrameStorage.locals(place))) }
            }
            /// A write of all of a local's own storage gives it back.
            func write(_ place: MIRPlace) {
                if place.isLocal { ended.remove(place.localID) } else { read([place]) }
            }
            for (statement, _) in f.blocks[id].statements {
                read(statement.operands.compactMap(\.place))
                switch statement {
                case .assign(let p, let r): read(r.places); write(p)
                case .call(let call, let destination):
                    read([call.value].compactMap { $0 })
                    if let destination { write(destination) }
                case .drop(let p), .dissolve(let p), .forget(let p): dropped(p)
                case .volatileStore(let p, _), .storeUnaligned(let p, _): write(p)
                case .atomic(let a):
                    read([a.place])
                    if let p = a.destination { write(p) }
                case .asm(let a): a.outputs.forEach(write)
                case .scopeEnd(let locals): ended.formUnion(locals)
                case .fence: break
                }
                if !state.isEmpty { flow.apply(statement, to: &state) }
            }
            read(f.blocks[id].terminator.operands.compactMap(\.place))
            for next in f.blocks[id].terminator.successors {
                let merged = entry[next]?.union(ended) ?? ended
                if merged != entry[next] {
                    entry[next] = merged
                    work.append(next)
                }
            }
        }
        return bad.sorted()
    }

    /// Whether what is written to a place may be or hold an address. A number
    /// or a `Bool`, and what is made of them, may not.
    private func mayHoldAddress(_ place: MIRPlace, _ f: MIRFunction) -> Bool {
        func holds(_ type: TypeID) -> Bool {
            switch properties.types[type] {
            case .primitive: return false
            case .optional(let inner), .array(let inner, _): return holds(inner)
            case .tuple(let elements): return elements.contains(where: holds)
            case .nominal:
                if let cases = properties.cases(of: type) { return cases.contains { $0.contains(where: holds) } }
                let fields = properties.fields(of: type)
                return fields.isEmpty || fields.contains(where: holds)
            default: return true
            }
        }
        // A local with an address type is an address whatever it points at.
        if place.isLocal, case .address = f.locals[place.localID].type { return true }
        return holds(properties.type(of: place, in: f))
    }

    /// The locals whose storage each local may hold the address of. A view, a
    /// closure's environment and whatever is made of them hold it too.
    private func addressRoots(_ f: MIRFunction) -> [LocalID: Set<LocalID>] {
        var roots: [LocalID: Set<LocalID>] = [:]
        var changed = true
        func add(_ found: Set<LocalID>, to local: LocalID) {
            if !found.isSubset(of: roots[local] ?? []) {
                roots[local, default: []].formUnion(found)
                changed = true
            }
        }
        /// What the value at a place holds. Read through a pointer, it is what
        /// is held where that points, and not the pointer's own.
        func held(_ place: MIRPlace) -> Set<LocalID> {
            let own = roots[place.localID] ?? []
            guard case .pointee = place.base else { return own }
            return own.reduce(into: []) { found, local in found.formUnion(roots[local] ?? []) }
        }
        func held(_ places: [MIRPlace]) -> Set<LocalID> {
            places.reduce(into: []) { found, place in found.formUnion(held(place)) }
        }
        /// What the address of a place reaches: the place, and what it holds.
        func reached(_ place: MIRPlace) -> Set<LocalID> {
            var found = held(place)
            if case .pointee = place.base { found.formUnion(roots[place.localID] ?? []) }
            else { found.insert(place.localID) }
            return found
        }
        while changed {
            changed = false
            for block in f.blocks {
                for (statement, _) in block.statements {
                    switch statement {
                    case .assign(let p, let r):
                        var found: Set<LocalID>
                        switch r {
                        case .addressOf(let q), .makeView(let q, _), .makeDyn(let q, _), .makeFunction(_, .place(let q), _):
                            found = reached(q).union(held(statement.operands.compactMap(\.place)))
                        case .makeFunction(_, _, let captured):
                            found = held(statement.operands.compactMap(\.place))
                            captured.forEach { found.formUnion(reached($0)) }
                        default:
                            found = held(statement.operands.compactMap(\.place) + r.places)
                        }
                        if mayHoldAddress(p, f) { add(found, to: p.localID) }
                    case .call(let call, let destination):
                        guard let destination, mayHoldAddress(destination, f) else { continue }
                        add(held(statement.operands.compactMap(\.place) + [call.value].compactMap { $0 }), to: destination.localID)
                    default: break
                    }
                }
            }
        }
        return roots
    }

    func isConcrete(_ type: TypeID) -> Bool {
        switch properties.types[type] {
        case .error, .typeParam, .assocType, .someBound, .intLiteral, .floatLiteral, .metatype, .module: return false
        case .nominal(_, let args): return args.allSatisfy { if case .type(let t) = $0 { return isConcrete(t) }; return true }
        case .tuple(let elements): return elements.allSatisfy { isConcrete($0) }
        case .optional(let inner), .array(let inner, _): return isConcrete(inner)
        case .errorSet(let members): return members.allSatisfy { isConcrete($0) }
        // A row parameter is an entry whose capability is its type parameter.
        case .function(_, _, _, _, let params, let row, let thrown, let result):
            return params.allSatisfy { isConcrete($0.type) } && row.allSatisfy { isConcrete($0.cap) }
                && thrown.map(isConcrete) != false && isConcrete(result)
        case .closure:
            guard let info = properties.types.closureInfo(type) else { return true }
            return isConcrete(info.signature) && info.captures.allSatisfy { isConcrete($0.type) }
        default: return true
        }
    }

    private func isValid(_ place: MIRPlace, _ f: MIRFunction) -> Bool {
        guard f.locals.indices.contains(place.localID) else { return false }
        let local = f.locals[place.localID]
        if case .pointee = place.base, case .value = local.type { return false }
        var type = local.type.type
        for step in place.path {
            switch step {
            case .field(let i), .tupleElement(let i):
                guard i < properties.fields(of: type).count else { return false }
            case .payload(let c, let i):
                guard let cases = properties.cases(of: type), c < cases.count, i < cases[c].count else { return false }
            case .index(let l):
                guard properties.array(type) != nil, f.locals.indices.contains(l) else { return false }
            case .element(let l):
                guard case .pointee = place.base, f.locals.indices.contains(l) else { return false }
            case .word:
                switch properties.types[type] {
                case .dynBound, .function: break
                default: return false
                }
            }
            type = properties.type(of: step, in: type)
        }
        return true
    }
}
