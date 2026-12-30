import VestraCore
import VestraSema

// Initialization over move paths (§5.7), shared by the verifier and drop
// elaboration.

/// A local, or what an address local points to, and a path into it.
struct PathKey: Hashable {
    var local: LocalID
    var deref: Bool
    var path: [Projection]

    init(_ place: MIRPlace) {
        local = place.localID
        if case .pointee = place.base { deref = true } else { deref = false }
        path = place.path
    }
    init(local: LocalID, deref: Bool, path: [Projection]) {
        self.local = local
        self.deref = deref
        self.path = path
    }
    var place: MIRPlace { MIRPlace(deref ? .pointee(local) : .local(local), path) }
}

struct MoveNode {
    let key: PathKey
    let type: TypeID
    var children: [Int] = []
    /// The leaves below, or itself.
    var leaves: [Int] = []
    var parent: Int? = nil
}

/// What may be true of a leaf at a point.
struct InitState: OptionSet, Hashable {
    var rawValue: UInt8
    static let maybeInit = InitState(rawValue: 1)
    static let maybeUninit = InitState(rawValue: 2)
}

struct MoveTree {
    var nodes: [MoveNode] = []
    var index: [PathKey: Int] = [:]
    var leafCount = 0
    /// The number of each leaf node among the leaves.
    var leafNumber: [Int: Int] = [:]

    /// Splits wherever a part is moved out, so that what is left is known.
    init(function: MIRFunction, properties: TypeProperties) {
        var split: Set<PathKey> = []
        var roots: [PathKey] = []
        for (id, local) in function.locals.enumerated() {
            if case .value = local.type { roots.append(PathKey(local: id, deref: false, path: [])) }
        }
        var pointees: Set<LocalID> = []
        func moved(_ place: MIRPlace) {
            var key = PathKey(place)
            if key.deref { pointees.insert(key.local) }
            while !key.path.isEmpty {
                key.path.removeLast()
                split.insert(key)
            }
        }
        for block in function.blocks {
            for (statement, _) in block.statements {
                for operand in statement.operands { if case .move(let p) = operand { moved(p) } }
                switch statement {
                case .dissolve(let p): moved(p)
                // A part ended by itself is tracked by itself.
                case .drop(let p), .forget(let p): moved(p)
                default: break
                }
            }
            if case .switchInt(.move(let p), _, _) = block.terminator { moved(p) }
        }
        roots += pointees.sorted().map { PathKey(local: $0, deref: true, path: []) }
        for root in roots {
            add(root, type: function.locals[root.local].type.type, parent: nil, split: split, properties: properties)
        }
    }

    @discardableResult
    private mutating func add(_ key: PathKey, type: TypeID, parent: Int?, split: Set<PathKey>, properties: TypeProperties) -> Int {
        let id = nodes.count
        nodes.append(MoveNode(key: key, type: type, parent: parent))
        index[key] = id
        // An enum is not split: its parts are moved only when it has ended.
        var parts: [(Projection, TypeID)] = []
        if split.contains(key) && properties.cases(of: type) == nil {
            let isTuple: Bool
            if case .tuple = properties.types[type] { isTuple = true } else { isTuple = false }
            parts = properties.fields(of: type).enumerated().map { (isTuple ? .tupleElement($0.offset) : .field($0.offset), $0.element) }
        }
        if parts.isEmpty {
            leafNumber[id] = leafCount
            nodes[id].leaves = [leafCount]
            leafCount += 1
        } else {
            for (projection, partType) in parts {
                let child = add(PathKey(local: key.local, deref: key.deref, path: key.path + [projection]),
                                type: partType, parent: id, split: split, properties: properties)
                nodes[id].children.append(child)
                nodes[id].leaves += nodes[child].leaves
            }
        }
        return id
    }

    /// The node for `place`, and whether the place is exactly it rather than a part of it.
    func find(_ place: MIRPlace) -> (node: Int, exact: Bool)? {
        var key = PathKey(place)
        var exact = true
        while true {
            if let id = index[key] { return (id, exact) }
            if key.path.isEmpty { return nil }
            key.path.removeLast()
            exact = false
        }
    }
}

extension Statement {
    public var operands: [Operand] {
        switch self {
        case .assign(_, let rvalue): return rvalue.operands
        case .call(let call, _):
            return (call.code.map { [$0] } ?? []) + call.arguments + (call.consumed.map { [.move($0)] } ?? [])
        case .drop, .dissolve, .forget, .scopeEnd: return []
        case .volatileStore(_, let value), .storeUnaligned(_, let value): return [value]
        case .atomic(let a): return [a.expected, a.value].compactMap { $0 }
        case .fence: return []
        case .asm(let a): return a.inputs.compactMap { if case .value(let v) = $0 { return v }; return nil }
        }
    }
}

extension Rvalue {
    public var operands: [Operand] {
        switch self {
        case .use(let a), .unary(_, let a), .fits(let a, _), .convert(let a, _, _): return [a]
        case .binary(_, let a, let b, _), .overflows(_, let a, let b): return [a, b]
        case .aggregate(_, _, let parts), .lanes(_, let parts): return parts
        case .repeatElement(let a, _), .reinterpret(let a, _), .makeView(_, let a): return [a]
        case .addressOf, .volatileLoad, .loadUnaligned, .discriminant, .spanData, .length, .staticAddress, .functionAddress,
             .makeDyn, .textOrder, .validUTF8:
            return []
        case .makeFunction(_, let environment, _):
            switch environment {
            case .none, .place: return []
            case .moved(let place): return [.move(place)]
            case .pointer(let operand): return [operand]
            }
        case .tableSlot(let table, _): return [table]
        }
    }
}

extension Terminator {
    public var operands: [Operand] {
        switch self {
        case .branch(let a, _, _), .switchInt(let a, _, _), .check(let a, _, _, _): return [a]
        default: return []
        }
    }
}

/// The forward dataflow: the state of every leaf at the entry of each block.
struct InitFlow {
    let tree: MoveTree
    var entry: [[InitState]?]

    init(function: MIRFunction, tree: MoveTree) {
        self.tree = tree
        var initial = [InitState](repeating: .maybeUninit, count: tree.leafCount)
        var started: Set<LocalID> = []
        for parameter in function.parameters { started.insert(parameter.local) }
        for node in tree.nodes where node.parent == nil && (node.key.deref || started.contains(node.key.local)) {
            for leaf in node.leaves { initial[leaf] = .maybeInit }
        }
        entry = [[InitState]?](repeating: nil, count: function.blocks.count)
        guard !function.blocks.isEmpty else { return }
        entry[0] = initial
        var work: [BlockID] = [0]
        while let id = work.popLast() {
            var state = entry[id]!
            let block = function.blocks[id]
            for (statement, _) in block.statements { apply(statement, to: &state) }
            apply(block.terminator, to: &state)
            for next in block.terminator.successors {
                var merged = entry[next] ?? state
                for i in merged.indices { merged[i].formUnion(state[i]) }
                if entry[next] != merged {
                    entry[next] = merged
                    work.append(next)
                }
            }
        }
    }

    /// A move, drop or end of `place`. A part of a leaf changes nothing.
    func uninitialize(_ place: MIRPlace, in state: inout [InitState]) {
        guard let (node, exact) = tree.find(place), exact else { return }
        for leaf in tree.nodes[node].leaves { state[leaf] = .maybeUninit }
    }

    func initialize(_ place: MIRPlace, in state: inout [InitState]) {
        guard let (node, exact) = tree.find(place), exact else { return }
        for leaf in tree.nodes[node].leaves { state[leaf] = .maybeInit }
    }

    func apply(_ statement: Statement, to state: inout [InitState]) {
        for operand in statement.operands { if case .move(let p) = operand { uninitialize(p, in: &state) } }
        switch statement {
        case .assign(let p, _): initialize(p, in: &state)
        case .call(_, let p?): initialize(p, in: &state)
        case .drop(let p), .dissolve(let p), .forget(let p): uninitialize(p, in: &state)
        case .atomic(let a): if let p = a.destination { initialize(p, in: &state) }
        case .asm(let a): for p in a.outputs { initialize(p, in: &state) }
        case .call, .scopeEnd, .volatileStore, .storeUnaligned, .fence: break
        }
    }

    func apply(_ terminator: Terminator, to state: inout [InitState]) {
        for operand in terminator.operands { if case .move(let p) = operand { uninitialize(p, in: &state) } }
    }

    /// What may be true of the whole of a node.
    func state(of node: Int, in state: [InitState]) -> InitState {
        tree.nodes[node].leaves.reduce(into: InitState()) { $0.formUnion(state[$1]) }
    }
}
