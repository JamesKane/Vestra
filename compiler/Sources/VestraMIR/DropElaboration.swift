import VestraCore
import VestraSema

// Which drops happen is decided by what may be initialized where they stand
// (docs/09-backend.md §9.4): each `drop` goes, stays, is split into the drops of
// what is left, or is made under a flag.

public struct DropElaboration {
    private let properties: TypeProperties

    public init(properties: TypeProperties) { self.properties = properties }

    public func elaborate(_ function: MIRFunction) -> MIRFunction {
        guard !function.blocks.isEmpty else { return function }
        var f = function
        let tree = MoveTree(function: f, properties: properties)
        let flow = InitFlow(function: f, tree: tree)
        let boolType = properties.types.boolType

        // First which nodes need a flag, then the rewriting.
        enum Plan { case remove, keep(PathKey), flagged(PathKey, Int) }
        var flagged: Set<Int> = []
        func plan(_ place: MIRPlace, _ state: [InitState]) -> [Plan] {
            guard let (node, exact) = tree.find(place) else { return [.keep(PathKey(place))] }
            // A part of a whole is dropped as written: the checker has it initialized.
            if !exact {
                return flow.state(of: node, in: state).contains(.maybeInit) ? [.keep(PathKey(place))] : [.remove]
            }
            var out: [Plan] = []
            func visit(_ node: Int) {
                let n = tree.nodes[node]
                if !properties.needsDrop(n.type) { return }
                let now = flow.state(of: node, in: state)
                if !now.contains(.maybeInit) { return }
                if !now.contains(.maybeUninit) { out.append(.keep(n.key)); return }
                if n.children.isEmpty || properties.hasDeinit(n.type) {
                    flagged.insert(node)
                    out.append(.flagged(n.key, node))
                    return
                }
                for child in n.children.reversed() { visit(child) }
            }
            visit(node)
            return out.isEmpty ? [.remove] : out
        }

        var plans: [BlockID: [Int: [Plan]]] = [:]
        for (id, block) in f.blocks.enumerated() {
            guard var state = flow.entry[id] else { continue }
            for (i, (statement, _)) in block.statements.enumerated() {
                if case .drop(let p) = statement { plans[id, default: [:]][i] = plan(p, state) }
                flow.apply(statement, to: &state)
            }
        }

        var flags: [Int: LocalID] = [:]
        for node in flagged.sorted() {
            flags[node] = f.locals.count
            f.locals.append(MIRLocal(type: .value(boolType), kind: .flag, span: f.span))
        }
        func set(_ flag: LocalID, _ value: Bool, _ span: SourceSpan) -> (Statement, SourceSpan) {
            (.assign(.local(flag), .use(.constant(.bool(value)))), span)
        }
        /// The flags of what `place` covers.
        func changes(_ place: MIRPlace, _ value: Bool, _ span: SourceSpan) -> [(Statement, SourceSpan)] {
            guard let (node, exact) = tree.find(place), exact else { return [] }
            var out: [(Statement, SourceSpan)] = []
            var pending = [node]
            while let next = pending.popLast() {
                if let flag = flags[next] { out.append(set(flag, value, span)) }
                pending += tree.nodes[next].children
            }
            return out
        }

        let original = f.blocks
        for (id, block) in original.enumerated() {
            var current = id
            let terminator = block.terminator
            f.blocks[id].statements = []
            f.blocks[id].terminator = .unreachable
            for (i, (statement, span)) in block.statements.enumerated() {
                var before: [(Statement, SourceSpan)] = []
                for operand in statement.operands { if case .move(let p) = operand { before += changes(p, false, span) } }
                switch statement {
                case .scopeEnd:
                    f.blocks[current].statements.append((statement, span))
                case .dissolve(let p), .forget(let p):
                    f.blocks[current].statements += changes(p, false, span)
                case .drop(let p):
                    for step in plans[id]?[i] ?? [] {
                        switch step {
                        case .remove:
                            break
                        case .keep(let key):
                            f.blocks[current].statements.append((.drop(key.place), span))
                        case .flagged(let key, let node):
                            let dropping = f.blocks.count
                            f.blocks.append(MIRBlock(span: span))
                            let after = f.blocks.count
                            f.blocks.append(MIRBlock(span: span))
                            f.blocks[current].terminator = .branch(.copy(.local(flags[node]!)), then: dropping, else: after)
                            f.blocks[dropping].statements = [(.drop(key.place), span)]
                            f.blocks[dropping].terminator = .goto(after)
                            current = after
                        }
                    }
                    f.blocks[current].statements += changes(p, false, span)
                case .assign(let p, _):
                    f.blocks[current].statements += before
                    f.blocks[current].statements.append((statement, span))
                    f.blocks[current].statements += changes(p, true, span)
                case .atomic(let a):
                    f.blocks[current].statements += before
                    f.blocks[current].statements.append((statement, span))
                    if let p = a.destination { f.blocks[current].statements += changes(p, true, span) }
                case .asm(let a):
                    f.blocks[current].statements += before
                    f.blocks[current].statements.append((statement, span))
                    for p in a.outputs { f.blocks[current].statements += changes(p, true, span) }
                case .volatileStore, .storeUnaligned, .fence:
                    f.blocks[current].statements += before
                    f.blocks[current].statements.append((statement, span))
                case .call(_, let p):
                    f.blocks[current].statements += before
                    f.blocks[current].statements.append((statement, span))
                    if let p { f.blocks[current].statements += changes(p, true, span) }
                }
            }
            f.blocks[current].terminator = terminator
        }

        // At entry the flags say what the parameters hold.
        if !flags.isEmpty, let entry = flow.entry[0] {
            let initial = flags.sorted { $0.key < $1.key }.map { set($0.value, flow.state(of: $0.key, in: entry).contains(.maybeInit), f.span) }
            f.blocks[0].statements.insert(contentsOf: initial, at: 0)
        }
        return f
    }
}
