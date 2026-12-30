// A temporary that only goes into a value may be given the storage it goes to,
// so that what makes it writes there and nothing is copied
// (docs/14-large-values.md, stage 2). MIR is unchanged: this only says where a
// local lives.

import VestraMIR
import VestraSema

/// Where a temporary lives: so far into another local.
struct InPlace {
    let parent: LocalID
    let offset: Int
}

extension CodeGenerator {
    /// The temporaries of `f` that are built where they go. Each is written once
    /// and read once, by an assignment to a local that nothing names between the
    /// two, so no one can tell where it was in the meantime.
    func inPlaceTemporaries(_ f: MIRFunction) -> [LocalID: InPlace] {
        // A suspending function places its own slots (§12.7).
        guard f.suspendLocal == nil else { return [:] }

        var mentions = [Int](repeating: 0, count: f.locals.count)
        var wholeWrites = [Int](repeating: 0, count: f.locals.count)
        var definitions: [LocalID: (block: Int, index: Int)] = [:]
        var named: [[Set<LocalID>]] = []
        for (b, block) in f.blocks.enumerated() {
            var here: [Set<LocalID>] = []
            for (i, (statement, _)) in block.statements.enumerated() {
                let places = places(of: statement)
                for place in places { mentions[place.localID] += 1 }
                here.append(Set(places.flatMap { FrameStorage.locals($0) }))
                let written: MIRPlace?
                switch statement {
                case .assign(let p, _): written = p
                case .call(_, let p): written = p
                default: written = nil
                }
                if let written, written.isLocal {
                    wholeWrites[written.localID] += 1
                    definitions[written.localID] = (b, i)
                }
            }
            for place in block.terminator.operands.compactMap(\.place) { mentions[place.localID] += 1 }
            named.append(here)
        }

        var predecessors = [[Int]](repeating: [], count: f.blocks.count)
        for (b, block) in f.blocks.enumerated() {
            for next in block.terminator.successors { predecessors[next].append(b) }
        }

        /// Whether `holds` is so of any statements on a way from `from` to `to`.
        func isBetween(
            _ from: (block: Int, index: Int), _ to: (block: Int, index: Int), _ holds: (Int, Range<Int>) -> Bool
        ) -> Bool {
            if from.block == to.block && from.index < to.index { return holds(from.block, (from.index + 1)..<to.index) }
            func reached(_ start: [Int], _ next: (Int) -> [Int]) -> Set<Int> {
                var found: Set<Int> = [], work = start
                while let one = work.popLast() {
                    if found.insert(one).inserted { work += next(one) }
                }
                return found
            }
            // What is reached from the one and reaches the other.
            let between = reached(f.blocks[from.block].terminator.successors) {
                $0 == from.block ? [] : f.blocks[$0].terminator.successors
            }.intersection(reached(predecessors[to.block]) { $0 == from.block ? [] : predecessors[$0] })
            return holds(from.block, (from.index + 1)..<named[from.block].count)
                || holds(to.block, 0..<to.index)
                || between.contains { $0 != from.block && holds($0, 0..<named[$0].count) }
        }

        var found: [LocalID: InPlace] = [:]
        var uses: [LocalID: (block: Int, index: Int)] = [:]
        for (b, block) in f.blocks.enumerated() {
            for (i, (statement, _)) in block.statements.enumerated() {
                guard case .assign(let target, let rvalue) = statement, target.isLocal,
                      case .value(let whole) = f.locals[target.localID].type,
                      // Local 0 is written once on each way out.
                      target.localID == 0 || wholeWrites[target.localID] == 1 else { continue }
                for (part, offset, type) in parts(of: rvalue, in: whole) {
                    guard let source = part.place, source.isLocal, source.localID != target.localID else { continue }
                    let t = source.localID
                    guard f.locals[t].kind == .temporary, case .value(let held) = f.locals[t].type, held == type,
                          // Two words or less are not worth the trouble.
                          properties.size(held) > 2 * pointerBytes,
                          !properties.needsDrop(held), !properties.isLinear(held),
                          // Written once, read here, and named nowhere else.
                          mentions[t] == 2, wholeWrites[t] == 1, let made = definitions[t],
                          offset % alignment(held) == 0, alignment(whole) >= alignment(held) else { continue }
                    found[t] = InPlace(parent: target.localID, offset: offset)
                    uses[t] = (b, i)
                }
            }
        }

        // What `t` goes into may go further. None of those is named while `t`
        // is already there, by what makes it included.
        var spots: [LocalID: (root: LocalID, bytes: Range<Int>)] = [:]
        var chains: [LocalID: Set<LocalID>] = [:]
        search: for t in found.keys {
            var one = t, offset = 0, chain: Set<LocalID> = []
            while let next = found[one] {
                offset += next.offset
                one = next.parent
                guard one != t, chain.insert(one).inserted else { continue search }
            }
            guard case .value(let type) = f.locals[t].type else { continue }
            spots[t] = (one, offset..<(offset + properties.size(type)))
            chains[t] = chain
        }
        return found.filter { t, _ in
            guard let spot = spots[t], let chain = chains[t] else { return false }
            let made = definitions[t]!, used = uses[t]!
            // Local 0 is written on more than one way out, and one may start
            // while another is half built: `return` inside a part. What makes
            // the second writes the same bytes without naming local 0.
            let others = spots.compactMap { u, other in
                u != t && other.root == spot.root && other.bytes.overlaps(spot.bytes) ? definitions[u] : nil
            }
            return named[made.block][made.index].isDisjoint(with: chain)
                && !isBetween(made, used) { block, range in
                    range.contains { !named[block][$0].isDisjoint(with: chain) }
                        || others.contains { $0.block == block && range.contains($0.index) }
                }
        }
    }

    /// The operands of `rvalue` that are stored whole, where, and as what.
    private func parts(of rvalue: Rvalue, in whole: TypeID) -> [(Operand, Int, TypeID)] {
        switch rvalue {
        case .use(let operand):
            return [(operand, 0, whole)]
        case .repeatElement(let operand, let count):
            guard count > 0, let (element, _) = properties.array(whole) else { return [] }
            return [(operand, 0, element)]
        case .aggregate(_, let index, let operands):
            if case .nominal(let symbol, _) = types[whole], case .struct(let s) = symbols[symbol], s.isUnion { return [] }
            if let index {
                guard properties.layout.enumShape(of: whole) != nil, let cases = properties.cases(of: whole) else { return [] }
                return operands.enumerated().map { i, operand in
                    (operand, offset(of: .payload(case: index, field: i), in: whole), cases[index][i])
                }
            }
            if let (element, _) = properties.array(whole) {
                return operands.enumerated().map { ($1, $0 * properties.stride(element), element) }
            }
            let isTuple: Bool
            if case .tuple = types[whole] { isTuple = true } else { isTuple = false }
            let fields = properties.fields(of: whole)
            return operands.enumerated().compactMap { i, operand in
                if !isTuple && bitField(i, of: whole) != nil { return nil }
                return (operand, offset(of: isTuple ? .tupleElement(i) : .field(i), in: whole), fields[i])
            }
        default:
            return []
        }
    }

    /// Every place a statement names.
    private func places(of statement: Statement) -> [MIRPlace] {
        var found = statement.operands.compactMap(\.place)
        switch statement {
        case .assign(let p, let r):
            found.append(p)
            // What `operands` gave is already there.
            found += r.places.dropFirst(r.operands.compactMap(\.place).count)
            if case .makeFunction(_, let environment, let captured) = r {
                if case .moved(let q) = environment { found.append(q) }
                found += captured
            }
        case .call(let call, let destination):
            found += [destination, call.value, call.consumed].compactMap { $0 }
        case .drop(let p), .dissolve(let p), .forget(let p), .volatileStore(let p, _), .storeUnaligned(let p, _):
            found.append(p)
        case .atomic(let a):
            found += [a.place, a.destination].compactMap { $0 }
        case .asm(let a):
            found += a.outputs
        case .scopeEnd, .fence:
            break
        }
        return found
    }
}
