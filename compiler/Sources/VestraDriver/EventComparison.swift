import VestraCore
import VestraMIR
import VestraSema
import VestraVIL

// The event comparison of docs/09-backend.md §9.10: the two lowerings of a
// function move and destroy the same things in the same order on every path.

public struct EventDifference: CustomStringConvertible, Sendable {
    public let function: String
    public let message: String
    public var description: String { "`\(function)`: \(message)" }
}

public struct EventComparison {
    private let program: TypedProgram
    private let properties: TypeProperties

    public init(properties: TypeProperties) {
        self.properties = properties
        self.program = properties.program
    }

    /// `drop` of a temporary is known by the span of what made it, until the
    /// temporaries that only one side has are left out.
    fileprivate enum Event: Hashable {
        case move(String)
        case drop(String)
        case dropTemporary(SourceSpan)
    }

    private static let limit = 4096

    private struct TooManyPaths: Error {}

    /// Compares every instance that has a written body, and its VIL.
    public func compare(
        mir: MIRProgram, origins: [InstanceID: MIRLowering.Origin], arguments: [InstanceID: [SymbolID: TypeArg]],
        vil: [VILFunction]
    ) -> [EventDifference] {
        var bodies: [MIRLowering.Origin: VILFunction] = [:]
        for function in vil {
            guard let symbol = function.symbol else { continue }
            if case .func = program.symbols[symbol] {
                bodies[.function(symbol)] = function
            } else {
                bodies[.deinitBody(symbol)] = function
            }
        }
        var found: [EventDifference] = []
        for (id, origin) in origins.sorted(by: { $0.key < $1.key }) {
            let function = mir.functions[id]
            // A naked function is one block of assembly, with no events to compare.
            guard !function.blocks.isEmpty, !function.isNaked, let body = bodies[origin] else { continue }
            if let difference = compare(function, body, origin, arguments[id] ?? [:]) {
                found.append(EventDifference(function: function.symbolName, message: difference))
            }
        }
        return found
    }

    private func compare(
        _ mir: MIRFunction, _ vil: VILFunction, _ origin: MIRLowering.Origin, _ arguments: [SymbolID: TypeArg]
    ) -> String? {
        var mirSide = MIRSide(function: mir, properties: properties, names: parameterNames(origin))
        var vilSide = VILSide(function: vil, properties: properties, arguments: arguments)
        do {
            var fromMIR = try mirSide.sequences(limit: Self.limit)
            var fromVIL = try vilSide.sequences(limit: Self.limit)
            // Temporaries that one side alone has, and those a pattern takes apart.
            let shared = mirSide.temporaries.intersection(vilSide.temporaries).subtracting(mirSide.takenApart)
            func kept(_ sequence: [Event]) -> [Event] {
                sequence.filter { if case .dropTemporary(let span) = $0 { return shared.contains(span) }; return true }
            }
            fromMIR = Set(fromMIR.map(kept))
            fromVIL = Set(fromVIL.map(kept))
            if fromMIR == fromVIL { return nil }
            func list(_ sequences: Set<[Event]>) -> String {
                sequences.map { "[" + $0.map(describe).joined(separator: ", ") + "]" }.sorted().joined(separator: " ")
            }
            return "only in VIL: \(list(fromVIL.subtracting(fromMIR)))\n  only in MIR: \(list(fromMIR.subtracting(fromVIL)))"
        } catch {
            return "more than \(Self.limit) paths"
        }
    }

    private func describe(_ event: Event) -> String {
        switch event {
        case .move(let name): return "move \(name)"
        case .drop(let name): return "drop \(name)"
        case .dropTemporary(let span): return "drop temporary@\(span.start)..\(span.end)"
        }
    }

    private func parameterNames(_ origin: MIRLowering.Origin) -> [String] {
        guard case .function(let symbol) = origin, case .func(let f) = program.symbols[symbol] else { return ["self"] }
        return (f.ownerType != nil && !f.isStatic ? ["self"] : []) + f.params.map(\.name)
    }

    /// Every path from the entry, an edge back to an open block taken once.
    fileprivate static func walk<State>(
        _ state: State, successors: (Int, inout State) -> [Int]?, finish: (State) -> Void, limit: Int
    ) throws {
        var paths = 0
        var open: Set<Int> = []
        var back: Set<Int> = []
        func visit(_ block: Int, _ state: State) throws {
            var state = state
            let wasOpen = open.contains(block)
            open.insert(block)
            defer { if !wasOpen { open.remove(block) } }
            // `nil`: the path ends in a trap or a panic.
            guard let next = successors(block, &state) else { return }
            if next.isEmpty {
                paths += 1
                if paths > limit { throw TooManyPaths() }
                finish(state)
            }
            for target in next {
                if open.contains(target) {
                    if back.contains(target) { continue }
                    back.insert(target)
                    defer { back.remove(target) }
                    try visit(target, state)
                } else {
                    try visit(target, state)
                }
            }
        }
        try visit(0, state)
    }

    fileprivate static func relevant(_ type: TypeID, _ properties: TypeProperties) -> Bool {
        properties.needsDrop(type) || properties.isLinear(type)
    }
}

// MARK: - The executable IR, before drop elaboration

private struct MIRSide {
    typealias Event = EventComparison.Event
    struct Path: Hashable {
        let local: Int
        let path: [Projection]
    }
    struct State {
        var events: [Event] = []
        var live: Set<Int> = []
        var moved: Set<Path> = []
        /// A temporary moved to another keeps the name of what made it.
        var origin: [Int: SourceSpan] = [:]
        var constants: [Int: Bool] = [:]
        /// The name of the span whose data an address local holds.
        var viewed: [Int: String] = [:]
    }

    let function: MIRFunction
    let properties: TypeProperties
    let names: [String]
    var temporaries: Set<SourceSpan> = []
    var takenApart: Set<SourceSpan> = []

    init(function: MIRFunction, properties: TypeProperties, names: [String]) {
        self.function = function
        self.properties = properties
        self.names = names
        for local in function.locals where local.kind == .temporary && EventComparison.relevant(local.type.type, properties) {
            temporaries.insert(local.span)
        }
    }

    mutating func sequences(limit: Int) throws -> Set<[Event]> {
        var state = State()
        state.live = Set(function.parameters.map(\.local))
        var found: Set<[Event]> = []
        try EventComparison.walk(state, successors: { id, state in
            let block = function.blocks[id]
            for (position, (statement, _)) in block.statements.enumerated() {
                // `take` and `replace` move out of a place and fill it again
                // at once; VIL records neither as a move.
                if case .assign(_, .use(.move(let source))) = statement, position + 1 < block.statements.count,
                   case .assign(source, .aggregate) = block.statements[position + 1].0 {
                    state.moved.remove(Path(local: source.localID, path: source.path))
                    if case .assign(let place, _) = statement { initialize(place, &state) }
                    continue
                }
                apply(statement, &state)
            }
            switch block.terminator {
            case .goto(let next): return [next]
            case .branch(let condition, let then, let other):
                if case .copy(let place) = condition, place.path.isEmpty, let known = state.constants[place.localID] {
                    return [known ? then : other]
                }
                return [then, other]
            case .switchInt(let operand, let cases, let other):
                use(operand, &state)
                return cases.map(\.1) + [other]
            case .check(_, _, _, let next): return [next]
            case .returnNormally: return []
            case .panic, .unreachable: return nil
            }
        }, finish: { found.insert($0.events) }, limit: limit)
        return found
    }

    private func isTemporary(_ local: Int) -> Bool { function.locals[local].kind == .temporary }

    private func name(_ place: MIRPlace, _ state: State) -> String? {
        let local = function.locals[place.localID]
        var out: String
        switch local.kind {
        case .temporary where state.viewed[place.localID] != nil: out = state.viewed[place.localID]!
        case .binding(let name): out = name
        case .parameter(let index):
            out = names.indices.contains(index) ? names[index] : "self"
        default: return nil
        }
        var type = local.type.type
        for step in place.path {
            switch step {
            case .field(let i):
                if case .nominal(let sym, _) = properties.types[type], case .struct(let s) = properties.symbols[sym] {
                    out += ".\(s.fields[i].name)"
                }
            case .tupleElement(let i): out += ".\(i)"
            case .payload(let c, let i): out += ".case\(c).\(i)"
            case .index, .element: out += "[]"
            case .word: break
            }
            type = properties.type(of: step, in: type)
        }
        return out
    }

    /// Whether anything that would be destroyed is still there.
    private func holds(_ local: Int, _ path: [Projection], _ type: TypeID, _ state: State) -> Bool {
        if (0...path.count).contains(where: { state.moved.contains(Path(local: local, path: Array(path.prefix($0)))) }) {
            return false
        }
        guard EventComparison.relevant(type, properties) else { return false }
        if properties.hasDeinit(type) || properties.cases(of: type) != nil { return true }
        let parts = properties.fields(of: type)
        if parts.isEmpty { return true }
        let isTuple: Bool
        if case .tuple = properties.types[type] { isTuple = true } else { isTuple = false }
        return parts.enumerated().contains {
            holds(local, path + [isTuple ? .tupleElement($0.offset) : .field($0.offset)], $0.element, state)
        }
    }

    private mutating func use(_ operand: Operand, _ state: inout State) {
        guard case .move(let place) = operand else { return }
        let type = properties.type(of: place, in: function)
        if isTemporary(place.localID) {
            if !place.path.isEmpty { takenApart.insert(state.origin[place.localID] ?? function.locals[place.localID].span) }
        } else if EventComparison.relevant(type, properties), let name = name(place, state) {
            state.events.append(.move(name))
        }
        state.moved.insert(Path(local: place.localID, path: place.path))
    }

    private func initialize(_ place: MIRPlace, _ state: inout State) {
        if place.path.isEmpty { state.live.insert(place.localID) }
        state.moved = state.moved.filter { $0.local != place.localID || !$0.path.starts(with: place.path) }
    }

    private mutating func apply(_ statement: Statement, _ state: inout State) {
        switch statement {
        case .assign(let place, let value):
            switch value {
            case .use(let a), .unary(_, let a), .fits(let a, _), .convert(let a, _, _),
                 .repeatElement(let a, _), .reinterpret(let a, _), .makeView(_, let a):
                use(a, &state)
            case .binary(_, let a, let b, _), .overflows(_, let a, let b):
                use(a, &state)
                use(b, &state)
            case .aggregate(_, _, let parts), .lanes(_, let parts):
                for part in parts { use(part, &state) }
            case .spanData(let view):
                if case .local(let target) = place.base { state.viewed[target] = name(view, state) }
            case .addressOf, .discriminant, .length, .volatileLoad, .loadUnaligned, .staticAddress, .functionAddress,
                 .makeDyn, .textOrder, .validUTF8:
                break
            case .makeFunction(_, let environment, _):
                if case .moved(let place) = environment { use(.move(place), &state) }
                if case .pointer(let operand) = environment { use(operand, &state) }
            case .tableSlot(let table, _):
                use(table, &state)
            }
            if place.path.isEmpty, case .local(let target) = place.base {
                if case .use(.constant(.bool(let known))) = value { state.constants[target] = known }
                else { state.constants[target] = nil }
                if isTemporary(target), case .use(.move(let source)) = value, source.path.isEmpty, isTemporary(source.localID) {
                    state.origin[target] = state.origin[source.localID] ?? function.locals[source.localID].span
                }
            }
            initialize(place, &state)
        case .call(let call, let destination):
            for argument in call.arguments { use(argument, &state) }
            if let consumed = call.consumed { use(.move(consumed), &state) }
            if let destination { initialize(destination, &state) }
        case .drop(let place):
            let type = properties.type(of: place, in: function)
            let local = place.localID
            // What is behind an address is there.
            let present: Bool
            if case .pointee = place.base { present = true } else { present = state.live.contains(local) }
            if present && holds(local, place.path, type, state) {
                if isTemporary(local) {
                    state.events.append(.dropTemporary(state.origin[local] ?? function.locals[local].span))
                } else if let name = name(place, state) {
                    state.events.append(.drop(name))
                }
            }
            state.moved.insert(Path(local: local, path: place.path))
        case .dissolve(let place):
            if isTemporary(place.localID) {
                takenApart.insert(state.origin[place.localID] ?? function.locals[place.localID].span)
            }
        case .volatileStore(_, let value), .storeUnaligned(_, let value):
            use(value, &state)
        case .forget, .scopeEnd, .atomic, .fence, .asm:
            break
        }
    }
}

// MARK: - The checking IR

private struct VILSide {
    typealias Event = EventComparison.Event
    struct State {
        var events: [Event] = []
        /// Places that hold a value, by what is left out of their local.
        var live: Set<Int> = []
        var moved: Set<Place> = []
    }

    let function: VILFunction
    let properties: TypeProperties
    var temporaries: Set<SourceSpan> = []
    private var handedOn: Set<Int> = []

    let arguments: [SymbolID: TypeArg]

    init(function: VILFunction, properties: TypeProperties, arguments: [SymbolID: TypeArg]) {
        self.function = function
        self.properties = properties
        self.arguments = arguments
        handedOn = Set(function.consumedTemps.union(function.forwardedTemps).map(\.rawValue))
        var defined: Set<Int> = []
        for block in function.blocks {
            for instruction in block.instructions {
                switch instruction {
                case .initPlace(let place, _, _, _), .assignPlace(let place, _, _, _): defined.insert(place.root.rawValue)
                case .movePlace(_, let dest?, _): defined.insert(dest.rawValue)
                case .call(_, _, _, _, _, let dest?, _): defined.insert(dest.rawValue)
                default: break
                }
            }
        }
        for local in function.locals
        where local.kind == .temp && defined.contains(local.id.rawValue)
            && EventComparison.relevant(
                properties.program.rules.reveal(properties.program.rules.substitute(local.type, with: arguments)), properties) {
            temporaries.insert(local.declSpan)
        }
    }

    mutating func sequences(limit: Int) throws -> Set<[Event]> {
        var found: Set<[Event]> = []
        try EventComparison.walk(State(), successors: { id, state in
            let block = function.blocks[id]
            for instruction in block.instructions {
                if case .panicCall = instruction { return nil }
                // A call that does not return ends the path, as a panic does.
                if case .call(_, _, _, _, _, let dest?, _) = instruction,
                   info(dest).type == properties.types.neverType { return nil }
                apply(instruction, &state)
            }
            switch block.terminator {
            case .br(let next): return [next.rawValue]
            case .condBr(let then, let other): return [then.rawValue, other.rawValue]
            case .switchEnum(let targets): return targets.map(\.rawValue)
            case .returnValue, .throwErr: return []
            case .panic, .unreachable: return nil
            }
        }, finish: { found.insert($0.events) }, limit: limit)
        return found
    }

    private func info(_ local: VestraVIL.LocalID) -> LocalInfo { function.locals[local.rawValue] }

    private func type(of place: Place) -> TypeID {
        var type = concrete(info(place.root).type)
        for projection in place.projections {
            switch projection {
            case .field(_, let index):
                let parts = properties.fields(of: type)
                if parts.indices.contains(index) { type = parts[index] }
            case .constIndex, .dynIndex:
                if case .array(let element, _) = properties.types[type] { type = element }
            case .deref:
                break
            }
        }
        return type
    }

    private func concrete(_ type: TypeID) -> TypeID {
        let rules = properties.program.rules
        return rules.reveal(rules.substitute(type, with: arguments))
    }

    private func name(_ place: Place) -> String {
        info(place.root).name + place.projections.map {
            switch $0 {
            case .constIndex, .dynIndex: return "[]"
            default: return $0.description
            }
        }.joined()
    }

    private func holds(_ place: Place, _ type: TypeID, _ state: State) -> Bool {
        if state.moved.contains(where: { $0.isPrefix(of: place) }) { return false }
        guard EventComparison.relevant(type, properties) else { return false }
        if properties.hasDeinit(type) || properties.cases(of: type) != nil { return true }
        let parts = properties.fields(of: type)
        if parts.isEmpty { return true }
        var names = parts.indices.map(String.init)
        if case .nominal(let sym, _) = properties.types[type], case .struct(let s) = properties.symbols[sym] {
            names = s.fields.map(\.name)
        }
        return parts.enumerated().contains {
            holds(place.appending(.field(name: names[$0.offset], index: $0.offset)), $0.element, state)
        }
    }

    private func end(_ local: VestraVIL.LocalID, _ state: inout State) {
        let info = info(local)
        let place = Place(root: local)
        switch info.kind {
        case .borrowedPattern, .inoutPattern, .closureCapture, .dropFlag, .param(mode: .read), .param(mode: .inout):
            return
        default:
            break
        }
        let held = concrete(info.type)
        guard state.live.contains(local.rawValue) else { return }
        // A `linear` value is consumed, never destroyed here; what it holds
        // besides is.
        if properties.isLinear(held) {
            if info.kind != .temp { endParts(place, held, info.name, &state) }
            return
        }
        guard holds(place, held, state) else { return }
        if info.kind == .temp {
            if !handedOn.contains(local.rawValue) { state.events.append(.dropTemporary(info.declSpan)) }
        } else {
            state.events.append(.drop(info.name))
        }
        state.live.remove(local.rawValue)
    }

    private func endParts(_ place: Place, _ type: TypeID, _ name: String, _ state: inout State) {
        guard properties.cases(of: type) == nil, !state.moved.contains(where: { $0.isPrefix(of: place) }) else { return }
        var names = properties.fields(of: type).indices.map(String.init)
        if case .nominal(let sym, _) = properties.types[type], case .struct(let s) = properties.symbols[sym] {
            names = s.fields.map(\.name)
        }
        for (index, part) in properties.fields(of: type).enumerated().reversed() {
            let inner = place.appending(.field(name: names[index], index: index))
            if properties.isLinear(part) {
                endParts(inner, part, "\(name).\(names[index])", &state)
            } else if holds(inner, part, state) {
                state.events.append(.drop("\(name).\(names[index])"))
            }
        }
    }

    private func initialize(_ place: Place, _ state: inout State) {
        if place.projections.isEmpty { state.live.insert(place.root.rawValue) }
        state.moved = state.moved.filter { !place.isPrefix(of: $0) }
    }

    /// A value that is now part of something else.
    private func hand(_ operand: VILOperand, _ state: inout State) {
        if case .local(let id) = operand, info(id).kind == .temp { state.live.remove(id.rawValue) }
    }

    private func apply(_ instruction: VILInstruction, _ state: inout State) {
        switch instruction {
        case .declarePlace(let local, _):
            state.live.remove(local.rawValue)
        case .initPlace(let place, let value, _, _):
            hand(value, &state)
            initialize(place, &state)
        case .assignPlace(let place, let value, _, _):
            hand(value, &state)
            let type = type(of: place)
            if state.live.contains(place.root.rawValue), holds(place, type, state), properties.needsDrop(type) {
                state.events.append(.drop(name(place)))
            }
            initialize(place, &state)
        case .movePlace(let place, let dest, _):
            if info(place.root).kind != .temp && EventComparison.relevant(type(of: place), properties) {
                state.events.append(.move(name(place)))
            }
            state.moved.insert(place)
            if let dest { initialize(Place(root: dest), &state) }
        // VIL says what an array literal takes only by what it carries over.
        case .carryKnownNil(let value, let place, _):
            if case .constIndex? = place.projections.last { hand(value, &state) }
        case .optTake(_, let dest?, _):
            initialize(Place(root: dest), &state)
        case .optPut(_, let value, _):
            hand(value, &state)
        case .optReplace(_, let value, let dest?, _):
            hand(value, &state)
            initialize(Place(root: dest), &state)
        case .call(_, _, _, _, let arguments, let dest, _):
            for argument in arguments where argument.mode == .sink { hand(argument.operand, &state) }
            if let dest { initialize(Place(root: dest), &state) }
        case .discardValue(let local, _, _):
            end(local, &state)
        case .tempEnd(let locals, _), .scopeExit(let locals, _):
            for local in locals.reversed() { end(local, &state) }
        default:
            break
        }
    }
}
