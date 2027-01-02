import VestraCore
import VestraSema
import VestraSyntax

// The methods of `Eq`, `Ord`, `Hash` and `Clone` that no source writes: those of
// built-in types, and derived ones (§7.3, §10).

extension MIRLowering {
    /// The method that stands for a requirement of `proto` in `type` (§7.3).
    func implementation(
        of requirement: SymbolID, _ function: FuncSymbol, protocol proto: SymbolID, for type: TypeID,
        _ found: MIRLowering.Arguments, _ span: SourceSpan
    ) throws -> (symbol: SymbolID, arguments: MIRLowering.Arguments) {
        var owner: SymbolID? = nil
        var typeArguments: [TypeArg] = []
        var candidate: SymbolID? = nil
        switch program.types[type] {
        case .nominal(let sym, let args):
            owner = sym
            typeArguments = args
            switch program.symbols[sym] {
            case .struct(let s): candidate = function.isStatic ? s.staticMethods[function.name] : s.methods[function.name]
            case .enum(let e): candidate = function.isStatic ? e.staticMethods[function.name] : e.methods[function.name]
            default: break
            }
        case .primitive(let p):
            candidate = program.symbols.primitiveMethods[p]?[function.name]
        default:
            throw Unlowered(span: span, what: "this requirement's receiver")
        }
        if candidate == nil {
            let target: ConformanceTarget?
            if let owner { target = .nominal(owner) }
            else if case .primitive(let p) = program.types[type] { target = .primitive(p) }
            else { target = nil }
            if let target {
                candidate = program.symbols.conformances[ConformanceKey(target: target, protocolSym: proto)]?.methods[function.name]
            }
        }
        if let candidate, candidate != requirement, case .func(let chosen) = program.symbols[candidate], chosen.ownerType != proto {
            var result: MIRLowering.Arguments = [:]
            if let owner {
                result = program.rules.buildSubstitution(params: genericParams(of: owner), args: typeArguments)
            }
            // The method's own parameters are the requirement's, in order.
            for (mine, theirs) in zip(chosen.genericParams, function.genericParams) { result[mine.symbol] = found[theirs.symbol] }
            return (candidate, result)
        }
        // The protocol's default, with `Self` now known.
        guard bodies[requirement]?.decl.body != nil, !function.isComptime || isReflectiveDefault(requirement) else {
            throw Unlowered(span: span, what: "the derived or adopted `\(function.name)`")
        }
        var result = found
        result[proto] = .type(type)
        if case .protocol(let p) = program.symbols[proto], let target = owner,
           let info = program.symbols.conformances[ConformanceKey(target: .nominal(target), protocolSym: proto)] {
            let written = program.rules.buildSubstitution(params: genericParams(of: target), args: typeArguments)
            for (param, value) in zip(p.genericParams, info.protocolArgs) {
                result[param.symbol] = program.rules.substitute(argument: value, with: written)
            }
        }
        return (requirement, result)
    }

    /// The method that `type` itself writes for one of the four protocols, and
    /// the arguments of that instance.
    func writtenMethod(_ name: String, _ type: TypeID) -> (symbol: SymbolID, arguments: Arguments)? {
        let symbols = program.symbols
        guard case .nominal(let sym, let args) = program.types[type] else { return nil }
        let proto: SymbolID
        switch name {
        case "eq": proto = symbols.eqProtoSym
        case "compare": proto = symbols.ordProtoSym
        case "clone": proto = symbols.cloneProtoSym
        default: proto = symbols.hashProtoSym
        }
        var candidate: SymbolID? = nil
        switch symbols[sym] {
        case .struct(let s): candidate = s.methods[name]
        case .enum(let e): candidate = e.methods[name]
        default: return nil
        }
        candidate = candidate ?? symbols.conformances[ConformanceKey(target: .nominal(sym), protocolSym: proto)]?.methods[name]
        guard let candidate, case .func(let f) = symbols[candidate], f.ownerType != proto, !f.isStatic,
              f.params.count == (name == "clone" ? 0 : 1), f.isOpaque || bodies[candidate]?.decl.body != nil else { return nil }
        return (candidate, program.rules.buildSubstitution(params: genericParams(of: sym), args: args))
    }

    /// Whether the `write` of a hasher cannot panic (§7.3).
    func writesNoPanic(_ hasher: TypeID, span: SourceSpan) -> Bool {
        let symbols = program.symbols
        guard case .protocol(let proto) = symbols[symbols.hasherProtoSym], let requirement = proto.methods["write"],
              case .func(let write) = symbols[requirement],
              let found = try? implementation(of: requirement, write, protocol: symbols.hasherProtoSym, for: hasher, [:], span),
              case .func(let chosen) = symbols[found.symbol] else { return false }
        return chosen.attributes.contains { $0.name == "nopanic" }
    }

    /// The types that a value of `type` is made of, as `eq` and its like walk it.
    func standardParts(_ type: TypeID) -> [TypeID] {
        if let (element, _) = properties.array(type) { return [element] }
        if let cases = properties.cases(of: type) { return cases.flatMap { $0 } }
        return properties.fields(of: type)
    }

    /// Whether what `name` runs for a value of `type` cannot panic.
    func runsNoPanic(_ name: String, _ type: TypeID) -> Bool {
        var seen: Set<TypeID> = []
        func walk(_ type: TypeID) -> Bool {
            guard seen.insert(type).inserted else { return true }
            if let found = writtenMethod(name, type), case .func(let f) = program.symbols[found.symbol] {
                return f.attributes.contains { $0.name == "nopanic" }
            }
            return standardParts(type).allSatisfy(walk)
        }
        return walk(type)
    }

    /// Whether a clone of `type` is more than a copy of its bytes.
    func clonesByParts(_ type: TypeID) -> Bool {
        var seen: Set<TypeID> = []
        func walk(_ type: TypeID) -> Bool {
            guard seen.insert(type).inserted else { return false }
            if writtenMethod("clone", type) != nil { return true }
            switch program.types[type] {
            case .tuple, .array, .optional: break
            case .nominal(let sym, _):
                guard sym != program.symbols.ptrSym, sym != program.symbols.mutPtrSym,
                      sym != program.symbols.spanSym else { return false }
            default: return false
            }
            return standardParts(type).contains(where: walk)
        }
        return walk(type)
    }

    func lowerClone(_ type: TypeID, _ id: InstanceID) throws {
        var f = out.functions[id]
        let span = f.span
        var body = SynthesizedBody(f)
        let source = MIRPlace(.pointee(1))
        if let found = writtenMethod("clone", type) {
            let callee = instance(.function(found.symbol, found.arguments), span: span)
            let byPointer = out.functions[callee].parameters[0].byPointer
            body.emit(.call(Call(callee: callee, arguments: [byPointer ? .copy(.local(1)) : .copy(source)]), destination: .local(0)))
        } else {
            /// The clone of the part at `from`, put at `to`.
            func part(_ from: MIRPlace, _ to: MIRPlace, _ partType: TypeID) throws {
                if !clonesByParts(partType) {
                    guard properties.isCopyable(partType) else { throw Unlowered(span: span, what: "cloning this part") }
                    body.emit(.assign(to, .use(.copy(from))))
                    return
                }
                let address = body.local(.address(partType, writable: false))
                body.emit(.assign(.local(address), .addressOf(from)))
                body.emit(.call(Call(callee: instance(.clone(partType), span: span), arguments: [.copy(.local(address))]), destination: to))
            }
            /// A part is cloned into a local of its own, and the whole made of them.
            func made(_ places: [MIRPlace], _ types: [TypeID]) throws -> [Operand] {
                try zip(places, types).map { place, partType in
                    let local = body.local(.value(partType))
                    try part(place, .local(local), partType)
                    return properties.isCopyable(partType) ? .copy(.local(local)) : .move(.local(local))
                }
            }
            var isSum = false
            if case .nominal(let sym, _) = program.types[type], case .enum = program.symbols[sym] { isSum = true }
            if case .optional = program.types[type] { isSum = true }
            if isSum, let cases = properties.cases(of: type) {
                let tag = body.local(.value(properties.tagWord(of: type)))
                body.emit(.assign(.local(tag), .discriminant(source)))
                let start = body.current
                var targets: [(Tag, BlockID)] = []
                for (index, payloads) in cases.enumerated() {
                    let block = body.block()
                    targets.append((properties.tags(of: type)[index], block))
                    body.current = block
                    let places = payloads.indices.map { source.appending(.payload(case: index, field: $0)) }
                    let parts = try made(places, payloads)
                    body.emit(.assign(.local(0), .aggregate(type, case: index, parts)))
                    body.end(.returnNormally)
                }
                let never = body.block()
                body.current = never
                body.end(.unreachable)
                body.current = start
                body.end(.switchInt(.copy(.local(tag)), targets, otherwise: never))
                out.functions[id] = body.function
                return
            }
            if properties.array(type) != nil { throw Unlowered(span: span, what: "cloning an array whose elements are not copied") }
            var isTuple = false
            if case .tuple = program.types[type] { isTuple = true }
            let fields = properties.fields(of: type)
            let places = fields.indices.map { source.appending(isTuple ? .tupleElement($0) : .field($0)) }
            let parts = try made(places, fields)
            body.emit(.assign(.local(0), .aggregate(type, case: nil, parts)))
        }
        body.end(.returnNormally)
        out.functions[id] = body.function
    }

    /// Feeds a value of `type` to a hasher (§7.3, "What is hashed").
    func lowerHash(_ type: TypeID, hasher: TypeID, _ id: InstanceID) throws {
        var body = SynthesizedBody(out.functions[id])
        let span = body.function.span
        let symbols = program.symbols, types = program.types
        let value = MIRPlace(.pointee(1))
        let unit = types.unitType
        guard case .protocol(let protocolInfo) = symbols[symbols.hasherProtoSym],
              let requirement = protocolInfo.methods["write"], case .func(let write) = symbols[requirement] else {
            throw Unlowered(span: span, what: "this hasher")
        }
        var writer: InstanceID? = nil
        /// Calls the hasher's `write` with `count` bytes from where `data` is.
        func feed(_ data: MIRPlace, _ count: Operand) throws {
            if writer == nil {
                let target = try implementation(
                    of: requirement, write, protocol: symbols.hasherProtoSym, for: hasher, [:], span)
                writer = instance(.function(target.symbol, target.arguments), span: span)
            }
            let header = out.functions[writer!]
            let bytesType = types.intern(.nominal(symbols.spanSym, [.type(types.uint8Type)]))
            let bytes = body.local(.value(bytesType))
            body.emit(.assign(.local(bytes), .makeView(data: data, count: count)))
            var argument = Operand.copy(.local(bytes))
            if header.parameters[1].byPointer {
                let address = body.local(.address(bytesType, writable: false))
                body.emit(.assign(.local(address), .addressOf(.local(bytes))))
                argument = .copy(.local(address))
            }
            body.emit(.call(Call(callee: writer!, arguments: [.copy(.local(2)), argument]), destination: nil))
        }
        let word = types.intType
        func number(_ n: Int) -> Operand { .constant(.int(UInt64(n), word)) }
        /// The bytes of a scalar, the lowest first.
        func scalar(_ place: MIRPlace, _ scalarType: TypeID) throws {
            guard program.target.endianness == .little else { throw Unlowered(span: span, what: "hashing on a big-endian target") }
            let address = body.local(.address(types.uint8Type, writable: false))
            let whole = body.local(.address(scalarType, writable: false))
            body.emit(.assign(.local(whole), .addressOf(place)))
            body.emit(.assign(.local(address), .reinterpret(.copy(.local(whole)), types.uint8Type)))
            try feed(MIRPlace(.pointee(address)), number(properties.size(scalarType)))
        }
        func part(_ place: MIRPlace, _ partType: TypeID) throws {
            let address = body.local(.address(partType, writable: false))
            body.emit(.assign(.local(address), .addressOf(place)))
            let call = Call(callee: instance(.hash(partType, hasher: hasher), span: span),
                            arguments: [.copy(.local(address)), .copy(.local(2))])
            body.emit(.call(call, destination: nil))
        }

        if let found = writtenMethod("hash", type), case .func(let chosen) = symbols[found.symbol] {
            var arguments = found.arguments
            for parameter in chosen.genericParams { arguments[parameter.symbol] = .type(hasher) }
            let callee = instance(.function(found.symbol, arguments), span: span)
            let header = out.functions[callee]
            let receiver: Operand = header.parameters[0].byPointer ? .copy(.local(1)) : .copy(value)
            body.emit(.call(Call(callee: callee, arguments: [receiver, .copy(.local(2))]), destination: nil))
        } else if case .primitive(let p) = types[type], p == .str || p == .strConst {
            let data = body.local(.address(types.uint8Type, writable: false))
            body.emit(.assign(.local(data), .spanData(value)))
            let count = body.local(.value(word))
            body.emit(.assign(.local(count), .length(value)))
            try feed(MIRPlace(.pointee(data)), .copy(.local(count)))
            try scalar(.local(count), word)
        } else if type == unit {
            // `Unit` feeds nothing.
        } else if types.isInteger(type) || type == types.boolType {
            try scalar(value, type)
        } else if let (element, count) = properties.array(type) {
            let index = body.local(.value(word)), more = body.local(.value(types.boolType))
            body.emit(.assign(.local(index), .use(number(0))))
            let head = body.block(), inside = body.block(), done = body.block()
            body.end(.goto(head))
            body.current = head
            body.emit(.assign(.local(more), .binary(.lt, .copy(.local(index)), number(count), mode: .wrapping)))
            body.end(.branch(.copy(.local(more)), then: inside, else: done))
            body.current = inside
            try part(value.appending(.index(index)), element)
            body.emit(.assign(.local(index), .binary(.add, .copy(.local(index)), number(1), mode: .wrapping)))
            body.end(.goto(head))
            body.current = done
        } else {
            var raw: TypeID? = nil, isSum = false
            if case .nominal(let sym, _) = types[type], case .enum(let e) = symbols[sym] { (raw, isSum) = (e.rawType, true) }
            if case .optional = types[type] { isSum = true }
            if isSum, let cases = properties.cases(of: type) {
                let tag = body.local(.value(properties.tagWord(of: type)))
                body.emit(.assign(.local(tag), .discriminant(value)))
                let start = body.current, done = body.block()
                var targets: [(Tag, BlockID)] = []
                for (index, payloads) in cases.enumerated() {
                    let block = body.block()
                    targets.append((properties.tags(of: type)[index], block))
                    body.current = block
                    // The case first: its raw value, or else its position.
                    let caseType = raw ?? word
                    let first = body.local(.value(caseType))
                    let written = raw == nil ? Tag(UInt64(index)) : properties.tags(of: type)[index]
                    body.emit(.assign(.local(first), .use(.constant(properties.constant(written, caseType)))))
                    try scalar(.local(first), caseType)
                    for (i, partType) in payloads.enumerated() { try part(value.appending(.payload(case: index, field: i)), partType) }
                    body.end(.goto(done))
                }
                let never = body.block()
                body.current = never
                body.end(.unreachable)
                body.current = start
                body.end(.switchInt(.copy(.local(tag)), targets, otherwise: never))
                body.current = done
            } else {
                var isTuple = false
                if case .tuple = types[type] { isTuple = true }
                guard isTuple || isCompound(type) else { throw Unlowered(span: span, what: "hashing this type") }
                for (i, partType) in properties.fields(of: type).enumerated() {
                    try part(value.appending(isTuple ? .tupleElement(i) : .field(i)), partType)
                }
            }
        }
        body.end(.returnNormally)
        out.functions[id] = body.function
    }
}

/// The blocks of a function that has no source.
struct SynthesizedBody {
    var function: MIRFunction
    var current = 0

    init(_ function: MIRFunction) {
        self.function = function
        self.function.blocks = [MIRBlock(span: function.span)]
    }

    mutating func block() -> BlockID {
        function.blocks.append(MIRBlock(span: function.span))
        return function.blocks.count - 1
    }

    mutating func local(_ type: MIRType) -> LocalID {
        function.locals.append(MIRLocal(type: type, kind: .temporary, span: function.span))
        return function.locals.count - 1
    }

    mutating func emit(_ statement: Statement) { function.blocks[current].statements.append((statement, function.span)) }

    mutating func end(_ terminator: Terminator) { function.blocks[current].terminator = terminator }
}

extension FunctionBuilder {
    /// A call of `eq`, `compare`, `clone` or `hash` that runs no method the
    /// source writes for the receiver's type. `false` if the call is another.
    mutating func lowerStandardCall(
        _ expr: ExprID, named: ExprID, info: CallInfo, args: [CallArg], into destination: MIRPlace?
    ) throws -> Bool {
        let span = ast.arena[expr].span
        guard case .member(let base, let name) = ast.arena[named].kind,
              ["eq", "compare", "clone", "hash"].contains(name) else { return false }
        var isStandard = program.standardCallees[file]?.contains(named) == true
        if !isStandard {
            // A requirement of one of the four, reached through a bound.
            guard case .method(let symbol) = info.callee, case .func(let function) = symbols[symbol],
                  let owner = function.ownerType,
                  [symbols.eqProtoSym, symbols.ordProtoSym, symbols.cloneProtoSym, symbols.hashProtoSym].contains(owner)
            else { return false }
        }
        var receiver = type(of: base)
        if case .metatype(let inner) = types[receiver] { receiver = concrete(inner) }
        if lowering.writtenMethod(name, receiver) != nil {
            if isStandard { throw Unlowered(span: span, what: "this method") }
            return false
        }
        isStandard = true
        /// The address of an operand, which is only read.
        let writes = mayWrite(args, receiver: base, inoutReceiver: false, row: [])
        func borrowed(_ operand: ExprID) throws -> Operand {
            try copying(writes) { try $0.argument(operand, mode: .read, byPointer: true) }
        }
        switch name {
        case "eq":
            let a = try borrowed(base), b = try borrowed(args[0].expr)
            let result = scratch(types.boolType, span)
            let call = Call(callee: lowering.comparison(.eq, receiver, span: span), arguments: [a, b])
            emit(.call(call, destination: .local(result)), span)
            if let destination { emit(.assign(destination, .use(.copy(.local(result)))), span) }
        case "compare":
            let a = try borrowed(base), b = try borrowed(args[0].expr)
            guard let destination else { return true }
            let ordering = type(of: expr)
            let done = newBlock(span)
            /// The result is `.less` or `.equal` if `op` holds, else what follows.
            func test(_ op: BinaryOp, _ index: Int) {
                let result = scratch(types.boolType, span)
                let call = Call(callee: lowering.comparison(op, receiver, span: span), arguments: [a, b])
                emit(.call(call, destination: .local(result)), span)
                let yes = newBlock(span), no = newBlock(span)
                terminate(.branch(.copy(.local(result)), then: yes, else: no))
                current = yes
                emit(.assign(destination, .aggregate(ordering, case: index, [])), span)
                go(to: done)
                current = no
            }
            test(.lt, 0)
            test(.eq, 1)
            emit(.assign(destination, .aggregate(ordering, case: 2, [])), span)
            go(to: done)
            current = done
        case "clone":
            if lowering.clonesByParts(receiver) {
                let a = try borrowed(base)
                let call = Call(callee: lowering.instance(.clone(receiver), span: span), arguments: [a])
                let into = destination ?? .local(temporary(receiver, span))
                emit(.call(call, destination: into), span)
            } else {
                guard properties.isCopyable(receiver) else { throw Unlowered(span: span, what: "cloning this value") }
                let value = try materialize(base)
                if let destination { emit(.assign(destination, .use(.copy(value))), span) }
            }
        default:
            let value = try borrowed(base)
            guard let written = args.first else { return false }
            let hasher = type(of: written.expr)
            let into = try argument(written.expr, mode: .inout, byPointer: true)
            let call = Call(callee: lowering.instance(.hash(receiver, hasher: hasher), span: span), arguments: [value, into])
            emit(.call(call, destination: nil), span)
        }
        return true
    }
}
