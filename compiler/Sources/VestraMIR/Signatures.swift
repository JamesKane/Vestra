import VestraCore
import VestraSema
import VestraSyntax

// The signatures of function values, closures, adapters and method tables
// (docs/09-backend.md §9.7).
extension MIRLowering {
    struct Adapter: Hashable {
        enum Source: Hashable {
            /// A named function; there is nothing in the environment.
            case function(SymbolID, Arguments)
            /// The environment is a closure value of the type, which `drops` ends
            /// after the call.
            case closure(TypeID, drops: Bool)
            /// The environment holds a function value of the type.
            case value(TypeID)
            /// The environment is the code address of an `fn` of the type.
            case pointer(TypeID)
        }
        let source: Source
        /// The function type the adapter is called as.
        let shape: TypeID
        /// Whether it takes an environment, as the code of a `nonescaping` value does.
        let environment: Bool
    }

    struct Witness: Hashable {
        let requirement: SymbolID
        let dynType: TypeID
        /// The method that stands for the requirement, and its arguments.
        let symbol: SymbolID
        let arguments: Arguments
        let receiver: TypeID
    }

    struct ClosureKey: Hashable {
        let origin: TypeID
        let arguments: Arguments
    }

    struct LiteralKey: Hashable {
        let file: FileID
        let expr: ExprID
        let arguments: Arguments
    }

    struct TableKey: Hashable {
        let type: TypeID
        let dynType: TypeID
    }

    func resultType(_ ok: TypeID, throws thrown: TypeID?) -> TypeID {
        guard let thrown else { return ok }
        let error = program.types.errorSet([thrown]) ?? program.types.neverType
        return program.types.intern(.nominal(program.symbols.resultSym, [.type(ok), .type(error)]))
    }

    func foreignConvention(_ written: String) -> MIRFunction.ForeignConvention? {
        switch (written, architecture) {
        case ("sysv64", _): return .sysv64
        case ("win64", _), ("efiapi", "x86_64"): return .win64
        case ("aapcs64", _), (_, "aarch64"): return .aapcs64
        case (_, "x86_64"): return program.target.osName == "windows" || program.target.isUEFI ? .win64 : .sysv64
        case (_, "riscv64"): return .riscv64
        default: return nil
        }
    }

    // MARK: - Capabilities

    func substitutedRow(_ row: [CapEntry], _ arguments: Arguments) -> [CapEntry] {
        CapEntry.row(program.rules.substituteRow(row, with: arguments).map {
            CapEntry(cap: concrete($0.cap, arguments), isInout: $0.isInout)
        })
    }

    /// The entries of a row that are passed, in the order they are passed in: by
    /// qualified name, then by arguments as printed (§9.7).
    func passed(_ row: [CapEntry]) -> [CapEntry] {
        let ordered = row.filter { !isErased($0.cap) }.map { (properties.orderName($0.cap), $0) }
            .sorted { $0.0 < $1.0 }.map(\.1)
        // `Suspend` comes last (§9.7).
        return ordered.filter { !isSuspend($0.cap) } + ordered.filter { isSuspend($0.cap) }
    }

    func isSuspend(_ capability: TypeID) -> Bool {
        guard case .nominal(let sym, _) = program.types[capability] else { return false }
        return sym == program.symbols.builtinCapabilities["Suspend"]
    }

    /// The protocol a capability type names, if it is one.
    func protocolOf(_ capability: TypeID) -> SymbolID? {
        guard case .nominal(let sym, _) = program.types[capability], case .protocol = program.symbols[sym] else { return nil }
        return sym
    }

    /// The type of the value a capability is in the function that has it.
    func capabilityValueType(_ capability: TypeID) -> TypeID {
        protocolOf(capability) == nil ? capability : program.types.intern(.dynBound([capability]))
    }

    /// The hidden parameters: a protocol capability as an `inout dyn P` is, a
    /// capability struct as a pointer (§9.7).
    func addCapabilities(_ row: [CapEntry], to header: inout MIRFunction, span: SourceSpan) {
        for entry in passed(row) {
            if isSuspend(entry.cap) {
                // One word: the record of the fiber (§12.7).
                let local = header.locals.count
                header.locals.append(MIRLocal(
                    type: .value(recordType), kind: .parameter(header.parameters.count), span: span))
                header.parameters.append(MIRParameter(local: local, byPointer: false))
                header.suspendLocal = local
                continue
            }
            let type = capabilityValueType(entry.cap)
            let pointer = protocolOf(entry.cap) == nil || !program.rules.isEscapable(header.result)
            let local = header.locals.count
            header.locals.append(MIRLocal(
                type: pointer ? .address(type, writable: entry.isInout) : .value(type),
                kind: .parameter(header.parameters.count), span: span))
            header.parameters.append(MIRParameter(local: local, byPointer: pointer))
        }
    }

    /// The type of the word that `Suspend` is.
    var recordType: TypeID {
        program.types.intern(.nominal(program.symbols.mutPtrSym, [.type(program.types.uint8Type)]))
    }

    // MARK: - Function types

    struct FunctionShape {
        var parameters: [FnParamType]
        var row: [CapEntry]
        var result: TypeID
        var isNoPanic: Bool
        var convention: Int
    }

    func functionShape(_ type: TypeID) -> FunctionShape? {
        guard case .function(let traits, let noPanic, _, _, let params, let row, let thrown, let result) = program.types[type] else {
            return nil
        }
        return FunctionShape(
            parameters: params, row: row, result: resultType(result, throws: thrown), isNoPanic: noPanic,
            convention: traits.convention)
    }

    /// The signature of code that values of a function type hold: the
    /// environment first, where there is one.
    func functionHeader(_ name: String, _ type: TypeID, environment: Bool, span: SourceSpan) -> MIRFunction {
        guard let shape = functionShape(type) else {
            return MIRFunction(symbolName: name, convention: .vestra, result: program.types.unitType, span: span)
        }
        var header = MIRFunction(
            symbolName: name, convention: shape.convention == 0 ? .vestra : .c, result: shape.result, span: span)
        header.returnsNever = shape.result == program.types.neverType
        header.isNoPanic = shape.isNoPanic
        header.budget = budget(of: type)
        if shape.convention != 0 {
            let written = SemaRules.foreignConventionNames[shape.convention - 1]
            header.isNamedConvention = written != "C"
            header.foreign = foreignConvention(written)
        }
        header.locals = [MIRLocal(type: .value(shape.result), kind: .result, span: span)]
        if environment {
            let pointer = program.types.intern(.nominal(program.symbols.mutPtrSym, [.type(program.types.uint8Type)]))
            header.locals.append(MIRLocal(type: .value(pointer), kind: .temporary, span: span))
            header.parameters.append(MIRParameter(local: 1, byPointer: false))
        }
        for (index, parameter) in shape.parameters.enumerated() {
            let pointer = shape.convention != 0 ? parameter.mode == .inout
                : byPointer(parameter.mode, declared: parameter.type, actual: parameter.type, result: shape.result)
            let local = header.locals.count
            header.locals.append(MIRLocal(
                type: pointer && parameter.mode != .sink
                    ? .address(parameter.type, writable: parameter.mode == .inout) : .value(parameter.type),
                kind: .parameter(index), span: span))
            header.parameters.append(MIRParameter(local: local, byPointer: pointer))
        }
        addCapabilities(shape.row, to: &header, span: span)
        return header
    }

    /// The `@stack(max:)` of a function type.
    func budget(of type: TypeID) -> UInt64? {
        guard case .function(let traits, _, _, _, _, _, _, _) = program.types[type] else { return nil }
        return traits.budget
    }

    /// Records that `code`, called as a value of `type`, must fit its budget.
    func requireBudget(_ type: TypeID, _ code: InstanceID, _ span: SourceSpan) {
        guard let bytes = budget(of: type), out.functions[code].suspendLocal != nil else { return }
        out.budgets.append(BudgetCheck(instance: code, bytes: bytes, span: span))
    }

    /// Whether code with the one signature can be called as the other.
    func sameConvention(_ a: MIRFunction, _ b: MIRFunction) -> Bool {
        a.result == b.result && a.foreign == b.foreign && a.parameters.count == b.parameters.count
            && zip(a.parameters, b.parameters).allSatisfy {
                $0.byPointer == $1.byPointer && a.locals[$0.local].type.type == b.locals[$1.local].type.type
            }
    }

    // MARK: - Closure types

    func findClosureLiterals() -> [TypeID: (file: FileID, expr: ExprID)] {
        var found: [TypeID: (file: FileID, expr: ExprID)] = [:]
        for file in program.fileOrder {
            guard let ast = program.asts[file] else { continue }
            for (expr, type) in program.exprTypes[file] ?? [:] {
                guard program.types.closureInfo(type) != nil, case .closure = ast.arena[expr].kind else { continue }
                found[type] = (file, expr)
            }
        }
        return found
    }

    /// Where a closure type was written, and what its parameters stand for.
    func closureOrigin(_ type: TypeID) -> (file: FileID, expr: ExprID, arguments: Arguments)? {
        let made = closureInstances[type]
        guard let literal = closureLiterals[made?.origin ?? type] else { return nil }
        return (literal.file, literal.expr, made?.arguments ?? [:])
    }

    // MARK: - `some` parameters (§7.3)

    /// The key of the type an instance gives one `some` of a parameter. It names
    /// no symbol; the checker numbers the `some`s of each parameter from zero.
    func hiddenKey(_ parameter: Int, _ slot: Int) -> SymbolID { SymbolID(UInt32.max - UInt32(parameter * 256 + slot)) }

    /// Whether each `some` written in a parameter of `f` has its type in an instance.
    func holdsUnboundSome(_ f: FuncSymbol, _ arguments: Arguments) -> Bool {
        var unbound = false
        for (index, parameter) in f.params.enumerated() {
            var slot = 0
            replacingSomes(parameter.type, nil, slot: &slot) { number, _ in
                if arguments[hiddenKey(index, number)] == nil { unbound = true }
                return nil
            }
        }
        return unbound
    }

    /// What each `some` of the parameter `parameter` stands for when it is given
    /// a value of type `actual`.
    func bindSomes(_ declared: TypeID, to actual: TypeID, parameter: Int, into found: inout Arguments) {
        var slot = 0
        replacingSomes(declared, actual, slot: &slot) { number, given in
            if let given { found[hiddenKey(parameter, number)] = .type(given) }
            return nil
        }
    }

    /// `declared`, as parameter `parameter`, with its `some`s as the instance has them.
    func givenSomes(_ declared: TypeID, parameter: Int, _ arguments: Arguments) -> TypeID {
        var slot = 0
        return replacingSomes(declared, nil, slot: &slot) { number, _ in
            if case .type(let given)? = arguments[hiddenKey(parameter, number)] { return given }
            return nil
        }
    }

    /// Visits the `some`s of a written type in the checker's order, beside the
    /// part of `actual` in the same place.
    @discardableResult
    private func replacingSomes(
        _ type: TypeID, _ actual: TypeID?, slot: inout Int, _ visit: (Int, TypeID?) -> TypeID?
    ) -> TypeID {
        let types = program.types
        switch types[type] {
        case .someBound(_, nil):
            slot += 1
            return visit(slot - 1, actual) ?? type
        case .nominal(let sym, let args):
            var given: [TypeArg] = []
            if let actual, case .nominal(sym, let found) = types[actual] { given = found }
            return types.intern(.nominal(sym, args.enumerated().map {
                guard case .type(let t) = $0.element else { return $0.element }
                var other: TypeID? = nil
                if $0.offset < given.count, case .type(let found) = given[$0.offset] { other = found }
                return .type(replacingSomes(t, other, slot: &slot, visit))
            }))
        case .array(let element, let count):
            var other: TypeID? = nil
            if let actual, case .array(let found, _) = types[actual] { other = found }
            return types.array(element: replacingSomes(element, other, slot: &slot, visit), count: count)
        case .optional(let wrapped):
            // A value of the wrapped type goes where the optional one is taken.
            var other = actual
            if let actual, case .optional(let found) = types[actual] { other = found }
            return types.optional(replacingSomes(wrapped, other, slot: &slot, visit))
        case .tuple(let elements):
            var given: [TypeID] = []
            if let actual, case .tuple(let found) = types[actual] { given = found }
            return types.intern(.tuple(elements.enumerated().map {
                replacingSomes($0.element, $0.offset < given.count ? given[$0.offset] : nil, slot: &slot, visit)
            }))
        default:
            return type
        }
    }

    /// A closure written in a generic body is a type of its own in each instance.
    func instantiateClosures(_ type: TypeID, _ arguments: Arguments) -> TypeID {
        let types = program.types
        func inner(_ t: TypeID) -> TypeID { instantiateClosures(t, arguments) }
        switch types[type] {
        case .someBound(_, let origin?):
            if let parameter = origin.parameter, case .type(let given)? = arguments[hiddenKey(parameter, origin.slot)] {
                return given
            }
            return type
        case .closure(let index):
            if closureInstances[type] != nil || closureLiterals[type] == nil { return type }
            // One that an argument brings was written outside this body.
            if arguments.values.contains(where: { if case .type(let given) = $0 { return mentions(given, type) }; return false }) {
                return type
            }
            let key = ClosureKey(origin: type, arguments: arguments)
            if let known = closureTypes[key] { return known }
            let info = types.closures[index]
            let made = types.closure(ClosureInfo(
                signature: concrete(info.signature, arguments),
                captures: info.captures.map {
                    ClosureCapture(
                        name: $0.name, path: $0.path, type: concrete($0.type, arguments),
                        rootType: concrete($0.rootType, arguments))
                },
                isLinear: info.isLinear, changesCaptures: info.changesCaptures))
            closureTypes[key] = made
            closureInstances[made] = (type, arguments)
            return made
        case .nominal(let sym, let args):
            return types.intern(.nominal(sym, args.map { if case .type(let t) = $0 { return .type(inner(t)) }; return $0 }))
        case .optional(let wrapped): return types.optional(inner(wrapped))
        case .tuple(let elements): return types.intern(.tuple(elements.map(inner)))
        case .array(let element, let count): return types.array(element: inner(element), count: count)
        default: return type
        }
    }

    private func mentions(_ type: TypeID, _ part: TypeID) -> Bool {
        if type == part { return true }
        switch program.types[type] {
        case .nominal(_, let args):
            return args.contains { if case .type(let t) = $0 { return mentions(t, part) }; return false }
        case .optional(let wrapped): return mentions(wrapped, part)
        case .tuple(let elements): return elements.contains { mentions($0, part) }
        case .array(let element, _): return mentions(element, part)
        default: return false
        }
    }

    /// The captures of a closure type in the order its names are first used;
    /// glue drops them from the end (§9.4).
    func captureOrder(_ type: TypeID) -> [Int] {
        guard let info = program.types.closureInfo(type) else { return [] }
        var names: [String] = []
        if let origin = closureOrigin(type) {
            names = program.lowering.closureCaptures[origin.file]?[origin.expr]?.map(\.name) ?? []
        }
        return info.captures.indices.sorted {
            let a = names.firstIndex(of: info.captures[$0].name) ?? 0, b = names.firstIndex(of: info.captures[$1].name) ?? 0
            return (a, $0) < (b, $1)
        }
    }

    /// The signature of a closure literal in an instance.
    func closureSignature(_ file: FileID, _ expr: ExprID, _ arguments: Arguments) -> TypeID {
        if let given = literalSignatures[LiteralKey(file: file, expr: expr, arguments: arguments)] { return given }
        let found = concrete(program.exprTypes[file]?[expr] ?? program.types.unitType, arguments)
        return program.types.closureInfo(found)?.signature ?? found
    }

    func isNoPanicAdapter(_ adapter: Adapter) -> Bool {
        if case .closure(let type, true) = adapter.source, !dropsWithoutPanic(type, []) { return false }
        return functionShape(adapter.shape)?.isNoPanic ?? false
    }

    func isNoPanicMethod(_ symbol: SymbolID) -> Bool {
        guard case .func(let f) = program.symbols[symbol] else { return false }
        return f.attributes.contains { $0.name == "nopanic" }
    }

    // MARK: - `dyn P` (§7.3, §9.7)

    /// The requirements a table of `dynType` holds, in its order: those of the
    /// superprotocols, then the protocol's own, each group by name.
    func tableRequirements(_ dynType: TypeID) -> [(protocolType: TypeID, symbol: SymbolID)] {
        guard case .dynBound(let bounds) = program.types[dynType] else { return [] }
        var found: [(TypeID, SymbolID)] = []
        func callable(_ protocolType: TypeID) -> [(String, TypeID, SymbolID)] {
            guard let proto = protocolOf(protocolType), case .protocol(let p) = program.symbols[proto] else { return [] }
            return p.methods.compactMap { name, symbol in
                guard case .func(let f) = program.symbols[symbol], !f.isStatic, f.receiverMode != .sink else { return nil }
                return (name, protocolType, symbol)
            }
        }
        for bound in bounds {
            var supers: [TypeID] = [], pending = [bound], seen: Set<TypeID> = []
            while let next = pending.popLast() {
                guard let proto = protocolOf(next), case .protocol(let p) = program.symbols[proto] else { continue }
                for one in p.superProtocols where seen.insert(one).inserted {
                    supers.append(one)
                    pending.append(one)
                }
            }
            for group in [supers.flatMap(callable), callable(bound)] {
                found += group.sorted { ($0.0, properties.orderName($0.1)) < ($1.0, properties.orderName($1.1)) }.map { ($0.1, $0.2) }
            }
        }
        return found
    }

    /// The `dyn` types that a view of `dynType` can be made into, in the order
    /// their tables follow its methods: one for each protocol it refines, and
    /// for each of its own where it names several.
    func tableParents(_ dynType: TypeID) -> [TypeID] {
        guard case .dynBound(let bounds) = program.types[dynType] else { return [] }
        func parts(_ type: TypeID) -> (SymbolID, ProtocolSymbol, [TypeArg])? {
            guard case .nominal(let sym, let args) = program.types[type], case .protocol(let p) = program.symbols[sym],
                  !p.isBuiltin else { return nil }
            return (sym, p, args)
        }
        let own = bounds.filter { parts($0) != nil }
        var pins: [TypeArg] = []
        for bound in own {
            for arg in parts(bound)!.2 { if case .pin = arg, !pins.contains(arg) { pins.append(arg) } }
        }
        var found: [(SymbolID, [TypeArg])] = own.count > 1 ? own.map { (parts($0)!.0, parts($0)!.2) } : []
        var seen = Set(own.map { parts($0)!.0 })
        var pending = own, next = 0
        while next < pending.count {
            defer { next += 1 }
            guard let (_, p, args) = parts(pending[next]) else { continue }
            let positional = args.filter { if case .pin = $0 { return false }; return true }
            let substitution = program.rules.buildSubstitution(params: p.genericParams, args: positional)
            for one in p.superProtocols {
                let parent = program.rules.substitute(one, with: substitution)
                guard let (sym, _, args) = parts(parent), seen.insert(sym).inserted else { continue }
                found.append((sym, args))
                pending.append(parent)
            }
        }
        return found.map { sym, args in
            let positional = args.filter { if case .pin = $0 { return false }; return true }
            return program.types.intern(.dynBound([program.types.intern(.nominal(sym, positional + pins))]))
        }
    }

    /// Where in a table of `source` the table for `target` is.
    func parentSlot(_ source: TypeID, _ target: TypeID) -> Int? {
        guard case .dynBound(let bounds) = program.types[target],
              let wanted = bounds.compactMap({ protocolOf($0) }).first(where: {
                  if case .protocol(let p) = program.symbols[$0] { return !p.isBuiltin }
                  return false
              }),
              let index = tableParents(source).firstIndex(where: { parent in
                  guard case .dynBound(let one) = program.types[parent] else { return false }
                  return one.first.flatMap { protocolOf($0) } == wanted
              }) else { return nil }
        return tableRequirements(source).count + index
    }

    /// What the parameters of `proto` are behind `dynType`, which may name it
    /// or a protocol that refines it.
    func parameters(of proto: SymbolID, in dynType: TypeID) -> Arguments {
        guard case .dynBound(let bounds) = program.types[dynType], case .protocol(let p) = program.symbols[proto],
              let args = bounds.lazy.compactMap({ self.program.rules.protocolArguments(of: proto, within: $0) }).first
        else { return [:] }
        return program.rules.buildSubstitution(params: p.genericParams, args: args)
    }

    /// What a requirement's signature says for a value behind `dynType`.
    func requirementArguments(_ symbol: SymbolID, _ dynType: TypeID) -> Arguments {
        guard case .func(let f) = program.symbols[symbol], let owner = f.ownerType else { return [:] }
        var found: Arguments = [owner: .type(dynType)]
        found.merge(parameters(of: owner, in: dynType)) { $1 }
        return found
    }

    /// The data pointer, the declared parameters as the requirement writes them,
    /// and its capabilities.
    func requirementHeader(_ symbol: SymbolID, _ dynType: TypeID, name: String, span: SourceSpan) -> MIRFunction {
        guard case .func(let f) = program.symbols[symbol] else {
            return MIRFunction(symbolName: name, convention: .vestra, result: program.types.unitType, span: span)
        }
        let arguments = requirementArguments(symbol, dynType)
        let result = resultType(concrete(f.returnType, arguments), throws: f.throwsType.map { concrete($0, arguments) })
        var header = MIRFunction(symbolName: name, convention: .vestra, result: result, span: span)
        header.returnsNever = result == program.types.neverType
        header.isNoPanic = f.attributes.contains { $0.name == "nopanic" }
        header.budget = f.stackBudget
        let pointer = program.types.intern(.nominal(program.symbols.mutPtrSym, [.type(program.types.uint8Type)]))
        header.locals = [MIRLocal(type: .value(result), kind: .result, span: span),
                         MIRLocal(type: .value(pointer), kind: .temporary, span: span)]
        header.parameters = [MIRParameter(local: 1, byPointer: false)]
        for (index, parameter) in f.params.enumerated() {
            let type = concrete(parameter.type, arguments)
            let isPointer = byPointer(parameter.mode, declared: parameter.type, actual: type, result: result)
            let local = header.locals.count
            header.locals.append(MIRLocal(
                type: isPointer && parameter.mode != .sink ? .address(type, writable: parameter.mode == .inout) : .value(type),
                kind: .parameter(index), span: span))
            header.parameters.append(MIRParameter(local: local, byPointer: isPointer))
        }
        addCapabilities(substitutedRow(f.capabilities, arguments), to: &header, span: span)
        return header
    }
}
