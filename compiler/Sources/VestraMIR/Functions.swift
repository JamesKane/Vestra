import VestraCore
import VestraSema
import VestraSyntax

// Function values, closures, adapters, `dyn P` and capabilities
// (docs/09-backend.md §9.7).
extension FunctionBuilder {
    var pointerType: TypeID { types.intern(.nominal(symbols.mutPtrSym, [.type(types.uint8Type)])) }

    private func isNonescaping(_ type: TypeID) -> Bool {
        if case .function(_, _, let nonescaping, _, _, _, _, _) = types[type] { return nonescaping }
        return false
    }

    /// A function type that values are called through: not a bound.
    private func isValueType(_ type: TypeID) -> Bool {
        if case .function(let traits, _, let nonescaping, _, _, _, _, _) = types[type] {
            return nonescaping || !traits.isDisjoint(with: [.pointer, .named, .interrupt])
        }
        return false
    }

    private func isLinearSignature(_ type: TypeID) -> Bool {
        if case .function(let traits, _, _, _, _, _, _, _) = types[type] { return traits.contains(.linear) }
        return false
    }

    // MARK: - Conversions

    /// A function value or a `dyn P` made of the value of `expr`, then wrapped.
    mutating func lowerConverted(_ expr: ExprID, _ step: Coercion.Step, into destination: MIRPlace) throws {
        let span = ast.arena[expr].span
        var target = expectedTypes[expr] ?? concrete(program.lowering.conversions[file]![expr]!.target)
        var wrappers: [TypeID] = []
        while case .optional(let inner) = types[target] { wrappers.append(target); target = inner }
        var value = wrappers.isEmpty ? destination : .local(temporary(target, span))
        if isLiteralClosure(expr, target) {
            try lowerClosureLiteral(expr, into: value)
        } else if step == .formDyn {
            try formDyn(expr, target, into: value)
        } else {
            try functionValue(expr, target, into: value)
        }
        for type in wrappers.reversed() {
            let outer: MIRPlace = type == wrappers.first ? destination : .local(temporary(type, span))
            emit(.assign(outer, .aggregate(type, case: 1, [consumption(value)])), span)
            value = outer
        }
    }

    /// A closure written where a `nonescaping` value is expected is made to it.
    private func isLiteralClosure(_ expr: ExprID, _ target: TypeID) -> Bool {
        guard case .closure = ast.arena[expr].kind, isNonescaping(target) else { return false }
        return types.closureInfo(type(of: expr)) == nil
    }

    private mutating func formDyn(_ expr: ExprID, _ target: TypeID, into destination: MIRPlace) throws {
        let span = ast.arena[expr].span
        let source = type(of: expr)
        let data: MIRPlace
        if let place = try place(of: expr) {
            data = place
        } else {
            data = .local(temporary(source, span))
            try lowerUnwrapped(expr, into: data)
        }
        if case .dynBound = types[source] { return try otherView(of: data, source, as: target, into: destination, span) }
        emit(.assign(destination, .makeDyn(data: data, table: try lowering.table(source, target, span: span))), span)
    }

    /// The `dyn` view in `pair`, of type `source`, as one of type `target`: the
    /// same value, with the table that the old table names for it.
    mutating func otherView(
        of pair: MIRPlace, _ source: TypeID, as target: TypeID, into destination: MIRPlace, _ span: SourceSpan
    ) throws {
        guard let index = lowering.parentSlot(source, target) else {
            // Its table is the same where only a marker differs.
            if lowering.tableRequirements(source).map(\.symbol) == lowering.tableRequirements(target).map(\.symbol) {
                emit(.assign(destination, .reinterpret(.copy(pair), target)), span)
                return
            }
            throw Unlowered(span: span, what: "this `dyn` view of another `dyn` view")
        }
        let old = scratch(pointerType, span), table = scratch(pointerType, span)
        emit(.assign(.local(old), .use(.copy(pair.appending(.word(1))))), span)
        emit(.assign(.local(table), .tableSlot(.copy(.local(old)), index: index)), span)
        emit(.assign(destination, .reinterpret(.copy(pair), target)), span)
        emit(.assign(destination.appending(.word(1)), .use(.copy(.local(table)))), span)
    }

    /// The function `expr` names, if it names one.
    func namedSymbol(_ expr: ExprID) -> (SymbolID, FuncSymbol)? {
        if case .bracketApply(let base, _) = ast.arena[expr].kind { return namedSymbol(base) }
        var symbol: SymbolID? = nil
        switch program.lowering.members[file]?[expr] {
        case .staticMethod(let found), .moduleMember(let found): symbol = found
        default: if case .symbol(let found)? = program.lowering.names[file]?[expr] { symbol = found }
        }
        if let symbol, case .func(let f) = symbols[symbol] { return (symbol, f) }
        return nil
    }

    /// The value of a function type that the function `symbol` is.
    mutating func namedFunction(
        _ symbol: SymbolID, _ function: FuncSymbol, _ expr: ExprID, as target: TypeID, into destination: MIRPlace
    ) throws {
        let span = ast.arena[expr].span
        if function.isBuiltin { throw Unlowered(span: span, what: "`\(function.name)` as a value") }
        var found: MIRLowering.Arguments = [:]
        var written = program.lowering.instantiations[file]?[expr] ?? [:]
        if case .bracketApply(let base, _) = ast.arena[expr].kind {
            written.merge(program.lowering.instantiations[file]?[base] ?? [:]) { first, _ in first }
        }
        for (param, value) in written {
            if case .type(let given) = value { found[param] = .type(concrete(given)) }
            else { found[param] = program.rules.substitute(argument: value, with: arguments) }
        }
        if let owner = function.ownerType {
            guard lowering.genericParams(of: owner).isEmpty, case .struct = symbols[owner] else {
                throw Unlowered(span: span, what: "this function as a value")
            }
        }
        if !function.genericParams.allSatisfy({ found[$0.symbol] != nil }) {
            throw Unlowered(span: span, what: "a generic function as a value")
        }
        if isNonescaping(target) {
            let adapter = MIRLowering.Adapter(source: .function(symbol, found), shape: target, environment: true)
            emit(.assign(destination, .makeFunction(lowering.instance(.adapter(adapter), span: span), .none, captured: [])), span)
            return
        }
        let id = lowering.instance(.function(symbol, found), span: function.span)
        let shape = lowering.instance(.shape(target, environment: false), span: span)
        var code = id
        if !lowering.sameConvention(lowering.out.functions[id], lowering.out.functions[shape]) {
            let adapter = MIRLowering.Adapter(source: .function(symbol, found), shape: target, environment: false)
            code = lowering.instance(.adapter(adapter), span: span)
        }
        lowering.requireBudget(target, code, span)
        emit(.assign(destination, .functionAddress(code)), span)
    }

    /// The code of a closure type, and whether it is what values of `target` hold.
    mutating func closureCode(_ type: TypeID, environment: Bool, _ span: SourceSpan) throws -> InstanceID {
        guard let origin = lowering.closureOrigin(type) else { throw Unlowered(span: span, what: "this closure") }
        return lowering.instance(.closure(origin.file, origin.expr, origin.arguments, environment: environment), span: span)
    }

    private mutating func functionValue(_ expr: ExprID, _ target: TypeID, into destination: MIRPlace) throws {
        let span = ast.arena[expr].span
        if let (symbol, function) = namedSymbol(expr) {
            try namedFunction(symbol, function, expr, as: target, into: destination)
            return
        }
        let source = type(of: expr)
        var place: MIRPlace
        if let found = try self.place(of: expr) {
            place = found
        } else {
            place = .local(temporary(source, span))
            try lowerUnwrapped(expr, into: place)
        }
        if lowering.budget(of: target) != nil, types.closureInfo(source) == nil, case .function(let traits, _, _, _, _, _, _, _) = types[source],
           !traits.contains(.pointer), case .function(_, _, _, _, _, let row, _, _) = types[target],
           row.contains(where: { if case .nominal(let named, _) = types[$0.cap] { return named == symbols.builtinCapabilities["Suspend"] }; return false }) {
            // Which function it is, and so what it needs, is no longer known.
            lowering.diagnostics.error(
                .stackBudget, "this value does not say how much stack it needs: name the function itself where it becomes an `fn` with a budget (§12.7)", at: span)
        }
        let once = isLinearSignature(target)
        if let info = types.closureInfo(source) {
            if !isNonescaping(target) {
                // Only one with no captures is an `fn`.
                guard info.captures.isEmpty else { throw Unlowered(span: span, what: "this closure as an `fn`") }
                let code = try closureCode(source, environment: false, span)
                let shape = lowering.instance(.shape(target, environment: false), span: span)
                guard lowering.sameConvention(lowering.out.functions[code], lowering.out.functions[shape]) else {
                    throw Unlowered(span: span, what: "this closure as an `fn` of another row or error set")
                }
                lowering.requireBudget(target, code, span)
                emit(.assign(destination, .functionAddress(code)), span)
                return
            }
            var code = try closureCode(source, environment: true, span)
            let shape = lowering.instance(.shape(target, environment: true), span: span)
            let drops = once && !info.isLinear && properties.needsDrop(source)
            if drops || !lowering.sameConvention(lowering.out.functions[code], lowering.out.functions[shape]) {
                let adapter = MIRLowering.Adapter(source: .closure(source, drops: drops), shape: target, environment: true)
                code = lowering.instance(.adapter(adapter), span: span)
            }
            // What runs once takes the captures with it.
            let taken = once && (info.isLinear || drops)
            emit(.assign(destination, .makeFunction(code, taken ? .moved(place) : .place(place), captured: [])), span)
            return
        }
        guard isValueType(source) else { throw Unlowered(span: span, what: "this function value") }
        if !isNonescaping(target) {
            let from = lowering.instance(.shape(source, environment: false), span: span)
            let to = lowering.instance(.shape(target, environment: false), span: span)
            guard lowering.sameConvention(lowering.out.functions[from], lowering.out.functions[to]) else {
                throw Unlowered(span: span, what: "an `fn` of another row or error set")
            }
            emit(.assign(destination, .reinterpret(.copy(place), target)), span)
            return
        }
        if isNonescaping(source) {
            let from = lowering.instance(.shape(source, environment: true), span: span)
            let to = lowering.instance(.shape(target, environment: true), span: span)
            if lowering.sameConvention(lowering.out.functions[from], lowering.out.functions[to]) {
                let taken = isLinearSignature(source)
                emit(.assign(destination, .reinterpret(taken ? .move(place) : .copy(place), target)), span)
                return
            }
            let adapter = MIRLowering.Adapter(source: .value(source), shape: target, environment: true)
            let code = lowering.instance(.adapter(adapter), span: span)
            // The adapter reaches the value through its environment (§7.4).
            let captured = properties.isSuspendingValue(source) ? [place] : []
            emit(.assign(destination, .makeFunction(
                code, isLinearSignature(source) ? .moved(place) : .place(place), captured: captured)), span)
            return
        }
        let adapter = MIRLowering.Adapter(source: .pointer(source), shape: target, environment: true)
        let code = lowering.instance(.adapter(adapter), span: span)
        emit(.assign(destination, .makeFunction(code, .pointer(.copy(place)), captured: [])), span)
    }

    // MARK: - Closure literals

    /// The variable and the path from it that `expr` names.
    private func staticPath(_ expr: ExprID) -> (BindingID, [CaptureStep])? {
        switch ast.arena[expr].kind {
        case .ident:
            if case .local(let id)? = program.lowering.names[file]?[expr] { return (id, []) }
        case .selfLower:
            return (.receiver, [])
        case .member(let base, let name):
            if case .field(_, let index)? = program.lowering.members[file]?[expr], let inner = staticPath(base) {
                return (inner.0, inner.1 + [.field(name: name, index: index)])
            }
        case .bracketApply(let base, let args):
            if args.count == 1, let inner = staticPath(base), case .array = types[type(of: base)],
               case .arg(let written) = args[0].kind, case .intLiteral(let text) = ast.arena[written.expr].kind, let index = Int(text.filter { $0 != "_" }) {
                return (inner.0, inner.1 + [.element(index)])
            }
        default:
            break
        }
        return nil
    }

    /// The place of a part of a variable that is in scope.
    private mutating func partPlace(_ root: BindingID, _ path: [CaptureStep], _ name: String, _ span: SourceSpan) throws -> MIRPlace {
        var place: MIRPlace
        var rest = path[...]
        if let binding = names[root] ?? (root == .receiver ? receiver : nil) {
            place = bindingPlace(binding)
        } else if let held = capturedParts[root]?.first(where: { path.starts(with: $0.path) }) {
            // This function is itself a closure that holds only parts of it.
            place = bindingPlace(held.binding)
            rest = rest.dropFirst(held.path.count)
        } else {
            throw Unlowered(span: span, what: "capturing part of `\(name)`")
        }
        for step in rest {
            switch step {
            case .field(_, let index):
                if case .tuple = types[properties.type(of: place, in: f)] { place = place.appending(.tupleElement(index)) }
                else { place = place.appending(.field(index)) }
            case .element(let index):
                let word = types.intern(.primitive(.uint64))
                let at = scratch(word, span)
                emit(.assign(.local(at), .use(.constant(.int(UInt64(index), word)))), span)
                place = place.appending(.index(at))
            }
        }
        return place
    }

    /// Where `expr` is, if it names a part of a variable that a closure holds.
    mutating func capturedPlace(_ expr: ExprID) -> MIRPlace? {
        guard let (root, path) = staticPath(expr), let held = capturedParts[root] else { return nil }
        for one in held where path.starts(with: one.path) {
            var place = bindingPlace(one.binding)
            for step in path.dropFirst(one.path.count) {
                switch step {
                case .field(_, let index):
                    if case .tuple = types[properties.type(of: place, in: f)] { place = place.appending(.tupleElement(index)) }
                    else { place = place.appending(.field(index)) }
                case .element(let index):
                    let word = types.intern(.primitive(.uint64))
                    let at = scratch(word, f.span)
                    emit(.assign(.local(at), .use(.constant(.int(UInt64(index), word)))), f.span)
                    place = place.appending(.index(at))
                }
            }
            return place
        }
        return nil
    }

    private func bindingPlace(_ binding: Binding) -> MIRPlace {
        MIRPlace(binding.isAddress ? .pointee(binding.local) : .local(binding.local))
    }

    /// The place that a capture of an escaping closure takes its value from.
    private mutating func capturedSource(_ capture: ClosureCapture, _ root: BindingID, _ span: SourceSpan) throws -> MIRPlace {
        var place: MIRPlace
        var path = capture.path[...]
        if let binding = names[root] {
            place = bindingPlace(binding)
        } else if root == .receiver, let receiver {
            place = bindingPlace(receiver)
        } else if let held = capturedParts[root]?.first(where: { capture.path.starts(with: $0.path) }) {
            place = bindingPlace(held.binding)
            path = path.dropFirst(held.path.count)
        } else {
            throw Unlowered(span: span, what: "capturing `\(capture.name)`")
        }
        for step in path {
            switch step {
            case .field(_, let index):
                if case .tuple = types[properties.type(of: place, in: f)] { place = place.appending(.tupleElement(index)) }
                else { place = place.appending(.field(index)) }
            case .element(let index):
                let word = types.intern(.primitive(.uint64))
                let at = scratch(word, span)
                emit(.assign(.local(at), .use(.constant(.int(UInt64(index), word)))), span)
                place = place.appending(.index(at))
            }
        }
        return place
    }

    /// What a `nonescaping` closure's environment holds, in order: the receiver,
    /// the variables it names, and the capabilities its head captures.
    struct Environment {
        struct Item {
            enum Kind {
                case receiver
                case variable(BindingID)
                /// A part of a variable, where the writer holds no more of it.
                case part(BindingID, [CaptureStep])
                case capability(TypeID)
            }
            let kind: Kind
            /// What is stored: the value itself, or else its address.
            let isMoved: Bool
            let type: TypeID
        }
        var items: [Item] = []
    }

    mutating func lowerClosureLiteral(_ expr: ExprID, into destination: MIRPlace?) throws {
        let span = ast.arena[expr].span
        var type = self.type(of: expr)
        if let expected = expectedTypes[expr], isNonescaping(expected), types.closureInfo(type) == nil {
            type = expected
            lowering.literalSignatures[.init(file: file, expr: expr, arguments: arguments)] = expected
        }
        let captures = program.lowering.closureCaptures[file]?[expr] ?? []
        if let info = types.closureInfo(type) {
            // It holds its captures itself (§7.4).
            var parts: [Operand] = []
            for capture in info.captures {
                // It would be a field, which may not hold one (§7.4).
                guard !properties.isSuspendingValue(capture.type) else {
                    throw Unlowered(span: span, what: "a closure value that holds a suspending function value")
                }
                guard let root = captures.first(where: { $0.name == capture.name })?.root else {
                    throw Unlowered(span: span, what: "capturing `\(capture.name)`")
                }
                let source = try capturedSource(capture, root, span)
                let local = temporary(capture.type, span)
                emit(.assign(.local(local), .use(consumption(source))), span)
                parts.append(consumption(.local(local)))
            }
            if let destination { emit(.assign(destination, .aggregate(type, case: nil, parts)), span) }
            return
        }
        guard isValueType(type) else { throw Unlowered(span: span, what: "this closure") }
        if !isNonescaping(type) {
            let code = lowering.instance(.closure(file, expr, arguments, environment: false), span: span)
            lowering.requireBudget(type, code, span)
            if let destination { emit(.assign(destination, .functionAddress(code)), span) }
            return
        }
        let code = lowering.instance(.closure(file, expr, arguments, environment: true), span: span)
        let environment = try closureEnvironment(expr, span)
        var environmentPlace: MIRPlace? = nil
        var moves = false
        // The suspending function values that the body reaches, in the order
        // it binds them.
        var captured: [MIRPlace] = []
        let held = program.lowering.closureCaptures[file]?[expr] ?? []
        if !environment.items.isEmpty {
            let tuple = types.intern(.tuple(environment.items.map(\.type)))
            var parts: [Operand] = []
            for item in environment.items {
                let source: MIRPlace
                switch item.kind {
                case .receiver: source = bindingPlace(receiver!)
                case .variable(let root):
                    guard let binding = names[root] ?? (root == .receiver ? receiver : nil) else {
                        throw Unlowered(span: span, what: "this capture")
                    }
                    source = bindingPlace(binding)
                    if let capture = held.first(where: { $0.root == root }),
                       properties.isSuspendingValue(concrete(capture.type)) {
                        captured.append(source)
                    }
                case .part(let root, let path):
                    if !item.isMoved, let held = capturedParts[root]?.first(where: { $0.path == path }) {
                        source = bindingPlace(held.binding)
                    } else {
                        source = try partPlace(root, path, "a capture", span)
                    }
                case .capability(let capability):
                    guard let binding = capabilities[capability] else { throw Unlowered(span: span, what: "this capability") }
                    source = bindingPlace(binding)
                }
                if item.isMoved {
                    moves = true
                    let local = scratch(item.type, span)
                    emit(.assign(.local(local), .use(consumption(source))), span)
                    parts.append(consumption(.local(local)))
                } else {
                    let local = scratch(item.type, span)
                    emit(.assign(.local(local), .addressOf(source)), span)
                    parts.append(.copy(.local(local)))
                }
            }
            // What it owns goes with the function value, not with this frame.
            let local = scratch(tuple, span)
            emit(.assign(.local(local), .aggregate(tuple, case: nil, parts)), span)
            environmentPlace = .local(local)
        }
        guard let destination else { return }
        let made: FunctionEnvironment = environmentPlace.map { moves ? .moved($0) : .place($0) } ?? .none
        emit(.assign(destination, .makeFunction(code, made, captured: captured)), span)
    }

    /// The capabilities a closure holds, a row parameter being its entries.
    private func capturedCapabilities(_ expr: ExprID) -> [TypeID] {
        let captured = program.lowering.capturedRows[file]?[expr] ?? []
        return lowering.substitutedRow(captured.map { CapEntry(cap: $0, isInout: false) }, arguments).map(\.cap)
    }

    /// The same list is read where the closure is written and in its body.
    mutating func closureEnvironment(_ expr: ExprID, _ span: SourceSpan) throws -> Environment {
        var out = Environment()
        let signature = lowering.closureSignature(file, expr, arguments)
        let once = isLinearSignature(signature)
        let captures = program.lowering.closureCaptures[file]?[expr] ?? []
        // A closure that runs once may own `self`, as it may any variable (§7.4).
        let movesSelf = once && captures.contains { $0.root == .receiver && $0.isMoved }
        let key = MIRLowering.LiteralKey(file: file, expr: expr, arguments: arguments)
        let lendsSelf = receiver != nil && !movesSelf
        lowering.receiverPassed[MIRLowering.LiteralKey(file: file, expr: expr, arguments: arguments)] = lendsSelf
        if lendsSelf {
            out.items.append(.init(kind: .receiver, isMoved: false, type: pointerType))
        }
        for capture in captures {
            if capture.root == .receiver && lendsSelf { continue }
            if once && !capture.movedParts.isEmpty {
                var parts: [(path: [CaptureStep], type: TypeID, moved: Bool)] = []
                for path in capture.movedParts {
                    let type = properties.type(of: try partPlace(capture.root, path, capture.name, span), in: f)
                    out.items.append(.init(kind: .part(capture.root, path), isMoved: true, type: type))
                    parts.append((path, type, true))
                }
                for path in capture.borrowedParts {
                    let type = properties.type(of: try partPlace(capture.root, path, capture.name, span), in: f)
                    out.items.append(.init(kind: .part(capture.root, path), isMoved: false, type: pointerType))
                    parts.append((path, type, false))
                }
                lowering.closureParts[key, default: [:]][capture.root] = parts
            } else if once && capture.isMoved {
                out.items.append(.init(kind: .variable(capture.root), isMoved: true, type: concrete(capture.type)))
            } else if names[capture.root] == nil, let held = capturedParts[capture.root] {
                for one in held {
                    out.items.append(.init(kind: .part(capture.root, one.path), isMoved: false, type: pointerType))
                }
                lowering.closureParts[key, default: [:]][capture.root] = held.map {
                    ($0.path, properties.type(of: bindingPlace($0.binding), in: f), false)
                }
            } else {
                out.items.append(.init(kind: .variable(capture.root), isMoved: false, type: pointerType))
            }
        }
        for capability in capturedCapabilities(expr) {
            // A closure that suspends is given its own fiber's word (§12.7).
            if !lowering.isErased(capability) && !lowering.isSuspend(capability) {
                out.items.append(.init(kind: .capability(capability), isMoved: false, type: pointerType))
            }
        }
        return out
    }

    // MARK: - Closure bodies

    mutating func lowerClosure(_ expr: ExprID, _ outer: FunctionBuilder.Outer) throws -> MIRFunction {
        guard case .closure(_, _, let body) = ast.arena[expr].kind else { return f }
        let span = body.span
        let signature = lowering.closureSignature(file, expr, arguments)
        guard let shape = lowering.functionShape(signature) else { throw Unlowered(span: span, what: "this closure") }
        open(span)
        if let parts = properties.result(f.result), isThrowing(signature) { throwing = parts }
        var parameters = f.parameters[...]
        let row = lowering.passed(shape.row)
        for (entry, parameter) in zip(row, f.parameters.suffix(row.count)) { capabilities[entry.cap] = bind(parameter) }
        parameters = parameters.dropLast(row.count)
        var environment: LocalID? = nil
        if parameters.count > shape.parameters.count {
            environment = parameters.removeFirst().local
        }
        if let environment { try bindEnvironment(expr, environment, outer, span) }
        for (index, parameter) in parameters.enumerated() {
            names[.closureParameter(expr, index)] = bind(parameter)
            if shape.parameters[index].mode == .sink { declare(parameter.local) }
        }
        try finish(body, span)
        return f
    }

    private func isThrowing(_ type: TypeID) -> Bool {
        if case .function(_, _, _, _, _, _, let thrown, _) = types[type] { return thrown != nil }
        return false
    }

    /// What the function that wrote a closure knows of it, which its body needs.
    struct Outer {
        var hasReceiver: Bool
    }

    private mutating func bindEnvironment(_ expr: ExprID, _ environment: LocalID, _ outer: Outer, _ span: SourceSpan) throws {
        let captures = program.lowering.closureCaptures[file]?[expr] ?? []
        let written = concrete(program.exprTypes[file]?[expr] ?? types.unitType)
        func address(_ type: TypeID, _ rvalue: Rvalue) -> Binding {
            let local = newLocal(.address(type, writable: true), .temporary, span)
            emit(.assign(.local(local), rvalue), span)
            return Binding(local: local, isAddress: true)
        }
        if let info = types.closureInfo(written) {
            guard !info.captures.isEmpty else { return }
            let held = address(written, .reinterpret(.copy(.local(environment)), written))
            // In the order the body first names them, which is destroyed last.
            for index in lowering.captureOrder(written) {
                let capture = info.captures[index]
                guard let found = captures.first(where: { $0.name == capture.name }) else {
                    throw Unlowered(span: span, what: "capturing `\(capture.name)`")
                }
                let part = MIRPlace(.pointee(held.local), [.tupleElement(index)])
                var binding: Binding
                guard !properties.isSuspendingValue(capture.type) else {
                    throw Unlowered(span: span, what: "a closure value that holds a suspending function value")
                }
                if info.isLinear {
                    // Each capture of a closure that runs once is a local of its own.
                    let local = newLocal(.value(capture.type), .binding(capture.name), span)
                    emit(.assign(.local(local), .use(.move(part))), span)
                    declare(local)
                    binding = Binding(local: local, isAddress: false)
                    if !capture.path.isEmpty { throw Unlowered(span: span, what: "part of a capture") }
                } else {
                    binding = address(capture.type, .addressOf(part))
                }
                if capture.path.isEmpty && found.root == .receiver { receiver = binding }
                else if capture.path.isEmpty { names[found.root] = binding }
                else { capturedParts[found.root, default: []].append((capture.path, binding)) }
            }
            return
        }
        // The borrowed addresses are in the frame that wrote the closure.
        var items: [(Environment.Item.Kind, Bool, TypeID)] = []
        let parts = lowering.closureParts[MIRLowering.LiteralKey(file: file, expr: expr, arguments: arguments)] ?? [:]
        var partTypes: [(type: TypeID, moved: Bool)] = []
        // As the writer had it, which may hold no `self` though its method does.
        let passed = lowering.receiverPassed[MIRLowering.LiteralKey(file: file, expr: expr, arguments: arguments)]
            ?? outer.hasReceiver
        if passed { items.append((.receiver, false, pointerType)) }
        let once = isLinearSignature(written)
        for capture in captures where !(capture.root == .receiver && passed) {
            if let held = parts[capture.root] {
                for one in held {
                    items.append((.part(capture.root, one.path), one.moved, one.moved ? one.type : pointerType))
                    partTypes.append((one.type, one.moved))
                }
                continue
            }
            items.append((.variable(capture.root), once && capture.isMoved,
                          once && capture.isMoved ? concrete(capture.type) : pointerType))
        }
        for capability in capturedCapabilities(expr) {
            if !lowering.isErased(capability) && !lowering.isSuspend(capability) {
                items.append((.capability(capability), false, pointerType))
            }
        }
        guard !items.isEmpty else { return }
        let tuple = types.intern(.tuple(items.map(\.2)))
        let held = address(tuple, .reinterpret(.copy(.local(environment)), tuple))
        for (index, (kind, moved, type)) in items.enumerated() {
            let part = MIRPlace(.pointee(held.local), [.tupleElement(index)])
            switch kind {
            case .receiver:
                guard case .nominal = types[outerReceiverType] else { throw Unlowered(span: span, what: "`self` here") }
                receiver = address(outerReceiverType, .reinterpret(.copy(part), outerReceiverType))
            case .variable(let root):
                guard let capture = captures.first(where: { $0.root == root }) else { continue }
                if moved {
                    let local = newLocal(.value(type), .binding(capture.name), span)
                    emit(.assign(.local(local), .use(.move(part))), span)
                    declare(local)
                    names[root] = Binding(local: local, isAddress: false)
                    if root == .receiver { receiver = names[root] }
                } else {
                    names[root] = address(concrete(capture.type), .reinterpret(.copy(part), concrete(capture.type)))
                }
                if properties.isSuspendingValue(concrete(capture.type)) {
                    f.capturedNeeds.append(names[root]!.local)
                }
            case .part(let root, let path):
                let (type, moved) = partTypes.removeFirst()
                if moved {
                    let name = captures.first { $0.root == root }?.name ?? "part"
                    let local = newLocal(.value(type), .binding(name), span)
                    emit(.assign(.local(local), .use(.move(part))), span)
                    declare(local)
                    capturedParts[root, default: []].append((path, Binding(local: local, isAddress: false)))
                } else {
                    capturedParts[root, default: []].append((path, address(type, .reinterpret(.copy(part), type))))
                }
            case .capability(let capability):
                capabilities[capability] = address(lowering.capabilityValueType(capability), .reinterpret(.copy(part), lowering.capabilityValueType(capability)))
            }
        }
    }

    // MARK: - Calls through values

    mutating func capabilityArguments(_ row: [CapEntry], _ span: SourceSpan) throws -> [Operand] {
        return try row.map { entry in
            guard let binding = capabilities[entry.cap] else {
                throw Unlowered(span: span, what: "the capability `\(types.format(entry.cap, symbols: symbols))` here")
            }
            return .copy(bindingPlace(binding))
        }
    }

    /// The arguments for the parameters of `header` after `skip`, as the modes say.
    private mutating func valueArguments(
        _ modes: [ParamMode], _ header: MIRFunction, skip: Int, _ info: CallInfo, _ args: [CallArg], row: [CapEntry],
        _ span: SourceSpan
    ) throws -> [Operand] {
        var operands: [Operand] = []
        let writes = mayWrite(args, receiver: nil, inoutReceiver: false, row: row)
        for (index, source) in info.parameters.enumerated() {
            guard case .written(let position) = source, index < modes.count else {
                throw Unlowered(span: span, what: "this argument")
            }
            let parameter = header.parameters[skip + index]
            operands.append(try copying(writes && program.copiedArguments.contains(Written(args[position].span, in: file))) {
                try $0.argument(
                    args[position].expr, mode: modes[index], byPointer: parameter.byPointer,
                    expected: header.locals[parameter.local].type.type)
            })
        }
        return operands
    }

    mutating func lowerValueCall(
        _ expr: ExprID, named: ExprID, info: CallInfo, args: [CallArg], into destination: MIRPlace?
    ) throws {
        let span = ast.arena[expr].span
        var callee = named
        if case .value = info.callee, case .call(let written, _) = ast.arena[expr].kind { callee = written }
        let type = self.type(of: callee)
        // A function named and called at once, such as `T.make` of a `fn` field, is a value too.
        let place = try materialize(callee)
        try call(place, type, expr, info: info, args: args, into: destination, span)
    }

    private mutating func call(
        _ place: MIRPlace, _ type: TypeID, _ expr: ExprID, info: CallInfo, args: [CallArg],
        into destination: MIRPlace?, _ span: SourceSpan
    ) throws {
        if let closure = types.closureInfo(type) {
            guard let shape = lowering.functionShape(closure.signature) else { throw Unlowered(span: span, what: "this call") }
            let code = try closureCode(type, environment: true, span)
            let header = lowering.out.functions[code]
            let pointer = scratch(pointerType, span)
            emit(.assign(.local(pointer), .addressOf(place)), span)
            var operands: [Operand] = [.copy(.local(pointer))]
            operands += try valueArguments(shape.parameters.map(\.mode), header, skip: 1, info, args, row: shape.row, span)
            operands += try capabilityArguments(lowering.passed(shape.row), span)
            var made = Call(callee: code, arguments: operands)
            if closure.isLinear { made.consumed = place }
            finishCall(made, header, expr, into: destination, span)
            return
        }
        guard isValueType(type), let shape = lowering.functionShape(type) else {
            throw Unlowered(span: span, what: "this call of a value")
        }
        let environment = isNonescaping(type)
        let id = lowering.instance(.shape(type, environment: environment), span: span)
        let header = lowering.out.functions[id]
        var operands: [Operand] = []
        let code: Operand
        if environment {
            code = .copy(place.appending(.word(0)))
            let data = scratch(pointerType, span)
            emit(.assign(.local(data), .use(.copy(place.appending(.word(1))))), span)
            operands.append(.copy(.local(data)))
        } else {
            code = .copy(place)
        }
        let held = scratch(pointerType, span)
        emit(.assign(.local(held), .reinterpret(code, pointerType)), span)
        operands += try valueArguments(shape.parameters.map(\.mode), header, skip: environment ? 1 : 0, info, args, row: shape.row, span)
        operands += try capabilityArguments(lowering.passed(shape.row), span)
        var made = Call(callee: id, arguments: operands)
        made.code = .copy(.local(held))
        if environment { made.value = place }
        if isLinearSignature(type) { made.consumed = place }
        finishCall(made, header, expr, into: destination, span)
    }

    // MARK: - Calls through a table

    /// A requirement called on a `dyn P`, or on a protocol capability.
    mutating func lowerDynamicCall(
        _ expr: ExprID, _ symbol: SymbolID, _ function: FuncSymbol, _ info: CallInfo, base: ExprID,
        args: [CallArg], into destination: MIRPlace?
    ) throws -> Bool {
        guard let owner = function.ownerType, case .protocol = symbols[owner], !function.isStatic else { return false }
        var receiver = type(of: base)
        if case .capability(let named)? = program.lowering.names[file]?[base] {
            receiver = lowering.capabilityValueType(concrete(named))
        }
        guard case .dynBound = types[receiver] else { return false }
        let span = ast.arena[expr].span
        let requirements = lowering.tableRequirements(receiver)
        guard let index = requirements.firstIndex(where: { $0.symbol == symbol }) else {
            throw Unlowered(span: span, what: "this method through `dyn`")
        }
        let id = lowering.instance(.requirement(symbol, receiver), span: span)
        let header = lowering.out.functions[id]
        let pair = try materialize(base)
        let data = scratch(pointerType, span), table = scratch(pointerType, span), method = scratch(pointerType, span)
        emit(.assign(.local(data), .use(.copy(pair.appending(.word(0))))), span)
        emit(.assign(.local(table), .use(.copy(pair.appending(.word(1))))), span)
        emit(.assign(.local(method), .tableSlot(.copy(.local(table)), index: index)), span)
        var operands: [Operand] = [.copy(.local(data))]
        let row = lowering.passed(lowering.substitutedRow(function.capabilities, lowering.requirementArguments(symbol, receiver)))
        let writes = mayWrite(args, receiver: base, inoutReceiver: function.receiverMode == .inout, row: row)
        for (position, source) in info.parameters.enumerated() {
            guard case .written(let written) = source else { throw Unlowered(span: span, what: "a default through `dyn`") }
            let parameter = header.parameters[position + 1]
            operands.append(try copying(writes && program.copiedArguments.contains(Written(args[written].span, in: file))) {
                try $0.argument(
                    args[written].expr, mode: function.params[position].mode, byPointer: parameter.byPointer,
                    expected: header.locals[parameter.local].type.type)
            })
        }
        operands += try capabilityArguments(row, span)
        var made = Call(callee: id, arguments: operands)
        made.code = .copy(.local(method))
        finishCall(made, header, expr, into: destination, span)
        return true
    }

    // MARK: - `mapError`

    mutating func lowerMapError(_ expr: ExprID, base: ExprID, args: [CallArg], into destination: MIRPlace?) throws {
        let span = ast.arena[expr].span
        let from = type(of: base), to = type(of: expr)
        guard args.count == 1, let had = properties.result(from), let wanted = properties.result(to) else {
            throw Unlowered(span: span, what: "`mapError` of this")
        }
        let subject = temporary(from, span)
        try lower(base, into: .local(subject))
        // The closure, or a function value, is formed before the `Result` is opened.
        let transform = args[0].expr
        var function = try materialize(transform)
        var type = properties.type(of: function, in: f)
        if isNonescaping(type) || types.closureInfo(type) != nil || isValueType(type) {} else {
            throw Unlowered(span: span, what: "`mapError` of this function")
        }
        if had.error == types.neverType { throw Unlowered(span: span, what: "`mapError` of an empty error set") }
        let result = destination ?? .local(temporary(to, span))
        let tag = scratch(types.intType, span)
        emit(.assign(.local(tag), .discriminant(.local(subject))), span)
        let ok = newBlock(span), bad = newBlock(span), after = newBlock(span)
        terminate(.switchInt(.copy(.local(tag)), [(0 as Tag, ok)], otherwise: bad))
        func take(_ builder: inout FunctionBuilder, _ index: Int) -> Operand {
            if builder.properties.needsDrop(from) { builder.emit(.dissolve(.local(subject)), span) }
            return builder.consumption(MIRPlace(.local(subject), [.payload(case: index, field: 0)]))
        }
        current = ok
        emit(.assign(result, .aggregate(to, case: 0, [take(&self, 0)])), span)
        terminate(.goto(after))
        current = bad
        try scoped(block: false, span) { b in
            let error = b.temporary(had.error, span)
            b.emit(.assign(.local(error), .use(take(&b, 1))), span)
            let mapped = b.temporary(wanted.error, span)
            try b.apply(&function, &type, error, had.error, into: .local(mapped), span)
            b.emit(.assign(result, .aggregate(to, case: 1, [b.consumption(.local(mapped))])), span)
        }
        go(to: after)
    }

    // MARK: - `withElement` and `withMutElement`

    mutating func lowerWithElement(
        _ expr: ExprID, base: ExprID, args: [CallArg], mutable: Bool, into destination: MIRPlace?
    ) throws {
        let span = ast.arena[expr].span
        let from = type(of: base), to = type(of: expr)
        let label = mutable ? "withMutElement" : "withElement"
        guard args.count == 2, let view = properties.span(from) else {
            throw Unlowered(span: span, what: "`\(label)` of this")
        }
        let place = try materialize(base)
        let index = try indexValue(args[0].expr)
        var function = try materialize(args[1].expr)
        var fnType = properties.type(of: function, in: f)
        if isNonescaping(fnType) || types.closureInfo(fnType) != nil || isValueType(fnType) {} else {
            throw Unlowered(span: span, what: "`\(label)` of this function")
        }
        let thrownParts = properties.result(to)
        let optionalType: TypeID
        if let thrownParts {
            guard case .optional = types[thrownParts.ok] else {
                throw Unlowered(span: span, what: "`\(label)` result")
            }
            optionalType = thrownParts.ok
        } else {
            guard case .optional = types[to] else {
                throw Unlowered(span: span, what: "`\(label)` result")
            }
            optionalType = to
        }
        let result = destination ?? .local(temporary(to, span))
        let inside = scratch(types.boolType, span)
        emit(.assign(.local(inside), .binary(.lt, .copy(.local(index)), count(of: place, span), mode: .wrapping)), span)
        let some = newBlock(span), none = newBlock(span), after = newBlock(span)
        terminate(.branch(.copy(.local(inside)), then: some, else: none))

        // Out of bounds -> `nil` (or `.ok(nil)` when throwing).
        current = none
        if thrownParts != nil {
            let empty = temporary(optionalType, span)
            emit(.assign(.local(empty), .aggregate(optionalType, case: 0, [])), span)
            emit(.assign(result, .aggregate(to, case: 0, [consumption(.local(empty))])), span)
        } else {
            emit(.assign(result, .aggregate(to, case: 0, [])), span)
        }
        terminate(.goto(after))

        // In bounds -> invoke `f` with the element place.
        current = some
        try scoped(block: false, span) { b in
            let element = b.data(of: place, element: view.element, span).appending(.element(index))
            let (call, header) = try b.prepareApply(&function, &fnType, elementPlace: element, writable: mutable, span)
            if thrownParts != nil {
                let raw = b.temporary(header.result, span)
                b.emit(.call(call, destination: .local(raw)), span)
                let tag = b.scratch(b.types.intType, span)
                b.emit(.assign(.local(tag), .discriminant(.local(raw))), span)
                let okBlock = b.newBlock(span), errBlock = b.newBlock(span), merge = b.newBlock(span)
                b.terminate(.switchInt(.copy(.local(tag)), [(0 as Tag, okBlock)], otherwise: errBlock))
                let innerParts = b.properties.result(header.result)
                let dissolveRaw = b.properties.needsDrop(header.result) || b.properties.isLinear(header.result)
                b.current = okBlock
                if innerParts?.ok == b.types.neverType {
                    b.cut(.unreachable, span)
                } else {
                    if dissolveRaw { b.emit(.dissolve(.local(raw)), span) }
                    let okValue: Operand = (innerParts?.ok == b.types.unitType)
                        ? .constant(.unit)
                        : b.consumption(MIRPlace(.local(raw), [.payload(case: 0, field: 0)]))
                    let wrapped = b.temporary(optionalType, span)
                    b.emit(.assign(.local(wrapped), .aggregate(optionalType, case: 1, [okValue])), span)
                    b.emit(.assign(result, .aggregate(to, case: 0, [b.consumption(.local(wrapped))])), span)
                    b.terminate(.goto(merge))
                }
                b.current = errBlock
                if dissolveRaw { b.emit(.dissolve(.local(raw)), span) }
                let errValue = b.consumption(MIRPlace(.local(raw), [.payload(case: 1, field: 0)]))
                b.emit(.assign(result, .aggregate(to, case: 1, [errValue])), span)
                b.terminate(.goto(merge))
                b.current = merge
            } else if header.returnsNever {
                b.emit(.call(call, destination: nil), span)
                b.cut(.unreachable, span)
                return
            } else if header.result == b.types.unitType {
                b.emit(.call(call, destination: nil), span)
                b.emit(.assign(result, .aggregate(to, case: 1, [.constant(.unit)])), span)
            } else if let innerParts = b.properties.result(header.result), innerParts.error == b.types.neverType,
                      case .optional(let inner) = b.types[to], inner == innerParts.ok {
                let raw = b.temporary(header.result, span)
                b.emit(.call(call, destination: .local(raw)), span)
                let val: Operand
                if inner == b.types.unitType {
                    val = .constant(.unit)
                } else {
                    let unpacked = b.temporary(inner, span)
                    b.emit(.assign(.local(unpacked), .reinterpret(b.consumption(.local(raw)), inner)), span)
                    val = b.consumption(.local(unpacked))
                }
                b.emit(.assign(result, .aggregate(to, case: 1, [val])), span)
            } else {
                let got = b.temporary(header.result, span)
                b.emit(.call(call, destination: .local(got)), span)
                b.emit(.assign(result, .aggregate(to, case: 1, [b.consumption(.local(got))])), span)
            }
        }
        go(to: after)
        current = after
    }

    private mutating func prepareApply(
        _ place: inout MIRPlace, _ type: inout TypeID, elementPlace: MIRPlace, writable: Bool, _ span: SourceSpan
    ) throws -> (Call, MIRFunction) {
        let signature = types.closureInfo(type)?.signature ?? type
        guard let shape = lowering.functionShape(signature), shape.parameters.count == 1 else {
            throw Unlowered(span: span, what: "this function")
        }
        let id: InstanceID
        var operands: [Operand] = []
        var code: Operand? = nil
        var linear = false
        if let closure = types.closureInfo(type) {
            id = try closureCode(type, environment: true, span)
            let pointer = scratch(pointerType, span)
            emit(.assign(.local(pointer), .addressOf(place)), span)
            operands.append(.copy(.local(pointer)))
            linear = closure.isLinear
        } else {
            let environment = isNonescaping(type)
            id = lowering.instance(.shape(type, environment: environment), span: span)
            let held = scratch(pointerType, span)
            if environment {
                let data = scratch(pointerType, span)
                emit(.assign(.local(data), .use(.copy(place.appending(.word(1))))), span)
                operands.append(.copy(.local(data)))
                emit(.assign(.local(held), .use(.copy(place.appending(.word(0))))), span)
            } else {
                emit(.assign(.local(held), .reinterpret(.copy(place), pointerType)), span)
            }
            code = .copy(.local(held))
            linear = isLinearSignature(type)
        }
        let header = lowering.out.functions[id]
        let parameter = header.parameters[operands.count]
        if parameter.byPointer && shape.parameters[0].mode != .sink {
            operands.append(.copy(.local(addressTemporary(elementPlace, writable: writable, span))))
        } else {
            let local = scratch(shape.parameters[0].type, span)
            emit(.assign(.local(local), .use(.copy(elementPlace))), span)
            operands.append(.copy(.local(local)))
        }
        operands += try capabilityArguments(lowering.passed(shape.row), span)
        var made = Call(callee: id, arguments: operands)
        made.code = code
        if code != nil && isNonescaping(type) { made.value = place }
        if linear { made.consumed = place }
        return (made, header)
    }

    /// `function(argument)`, the argument being a local that may be given away.
    private mutating func apply(
        _ place: inout MIRPlace, _ type: inout TypeID, _ argument: LocalID, _ argumentType: TypeID,
        into destination: MIRPlace, _ span: SourceSpan
    ) throws {
        let signature = types.closureInfo(type)?.signature ?? type
        guard let shape = lowering.functionShape(signature), shape.parameters.count == 1 else {
            throw Unlowered(span: span, what: "this function")
        }
        let id: InstanceID
        var operands: [Operand] = []
        var code: Operand? = nil
        var linear = false
        if let closure = types.closureInfo(type) {
            id = try closureCode(type, environment: true, span)
            let pointer = scratch(pointerType, span)
            emit(.assign(.local(pointer), .addressOf(place)), span)
            operands.append(.copy(.local(pointer)))
            linear = closure.isLinear
        } else {
            let environment = isNonescaping(type)
            id = lowering.instance(.shape(type, environment: environment), span: span)
            let held = scratch(pointerType, span)
            if environment {
                let data = scratch(pointerType, span)
                emit(.assign(.local(data), .use(.copy(place.appending(.word(1))))), span)
                operands.append(.copy(.local(data)))
                emit(.assign(.local(held), .use(.copy(place.appending(.word(0))))), span)
            } else {
                emit(.assign(.local(held), .reinterpret(.copy(place), pointerType)), span)
            }
            code = .copy(.local(held))
            linear = isLinearSignature(type)
        }
        let header = lowering.out.functions[id]
        let parameter = header.parameters[operands.count]
        if parameter.byPointer && shape.parameters[0].mode != .sink {
            operands.append(.copy(.local(addressTemporary(.local(argument), writable: false, span))))
        } else {
            operands.append(shape.parameters[0].mode == .sink ? consumption(.local(argument)) : .copy(.local(argument)))
        }
        operands += try capabilityArguments(lowering.passed(shape.row), span)
        var made = Call(callee: id, arguments: operands)
        made.code = code
        if code != nil && isNonescaping(type) { made.value = place }
        if linear { made.consumed = place }
        emitCall(made, header, into: destination, span)
    }
}

extension MIRLowering {
    func lowerClosureBody(_ file: FileID, _ expr: ExprID, _ id: InstanceID, _ arguments: Arguments) throws {
        var builder = FunctionBuilder(lowering: self, function: out.functions[id], file: file, arguments: arguments)
        let outer = closureOuter(file, expr)
        builder.outerReceiverType = outer.receiver.map { concrete($0, arguments) } ?? program.types.unitType
        out.functions[id] = try builder.lowerClosure(expr, FunctionBuilder.Outer(hasReceiver: outer.receiver != nil))
    }

    /// The type of `self` where a closure is written, if it is in a method.
    private func closureOuter(_ file: FileID, _ expr: ExprID) -> (receiver: TypeID?, Void) {
        guard let ast = program.asts[file] else { return (nil, ()) }
        let at = ast.arena[expr].span
        for (symbol, body) in bodies where body.file == file {
            if let block = body.decl.body, block.span.start <= at.start, at.end <= block.span.end,
               case .func(let f) = program.symbols[symbol] {
                return (receiver(of: f, symbol)?.type, ())
            }
        }
        for (owner, body) in deinits where body.file == file {
            if body.body.span.start <= at.start, at.end <= body.body.span.end { return (selfType(of: owner, [:]), ()) }
        }
        return (nil, ())
    }

    // MARK: - Adapters and method tables

    func lowerAdapter(_ adapter: Adapter, _ id: InstanceID) throws {
        let file = program.fileOrder[0]
        var builder = FunctionBuilder(lowering: self, function: out.functions[id], file: file, arguments: [:])
        out.functions[id] = try builder.lowerAdapter(adapter)
    }

    func lowerWitness(_ witness: Witness, _ id: InstanceID) throws {
        let file = program.fileOrder[0]
        var builder = FunctionBuilder(lowering: self, function: out.functions[id], file: file, arguments: witness.arguments)
        out.functions[id] = try builder.lowerWitness(witness)
    }

    /// The table of the methods that values of `type` have as `dynType`.
    func table(_ type: TypeID, _ dynType: TypeID, span: SourceSpan) throws -> Int {
        let key = TableKey(type: type, dynType: dynType)
        if let known = tableIDs[key] { return known }
        let id = out.witnessTables.count
        tableIDs[key] = id
        out.witnessTables.append(MIRWitnessTable(symbolName: "_Vtable.\(id)"))
        var methods: [InstanceID] = []
        for (protocolType, requirement) in tableRequirements(dynType) {
            guard case .func(let function) = program.symbols[requirement], case .nominal(let proto, _) = program.types[protocolType],
                  function.genericParams.isEmpty else {
                throw Unlowered(span: span, what: "this method table")
            }
            let found = parameters(of: proto, in: dynType)
            let target = try implementation(of: requirement, function, protocol: proto, for: type, found, span)
            let witness = Witness(
                requirement: requirement, dynType: dynType, symbol: target.symbol, arguments: target.arguments, receiver: type)
            let method = instance(.witness(witness), span: span)
            // What is in the slot is what a call through it runs (§12.7).
            if let bytes = function.stackBudget, out.functions[method].suspendLocal != nil,
               case .func(let chosen) = program.symbols[target.symbol] {
                out.budgets.append(BudgetCheck(instance: method, bytes: bytes, span: chosen.span))
            }
            methods.append(method)
        }
        out.witnessTables[id].methods = methods
        out.witnessTables[id].parents = try tableParents(dynType).map { try table(type, $0, span: span) }
        return id
    }
}

extension FunctionBuilder {
    /// Passes on the parameters of `f` from `first`, as `callee` takes them.
    private mutating func forward(
        _ first: Int, _ count: Int, to callee: MIRFunction, from position: Int, modes: [ParamMode], _ span: SourceSpan
    ) -> [Operand] {
        (0..<count).map { index in
            let mine = f.parameters[first + index].local
            let theirs = callee.parameters[position + index].byPointer
            var place = MIRPlace.local(mine)
            if case .address = f.locals[mine].type {
                if theirs { return .copy(place) }
                place = MIRPlace(.pointee(mine))
            }
            return modes[index] == .sink ? consumption(place) : .copy(place)
        }
    }

    private func modes(of header: MIRFunction, _ shape: MIRLowering.FunctionShape) -> [ParamMode] {
        shape.parameters.map(\.mode)
    }

    /// The capabilities of `row`, from those this function is given.
    mutating func takeCapabilities(_ row: [CapEntry]) {
        let mine = lowering.passed(row)
        for (entry, parameter) in zip(mine, f.parameters.suffix(mine.count)) { capabilities[entry.cap] = bind(parameter) }
    }

    /// Returns what `call` gives, rebuilt where its error set is the smaller.
    mutating func forwardResult(_ call: Call, _ callee: MIRFunction, _ span: SourceSpan) throws {
        if callee.returnsNever {
            emit(.call(call, destination: nil), span)
            terminate(.unreachable, span)
            return
        }
        if callee.result == f.result {
            emit(.call(call, destination: f.result == types.unitType ? nil : .local(0)), span)
        } else {
            guard let wanted = properties.result(f.result) else { throw Unlowered(span: span, what: "this adapter") }
            let made = temporary(callee.result, span)
            emit(.call(call, destination: .local(made)), span)
            guard let had = properties.result(callee.result), had.error != types.neverType else {
                // It cannot fail.
                let value = properties.result(callee.result).map { _ in MIRPlace.local(made) } ?? .local(made)
                guard properties.result(callee.result) == nil else { throw Unlowered(span: span, what: "this adapter") }
                let operand: Operand = callee.result == types.unitType ? .constant(.unit) : consumption(value)
                emit(.assign(.local(0), .aggregate(f.result, case: 0, [operand])), span)
                try leave(to: 0, span)
                terminate(.returnNormally, span)
                return
            }
            let tag = scratch(types.intType, span)
            emit(.assign(.local(tag), .discriminant(.local(made))), span)
            let ok = newBlock(span), bad = newBlock(span), after = newBlock(span)
            terminate(.switchInt(.copy(.local(tag)), [(0 as Tag, ok)], otherwise: bad))
            current = ok
            if properties.needsDrop(callee.result) || properties.isLinear(callee.result) { emit(.dissolve(.local(made)), span) }
            let value: Operand = had.ok == types.unitType ? .constant(.unit)
                : consumption(MIRPlace(.local(made), [.payload(case: 0, field: 0)]))
            emit(.assign(.local(0), .aggregate(f.result, case: 0, [value])), span)
            terminate(.goto(after))
            current = bad
            if properties.needsDrop(callee.result) || properties.isLinear(callee.result) { emit(.dissolve(.local(made)), span) }
            let error = newLocal(.value(had.error), .temporary, span)
            emit(.assign(.local(error), .use(consumption(MIRPlace(.local(made), [.payload(case: 1, field: 0)])))), span)
            let converted = newLocal(.value(wanted.error), .temporary, span)
            convertError(error, to: wanted.error, into: .local(converted), span)
            emit(.assign(.local(0), .aggregate(f.result, case: 1, [consumption(.local(converted))])), span)
            terminate(.goto(after))
            current = after
        }
        try leave(to: 0, span)
        terminate(.returnNormally, span)
    }

    mutating func lowerAdapter(_ adapter: MIRLowering.Adapter) throws -> MIRFunction {
        let span = f.span
        guard let shape = lowering.functionShape(adapter.shape) else { throw Unlowered(span: span, what: "this adapter") }
        open(span)
        takeCapabilities(shape.row)
        let first = adapter.environment ? 1 : 0
        let count = shape.parameters.count
        let modes = shape.parameters.map(\.mode)
        for index in 0..<count where modes[index] == .sink { declare(f.parameters[first + index].local) }
        var operands: [Operand] = []
        let callee: InstanceID
        var code: Operand? = nil
        var value: MIRPlace? = nil
        var row: [CapEntry] = []
        var position = 0
        var after: MIRPlace? = nil
        switch adapter.source {
        case .function(let symbol, let arguments):
            guard case .func(let function) = symbols[symbol] else { throw Unlowered(span: span, what: "this adapter") }
            callee = lowering.instance(.function(symbol, arguments), span: function.span)
            row = lowering.substitutedRow(function.capabilities, arguments)
        case .closure(let type, let drops):
            guard let info = types.closureInfo(type), let inner = lowering.functionShape(info.signature) else {
                throw Unlowered(span: span, what: "this adapter")
            }
            callee = try closureCode(type, environment: true, span)
            row = inner.row
            operands.append(.copy(.local(f.parameters[0].local)))
            position = 1
            if drops {
                let held = newLocal(.address(type, writable: true), .temporary, span)
                emit(.assign(.local(held), .reinterpret(.copy(.local(f.parameters[0].local)), type)), span)
                after = MIRPlace(.pointee(held))
            }
        case .value(let type):
            guard let inner = lowering.functionShape(type) else { throw Unlowered(span: span, what: "this adapter") }
            callee = lowering.instance(.shape(type, environment: true), span: span)
            row = inner.row
            let held = newLocal(.address(type, writable: false), .temporary, span)
            emit(.assign(.local(held), .reinterpret(.copy(.local(f.parameters[0].local)), type)), span)
            let data = scratch(pointerType, span), pointer = scratch(pointerType, span)
            emit(.assign(.local(data), .use(.copy(MIRPlace(.pointee(held), [.word(1)])))), span)
            emit(.assign(.local(pointer), .use(.copy(MIRPlace(.pointee(held), [.word(0)])))), span)
            operands.append(.copy(.local(data)))
            code = .copy(.local(pointer))
            position = 1
            value = MIRPlace(.pointee(held))
            if properties.isSuspendingValue(type) { f.capturedNeeds = [held] }
        case .pointer(let type):
            guard let inner = lowering.functionShape(type) else { throw Unlowered(span: span, what: "this adapter") }
            callee = lowering.instance(.shape(type, environment: false), span: span)
            row = inner.row
            code = .copy(.local(f.parameters[0].local))
        }
        let header = lowering.out.functions[callee]
        operands += forward(first, count, to: header, from: position, modes: modes, span)
        operands += try capabilityArguments(lowering.passed(row), span)
        var made = Call(callee: callee, arguments: operands)
        made.code = code
        made.value = value
        if let after {
            // It runs once, and then ends.
            if header.result == types.unitType { emit(.call(made, destination: nil), span) }
            else {
                guard header.result == f.result else { throw Unlowered(span: span, what: "this adapter") }
                emit(.call(made, destination: .local(0)), span)
            }
            try drop(after, span)
            try leave(to: 0, span)
            terminate(.returnNormally, span)
        } else {
            try forwardResult(made, header, span)
        }
        return f
    }

    mutating func lowerWitness(_ witness: MIRLowering.Witness) throws -> MIRFunction {
        let span = f.span
        guard case .func(let chosen) = symbols[witness.symbol], case .func(let requirement) = symbols[witness.requirement] else {
            throw Unlowered(span: span, what: "this method")
        }
        let asked = lowering.substitutedRow(
            requirement.capabilities, lowering.requirementArguments(witness.requirement, witness.dynType))
        open(span)
        takeCapabilities(asked)
        let count = requirement.params.count
        let modes = requirement.params.map(\.mode)
        for index in 0..<count where modes[index] == .sink { declare(f.parameters[1 + index].local) }
        let id = lowering.instance(.function(witness.symbol, witness.arguments), span: chosen.span)
        let header = lowering.out.functions[id]
        var operands: [Operand] = []
        var position = 0
        if let receiver = lowering.receiver(of: chosen, witness.symbol) ?? (chosen.ownerType == nil ? nil : (.read, witness.receiver)) {
            // The data pointer is the receiver.
            let held = newLocal(.address(witness.receiver, writable: receiver.mode == .inout), .temporary, span)
            emit(.assign(.local(held), .reinterpret(.copy(.local(f.parameters[0].local)), witness.receiver)), span)
            operands.append(header.parameters[0].byPointer ? .copy(.local(held)) : .copy(MIRPlace(.pointee(held))))
            position = 1
        }
        operands += forward(1, count, to: header, from: position, modes: modes, span)
        operands += try capabilityArguments(lowering.passed(lowering.substitutedRow(chosen.capabilities, witness.arguments)), span)
        try forwardResult(Call(callee: id, arguments: operands), header, span)
        return f
    }
}
