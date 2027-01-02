import VestraCore
import VestraSema
import VestraSyntax

extension FunctionBuilder {
    // MARK: - Types

    /// The type of an expression, a literal's being the one it takes.
    func type(of expr: ExprID) -> TypeID {
        if let held = chainedReceivers[expr] { return held.type }
        if let given = chainedCalls[expr] { return given }
        let found = program.exprTypes[file]?[expr] ?? types.unitType
        if found == types.intLiteralType || found == types.floatLiteralType {
            var target = program.lowering.conversions[file]?[expr]?.target
            for step in program.lowering.conversions[file]?[expr]?.steps ?? [] where step == .wrapOptional {
                if let current = target, case .optional(let inner) = types[current] { target = inner }
            }
            if let target { return concrete(target) }
            return types.intern(.primitive(found == types.intLiteralType ? .int : .float64))
        }
        // A literal passed to a `nonescaping` parameter is recorded with the
        // parameter's type as the callee writes it, over its own row and types:
        // what it is here is what the call expects, whose size counts (§12.7).
        if case .closure = ast.arena[expr].kind, let expected = expectedTypes[expr],
           types.closureInfo(concrete(found)) == nil {
            return expected
        }
        return concrete(found)
    }

    func primitive(_ type: TypeID) -> PrimitiveKind? {
        if case .primitive(let p) = types[type] { return p }
        return nil
    }

    /// How many times a value is wrapped in an Optional where it is used (§9).
    private func wraps(_ expr: ExprID) throws -> Int {
        let steps = program.lowering.conversions[file]?[expr]?.steps ?? []
        return steps.filter { $0 == .wrapOptional }.count
    }

    /// The type of a value before it is wrapped. A `StrConst` is a `Str` first
    /// where that is what the Optional holds.
    private func unwrappedType(of expr: ExprID) -> TypeID {
        let found = type(of: expr)
        guard primitive(found) == .strConst, var target = program.lowering.conversions[file]?[expr]?.target else { return found }
        while case .optional(let inner) = types[target] { target = inner }
        return primitive(concrete(target)) == .str ? concrete(target) : found
    }

    /// The type a value has once it is wrapped.
    private func wrappedType(of expr: ExprID) throws -> TypeID {
        // As `lowerConverted` makes it: what the call expects, where it says.
        if isConverted(expr) { return expectedTypes[expr] ?? concrete(program.lowering.conversions[file]![expr]!.target) }
        var result = unwrappedType(of: expr)
        for _ in 0..<(try wraps(expr)) { result = types.optional(result) }
        return result
    }

    /// Whether the value is made into another where it is used (§9).
    private func isConverted(_ expr: ExprID) -> Bool {
        let first = program.lowering.conversions[file]?[expr]?.steps.first
        return first == .viewMutSpanAsSpan || first == .functionValue || first == .formDyn
    }

    mutating func wrapped(_ expr: ExprID) throws -> MIRPlace {
        let local = temporary(try wrappedType(of: expr), ast.arena[expr].span)
        try lower(expr, into: .local(local))
        return .local(local)
    }

    // MARK: - Places and operands

    /// The place an expression names, or `nil` where it computes a value.
    mutating func place(of expr: ExprID) throws -> MIRPlace? {
        try lazyPlace(expr)?(&self)
    }

    mutating func lazyPlace(_ expr: ExprID) throws -> LazyPlace? {
        let node = ast.arena[expr]
        func found(_ place: MIRPlace) -> LazyPlace { { _ in place } }
        if let held = chainedReceivers[expr] { return found(held.place) }
        if !capturedParts.isEmpty, let held = capturedPlace(expr) { return found(held) }
        if viewingConstant, let constant = try constantPlace(expr) { return constant }
        switch node.kind {
        case .ident(let name):
            if case .capability(let named)? = program.lowering.names[file]?[expr] {
                guard let binding = capabilities[concrete(named)] else { return nil }
                return found(MIRPlace(binding.isAddress ? .pointee(binding.local) : .local(binding.local)))
            }
            if program.staticNames[file]?.contains(expr) == true, case .symbol(let symbol)? = program.lowering.names[file]?[expr] {
                return try staticPlace(symbol, node.span)
            }
            if program.constantNames[file]?[expr] != nil { return nil }
            guard case .local(let id)? = program.lowering.names[file]?[expr] else { return nil }
            guard let binding = names[id] else { throw Unlowered(span: node.span, what: "the binding `\(name)`") }
            return found(MIRPlace(binding.isAddress ? .pointee(binding.local) : .local(binding.local)))
        case .selfLower:
            guard let receiver else { return nil }
            return found(MIRPlace(receiver.isAddress ? .pointee(receiver.local) : .local(receiver.local)))
        case .member(let base, _):
            if case .capability(let named)? = program.lowering.names[file]?[expr] {
                guard let binding = capabilities[concrete(named)] else { return nil }
                return found(MIRPlace(binding.isAddress ? .pointee(binding.local) : .local(binding.local)))
            }
            if case .moduleMember(let symbol)? = program.lowering.members[file]?[expr], case .staticVar = symbols[symbol] {
                return try staticPlace(symbol, node.span)
            }
            guard case .field(_, let index)? = program.lowering.members[file]?[expr] else { return nil }
            let inner: LazyPlace
            if let lazy = try lazyPlace(base) { inner = lazy } else { inner = found(try materialize(base)) }
            return { b in try inner(&b).appending(.field(index)) }
        case .forceUnwrap(let value):
            guard let inner = try lazyPlace(value) else { return nil }
            return { b in try b.unwrap(try inner(&b), node.span) }
        case .bracketApply(let base, let args):
            if let found = try reflectedPlace(base, args, node.span) { return found }
            return try element(base, args, node.span)
        default:
            return nil
        }
    }

    /// The static copy of a byte-string literal or a `const` that is viewed.
    private mutating func constantPlace(_ expr: ExprID) throws -> LazyPlace? {
        let node = ast.arena[expr], type = type(of: expr)
        let id: Int
        if case .byteStringLiteral(let text) = node.kind {
            id = lowering.literalStorage(literalBytes(of: text, quote: "\""))
        } else {
            var symbol: SymbolID?
            if case .symbol(let found)? = program.lowering.names[file]?[expr] { symbol = found }
            switch program.lowering.members[file]?[expr] {
            case .constant(let found)?, .moduleMember(let found)?: symbol = found
            default: break
            }
            guard let symbol, case .const = symbols[symbol],
                  let value = lowering.evaluator.evaluateConst(symID: symbol) else { return nil }
            id = try lowering.constantStorage(symbol, type, value, span: node.span)
        }
        return { b in
            let address = b.newLocal(.address(type, writable: false), .temporary, node.span)
            b.emit(.assign(.local(address), .staticAddress(id)), node.span)
            return MIRPlace(.pointee(address))
        }
    }

    private func staticPlace(_ symbol: SymbolID, _ span: SourceSpan) throws -> LazyPlace {
        guard case .staticVar(let s) = symbols[symbol] else { throw Unlowered(span: span, what: "this name") }
        let id = try lowering.staticID(symbol, span: span)
        return { b in
            let address = b.newLocal(.address(s.type, writable: true), .temporary, span)
            b.emit(.assign(.local(address), .staticAddress(id)), span)
            return MIRPlace(.pointee(address))
        }
    }

    /// The payload of an Optional, having checked that there is one.
    mutating func unwrap(_ optional: MIRPlace, _ span: SourceSpan) throws -> MIRPlace {
        let tag = scratch(types.intType, span), some = scratch(types.boolType, span)
        emit(.assign(.local(tag), .discriminant(optional)), span)
        emit(.assign(.local(some), .binary(.eq, .copy(.local(tag)), .constant(.int(1, types.intType)), mode: .wrapping)), span)
        try check(.use(.copy(.local(some))), expected: true, .nilUnwrap, span)
        return optional.appending(.payload(case: 1, field: 0))
    }

    /// Branches on whether an Optional holds something.
    mutating func branchOnNil(_ optional: MIRPlace, _ span: SourceSpan) -> (some: BlockID, none: BlockID) {
        let tag = scratch(types.intType, span)
        emit(.assign(.local(tag), .discriminant(optional)), span)
        let some = newBlock(span), none = newBlock(span)
        terminate(.switchInt(.copy(.local(tag)), [(1 as Tag, some)], otherwise: none))
        return (some, none)
    }

    /// A place that holds the value: the one named, or a temporary.
    mutating func materialize(_ expr: ExprID) throws -> MIRPlace {
        if try wraps(expr) > 0 || isConverted(expr) { return try wrapped(expr) }
        if let place = try place(of: expr) { return place }
        let local = temporary(type(of: expr), ast.arena[expr].span)
        try lower(expr, into: .local(local))
        return .local(local)
    }

    private func constant(_ expr: ExprID) throws -> Constant? {
        if chainedReceivers[expr] != nil { return nil }
        let node = ast.arena[expr]
        let type = type(of: expr)
        if let value = program.constantNames[file]?[expr], types.isInteger(type) { return .int(UInt64(bitPattern: value), type) }
        if case .constParameter(let param)? = program.lowering.names[file]?[expr], case .const(let value)? = arguments[param] {
            if let number = value.asInt { return .int(UInt64(bitPattern: Int64(number)), type) }
            if case .string(let bytes) = value { return .string(bytes, type) }
        }
        // Of a 128-bit type, all of it is carried.
        if properties.isWide(type), let written = WideLiteral(expr, in: ast) { return .wide(written.tag, type) }
        switch node.kind {
        case .intLiteral(let text):
            if let p = primitive(type), p == .float32 || p == .float64 {
                guard let value = floatValue(text, p) else { throw Unlowered(span: node.span, what: "this literal") }
                return .float(value, type)
            }
            guard let value = integer(text), carried(value, type, negated: false) else {
                throw Unlowered(span: node.span, what: "integers of more than 64 bits")
            }
            return .int(value, type)
        case .byteCharLiteral(let text):
            guard let byte = literalBytes(of: text, quote: "'").first else { throw Unlowered(span: node.span, what: "this literal") }
            return .int(UInt64(byte), type)
        case .floatLiteral(let text):
            guard let value = floatValue(text, primitive(type)) else { throw Unlowered(span: node.span, what: "this literal") }
            return .float(value, type)
        case .boolLiteral(let value):
            return .bool(value)
        case .unitLiteral:
            return .unit
        case .stringLiteral(let text):
            return .string(literalBytes(of: text, quote: "\""), type)
        case .byteStringLiteral(let text):
            return .string(literalBytes(of: text, quote: "\""), type)
        case .unary(.negate, let inner):
            // -2^63 is carried, though the 2^63 inside it is not.
            if case .intLiteral(let text) = ast.arena[inner].kind, types.isInteger(type),
               let v = integer(text), carried(v, type, negated: true) { return .int(0 &- v, type) }
            switch try constant(inner) {
            case .int(let v, _)? where types.isInteger(type): return .int(0 &- v, type)
            case .float(let v, _)?: return .float(-v, type)
            default: return nil
            }
        default:
            return nil
        }
    }

    /// A literal's value, rounded once, to the precision it is held in.
    func floatValue(_ text: String, _ kind: PrimitiveKind?) -> Double? {
        let digits = text.filter { $0 != "_" }
        // An integer in another base, which `Double` does not read.
        if ["0x", "0o", "0b"].contains(where: digits.hasPrefix), let whole = integer(digits) {
            return kind == .float32 ? Double(Float(whole)) : Double(whole)
        }
        return kind == .float32 ? Float(digits).map(Double.init) : Double(digits)
    }

    /// Whether a literal's value, negated or not, is what a constant operand of
    /// `type` stands for. It holds 64 bits and a signed type extends its sign, so
    /// an `Int128` has no more than the range of an `Int64` here.
    func carried(_ magnitude: UInt64, _ type: TypeID, negated: Bool) -> Bool {
        if primitive(type) != .int128 { return true }
        return magnitude <= UInt64(Int64.max) + (negated ? 1 : 0)
    }

    private func integer(_ text: String) -> UInt64? {
        let digits = text.filter { $0 != "_" }
        for (prefix, radix) in [("0x", 16), ("0o", 8), ("0b", 2)] where digits.hasPrefix(prefix) {
            return UInt64(digits.dropFirst(2), radix: radix)
        }
        return UInt64(digits)
    }


    /// A value to compute with, taken now: what follows cannot change it.
    mutating func operand(_ expr: ExprID) throws -> Operand {
        if try wraps(expr) > 0 || isConverted(expr) { return .copy(try wrapped(expr)) }
        if let value = try constant(expr) { return .constant(value) }
        let type = type(of: expr)
        let local = scratch(type, ast.arena[expr].span)
        if let place = try place(of: expr) {
            emit(.assign(.local(local), .use(.copy(place))), ast.arena[expr].span)
        } else {
            if properties.needsDrop(type) { throw Unlowered(span: ast.arena[expr].span, what: "this operand") }
            try lower(expr, into: .local(local))
        }
        return .copy(.local(local))
    }

    /// Whether `expr` is a part of what a named Optional holds, reached by `!`.
    private func isWithinOptional(_ expr: ExprID) -> Bool {
        switch ast.arena[expr].kind {
        case .forceUnwrap(let inner): return isNamed(inner)
        case .member(let base, _), .bracketApply(let base, _): return isWithinOptional(base)
        default: return false
        }
    }

    private func isNamed(_ expr: ExprID) -> Bool {
        switch ast.arena[expr].kind {
        case .ident, .selfLower: return true
        case .member(let base, _), .bracketApply(let base, _), .forceUnwrap(let base): return isNamed(base)
        default: return false
        }
    }

    /// `place`, which `expr` names, as a value handed over. The Optional that it is
    /// a part of would still destroy it.
    private func taking(_ expr: ExprID, _ place: MIRPlace) throws -> Operand {
        let taken = consumption(place)
        if case .move = taken, isWithinOptional(expr) {
            throw Unlowered(span: ast.arena[expr].span, what: "moving a part out through `!`: move the whole out first, as `let v = o!`")
        }
        return taken
    }

    /// A value handed over: to a `sink` parameter or into an aggregate.
    mutating func consume(_ expr: ExprID) throws -> Operand {
        // A receiver after `?.` has been worked out: it is not evaluated again.
        if let held = chainedReceivers[expr] { return consumption(held.place) }
        if try wraps(expr) > 0 || isConverted(expr) {
            let place = try wrapped(expr)
            return consumption(place)
        }
        if let value = try constant(expr) { return .constant(value) }
        let local = temporary(type(of: expr), ast.arena[expr].span)
        try lower(expr, into: .local(local))
        return consumption(.local(local))
    }

    // MARK: - Expressions

    mutating func lower(_ expr: ExprID, into destination: MIRPlace?) throws {
        // A `with` block's value is made into what is wanted where the block ends;
        // doing it again around the block would do it twice.
        if case .statement(let id) = ast.arena[expr].kind, case .with = ast.arena.stmts[Int(id.rawValue)].kind {
            return try lowerUnwrapped(expr, into: destination)
        }
        // So is what each arm of a `do` gives.
        if case .do = ast.arena[expr].kind { return try lowerUnwrapped(expr, into: destination) }
        if let destination, let first = program.lowering.conversions[file]?[expr]?.steps.first,
           first == .functionValue || first == .formDyn {
            try lowerConverted(expr, first, into: destination)
            return
        }
        // A `MutSpan` read as a `Span` is the same two words.
        if let destination, program.lowering.conversions[file]?[expr]?.steps.first == .viewMutSpanAsSpan {
            let span = ast.arena[expr].span
            let source: MIRPlace
            // A view read through is not moved.
            if let place = try place(of: expr) {
                source = place
            } else {
                source = .local(scratch(type(of: expr), span))
                try lowerUnwrapped(expr, into: source)
            }
            var target = program.lowering.conversions[file]![expr]!.target
            var wraps: [TypeID] = []
            while case .optional(let inner) = types[target] { wraps.append(target); target = inner }
            var value = scratch(concrete(target), span)
            emit(.assign(.local(value), .reinterpret(.copy(source), concrete(target))), span)
            for type in wraps.reversed() {
                let outer = scratch(concrete(type), span)
                emit(.assign(.local(outer), .aggregate(concrete(type), case: 1, [.copy(.local(value))])), span)
                value = outer
            }
            emit(.assign(destination, .use(.copy(.local(value)))), span)
            return
        }
        let count = try wraps(expr)
        if count == 0 || destination == nil { return try lowerUnwrapped(expr, into: destination) }
        let span = ast.arena[expr].span
        var type = type(of: expr)
        var value = temporary(type, span)
        try lowerUnwrapped(expr, into: .local(value))
        let held = unwrappedType(of: expr)
        if held != type {
            let text = scratch(held, span)
            emit(.assign(.local(text), .reinterpret(.copy(.local(value)), held)), span)
            (type, value) = (held, text)
        }
        for _ in 0..<count {
            type = types.optional(type)
            let outer = temporary(type, span)
            emit(.assign(.local(outer), .aggregate(type, case: 1, [consumption(.local(value))])), span)
            value = outer
        }
        emit(.assign(destination!, .use(consumption(.local(value)))), span)
    }

    mutating func lowerUnwrapped(_ expr: ExprID, into destination: MIRPlace?) throws {
        let node = ast.arena[expr]
        let span = node.span
        func store(_ rvalue: Rvalue, _ builder: inout FunctionBuilder) {
            if let destination { builder.emit(.assign(destination, rvalue), span) }
        }
        if let value = try constant(expr) {
            store(.use(.constant(value)), &self)
            return
        }
        switch node.kind {
        case .ident, .selfLower, .member:
            if case .member(let base, let name) = node.kind,
               try lowerFieldFact(base, name, into: destination, span) { return }
            if let place = try place(of: expr) {
                if destination != nil { store(.use(try taking(expr, place)), &self) }
                return
            }
            try lowerName(expr, into: destination)

        case .implicitMember:
            try lowerName(expr, into: destination)

        case .bracketApply:
            if let (symbol, function) = namedSymbol(expr) {
                if let destination { try namedFunction(symbol, function, expr, as: type(of: expr), into: destination) }
                return
            }
            guard let place = try place(of: expr) else { throw Unlowered(span: span, what: "this expression") }
            if destination != nil { store(.use(try taking(expr, place)), &self) }

        case .arrayLiteral(let elements):
            let parts = try elements.map { try consume($0) }
            store(.aggregate(type(of: expr), case: nil, parts), &self)

        case .arrayRepeat(let value, _):
            guard let array = properties.array(type(of: expr)) else {
                throw Unlowered(span: span, what: "repeating a value that is not copied")
            }
            if properties.isCopyable(array.element) && !properties.needsDrop(array.element) {
                let element = try operand(value)
                store(.repeatElement(element, count: array.count), &self)
                return
            }
            // What is not copied is evaluated anew for each element (§11). It
            // could be evaluated at compile time, so no element depends on another.
            if array.count > 1024 {
                try repeatInLoop(value, count: array.count, of: type(of: expr), into: destination, span)
                return
            }
            let parts = try (0..<array.count).map { _ in try consume(value) }
            store(.aggregate(type(of: expr), case: nil, parts), &self)

        case .bitCast(let value, _):
            let source = try operand(value)
            store(.reinterpret(source, type(of: expr)), &self)

        case .nilLiteral:
            store(.aggregate(type(of: expr), case: 0, []), &self)

        case .forceUnwrap(let inner):
            let isCopied = properties.isCopyable(type(of: expr)) && !properties.needsDrop(type(of: expr))
            let named = isCopied ? try place(of: inner) : nil
            if let optional = named {
                let part = try unwrap(optional, span)
                store(.use(.copy(part)), &self)
            } else {
                let optional: MIRPlace
                if isNamed(inner) {
                    // The whole Optional is moved, and then what it held (§5.6).
                    // One that is in another is moved out of that first.
                    optional = .local(temporary(type(of: inner), span))
                    try lower(inner, into: optional)
                } else {
                    optional = try materialize(inner)
                }
                let part = try unwrap(optional, span)
                // The Optional ends and what it held is taken.
                if properties.needsDrop(type(of: inner)) { emit(.dissolve(optional), span) }
                let result = destination ?? .local(temporary(type(of: expr), span))
                emit(.assign(result, .use(consumption(part))), span)
            }

        case .optionalMember(let base, _):
            guard case .field(_, let index)? = program.lowering.members[file]?[expr] else {
                throw Unlowered(span: span, what: "this `?.`")
            }
            let optional = try materialize(base)
            let after = newBlock(span)
            let branch = branchOnNil(optional, span)
            current = branch.some
            let part = optional.appending(.payload(case: 1, field: 0)).appending(.field(index))
            let found = properties.type(of: part, in: f)
            guard properties.isCopyable(found), !properties.needsDrop(found) else { throw Unlowered(span: span, what: "this `?.`") }
            // A field that is an Optional is not wrapped again.
            store(found == type(of: expr) ? .use(.copy(part)) : .aggregate(type(of: expr), case: 1, [.copy(part)]), &self)
            terminate(.goto(after))
            current = branch.none
            store(.aggregate(type(of: expr), case: 0, []), &self)
            go(to: after)

        case .call(let callee, let args):
            try lowerCall(expr, callee: callee, args: args, into: destination)

        case .closure:
            try lowerClosureLiteral(expr, into: destination)

        case .comptimeBlock:
            try lowerComptimeValue(expr, into: destination)

        case .comptimeExpr(let inner):
            if !(try lowerComptimeChoice(inner, into: destination)) { try lowerComptimeValue(expr, into: destination) }

        case .copy(let inner):
            if let place = try place(of: inner) {
                store(.use(.copy(place)), &self)
            } else {
                try lower(inner, into: destination)
            }

        case .unary(let op, let value):
            let type = type(of: value)
            let inner = try operand(value)
            if op == .negate && types.isInteger(type) {
                let zero = Operand.constant(.int(0, type))
                try check(.overflows(.sub, zero, inner), expected: false, .overflow, span)
                store(.binary(.sub, zero, inner, mode: .wrapping), &self)
            } else {
                store(.unary(op, inner), &self)
            }

        case .binary(let op, let lhs, let rhs):
            try lowerBinary(op, lhs, rhs, into: destination, span)

        case .if(let condition, let thenBlock, let elseBranch):
            if try lowerFieldChoice(expr, into: destination) { return }
            guard case .expr(let test) = condition else {
                guard case .let(let pattern, let isSink, let scrutinee) = condition else { return }
                try lowerIfLet(pattern, isSink: isSink, scrutinee, then: thenBlock, else: elseBranch, into: destination, span)
                return
            }
            let value = try lowerCondition(test)
            let then = newBlock(span), otherwise = newBlock(span), after = newBlock(span)
            terminate(.branch(value, then: then, else: otherwise))
            current = then
            try lowerBlock(thenBlock, into: elseBranch == nil ? nil : destination)
            terminate(.goto(after))
            current = otherwise
            switch elseBranch {
            case .block(let block): try lowerBlock(block, into: destination)
            case .expr(let other): try lower(other, into: destination)
            case nil: break
            }
            go(to: after)

        case .match(let isSink, let scrutinee, let arms):
            if try lowerFieldChoice(expr, into: destination) { return }
            try scoped(block: false, span) {
                try $0.lowerMatch(expr, isSink: isSink, scrutinee: scrutinee, arms: arms, into: destination, span: span)
            }

        case .addr(_, let index):
            guard case .symbol(let symbol)? = program.lowering.names[file]?[expr] else { throw Unlowered(span: span, what: "this `addr`") }
            let result = destination ?? .local(scratch(type(of: expr), span))
            switch symbols[symbol] {
            case .staticVar(let s):
                let id = try lowering.staticID(symbol, span: span)
                guard let index else {
                    emit(.assign(result, .staticAddress(id)), span)
                    return
                }
                guard let array = properties.array(s.type) else { throw Unlowered(span: span, what: "this `addr`") }
                let at = try indexValue(index)
                if !trapRules.indexCannotTrap(of: s.type, index) {
                    try require(.lt, .copy(.local(at)), .constant(.int(UInt64(array.count), indexType)), .bounds, span)
                }
                let base = try staticPlace(symbol, span)(&self)
                emit(.assign(result, .addressOf(base.appending(.index(at)))), span)
            case .func(let f):
                guard !lowering.isGeneric(f) else { throw Unlowered(span: span, what: "`addr` of a generic function") }
                let id = lowering.instance(.function(symbol, [:]), span: f.span)
                emit(.assign(result, .functionAddress(id)), span)
            default:
                throw Unlowered(span: span, what: "this `addr`")
            }

        case .throw(let value):
            try lowerThrow(value, span)

        case .try(let kind, let value):
            try lowerTry(kind, expr, value, into: destination, span)

        case .do(let body, let catches):
            try lowerDo(body, catches, into: destination, span)

        case .tuple(let elements):
            let parts = try elements.map { try consume($0) }
            store(.aggregate(type(of: expr), case: nil, parts), &self)

        case .statement(let id):
            let statement = ast.arena.stmts[Int(id.rawValue)]
            if case .with(let bindings, let body, _) = statement.kind {
                try lowerWith(bindings, body, into: destination, statement.span)
            } else {
                try lowerStatement(id)
            }

        default:
            throw Unlowered(span: span, what: "this expression")
        }
    }

    /// A name or member that is not a place: a case, or a constant.
    private mutating func lowerName(_ expr: ExprID, into destination: MIRPlace?) throws {
        let node = ast.arena[expr]
        let type = type(of: expr)
        var symbol: SymbolID? = nil
        if case .member(let base, let name) = node.kind, isConfiguration(base) {
            try lowerConfigured(name, of: type, into: destination, node.span)
            return
        }
        switch program.lowering.members[file]?[expr] {
        // What a type takes, which the instance settles (§10).
        case .builtin(.size), .builtin(.alignment):
            guard case .member(let base, let name) = node.kind, let written = program.lowering.namedTypes[file]?[base],
                  let layout = properties.layout.layout(of: concrete(written)) else { break }
            let value = UInt64(name == "size" ? layout.size : layout.alignment)
            if let destination { emit(.assign(destination, .use(.constant(.int(value, type)))), node.span) }
            return
        case .enumCase(_, let index):
            if let destination { emit(.assign(destination, .aggregate(type, case: index, [])), node.span) }
            return
        case .builtin(.pointerBits):
            let bits = UInt64(properties.layout.target.pointerBits)
            if let destination { emit(.assign(destination, .use(.constant(.int(bits, type)))), node.span) }
            return
        case .builtin(.bitWidth):
            guard case .member(let base, _) = node.kind,
                  case .metatype(let inner) = types[self.type(of: base)] else { break }
            let integer = concrete(inner)
            guard types.isInteger(integer) else { break }
            let bits = UInt64(properties.size(integer) * 8)
            if let destination { emit(.assign(destination, .use(.constant(.int(bits, type)))), node.span) }
            return
        case .builtin(.countOnes), .builtin(.leadingZeros), .builtin(.trailingZeros), .builtin(.byteSwapped):
            guard case .member(let base, let which) = node.kind, types.isInteger(concrete(self.type(of: base))) else { break }
            let value = try operand(base)
            let op: LaneOp = which == "countOnes" ? .countOnes : which == "leadingZeros" ? .leadingZeros
                : which == "trailingZeros" ? .trailingZeros : .byteSwapped
            if let destination { emit(.assign(destination, .lanes(op, [value])), node.span) }
            return
        case .builtin(.max), .builtin(.min):
            guard types.isInteger(type), case .member(_, let which) = node.kind else { break }
            let bits = properties.size(type) * 8
            // A `Constant` holds 64 bits: the ends of a wider type are computed.
            if bits > 64 {
                let signed = trapRules.isSigned(type)
                if let destination {
                    if signed && which == "min" {
                        emit(.assign(destination, .binary(
                            .shl, .constant(.int(1, type)), .constant(.int(UInt64(bits - 1), type)), mode: .wrapping)), node.span)
                    } else if signed {
                        let least = scratch(type, node.span)
                        emit(.assign(.local(least), .binary(
                            .shl, .constant(.int(1, type)), .constant(.int(UInt64(bits - 1), type)), mode: .wrapping)), node.span)
                        emit(.assign(destination, .unary(.bitNot, .copy(.local(least)))), node.span)
                    } else if which == "max" {
                        emit(.assign(destination, .unary(.bitNot, .constant(.int(0, type)))), node.span)
                    } else {
                        emit(.assign(destination, .use(.constant(.int(0, type)))), node.span)
                    }
                }
                return
            }
            let most = UInt64.max >> (64 - bits + (trapRules.isSigned(type) ? 1 : 0))
            let value = which == "max" ? most : trapRules.isSigned(type) ? ~most : 0
            if let destination { emit(.assign(destination, .use(.constant(.int(value, type)))), node.span) }
            return
        case .constant(let found), .moduleMember(let found):
            symbol = found
        case .builtin(.isNil):
            guard case .member(let base, _) = node.kind else { break }
            let optional = try materialize(base)
            let tag = scratch(types.intType, node.span), result = scratch(types.boolType, node.span)
            emit(.assign(.local(tag), .discriminant(optional)), node.span)
            emit(.assign(.local(result), .binary(.eq, .copy(.local(tag)), .constant(.int(0, types.intType)), mode: .wrapping)), node.span)
            if let destination { emit(.assign(destination, .use(.copy(.local(result)))), node.span) }
            return
        case .builtin(.count):
            guard case .member(let base, _) = node.kind else { break }
            if !isReflected(base), try lowerCount(base, into: destination, node.span) { return }
        case .builtin(.address), .builtin(.pointer), .builtin(.baseAddress):
            guard case .builtin(let member)? = program.lowering.members[file]?[expr] else { break }
            if try lowerPointerBuiltin(member, expr, named: expr, args: [], into: destination) { return }
        case .builtin(.rawValue):
            guard case .member(let base, _) = node.kind else { break }
            let value = try materialize(base)
            if let destination { emit(.assign(destination, .discriminant(value)), node.span) }
            return
        default:
            if case .symbol(let found)? = program.lowering.names[file]?[expr] { symbol = found }
        }
        if let symbol, case .func(let named) = symbols[symbol] {
            // A function named as a value is its code (§7.3).
            if let destination { try namedFunction(symbol, named, expr, as: type, into: destination) }
            return
        }
        if let symbol, case .const = symbols[symbol], let value = lowering.evaluator.evaluateConst(symID: symbol) {
            try store(value, of: type, as: symbol, into: destination, node.span)
            return
        }
        // What is read off a type, such as `Type.of(T).field("x").offset`, is a
        // plain value that the compiler works out (§10).
        if isReflected(expr) { return try lowerComptimeValue(expr, into: destination) }
        // What this was read from has been refused already.
        if lowering.diagnostics.hasErrors { return }
        throw Unlowered(span: node.span, what: "this name")
    }

    /// Whether what is written is read off `Type.of(...)`.
    private func isReflected(_ expr: ExprID) -> Bool {
        switch ast.arena[expr].kind {
        case .typeOf: return true
        case .member(let base, _), .bracketApply(let base, _): return isReflected(base)
        case .call(let callee, _): return isReflected(callee)
        default: return false
        }
    }

    // MARK: - Checks and arithmetic (§9.1)

    mutating func check(_ rvalue: Rvalue, expected: Bool, _ kind: TrapKind, _ span: SourceSpan) throws {
        let local = scratch(types.boolType, span)
        emit(.assign(.local(local), rvalue), span)
        let next = newBlock(span)
        terminate(.check(.copy(.local(local)), expected: expected, kind, then: next), span)
        current = next
    }

    /// `a op b` into `destination`, checked unless `operand` says it cannot trap.
    mutating func arithmetic(
        _ op: BinaryOp, _ a: Operand, _ b: Operand, operand: ExprID, type: TypeID,
        into destination: MIRPlace, _ span: SourceSpan
    ) throws {
        if types.isInteger(type) {
            let signed = trapRules.isSigned(type)
            let width = properties.size(type) * 8
            switch op {
            case .add, .sub, .mul:
                try check(.overflows(op, a, b), expected: false, .overflow, span)
            case .div, .rem:
                guard !trapRules.cannotTrap(op, by: operand, of: type) else { break }
                let zero = scratch(types.boolType, span)
                emit(.assign(.local(zero), .binary(.eq, b, .constant(.int(0, type)), mode: .wrapping)), span)
                try check(.use(.copy(.local(zero))), expected: false, .divideByZero, span)
                if signed {
                    // Negation overflows for the least value alone, whatever the width.
                    let least = scratch(types.boolType, span), minusOne = scratch(types.boolType, span)
                    emit(.assign(.local(least), .overflows(.sub, .constant(.int(0, type)), a)), span)
                    emit(.assign(.local(minusOne), .binary(.eq, b, .constant(.int(UInt64.max, type)), mode: .wrapping)), span)
                    try check(.binary(.bitAnd, .copy(.local(least)), .copy(.local(minusOne)), mode: .wrapping), expected: false, .overflow, span)
                }
            case .shl, .shr:
                guard !trapRules.cannotTrap(op, by: operand, of: type) else { break }
                // A negative amount is a large unsigned one. The amount may
                // have 128 bits, so none are dropped before the test.
                let word = types.intern(.primitive(.uint128))
                let amount = scratch(word, span)
                emit(.assign(.local(amount), .convert(b, word, saturating: false)), span)
                try check(.binary(.lt, .copy(.local(amount)), .constant(.int(UInt64(width), word)), mode: .wrapping), expected: true, .shiftRange, span)
            default:
                break
            }
        }
        if case .array(let lane, _) = types[type] {
            if (op == .div || op == .rem) && types.isInteger(lane) {
                try check(.lanes(.anyZeroDivisor, [b]), expected: false, .divideByZero, span)
                if trapRules.isSigned(lane) {
                    try check(.lanes(.anyDivisionOverflow, [a, b]), expected: false, .overflow, span)
                }
            }
            emit(.assign(destination, .lanes(.binary(op), [a, b])), span)
            return
        }
        emit(.assign(destination, .binary(op, a, b, mode: .wrapping)), span)
    }

    private mutating func lowerBinary(_ op: BinaryOp, _ lhs: ExprID, _ rhs: ExprID, into destination: MIRPlace?, _ span: SourceSpan) throws {
        if op == .logicalAnd || op == .logicalOr {
            let result = scratch(types.boolType, span)
            try lower(lhs, into: .local(result))
            let more = newBlock(span), after = newBlock(span)
            terminate(.branch(.copy(.local(result)), then: op == .logicalAnd ? more : after, else: op == .logicalAnd ? after : more))
            current = more
            // What the right side makes is destroyed on the path that made it.
            try scoped(block: false, span) { try $0.lower(rhs, into: .local(result)) }
            go(to: after)
            if let destination { emit(.assign(destination, .use(.copy(.local(result)))), span) }
            return
        }
        if op == .nilCoalesce {
            try lowerCoalesce(lhs, rhs, into: destination, span)
            return
        }
        if op == .eq || op == .neq {
            func isNil(_ e: ExprID) -> Bool { if case .nilLiteral = ast.arena[e].kind { return true }; return false }
            if isNil(lhs) || isNil(rhs) {
                let optional = try materialize(isNil(lhs) ? rhs : lhs)
                let tag = scratch(types.intType, span), result = scratch(types.boolType, span)
                emit(.assign(.local(tag), .discriminant(optional)), span)
                emit(.assign(.local(result), .binary(op, .copy(.local(tag)), .constant(.int(0, types.intType)), mode: .wrapping)), span)
                if let destination { emit(.assign(destination, .use(.copy(.local(result)))), span) }
                return
            }
        }
        var type = type(of: lhs)
        let compares = [BinaryOp.eq, .neq, .lt, .lte, .gt, .gte].contains(op)
        // Where one side is wrapped, both are compared as what it is wrapped in.
        if compares, try wraps(lhs) + wraps(rhs) > 0 {
            type = try wrappedType(of: lhs)
            if try wrappedType(of: rhs) != type { throw Unlowered(span: span, what: "operators on these two types") }
        }
        if lowering.isCompound(type) && compares {
            // Both are borrowed while they are compared.
            let (a, b) = try copying(!isInert(lhs) || !isInert(rhs)) {
                (try $0.argument(lhs, mode: .read, byPointer: true), try $0.argument(rhs, mode: .read, byPointer: true))
            }
            let result = scratch(types.boolType, span)
            let id = lowering.comparison(op == .neq ? .eq : op, type, span: span)
            emit(.call(Call(callee: id, arguments: [a, b]), destination: .local(result)), span)
            if op == .neq {
                let other = scratch(types.boolType, span)
                emit(.assign(.local(other), .unary(.logicalNot, .copy(.local(result)))), span)
                if let destination { emit(.assign(destination, .use(.copy(.local(other)))), span) }
            } else if let destination {
                emit(.assign(destination, .use(.copy(.local(result)))), span)
            }
            return
        }
        if case .array = types[type], !compares {
            let a = try operand(lhs), b = try operand(rhs)
            let result = scratch(type, span)
            try arithmetic(op, a, b, operand: rhs, type: type, into: .local(result), span)
            if let destination { emit(.assign(destination, .use(.copy(.local(result)))), span) }
            return
        }
        guard let kind = primitive(type), kind != .str, kind != .strConst else {
            if case .nominal(let sym, _) = types[type], sym == symbols.ptrSym || sym == symbols.mutPtrSym {} else {
                throw Unlowered(span: span, what: "operators on this type")
            }
            let a = try operand(lhs), b = try operand(rhs)
            if let destination { emit(.assign(destination, .binary(op, a, b, mode: .wrapping)), span) }
            return
        }
        switch op {
        case .rangeClosed, .rangeHalfOpen:
            throw Unlowered(span: span, what: "`\(op.rawValue)` here")
        default:
            break
        }
        // The checker leaves an integer literal beside a float literal an `Int`.
        func adopted(_ operand: Operand) -> Operand {
            guard types.isFloat(type), case .constant(.int(let v, _)) = operand else { return operand }
            return .constant(.float(Double(Int64(bitPattern: v)), type))
        }
        let a = adopted(try operand(lhs)), b = adopted(try operand(rhs))
        let result = scratch(self.type(ofResultOf: op, type), span)
        try arithmetic(op, a, b, operand: rhs, type: type, into: .local(result), span)
        if let destination { emit(.assign(destination, .use(.copy(.local(result)))), span) }
    }

    /// `a ?? b`: `b` is evaluated only if `a` is `nil`.
    private mutating func lowerCoalesce(_ lhs: ExprID, _ rhs: ExprID, into destination: MIRPlace?, _ span: SourceSpan) throws {
        var named = try place(of: lhs)
        var optional = try named ?? materialize(lhs)
        let whole = properties.type(of: optional, in: f)
        guard case .optional(let inner) = types[whole] else { throw Unlowered(span: span, what: "`??` here") }
        if let place = named, !properties.isCopyable(inner) {
            // The left operand is moved, whether or not it is `nil` (§5.6).
            let taken = temporary(whole, span)
            emit(.assign(.local(taken), .use(try taking(lhs, place))), span)
            optional = .local(taken)
            named = nil
        }
        let result = destination ?? .local(temporary(inner, span))
        let after = newBlock(span)
        let branch = branchOnNil(optional, span)
        current = branch.some
        let part = optional.appending(.payload(case: 1, field: 0))
        if named == nil && properties.needsDrop(whole) { emit(.dissolve(optional), span) }
        emit(.assign(result, .use(named == nil ? consumption(part) : .copy(part))), span)
        terminate(.goto(after))
        current = branch.none
        try scoped(block: false, span) { try $0.lower(rhs, into: result) }
        go(to: after)
    }

    private func type(ofResultOf op: BinaryOp, _ type: TypeID) -> TypeID {
        switch op {
        case .eq, .neq, .lt, .lte, .gt, .gte: return types.boolType
        default: return type
        }
    }

    // MARK: - Calls

    private mutating func lowerCall(_ expr: ExprID, callee: ExprID, args: [CallArg], into destination: MIRPlace?) throws {
        let span = ast.arena[expr].span
        if try lowerMake(callee, args, into: destination) { return }
        // `cfg.has` and `cfg.option` are settled by the build (§10).
        if case .member(let base, "has") = ast.arena[callee].kind, isConfiguration(base) {
            return try lowerComptimeValue(expr, into: destination)
        }
        if case .member(let base, "option") = ast.arena[callee].kind, isConfiguration(base) {
            return try lowerComptimeValue(expr, into: destination)
        }
        guard let info = program.lowering.calls[file]?[callee] else { throw Unlowered(span: span, what: "this call") }
        var named = callee
        if case .bracketApply(let inner, _) = ast.arena[callee].kind { named = inner }
        if case .optionalMember(let base, _) = ast.arena[named].kind, chainedReceivers[base] == nil {
            try lowerChainedCall(expr, callee: callee, base: base, info: info, args: args, into: destination)
            return
        }
        if try lowerStandardCall(expr, named: named, info: info, args: args, into: destination) { return }
        if program.standardCallees[file]?.contains(named) == true {
            throw Unlowered(span: span, what: "a standard method that is not written")
        }
        switch info.callee {
        case .enumCase(_, let index):
            var parts = try args.map { try consume($0.expr) }
            // `.err` of a member of a set (§9).
            if let wanted = properties.cases(of: type(of: expr))?[index], wanted.count == args.count {
                for (i, argument) in args.enumerated() where types.errorMembers(wanted[i]).count > 1 {
                    let given = type(of: argument.expr)
                    guard given != wanted[i] else { continue }
                    let source = newLocal(.value(given), .temporary, span), made = temporary(wanted[i], span)
                    emit(.assign(.local(source), .use(parts[i])), span)
                    convertError(source, to: wanted[i], into: .local(made), span)
                    parts[i] = consumption(.local(made))
                }
            }
            if let destination { emit(.assign(destination, .aggregate(type(of: expr), case: index, parts)), span) }
        case .construction(let written):
            let built = concrete(written)
            // `Atomic(v)` and `RawCell(v)` have the layout of `v` (§12.1).
            if case .nominal(let sym, let typeArgs) = types[built], sym == symbols.atomicSym || sym == symbols.rawCellSym,
               case .type(let element)? = typeArgs.first, args.count == 1 {
                let value = try consume(args[0].expr)
                if let destination { emit(.assign(destination, .reinterpret(value, built)), span) }
                return
            }
            // A literal takes the type it is written for.
            if types.isInteger(built), args.count == 1, type(of: args[0].expr) == built {
                let value = try consume(args[0].expr)
                if let destination { emit(.assign(destination, .use(value)), span) }
                return
            }
            guard properties.cases(of: built) == nil, case .nominal(let sym, _) = types[built], case .struct = symbols[sym] else {
                throw Unlowered(span: span, what: "constructing this type")
            }
            // The initializer of a union names one field, which is all that is written (§6.3).
            if case .struct(let s) = symbols[sym], s.isUnion {
                guard args.count == 1, let index = s.fields.firstIndex(where: { $0.name == args[0].label }) else {
                    throw Unlowered(span: span, what: "this union initializer")
                }
                let value = try consume(args[0].expr)
                if let destination { emit(.assign(destination, .aggregate(built, case: index, [value])), span) }
                return
            }
            let parts = try args.map { try consume($0.expr) }
            guard parts.count == properties.fields(of: built).count else { throw Unlowered(span: span, what: "omitted fields") }
            if let destination { emit(.assign(destination, .aggregate(built, case: nil, parts)), span) }
        case .builtin(let member):
            try lowerBuiltin(member, expr, named: named, args: args, into: destination)
        case .function(let symbol), .method(let symbol):
            guard case .func(let function) = symbols[symbol] else { throw Unlowered(span: span, what: "this call") }
            if function.isBuiltin && function.name == "panic" {
                cut(.panic, span)
                return
            }
            if function.isBuiltin, let member = BuiltinMember(rawValue: function.name),
               member == .volatileLoad || member == .volatileStore,
               try lowerPointerBuiltin(member, expr, named: named, args: args, into: destination) { return }
            if function.isBuiltin && (function.name == "atomicFence" || function.name == "compilerFence") {
                try lowerFence(function.name, args: args, span)
                return
            }
            if function.isBuiltin && function.name == "select" && args.count == 3 {
                try lowerSelect(expr, args: args, into: destination)
                return
            }
            if function.isBuiltin && function.name == "mapError", case .member(let base, _) = ast.arena[named].kind {
                try lowerMapError(expr, base: base, args: args, into: destination)
                return
            }
            if function.isBuiltin && (function.name == "withElement" || function.name == "withMutElement"),
               case .member(let base, _) = ast.arena[named].kind {
                try lowerWithElement(expr, base: base, args: args, mutable: function.name == "withMutElement", into: destination)
                return
            }
            if let variable = program.threadLocalAccessors[symbol] {
                try lowerThreadAccess(variable, symbol, function, info, expr, args: args, into: destination)
                return
            }
            if function.isBuiltin,
               try lowerFiber(expr, function, named: named, args: args, into: destination) { return }
            if function.isBuiltin { throw Unlowered(span: span, what: "`\(function.name)`") }
            // `a?.f` reaches here only once `a` is known to be held.
            let base = memberBase(named)
            if let base, try lowerDynamicCall(expr, symbol, function, info, base: base, args: args, into: destination) { return }
            var target = try resolve(symbol, function, info, base: base, span)
            // Each `some` of a parameter is what the argument is (§7.3).
            if case .func(let taken) = symbols[target.symbol] {
                for (index, source) in info.parameters.enumerated() where index < taken.params.count {
                    guard case .written(let position) = source else { continue }
                    lowering.bindSomes(
                        taken.params[index].type, to: concrete(type(of: args[position].expr)), parameter: index,
                        into: &target.arguments)
                }
            }
            guard case .func(let chosen) = symbols[target.symbol] else { throw Unlowered(span: span, what: "this call") }
            let id = lowering.instance(.function(target.symbol, target.arguments), span: chosen.span)
            let header = lowering.out.functions[id]
            var parameters = header.parameters[...]
            var operands: [Operand] = []
            // The capabilities follow the declared parameters, as the header has them.
            let row = lowering.passed(lowering.substitutedRow(chosen.capabilities, target.arguments))
            parameters = parameters.dropLast(row.count)
            let received = lowering.receiver(of: chosen, target.symbol)
            let writes = mayWrite(args, receiver: received == nil ? nil : base, inoutReceiver: received?.mode == .inout, row: row)
                || info.parameters.contains { if case .written = $0 { false } else { true } }
            let copied = program.copiedArguments
            // A default is no argument the checks have seen. A result that may view
            // it is not given a copy of it, which would end first; `@bounded` says
            // which cannot be viewed.
            let escapes = program.rules.isEscapable(header.result)
            let boundedAst = lowering.bodies[target.symbol].map { program.asts[$0.0] } ?? nil
            let bounding = Set(chosen.attributes.filter { $0.name == "bounded" }.flatMap(\.args).compactMap { arg -> String? in
                switch boundedAst?.arena[arg.expr].kind {
                case .ident(let name)?: return name
                case .selfLower?: return "self"
                default: return nil
                }
            })
            if let receiver = received {
                guard let base else { throw Unlowered(span: span, what: "this receiver") }
                let parameter = parameters.removeFirst()
                operands.append(try copying(writes && copied.contains(Written(ast.arena[base].span, in: file))) {
                    try $0.argument(base, mode: receiver.mode, byPointer: parameter.byPointer)
                })
            }
            for (index, source) in info.parameters.enumerated() {
                let mode = chosen.params[index].mode
                let pointer = parameters[parameters.startIndex + index].byPointer
                switch source {
                case .written(let position):
                    let local = parameters[parameters.startIndex + index].local
                    operands.append(try copying(writes && copied.contains(Written(args[position].span, in: file))) {
                        try $0.argument(
                            args[position].expr, mode: mode, byPointer: pointer, expected: header.locals[local].type.type)
                    })
                case .defaulted:
                    operands.append(try copying(writes && (escapes || !bounding.isEmpty && !bounding.contains(chosen.params[index].name))) {
                        try $0.defaultArgument(symbol, index, mode: mode, byPointer: pointer, target.arguments, span)
                    })
                case .omitted:
                    break
                }
            }
            // The arguments of a `...` follow, as C takes them (§12.3).
            for position in info.variadic { operands.append(try operand(args[position].expr)) }
            operands += try capabilityArguments(row, span)
            finishCall(Call(callee: id, arguments: operands), header, expr, into: destination, span)
        case .value:
            try lowerValueCall(expr, named: named, info: info, args: args, into: destination)
        }
    }

    /// `[value; count]` of what is not copied, built an element at a time. An
    /// element that leaves early, as by `try`, destroys those made before it.
    private mutating func repeatInLoop(
        _ value: ExprID, count: Int, of type: TypeID, into destination: MIRPlace?, _ span: SourceSpan
    ) throws {
        let array = scratch(type, span)
        let built = MIRPlace.local(array)
        // The first fills the array, and each later one is written over a copy.
        try scoped(block: false, span) {
            let first = try $0.consume(value)
            $0.emit(.assign(built, .repeatElement(first, count: count)), span)
        }
        let cursor = scratch(indexType, span)
        emit(.assign(.local(cursor), .use(.constant(.int(1, indexType)))), span)
        frames.append(Frame(isBlock: false))
        frames[frames.count - 1].items.append(.built(array, cursor))
        let head = newBlock(span), inside = newBlock(span), after = newBlock(span)
        go(to: head)
        let more = scratch(types.boolType, span)
        emit(.assign(.local(more), .binary(.lt, .copy(.local(cursor)), .constant(.int(UInt64(count), indexType)), mode: .wrapping)), span)
        terminate(.branch(.copy(.local(more)), then: inside, else: after))
        current = inside
        try scoped(block: false, span) {
            let index = $0.scratch($0.indexType, span)
            $0.emit(.assign(.local(index), .use(.copy(.local(cursor)))), span)
            let element = try $0.consume(value)
            $0.emit(.storeUnaligned(built.appending(.index(index)), element), span)
        }
        emit(.assign(.local(cursor), .binary(.add, .copy(.local(cursor)), .constant(.int(1, indexType)), mode: .wrapping)), span)
        terminate(.goto(head))
        current = after
        frames.removeLast()
        if let destination { emit(.assign(destination, .use(consumption(built))), span) }
    }

    /// The receiver of `a.f` or `a?.f`.
    func memberBase(_ expr: ExprID) -> ExprID? {
        switch ast.arena[expr].kind {
        case .member(let base, _), .optionalMember(let base, _): return base
        default: return nil
        }
    }

    /// `a?.f(x)`: when `a` is `nil`, nothing more happens and the result is `nil`
    /// (§9). Otherwise it is `f(x)` on what `a` holds.
    private mutating func lowerChainedCall(
        _ expr: ExprID, callee: ExprID, base: ExprID, info: CallInfo, args: [CallArg], into destination: MIRPlace?
    ) throws {
        let span = ast.arena[expr].span
        // Numeric methods and declared ones: a receiver of either is passed as
        // the call without `?.` passes it.
        let numeric: Set<BuiltinMember> = [
            .to, .toWrapping, .toChecked, .toSaturating, .addingChecked, .subtractingChecked, .multiplyingChecked,
            .addingSaturating, .subtractingSaturating, .multiplyingSaturating, .dividingChecked, .remainderChecked,
        ]
        var taken: ParamMode? = nil
        switch info.callee {
        case .builtin(let member) where numeric.contains(member):
            break
        case .function(let symbol), .method(let symbol):
            guard case .func(let function) = symbols[symbol], !function.isBuiltin, function.ownerType != nil else {
                throw Unlowered(span: span, what: "this call through `?.`")
            }
            taken = function.receiverMode ?? .read
        default:
            throw Unlowered(span: span, what: "this call through `?.`")
        }
        guard case .optional(let held) = types[type(of: base)],
              let written = program.lowering.chainedResults[file]?[callee] else {
            throw Unlowered(span: span, what: "this call through `?.`")
        }
        let given = concrete(written)
        let whole = type(of: expr)
        var optional = try materialize(base)
        // A `sink` method takes what is held, and the Optional ends with it.
        let takes = taken == .sink && !properties.isCopyable(held)
        if takes {
            let owned = MIRPlace.local(temporary(type(of: base), ast.arena[base].span))
            emit(.assign(owned, .use(consumption(optional))), span)
            optional = owned
        }
        let after = newBlock(span)
        let branch = branchOnNil(optional, span)
        current = branch.some
        // What a `sink` method takes is moved by the call itself, so that an
        // argument that leaves early destroys the whole Optional, once.
        chainedReceivers[base] = (optional.appending(.payload(case: 1, field: 0)), held)
        chainedCalls[expr] = given
        defer { (chainedReceivers[base], chainedCalls[expr]) = (nil, nil) }
        if let destination, given != whole {
            let value = temporary(given, span)
            try lowerCall(expr, callee: callee, args: args, into: .local(value))
            let part = given == types.unitType ? Operand.constant(.unit) : consumption(.local(value))
            emit(.assign(destination, .aggregate(whole, case: 1, [part])), span)
        } else {
            try lowerCall(expr, callee: callee, args: args, into: destination)
        }
        if takes { emit(.dissolve(optional), span) }
        terminate(.goto(after))
        current = branch.none
        if takes { emit(.dissolve(optional), span) }
        if let destination { emit(.assign(destination, .aggregate(whole, case: 0, [])), span) }
        go(to: after)
    }

    /// The call itself, and what becomes of its result.
    mutating func finishCall(_ call: Call, _ header: MIRFunction, _ expr: ExprID, into destination: MIRPlace?, _ span: SourceSpan) {
        // A call that fixes an abstract error set as empty gives the value alone (§9).
        if let parts = properties.result(header.result), parts.error == types.neverType, type(of: expr) == parts.ok {
            let local = temporary(header.result, span)
            emit(.call(call, destination: .local(local)), span)
            if let destination, parts.ok != types.unitType {
                emit(.assign(destination, .reinterpret(consumption(.local(local)), parts.ok)), span)
            }
            return
        }
        emitCall(call, header, into: destination, span)
    }

    mutating func emitCall(_ call: Call, _ header: MIRFunction, into destination: MIRPlace?, _ span: SourceSpan) {
        if header.returnsNever {
            emit(.call(call, destination: nil), span)
            cut(.unreachable, span)
        } else if header.result == types.unitType {
            emit(.call(call, destination: nil), span)
        } else if let destination {
            emit(.call(call, destination: destination), span)
        } else {
            let local = temporary(header.result, span)
            emit(.call(call, destination: .local(local)), span)
        }
    }

    /// What a call of `symbol` runs here, and the arguments of that instance:
    /// a requirement is the method of the conformance of the now concrete `Self`.
    mutating func resolve(
        _ symbol: SymbolID, _ function: FuncSymbol, _ info: CallInfo, base: ExprID?, _ span: SourceSpan
    ) throws -> (symbol: SymbolID, arguments: MIRLowering.Arguments) {
        var found: MIRLowering.Arguments = [:]
        for (param, value) in info.substitution {
            if case .type(let given) = value { found[param] = .type(concrete(given)) }
            else { found[param] = program.rules.substitute(argument: value, with: arguments) }
        }
        guard let owner = function.ownerType else { return (symbol, found) }
        // The receiver, or the type a static method is named through.
        var receiver: TypeID? = nil
        if let base {
            receiver = type(of: base)
            if case .metatype(let inner) = types[receiver!] { receiver = concrete(inner) }
        }
        if case .protocol = symbols[owner] {
            guard let receiver else { throw Unlowered(span: span, what: "this requirement") }
            return try lowering.implementation(of: symbol, function, protocol: owner, for: receiver, found, span)
        }
        if let receiver, case .nominal(owner, let args) = types[receiver] {
            found.merge(program.rules.buildSubstitution(params: lowering.genericParams(of: owner), args: args)) { $1 }
        }
        return (symbol, found)
    }


    /// Whether evaluating this can change nothing.
    private func isInert(_ expr: ExprID) -> Bool {
        switch ast.arena[expr].kind {
        case .intLiteral, .floatLiteral, .stringLiteral, .byteStringLiteral, .byteCharLiteral, .boolLiteral,
             .nilLiteral, .unitLiteral, .ident, .selfLower, .implicitMember:
            return true
        case .member(let base, _):
            return isInert(base)
        default:
            return false
        }
    }

    /// §5.6: whether something in a call of these may write what one of them was
    /// read from, after it was read. An `&` and an `inout` receiver or capability
    /// do, and so may anything that has to be run.
    func mayWrite(_ args: [CallArg], receiver: ExprID?, inoutReceiver: Bool, row: [CapEntry]) -> Bool {
        inoutReceiver || row.contains { $0.isInout } || args.contains { $0.isInout || !isInert($0.expr) }
            || receiver.map { !isInert($0) } == true
    }

    /// Runs `body`, the arguments of one call, with what is said of their copies.
    mutating func copying<T>(_ copies: Bool, _ body: (inout FunctionBuilder) throws -> T) rethrows -> T {
        let before = copiesArguments
        copiesArguments = copies
        defer { copiesArguments = before }
        return try body(&self)
    }

    /// One argument, as its parameter takes it (§9.7).
    mutating func argument(
        _ expr: ExprID, mode: ParamMode, byPointer pointer: Bool, expected: TypeID? = nil
    ) throws -> Operand {
        let span = ast.arena[expr].span
        if let expected, case .function(_, _, true, _, _, _, _, _) = types[expected] { expectedTypes[expr] = expected }
        switch mode {
        case .inout:
            if try wraps(expr) > 0 { throw Unlowered(span: span, what: "this conversion") }
            // A `dyn P` view formed here has its two words here.
            let place: MIRPlace
            if isConverted(expr) { place = try wrapped(expr) }
            else if let found = try self.place(of: expr) { place = found }
            else { throw Unlowered(span: span, what: "this `inout` argument") }
            // What goes as its two words has nothing to write back.
            if !pointer {
                let local = scratch(properties.type(of: place, in: f), span)
                emit(.assign(.local(local), .use(.copy(place))), span)
                return .copy(.local(local))
            }
            return .copy(.local(addressTemporary(place, writable: true, span)))
        case .sink:
            return try consume(expr)
        case .read:
            if pointer {
                // Taken before what is inside lowers its own calls, which each
                // say for themselves.
                let copies = copiesArguments
                copiesArguments = false
                var place = try materialize(expr)
                // What is copied out is taken now: the callee sees it as it was here.
                let type = properties.type(of: place, in: f)
                if copies, program.rules.isEscapable(type),
                   program.rules.isImplicitlyCopyable(type, typeParamBounds: [:], size: { properties.layout.layout(of: $0)?.size }) {
                    let local = scratch(type, span)
                    emit(.assign(.local(local), .use(.copy(place))), span)
                    place = .local(local)
                }
                return .copy(.local(addressTemporary(place, writable: false, span)))
            }
            if try wraps(expr) > 0 || isConverted(expr) { return .copy(try wrapped(expr)) }
            if let value = try constant(expr) { return .constant(value) }
            let local = scratch(type(of: expr), span)
            emit(.assign(.local(local), .use(.copy(try materialize(expr)))), span)
            return .copy(.local(local))
        }
    }

    /// An omitted default is evaluated at its parameter's place (§7.2).
    mutating func defaultArgument(
        _ symbol: SymbolID, _ index: Int, mode: ParamMode, byPointer: Bool, _ callee: MIRLowering.Arguments, _ span: SourceSpan
    ) throws -> Operand {
        guard let (declFile, decl) = lowering.bodies[symbol], index < decl.params.count,
              let value = decl.params[index].defaultValue else {
            throw Unlowered(span: span, what: "this default")
        }
        let saved = (file, arguments)
        (file, arguments) = (declFile, callee)
        defer { (file, arguments) = saved }
        return try argument(value, mode: mode, byPointer: byPointer)
    }

    private mutating func lowerBuiltin(_ member: BuiltinMember, _ expr: ExprID, named: ExprID, args: [CallArg], into destination: MIRPlace?) throws {
        let span = ast.arena[expr].span
        if let base = memberBase(named),
           try lowerAtomicBuiltin(member, expr, base: base, args: args, into: destination) { return }
        if try lowerPointerBuiltin(member, expr, named: named, args: args, into: destination) { return }
        guard let base = memberBase(named) else { throw Unlowered(span: span, what: "`\(member.rawValue)`") }
        if try lowerViewBuiltin(member, expr, base: base, args: args, into: destination) { return }
        if try lowerNumericBuiltin(member, expr, base: base, args: args, into: destination) { return }
        // `cell.ptr()` is where the cell itself is (§12.1).
        if member == .ptr, case .nominal(let sym, _) = types[type(of: base)], sym == symbols.rawCellSym {
            let held = try materialize(base)
            if let destination { emit(.assign(destination, .addressOf(held)), span) }
            return
        }
        let source = type(of: base)
        let target = type(of: expr)
        // And `unwrap` gives back the value it has the layout of.
        if member == .unwrap, case .nominal(let sym, _) = types[source], sym == symbols.rawCellSym {
            let value = try consume(base)
            if let destination { emit(.assign(destination, .reinterpret(value, target)), span) }
            return
        }
        func store(_ rvalue: Rvalue, _ builder: inout FunctionBuilder) {
            if let destination { builder.emit(.assign(destination, rvalue), span) }
        }
        if member == .mapError {
            try lowerMapError(expr, base: base, args: args, into: destination)
            return
        }
        if member == .withElement || member == .withMutElement {
            try lowerWithElement(expr, base: base, args: args, mutable: member == .withMutElement, into: destination)
            return
        }
        // `Str.from(utf8:)` (§4.4): the two words of the span, if they are text.
        if member == .from, args.count == 1, case .metatype(let inner) = types[source], case .primitive(.str) = types[inner] {
            let input = try operand(args[0].expr)
            let span_ = scratch(self.type(of: args[0].expr), span)
            emit(.assign(.local(span_), .use(input)), span)
            let result = destination ?? .local(temporary(target, span))
            let valid = scratch(types.boolType, span)
            emit(.assign(.local(valid), .validUTF8(.local(span_))), span)
            let some = newBlock(span), none = newBlock(span), after = newBlock(span)
            terminate(.branch(.copy(.local(valid)), then: some, else: none))
            current = some
            let text = scratch(inner, span)
            emit(.assign(.local(text), .reinterpret(.copy(.local(span_)), inner)), span)
            emit(.assign(result, .aggregate(target, case: 1, [.copy(.local(text))])), span)
            go(to: after)
            current = none
            emit(.assign(result, .aggregate(target, case: 0, [])), span)
            go(to: after)
            current = after
            return
        }
        // `E.from(raw:)` on a raw-value enum (§6.3).
        if member == .from, args.count == 1,
           case .metatype(let inner) = types[source],
           let enumType = Optional(concrete(inner)),
           case .nominal(let sym, _) = types[enumType],
           case .enum(let e) = symbols[sym], e.rawType != nil {
            let input = try operand(args[0].expr)
            let result = destination ?? .local(temporary(target, span))
            let entry = current
            let none = newBlock(span), after = newBlock(span)
            let tags = properties.tags(of: enumType)
            var cases: [(Tag, BlockID)] = []
            for (index, tag) in tags.enumerated() {
                let hit = newBlock(span)
                cases.append((tag, hit))
                current = hit
                let value = scratch(enumType, span)
                emit(.assign(.local(value), .aggregate(enumType, case: index, [])), span)
                emit(.assign(result, .aggregate(target, case: 1, [.copy(.local(value))])), span)
                terminate(.goto(after))
            }
            current = none
            emit(.assign(result, .aggregate(target, case: 0, [])), span)
            terminate(.goto(after))
            current = entry
            terminate(.switchInt(input, cases, otherwise: none))
            current = after
            return
        }
        if case .optional(let inner) = types[source], [.take, .put, .replace].contains(member) {
            guard let place = try place(of: base) else { throw Unlowered(span: span, what: "`\(member.rawValue)` of this") }
            let value = try member == .take ? nil : consume(args[0].expr)
            if member == .put {
                // `put` traps if the slot is occupied (§5.7).
                let tag = scratch(types.intType, span), empty = scratch(types.boolType, span)
                emit(.assign(.local(tag), .discriminant(place)), span)
                emit(.assign(.local(empty), .binary(.eq, .copy(.local(tag)), .constant(.int(0, types.intType)), mode: .wrapping)), span)
                try check(.use(.copy(.local(empty))), expected: true, .occupied, span)
                // What it held is `nil`, which ends without running anything.
                emit(.dissolve(place), span)
            } else {
                let result = destination ?? .local(temporary(source, span))
                emit(.assign(result, .use(.move(place))), span)
            }
            if let value {
                emit(.assign(place, .aggregate(types.optional(inner), case: 1, [value])), span)
            } else {
                emit(.assign(place, .aggregate(source, case: 0, [])), span)
            }
            return
        }
        let table = types
        let isNumber = { (t: TypeID) in table.isInteger(t) || table.isFloat(t) }
        guard isNumber(source) else { throw Unlowered(span: span, what: "`\(member.rawValue)`") }
        switch member {
        case .to, .toWrapping, .toSaturating:
            let value = try operand(base)
            if member == .to && !trapRules.isLossless(from: source, to: target) {
                try check(.fits(value, target), expected: true, .conversion, span)
            }
            store(.convert(value, target, saturating: member == .toSaturating), &self)
        case .addingSaturating, .subtractingSaturating, .multiplyingSaturating,
             .addingChecked, .subtractingChecked, .multiplyingChecked:
            let op: BinaryOp
            switch member {
            case .addingSaturating, .addingChecked: op = .add
            case .subtractingSaturating, .subtractingChecked: op = .sub
            default: op = .mul
            }
            let a = try operand(base), b = try operand(args[0].expr)
            if member == .addingSaturating || member == .subtractingSaturating || member == .multiplyingSaturating {
                store(.binary(op, a, b, mode: .saturating), &self)
            } else {
                let value = scratch(source, span), flag = scratch(types.boolType, span)
                emit(.assign(.local(value), .binary(op, a, b, mode: .wrapping)), span)
                emit(.assign(.local(flag), .overflows(op, a, b)), span)
                store(.aggregate(target, case: nil, [.copy(.local(value)), .copy(.local(flag))]), &self)
            }
        default:
            throw Unlowered(span: span, what: "`\(member.rawValue)`")
        }
    }
}
