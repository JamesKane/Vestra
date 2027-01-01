import VestraCore
import VestraSema
import VestraSyntax

// The numeric operations of §4.1 and §11 that are not operators, and floats as
// the target computes them (§10).
//
// `+ - * /`, the remainder, fused multiply-add and conversions have one correct
// IEEE-754 answer, which every host gives. What differs between machines is the
// bits of a `NaN` that arithmetic makes, and at run time they differ between
// builds as well, so here it is always the one quiet `NaN`.

extension ComptimeEvaluator {
    func float64(_ result: Double) -> ComptimeValue {
        .float64(result.isNaN ? 0x7ff8_0000_0000_0000 : result.bitPattern)
    }

    func float32(_ result: Float) -> ComptimeValue {
        .float32(result.isNaN ? 0x7fc0_0000 : result.bitPattern)
    }

    /// `minimum` and `maximum` of IEEE 754: `NaN` if either is, and `-0.0`
    /// below `0.0`.
    private func lesser<F: BinaryFloatingPoint>(_ a: F, _ b: F, most: Bool) -> F {
        if a.isNaN { return a }
        if b.isNaN { return b }
        if a == b { return (a.sign == .minus) != most ? a : b }
        return (a < b) != most ? a : b
    }

    /// An integer rounded once, to the nearest and then to even.
    private func rounded<F: BinaryFloatingPoint>(_ value: TargetInt, to: F.Type) -> F {
        let negative = value.isNegative
        var (low, high) = (value.lo, value.hi)
        // A `TargetInt` extends its sign over both words.
        if negative { (low, high) = (0 &- low, ~high &+ (low == 0 ? 1 : 0)) }
        var magnitude: F
        if high == 0 {
            magnitude = F(low)
        } else {
            // The top 64 bits, the last of them set if any bit below was.
            let shift = 64 - high.leadingZeroBitCount
            var top = shift == 64 ? high : high << (64 - shift) | low >> shift
            if low & (shift == 64 ? .max : (1 << shift) - 1) != 0 { top |= 1 }
            magnitude = F(top)
            for _ in 0..<shift { magnitude *= 2 }
        }
        return negative ? -magnitude : magnitude
    }

    /// `value` cut towards zero, in `kind`; `nil` for a `NaN` or what does not fit.
    private func integer(_ value: Double, _ kind: PrimitiveKind) -> TargetInt? {
        let bits = layout.target.pointerBits
        let width = TargetInt.width(of: kind, pointerBits: bits)
        let signed = kind.isSignedInteger
        var bound = 1.0
        for _ in 0..<(signed ? width - 1 : width) { bound *= 2 }
        let cut = value.rounded(.towardZero)
        guard cut >= (signed ? -bound : 0), cut < bound else { return nil }
        let magnitude = abs(cut)
        let two64 = 18_446_744_073_709_551_616.0
        var high = UInt64((magnitude / two64).rounded(.towardZero))
        var low = UInt64(magnitude - Double(high) * two64)
        if cut < 0 { (low, high) = (0 &- low, ~high &+ (low == 0 ? 1 : 0)) }
        return TargetInt(lo: low, hi: high, kind: kind, pointerBits: bits)
    }

    /// `x.to[T]()` and its relatives, for any numbers (§4.1).
    func converted(_ value: ComptimeValue, to target: TypeID, _ member: String, span: SourceSpan) throws -> ComptimeValue {
        let bits = layout.target.pointerBits
        guard case .primitive(let kind) = program.types[target], kind.isNumeric else {
            throw unsupported("this `.\(member)` conversion", at: span)
        }
        func optional(_ made: ComptimeValue?) -> ComptimeValue { .optional(innerType: target, value: made.map { Box($0) }) }
        var made: ComptimeValue
        switch value {
        case .int(let source):
            if kind == .float32 {
                let narrow = rounded(source, to: Float.self)
                if narrow.isInfinite {
                    if member == "toChecked" { return optional(nil) }
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "integer value \(source) out of range for `\(kind.rawValue)`", span: span)
                }
                made = .float32(narrow.bitPattern)
            } else if kind == .float64 {
                made = .float64(rounded(source, to: Double.self).bitPattern)
            } else {
                let fitting = source.converted(to: kind, wrapping: member == "toWrapping", pointerBits: bits)
                if member == "toChecked" { return optional(fitting.map { .int($0) }) }
                if let fitting { return .int(fitting) }
                if member == "toSaturating" {
                    return .int(source.isNegative ? .minValue(kind: kind, pointerBits: bits) : .maxValue(kind: kind, pointerBits: bits))
                }
                throw EvalSignal.fail(tag: .comptimeAssert, message: "integer value \(source) out of range for `\(kind.rawValue)`", span: span)
            }
        case .float32, .float64:
            let source: Double
            if case .float32(let b) = value { source = Double(Float(bitPattern: b)) }
            else if case .float64(let b) = value { source = Double(bitPattern: b) }
            else { source = 0 }
            if kind == .float32 {
                if case .float32 = value { made = value } else {
                    if source.isFinite && Float(source).isInfinite {
                        if member == "toChecked" { return optional(nil) }
                        throw EvalSignal.fail(tag: .comptimeAssert, message: "\(source) is out of range for `\(kind.rawValue)`", span: span)
                    }
                    made = float32(Float(source))
                }
            } else if kind == .float64 {
                if case .float64 = value { made = value } else { made = float64(source) }
            } else {
                let fitting = integer(source, kind)
                if member == "toChecked" { return optional(fitting.map { .int($0) }) }
                if let fitting { return .int(fitting) }
                if member == "toSaturating" {
                    if source.isNaN { return .int(TargetInt(unsigned: 0, kind: kind, pointerBits: bits)) }
                    return .int(source < 0 ? .minValue(kind: kind, pointerBits: bits) : .maxValue(kind: kind, pointerBits: bits))
                }
                throw EvalSignal.fail(tag: .comptimeAssert, message: "\(source) is out of range for `\(kind.rawValue)`", span: span)
            }
        default:
            throw unsupported("this `.\(member)` conversion", at: span)
        }
        return member == "toChecked" ? optional(made) : made
    }

    private func fused(_ a: ComptimeValue, _ b: ComptimeValue, _ c: ComptimeValue, span: SourceSpan) throws -> ComptimeValue {
        switch (a, b, c) {
        case (.float64(let x), .float64(let y), .float64(let z)):
            let (l, m, n) = (Double(bitPattern: x), Double(bitPattern: y), Double(bitPattern: z))
            return float64(n.addingProduct(l, m))
        case (.float32(let x), .float32(let y), .float32(let z)):
            let (l, m, n) = (Float(bitPattern: x), Float(bitPattern: y), Float(bitPattern: z))
            return float32(n.addingProduct(l, m))
        default:
            throw unsupported("this `.mulAdd`", at: span)
        }
    }

    private func extreme(_ a: ComptimeValue, _ b: ComptimeValue, most: Bool, span: SourceSpan) throws -> ComptimeValue {
        switch (a, b) {
        case (.int(let x), .int(let y)): return (x.compare(to: y) < 0) != most ? a : b
        case (.float64(let x), .float64(let y)):
            let (l, r) = (Double(bitPattern: x), Double(bitPattern: y))
            return float64(lesser(l, r, most: most))
        case (.float32(let x), .float32(let y)):
            let (l, r) = (Float(bitPattern: x), Float(bitPattern: y))
            return float32(lesser(l, r, most: most))
        default: throw unsupported("this `.\(most ? "max" : "min")`", at: span)
        }
    }

    /// A method of a number or of lanes of numbers that is not an operator;
    /// `nil` where the call is something else.
    func evalNumericMethod(calleeExpr: ExprID, args: [CallArg], frame: EvalFrame, span: SourceSpan) throws -> ComptimeValue? {
        // `select(mask, t, f)` is the one that is not a method (§11).
        if case .ident("select") = frame.ast.arena[calleeExpr].kind, args.count == 3,
           let symbol = lookupSymbol(name: "select", in: frame),
           case .func(let function) = program.symbols[symbol], function.isBuiltin {
            let parts = try args.map { try evalExpr($0.expr, frame: frame, expectedType: nil) }
            guard case .array(_, let mask) = parts[0], case .array(let element, let first) = parts[1],
                  case .array(_, let second) = parts[2], mask.count == first.count, first.count == second.count else {
                throw unsupported("this `select`", at: span)
            }
            return .array(elementType: element, elements: mask.indices.map { mask[$0] == .bool(true) ? first[$0] : second[$0] })
        }

        var callee = calleeExpr
        var typeArgs: [BracketArg]? = nil
        if case .bracketApply(let inner, let written) = frame.ast.arena[calleeExpr].kind { (callee, typeArgs) = (inner, written) }
        guard case .member(let receiver, let name) = calleeKind(callee, frame) else { return nil }
        let conversions: Set<String> = ["to", "toWrapping", "toChecked", "toSaturating"]
        let methods: Set<String> = [
            "mulAdd", "sum", "min", "max", "shuffle", "laneEq", "laneNe", "laneLt", "laneLe", "laneGt", "laneGe",
            "addingSaturating", "subtractingSaturating", "shiftedWrapping",
        ]
        let converting = conversions.contains(name) && typeArgs?.isEmpty == false
        guard converting || methods.contains(name) else { return nil }
        // A struct or an enum, or a type, may have a method of the same name.
        // A conversion goes by its value where the type is not recorded.
        let type = staticType(of: receiver, frame: frame)
        var lane = type
        var isLanes = false
        if let type, case .array(let element, _) = program.types[type] { (lane, isLanes) = (element, true) }
        if let lane {
            switch program.types[lane] {
            case .primitive(let p) where p.isNumeric: break
            case .intLiteral, .floatLiteral, .typeParam: break
            default: return nil
            }
        }
        // Of the rest, a single number has only `mulAdd` here: `min` and `max` are
        // the library's, and its saturating and wrapping methods are elsewhere.
        if !converting && !isLanes && name != "mulAdd" { return nil }

        let value = try evalExpr(receiver, frame: frame, expectedType: nil)
        if converting {
            let target = resolveBracketArgAsType(typeArgs![0], frame: frame)
            return try converted(value, to: target, name, span: span)
        }
        guard let type else { return nil }
        func argument(_ index: Int, _ expected: TypeID) throws -> ComptimeValue {
            try evalExpr(args[index].expr, frame: frame, expectedType: expected)
        }
        guard case .array(let element, let lanes) = value else {
            guard name == "mulAdd", args.count == 2 else { throw unsupported("this `.\(name)`", at: span) }
            return try fused(value, try argument(0, type), try argument(1, type), span: span)
        }
        func others(_ index: Int) throws -> [ComptimeValue] {
            guard case .array(_, let found) = try argument(index, type), found.count == lanes.count else {
                throw unsupported("this `.\(name)`", at: span)
            }
            return found
        }
        func made(_ elements: [ComptimeValue], of type: TypeID) -> ComptimeValue { .array(elementType: type, elements: elements) }
        switch name {
        case "laneEq", "laneNe", "laneLt", "laneLe", "laneGt", "laneGe":
            let op: BinaryOp = name == "laneEq" ? .eq : name == "laneNe" ? .neq : name == "laneLt" ? .lt
                : name == "laneLe" ? .lte : name == "laneGt" ? .gt : .gte
            return made(try zip(lanes, try others(0)).map { try evalBinaryOp(op, $0, $1, frame: frame, span: span) },
                        of: program.types.boolType)
        case "sum":
            guard let first = lanes.first else {
                return try converted(.int(TargetInt(unsigned: 0, kind: .int, pointerBits: layout.target.pointerBits)),
                                     to: element, "to", span: span)
            }
            return try lanes.dropFirst().reduce(first) { total, next in
                if case .int = total { return try evalBinaryOp(.wrapAdd, total, next, frame: frame, span: span) }
                return try evalBinaryOp(.add, total, next, frame: frame, span: span)
            }
        case "min", "max":
            guard let first = lanes.first else { throw unsupported("`.\(name)` of no lanes", at: span) }
            return try lanes.dropFirst().reduce(first) { try extreme($0, $1, most: name == "max", span: span) }
        case "mulAdd":
            let (b, c) = (try others(0), try others(1))
            return made(try lanes.indices.map { try fused(lanes[$0], b[$0], c[$0], span: span) }, of: element)
        case "addingSaturating", "subtractingSaturating":
            let bits = layout.target.pointerBits
            return made(try zip(lanes, try others(0)).map { a, b in
                guard case .int(let x) = a, case .int(let y) = b else { throw unsupported("this `.\(name)`", at: span) }
                let adding = name == "addingSaturating"
                if let fits = adding ? x.adding(y, wrapping: false, pointerBits: bits)
                    : x.subtracting(y, wrapping: false, pointerBits: bits) { return .int(fits) }
                // Past the end that the second operand pushes towards.
                let down = x.kind.isSignedInteger ? y.isNegative == adding : !adding
                return .int(down ? .minValue(kind: x.kind, pointerBits: bits) : .maxValue(kind: x.kind, pointerBits: bits))
            }, of: element)
        case "shiftedWrapping":
            let left = args[0].label == "left"
            let amounts = try evalExpr(args[0].expr, frame: frame, expectedType: nil)
            guard case .array(_, let by) = amounts, by.count == lanes.count else { throw unsupported("this shift", at: span) }
            let bits = layout.target.pointerBits
            return made(try zip(lanes, by).map { a, b in
                guard case .int(let x) = a, case .int(let y) = b else { throw unsupported("this shift", at: span) }
                let amount = TargetInt(unsigned: y.lo & UInt64(x.bitWidth - 1), kind: .int, pointerBits: bits)
                guard let shifted = left ? x.shiftedLeft(by: amount, pointerBits: bits)
                        : x.shiftedRight(by: amount, pointerBits: bits) else { throw unsupported("this shift", at: span) }
                return .int(shifted)
            }, of: element)
        case "shuffle":
            guard let written = program.lowering.shuffles[frame.fileID]?[calleeExpr],
                  case .list(let values) = written.substituting(frame.typeSubst) else {
                throw unsupported("this `shuffle`", at: span)
            }
            let positions = values.compactMap(\.asInt)
            guard positions.count == values.count, positions.allSatisfy({ lanes.indices.contains($0) }) else {
                throw unsupported("this `shuffle`", at: span)
            }
            return made(positions.map { lanes[$0] }, of: element)
        default:
            throw unsupported("this `.\(name)`", at: span)
        }
    }
}
