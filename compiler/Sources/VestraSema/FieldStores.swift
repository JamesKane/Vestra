import VestraCore
import VestraDiagnostics
import VestraSyntax

// §6.3: what may be done with the fields of a `@repr(packed)` struct.

extension TypeChecker {
    /// The field a member expression names, with the struct that has it.
    func field(_ expr: ExprID) -> (owner: StructSymbol, info: FieldInfo)? {
        guard case .member(let base, let name) = currentAST.arena[expr].kind,
              var type = exprTypes[currentFile]?[base] else { return nil }
        if case .optional(let inner) = types[type] { type = inner }
        guard case .nominal(let sym, _) = types[type], case .struct(let s) = symbols[sym],
              let info = s.fields.first(where: { $0.name == name }) else { return nil }
        return (s, info)
    }

    /// The width of a `@bits(N)` field.
    func bitWidth(of info: FieldInfo) -> Int? {
        guard let argument = info.attributes.first(where: { $0.name == "bits" })?.args.first,
              case .intLiteral(let text) = allASTs[info.declFileID]?.arena[argument.expr].kind else { return nil }
        return Int(text)
    }

    /// The `N` of `@repr(packed)` or `@repr(packed(N))`.
    private func packing(of s: StructSymbol, in fileID: FileID) -> Int? {
        guard let ast = allASTs[fileID] else { return nil }
        for attribute in s.attributes where attribute.name == "repr" {
            for argument in attribute.args {
                switch ast.arena[argument.expr].kind {
                case .ident("packed"): return 1
                case .call(let callee, let args):
                    if case .ident("packed") = ast.arena[callee].kind, let first = args.first,
                       case .intLiteral(let text) = ast.arena[first.expr].kind {
                        return Int(text)
                    }
                default: break
                }
            }
        }
        return nil
    }

    /// A field that may sit at an address no pointer to it could use, or anything
    /// inside one, is only read as a copy or assigned.
    func requireBorrowable(_ expr: ExprID) {
        var current = expr
        while true {
            switch currentAST.arena[current].kind {
            case .member(let base, _):
                if let (owner, info) = field(current), let limit = packing(of: owner, in: info.declFileID),
                   bitWidth(of: info) != nil || (rules.layout(of: info.type)?.align ?? .max) > limit {
                    diagnostics.error(.misalignedBorrow, "`\(info.name)` may be misaligned in `\(owner.name)`: it can be copied or assigned, not borrowed (§6.3)", at: currentAST.arena[expr].span)
                    return
                }
                current = base
            case .bracketApply(let base, _):
                current = base
            default:
                return
            }
        }
    }

    // MARK: - `@bits(N)`

    /// A value stored in `N` bits must fit: a constant that does not is an error, and
    /// any other that is not seen to fit is checked when the program runs.
    func checkBitsStore(_ value: ExprID, into info: FieldInfo) {
        guard let width = bitWidth(of: info), width < 64, types.isInteger(info.type) else { return }
        let signed = isSigned(info.type)
        let span = currentAST.arena[value].span
        if let constant = integerConstant(value) {
            let low: Int64 = signed ? -(1 << (width - 1)) : 0
            let high: Int64 = signed ? (1 << (width - 1)) - 1 : (1 << width) - 1
            if constant < low || constant > high {
                diagnostics.error(.typeMismatch, "\(constant) does not fit in \(width) bits (§6.3)", at: span)
            }
        } else if !isSeenToFit(value, width: width, signed: signed) {
            trappingStores.insert(span)
        }
    }

    private func integerConstant(_ expr: ExprID) -> Int64? {
        if case .int(let n) = evalConstExpr(expr) { return n }
        return nil
    }

    private func isSigned(_ type: TypeID) -> Bool {
        types.format(type, symbols: symbols).hasPrefix("Int")
    }

    private func typeWidth(_ type: TypeID) -> Int? {
        rules.layout(of: type).map { $0.size * 8 }
    }

    /// §9.1 lists what is seen to fit.
    private func isSeenToFit(_ expr: ExprID, width: Int, signed: Bool) -> Bool {
        guard let type = exprTypes[currentFile]?[expr] else { return false }
        if let bits = typeWidth(type), bits <= width, isSigned(type) == signed { return true }
        if let (_, info) = field(expr), let bits = bitWidth(of: info), bits <= width, isSigned(info.type) == signed {
            return true
        }
        guard !signed, case .binary(let op, let lhs, let rhs) = currentAST.arena[expr].kind else { return false }
        if op == .bitAnd {
            return [lhs, rhs].contains { integerConstant($0).map { $0 >= 0 && $0 < (1 << width) } ?? false }
        }
        if op == .shr, let shift = integerConstant(rhs), let bits = typeWidth(type) {
            return Int64(bits) - shift <= Int64(width)
        }
        return false
    }
}
