import VestraCore
import VestraSyntax

/// What a type is called in every image of a program (§13.4): with the modules
/// of what it names, and the same in each build that reads the same interfaces.
extension TypedProgram {
    /// The `fn` type that `addr` gives for a function, with the budget and the
    /// promises that it declares.
    public func addressType(of f: FuncSymbol) -> TypeID {
        var traits = FnTraits.pointer
        if let attribute = f.attributes.first(where: { $0.name == "extern" }) {
            var index = 1
            if let argument = attribute.args.first, case .stringLiteral(let text)? = asts[f.declFileID]?.arena[argument.expr].kind,
               let found = SemaRules.foreignConventionNames.firstIndex(of: text.trimmingCharacters(in: ["\""])) { index = found + 1 }
            traits.formUnion(.convention(index))
        }
        if f.attributes.contains(where: { $0.name == "nofp" }) { traits.insert(.nofp) }
        if let bytes = f.stackBudget { traits.formUnion(.budgeted(bytes)) }
        if !f.without.isEmpty { traits.formUnion(types.withoutTraits(f.without)) }
        return types.function(
            traits: traits, isNoPanic: f.attributes.contains { $0.name == "nopanic" },
            params: f.params.map { FnParamType(mode: $0.mode, type: $0.type) }, capabilities: f.capabilities,
            throwsType: f.throwsType, returnType: f.returnType)
    }

    /// The hash of a type's identity, in hexadecimal.
    public func signature(of type: TypeID) -> String { SHA256.hash(Array(identity(of: type).utf8)) }

    public func identity(of type: TypeID) -> String {
        // What a set holds is in the order of its text, as the table's is another
        // in each build.
        func set(_ parts: [String]) -> String { parts.sorted().joined(separator: ",") }
        func row(_ entries: [CapEntry]) -> String { set(entries.map { ($0.isInout ? "inout " : "") + identity(of: $0.cap) }) }
        func constant(_ one: ConstArgValue) -> String {
            switch one {
            case .string(let bytes): return "text(\(bytes.map(String.init).joined(separator: " ")))"
            case .list(let parts): return "list(\(parts.map(constant).joined(separator: ",")))"
            // Nothing says what it is, so no other image's is the same.
            case .unevaluated(let text): return "unknown(\(text) \(ownMark))"
            default: return "\(one)"
            }
        }
        func argument(_ one: TypeArg) -> String {
            switch one {
            case .type(let t): return identity(of: t)
            case .const(let c): return "const \(constant(c))"
            case .row(let r): return "using(\(row(r)))"
            case .errors(let e): return "throws(\(set(e.map { identity(of: $0) })))"
            case .pin(let name, let value): return "\(name)=\(argument(value))"
            }
        }
        switch types[type] {
        case .primitive(let p): return p.rawValue
        case .nominal(let symbol, let args):
            let arguments = args.isEmpty ? "" : "[\(args.map(argument).joined(separator: ","))]"
            let name = symbols.name(of: symbol)
            let module: ModuleID
            switch symbols[symbol] {
            case .struct(let s): module = s.declModuleID
            case .enum(let e): module = e.declModuleID
            case .protocol(let p): module = p.declModuleID
            default: return "\(name)\(arguments)"
            }
            if symbols[module].fullName.isEmpty { return "\(name)\(arguments)" }
            // One of an image that was opened is no other image's (§13.4).
            let own = ownModules.contains(symbols[module].fullName) ? "\(ownMark)/" : ""
            return "\(own)\(symbols[module].fullName)/\(name)\(arguments)"
        case .array(let element, let count): return "[\(count)]\(identity(of: element))"
        case .optional(let inner): return "optional(\(identity(of: inner)))"
        case .tuple(let elements): return "(\(elements.map { identity(of: $0) }.joined(separator: ",")))"
        case .function(let traits, let isNoPanic, let isNonescaping, let brands, let params, let capabilities, let thrown, let result):
            // What the table numbers is written out.
            let flags = traits.rawValue & 0xff & ~FnTraits.named.rawValue
            return "fn{\(flags) \(traits.convention) \(traits.budget.map(String.init) ?? "-") \(isNoPanic) \(isNonescaping) "
                + "\(brands.joined(separator: " ")) without(\(set(types.without(of: traits).map { identity(of: $0) })))}"
                + "(\(params.map { "\($0.mode.rawValue) \(identity(of: $0.type))" }.joined(separator: ",")))"
                + "using(\(row(capabilities)))throws(\(set(types.errorMembers(thrown).map { identity(of: $0) })))->\(identity(of: result))"
        case .errorSet(let members): return "errors(\(set(members.map { identity(of: $0) })))"
        case .dynBound(let bounds): return "dyn(\(set(bounds.map { identity(of: $0) })))"
        case .metatype(let inner): return "type(\(identity(of: inner)))"
        default:
            // None of these is in the type of a value that could be found.
            return "?\(types.format(type, symbols: symbols))"
        }
    }

    /// Whether a value of the type is or holds, at any depth, what a `read`
    /// borrow can write (§12.4).
    public func holdsInterior(_ type: TypeID, _ seen: Set<TypeID> = []) -> Bool {
        if seen.contains(type) { return false }
        if case .nominal(let symbol, _) = types[type], symbol == symbols.rawCellSym || symbol == symbols.atomicSym { return true }
        return rules.directHeldTypes(of: type).contains { holdsInterior($0, seen.union([type])) }
    }
}

extension TypeChecker {
    /// What is found in a `loadable` image is a function, and the call says of
    /// which type: nothing but the call describes it (§13.4).
    func checkFoundTypes() {
        // A package of that name may be the user's own. Of one that is known by
        // its interface only what it declares can tell.
        guard build.opensImages else { return }
        func isLoadError(_ type: TypeID?) -> Bool {
            guard let type else { return false }
            return types.errorMembers(type).contains {
                if case .nominal(let symbol, _) = types[$0], case .struct(let s) = symbols[symbol] {
                    return s.name == "LoadError" && symbols[s.declModuleID].fullName == "image"
                }
                return false
            }
        }
        for call in genericCalls {
            guard case .func(let f) = symbols[call.callee], f.name == "find", symbols[f.declModuleID].fullName == "image",
                  let owner = f.ownerType, symbols.name(of: owner) == "Image", f.genericParams.count == 1, isLoadError(f.throwsType), let argument = call.arguments[f.genericParams[0].symbol],
                  case .type(let type) = argument else { continue }
            if case .function(let traits, _, _, _, _, _, _, _) = types[type], traits.contains(.pointer) { continue }
            if type == types.errorType { continue }
            diagnostics.error(
                .typeMismatch, "what is found in an image is an `fn` type, written or inferred here, and `\(types.format(type, symbols: symbols))` is none (§13.4)",
                at: call.span)
        }
    }
}
