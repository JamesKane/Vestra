import VestraCore
import VestraDiagnostics
import VestraSyntax

// §12.3: what an `@extern` signature may hold, and `p.asFunction[F]()`.
extension SemaRules {
    /// The conventions `@extern` names, as a function type counts them from 1.
    public static let foreignConventionNames = ["C", "efiapi", "sysv64", "win64", "aapcs", "aapcs64"]
}

extension TypeChecker {
    static let conventions = SemaRules.foreignConventionNames

    /// The convention of an `@extern` attribute, counted from 1; 0 when there is none.
    func conventionIndex(_ attributes: [Attribute], in ast: SourceFileAST) -> Int {
        guard let attribute = attributes.first(where: { $0.name == "extern" }) else { return 0 }
        guard let argument = attribute.args.first, case .stringLiteral(let text) = ast.arena[argument.expr].kind,
              let index = Self.conventions.firstIndex(of: text.trimmingCharacters(in: ["\""])) else { return 1 }
        return index + 1
    }

    /// Whether C has this type.
    private func isForeignType(_ type: TypeID, seen: Set<TypeID> = []) -> Bool {
        if seen.contains(type) || type == types.errorType { return true }
        switch types[type] {
        case .primitive(let p):
            return p.isNumeric || p == .bool
        case .function(let traits, _, _, _, _, _, _, _):
            return traits.contains(.pointer) && traits.convention != 0
        case .optional(let inner):
            if case .nominal(let sym, _) = types[inner] { return sym == symbols.ptrSym || sym == symbols.mutPtrSym }
            if case .function = types[inner] { return isForeignType(inner, seen: seen) }
            return false
        case .nominal(let sym, _):
            if sym == symbols.ptrSym || sym == symbols.mutPtrSym { return true }
            switch symbols[sym] {
            case .enum(let e):
                return e.rawType != nil
            case .struct(let s):
                let laidOutAsC = s.attributes.contains { attribute in
                    attribute.name == "repr" && attribute.args.contains { argument in
                        guard let ast = allASTs[s.declFileID], case .ident(let name) = ast.arena[argument.expr].kind else { return false }
                        return name == "C" || name == "union"
                    }
                }
                return laidOutAsC && rules.conforms(type, to: symbols.trivialProtoSym, typeParamBounds: typeParamBounds)
                    && s.fields.allSatisfy { field in
                        var held = field.type
                        while case .array(let element, _) = types[held] { held = element }
                        return isForeignType(held, seen: seen.union([type]))
                    }
            default:
                return false
            }
        default:
            return false
        }
    }

    /// Whether the value holds, at any depth of fields, an `@extern fn` without
    /// `Extern` in its row.
    private func hidesForeignCall(_ type: TypeID, seen: Set<TypeID> = []) -> Bool {
        if seen.contains(type) { return false }
        let next = seen.union([type])
        switch types[type] {
        case .function(let traits, _, _, _, _, let row, _, _):
            guard traits.contains(.pointer), traits.convention != 0, let extern = symbols.builtinCapabilities["Extern"] else { return false }
            return !row.contains { $0.cap == types.intern(.nominal(extern, [])) }
        case .optional(let inner): return hidesForeignCall(inner, seen: next)
        case .array(let element, _): return hidesForeignCall(element, seen: next)
        case .nominal(let symbol, _):
            guard case .struct(let s) = symbols[symbol] else { return false }
            return s.fields.contains { hidesForeignCall($0.type, seen: next) }
        default: return false
        }
    }

    /// Judged once every type's fields are known.
    func checkForeignSignatures() {
        for signature in foreignSignatures {
            func reject(_ message: String) {
                diagnostics.error(.typeMismatch, "\(message) (§12.3)", at: signature.span)
            }
            for type in signature.params where !isForeignType(type) {
                reject("C has no type like `\(types.format(type, symbols: symbols))`, so an `@extern` function cannot take it")
            }
            let result = signature.result
            if result != types.unitType && result != types.neverType && !isForeignType(result) {
                reject("C has no type like `\(types.format(result, symbols: symbols))`, so an `@extern` function cannot return it")
            }
            // C may put any function where Vestra takes one from it.
            if let foreign = signature.isForeign {
                for type in foreign ? [result] : signature.params where hidesForeignCall(type) {
                    reject("a function that comes from C has `Extern` in its row")
                }
            }
            if signature.hasSink {
                reject("C takes a value or a pointer, so a parameter of an `@extern` signature is not `sink`")
            }
            if signature.isGeneric { reject("an `@extern` function is not generic") }
            if signature.throwsType != nil {
                reject("an `@extern` function cannot throw: C cannot receive an error")
            }
            for entry in signature.row {
                guard case .nominal(let sym, _) = types[entry.cap], symbols.builtinCapabilities.values.contains(sym), !isSuspend(entry.cap) else {
                    reject("an `@extern` function takes only built-in markers: C cannot pass `\(types.format(entry.cap, symbols: symbols))`")
                    continue
                }
            }
        }
        foreignSignatures = []
    }

    /// `p.asFunction[F]()`.
    func asFunction(_ target: TypeID, at span: SourceSpan) -> TypeID {
        requireBuiltinCapability(["Extern"], operation: "`asFunction`", at: span)
        var fits = target == types.errorType
        if case .function(let traits, _, _, _, _, let row, _, _) = types[target],
           traits.contains(.pointer), traits.convention != 0, let externSym = symbols.builtinCapabilities["Extern"] {
            fits = row.contains { $0.cap == types.intern(.nominal(externSym, [])) }
        }
        if !fits {
            diagnostics.error(.typeMismatch, "`asFunction` gives an `@extern fn` type with `Extern` in its row (§12.3)", at: span)
        }
        return types.function(returnType: target)
    }
}

struct ForeignSignature {
    let params: [TypeID]
    let result: TypeID
    let throwsType: TypeID?
    let row: [CapEntry]
    let span: SourceSpan
    /// Whether it is a function that comes from C; `nil` for a type.
    var isForeign: Bool? = nil
    var isGeneric = false
    var hasSink = false
}
