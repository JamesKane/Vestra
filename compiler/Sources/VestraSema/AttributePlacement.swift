import VestraCore
import VestraDiagnostics
import VestraSyntax

// Where each attribute is written and what it is given, as the sections that
// define them say (§4.3, §5.4, §6.3, §7, §9.1, §12).
extension TypeChecker {
    /// What an attribute can be written on.
    enum AttributeSite: String {
        case function, requirement = "protocol requirement", `static`, `struct`, `enum`, `protocol`
        case `extension`, derive, field, `deinit`, const, typeAlias = "typealias"
    }

    private static let attributeSites: [String: Set<AttributeSite>] = [
        "asserted": [.extension],
        "bits": [.field],
        "bounded": [.function, .requirement],
        "cpu": [.function],
        "discardable": [.function, .requirement],
        "disjoint": [.function, .requirement],
        "extern": [.function, .static],
        "inline": [.function],
        "interrupt": [.function],
        "naked": [.function],
        "nofp": [.function, .requirement, .deinit],
        "noinit": [.static],
        "nopanic": [.function, .requirement, .deinit],
        "panic_handler": [.function],
        "repr": [.struct, .static],
        "retroactive": [.extension, .derive],
        "sealed": [.protocol, .struct],
        "section": [.function, .static],
        // Written only in a type.
        "sendable": [],
        "shareable": [],
        "stack": [.function, .requirement],
        "symbol": [.function, .static],
        "threadbound": [.struct, .enum],
        "thread_local": [.static],
        "visibility": [.function, .static],
        "weak": [.function, .static],
        "without": [.function, .requirement, .deinit],
    ]

    private static let bareAttributes: Set<String> = [
        "asserted", "discardable", "disjoint", "interrupt", "naked", "nofp", "noinit", "nopanic", "panic_handler",
        "retroactive", "sealed", "thread_local", "threadbound", "weak",
    ]

    func checkAttributePlacement(_ declID: DeclID, inProtocol: Bool = false) {
        switch currentAST.arena[declID].kind {
        case .function(let fn):
            checkAttributes(fn.attributes, on: inProtocol ? .requirement : .function)
        case .struct(let s):
            checkAttributes(s.attributes, on: .struct)
            for member in s.members {
                switch member {
                case .field(let field): checkAttributes(field.attributes, on: .field)
                case .decl(let id): checkAttributePlacement(id)
                case .deinit(let attributes, _, _, _): checkAttributes(attributes, on: .deinit)
                }
            }
        case .enum(let e):
            checkAttributes(e.attributes, on: .enum)
            for member in e.members {
                switch member {
                case .case: break
                case .decl(let id): checkAttributePlacement(id)
                case .deinit(let attributes, _, _, _): checkAttributes(attributes, on: .deinit)
                }
            }
        case .protocol(let p):
            checkAttributes(p.attributes, on: .protocol)
            for case .decl(let id) in p.members { checkAttributePlacement(id, inProtocol: true) }
        case .extension(let ext):
            checkAttributes(ext.attributes, on: .extension)
            for case .decl(let id) in ext.members { checkAttributePlacement(id) }
        case .const(let c): checkAttributes(c.attributes, on: .const)
        case .static(let st): checkAttributes(st.attributes, on: .static)
        case .derive(let d): checkAttributes(d.attributes, on: .derive)
        case .typeAlias(let alias): checkAttributes(alias.attributes, on: .typeAlias)
        case .comptimeBlock, .moduleAsm: break
        }
    }

    private func checkAttributes(_ attributes: [Attribute], on site: AttributeSite) {
        for attribute in attributes {
            // An unknown one is reported apart, and `@when` has its own rules.
            guard let sites = Self.attributeSites[attribute.name] else { continue }
            if !sites.contains(site) {
                diagnostics.error(.syntax, "`@\(attribute.name)` is not written on a \(site.rawValue)", at: attribute.span)
                continue
            }
            if let problem = argumentProblem(attribute, on: site) {
                diagnostics.error(.syntax, "`@\(attribute.name)` \(problem)", at: attribute.span)
            }
        }
    }

    private func argumentProblem(_ attribute: Attribute, on site: AttributeSite) -> String? {
        let kinds = attribute.args.map { currentAST.arena[$0.expr].kind }
        if Self.bareAttributes.contains(attribute.name) { return kinds.isEmpty ? nil : "takes no argument" }
        func oneOf(_ names: [String]) -> String? {
            if kinds.count == 1, case .implicitMember(let name) = kinds[0], names.contains(name) { return nil }
            return "takes one of \(names.map { "`.\($0)`" }.joined(separator: ", "))"
        }
        func strings(_ count: ClosedRange<Int>) -> Bool {
            count.contains(kinds.count) && kinds.allSatisfy { if case .stringLiteral = $0 { return true }; return false }
        }
        switch attribute.name {
        case "repr" where site == .static:
            // The other layouts are of types (§6.3).
            if kinds.count == 1, case .call(let callee, _) = kinds[0],
               case .ident("align") = currentAST.arena[callee].kind { return nil }
            return "on a `static` is `@repr(align(N))`"
        case "inline": return oneOf(["always", "never", "hint"])
        case "visibility": return oneOf(["default", "hidden", "protected"])
        case "section", "symbol": return strings(1...1) ? nil : "takes one string"
        case "cpu": return strings(1...Int.max) ? nil : "takes the names of features, as strings"
        case "without": return kinds.isEmpty ? "names the capabilities it is without" : nil
        case "bounded": return kinds.isEmpty ? "lists the sources of the result" : nil
        default: return nil
        }
    }
}
