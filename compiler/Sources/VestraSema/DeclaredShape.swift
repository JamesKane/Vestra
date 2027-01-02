import VestraCore
import VestraDiagnostics
import VestraSyntax

// What a function's attributes ask of the way it is written (§5.4, §12.3).
extension TypeChecker {
    func checkDeclaredShape(_ fn: FuncDecl, _ sym: FuncSymbol) {
        if fn.attributes.contains(where: { $0.name == "extern" }) {
            foreignSignatures.append(ForeignSignature(
                params: sym.params.map(\.type), result: sym.returnType, throwsType: sym.throwsType,
                row: sym.capabilities, span: sym.span, isForeign: fn.body == nil, isGeneric: !sym.genericParams.isEmpty,
                hasSink: sym.params.contains { $0.mode == .sink }))
            if fn.body == nil, let weak = fn.attributes.first(where: { $0.name == "weak" }) {
                diagnostics.error(.typeMismatch, "`@weak` marks a `static`, not a foreign function (§13)", at: weak.span)
            }
        }
        let named = Set(fn.attributes.map(\.name))
        // An interface leaves out the bodies that are in another image (§13.1).
        if fn.body == nil && !named.contains("extern") && allASTs[sym.declFileID]?.isInterface != true {
            diagnostics.error(.typeMismatch, "`\(fn.name)` needs a body, or `@extern` to refer to a foreign one", at: fn.span)
        }
        for attribute in fn.attributes {
            switch attribute.name {
            case "extern":
                checkConvention(attribute)
            case "bounded" where attribute.args.isEmpty:
                diagnostics.error(.typeMismatch, "the list of `@bounded` is not empty (§5.4)", at: attribute.span)
            default:
                break
            }
        }
        let isNaked = named.contains("naked"), isInterrupt = named.contains("interrupt")
        if isNaked, let body = fn.body, !isOneAsmBlock(body) {
            diagnostics.error(.typeMismatch, "the body of a `@naked` function is one `asm` block with only `const` and `sym` operands, in `with Asm` (§12.3)", at: fn.span)
        }
        if isNaked && !isInterrupt && !named.contains("extern") && (!fn.params.isEmpty || sym.returnType != types.unitType) {
            diagnostics.error(.typeMismatch, "a `@naked` function with parameters or a result names its convention, as `@extern(\"C\")` does (§12.3)", at: fn.span)
        }
        if isInterrupt && sym.ownerType != nil && !sym.isStatic {
            diagnostics.error(.interruptRow, "an `@interrupt` handler has no receiver: it is a function or a `static` method (§12.3)", at: fn.span)
        }
        if isInterrupt && !sym.params.isEmpty {
            var isFrame = sym.params.count == 1 && sym.params[0].mode == .inout
            if isFrame, case .nominal(let id, _) = types[sym.params[0].type], case .struct(let frame) = symbols[id], frame.isC {} else { isFrame = false }
            if !isFrame {
                diagnostics.error(.interruptRow, "an `@interrupt` handler has no parameters, or one `inout` frame of a `@repr(C)` struct (§12.3)", at: fn.span)
            }
        }
    }

    func namedFeatures(_ attributes: [Attribute], in ast: SourceFileAST) -> Set<String> {
        Set(attributes.filter { $0.name == "cpu" }.flatMap(\.args).compactMap { argument in
            if case .stringLiteral(let text) = ast.arena[argument.expr].kind { return text }
            return nil
        })
    }

    /// Calling or naming a `@cpu` function needs `Asm`, except where the same features
    /// are already on (§12.3).
    func requireFeatures(of f: FuncSymbol, at span: SourceSpan) {
        guard f.attributes.contains(where: { $0.name == "cpu" }), let ast = allASTs[f.declFileID],
              !namedFeatures(f.attributes, in: ast).isSubset(of: cpuFeatures) else { return }
        requireBuiltinCapability(["Asm"], operation: "using `@cpu` function `\(f.name)`", at: span)
    }

    private func isOneAsmBlock(_ body: Block) -> Bool {
        var block = body
        // The `with` may be a statement or the block's value.
        while block.statements.count == 1 {
            let statement = currentAST.arena[block.statements[0]].kind
            switch statement {
            case .with(_, let inner, _):
                block = inner
            case .asm(let args, _):
                return args.allSatisfy { arg in
                    switch arg.kind {
                    case .volatile, .constant, .symbol, .options, .clobbers: return true
                    case .input, .output, .inout, .lateOutput: return false
                    }
                }
            default:
                return false
            }
        }
        return false
    }

    func checkConvention(_ attribute: Attribute) {
        guard let argument = attribute.args.first, attribute.args.count == 1,
              case .stringLiteral(let text) = currentAST.arena[argument.expr].kind else {
            diagnostics.error(.typeMismatch, "`@extern` names one convention, as in `@extern(\"C\")`", at: attribute.span)
            return
        }
        let name = text.trimmingCharacters(in: ["\""])
        let needs: String?
        switch name {
        case "C", "efiapi": needs = nil
        case "sysv64", "win64": needs = "x86_64"
        case "aapcs": needs = "arm-"
        case "aapcs64": needs = "a"
        default:
            diagnostics.error(.typeMismatch, "`\(name)` is not a calling convention (§12.3)", at: attribute.span)
            return
        }
        let triple = target.triple
        let fits: Bool
        switch needs {
        case nil: fits = true
        case "a": fits = triple.hasPrefix("aarch64") || triple.hasPrefix("arm64")
        case .some(let prefix): fits = triple.hasPrefix(prefix)
        }
        if !fits {
            diagnostics.error(.typeMismatch, "the target `\(triple)` has no `\(name)` convention (§12.3)", at: attribute.span)
        }
    }
}
