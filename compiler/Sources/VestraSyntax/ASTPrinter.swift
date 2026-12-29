/// Complete, deterministic S-expression dumper for `vestrac dump-ast` and snapshot tests.
public struct ASTPrinter {
    private let ast: SourceFileAST
    private var output: String = ""
    private var indent: Int = 0

    public init(ast: SourceFileAST) {
        self.ast = ast
    }

    public mutating func printFile() -> String {
        output = ""
        line("(file")
        indent += 2
        if let mod = ast.moduleName {
            line("(module \(mod.joined))" + (ast.fileGates.isEmpty ? "" : " (gated)"))
        }
        for forbid in ast.forbids {
            let caps = forbid.capabilities.map { formatType($0) }.joined(separator: ", ")
            line("(forbid \(caps))")
        }
        for imp in ast.imports {
            line("(import \(imp.path.joined))")
        }
        for decl in ast.declarations {
            printDecl(decl)
        }
        indent -= 2
        line(")")
        return output
    }

    private mutating func line(_ text: String) {
        output += String(repeating: " ", count: indent) + text + "\n"
    }

    // MARK: - Declarations

    private mutating func printDecl(_ id: DeclID) {
        let node = ast.arena[id]
        switch node.kind {
        case .function(let fn):
            var parts: [String] = []
            if !fn.attributes.isEmpty {
                parts.append(fn.attributes.map { formatAttribute($0) }.joined(separator: " "))
            }
            let mods = [
                fn.visibility.rawValue,
                fn.isComptime ? "comptime" : nil,
                fn.isStatic ? "static" : nil,
                fn.receiverMode?.rawValue,
            ].compactMap { $0 }.joined(separator: " ")
            parts.append("[\(mods)]")
            let gens = formatGenericParams(fn.generics)
            let params = fn.params.map { formatFuncParam($0) }.joined(separator: ", ")
            let eff = formatEffects(fn.effects)
            let ret = fn.returnType.map { " -> \(formatType($0))" } ?? ""
            let wh = formatWhere(fn.whereClause)
            let head = "(func \(parts.joined(separator: " ")) \(fn.name)\(gens)(\(params))\(eff)\(ret)\(wh)"
            if let body = fn.body {
                line(head)
                indent += 2
                printBlock(body)
                indent -= 2
                line(")")
            } else {
                line("\(head))")
            }

        case .struct(let s):
            let attrs = formatAttrsPrefix(s.attributes)
            let mods = ([s.visibility.rawValue] + s.modifiers.map { $0.rawValue }).joined(separator: " ")
            let gens = formatGenericParams(s.generics)
            let wh = formatWhere(s.whereClause)
            line("(struct \(attrs)[\(mods)] \(s.name)\(gens)\(wh)")
            indent += 2
            for member in s.members {
                switch member {
                case .field(let f):
                    let fAttrs = formatAttrsPrefix(f.attributes)
                    let kw = f.isMutable ? "var" : "let"
                    line("(field \(fAttrs)[\(f.visibility.rawValue)] \(kw) \(f.name): \(formatType(f.type)))")
                case .decl(let d):
                    printDecl(d)
                case .deinit(let dAttrs, let dVis, let body, _):
                    line("(deinit \(formatAttrsPrefix(dAttrs))[\(dVis.rawValue)]")
                    indent += 2
                    printBlock(body)
                    indent -= 2
                    line(")")
                }
            }
            indent -= 2
            line(")")

        case .enum(let e):
            let attrs = formatAttrsPrefix(e.attributes)
            let mods = ([e.visibility.rawValue] + e.modifiers.map { $0.rawValue }).joined(separator: " ")
            let gens = formatGenericParams(e.generics)
            let raw = e.rawType.map { ": \(formatType($0))" } ?? ""
            line("(enum \(attrs)[\(mods)] \(e.name)\(gens)\(raw)\(formatWhere(e.whereClause))")
            indent += 2
            for member in e.members {
                switch member {
                case .deinit(let dAttrs, let dVis, let body, _):
                    line("(deinit \(formatAttrsPrefix(dAttrs))[\(dVis.rawValue)]")
                    indent += 2
                    printBlock(body)
                    indent -= 2
                    line(")")
                case .case(let c):
                    let payloadStr: String
                    if !c.payloads.isEmpty {
                        let ps = c.payloads.map { p in
                            if let lbl = p.label { return "\(lbl): \(formatType(p.type))" }
                            return formatType(p.type)
                        }.joined(separator: ", ")
                        payloadStr = "(\(ps))"
                    } else if let rv = c.rawValue {
                        payloadStr = " = \(formatExpr(rv))"
                    } else {
                        payloadStr = ""
                    }
                    line("(case \(c.name)\(payloadStr))")
                case .decl(let d):
                    printDecl(d)
                }
            }
            indent -= 2
            line(")")

        case .protocol(let p):
            let attrs = formatAttrsPrefix(p.attributes)
            let gens = formatGenericParams(p.generics)
            let supers = p.superProtocols.isEmpty ? "" : ": " + p.superProtocols.map { formatType($0) }.joined(separator: ", ")
            line("(protocol \(attrs)[\(p.visibility.rawValue)] \(p.name)\(gens)\(supers)\(formatWhere(p.whereClause))")
            indent += 2
            for member in p.members {
                switch member {
                case .assocType(let name, let bound, _):
                    let b = bound.map { ": \(formatType($0))" } ?? ""
                    line("(assoc-type \(name)\(b))")
                case .assocRow(let name, let bound, _):
                    line("(assoc-row \(name)\(bound.map { ": \(formatType($0))" } ?? ""))")
                case .assocSet(let name, let bound, _):
                    line("(assoc-set \(name)\(bound.map { ": \(formatType($0))" } ?? ""))")
                case .decl(let d):
                    printDecl(d)
                case .comptimeRequirement(let block, _):
                    line("(comptime-req")
                    indent += 2
                    printBlock(block)
                    indent -= 2
                    line(")")
                }
            }
            indent -= 2
            line(")")

        case .extension(let ext):
            let attrs = formatAttrsPrefix(ext.attributes)
            let confs = ext.conformances.isEmpty ? "" : ": " + ext.conformances.map { formatType($0) }.joined(separator: ", ")
            let wh = formatWhere(ext.whereClause)
            line("(extension \(attrs)\(formatGenericParams(ext.generics))\(formatType(ext.targetType))\(confs)\(wh)")
            indent += 2
            for member in ext.members {
                switch member {
                case .assocTypeBinding(let name, let ty, _):
                    line("(type \(name) = \(formatType(ty)))")
                case .assocRowBinding(let name, let items, _):
                    line("(using \(name) = \(formatRow(items)))")
                case .assocSetBinding(let name, let types, _):
                    line("(throws \(name) = \(formatSet(types)))")
                case .decl(let d):
                    printDecl(d)
                }
            }
            indent -= 2
            line(")")

        case .const(let c):
            let attrs = formatAttrsPrefix(c.attributes)
            let ty = c.type.map { ": \(formatType($0))" } ?? ""
            line("(const \(attrs)[\(c.visibility.rawValue)] \(c.name)\(ty) = \(formatExpr(c.value)))")

        case .static(let s):
            let attrs = formatAttrsPrefix(s.attributes)
            let val = s.value.map { " = \(formatExpr($0))" } ?? ""
            line("(static \(attrs)[\(s.visibility.rawValue)] \(s.name): \(formatType(s.type))\(val))")

        case .derive(let d):
            let attrs = formatAttrsPrefix(d.attributes)
            let protos = d.protocols.map { formatType($0) }.joined(separator: ", ")
            line("(derive \(attrs)[\(d.visibility.rawValue)] \(formatGenericParams(d.generics))(\(protos)) for \(formatType(d.targetType))\(formatWhere(d.whereClause)))")

        case .comptimeBlock(let b):
            line("(comptime-block")
            indent += 2
            printBlock(b)
            indent -= 2
            line(")")

        case .typeAlias(let a):
            line("(typealias \(formatAttrsPrefix(a.attributes))[\(a.visibility.rawValue)] \(a.name)\(formatGenericParams(a.generics)) = \(formatType(a.type)))")

        case .moduleAsm(let stmt):
            printStmt(stmt)
        }
    }

    // MARK: - Blocks & Statements

    private mutating func printBlock(_ block: Block) {
        line("(block")
        indent += 2
        for stmt in block.statements {
            printStmt(stmt)
        }
        indent -= 2
        line(")")
    }

    private mutating func printStmt(_ id: StmtID) {
        switch ast.arena[id].kind {
        case .binding(let isMut, let pat, let ty, let val):
            let kw = isMut ? "var" : "let"
            let tyStr = ty.map { ": \(formatType($0))" } ?? ""
            line("(\(kw) \(formatPattern(pat))\(tyStr) = \(formatExpr(val)))")
        case .discard(let expr):
            line("(discard \(formatExpr(expr)))")
        case .assign(let target, let op, let value):
            line("(assign \(op.rawValue) \(formatExpr(target)) \(formatExpr(value)))")
        case .expr(let expr):
            line("(expr \(formatExpr(expr)))")
        case .return(let expr):
            if let expr {
                line("(return \(formatExpr(expr)))")
            } else {
                line("(return)")
            }
        case .break(let label):
            line(label.map { "(break \($0))" } ?? "(break)")
        case .continue(let label):
            line(label.map { "(continue \($0))" } ?? "(continue)")
        case .for(let label, let pat, let isSink, let iter, let body):
            let lbl = label.map { "[\($0)] " } ?? ""
            let sinkStr = isSink ? "sink " : ""
            line("(for \(lbl)\(formatPattern(pat)) in \(sinkStr)\(formatExpr(iter))")
            indent += 2
            printBlock(body)
            indent -= 2
            line(")")
        case .while(let label, let cond, let body):
            let lbl = label.map { "[\($0)] " } ?? ""
            let condStr: String
            switch cond {
            case .expr(let e):
                condStr = formatExpr(e)
            case .let(let pat, let isSink, let scrut):
                condStr = "let \(formatPattern(pat)) = \(isSink ? "sink " : "")\(formatExpr(scrut))"
            }
            line("(while \(lbl)\(condStr)")
            indent += 2
            printBlock(body)
            indent -= 2
            line(")")
        case .with(let bindings, let body, _):
            let bs = bindings.map { b in
                if let v = b.value {
                    return "\(formatType(b.capability)) = \(formatExpr(v))"
                }
                return formatType(b.capability)
            }.joined(separator: ", ")
            line("(with (\(bs))")
            indent += 2
            printBlock(body)
            indent -= 2
            line(")")
        case .asm(let args, let templates):
            let argStrs = args.map { formatAsmArg($0) }.joined(separator: ", ")
            let tmplStr = templates.joined(separator: " ")
            line("(asm (\(argStrs)) \(tmplStr))")
        case .defer(let body):
            line("(defer")
            indent += 2
            printBlock(body)
            indent -= 2
            line(")")
        case .declare(let isMut, let name, let ty):
            line("(\(isMut ? "var" : "let") \(name): \(formatType(ty)))")
        }
    }

    // MARK: - Expressions

    public func formatExpr(_ id: ExprID) -> String {
        switch ast.arena[id].kind {
        case .intLiteral(let v): return v
        case .floatLiteral(let v): return v
        case .stringLiteral(let v): return v
        case .byteStringLiteral(let v): return v
        case .byteCharLiteral(let v): return v
        case .boolLiteral(let b): return b ? "true" : "false"
        case .nilLiteral: return "nil"
        case .unitLiteral: return "()"
        case .ident(let s): return s
        case .selfLower: return "self"
        case .selfUpper: return "Self"
        case .implicitMember(let name): return ".\(name)"
        case .member(let base, let name): return "(. \(formatExpr(base)) \(name))"
        case .optionalMember(let base, let name): return "(?. \(formatExpr(base)) \(name))"
        case .typeOf(let ty):
            return "(type-of \(formatType(ty)))"

        case .call(let callee, let args):
            let a = args.map { formatCallArg($0) }.joined(separator: ", ")
            return "(call \(formatExpr(callee)) (\(a)))"
        case .bracketApply(let base, let args):
            let a = args.map { formatBracketArg($0) }.joined(separator: ", ")
            return "(bracket \(formatExpr(base)) [\(a)])"
        case .forceUnwrap(let e): return "(! \(formatExpr(e)))"
        case .unary(let op, let e): return "(unary \(op.rawValue) \(formatExpr(e)))"
        case .binary(let op, let l, let r): return "(\(op.rawValue) \(formatExpr(l)) \(formatExpr(r)))"
        case .bitCast(let e, let ty): return "(as \(formatExpr(e)) \(formatType(ty)))"
        case .if(let cond, let thenBlock, let elseBranch):
            let c: String
            switch cond {
            case .expr(let e): c = formatExpr(e)
            case .let(let pat, let isSink, let scrut):
                c = "let \(formatPattern(pat)) = \(isSink ? "sink " : "")\(formatExpr(scrut))"
            }
            let t = formatInlineBlock(thenBlock)
            if let eb = elseBranch {
                switch eb {
                case .block(let b): return "(if \(c) \(t) \(formatInlineBlock(b)))"
                case .expr(let e): return "(if \(c) \(t) \(formatExpr(e)))"
                }
            }
            return "(if \(c) \(t))"
        case .match(let isSink, let scrut, let arms):
            let s = isSink ? "sink " : ""
            let armStrs = arms.map { arm -> String in
                let head: String
                if arm.isDefault {
                    head = "default"
                } else {
                    let ps = arm.patterns.map { formatPattern($0) }.joined(separator: " | ")
                    let g = arm.guardExpr.map { " where \(formatExpr($0))" } ?? ""
                    head = "case \(ps)\(g)"
                }
                let bodyStr: String
                switch arm.body {
                case .stmt(let s): bodyStr = formatInlineStmt(s)
                case .block(let b): bodyStr = formatInlineBlock(b)
                }
                return "(\(head): \(bodyStr))"
            }.joined(separator: " ")
            let io = ast.arena.inoutMatches.contains(id) ? "inout " : ""
            return "(match \(s)\(io)\(formatExpr(scrut)) \(armStrs))"
        case .closure(let brands, let params, let body):
            let br = brands.isEmpty ? "" : "[\(brands.joined(separator: ", "))] "
            let head = ast.arena.closureHeads[id]
            let row = head?.capturedRow.map { "using \(formatRow($0)) " } ?? ""
            let ps = params.enumerated().map { i, name -> String in
                guard let head, let ty = head.paramTypes[i] else { return name }
                let mode = head.paramModes[i].map { "\($0.rawValue) " } ?? ""
                return "\(name): \(mode)\(formatType(ty))"
            }.joined(separator: ", ")
            return "(closure \(br)\(row)(\(ps)) \(formatInlineBlock(body)))"
        case .comptimeBlock(let b): return "(comptime \(formatInlineBlock(b)))"
        case .comptimeExpr(let e): return "(comptime \(formatExpr(e)))"
        case .try(let kind, let e): return "(\(kind.rawValue) \(formatExpr(e)))"
        case .do(let body, let catches):
            let cs = catches.map { c -> String in
                let p = c.pattern.map { " \(formatPattern($0))" } ?? ""
                return "(catch\(p) \(formatInlineBlock(c.body)))"
            }.joined(separator: " ")
            return "(do \(formatInlineBlock(body)) \(cs))"
        case .copy(let e): return "(copy \(formatExpr(e)))"
        case .throw(let e): return "(throw \(formatExpr(e)))"
        case .addr(let path, let index):
            if let index {
                return "(addr \(path.joined)[\(formatExpr(index))])"
            }
            return "(addr \(path.joined))"
        case .arrayLiteral(let elems):
            return "(array [\(elems.map { formatExpr($0) }.joined(separator: ", "))])"
        case .arrayRepeat(let val, let count):
            return "(array-repeat \(formatExpr(val)); \(formatExpr(count)))"
        case .statement(let stmt):
            return formatInlineStmt(stmt)
        case .tuple(let elems):
            return "(tuple \(elems.map { formatExpr($0) }.joined(separator: ", ")))"
        }
    }

    private func formatInlineStmt(_ id: StmtID) -> String {
        var sub = ASTPrinter(ast: ast)
        sub.output = ""
        sub.indent = 0
        sub.printStmt(id)
        return sub.output.trimmingCharacters(in: .whitespacesAndNewlines)
    }

    private func formatInlineBlock(_ block: Block) -> String {
        var sub = ASTPrinter(ast: ast)
        let stmts = block.statements.map { id -> String in
            sub.output = ""
            sub.indent = 0
            sub.printStmt(id)
            return sub.output.trimmingCharacters(in: .whitespacesAndNewlines)
        }.joined(separator: " ")
        return "(block \(stmts))"
    }

    // MARK: - Types & Patterns

    private func formatType(_ id: TypeExprID) -> String {
        switch ast.arena[id].kind {
        case .named(let path, let args):
            if args.isEmpty { return path.joined }
            let formattedArgs = args.map { arg -> String in
                switch arg.kind {
                case .type(let t): return formatType(t)
                case .expr(let e): return formatExpr(e)
                case .assocBinding(let name, let t): return "\(name) = \(formatType(t))"
                case .row(let items): return "using \(formatRow(items))"
                case .errorSet(let types): return "throws \(formatSet(types))"
                case .assocRow(let name, let items): return "using \(name) = \(formatRow(items))"
                case .assocSet(let name, let types): return "throws \(name) = \(formatSet(types))"
                }
            }.joined(separator: ", ")
            return "\(path.joined)[\(formattedArgs)]"
        case .array(let count, let elem):
            return "[\(formatExpr(count))]\(formatType(elem))"
        case .optional(let inner):
            return "\(formatType(inner))?"
        case .function(let attrs, let isNonEsc, let isLinear, let isFnPointer, let brands, let params, let effects, let ret):
            let at = formatAttrsPrefix(attrs)
            let ne = isNonEsc ? "nonescaping " : ""
            let br = brands.isEmpty ? "" : "[\(brands.joined(separator: ", "))]"
            let ps = params.map { "\($0.mode.rawValue) \(formatType($0.type))" }.joined(separator: ", ")
            let eff = formatEffects(effects)
            let kind = (isLinear ? "linear " : "") + (isFnPointer ? "fn " : "")
            return "\(at)\(ne)\(kind)\(br)(\(ps))\(eff) -> \(formatType(ret))"
        case .tuple(let elems):
            return "(\(elems.map { formatType($0) }.joined(separator: ", ")))"
        case .someBound(let bs):
            return "some \(bs.map { formatType($0) }.joined(separator: " & "))"
        case .dynBound(let bs):
            return "dyn \(bs.map { formatType($0) }.joined(separator: " & "))"
        case .composition(let bs):
            return bs.map { formatType($0) }.joined(separator: " & ")
        case .errorSet(let members):
            return members.map { formatType($0) }.joined(separator: " | ")
        case .handlerPointer(let attrs):
            return "\(formatAttrsPrefix(attrs))fn"
        }
    }

    private func formatRow(_ items: [RowItem]) -> String {
        "(" + items.map { ($0.isInout ? "inout " : "") + formatType($0.type) }.joined(separator: ", ") + ")"
    }

    private func formatSet(_ types: [TypeExprID]) -> String {
        "(" + types.map { formatType($0) }.joined(separator: " | ") + ")"
    }

    private func formatWhere(_ constraints: [WhereConstraint]) -> String {
        if constraints.isEmpty { return "" }
        return " where " + constraints.map { c in
            switch c {
            case .bound(let t, let b): return "\(formatType(t)): \(formatType(b))"
            case .sameType(let a, let b): return "\(formatType(a)) == \(formatType(b))"
            case .predicate(let e): return formatExpr(e)
            }
        }.joined(separator: ", ")
    }

    private func formatPattern(_ id: PatternID) -> String {
        switch ast.arena[id].kind {
        case .wildcard: return "_"
        case .intLiteral(let v, let neg): return neg ? "-\(v)" : v
        case .floatLiteral(let v): return v
        case .stringLiteral(let v): return v
        case .byteCharLiteral(let v): return v
        case .boolLiteral(let b): return b ? "true" : "false"
        case .nilLiteral: return "nil"
        case .letBinding(let name): return "(let \(name))"
        case .ident(let name): return name
        case .enumCase(let name, let subpats):
            if subpats.isEmpty { return ".\(name)" }
            return ".\(name)(\(subpats.map { formatPattern($0) }.joined(separator: ", ")))"
        case .structPattern(let path, let fields, let hasRest):
            var items = fields.map { "\($0.name): \(formatPattern($0.pattern))" }
            if hasRest { items.append("..") }
            return "\(path.joined)(\(items.joined(separator: ", ")))"
        case .tuple(let pats):
            return "(\(pats.map { formatPattern($0) }.joined(separator: ", ")))"
        case .path(let path):
            return path.joined
        case .inoutBinding(let inner):
            return "(inout \(formatPattern(inner)))"
        case .optionalSome(let inner):
            return "(\(formatPattern(inner))?)"
        case .typedMember(let path, _, let sub):
            return "\(path.joined)(\(formatPattern(sub)))"
        }
    }

    // MARK: - Helpers

    private func formatAttribute(_ attr: Attribute) -> String {
        if attr.args.isEmpty { return "@\(attr.name)" }
        let args = attr.args.map { formatCallArg($0) }.joined(separator: ", ")
        return "@\(attr.name)(\(args))"
    }

    private func formatAttrsPrefix(_ attrs: [Attribute]) -> String {
        attrs.isEmpty ? "" : attrs.map { formatAttribute($0) }.joined(separator: " ") + " "
    }

    private func formatGenericParams(_ params: [GenericParam]) -> String {
        if params.isEmpty { return "" }
        let inner = params.map { p -> String in
            switch p.kind {
            case .type(let name, let bound):
                return bound.map { "\(name): \(formatType($0))" } ?? name
            case .constant(let name, let ty):
                return "const \(name): \(formatType(ty))"
            case .capabilityRow(let name, let bound):
                return "using \(name)" + (bound.map { ": \(formatType($0))" } ?? "")
            case .errorSet(let name, let bound):
                return "throws \(name)" + (bound.map { ": \(formatType($0))" } ?? "")
            }
        }.joined(separator: ", ")
        return "[\(inner)]"
    }

    private func formatFuncParam(_ p: FuncParam) -> String {
        let lbl = p.label == nil ? "_ " : (p.label == p.name ? "" : "\(p.label!) ")
        let def = p.defaultValue.map { " = \(formatExpr($0))" } ?? ""
        return "\(lbl)\(p.name): \(p.mode.rawValue) \(formatType(p.type))\(def)"
    }

    private func formatEffects(_ eff: EffectClause) -> String {
        var out = ""
        if !eff.capabilities.isEmpty {
            out += " using " + eff.capabilities.map { formatType($0) }.joined(separator: ", ")
        }
        if let th = eff.throwsType {
            out += " throws(\(formatType(th)))"
        }
        return out
    }

    private func formatCallArg(_ arg: CallArg) -> String {
        let lbl = arg.label.map { "\($0): " } ?? ""
        let io = arg.isInout ? "&" : ""
        return "\(lbl)\(io)\(formatExpr(arg.expr))"
    }

    private func formatBracketArg(_ arg: BracketArg) -> String {
        switch arg.kind {
        case .arg(let a): return formatCallArg(a)
        case .type(let t): return "type:\(formatType(t))"
        case .assocBinding(let name, let t): return "\(name) = \(formatType(t))"
        case .row(let items): return "using \(formatRow(items))"
        case .errorSet(let types): return "throws \(formatSet(types))"
        case .assocRow(let name, let items): return "using \(name) = \(formatRow(items))"
        case .assocSet(let name, let types): return "throws \(name) = \(formatSet(types))"
        }
    }

    private func formatAsmArg(_ arg: AsmArg) -> String {
        switch arg.kind {
        case .volatile(let b): return "volatile: \(b)"
        case .input(let ops): return "in: [\(ops.map(formatAsmOpnd).joined(separator: ", "))]"
        case .output(let ops): return "out: [\(ops.map(formatAsmOpnd).joined(separator: ", "))]"
        case .inout(let ops): return "inout: [\(ops.map(formatAsmOpnd).joined(separator: ", "))]"
        case .clobbers(let cs): return "clobbers: [\(cs.joined(separator: ", "))]"
        case .lateOutput(let ops): return "lateout: [\(ops.map(formatAsmOpnd).joined(separator: ", "))]"
        case .constant(let ops): return "const: [\(ops.map(formatAsmOpnd).joined(separator: ", "))]"
        case .symbol(let ops): return "sym: [\(ops.map(formatAsmOpnd).joined(separator: ", "))]"
        case .options(let names): return "options: [\(names.joined(separator: ", "))]"
        }
    }

    private func formatAsmOpnd(_ op: AsmOperand) -> String {
        "\(op.register): \(op.isInout ? "&" : "")\(formatExpr(op.expr))"
    }
}
