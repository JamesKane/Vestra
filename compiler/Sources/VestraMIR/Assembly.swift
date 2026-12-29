import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax

// Inline and module-level `asm` (§12.3). The template is translated here into
// the assembler's own form, with operands numbered and their constraints named.

/// What fills one numbered place of a template.
public enum AsmInput: Sendable {
    case value(Operand)
    case function(InstanceID)
    case staticSymbol(Int)
}

public struct InlineAsm: Sendable {
    /// Operands are `$n`: the outputs first, then the inputs.
    public var template = ""
    public var constraints: [String] = []
    public var inputs: [AsmInput] = []
    public var outputs: [MIRPlace] = []
    public var isVolatile = true
}

/// The registers a block may name on one architecture.
enum AsmRegisters {
    static func isKnown(_ name: String, _ arch: String) -> Bool {
        func numbered(_ prefixes: [String], _ range: ClosedRange<Int>) -> Bool {
            prefixes.contains { prefix in
                guard name.hasPrefix(prefix), let n = Int(name.dropFirst(prefix.count)) else { return false }
                return range.contains(n) && name == "\(prefix)\(n)"
            }
        }
        switch arch {
        case "aarch64":
            return ["lr", "fp", "xzr", "wzr", "nzcv"].contains(name) || numbered(["x", "w"], 0...30)
                || numbered(["v", "q", "d", "s", "h", "b"], 0...31)
        case "riscv64":
            return ["ra", "gp", "tp", "fp", "zero"].contains(name) || numbered(["x", "f"], 0...31)
                || numbered(["t", "ft"], 0...11) || numbered(["s", "fs"], 0...11) || numbered(["a", "fa"], 0...7)
        default:
            let letters = ["a", "b", "c", "d"], others = ["si", "di", "bp"]
            return letters.contains { [$0 + "l", $0 + "h", $0 + "x", "e" + $0 + "x", "r" + $0 + "x"].contains(name) }
                || others.contains { [$0 + "l", $0, "e" + $0, "r" + $0].contains(name) }
                || numbered(["r"], 8...15) || (8...15).contains { ["r\($0)b", "r\($0)w", "r\($0)d"].contains(name) }
                || numbered(["xmm", "ymm", "zmm"], 0...31)
        }
    }
}

extension MIRLowering {
    var architecture: String {
        let triple = program.target.triple
        if triple.hasPrefix("aarch64") || triple.hasPrefix("arm64") { return "aarch64" }
        return String(triple.prefix { $0 != "-" })
    }

    /// The text of the templates, without quotes and with escapes read.
    static func text(_ written: String) -> String {
        var body = Substring(written)
        if body.hasPrefix("\"\"\"") { return String(body.dropFirst(3).dropLast(3)) }
        if body.first == "\"" { body = body.dropFirst().dropLast() }
        var out = ""
        var escaped = false
        for c in body {
            if escaped {
                switch c {
                case "n": out.append("\n")
                case "t": out.append("\t")
                default: out.append(c)
                }
                escaped = false
            } else if c == "\\" {
                escaped = true
            } else {
                out.append(c)
            }
        }
        return out
    }

    /// A template in the assembler's form: `$` doubled, doubled braces single,
    /// and each `{name}` replaced by what `operand` says.
    static func translate(_ template: String, escapingDollar: Bool, _ operand: (String) throws -> String) rethrows -> String {
        var out = ""
        var rest = Substring(template)
        while let c = rest.first {
            rest = rest.dropFirst()
            if (c == "{" || c == "}") && rest.first == c {
                out.append(c)
                rest = rest.dropFirst()
            } else if c == "{", let close = rest.firstIndex(of: "}") {
                out += try operand(String(rest[..<close]))
                rest = rest[rest.index(after: close)...]
            } else if c == "$" && escapingDollar {
                out += "$$"
            } else {
                out.append(c)
            }
        }
        return out
    }

    /// The text a `const:` operand puts into a template.
    func asmConstant(
        _ expr: ExprID, in file: FileID, type: TypeID, _ arguments: Arguments, _ span: SourceSpan
    ) throws -> String {
        if case .constParameter(let symbol)? = program.lowering.names[file]?[expr] {
            if case .const(let given)? = arguments[symbol] {
                if let number = given.asInt { return String(number) }
                if case .string(let bytes) = given { return String(decoding: bytes, as: UTF8.self) }
            }
            throw Unlowered(span: span, what: "this `const` parameter in `asm`")
        }
        switch evaluator.evaluateValue(expr, in: file, expected: type) {
        case .int(let v)?: return v.isNegative ? String(Int64(bitPattern: v.lo)) : String(v.lo)
        case .string(let text)?: return text
        default: throw Unlowered(span: span, what: "this `const:` operand")
        }
    }

    /// The function or `static` a `sym:` operand names.
    func asmSymbol(_ expr: ExprID, in file: FileID, _ span: SourceSpan) throws -> AsmInput {
        guard let ast = program.asts[file] else { throw Unlowered(span: span, what: "this `sym:` operand") }
        var found: SymbolID? = nil
        if case .symbol(let symbol)? = program.lowering.names[file]?[expr] {
            found = symbol
        } else if let module = program.fileModules[file] {
            switch ast.arena[expr].kind {
            case .ident(let name):
                found = program.symbols[module].members[name]
            case .member(let base, let name):
                if case .ident(let owner) = ast.arena[base].kind, let symbol = program.symbols[module].members[owner],
                   case .struct(let s) = program.symbols[symbol] {
                    found = s.staticMethods[name] ?? s.methods[name]
                }
            default:
                break
            }
        }
        switch found.map({ program.symbols[$0] }) {
        case .func(let f)? where !isGeneric(f):
            let id = instance(.function(found!, [:]), span: f.span)
            out.functions[id].isExported = true
            return .function(id)
        case .staticVar?:
            let id = try staticID(found!, span: span)
            out.statics[id].isExported = true
            return .staticSymbol(id)
        default:
            throw Unlowered(span: span, what: "this `sym:` operand")
        }
    }

    /// `asm { "..." }` as a declaration.
    func moduleAssembly(_ stmt: StmtID, in file: FileID) throws {
        let ast = program.asts[file]!
        let node = ast.arena.stmts[Int(stmt.rawValue)]
        guard case .asm(let args, let templates) = node.kind else { return }
        var named: [String: String] = [:]
        for arg in args {
            switch arg.kind {
            case .constant(let ops):
                for op in ops {
                    let type = program.exprTypes[file]?[op.expr] ?? program.types.intType
                    named[op.register] = try asmConstant(
                        op.expr, in: file, type: program.types.defaultLiteralType(type), [:], op.span)
                }
            case .symbol(let ops):
                for op in ops {
                    let underscore = program.target.osName == "macos" ? "_" : ""
                    switch try asmSymbol(op.expr, in: file, op.span) {
                    case .function(let id): named[op.register] = underscore + out.functions[id].symbolName
                    case .staticSymbol(let id): named[op.register] = underscore + out.statics[id].symbolName
                    case .value: break
                    }
                }
            default:
                break
            }
        }
        var written = templates.map {
            MIRLowering.translate(MIRLowering.text($0), escapingDollar: false) { named[$0] ?? "{\($0)}" }
        }.joined(separator: "\n")
        if architecture == "x86_64" { written = ".intel_syntax noprefix\n\(written)\n.att_syntax prefix" }
        out.assembly.append(written)
    }
}

extension FunctionBuilder {
    mutating func lowerAsm(_ args: [AsmArg], templates: [String], _ span: SourceSpan) throws {
        let arch = lowering.architecture
        struct Named {
            var register: String?
            var type: TypeID
            var index: Int = 0
            var isSymbol = false
        }
        var outputs: [(place: MIRPlace, constraint: String, operand: AsmOperand, type: TypeID, tiedInput: Bool)] = []
        var inputs: [(input: AsmInput, constraint: String, name: String?, type: TypeID?)] = []
        var constants: [String: String] = [:]
        var clobbers: [String] = []
        var options: Set<String> = []
        var isVolatile = true
        var pinnedInputs: Set<String> = []
        for arg in args {
            if case .input(let ops) = arg.kind { pinnedInputs.formUnion(ops.filter(\.isRegisterString).map { unquoted($0.register) }) }
        }

        func unquoted(_ name: String) -> String { name.hasPrefix("\"") ? String(name.dropFirst().dropLast()) : name }
        func constraint(_ operand: AsmOperand, _ type: TypeID) throws -> String {
            if operand.isRegisterString {
                let name = unquoted(operand.register)
                guard AsmRegisters.isKnown(name, arch) else { throw Unlowered(span: operand.span, what: "the register `\(name)`") }
                return "{\(name)}"
            }
            if types.isInteger(type) || type == types.boolType || pointee(of: type) != nil || properties.isFunctionPointer(type) {
                return "r"
            }
            if types.isFloat(type) { return arch == "aarch64" ? "w" : arch == "x86_64" ? "x" : "f" }
            throw Unlowered(span: operand.span, what: "an `asm` operand of this type")
        }

        for arg in args {
            switch arg.kind {
            case .volatile(let value): isVolatile = value
            case .options(let names): options.formUnion(names)
            case .clobbers(let names):
                for written in names {
                    let name = unquoted(written)
                    if name == "memory" { continue }
                    if name == "cc" || name == "flags" { continue }
                    guard AsmRegisters.isKnown(name, arch) else { throw Unlowered(span: arg.span, what: "the clobber `\(name)`") }
                    clobbers.append(name)
                }
            case .input(let ops):
                for op in ops {
                    let type = self.type(of: op.expr)
                    let code = try constraint(op, type)
                    inputs.append((.value(try operand(op.expr)), code, op.isRegisterString ? nil : op.register, type))
                }
            case .output(let ops), .lateOutput(let ops), .inout(let ops):
                var isLate = false, isInout = false
                if case .lateOutput = arg.kind { isLate = true }
                if case .inout = arg.kind { isInout = true }
                for op in ops {
                    let type = self.type(of: op.expr)
                    let code = try constraint(op, type)
                    guard let place = try place(of: op.expr) else { throw Unlowered(span: op.span, what: "this `asm` output") }
                    // An `out` is written before the inputs are all read, so it
                    // shares a register with none.
                    let shared = isLate || isInout || (op.isRegisterString && pinnedInputs.contains(unquoted(op.register)))
                    outputs.append((place, shared ? "=\(code)" : "=&\(code)", op, type, isInout))
                }
            case .constant(let ops):
                for op in ops {
                    constants[op.register] = try lowering.asmConstant(
                        op.expr, in: file, type: self.type(of: op.expr), arguments, op.span)
                }
            case .symbol(let ops):
                for op in ops {
                    inputs.append((try lowering.asmSymbol(op.expr, in: file, op.span), "s", op.register, nil))
                }
            }
        }

        var made = InlineAsm()
        made.isVolatile = isVolatile
        var named: [String: Named] = [:]
        for (index, output) in outputs.enumerated() {
            made.outputs.append(output.place)
            made.constraints.append(output.constraint)
            if !output.operand.isRegisterString {
                named[output.operand.register] = Named(type: output.type, index: index)
            }
        }
        // What an `inout` reads is tied to what it writes.
        for (index, output) in outputs.enumerated() where output.tiedInput {
            made.inputs.append(.value(.copy(output.place)))
            made.constraints.append(String(index))
        }
        for input in inputs {
            if let name = input.name {
                named[name] = Named(
                    type: input.type ?? types.unitType, index: outputs.count + made.inputs.count,
                    isSymbol: input.type == nil)
            }
            made.inputs.append(input.input)
            made.constraints.append(input.constraint)
        }
        made.constraints += clobbers.map { "~{\($0)}" }
        if !options.contains("nomem") { made.constraints.append("~{memory}") }
        if !options.contains("preservesFlags") {
            if arch == "aarch64" { made.constraints.append("~{cc}") }
            if arch == "x86_64" { made.constraints += ["~{dirflag}", "~{fpsr}", "~{flags}"] }
        }
        made.template = try templates.map { template in
            try MIRLowering.translate(MIRLowering.text(template), escapingDollar: true) { name in
                if let text = constants[name] { return text.replacingOccurrences(of: "$", with: "$$") }
                guard let found = named[name] else { throw Unlowered(span: span, what: "the operand `\(name)`") }
                if found.isSymbol { return "${\(found.index):c}" }
                // The register that is named has the size of the value.
                if arch == "aarch64" {
                    if types.isFloat(found.type) { return "${\(found.index):\([2: "h", 4: "s"][properties.size(found.type)] ?? "d")}" }
                    if properties.size(found.type) <= 4 { return "${\(found.index):w}" }
                }
                return "${\(found.index)}"
            }
        }.joined(separator: "\n")
        emit(.asm(made), span)
        // Control never passes the end of a naked function's block.
        if options.contains("noreturn") || f.isNaked { cut(.unreachable, span) }
    }
}
