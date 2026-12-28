import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax

/// A construct that code generation does not handle yet.
struct Unlowered: Error {
    let span: SourceSpan
    let what: String
}

/// Lowers a checked program to MIR, one instance at a time (§9.2). It runs only
/// when every check has passed, and reads what the checker recorded.
public final class MIRLowering {
    /// What a generic body's parameters are in one instance (§9.2).
    typealias Arguments = [SymbolID: TypeArg]

    enum InstanceKey: Hashable {
        case function(SymbolID, Arguments)
        case deinitBody(SymbolID, Arguments)
        case dropGlue(TypeID)
        case comparison(BinaryOp, TypeID)
    }

    let program: TypedProgram
    public let properties: TypeProperties
    let diagnostics: DiagnosticEngine
    var out = MIRProgram()
    /// What each instance of a written body was made from.
    public enum Origin: Hashable, Sendable {
        case function(SymbolID)
        case deinitBody(SymbolID)
    }
    var staticIDs: [SymbolID: Int] = [:]
    lazy var evaluator = ComptimeEvaluator(program: program, diagnostics: diagnostics)
    public private(set) var origins: [InstanceID: Origin] = [:]
    public private(set) var arguments: [InstanceID: [SymbolID: TypeArg]] = [:]
    private var instances: [InstanceKey: InstanceID] = [:]
    private var pending: [(InstanceKey, InstanceID)] = []

    /// Where each function and each `deinit` is written.
    var bodies: [SymbolID: (file: FileID, decl: FuncDecl)] = [:]
    var deinits: [SymbolID: (file: FileID, body: Block, attributes: [Attribute], span: SourceSpan)] = [:]

    public init(program: TypedProgram, diagnostics: DiagnosticEngine) {
        self.program = program
        self.properties = TypeProperties(program: program)
        self.diagnostics = diagnostics
        index()
    }

    private func index() {
        for file in program.fileOrder {
            guard let ast = program.asts[file], let symbolsOfFile = program.declSymbols[file] else { continue }
            func function(_ id: DeclID) {
                if case .function(let decl) = ast.arena.decls[Int(id.rawValue)].kind, let symbol = symbolsOfFile[id] {
                    bodies[symbol] = (file, decl)
                }
            }
            for id in ast.declarations {
                switch ast.arena.decls[Int(id.rawValue)].kind {
                case .function:
                    function(id)
                case .struct(let s):
                    for member in s.members {
                        if case .decl(let m) = member { function(m) }
                        if case .deinit(let attributes, _, let body, let span) = member, let owner = symbolsOfFile[id] {
                            deinits[owner] = (file, body, attributes, span)
                        }
                    }
                case .enum(let e):
                    for member in e.members {
                        if case .decl(let m) = member { function(m) }
                        if case .deinit(let attributes, _, let body, let span) = member, let owner = symbolsOfFile[id] {
                            deinits[owner] = (file, body, attributes, span)
                        }
                    }
                case .extension(let e):
                    for member in e.members { if case .decl(let m) = member { function(m) } }
                default:
                    break
                }
            }
        }
    }

    /// Lowers the roots and whatever they reach. `main` is a function of the
    /// program, where it starts.
    public func lower(files: [FileID], main: SymbolID?) -> MIRProgram {
        if let main { out.main = instance(.function(main, [:]), span: span(of: main)) }
        let roots = bodies.filter { files.contains($0.value.file) }.keys.sorted { $0.rawValue < $1.rawValue }
        for symbol in roots {
            guard case .func(let f) = program.symbols[symbol], !isGeneric(f), !f.isComptime else { continue }
            let id = instance(.function(symbol, [:]), span: f.span)
            if f.attributes.contains(where: { $0.name == "panic_handler" }) { out.panicHandler = id }
        }
        for file in files {
            for (declID, symbol) in program.declSymbols[file] ?? [:] {
                guard let ast = program.asts[file], case .static(let decl) = ast.arena.decls[Int(declID.rawValue)].kind else { continue }
                do {
                    _ = try staticID(symbol, span: decl.span)
                } catch let error as Unlowered {
                    diagnostics.error(.unimplemented, "code generation does not yet handle \(error.what)", at: error.span)
                } catch {
                    diagnostics.error(.unimplemented, "code generation failed: \(error)")
                }
            }
        }
        for file in files {
            guard let ast = program.asts[file] else { continue }
            for declID in ast.declarations {
                guard case .moduleAsm(let stmt) = ast.arena.decls[Int(declID.rawValue)].kind else { continue }
                do {
                    try moduleAssembly(stmt, in: file)
                } catch let error as Unlowered {
                    diagnostics.error(.unimplemented, "code generation does not yet handle \(error.what)", at: error.span)
                } catch {
                    diagnostics.error(.unimplemented, "code generation failed: \(error)")
                }
            }
        }
        while let (key, id) = pending.popLast() {
            do {
                switch key {
                case .function(let symbol, let arguments): try lowerFunction(symbol, id, arguments)
                case .deinitBody(let owner, let arguments): try lowerDeinit(owner, id, arguments)
                case .dropGlue(let type): lowerGlue(type, id)
                case .comparison(let op, let type): try lowerComparison(op, type, id)
                }
            } catch let error as Unlowered {
                diagnostics.error(.unimplemented, "code generation does not yet handle \(error.what)", at: error.span)
            } catch {
                diagnostics.error(.unimplemented, "code generation failed: \(error)")
            }
        }
        return out
    }

    private func span(of symbol: SymbolID) -> SourceSpan {
        if case .func(let f) = program.symbols[symbol] { return f.span }
        return SourceSpan(fileID: program.fileOrder[0], start: 0, end: 0)
    }

    func isGeneric(_ f: FuncSymbol) -> Bool {
        if !f.genericParams.isEmpty { return true }
        guard let owner = f.ownerType else { return false }
        switch program.symbols[owner] {
        case .struct(let s): return !s.genericParams.isEmpty
        case .enum(let e): return !e.genericParams.isEmpty
        default: return true
        }
    }

    // MARK: - Instances and signatures (§9.7)

    func instance(_ key: InstanceKey, span: SourceSpan) -> InstanceID {
        if let known = instances[key] { return known }
        let id = out.functions.count
        instances[key] = id
        switch key {
        case .function(let symbol, let found):
            origins[id] = .function(symbol)
            arguments[id] = found
        case .deinitBody(let owner, let found):
            origins[id] = .deinitBody(owner)
            arguments[id] = found
        case .dropGlue, .comparison: break
        }
        out.functions.append(header(key, span: span))
        pending.append((key, id))
        return id
    }

    /// The function that destroys a value of `type`.
    func glue(_ type: TypeID, span: SourceSpan) -> InstanceID {
        let id = instance(.dropGlue(type), span: span)
        out.dropGlue[type] = id
        return id
    }

    private func path(_ symbol: SymbolID) -> String {
        let module: ModuleID, owner: SymbolID?, name: String
        switch program.symbols[symbol] {
        case .func(let f): (module, owner, name) = (f.declModuleID, f.ownerType, f.name)
        case .struct(let s): (module, owner, name) = (s.declModuleID, nil, s.name)
        case .enum(let e): (module, owner, name) = (e.declModuleID, nil, e.name)
        default: return "s\(symbol.rawValue)"
        }
        let ownerName = owner.map { "\(program.symbols.name(of: $0))." } ?? ""
        return "\(program.symbols[module].fullName).\(ownerName)\(name)"
    }

    /// A type as it is in an instance: parameters, associated types and `some`
    /// results are what the arguments make them.
    func concrete(_ type: TypeID, _ arguments: Arguments) -> TypeID {
        let result = program.rules.substitute(type, with: arguments)
        let revealed = program.rules.reveal(result)
        // What was hidden may name parameters of its own.
        return revealed == result ? result : concrete(revealed, arguments)
    }

    /// The generic parameters of a type declaration.
    func genericParams(of symbol: SymbolID) -> [GenericParamInfo] {
        switch program.symbols[symbol] {
        case .struct(let s): return s.genericParams
        case .enum(let e): return e.genericParams
        case .protocol(let p): return p.genericParams
        default: return []
        }
    }

    /// A nominal type as written inside its own declaration.
    func selfType(of owner: SymbolID, _ arguments: Arguments) -> TypeID {
        if case .type(let given) = arguments[owner] { return given }
        let params = genericParams(of: owner).map { param -> TypeArg in
            if let given = arguments[param.symbol] { return given }
            let named = program.types.intern(.typeParam(param.symbol))
            switch param.kind {
            case .type: return .type(named)
            case .constant: return .const(.param(param.symbol))
            case .capabilityRow: return .row([CapEntry(cap: named, isInout: false)])
            case .errorSet: return .errors([named])
            }
        }
        return program.types.intern(.nominal(owner, params))
    }

    /// The receiver's type as written and its mode, for a method.
    func receiver(of f: FuncSymbol) -> (mode: ParamMode, type: TypeID)? {
        guard let owner = f.ownerType, !f.isStatic else { return nil }
        return (f.receiverMode ?? .read, selfType(of: owner, [:]))
    }

    /// Whether the type as written leaves the layout to the instance (§9.7).
    private func isAbstract(_ type: TypeID) -> Bool {
        switch program.types[type] {
        case .typeParam, .assocType, .someBound: return true
        case .nominal(let sym, let args):
            if case .protocol = program.symbols[sym] { return true }
            return args.contains {
                switch $0 {
                case .type(let t): return isAbstract(t)
                case .const(let c): return c.isSymbolic
                default: return false
                }
            }
        case .tuple(let elements): return elements.contains { isAbstract($0) }
        case .optional(let inner): return isAbstract(inner)
        case .array(let element, let count): return count.isSymbolic || isAbstract(element)
        default: return false
        }
    }

    /// Whether a parameter is passed as an address. `declared` is the type as written.
    func byPointer(_ mode: ParamMode, declared: TypeID, actual: TypeID, result: TypeID) -> Bool {
        let size = properties.size(actual), words = 2 * program.target.pointerBytes
        switch mode {
        case .inout: return true
        case .sink: return size > words
        case .read:
            switch program.types[declared] {
            case .primitive, .function, .dynBound: return false
            case .nominal(let sym, _) where sym == program.symbols.ptrSym || sym == program.symbols.mutPtrSym
                || sym == program.symbols.spanSym:
                return false
            default:
                return isAbstract(declared) || !(properties.isCopyable(actual) && size <= words)
                    || !program.rules.isEscapable(result)
            }
        }
    }

    private func header(_ key: InstanceKey, span: SourceSpan) -> MIRFunction {
        let unit = program.types.unitType
        switch key {
        case .function(let symbol, let arguments):
            guard case .func(let f) = program.symbols[symbol] else {
                return MIRFunction(symbolName: "?", convention: .vestra, result: unit, span: span)
            }
            var result = concrete(f.returnType, arguments)
            if let thrown = f.throwsType {
                let error = program.types.errorSet([concrete(thrown, arguments)]) ?? program.types.neverType
                result = program.types.intern(.nominal(program.symbols.resultSym, [.type(result), .type(error)]))
            }
            let external = f.attributes.first { $0.name == "extern" }
            let linkName = f.attributes.first { $0.name == "symbol" }.flatMap { string(of: $0, in: f.declFileID) }
            var header = MIRFunction(
                symbolName: linkName ?? (external != nil ? f.name : unique("_V\(path(symbol))\(mangled(f, arguments))")),
                convention: external != nil ? .c : .vestra, result: result, span: f.span)
            header.returnsNever = result == program.types.neverType
            header.isNoPanic = f.attributes.contains { $0.name == "nopanic" } || bodies[symbol]?.decl.body == nil
            header.isExported = external != nil || linkName != nil
            header.isPanicHandler = f.attributes.contains { $0.name == "panic_handler" }
            apply(f.attributes, of: f.declFileID, to: &header, span: f.span)
            if let external {
                let written = string(of: external, in: f.declFileID) ?? "C"
                header.isNamedConvention = written != "C" && written != "efiapi"
                header.isVariadic = f.isVariadic
                switch (written, architecture) {
                case ("sysv64", _): header.foreign = .sysv64
                case ("win64", _), ("efiapi", "x86_64"): header.foreign = .win64
                case ("aapcs64", _), (_, "aarch64"): header.foreign = .aapcs64
                case (_, "x86_64"): header.foreign = program.target.osName == "windows" ? .win64 : .sysv64
                case (_, "riscv64"): header.foreign = .riscv64
                default: header.foreign = nil
                }
            }
            var types: [(ParamMode, TypeID, String)] = []
            if let receiver = receiver(of: f) { types.append((receiver.mode, receiver.type, "self")) }
            types += f.params.map { ($0.mode, $0.type, $0.name) }
            header.locals.append(MIRLocal(type: .value(result), kind: .result, span: f.span))
            for (index, (mode, declared, _)) in types.enumerated() {
                let type = concrete(declared, arguments)
                // C takes an `inout` as a pointer and all else by value (§12.3).
                let pointer = external == nil ? byPointer(mode, declared: declared, actual: type, result: result) : mode == .inout
                header.parameters.append(MIRParameter(local: index + 1, byPointer: pointer))
                // A `sink` parameter is the callee's own, however it arrives.
                let local: MIRType = pointer && mode != .sink ? .address(type, writable: mode == .inout) : .value(type)
                header.locals.append(MIRLocal(type: local, kind: .parameter(index), span: f.span))
            }
            return header
        case .deinitBody(let owner, let arguments):
            let type = selfType(of: owner, arguments)
            let suffix = genericParams(of: owner).isEmpty ? "" : "[\(out.functions.count)]"
            var header = MIRFunction(symbolName: "_V\(path(owner)).deinit\(suffix)", convention: .vestra, result: unit, span: span)
            header.isNoPanic = deinits[owner]?.attributes.contains { $0.name == "nopanic" } ?? false
            header.locals = [MIRLocal(type: .value(unit), kind: .result, span: span),
                             MIRLocal(type: .address(type, writable: true), kind: .parameter(0), span: span)]
            header.parameters = [MIRParameter(local: 1, byPointer: true)]
            return header
        case .comparison(_, let type):
            var header = MIRFunction(
                symbolName: "_Vcmp.\(out.functions.count)", convention: .vestra, result: program.types.boolType, span: span)
            header.isNoPanic = true
            header.locals = [MIRLocal(type: .value(program.types.boolType), kind: .result, span: span),
                             MIRLocal(type: .address(type, writable: false), kind: .parameter(0), span: span),
                             MIRLocal(type: .address(type, writable: false), kind: .parameter(1), span: span)]
            header.parameters = [MIRParameter(local: 1, byPointer: true), MIRParameter(local: 2, byPointer: true)]
            return header
        case .dropGlue(let type):
            var header = MIRFunction(symbolName: "_Vdrop.\(out.functions.count)", convention: .vestra, result: unit, span: span)
            header.isNoPanic = dropsWithoutPanic(type, [])
            header.locals = [MIRLocal(type: .value(unit), kind: .result, span: span),
                             MIRLocal(type: .address(type, writable: true), kind: .parameter(0), span: span)]
            header.parameters = [MIRParameter(local: 1, byPointer: true)]
            return header
        }
    }

    /// What the attributes of a function ask of its symbol and its code.
    private func apply(_ attributes: [Attribute], of file: FileID, to header: inout MIRFunction, span: SourceSpan) {
        header.section = attribute("section", attributes, in: file)
        header.visibility = visibility(attributes, in: file)
        for one in attributes {
            switch one.name {
            case "weak": header.isWeak = true
            case "naked": header.isNaked = true
            case "interrupt": header.isInterrupt = true
            case "nofp":
                header.usesNoFloat = true
                switch architecture {
                case "aarch64": header.features += ["-fp-armv8", "-neon"]
                case "riscv64": header.features += ["-f", "-d"]
                default: header.features += ["-x87", "-sse", "-mmx"]
                }
            case "cpu":
                guard let ast = program.asts[file] else { break }
                for arg in one.args {
                    if case .stringLiteral(let text) = ast.arena[arg.expr].kind { header.features.append("+" + MIRLowering.text(text)) }
                }
            case "inline":
                guard let ast = program.asts[file], let arg = one.args.first,
                      case .implicitMember(let kind) = ast.arena[arg.expr].kind else { header.inline = "hint"; break }
                header.inline = kind
            default:
                break
            }
        }
        if header.section != nil || header.isWeak || header.isNaked || header.isInterrupt { header.isExported = true }
    }

    /// The arguments as a symbol name shows them.
    private func mangled(_ f: FuncSymbol, _ arguments: Arguments) -> String {
        let params = (f.ownerType.map { genericParams(of: $0) } ?? []) + f.genericParams
        var written = params.compactMap { arguments[$0.symbol].map { describe($0) } }
        if let owner = f.ownerType, case .type(let given) = arguments[owner] {
            written.insert(program.types.format(given, symbols: program.symbols), at: 0)
        }
        return written.isEmpty ? "" : "[\(written.joined(separator: ","))]"
    }

    private func describe(_ argument: TypeArg) -> String {
        switch argument {
        case .type(let t): return program.types.format(t, symbols: program.symbols)
        case .const(let c): return "\(c)"
        case .row(let r): return "(\(r.map { program.types.format($0.cap, symbols: program.symbols) }.joined(separator: " ")))"
        case .errors(let e): return "(\(e.map { program.types.format($0, symbols: program.symbols) }.joined(separator: "|")))"
        case .pin(_, let value): return describe(value)
        }
    }

    /// Two types may be written alike, so a name already taken is numbered.
    private func unique(_ name: String) -> String {
        out.functions.contains { $0.symbolName == name } ? "\(name).\(out.functions.count)" : name
    }

    private func dropsWithoutPanic(_ type: TypeID, _ seen: Set<TypeID>) -> Bool {
        if seen.contains(type) { return true }
        if case .nominal(let sym, _) = program.types[type], properties.hasDeinit(type),
           deinits[sym]?.attributes.contains(where: { $0.name == "nopanic" }) != true { return false }
        return program.rules.directHeldTypes(of: type).allSatisfy { dropsWithoutPanic($0, seen.union([type])) }
    }

    func string(of attribute: Attribute, in file: FileID) -> String? {
        guard let ast = program.asts[file], let arg = attribute.args.first,
              case .stringLiteral(let text) = ast.arena[arg.expr].kind else { return nil }
        return String(text.drop { $0 == "\"" }.prefix { $0 != "\"" })
    }

    // MARK: - Bodies

    private func lowerFunction(_ symbol: SymbolID, _ id: InstanceID, _ arguments: Arguments) throws {
        guard case .func(let f) = program.symbols[symbol] else { return }
        if f.isBuiltin { throw Unlowered(span: out.functions[id].span, what: "`\(f.name)`") }
        if out.functions[id].convention == .c && out.functions[id].foreign == nil {
            throw Unlowered(span: f.span, what: "this calling convention")
        }
        // What the hardware enters saves what it uses; only `riscv64` vectors can
        // enter compiled code. With a frame it is an ordinary function (§12.3).
        if out.functions[id].isInterrupt && !out.functions[id].isNaked && out.functions[id].parameters.isEmpty
            && architecture != "riscv64" {
            throw Unlowered(span: f.span, what: "an `@interrupt` handler that the hardware enters on this target")
        }
        // A declaration of something defined elsewhere.
        guard let (file, decl) = bodies[symbol], let body = decl.body else { return }
        if !program.rules.substituteRow(f.capabilities, with: arguments).allSatisfy({ isErased($0.cap) }) {
            throw Unlowered(span: f.span, what: "capabilities that are passed")
        }
        var builder = FunctionBuilder(lowering: self, function: out.functions[id], file: file, arguments: arguments)
        out.functions[id] = try builder.lower(body: body, symbol: f)
    }

    private func lowerDeinit(_ owner: SymbolID, _ id: InstanceID, _ arguments: Arguments) throws {
        guard let (file, body, _, span) = deinits[owner] else { return }
        var builder = FunctionBuilder(lowering: self, function: out.functions[id], file: file, arguments: arguments)
        out.functions[id] = try builder.lowerDeinit(body: body, span: span)
    }

    /// The `deinit`, then the parts, in reverse (§5.5).
    private func lowerGlue(_ type: TypeID, _ id: InstanceID) {
        var f = out.functions[id]
        let span = f.span
        let value = MIRPlace(.pointee(1))
        f.blocks = [MIRBlock(span: span)]
        if case .nominal(let sym, let args) = program.types[type], properties.hasDeinit(type) {
            let substitution = program.rules.buildSubstitution(params: genericParams(of: sym), args: args)
            let body = instance(.deinitBody(sym, substitution), span: span)
            f.blocks[0].statements.append((.call(Call(callee: body, arguments: [.copy(.local(1))]), destination: nil), span))
        }
        func drops(_ parts: [(MIRPlace, TypeID)]) -> [(Statement, SourceSpan)] {
            parts.reversed().filter { properties.needsDrop($0.1) }.map { place, partType in
                _ = glue(partType, span: span)
                return (.drop(place), span)
            }
        }
        if let (element, count) = properties.array(type) {
            // Last element first (§5.5).
            let word = program.types.intern(.primitive(.uint64))
            let next = f.locals.count, done = f.locals.count + 1
            f.locals.append(MIRLocal(type: .value(word), kind: .temporary, span: span))
            f.locals.append(MIRLocal(type: .value(program.types.boolType), kind: .temporary, span: span))
            _ = glue(element, span: span)
            f.blocks += [MIRBlock(span: span), MIRBlock(span: span), MIRBlock(span: span)]
            f.blocks[0].statements.append((.assign(.local(next), .use(.constant(.int(UInt64(count), word)))), span))
            f.blocks[0].terminator = .goto(1)
            f.blocks[1].statements.append((.assign(.local(done), .binary(.eq, .copy(.local(next)), .constant(.int(0, word)), mode: .wrapping)), span))
            f.blocks[1].terminator = .branch(.copy(.local(done)), then: 3, else: 2)
            f.blocks[2].statements.append((.assign(.local(next), .binary(.sub, .copy(.local(next)), .constant(.int(1, word)), mode: .wrapping)), span))
            f.blocks[2].statements.append((.drop(value.appending(.index(next))), span))
            f.blocks[2].terminator = .goto(1)
            f.blocks[3].terminator = .returnNormally
        } else if let cases = properties.cases(of: type) {
            if cases.contains(where: { $0.contains { properties.needsDrop($0) } }) {
                let tag = f.locals.count
                f.locals.append(MIRLocal(type: .value(program.types.intType), kind: .temporary, span: span))
                f.blocks[0].statements.append((.assign(.local(tag), .discriminant(value)), span))
                var targets: [(UInt64, BlockID)] = []
                let end = 1
                f.blocks.append(MIRBlock(span: span))
                f.blocks[end].terminator = .returnNormally
                for (index, payloads) in cases.enumerated() where payloads.contains(where: { properties.needsDrop($0) }) {
                    var block = MIRBlock(span: span)
                    block.statements = drops(payloads.enumerated().map { (value.appending(.payload(case: index, field: $0.offset)), $0.element) })
                    block.terminator = .goto(end)
                    targets.append((properties.tags(of: type)[index], f.blocks.count))
                    f.blocks.append(block)
                }
                f.blocks[0].terminator = .switchInt(.copy(.local(tag)), targets, otherwise: end)
            } else {
                f.blocks[0].terminator = .returnNormally
            }
        } else {
            let isTuple: Bool
            if case .tuple = program.types[type] { isTuple = true } else { isTuple = false }
            f.blocks[0].statements += drops(properties.fields(of: type).enumerated().map {
                (value.appending(isTuple ? .tupleElement($0.offset) : .field($0.offset)), $0.element)
            })
            f.blocks[0].terminator = .returnNormally
        }
        out.functions[id] = f
    }

    /// A marker, or a capability struct of no size, is not passed (§9.7).
    func isErased(_ capability: TypeID) -> Bool {
        guard case .nominal(let sym, _) = program.types[capability] else { return false }
        if program.symbols.builtinCapabilities.values.contains(sym) {
            return sym != program.symbols.builtinCapabilities["Suspend"]
        }
        if case .struct = program.symbols[sym] { return properties.size(capability) == 0 }
        return false
    }
}
