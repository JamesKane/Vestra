import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax

/// Lowers every function, method, extension method, and nested closure in a `TypedProgram`
/// into CFG-based `VILFunction`s preserving left-to-right evaluation order (§5.6).
public final class VILBuilder {
    public let program: TypedProgram
    public let layout: TargetLayout
    public let diagnostics: DiagnosticEngine

    /// While a reflective default is built for a type that adopts it (§10): the
    /// protocol, whose `Self` is that type, and where each field's tables are.
    fileprivate private(set) var adopting: (protocolSym: SymbolID, type: TypeID, copies: [FileID])?
    /// What the types that adopt the default being built say of their parameters.
    private var adopterBounds: [SymbolID: [TypeID]] = [:]

    /// `type`, with the type that adopts the default being built for `Self`.
    func adopted(_ type: TypeID) -> TypeID {
        guard let adopting else { return type }
        let types = program.types
        func inner(_ type: TypeID) -> TypeID {
            switch types[type] {
            case .nominal(let sym, let args):
                if sym == adopting.protocolSym { return adopting.type }
                return types.intern(.nominal(sym, args.map {
                    if case .type(let t) = $0 { return .type(inner(t)) }
                    return $0
                }))
            case .optional(let held): return types.optional(inner(held))
            case .array(let element, let count): return types.array(element: inner(element), count: count)
            case .tuple(let elements): return types.intern(.tuple(elements.map(inner)))
            case .metatype(let of): return types.metatype(inner(of))
            case .function(let traits, let noPanic, let nonescaping, let brands, let params, let row, let thrown, let result):
                return types.intern(.function(
                    traits: traits, isNoPanic: noPanic, isNonescaping: nonescaping, brands: brands,
                    params: params.map { FnParamType(mode: $0.mode, type: inner($0.type)) }, capabilities: row,
                    throwsType: thrown.map(inner), returnType: inner(result)))
            default: return type
            }
        }
        return inner(type)
    }

    public init(program: TypedProgram, diagnostics: DiagnosticEngine) {
        self.program = program
        self.layout = TargetLayout(program: program)
        self.diagnostics = diagnostics
    }

    public func buildAll() -> [VILFunction] {
        onLargeStack { buildEach() }
    }

    private func buildEach() -> [VILFunction] {
        var result: [VILFunction] = []
        for fileID in program.fileOrder {
            guard let ast = program.asts[fileID],
                  let modID = program.fileModules[fileID] else { continue }
            for declID in ast.declarations {
                buildDecl(declID, fileID: fileID, ast: ast, moduleID: modID, into: &result)
            }
        }
        return result
    }

    private func buildDecl(
        _ declID: DeclID,
        fileID: FileID,
        ast: SourceFileAST,
        moduleID: ModuleID,
        into out: inout [VILFunction]
    ) {
        switch ast.arena[declID].kind {
        case .static(let st):
            if let value = st.value {
                out.append(checked(value, owned: true, named: st.name, typeParamBounds: [:], fileID: fileID, ast: ast, moduleID: moduleID))
            }
        case .const(let c):
            out.append(checked(c.value, owned: true, named: c.name, typeParamBounds: [:], fileID: fileID, ast: ast, moduleID: moduleID))
        case .function(let fn):
            if fn.body != nil, let symID = program.declSymbols[fileID]?[declID] {
                out.append(buildFunction(fn, symID: symID, ownerType: nil, fileID: fileID, ast: ast, moduleID: moduleID))
            }
        case .struct(let s):
            let sSym = program.declSymbols[fileID]?[declID]
            let selfTy = sSym.map { nominalSelfType($0) }
            for m in s.members {
                if case .deinit(let attributes, _, let body, let span) = m, let owner = sSym, let selfTy {
                    out.append(buildDeinit(body, attributes: attributes, owner: owner, selfType: selfTy, span: span, fileID: fileID, ast: ast, moduleID: moduleID))
                }
                if case .decl(let mDeclID) = m,
                   case .function(let fn) = ast.arena[mDeclID].kind,
                   fn.body != nil,
                   let mSymID = program.declSymbols[fileID]?[mDeclID]
                {
                    out.append(buildFunction(fn, symID: mSymID, ownerType: selfTy, fileID: fileID, ast: ast, moduleID: moduleID))
                }
            }
        case .enum(let e):
            let eSym = program.declSymbols[fileID]?[declID]
            let selfTy = eSym.map { nominalSelfType($0) }
            for m in e.members {
                if case .deinit(let attributes, _, let body, let span) = m, let owner = eSym, let selfTy {
                    out.append(buildDeinit(body, attributes: attributes, owner: owner, selfType: selfTy, span: span, fileID: fileID, ast: ast, moduleID: moduleID))
                }
                if case .decl(let mDeclID) = m,
                   case .function(let fn) = ast.arena[mDeclID].kind,
                   fn.body != nil,
                   let mSymID = program.declSymbols[fileID]?[mDeclID]
                {
                    out.append(buildFunction(fn, symID: mSymID, ownerType: selfTy, fileID: fileID, ast: ast, moduleID: moduleID))
                }
            }
        case .protocol(let p):
            // A default body is checked like any other: `Self` has only what the protocol states.
            guard let symID = program.declSymbols[fileID]?[declID], case .protocol(let pSym) = program.symbols[symID] else { break }
            let selfTy = program.types.intern(.nominal(symID, pSym.genericParams.compactMap { gp in
                if case .type = gp.kind { return .type(program.types.intern(.typeParam(gp.symbol))) }
                return nil
            }))
            for m in p.members {
                if case .decl(let mDeclID) = m,
                   case .function(let fn) = ast.arena[mDeclID].kind,
                   fn.body != nil,
                   let mSymID = program.declSymbols[fileID]?[mDeclID]
                {
                    // The body as written has the types of one field. Each type that
                    // adopts it is checked with its own fields, one after another.
                    let adopters = program.reflectiveCopies.filter { $0.key.protocolSym == symID && $0.key.name == fn.name }
                        .sorted { $0.key.target.rawValue < $1.key.target.rawValue }
                    adopterBounds = adopters.reduce(into: [:]) { all, one in
                        all.merge(program.reflectiveAdopters[one.key]?.bounds ?? [:]) { first, _ in first }
                    }
                    defer { adopterBounds = [:] }
                    out.append(buildFunction(fn, symID: mSymID, ownerType: selfTy, fileID: fileID, ast: ast, moduleID: moduleID))
                    for (key, fields) in adopters {
                        let copies = fields.sorted { $0.key < $1.key }.map(\.value)
                        guard let adopter = program.reflectiveAdopters[key], let first = copies.first else { continue }
                        let count = diagnostics.diagnostics.count
                        adopting = (symID, adopter.type, copies)
                        // As code generation does, it reads the first field's tables
                        // for what is in no walk.
                        let made = buildFunction(fn, symID: mSymID, ownerType: adopter.type, fileID: first, ast: ast, moduleID: moduleID)
                        made.isAdopted = true
                        out.append(made)
                        adopting = nil
                        diagnostics.dropRepeats(from: count)
                    }
                }
            }
        case .extension(let ext):
            for m in ext.members {
                if case .decl(let mDeclID) = m,
                   case .function(let fn) = ast.arena[mDeclID].kind,
                   fn.body != nil,
                   let mSymID = program.declSymbols[fileID]?[mDeclID]
                {
                    // Of a built-in type as of any other, so that `self` is checked (§5.4).
                    let selfTy = program.lowering.extensionSelfTypes[mSymID]
                    out.append(buildFunction(fn, symID: mSymID, ownerType: selfTy, fileID: fileID, ast: ast, moduleID: moduleID))
                }
            }
        default:
            break
        }
    }

    private func checked(
        _ value: ExprID, owned: Bool, named name: String, typeParamBounds: [SymbolID: [TypeID]],
        fileID: FileID, ast: SourceFileAST, moduleID: ModuleID
    ) -> VILFunction {
        let made = VILFunction(
            name: name, symbol: nil, fileID: fileID, moduleID: moduleID,
            returnType: program.types.unitType, throwsType: nil, span: ast.arena[value].span)
        let ctx = FnLowerCtx(
            builder: self, fn: made, ast: ast, fileID: fileID, moduleID: moduleID,
            typeParamBounds: typeParamBounds, outerScopes: nil)
        ctx.check(value: value, owned: owned)
        return made
    }

    private func nominalSelfType(_ symID: SymbolID) -> TypeID {
        switch program.symbols[symID] {
        case .struct(let s):
            let args: [TypeArg] = s.genericParams.map { gp in
                switch gp.kind {
                case .type: return .type(program.types.intern(.typeParam(gp.symbol)))
                case .constant: return .const(.param(gp.symbol))
                case .capabilityRow: return .row([CapEntry(cap: program.types.intern(.typeParam(gp.symbol)), isInout: false)])
                case .errorSet: return .errors([program.types.intern(.typeParam(gp.symbol))])
                }
            }
            return program.types.intern(.nominal(symID, args))
        case .enum(let e):
            let args: [TypeArg] = e.genericParams.map { gp in
                switch gp.kind {
                case .type: return .type(program.types.intern(.typeParam(gp.symbol)))
                case .constant: return .const(.param(gp.symbol))
                case .capabilityRow: return .row([CapEntry(cap: program.types.intern(.typeParam(gp.symbol)), isInout: false)])
                case .errorSet: return .errors([program.types.intern(.typeParam(gp.symbol))])
                }
            }
            return program.types.intern(.nominal(symID, args))
        default:
            return program.types.errorType
        }
    }

    /// A `deinit` body, checked like a method that reads `self`.
    private func buildDeinit(
        _ body: Block, attributes: [Attribute], owner: SymbolID, selfType: TypeID, span: SourceSpan,
        fileID: FileID, ast: SourceFileAST, moduleID: ModuleID
    ) -> VILFunction {
        let vilFn = VILFunction(
            name: "\(program.symbols.name(of: owner)).deinit",
            symbol: owner,
            fileID: fileID,
            moduleID: moduleID,
            isNoPanic: attributes.contains { $0.name == "nopanic" },
            isPanicHandler: false,
            isInterrupt: false,
            returnType: program.types.unitType,
            throwsType: nil,
            boundedEntries: [],
            span: span
        )
        var typeParamBounds: [SymbolID: [TypeID]] = [:]
        let generics: [GenericParamInfo]
        switch program.symbols[owner] {
        case .struct(let s): generics = s.genericParams
        case .enum(let e): generics = e.genericParams
        default: generics = []
        }
        for gp in generics {
            switch gp.kind {
            case .type(let bounds), .errorSet(let bounds): typeParamBounds[gp.symbol] = bounds
            case .constant, .capabilityRow: break
            }
        }
        let ctx = FnLowerCtx(
            builder: self, fn: vilFn, ast: ast, fileID: fileID, moduleID: moduleID,
            typeParamBounds: typeParamBounds, outerScopes: nil)
        let selfLocal = ctx.declareLocal(name: "self", type: selfType, isMutable: true, kind: .param(mode: .inout), span: span)
        ctx.emit(.initPlace(Place(root: selfLocal), value: .constant("param"), isNilInit: false, span: span))
        _ = ctx.lowerBlock(body, expectedResult: false, resultIsDynBorrow: false)
        if !ctx.currentBlockTerminated {
            ctx.emitAllScopeExits(downTo: 0, span: body.span.closing)
            ctx.terminate(.returnValue(nil, span: body.span))
        }
        vilFn.computePredecessors()
        return vilFn
    }

    private func buildFunction(
        _ fn: FuncDecl,
        symID: SymbolID,
        ownerType: TypeID?,
        fileID: FileID,
        ast: SourceFileAST,
        moduleID: ModuleID
    ) -> VILFunction {
        guard case .func(let fSym) = program.symbols[symID] else {
            return VILFunction(name: fn.name, symbol: symID, fileID: fileID, moduleID: moduleID, returnType: program.types.unitType, throwsType: nil, span: fn.span)
        }
        let isNoPanic = fn.attributes.contains { $0.name == "nopanic" }
        let isPanicHandler = fn.attributes.contains { $0.name == "panic_handler" }
        let isInterrupt = fn.attributes.contains { $0.name == "interrupt" }
        let bounded = parseBoundedAttributes(fn.attributes, ast: ast)

        let vilFn = VILFunction(
            // A primitive has no symbol of its own to be named by.
            name: fSym.ownerType.map { owner in
                let written = owner == program.symbols.typeSym ? ownerType.map { program.types.format($0, symbols: program.symbols) } : nil
                return "\(written ?? program.symbols.name(of: owner)).\(fn.name)"
            } ?? fn.name,
            symbol: symID,
            fileID: fileID,
            moduleID: moduleID,
            isNoPanic: isNoPanic || isPanicHandler,
            isPanicHandler: isPanicHandler,
            isInterrupt: isInterrupt,
            returnType: adopted(fSym.returnType),
            throwsType: fSym.throwsType,
            boundedEntries: bounded,
            span: fn.span
        )
        vilFn.without = fSym.without
        // Where the whole build is `@nofp`, there is nothing to check.
        vilFn.isNoFloat = !program.types.allNoFloat && fn.attributes.contains { $0.name == "nofp" }

        var typeParamBounds: [SymbolID: [TypeID]] = [:]
        func bind(_ generics: [GenericParamInfo]) {
            for gp in generics {
                // An error-set parameter's bounds hold of whatever it contains.
                switch gp.kind {
                case .type(let bs), .errorSet(let bs): typeParamBounds[gp.symbol] = bs
                case .constant, .capabilityRow: break
                }
            }
        }
        if let owner = fSym.ownerType {
            switch program.symbols[owner] {
            case .struct(let s): bind(s.genericParams)
            case .enum(let e): bind(e.genericParams)
            case .protocol(let p): bind(p.genericParams)
            default: break
            }
        }
        bind(fSym.genericParams)
        for (param, bounds) in fSym.extensionBounds { typeParamBounds[param, default: []] += bounds }
        typeParamBounds.merge(adopterBounds) { own, _ in own }

        let ctx = FnLowerCtx(
            builder: self,
            fn: vilFn,
            ast: ast,
            fileID: fileID,
            moduleID: moduleID,
            typeParamBounds: typeParamBounds,
            outerScopes: nil
        )

        // Bind `self` if instance method
        if !fn.isStatic, let selfTy = ownerType {
            let mode = fn.receiverMode ?? .read
            let selfLocal = ctx.declareLocal(
                name: "self",
                type: selfTy,
                isMutable: mode == .inout,
                kind: .param(mode: mode),
                span: fn.span
            )
            ctx.emit(.initPlace(Place(root: selfLocal), value: .constant("param"), isNilInit: false, span: fn.span))
        }

        // Bind function parameters
        for p in fSym.params {
            let pLocal = ctx.declareLocal(
                name: p.name,
                type: adopted(p.type),
                isMutable: p.mode == .inout,
                kind: .param(mode: p.mode),
                span: fn.span
            )
            ctx.emit(.initPlace(Place(root: pLocal), value: .constant("param"), isNilInit: false, span: fn.span))
        }
        ctx.declareRow(fSym.capabilities, span: fn.span)

        for (index, written) in fn.params.enumerated() where index < fSym.params.count {
            guard let value = written.defaultValue else { continue }
            vilFn.nestedClosures.append(checked(
                value, owned: fSym.params[index].mode == .sink, named: "\(vilFn.name).$default\(index)",
                typeParamBounds: typeParamBounds, fileID: fileID, ast: ast, moduleID: moduleID))
        }

        if let body = fn.body {
            var result = ctx.lowerBlock(body, expectedResult: fSym.returnType != program.types.unitType, resultIsDynBorrow: ctx.isDynBoundType(fSym.returnType))
            if !ctx.currentBlockTerminated {
                result = result.map { ctx.materialize($0, span: body.span) }
                ctx.emitAllScopeExits(downTo: 0, span: body.span.closing)
                ctx.terminate(.returnValue(result?.operand, span: body.span))
            }
        }

        vilFn.computePredecessors()
        return vilFn
    }

    // MARK: - Type Property Queries

    public func isLinearType(_ ty: TypeID, typeParamBounds: [SymbolID: [TypeID]]) -> Bool {
        if ty == program.types.errorType { return false }
        // `Self` in a protocol's default has only what the protocol states (§5.5).
        if case .nominal(let sym, _) = program.types[ty], case .protocol = program.symbols[sym] {
            return !refines(sym, program.symbols.discardableProtoSym)
        }
        return !program.rules.conforms(ty, to: program.symbols.discardableProtoSym, typeParamBounds: typeParamBounds)
    }

    private func refines(_ protocolSym: SymbolID, _ wanted: SymbolID, _ seen: Set<SymbolID> = []) -> Bool {
        if protocolSym == wanted { return true }
        guard !seen.contains(protocolSym), case .protocol(let proto) = program.symbols[protocolSym] else { return false }
        return proto.superProtocols.contains {
            guard case .nominal(let above, _) = program.types[$0] else { return false }
            return refines(above, wanted, seen.union([protocolSym]))
        }
    }

    public func isNonescapingType(_ ty: TypeID, typeParamBounds: [SymbolID: [TypeID]]) -> Bool {
        if ty == program.types.errorType { return false }
        return !program.rules.conforms(ty, to: program.symbols.escapableProtoSym, typeParamBounds: typeParamBounds)
    }

    public func isWritableViewType(_ ty: TypeID, visited: Set<TypeID> = []) -> Bool {
        if visited.contains(ty) { return false }
        var next = visited
        next.insert(ty)
        switch program.types[ty] {
        case .nominal(let sym, _):
            if sym == program.symbols.mutSpanSym || sym == program.symbols.mutChunksSym { return true }
            return program.rules.directHeldTypes(of: ty).contains { isWritableViewType($0, visited: next) }
        case .tuple(let es):
            return es.contains { isWritableViewType($0, visited: next) }
        case .array(let elem, _):
            return isWritableViewType(elem, visited: next)
        case .optional(let inner):
            return isWritableViewType(inner, visited: next)
        default:
            return false
        }
    }

    public func isImplicitlyCopyable(_ ty: TypeID, typeParamBounds: [SymbolID: [TypeID]] = [:]) -> Bool {
        program.rules.isImplicitlyCopyable(ty, typeParamBounds: typeParamBounds) { layout.layout(of: $0)?.size }
    }

    public func hasDeinitType(_ ty: TypeID, visited: Set<TypeID> = []) -> Bool {
        if visited.contains(ty) { return false }
        var next = visited
        next.insert(ty)
        if case .nominal(let sym, _) = program.types[ty] {
            if case .struct(let s) = program.symbols[sym], s.hasDeinit { return true }
            if case .enum(let e) = program.symbols[sym], e.hasDeinit { return true }
        }
        return program.rules.directHeldTypes(of: ty).contains { hasDeinitType($0, visited: next) }
    }

    public func parseBoundedAttributes(_ attrs: [Attribute], ast: SourceFileAST) -> [BoundedEntry] {
        var entries: [BoundedEntry] = []
        for attr in attrs where attr.name == "bounded" {
            for arg in attr.args {
                guard let label = arg.label,
                      let kind = BoundedEntry.Kind(rawValue: label) else { continue }
                switch ast.arena[arg.expr].kind {
                case .ident(let pName):
                    entries.append(BoundedEntry(kind: kind, paramName: pName, span: arg.span))
                case .selfLower:
                    entries.append(BoundedEntry(kind: kind, paramName: "self", span: arg.span))
                default:
                    break
                }
            }
        }
        return entries
    }

    public func isDeclaredTypeExemptFromViewBound(_ ty: TypeID) -> Bool {
        switch program.types[ty] {
        case .primitive(let p): return p != .str
        case .nominal(let sym, _): return sym == program.symbols.ptrSym || sym == program.symbols.mutPtrSym
        default: return false
        }
    }
}

// MARK: - Per-Function Lowering Context

private struct LoweredValue {
    /// Where a part taken out by a pattern came from, for what is known of it (§5.7).
    var nilFrom: Place? = nil
    let operand: VILOperand
    let type: TypeID
    let localID: LocalID?
    let place: Place?
    let isNilLiteral: Bool
    /// For a value with no local or place of its own: the locals its views come from.
    let carried: [LocalID]

    /// The local that stands for a closure literal, for the loan analysis only.
    let closureLocal: LocalID?

    var loanFrom: [LocalID] { (localID ?? place?.root ?? closureLocal).map { [$0] } ?? carried }

    init(
        operand: VILOperand,
        type: TypeID,
        localID: LocalID? = nil,
        place: Place? = nil,
        isNilLiteral: Bool = false,
        carried: [LocalID] = [],
        closureLocal: LocalID? = nil
    ) {
        self.operand = operand
        self.type = type
        self.localID = localID
        self.place = place
        self.isNilLiteral = isNilLiteral
        self.carried = carried
        self.closureLocal = closureLocal
    }
}

private struct LoopTargets {
    let label: String?
    let headerBlock: BlockID
    let exitBlock: BlockID
    let scopeDepth: Int
    let isConsuming: Bool
}

private final class FnLowerCtx {
    let builder: VILBuilder
    let fn: VILFunction
    let ast: SourceFileAST
    /// Under which number the tables are: in a walk, those of the field it is at.
    private(set) var fileID: FileID
    /// Whether this is in a walk of the fields that `adopting` has.
    private var isWalking = false
    let moduleID: ModuleID
    let typeParamBounds: [SymbolID: [TypeID]]
    let outerScopes: [[String: (type: TypeID, isMutable: Bool)]]?

    var currentBlock: BlockID
    var currentBlockTerminated: Bool = false
    var scopes: [[String: LocalID]] = [[:]]
    var scopeLocals: [[LocalID]] = [[]]
    /// The `defer` blocks in force: the scope each is in, how many of its locals
    /// were declared above it, and the names visible where it is written.
    var defers: [(depth: Int, localsAbove: Int, names: [[String: LocalID]], body: Block, file: FileID, isWalking: Bool)] = []
    var loopStack: [LoopTargets] = []
    /// The enclosing `do` blocks: where an error goes and which scopes it leaves.
    var handlerStack: [(dispatch: BlockID, depth: Int, pending: Int, error: LocalID)] = []
    /// The error type of the last `try` lowered toward each handler's slot.
    var errorTypes: [LocalID: TypeID] = [:]
    /// How many `linear` values have been moved into a call or aggregate not yet
    /// made: leaving then would strand them (§5.5).
    var pendingLinear = 0
    /// The calls whose arguments are being lowered, the innermost last (§5.6).
    private var openCalls: [Int] = []
    private var nextCall = 0

    /// Lowers a whole body that stands by itself, for its ownership to be checked.
    func check(block: Block) {
        let result = lowerBlock(block, expectedResult: fn.returnType != builder.program.types.unitType)
        if !currentBlockTerminated {
            emitAllScopeExits(downTo: 0, span: block.span.closing)
            terminate(.returnValue(result?.operand, span: block.span))
        }
        finishCheck(at: block.span)
    }

    /// An expression that is evaluated where no body of this program holds it: a
    /// default argument or an initializer. `owned` says that its value is taken.
    func check(value expr: ExprID, owned: Bool) {
        let result = lowerExpr(expr, mode: owned ? .sink : .read)
        if !owned { rejectUnconsumedTemporary(result, of: expr, at: ast.arena[expr].span) }
        finishCheck(at: ast.arena[expr].span)
    }

    private func finishCheck(at span: SourceSpan) {
        if !currentBlockTerminated {
            emitAllScopeExits(downTo: 0, span: span)
            terminate(.returnValue(nil, span: span))
        }
        fn.computePredecessors()
    }

    /// Notes a value moved toward a call or aggregate still being built.
    /// A result that is not a local yet, a closure say, gets one that holds what
    /// it views, so that leaving can be judged.
    func materialize(_ value: LoweredValue, span: SourceSpan) -> LoweredValue {
        if case .local = value.operand { return value }
        guard builder.isNonescapingType(value.type, typeParamBounds: typeParamBounds) else { return value }
        let temp = makeTemp(type: value.type, span: span)
        derive(temp, from: [value], span: span)
        return LoweredValue(operand: .local(temp), type: value.type, localID: temp)
    }

    /// A `read` or `inout` argument that is no place and no local, a field of a
    /// temporary or a `const` say, is held in a temporary, so that what a callee
    /// views of it is bounded (§5.4, §5.5). A view or a function value carries its
    /// own bound, and a `StrConst` views static data. A value that only holds a
    /// view has storage of its own too, and is held with what it views.
    func heldTemporary(_ value: LoweredValue, span: SourceSpan) -> LoweredValue {
        guard value.place == nil, value.localID == nil, value.closureLocal == nil, !value.isNilLiteral,
              value.type != builder.program.types.unitType, value.type != builder.program.types.strConstType,
              !isViewItself(value.type),
              !builder.isLinearType(value.type, typeParamBounds: typeParamBounds) else { return value }
        let temp = makeTemp(type: value.type, span: span)
        emit(.initPlace(Place(root: temp), value: value.operand, isNilInit: false, span: span))
        derive(temp, from: [value], span: span)
        return LoweredValue(operand: .local(temp), type: value.type, localID: temp)
    }

    /// What a stored value leaves viewed: nothing where the place can hold no
    /// view, as with a number read through one (§5.4).
    private func loanStored(_ value: LoweredValue, into type: TypeID) -> LocalID? {
        builder.isNonescapingType(type, typeParamBounds: typeParamBounds) ? value.loanFrom.first : nil
    }

    private func isViewItself(_ type: TypeID) -> Bool {
        let symbols = builder.program.symbols
        switch builder.program.types[type] {
        case .function, .closure, .dynBound: return true
        case .primitive(let p): return p == .str
        case .nominal(let symbol, _):
            return symbol == symbols.spanSym || symbol == symbols.mutSpanSym || symbol == symbols.mutChunksSym
        default: return false
        }
    }

    func hold(_ value: LoweredValue) {
        if builder.isLinearType(value.type, typeParamBounds: typeParamBounds) { pendingLinear += 1 }
    }

    /// A `linear` temporary that is only looked at is never consumed (§5.5).
    func rejectUnconsumedTemporary(_ value: LoweredValue, of expr: ExprID, at span: SourceSpan) {
        guard isTemporary(expr) else { return }
        if value.place == nil && builder.isLinearType(value.type, typeParamBounds: typeParamBounds) {
            builder.diagnostics.error(.linearNotConsumed, "this `linear` temporary is only borrowed, so nothing consumes it: bind it first (§5.5)", at: span)
        }
    }

    /// Whether an expression makes a value of its own. An element reached through a
    /// view is memory, not a temporary.
    func isTemporary(_ expr: ExprID) -> Bool {
        switch ast.arena[expr].kind {
        case .call, .try, .tuple, .arrayLiteral, .if, .match, .do: return true
        case .comptimeExpr(let inner): return isTemporary(inner)
        case .forceUnwrap(let inner): return isTemporary(inner)
        case .binary(let op, _, _): return op == .nilCoalesce
        default: return false
        }
    }

    /// Whether leaving for a handler or caller that already holds `kept` values
    /// would strand one.
    func rejectStranding(_ exit: String, keeping kept: Int, at span: SourceSpan) {
        if pendingLinear > kept {
            builder.diagnostics.error(.linearNotConsumed, "`\(exit)` here would strand a `linear` value already moved toward a call or aggregate (§5.5)", at: span)
        }
    }

    /// The path ends at what does not return, which is an exit that runs nothing:
    /// no `defer` and no `deinit` (§5.5).
    func endPath(at span: SourceSpan) {
        guard !currentBlockTerminated else { return }
        if pendingLinear > 0 {
            builder.diagnostics.error(
                .linearNotConsumed,
                "this does not return, and would strand a `linear` value already moved toward a call or aggregate (§5.5)", at: span)
        }
        if loopStack.contains(where: { $0.isConsuming }) {
            builder.diagnostics.error(
                .linearNotConsumed, "a call that does not return cannot stand inside a consuming `for ... in sink` loop (§5.5)", at: span)
        }
        let owned = scopeLocals.joined().filter { fn.locals[$0.rawValue].kind != .temp }
        emit(.neverReturns(locals: owned, span: span))
        terminate(.unreachable)
    }
    var nextBorrowID: Int = 0
    var nextLoopID: Int = 0
    var activeWithDepth: Int? = nil
    /// The `if`s and `match`es written after `comptime`.
    private var comptimeBranches: Set<ExprID> = []

    /// Tracks outer names already bound as closure captures in this closure.
    var captureLocals: [String: LocalID] = [:]
    /// The names `with` bound, which are borrowed for its block.
    var boundCapabilities: Set<LocalID> = []
    /// Bases of a `.count`, which reads nothing.
    private var counted: Set<ExprID> = []
    /// Temporaries that end with the statement being lowered.
    var pendingTemps: [LocalID] = []
    /// How many temporaries there were when each scope was entered.
    var tempMarks: [Int] = [0]

    init(
        builder: VILBuilder,
        fn: VILFunction,
        ast: SourceFileAST,
        fileID: FileID,
        moduleID: ModuleID,
        typeParamBounds: [SymbolID: [TypeID]],
        outerScopes: [[String: (type: TypeID, isMutable: Bool)]]?
    ) {
        self.builder = builder
        self.fn = fn
        self.ast = ast
        self.fileID = fileID
        self.moduleID = moduleID
        self.typeParamBounds = typeParamBounds
        fn.typeParamBounds = typeParamBounds
        self.outerScopes = outerScopes
        self.currentBlock = fn.addBlock(label: "entry")
    }

    var scopeDepth: Int { scopes.count - 1 }

    func emit(_ inst: VILInstruction) {
        guard !currentBlockTerminated else { return }
        fn.blocks[currentBlock.rawValue].instructions.append(inst)
    }

    func terminate(_ term: VILTerminator) {
        guard !currentBlockTerminated else { return }
        fn.blocks[currentBlock.rawValue].terminator = term
        currentBlockTerminated = true
    }

    func switchToBlock(_ id: BlockID) {
        currentBlock = id
        currentBlockTerminated = false
    }

    func freshBorrow() -> BorrowID {
        let id = BorrowID(nextBorrowID)
        nextBorrowID += 1
        return id
    }

    func pushScope() {
        defers.removeAll { $0.depth >= scopes.count }
        scopes.append([:])
        tempMarks = Array(tempMarks.prefix(scopeLocals.count)) + [pendingTemps.count]
        scopeLocals.append([])
    }

    func popScope(span: SourceSpan) {
        guard scopes.count > 1 else { return }
        emitScopeExit(depth: scopeDepth, span: span)
        defers.removeAll { $0.depth >= scopeDepth }
        scopeLocals.removeLast()
        scopes.removeLast()
    }

    func emitAllScopeExits(downTo targetDepth: Int, span: SourceSpan) {
        guard targetDepth < scopeLocals.count else { return }
        for d in stride(from: scopeLocals.count - 1, through: targetDepth, by: -1) {
            emitScopeExit(depth: d, span: span)
        }
    }

    /// An early exit unwinds newest first (§5.5): the temporaries of the innermost
    /// statement, then the block's locals and `defer`s, then what was made before
    /// the block was entered, and so outwards.
    func unwind(downTo targetDepth: Int, keeping kept: [LocalID] = [], span: SourceSpan) {
        var upper = pendingTemps.count
        func end(from mark: Int) {
            let ended = pendingTemps[mark..<upper].filter { !kept.contains($0) }
            if !ended.isEmpty && !currentBlockTerminated { emit(.tempEnd(ended, span: span)) }
            upper = mark
        }
        for depth in stride(from: scopeLocals.count - 1, through: targetDepth, by: -1) {
            end(from: min(depth < tempMarks.count ? tempMarks[depth] : 0, upper))
            emitScopeExit(depth: depth, span: span)
        }
        if targetDepth == 0 { end(from: 0) }
    }

    /// Leaves one scope: ends its locals, running each `defer` block after the
    /// locals declared below it and before those declared above it (§5.5).
    private func emitScopeExit(depth: Int, span: SourceSpan) {
        let locals = scopeLocals[depth]
        var end = locals.count
        for (index, entry) in defers.enumerated().reversed() where entry.depth == depth {
            if currentBlockTerminated { return }
            if end > entry.localsAbove {
                emit(.scopeExit(locals: Array(locals[entry.localsAbove..<end]), span: span))
                end = entry.localsAbove
            }
            replayDefer(at: index)
        }
        if end > 0 && !currentBlockTerminated {
            emit(.scopeExit(locals: Array(locals[..<end]), span: span))
        }
    }

    /// Lowers a `defer` block as if it were written here, with the names it saw.
    private func replayDefer(at index: Int) {
        let entry = defers[index]
        let savedScopes = scopes, savedLocals = scopeLocals, savedDefers = defers
        scopes = entry.names
        scopeLocals = Array(savedLocals.prefix(entry.depth + 1))
        scopeLocals[entry.depth] = Array(scopeLocals[entry.depth].prefix(entry.localsAbove))
        defers = Array(savedDefers.prefix(index))
        let savedTables = (fileID, isWalking)
        (fileID, isWalking) = (entry.file, entry.isWalking)
        _ = lowerBlock(entry.body, expectedResult: false)
        (fileID, isWalking) = savedTables
        scopes = savedScopes
        scopeLocals = savedLocals
        defers = savedDefers
    }

    @discardableResult
    func declareLocal(
        name: String,
        type: TypeID,
        isMutable: Bool,
        kind: LocalKind,
        span: SourceSpan
    ) -> LocalID {
        let id = LocalID(fn.locals.count)
        let info = LocalInfo(
            id: id,
            name: name,
            type: type,
            isMutable: isMutable,
            kind: kind,
            scopeDepth: scopeDepth,
            declSpan: span,
            isLinear: builder.isLinearType(type, typeParamBounds: typeParamBounds),
            isNonescaping: builder.isNonescapingType(type, typeParamBounds: typeParamBounds),
            isWritableView: builder.isWritableViewType(type),
            isImplicitlyCopyable: builder.isImplicitlyCopyable(type, typeParamBounds: typeParamBounds),
            isCopyable: builder.program.rules.isCopyable(type),
            hasDeinit: builder.hasDeinitType(type)
        )
        fn.addLocal(info)
        if kind == .temp { pendingTemps.append(id) }
        var isLent = false
        if case .lent = kind { isLent = true }
        if kind != .temp && kind != .dropFlag && !isLent {
            scopes[scopes.count - 1][name] = id
            scopeLocals[scopeLocals.count - 1].append(id)
        }
        return id
    }

    /// A place for storage that is only lent: in no scope, so never consumed or
    /// dropped. A move out of it, or of a part, is refused.
    func lentPlace(_ what: String, type: TypeID, from: [LocalID] = [], ends: Bool = false, span: SourceSpan) -> Place {
        let id = declareLocal(name: "$lent\(fn.locals.count)", type: type, isMutable: false, kind: .lent(what, ends: ends), span: span)
        if ends { pendingTemps.append(id) }
        emit(.initPlace(Place(root: id), value: .constant("lent"), isNilInit: false, span: span))
        if !from.isEmpty { emit(.loanDerive(dest: id, from: from, span: span)) }
        return Place(root: id)
    }

    /// The place of the `static` that `exprID` names, if it names one.
    private func staticPlace(_ exprID: ExprID) -> Place? {
        guard builder.program.staticNames[fileID]?.contains(exprID) == true else { return nil }
        let name: String
        switch ast.arena[exprID].kind {
        case .ident(let n), .member(_, let n): name = n
        default: return nil
        }
        return lentPlace("the `static` `\(name)`", type: exprType(exprID), span: ast.arena[exprID].span)
    }

    private func constElement(_ args: [BracketArg]) -> Int? {
        guard let first = args.first, case .arg(let index) = first.kind else { return nil }
        return extractConstInt(index.expr)
    }

    private func isLent(_ place: Place) -> Bool {
        if case .lent = fn.locals[place.root.rawValue].kind { return true }
        return false
    }

    func makeTemp(type: TypeID, span: SourceSpan) -> LocalID {
        declareLocal(name: "_tmp\(fn.locals.count)", type: type, isMutable: false, kind: .temp, span: span)
    }

    /// `dest` takes the views of `values`, if its type can hold any.
    /// The value of a branch is the value of what it is a branch of.
    func forward(_ values: [LoweredValue]) {
        for case .local(let id) in values.map(\.operand) where fn.locals[id.rawValue].kind == .temp {
            fn.forwardedTemps.insert(id)
        }
    }

    func derive(_ dest: LocalID?, from values: [LoweredValue], span: SourceSpan) {
        guard let dest, fn.locals[dest.rawValue].isNonescaping else { return }
        emit(.loanDerive(dest: dest, from: values.flatMap(\.loanFrom), span: span))
    }

    /// One argument of a call. A `read` or `inout` argument is a borrow of its place,
    /// or of the temporary that holds it, from here to the call.
    func loanArgument(
        _ value: LoweredValue, mode: ParamMode, declaredType: TypeID, contribution: Contribution, span: SourceSpan,
        copied: Bool = false
    ) -> LoanArg {
        if copied { builder.program.copiedArguments.insert(Written(span, in: fileID)) }
        // What is copied out views nothing, whatever view it was read through.
        var passed = copied ? nil : value.loanFrom.first
        let root = value.place?.root ?? value.localID ?? value.closureLocal
        if mode != .sink, let place = value.place ?? (value.localID ?? value.closureLocal).map({ Place(root: $0) }) {
            let borrow = makeTemp(type: value.type, span: span)
            if isExclusiveFunctionValue(value.type) {
                emit(.loanLend(dest: borrow, place: place, span: span))
            } else if copied {
                emit(.loanCopy(dest: borrow, place: place, span: span))
            } else {
                emit(.loanBorrow(dest: borrow, place: place, mode: mode == .inout ? .inoutMut : .read, span: span))
            }
            passed = borrow
        }
        let exempt = mode == .read && builder.isDeclaredTypeExemptFromViewBound(declaredType)
        // What was borrowed to make this argument is the call's own (§5.6).
        if let call = openCalls.last, let passed { emit(.loanOwn(call: call, value: passed, span: span)) }
        return LoanArg(
            mode: mode, value: passed, root: root, declaredType: declaredType,
            isView: builder.isNonescapingType(value.type, typeParamBounds: typeParamBounds),
            contribution: exempt ? .none : contribution)
    }

    /// §5.6: a `read` argument that is copied implicitly, holds no view and
    /// bounds neither the result nor the error is copied out. A `sink` one is
    /// taken by value anyway.
    func isCopiedOut(
        _ type: TypeID, mode: ParamMode, declaredType: TypeID, contribution: Contribution, resultsEscape: Bool
    ) -> Bool {
        mode == .read && builder.isImplicitlyCopyable(type, typeParamBounds: typeParamBounds)
            && !builder.isNonescapingType(type, typeParamBounds: typeParamBounds)
            // An array whose length a `const` parameter gives may be any size.
            && !holds(type) { if case .array(_, let count) = builder.program.types[$0] { count.isSymbolic } else { false } }
            && (resultsEscape || contribution == .none || builder.isDeclaredTypeExemptFromViewBound(declaredType))
    }

    /// Whether `type`, or anything a value of it holds, is one `found` says.
    func holds(_ type: TypeID, visited: Set<TypeID> = [], _ found: (TypeID) -> Bool) -> Bool {
        if visited.contains(type) { return false }
        return found(type) || builder.program.rules.directHeldTypes(of: type)
            .contains { holds($0, visited: visited.union([type]), found) }
    }

    /// Whether a value of `type` may hold a view once the types are known. A
    /// body is checked once, so `T?` may view where `T` may (§5.4).
    func mayHoldView(_ type: TypeID) -> Bool {
        holds(type) { builder.isNonescapingType($0, typeParamBounds: typeParamBounds) }
    }

    /// Whether `value` is a protocol capability where its block holds it.
    func isCapabilityWords(_ value: LoweredValue) -> Bool {
        guard let place = value.place, place.projections.isEmpty, isDynBoundType(value.type) else { return false }
        return boundCapabilities.contains(place.root) || fn.rowParams.contains(place.root)
    }

    /// A `nonescaping` function value may change what it borrows, so using it is exclusive (§7.4).
    func isExclusiveFunctionValue(_ type: TypeID) -> Bool {
        guard case .function(let traits, _, _, _, _, _, _, _) = builder.program.types[type] else { return false }
        return !traits.contains(.pointer) && !traits.contains(.named) && !traits.contains(.shareable)
            && builder.isNonescapingType(type, typeParamBounds: typeParamBounds)
    }

    /// What a closure's body does to the places it captured, one access for each.
    private func captureLog(
        _ body: VILFunction, skipping: Set<String> = []
    ) -> [(name: String, projections: [PlaceProjection], mode: BorrowMode)] {
        var log: [(name: String, projections: [PlaceProjection], mode: BorrowMode)] = []
        func note(_ place: Place, _ mode: BorrowMode) {
            guard case .closureCapture(let name, _, _) = body.locals[place.root.rawValue].kind,
                  !skipping.contains(name) else { return }
            // An index that is worked out in the body is not known outside it.
            let path = Array(place.projections.prefix { $0 != .dynIndex })
            if let i = log.firstIndex(where: { $0.name == name && path.starts(with: $0.projections) }) {
                if mode == .inoutMut { log[i].mode = mode }
                return
            }
            let inside = log.filter { $0.name == name && $0.projections.starts(with: path) }
            log.removeAll { $0.name == name && $0.projections.starts(with: path) }
            log.append((name, path, inside.contains { $0.mode == .inoutMut } ? .inoutMut : mode))
        }
        for block in body.blocks {
            for inst in block.instructions {
                switch inst {
                case .readPlace(let p, let isMut, _): note(p, isMut ? .inoutMut : .read)
                case .copyPlace(let p, _, _, _): note(p, .read)
                case .movePlace(let p, _, _), .destructure(let p, _), .optTake(let p, _, _),
                     .assignPlace(let p, _, _, _), .optPut(let p, _, _), .optReplace(let p, _, _, _),
                     .loanStore(let p, _, _), .loanLend(_, let p, _):
                    note(p, .inoutMut)
                case .loanBorrow(_, let p, let mode, _): note(p, mode)
                case .loanCopy(_, let p, _): note(p, .read)
                case .loanClosure(_, let captures, _): for c in captures { note(c.place, c.mode) }
                default: break
                }
            }
        }
        return log
    }

    /// The places a once-run closure moves out of. Their captures become locals the
    /// body owns, initialized on entry and, if `linear`, consumed on every path.
    private func ownMovedCaptures(_ body: VILFunction) -> [(name: String, projections: [PlaceProjection])] {
        var moved: [(name: String, projections: [PlaceProjection])] = []
        var owned: Set<LocalID> = []
        for block in body.blocks {
            for inst in block.instructions {
                let place: Place
                switch inst {
                case .movePlace(let p, _, _), .destructure(let p, _): place = p
                default: continue
                }
                guard case .closureCapture(let name, _, _) = body.locals[place.root.rawValue].kind else { continue }
                owned.insert(place.root)
                let path = Array(place.projections.prefix { $0 != .dynIndex })
                if moved.contains(where: { $0.name == name && path.starts(with: $0.projections) }) { continue }
                moved.removeAll { $0.name == name && $0.projections.starts(with: path) }
                moved.append((name, path))
            }
        }
        for local in owned {
            body.locals[local.rawValue].kind = .local
            // An exit above the first mention of it leaves it behind too.
            for block in body.blocks {
                switch block.terminator {
                case .returnValue(_, let span), .throwErr(_, let span):
                    let ends = block.instructions.contains { inst in
                        if case .scopeExit(let locals, _) = inst { return locals.contains(local) }
                        return false
                    }
                    if !ends { block.instructions.append(.scopeExit(locals: [local], span: span)) }
                default: break
                }
            }
        }
        return moved
    }

    /// A hidden local that stands for a scope, for views that must not outlive it.
    func anchor(_ name: String, depth: Int, span: SourceSpan) -> LocalID {
        let id = declareLocal(name: "\(name)\(fn.locals.count)", type: builder.program.types.unitType, isMutable: false, kind: .temp, span: span)
        pendingTemps.removeLast()
        scopeLocals[min(depth, scopeLocals.count - 1)].append(id)
        return id
    }

    /// The name a capability of the row goes by, and the type of its value (§8.1).
    /// A built-in marker has no value, and nothing can view it.
    func capabilityValue(_ capability: TypeID) -> (name: String, type: TypeID)? {
        var bare = capability
        if case .dynBound(let bounds) = builder.program.types[capability], let first = bounds.first { bare = first }
        guard case .nominal(let sym, _) = builder.program.types[bare],
              !builder.program.symbols.builtinCapabilities.values.contains(sym) else { return nil }
        let name = builder.program.symbols.name(of: sym)
        if name == "Suspend" { return nil }
        if case .protocol = builder.program.symbols[sym] { return (name, builder.program.types.intern(.dynBound([bare]))) }
        return (name, bare)
    }

    /// Each capability of the row is a place of the body's, as a parameter is, so that
    /// what views it is tracked (§5.4).
    func declareRow(_ row: [CapEntry], span: SourceSpan) {
        for entry in row {
            guard let (name, type) = capabilityValue(entry.cap) else { continue }
            let local = declareLocal(name: name, type: type, isMutable: entry.isInout, kind: .param(mode: entry.isInout ? .inout : .read), span: span)
            fn.rowParams.insert(local)
            emit(.initPlace(Place(root: local), value: .constant("param"), isNilInit: false, span: span))
        }
    }

    /// The capability `module.Name` is the value of, which is the local of that
    /// name as when it is written alone (§8.1).
    private func qualifiedCapability(_ exprID: ExprID) -> LocalID? {
        guard case .member(let base, let name) = ast.arena[exprID].kind,
              case .module = builder.program.types[exprType(base)],
              let capability = capabilityValue(exprType(exprID)), capability.name == name else { return nil }
        return lookupLocal(name)
    }

    /// The local a `with` binding's capability names inside its block.
    private func bindCapability(_ binding: WithBinding, depth: Int) -> LocalID? {
        guard let capability = builder.program.boundCapabilities[binding.span],
              let (name, type) = capabilityValue(capability) else { return nil }
        let local = declareLocal(name: name, type: type, isMutable: true, kind: .temp, span: binding.span)
        pendingTemps.removeLast()
        scopeLocals[min(depth, scopeLocals.count - 1)].append(local)
        scopes[scopes.count - 1][name] = local
        return local
    }

    /// The value built from `values`: it views what they view, and if none of them
    /// can hold a view, it is tied to the scope that built it (§5.4).
    func build(_ dest: LocalID, from values: [LoweredValue], span: SourceSpan) {
        for value in values {
            if case .local(let id) = value.operand, fn.locals[id.rawValue].kind == .temp { fn.consumedTemps.insert(id) }
        }
        guard fn.locals[dest.rawValue].isNonescaping else { return }
        if values.contains(where: { builder.isNonescapingType($0.type, typeParamBounds: typeParamBounds) }) {
            derive(dest, from: values, span: span)
        } else if !isEnumThatMayNotView(fn.locals[dest.rawValue].type) {
            let scope = anchor("$unattached", depth: scopeDepth, span: span)
            emit(.loanBorrow(dest: dest, place: Place(root: scope), mode: .read, span: span))
        }
    }

    /// An enum not declared `nonescaping`: a case of it with no view in it
    /// views nothing, whatever another case might hold (§5.4).
    private func isEnumThatMayNotView(_ type: TypeID) -> Bool {
        guard case .nominal(let sym, _) = builder.program.types[type],
              case .enum(let e) = builder.program.symbols[sym] else { return false }
        return !e.modifiers.contains(.nonescaping)
    }

    func lookupLocal(_ name: String) -> LocalID? {
        for scope in scopes.reversed() {
            if let id = scope[name] { return id }
        }
        // Check closure capture from enclosing function
        if let outer = outerScopes {
            if let existing = captureLocals[name] { return existing }
            for oScope in outer.reversed() {
                if let entry = oScope[name] {
                    let capID = declareLocal(
                        name: name,
                        type: entry.type,
                        isMutable: entry.isMutable,
                        kind: .closureCapture(outerName: name, isMutable: entry.isMutable, outerType: entry.type),
                        span: fn.span
                    )
                    captureLocals[name] = capID
                    // Held from entry to the end of the closure, wherever it is first named.
                    if let i = scopeLocals.indices.last, i > 0 {
                        scopeLocals[i].removeAll { $0 == capID }
                        scopeLocals[0].append(capID)
                    }
                    fn.blocks[0].instructions.insert(
                        .initPlace(Place(root: capID), value: .constant("capture"), isNilInit: false, span: fn.span), at: 0)
                    return capID
                }
            }
        }
        return nil
    }

    func recordOuterCaptureAccess(localID: LocalID, mode: BorrowMode, isMoved: Bool, span: SourceSpan) {
        guard case .closureCapture(let outerName, _, _) = fn.locals[localID.rawValue].kind else { return }
        fn.capturedOuterAccesses.append((outerName: outerName, mode: mode, isMoved: isMoved, span: span))
    }

    func exprType(_ exprID: ExprID) -> TypeID {
        builder.adopted(builder.program.exprTypes[fileID]?[exprID] ?? builder.program.types.errorType)
    }

    func isDynBoundType(_ ty: TypeID) -> Bool {
        if case .dynBound = builder.program.types[ty] { return true }
        return false
    }

    // MARK: - Block & Statement Lowering

    func lowerBlock(_ block: Block, expectedResult: Bool, resultIsDynBorrow: Bool = false) -> LoweredValue? {
        pushScope()
        var lastVal: LoweredValue? = nil
        for (i, stmtID) in block.statements.enumerated() {
            if currentBlockTerminated { break }
            let isLast = (i == block.statements.count - 1)
            lastVal = lowerStmt(stmtID, wantResult: isLast && expectedResult, resultIsDynBorrow: isLast && resultIsDynBorrow)
        }
        if !currentBlockTerminated {
            // The view a block gives is made before its locals end, so that one of
            // them ending while it is viewed is seen (§5.4).
            lastVal = lastVal.map { materialize($0, span: block.span) }
            popScope(span: block.span.closing)
        } else {
            // Still pop compiler-side scope stack without emitting unreachable scopeExit
            if scopes.count > 1 {
                scopes.removeLast()
                scopeLocals.removeLast()
            }
        }
        return lastVal
    }

    func lowerStmt(_ stmtID: StmtID, wantResult: Bool, resultIsDynBorrow: Bool = false) -> LoweredValue? {
        let mark = pendingTemps.count
        let value = lowerStmtBody(stmtID, wantResult: wantResult, resultIsDynBorrow: resultIsDynBorrow)
        // A temporary ends with its statement, except the one that is the block's value.
        let kept = value.map { keptTemps(of: $0) } ?? []
        let ended = pendingTemps[mark...].filter { !kept.contains($0) }
        if !ended.isEmpty { emit(.tempEnd(ended, span: ast.arena[stmtID].span)) }
        pendingTemps.removeSubrange(mark...)
        pendingTemps.append(contentsOf: kept.filter { fn.locals[$0.rawValue].kind == .temp })
        return value
    }

    private func keptTemps(of value: LoweredValue) -> [LocalID] {
        if builder.isNonescapingType(value.type, typeParamBounds: typeParamBounds) { return value.loanFrom }
        return value.localID.map { [$0] } ?? []
    }

    private func lowerStmtBody(_ stmtID: StmtID, wantResult: Bool, resultIsDynBorrow: Bool) -> LoweredValue? {
        let node = ast.arena[stmtID]
        switch node.kind {
        case .binding(let isMut, let patID, _, let valExpr):
            let val = lowerExpr(valExpr, mode: .sink)
            // `let _ = e` ends a temporary here.
            if case .wildcard = ast.arena[patID].kind, val.place == nil, let lid = val.localID,
               fn.locals[lid.rawValue].kind == .temp, !builder.isLinearType(val.type, typeParamBounds: typeParamBounds) {
                emit(.discardValue(lid, type: val.type, span: node.span))
                fn.consumedTemps.insert(lid)
            }
            bindPattern(patID, value: val, isMutable: isMut, isBorrowed: false, borrowSource: nil, span: node.span)
            return nil

        case .discard(let exprID):
            let val = lowerExpr(exprID, mode: .sink)
            if let lid = val.localID {
                emit(.discardValue(lid, type: val.type, span: node.span))
            } else if builder.isLinearType(val.type, typeParamBounds: typeParamBounds) {
                let tmp = makeTemp(type: val.type, span: node.span)
                emit(.discardValue(tmp, type: val.type, span: node.span))
            }
            return nil

        case .assign(let targetExpr, let op, let valueExpr):
            // §5.6: Evaluate LHS sub-expressions first, then RHS, then store.
            let targetPlace = lowerLValuePlace(targetExpr)
            // `p op= e` is `p = p op e`: what is not copied is borrowed until then (§5.6).
            var held: LocalID? = nil
            if op != .assign,
               !builder.isImplicitlyCopyable(exprType(targetExpr), typeParamBounds: typeParamBounds) {
                let borrow = makeTemp(type: exprType(targetExpr), span: ast.arena[targetExpr].span)
                emit(.loanBorrow(dest: borrow, place: targetPlace, mode: .read, span: ast.arena[targetExpr].span))
                held = borrow
            }
            let rhsVal = lowerExpr(valueExpr, mode: .sink)
            if let held { emit(.loanUse(held, span: node.span)) }
            if op != .assign {
                let binary: BinaryOp? = switch op {
                case .divAssign: .div
                case .remAssign: .rem
                case .shlAssign: .shl
                case .shrAssign: .shr
                default: nil
                }
                if binary.map({ !trapRules.cannotTrap($0, by: valueExpr, of: exprType(targetExpr)) }) ?? true {
                    emitCheckedAssignOp(op, span: node.span)
                }
            }
            do {
                let place = targetPlace
                let rootInfo = fn.locals[place.root.rawValue]
                recordOuterCaptureAccess(localID: place.root, mode: .inoutMut, isMoved: false, span: node.span)
                let isThroughView = rootInfo.isWritableView || rootInfo.isNonescaping
                let stored = loanStored(rhsVal, into: exprType(targetExpr))
                defer { emit(.loanStore(dest: place, value: stored, span: node.span)) }
                // A field of an ordinary struct is assigned by itself, whatever else
                // of the struct has been moved out (§5.7).
                if isThroughView && !place.projections.isEmpty, let view = viewReached(targetExpr) {
                    // Writing through a MutSpan element (`dst[0] = v`) reads/borrows `dst` inout without overwriting `dst` itself.
                    // The view is only read here, so what is known `nil` through it stands;
                    // the store is the write. A view that is itself a local is used by
                    // the write, and reading it whole would reach every element.
                    if !view.projections.isEmpty { emit(.readPlace(view, span: node.span)) }
                }
                emit(.assignPlace(place, value: rhsVal.operand, isNilAssign: rhsVal.isNilLiteral, span: node.span))
            }
            return nil

        case .expr(let exprID):
            let exprMode: ParamMode = (wantResult && !resultIsDynBorrow) ? .sink : .read
            let val = lowerExpr(exprID, mode: exprMode)
            // A `Result` is never silently discarded (§7.1, §9).
            if !wantResult, case .nominal(let sym, _) = builder.program.types[val.type], sym == builder.program.symbols.resultSym {
                builder.diagnostics.error(.unusedResult, "the `Result` is discarded; propagate it with `try`, or match it", at: node.span)
            }
            if !wantResult && val.type != builder.program.types.unitType && val.type != builder.program.types.neverType {
                if builder.isLinearType(val.type, typeParamBounds: typeParamBounds) {
                    let lid = val.localID ?? makeTemp(type: val.type, span: node.span)
                    emit(.discardValue(lid, type: val.type, span: node.span))
                }
            }
            // The value of the block is taken before its locals end.
            if wantResult && resultIsDynBorrow && (!isDynBoundType(val.type) || val.place != nil) {
                let tmp = makeTemp(type: fn.returnType, span: node.span)
                if let p = val.place, !isDynBoundType(val.type) { emit(.loanBorrow(dest: tmp, place: p, mode: .read, span: node.span)) }
                else { derive(tmp, from: [val], span: node.span) }
                return LoweredValue(operand: .local(tmp), type: fn.returnType, localID: tmp)
            }
            return wantResult ? val : nil

        case .return(let exprID):
            if let loop = loopStack.last(where: { $0.isConsuming }) {
                builder.diagnostics.error(
                    .linearNotConsumed,
                    "cannot `return` early out of a consuming `for ... in sink` loop (§5.5)",
                    at: node.span
                )
                _ = loop
            }
            let retDyn = isDynBoundType(fn.returnType)
            var val = exprID.map { lowerExpr($0, mode: retDyn ? .read : .sink) }
            val = val.map { materialize($0, span: node.span) }
            rejectStranding("return", keeping: 0, at: node.span)
            let kept = val.map { keptTemps(of: $0) } ?? []
            unwind(downTo: 0, keeping: kept, span: node.span)
            terminate(.returnValue(val?.operand, span: node.span))
            return nil

        case .break(let label):
            rejectStranding("break", keeping: 0, at: node.span)
            if let target = findLoopTarget(label: label) {
                if target.isConsuming {
                    builder.diagnostics.error(
                        .linearNotConsumed,
                        "cannot `break` out of a consuming `for ... in sink` loop (§5.5)",
                        at: node.span
                    )
                }
                unwind(downTo: target.scopeDepth, span: node.span)
                terminate(.br(target.exitBlock))
            }
            return nil

        case .continue(let label):
            rejectStranding("continue", keeping: 0, at: node.span)
            if let target = findLoopTarget(label: label) {
                unwind(downTo: target.scopeDepth, span: node.span)
                terminate(.br(target.headerBlock))
            }
            return nil

        case .while(let label, let cond, let body):
            lowerWhile(label: label, condition: cond, body: body, span: node.span)
            return nil

        case .for(let label, let patID, let isSink, let iterExpr, let body):
            lowerFor(label: label, pattern: patID, isSink: isSink, iterable: iterExpr, body: body, span: node.span)
            return nil

        case .with(let bindings, let body, _):
            var borrows: [BorrowID] = []
            // A place bound as a capability stays borrowed for the whole block (§8.2),
            // and the holder of that loan lives as long as the block's scope.
            pushScope()
            for wb in bindings {
                if let valExpr = wb.value {
                    let val = lowerExpr(valExpr, mode: .read)
                    if let p = val.place {
                        let b = freshBorrow()
                        let mode: BorrowMode = wb.isInout ? .inoutMut : .read
                        emit(.beginBorrow(b, p, mode: mode, span: wb.span))
                        borrows.append(b)
                        let named = bindCapability(wb, depth: scopeDepth)
                        if let named { boundCapabilities.insert(named); fn.boundCapabilities.insert(named) }
                        if let named { emit(.initPlace(Place(root: named), value: .constant("with"), isNilInit: false, span: wb.span)) }
                        let holder = named ?? anchor("$cap", depth: scopeDepth, span: wb.span)
                        emit(.loanBorrow(dest: holder, place: p, mode: mode, span: wb.span))
                        // Over a temporary it is good for the block alone (§8.2).
                        if fn.locals[p.root.rawValue].kind != .temp || fn.capabilityHolders.contains(p.root)
                            || p.projections.contains(.deref) {
                            fn.capabilityHolders.insert(holder)
                        }
                    } else if builder.isLinearType(val.type, typeParamBounds: typeParamBounds) {
                        builder.diagnostics.error(.linearNotConsumed, "`with` binding cannot own a `linear` temporary (§8.2)", at: wb.span)
                    } else if let holder = bindCapability(wb, depth: scopeDepth) {
                        boundCapabilities.insert(holder)
                        fn.boundCapabilities.insert(holder)
                        emit(.initPlace(Place(root: holder), value: .constant("with"), isNilInit: false, span: wb.span))
                        // The capability views a temporary that ends with the block.
                        let owner = anchor("$owned", depth: scopeDepth, span: wb.span)
                        emit(.loanBorrow(dest: holder, place: Place(root: owner), mode: .read, span: wb.span))
                    }
                }
            }
            let savedWith = activeWithDepth
            activeWithDepth = scopeDepth + 1
            let value = lowerBlock(body, expectedResult: wantResult)
            activeWithDepth = savedWith
            for b in borrows.reversed() {
                emit(.endBorrow(b, span: node.span))
            }
            popScope(span: node.span.closing)
            return wantResult ? value : nil

        case .asm(let args, _):
            for arg in args {
                switch arg.kind {
                case .input(let ops):
                    for op in ops { _ = lowerExpr(op.expr, mode: .read) }
                case .inout(let ops):
                    for op in ops {
                        _ = lowerExpr(op.expr, mode: .read)
                        emit(.assignPlace(lowerLValuePlace(op.expr), value: .constant("asm"), isNilAssign: false, span: op.span))
                    }
                case .output(let ops), .lateOutput(let ops):
                    for op in ops {
                        emit(.assignPlace(lowerLValuePlace(op.expr), value: .constant("asm"), isNilAssign: false, span: op.span))
                    }
                default:
                    break
                }
            }
            if args.contains(where: { if case .options(let names) = $0.kind { return names.contains("noreturn") }; return false }) {
                endPath(at: node.span)
            }
            return nil

        case .defer(let body):
            defers.append((scopeDepth, scopeLocals[scopeDepth].count, scopes, body, fileID, isWalking))
            return nil

        case .declare(let isMutable, let name, _):
            let type = builder.adopted(builder.program.declaredTypes[fileID]?[stmtID] ?? builder.program.types.errorType)
            let local = declareLocal(name: name, type: type, isMutable: isMutable, kind: .local, span: node.span)
            emit(.declarePlace(local, span: node.span))
            return nil
        }
    }

    private func findLoopTarget(label: String?) -> LoopTargets? {
        if let label {
            return loopStack.reversed().first { $0.label == label }
        }
        return loopStack.last
    }

    // MARK: - Loop Lowering

    private func lowerWhile(label: String?, condition: WhileCondition, body: Block, span: SourceSpan) {
        let headerBB = fn.addBlock(label: "while.cond")
        let bodyBB = fn.addBlock(label: "while.body")
        let exitBB = fn.addBlock(label: "while.exit")

        terminate(.br(headerBB))
        switchToBlock(headerBB)
        let loopID = nextLoopID; nextLoopID += 1
        emit(.loopHead(id: loopID, span: span))

        switch condition {
        case .expr(let condExpr):
            lowerCondition(condExpr)
            if case .boolLiteral(true) = ast.arena[condExpr].kind {
                // Control leaves `while true` only by `break` (§7.1).
                terminate(.br(bodyBB))
            } else {
                terminate(.condBr(thenBlock: bodyBB, elseBlock: exitBB))
            }
            switchToBlock(bodyBB)
            loopStack.append(LoopTargets(label: label, headerBlock: headerBB, exitBlock: exitBB, scopeDepth: scopeDepth + 1, isConsuming: false))
            _ = lowerBlock(body, expectedResult: false)
            loopStack.removeLast()
            if !currentBlockTerminated { terminate(.br(headerBB)) }

        case .let(let patID, let isSink, let scrutExpr):
            let scrutVal = lowerExpr(scrutExpr, mode: isSink ? .sink : .read)
            terminate(.condBr(thenBlock: bodyBB, elseBlock: exitBB))
            switchToBlock(bodyBB)
            pushScope()
            let innerTy = unwrapOptionalType(scrutVal.type)
            let innerVal = LoweredValue(operand: .constant("unwrapped"), type: innerTy, carried: scrutVal.loanFrom)
            var holder: LocalID? = nil
            if isInoutBinding(patID), let place = scrutVal.place {
                holder = holdScrutinee(place, type: scrutVal.type, span: span)
            }
            bindPattern(patID, value: innerVal, isMutable: false, isBorrowed: !isSink && scrutVal.place != nil, borrowSource: scrutVal.place, span: span, holder: holder)
            loopStack.append(LoopTargets(label: label, headerBlock: headerBB, exitBlock: exitBB, scopeDepth: scopeDepth, isConsuming: false))
            _ = lowerBlock(body, expectedResult: false)
            loopStack.removeLast()
            if !currentBlockTerminated {
                popScope(span: span.closing)
                terminate(.br(headerBB))
            } else {
                scopes.removeLast(); scopeLocals.removeLast()
            }
        }

        switchToBlock(exitBB)
    }

    private func lowerFor(label: String?, pattern patID: PatternID, isSink: Bool, iterable iterExpr: ExprID, body: Block, span: SourceSpan) {
        let iterVal = lowerExpr(iterExpr, mode: isSink ? .sink : .read)
        if !isSink { rejectUnconsumedTemporary(iterVal, of: iterExpr, at: ast.arena[iterExpr].span) }
        // An `Iterator` is changed by each step, and what it yields is owned.
        let yielded = builder.program.iteratorLoops[fileID]?[iterExpr]
        let elemTy = yielded ?? elementTypeOfIterable(iterVal.type)

        if isSink, yielded == nil, case .nominal(let sym, _) = builder.program.types[iterVal.type],
           sym == builder.program.symbols.spanSym || sym == builder.program.symbols.mutSpanSym {
            builder.diagnostics.error(.moveOutOfBorrow, "`for x in sink` takes an array: a view does not own its elements (§7.5)", at: ast.arena[iterExpr].span)
        }

        if isSink, let p = iterVal.place {
            emit(.consumingLoopBegin(place: p, span: span))
        }

        var sequence: LocalID? = nil
        var source = iterVal.place
        if !isSink, source == nil, yielded == nil {
            source = lowerToLocal(iterVal, span: ast.arena[iterExpr].span)
        }
        if !isSink, let p = source {
            let held = makeTemp(type: iterVal.type, span: span)
            emit(.loanBorrow(dest: held, place: p, mode: yielded != nil || isInoutBinding(patID) ? .inoutMut : .read, span: ast.arena[iterExpr].span))
            sequence = held
        }

        let headerBB = fn.addBlock(label: "for.cond")
        let bodyBB = fn.addBlock(label: "for.body")
        let exitBB = fn.addBlock(label: "for.exit")

        terminate(.br(headerBB))
        switchToBlock(headerBB)
        let loopID = nextLoopID; nextLoopID += 1
        emit(.loopHead(id: loopID, span: span))
        // A temporary iterator is used again by each step (§7.5).
        if yielded != nil, iterVal.place == nil, let iterator = iterVal.localID {
            emit(.readPlace(Place(root: iterator), span: span))
        }
        // The body of a walk is there once for each type of field. Which comes
        // next is left open, as for moves it counts as the body of a loop (§10).
        let outerTables = (fileID, isWalking)
        defer { (fileID, isWalking) = outerTables }
        var copies = [fileID]
        if let adopting = builder.adopting, !isWalking, isFieldsOfSelf(iterExpr) {
            copies = Set(adopting.copies).sorted { $0.rawValue < $1.rawValue }
            isWalking = true
        }
        var bodies = [bodyBB]
        for _ in copies.dropFirst() {
            let other = fn.addBlock(label: "for.field"), body = fn.addBlock(label: "for.body")
            terminate(.condBr(thenBlock: bodies.last!, elseBlock: other))
            switchToBlock(other)
            bodies.append(body)
        }
        terminate(.condBr(thenBlock: bodies.last!, elseBlock: exitBB))

        for (copy, start) in zip(copies, bodies) {
            fileID = copy
            switchToBlock(start)
            if let sequence { emit(.loanUse(sequence, span: span)) }
            pushScope()
            let elemLocal = makeTemp(type: elemTy, span: span)
            let elemVal = LoweredValue(operand: .local(elemLocal), type: elemTy, localID: elemLocal)
            derive(elemLocal, from: [iterVal], span: span)
            bindPattern(patID, value: elemVal, isMutable: false, isBorrowed: !isSink && yielded == nil, borrowSource: yielded == nil ? source : nil, span: span,
                        holder: isInoutBinding(patID) ? sequence : nil)
            loopStack.append(LoopTargets(label: label, headerBlock: headerBB, exitBlock: exitBB, scopeDepth: scopeDepth,
                                         // Only linear elements must all be taken (§7.5).
                                         isConsuming: isSink && builder.isLinearType(elemTy, typeParamBounds: typeParamBounds)))
            _ = lowerBlock(body, expectedResult: false)
            loopStack.removeLast()
            if !currentBlockTerminated {
                popScope(span: span.closing)
                terminate(.br(headerBB))
            } else {
                scopes.removeLast(); scopeLocals.removeLast()
            }
        }

        switchToBlock(exitBB)
        if isSink {
            emit(.consumingLoopEnd(span: span))
        }
    }

    // MARK: - Expression Lowering

    /// Lowers an expression and then what its place asks of the value: an
    /// `Optional` around it, or a `dyn P` or `Span` that borrows it where it is.
    func lowerExpr(_ exprID: ExprID, mode: ParamMode) -> LoweredValue {
        guard let target = builder.program.coercions[fileID]?[exprID] else { return lowerExprPlain(exprID, mode: mode) }
        var wrapped = target
        if case .optional(let inner) = builder.program.types[target] { wrapped = inner }
        let source = exprType(exprID)
        var views = false
        switch builder.program.types[wrapped] {
        // One `dyn` view made into another is another pair of words. Passed
        // `inout` it is a temporary, as one formed at the call is (§5.4); else
        // it is a copy, with the bound of the first.
        case .dynBound: if case .dynBound = builder.program.types[source] { views = mode == .inout && source != wrapped } else { views = true }
        case .nominal(let sym, _) where sym == builder.program.symbols.spanSym:
            if case .nominal(let from, _) = builder.program.types[source] { views = from == builder.program.symbols.mutSpanSym }
        default: break
        }
        guard views else {
            let v = lowerExprPlain(exprID, mode: mode)
            guard wrapped != target else { return v }
            return LoweredValue(operand: v.operand, type: target, localID: v.localID, place: v.place, isNilLiteral: v.isNilLiteral,
                                carried: v.carried, closureLocal: v.closureLocal)
        }
        let span = ast.arena[exprID].span
        let value = lowerExprPlain(exprID, mode: mode == .inout ? .inout : .read)
        let dst = makeTemp(type: target, span: span)
        let borrow: BorrowMode = mode == .inout ? .inoutMut : .read
        if let place = value.place {
            emit(.loanBorrow(dest: dst, place: place, mode: borrow, span: span))
        } else if builder.isNonescapingType(source, typeParamBounds: typeParamBounds), !value.loanFrom.isEmpty {
            derive(dst, from: [value], span: span)
        } else {
            // A temporary source lives to the end of the statement (§5.4).
            let owner = value.localID ?? makeTemp(type: source, span: span)
            if value.localID == nil { emit(.initPlace(Place(root: owner), value: value.operand, isNilInit: false, span: span)) }
            emit(.loanBorrow(dest: dst, place: Place(root: owner), mode: borrow, span: span))
        }
        return LoweredValue(operand: .local(dst), type: target, localID: dst)
    }

    private func lowerExprPlain(_ exprID: ExprID, mode: ParamMode) -> LoweredValue {
        let node = ast.arena[exprID]
        let ty = exprType(exprID)
        if builder.program.trappingStores.contains(node.span) { emit(.bitsStore(span: node.span)) }

        switch node.kind {
        case .unitLiteral:
            return LoweredValue(operand: .unit, type: ty)

        case .statement(let stmt):
            // `asm` as a value is rejected by the type checker.
            return lowerStmt(stmt, wantResult: true) ?? LoweredValue(operand: .unit, type: ty)

        case .nilLiteral:
            // §5.4: `nil` has an empty view bound (static/empty, may go anywhere — X5).
            return LoweredValue(operand: .nilConst, type: ty, isNilLiteral: true)

        case .boolLiteral(let b):
            return LoweredValue(operand: .constant(b ? "true" : "false"), type: ty)

        case .intLiteral(let s), .floatLiteral(let s), .stringLiteral(let s), .byteStringLiteral(let s), .byteCharLiteral(let s):
            return LoweredValue(operand: .constant(s), type: ty)

        case .implicitMember(let name):
            // Fieldless enum case has empty view bound (§5.4)
            return LoweredValue(operand: .constant(".\(name)"), type: ty)

        case .ident(let name):
            guard let localID = lookupLocal(name) else {
                if mode == .sink, case .nominal(let sym, _) = builder.program.types[ty],
                   case .struct(let s) = builder.program.symbols[sym], s.modifiers.contains(.capability) {
                    builder.diagnostics.error(.typeMismatch, "the capability `\(name)` cannot be moved: it is borrowed from the row (§8.1)", at: node.span)
                }
                if let place = staticPlace(exprID) {
                    return lowerPlaceUse(place, type: ty, mode: mode, span: node.span)
                }
                return LoweredValue(operand: .constant(name), type: ty)
            }
            return lowerPlaceUse(Place(root: localID), type: ty, mode: mode, span: node.span)

        case .selfLower:
            guard let localID = lookupLocal("self") else {
                return LoweredValue(operand: .constant("self"), type: ty)
            }
            return lowerPlaceUse(Place(root: localID), type: ty, mode: mode, span: node.span)

        case .addr(_, let index):
            if let index {
                _ = lowerExpr(index, mode: .read)
                if case .symbol(let symbol)? = builder.program.lowering.names[fileID]?[exprID],
                   case .staticVar(let table) = builder.program.symbols[symbol],
                   !trapRules.indexCannotTrap(of: table.type, index) {
                    emit(.boundsCheck(span: node.span))
                }
            }
            return LoweredValue(operand: .constant("const"), type: ty)

        case .selfUpper, .typeOf:
            return LoweredValue(operand: .constant("const"), type: ty)

        case .member(let baseExpr, let fieldName):
            if let place = tryBuildPlace(exprID) {
                requireCopyOutOfPacked(exprID, type: ty, at: node.span)
                return lowerPlaceUse(place, type: ty, mode: mode, span: node.span)
            }
            // A count is known without reading the array.
            if fieldName == "count" { counted.insert(baseExpr) }
            let baseVal = lowerExpr(baseExpr, mode: .read)
            rejectUnconsumedTemporary(baseVal, of: baseExpr, at: node.span)
            if let place = baseVal.place, isLent(place), !builder.isImplicitlyCopyable(ty, typeParamBounds: typeParamBounds) {
                let part = place.appending(.field(name: fieldName, index: fieldIndex(of: fieldName, on: exprType(baseExpr))))
                return lowerPlaceUse(part, type: ty, mode: mode, span: node.span)
            }
            return LoweredValue(operand: .constant(".\(fieldName)"), type: ty, carried: baseVal.loanFrom)

        case .optionalMember(let baseExpr, let fieldName):
            let baseVal = lowerExpr(baseExpr, mode: .read)
            rejectUnconsumedTemporary(baseVal, of: baseExpr, at: node.span)
            var wrapped = ty
            if case .optional(let w) = builder.program.types[ty] { wrapped = w }
            if mode == .sink, !builder.isImplicitlyCopyable(wrapped, typeParamBounds: typeParamBounds) {
                builder.diagnostics.error(.moveOutOfBorrow, "cannot move `\(fieldName)` out through `?.`; bind the value with `if let` or `match` (§5.7)", at: node.span)
            }
            // A view of what it reaches ends with the statement, unless that is a view itself.
            if !builder.isNonescapingType(ty, typeParamBounds: typeParamBounds) {
                let place = lentPlace("what `?.` reaches", type: ty, from: baseVal.loanFrom, ends: true, span: node.span)
                return lowerPlaceUse(place, type: ty, mode: .read, span: node.span)
            }
            if !builder.isImplicitlyCopyable(wrapped, typeParamBounds: typeParamBounds) {
                let place = lentPlace("what `?.` reaches", type: ty, from: baseVal.loanFrom, span: node.span)
                return lowerPlaceUse(place, type: ty, mode: .read, span: node.span)
            }
            return LoweredValue(operand: .constant("?.\(fieldName)"), type: ty, carried: baseVal.loanFrom)

        case .bracketApply(let baseExpr, let args):
            // Check if this is indexing on array/Span/MutSpan
            let baseTy = exprType(baseExpr)
            let isIndexable: Bool
            switch builder.program.types[baseTy] {
            case .array: isIndexable = true
            case .nominal(let sym, _): isIndexable = (sym == builder.program.symbols.spanSym || sym == builder.program.symbols.mutSpanSym)
            default: isIndexable = false
            }
            // `value[field]` in a reflective default is a field of the value (§10).
            if !isIndexable, let place = reflectedPlace(baseExpr, args) {
                return lowerPlaceUse(place, type: ty, mode: mode, span: node.span)
            }
            if isIndexable {
                if let place = tryBuildPlace(exprID) {
                    requireCopyOutOfPacked(exprID, type: ty, at: node.span)
                    emitBoundsCheck(baseExpr, args, span: node.span)
                    return lowerPlaceUse(place, type: ty, mode: mode, span: node.span)
                }
                let baseVal = lowerExpr(baseExpr, mode: .read)
                rejectUnconsumedTemporary(baseVal, of: baseExpr, at: node.span)
                for a in args { if case .arg(let ca) = a.kind { _ = lowerExpr(ca.expr, mode: .read) } }
                emitBoundsCheck(baseExpr, args, span: node.span)
                // Nothing is moved out of an indexed element (§5.7), whatever holds it.
                if let place = baseVal.place, isLent(place) {
                    let element = place.appending(constElement(args).map { .constIndex($0) } ?? .dynIndex)
                    return lowerPlaceUse(element, type: ty, mode: mode, span: node.span)
                }
                // An array that is a temporary ends with its statement, and so does a
                // view of its element. A view's element lasts as the view's sources do.
                var owned = false
                if case .array = builder.program.types[baseTy] { owned = !builder.isNonescapingType(ty, typeParamBounds: typeParamBounds) }
                if owned || !builder.isImplicitlyCopyable(ty, typeParamBounds: typeParamBounds) {
                    let place = lentPlace("an indexed element", type: ty, from: baseVal.loanFrom, ends: owned, span: node.span)
                    return lowerPlaceUse(place, type: ty, mode: mode, span: node.span)
                }
                return LoweredValue(operand: .constant("elem"), type: ty, carried: baseVal.loanFrom)
            }
            return LoweredValue(operand: .constant("inst"), type: ty)

        case .copy(let innerExpr):
            if let place = tryBuildPlace(innerExpr) {
                let dst = makeTemp(type: ty, span: node.span)
                emit(.copyPlace(place, explicit: true, dest: dst, span: node.span))
                if builder.isNonescapingType(ty, typeParamBounds: typeParamBounds) {
                    emit(.loanDerive(dest: dst, from: [place.root], span: node.span))
                }
                return LoweredValue(operand: .local(dst), type: ty, localID: dst)
            }
            let inner = lowerExpr(innerExpr, mode: .read)
            if !builder.program.rules.conforms(inner.type, to: builder.program.symbols.copyableProtoSym, typeParamBounds: typeParamBounds) {
                builder.diagnostics.error(.copyOfMoveOnly, "cannot `copy` move-only type `\(builder.program.types.format(inner.type, symbols: builder.program.symbols))` (§5.2)", at: node.span)
            }
            return inner

        case .unary(let op, let operand):
            let v = lowerExpr(operand, mode: .read)
            // A literal has no value to negate that could overflow (§4.1).
            var isLiteral = false
            if case .intLiteral = ast.arena[operand].kind { isLiteral = true }
            if op == .negate && !isLiteral && builder.program.types.isInteger(ty) {
                emit(.checkedUnaryNeg(span: node.span))
            }
            return LoweredValue(operand: .constant("unop"), type: ty, carried: v.loanFrom)

        case .binary(.nilCoalesce, let lhs, let rhs):
            return lowerCoalesce(lhs, rhs, mode: mode, type: ty, span: node.span)

        case .binary(let op, let lhs, let rhs):
            let left = lowerExpr(lhs, mode: .read)
            rejectUnconsumedTemporary(left, of: lhs, at: ast.arena[lhs].span)
            // An operand too large to copy is borrowed until the operator is applied (§5.6).
            var held: LocalID? = nil
            if let place = left.place, !builder.isImplicitlyCopyable(exprType(lhs), typeParamBounds: typeParamBounds) {
                let borrow = makeTemp(type: exprType(lhs), span: ast.arena[lhs].span)
                emit(.loanBorrow(dest: borrow, place: place, mode: .read, span: ast.arena[lhs].span))
                held = borrow
            }
            // The right side of `&&` and `||` may not run (§5.6).
            if op == .logicalAnd || op == .logicalOr {
                let right = fn.addBlock(label: "rhs"), merge = fn.addBlock(label: "rhs.done")
                terminate(.condBr(thenBlock: right, elseBlock: merge))
                switchToBlock(right)
                _ = lowerExpr(rhs, mode: .read)
                terminate(.br(merge))
                switchToBlock(merge)
            } else {
                let right = lowerExpr(rhs, mode: .read)
                rejectUnconsumedTemporary(right, of: rhs, at: ast.arena[rhs].span)
            }
            if let held { emit(.loanUse(held, span: node.span)) }
            if !trapRules.cannotTrap(op, by: rhs, of: exprType(lhs)) {
                emitBinaryArithInst(op: op, type: exprType(lhs), span: node.span)
            }
            return LoweredValue(operand: .constant("binop"), type: ty)

        case .bitCast(let inner, _):
            _ = lowerExpr(inner, mode: .read)
            return LoweredValue(operand: .constant("bitcast"), type: ty)

        case .forceUnwrap(let inner):
            let v = lowerExpr(inner, mode: mode)
            emit(.forceUnwrap(span: node.span))
            if mode != .sink, v.place != nil {
                return LoweredValue(operand: v.operand, type: ty, localID: v.localID, place: v.place)
            }
            return LoweredValue(operand: .constant("unwrap"), type: ty, carried: v.loanFrom)

        case .try(let kind, let inner):
            // The operand is a `Result`, which `try` takes apart.
            let operand = lowerExpr(inner, mode: .sink)
            var v = operand
            if ty != builder.program.types.neverType, let source = operand.localID ?? operand.place?.root {
                let value = makeTemp(type: ty, span: node.span)
                emit(.movePlace(operand.localID.map { Place(root: $0) } ?? Place(root: source), dest: value, span: node.span))
                derive(value, from: [operand], span: node.span)
                v = LoweredValue(operand: .local(value), type: ty, localID: value)
            }
            if kind == .force {
                emit(.tryForce(span: node.span))
            } else if kind == .propagate {
                if loopStack.contains(where: { $0.isConsuming }) {
                    builder.diagnostics.error(.linearNotConsumed, "cannot use `try` inside a consuming `for ... in sink` loop (§5.5)", at: node.span)
                }
                rejectStranding("try", keeping: handlerStack.last?.pending ?? 0, at: node.span)
                var thrown: TypeID? = nil
                if case .nominal(let sym, let targs) = builder.program.types[operand.type],
                   sym == builder.program.symbols.resultSym, targs.count == 2, case .type(let e) = targs[1] { thrown = e }
                lowerErrorEdge(from: operand, thrown: thrown, span: node.span)
            } else if kind == .optional {
                // `try?` requires error type to be Discardable (§5.5)
            }
            // Only the error comes back.
            if ty == builder.program.types.neverType {
                endPath(at: node.span)
                return LoweredValue(operand: .unit, type: ty)
            }
            return v

        case .throw(let errExpr):
            if loopStack.contains(where: { $0.isConsuming }) {
                builder.diagnostics.error(.linearNotConsumed, "cannot `throw` inside a consuming `for ... in sink` loop (§5.5)", at: node.span)
            }
            let ev = lowerExpr(errExpr, mode: .sink)
            rejectStranding("throw", keeping: handlerStack.last?.pending ?? 0, at: node.span)
            if let handler = handlerStack.last {
                // To the clauses of the `do`, as the error of a `try` goes.
                errorTypes[handler.error] = ev.type
                if builder.isNonescapingType(ev.type, typeParamBounds: typeParamBounds) {
                    emit(.loanDerive(dest: handler.error, from: ev.loanFrom, span: node.span))
                }
                unwind(downTo: handler.depth, keeping: keptTemps(of: ev), span: node.span)
                terminate(.br(handler.dispatch))
            } else {
                unwind(downTo: 0, keeping: keptTemps(of: ev), span: node.span)
                terminate(.throwErr(ev.operand, span: node.span))
            }
            return LoweredValue(operand: .unit, type: builder.program.types.neverType)

        case .tuple(let elems):
            let held = pendingLinear
            let values = elems.map { element in
                let value = lowerExpr(element, mode: .sink)
                hold(value)
                return value
            }
            pendingLinear = held
            let tmp = makeTemp(type: ty, span: node.span)
            build(tmp, from: values, span: node.span)
            emit(.initPlace(Place(root: tmp), value: .unit, isNilInit: false, span: node.span))
            for (index, value) in values.enumerated() {
                let element = Place(root: tmp).appending(.field(name: "\(index)", index: index))
                if value.isNilLiteral {
                    emit(.assumeKnownNil(element, span: node.span))
                } else {
                    emit(.carryKnownNil(from: value.operand, to: element, span: node.span))
                }
            }
            return LoweredValue(operand: .local(tmp), type: ty, localID: tmp)

        case .arrayLiteral(let elems):
            var elemIsNil: [Bool] = []
            var values: [LoweredValue] = []
            let held = pendingLinear
            defer { pendingLinear = held }
            for e in elems {
                let ev = lowerExpr(e, mode: .sink)
                hold(ev)
                values.append(ev)
                elemIsNil.append(ev.isNilLiteral)
            }
            let tmp = makeTemp(type: ty, span: node.span)
            emit(.initPlace(Place(root: tmp), value: .unit, isNilInit: false, span: node.span))
            for (idx, isNil) in elemIsNil.enumerated() {
                emit(.arrayInitElement(Place(root: tmp, projections: [.constIndex(idx)]), isNil: isNil, span: node.span))
            }
            for (idx, value) in values.enumerated() where !value.isNilLiteral {
                emit(.carryKnownNil(from: value.operand, to: Place(root: tmp, projections: [.constIndex(idx)]), span: node.span))
            }
            derive(tmp, from: values, span: node.span)
            return LoweredValue(operand: .local(tmp), type: ty, localID: tmp)

        case .arrayRepeat(let valExpr, let countExpr):
            // Each element is evaluated anew, so leaving from a later one would
            // strand the `linear` values of the earlier ones (§5.5, §11).
            let held = pendingLinear
            if case .array(_, let count) = builder.program.types[ty], count.asInt.map({ $0 > 1 }) ?? true,
               builder.isLinearType(exprType(valExpr), typeParamBounds: typeParamBounds) {
                pendingLinear += 1
            }
            let v = lowerExpr(valExpr, mode: .read)
            pendingLinear = held
            _ = lowerExpr(countExpr, mode: .read)
            if case .ident = ast.arena[valExpr].kind, v.place != nil,
               !builder.isImplicitlyCopyable(exprType(valExpr), typeParamBounds: typeParamBounds) {
                builder.diagnostics.error(.typeMismatch, "a repeat literal takes an implicitly copyable value or a `const` (§11)", at: ast.arena[valExpr].span)
            }
            let tmp = makeTemp(type: ty, span: node.span)
            // The value is now part of the array, and not dropped on its own.
            if let made = v.localID, fn.locals[made.rawValue].kind == .temp { fn.consumedTemps.insert(made) }
            // The temporary holds the array from here, as a stack need counts it (§12.7).
            emit(.initPlace(Place(root: tmp), value: .unit, isNilInit: false, span: node.span))
            derive(tmp, from: [v], span: node.span)
            return LoweredValue(operand: .local(tmp), type: ty, localID: tmp, isNilLiteral: v.isNilLiteral)

        case .call(let calleeExpr, let args):
            let made = lowerCall(calleeExpr: calleeExpr, args: args, resultType: ty, span: node.span)
            if ty == builder.program.types.neverType { endPath(at: node.span) }
            return made

        case .if(let cond, let thenBlock, let elseBranch):
            if let choice = activeChoice(exprID) {
                // The other branch is inactive, and nothing here follows it (§10).
                let taken: ElseBranch? = choice == 0 ? .block(thenBlock) : elseBranch
                return lowerChosen(taken, resultType: ty, span: node.span)
            }
            return lowerIf(
                condition: cond, thenBlock: thenBlock, elseBranch: elseBranch, resultType: ty, span: node.span,
                isComptime: comptimeBranches.contains(exprID))

        case .match(let isSink, let scrutExpr, let arms):
            if let choice = activeChoice(exprID) {
                switch arms[choice].body {
                case .block(let block): return lowerChosen(.block(block), resultType: ty, span: node.span)
                case .stmt(let stmt):
                    return lowerChosen(.block(Block(statements: [stmt], span: arms[choice].span)), resultType: ty, span: node.span)
                }
            }
            return lowerMatch(isSink: isSink, isInout: ast.arena.inoutMatches.contains(exprID), scrutinee: scrutExpr, arms: arms, resultType: ty, span: node.span)

        case .do(let body, let catches):
            return lowerDo(body: body, catches: catches, resultType: ty, span: node.span)

        case .closure(_, let params, let body):
            return lowerClosure(exprID, params: params, body: body, closureType: ty, span: node.span)

        // Run by the compiler: it reads no local, and nothing leaves it.
        case .comptimeBlock(let block):
            // Run by the compiler, and owned by the rules of §5 all the same.
            let inner = VILFunction(
                name: "\(fn.name).$comptime\(fn.nestedClosures.count)", symbol: nil, fileID: fileID, moduleID: moduleID,
                returnType: ty, throwsType: nil, span: node.span)
            let ctx = FnLowerCtx(
                builder: builder, fn: inner, ast: ast, fileID: fileID, moduleID: moduleID,
                typeParamBounds: typeParamBounds, outerScopes: nil)
            ctx.check(block: block)
            fn.nestedClosures.append(inner)
            return LoweredValue(operand: .constant("comptime"), type: ty)

        // What `comptime if` and `comptime match` choose is ordinary code (§10).
        case .comptimeExpr(let inner):
            var head: ExprID? = inner
            while let current = head {
                head = nil
                switch ast.arena[current].kind {
                case .if(.expr, _, let otherwise):
                    comptimeBranches.insert(current)
                    if case .expr(let chained) = otherwise { head = chained }
                case .match:
                    comptimeBranches.insert(current)
                default:
                    break
                }
            }
            guard comptimeBranches.contains(inner) else { return LoweredValue(operand: .constant("comptime"), type: ty) }
            return lowerExpr(inner, mode: mode)
        }
    }

    /// `a ?? b` takes `a`, and `b` only when `a` is `nil` (§5.6, §9).
    private func lowerCoalesce(_ lhs: ExprID, _ rhs: ExprID, mode: ParamMode, type: TypeID, span: SourceSpan) -> LoweredValue {
        let copies = builder.isImplicitlyCopyable(type, typeParamBounds: typeParamBounds)
        let operandMode: ParamMode = copies ? .read : mode
        func operand(_ expr: ExprID) -> LoweredValue {
            let value = lowerExpr(expr, mode: operandMode)
            if operandMode != .sink { rejectUnconsumedTemporary(value, of: expr, at: ast.arena[expr].span) }
            return value
        }
        let held = pendingLinear
        let left = operand(lhs)
        if operandMode == .sink { hold(left) }
        let other = fn.addBlock(label: "rhs"), merge = fn.addBlock(label: "rhs.done")
        terminate(.condBr(thenBlock: other, elseBlock: merge))
        switchToBlock(other)
        let right = operand(rhs)
        terminate(.br(merge))
        switchToBlock(merge)
        pendingLinear = held
        let dst = makeTemp(type: type, span: span)
        build(dst, from: [left, right], span: span)
        emit(.initPlace(Place(root: dst), value: .unit, isNilInit: false, span: span))
        return LoweredValue(operand: .local(dst), type: type, localID: dst)
    }

    /// A condition, whose temporaries end before what it chooses (§5.5).
    private func lowerCondition(_ expr: ExprID) {
        let mark = pendingTemps.count
        _ = lowerExpr(expr, mode: .read)
        endTemporaries(from: mark, span: ast.arena[expr].span)
        pendingTemps.removeSubrange(mark...)
    }

    /// After a `try`: an error leaves for the innermost `do`, or for the caller.
    private func endTemporaries(from mark: Int, keeping kept: [LocalID] = [], span: SourceSpan) {
        let ended = pendingTemps.dropFirst(mark).filter { !kept.contains($0) }
        if !ended.isEmpty { emit(.tempEnd(Array(ended), span: span)) }
    }

    private func lowerErrorEdge(from source: LoweredValue, thrown: TypeID?, span: SourceSpan) {
        guard !currentBlockTerminated, !handlerStack.isEmpty || fn.throwsType != nil else { return }
        let errBB = fn.addBlock(label: "try.error")
        let contBB = fn.addBlock(label: "try.ok")
        terminate(.condBr(thenBlock: contBB, elseBlock: errBB))

        switchToBlock(errBB)
        // An error that can hold no view views nothing, whatever the call was lent (§5.4).
        let views = thrown.map { builder.isNonescapingType($0, typeParamBounds: typeParamBounds) } ?? true
        if let handler = handlerStack.last {
            if let thrown {
                errorTypes[handler.error] = thrown
                if views { emit(.loanDerive(dest: handler.error, from: source.loanFrom, span: span)) }
            }
            unwind(downTo: handler.depth, span: span)
            terminate(.br(handler.dispatch))
        } else {
            var error: VILOperand? = nil
            if let type = fn.throwsType, builder.isNonescapingType(type, typeParamBounds: typeParamBounds) {
                let carried = makeTemp(type: type, span: span)
                if views { emit(.loanDerive(dest: carried, from: source.loanFrom, span: span)) }
                error = .local(carried)
            }
            unwind(downTo: 0, keeping: error.map { if case .local(let id) = $0 { return [id] } else { return [] } } ?? [], span: span)
            terminate(.throwErr(error, span: span))
        }

        switchToBlock(contBB)
    }

    private func lowerDo(body: Block, catches: [CatchClause], resultType: TypeID, span: SourceSpan) -> LoweredValue {
        let wantRes = resultType != builder.program.types.unitType
        let dispatchBB = fn.addBlock(label: "catch.dispatch")
        let mergeBB = fn.addBlock(label: "do.merge")
        let dst = wantRes ? makeTemp(type: resultType, span: span) : nil

        // What the errors that arrive here view, whatever their type turns out to be.
        let slot = anchor("$error", depth: scopeDepth, span: span)
        handlerStack.append((dispatchBB, scopeLocals.count, pendingLinear, slot))
        if let value = lowerBlock(body, expectedResult: wantRes) { forward([value]); derive(dst, from: [value], span: span) }
        handlerStack.removeLast()
        if !currentBlockTerminated { terminate(.br(mergeBB)) }

        switchToBlock(dispatchBB)
        let clauseBlocks = catches.count == 1 ? [dispatchBB] : catches.map { _ in fn.addBlock(label: "catch") }
        if catches.count > 1 { terminate(.switchEnum(targets: clauseBlocks)) }
        for (clause, block) in zip(catches, clauseBlocks) {
            switchToBlock(block)
            pushScope()
            if let pat = clause.pattern {
                let errorTy = builder.program.catchTypes[fileID]?[pat] ?? builder.program.types.errorType
                bindPattern(pat, value: LoweredValue(operand: .constant("err"), type: errorTy, carried: [slot]), isMutable: false, isBorrowed: false, borrowSource: nil, span: clause.span)
            }
            // An error that nothing binds is destroyed here.
            if clause.pattern.map({ !bindsWhole($0) }) ?? true, let type = errorTypes[slot] {
                let dropped = makeTemp(type: type, span: clause.span)
                emit(.initPlace(Place(root: dropped), value: .constant("err"), isNilInit: false, span: clause.span))
                emit(.tempEnd([dropped], span: clause.span))
            }
            if let value = lowerBlock(clause.body, expectedResult: wantRes) { forward([value]); derive(dst, from: [value], span: span) }
            if !currentBlockTerminated { popScope(span: clause.span); terminate(.br(mergeBB)) }
            else { scopes.removeLast(); scopeLocals.removeLast() }
        }

        switchToBlock(mergeBB)
        return LoweredValue(operand: dst.map { .local($0) } ?? .unit, type: resultType, localID: dst)
    }

    // MARK: - Place & LValue Lowering

    private func tryBuildPlace(_ exprID: ExprID) -> Place? {
        if let place = staticPlace(exprID) { return place }
        switch ast.arena[exprID].kind {
        case .ident(let name):
            guard let id = lookupLocal(name) else { return nil }
            return Place(root: id)
        case .selfLower:
            guard let id = lookupLocal("self") else { return nil }
            return Place(root: id)
        case .member(let baseExpr, let name):
            if let local = qualifiedCapability(exprID) { return Place(root: local) }
            guard let basePlace = tryBuildPlace(baseExpr) else { return nil }
            let idx = fieldIndex(of: name, on: exprType(baseExpr))
            return basePlace.appending(.field(name: name, index: idx))
        case .forceUnwrap(let inner):
            return tryBuildPlace(inner)
        case .bracketApply(let baseExpr, let args):
            guard let basePlace = tryBuildPlace(baseExpr),
                  let first = args.first, case .arg(let ca) = first.kind else { return nil }
            if let constIdx = extractConstInt(ca.expr) {
                return basePlace.appending(.constIndex(constIdx))
            }
            return basePlace.appending(.dynIndex)
        default:
            return nil
        }
    }

    /// The view an assignment to `target` writes through, the one nearest the root.
    private func viewReached(_ target: ExprID) -> Place? {
        let base: ExprID
        switch ast.arena[target].kind {
        case .member(let inner, _), .bracketApply(let inner, _): base = inner
        default: return nil
        }
        if let nearer = viewReached(base) { return nearer }
        if case .nominal(let sym, _) = builder.program.types[exprType(base)],
           sym == builder.program.symbols.mutSpanSym || sym == builder.program.symbols.spanSym {
            return tryBuildPlace(base)
        }
        return nil
    }

    private func reflectedPlace(_ base: ExprID, _ args: [BracketArg]) -> Place? {
        guard args.count == 1, case .arg(let index) = args[0].kind,
              case .nominal(let sym, _) = builder.program.types[exprType(index.expr)], sym == builder.program.symbols.fieldSym
        else { return nil }
        return tryBuildPlace(base)?.appending(.field(name: "$reflected", index: -1))
    }

    /// The place a write goes to. There always is one, so that no write is left
    /// unchecked: a root that is a temporary (`a.mutSpan()[0] = v`) is a local.
    private func lowerLValuePlace(_ exprID: ExprID) -> Place {
        if let place = staticPlace(exprID) { return place }
        switch ast.arena[exprID].kind {
        case .ident, .selfLower:
            if let place = tryBuildPlace(exprID) { return place }
        case .member(let baseExpr, let name):
            if let local = qualifiedCapability(exprID) { return Place(root: local) }
            let index = fieldIndex(of: name, on: exprType(baseExpr))
            return lowerLValuePlace(baseExpr).appending(.field(name: name, index: index))
        case .forceUnwrap(let inner):
            return lowerLValuePlace(inner)
        case .bracketApply(let baseExpr, let args):
            if case .arg(let first)? = args.first?.kind {
                let base = lowerLValuePlace(baseExpr)
                for a in args { if case .arg(let ca) = a.kind { _ = lowerExpr(ca.expr, mode: .read) } }
                emitBoundsCheck(baseExpr, args, span: ast.arena[exprID].span)
                return base.appending(extractConstInt(first.expr).map { .constIndex($0) } ?? .dynIndex)
            }
        default:
            break
        }
        let value = lowerExpr(exprID, mode: .read)
        if let place = value.place { return place }
        return lowerToLocal(value, span: ast.arena[exprID].span)
    }

    /// A temporary that is written to is a local, which views what the value did.
    private func lowerToLocal(_ value: LoweredValue, span: SourceSpan) -> Place {
        let local = makeTemp(type: value.type, span: span)
        emit(.initPlace(Place(root: local), value: value.operand, isNilInit: false, span: span))
        derive(local, from: [value], span: span)
        return Place(root: local)
    }

    /// §6.3: a field that may be misaligned is read as a copy, so using one that
    /// does not copy implicitly takes `copy`.
    private func requireCopyOutOfPacked(_ expr: ExprID, type: TypeID, at span: SourceSpan) {
        guard !counted.contains(expr), !builder.isImplicitlyCopyable(type, typeParamBounds: typeParamBounds) else { return }
        var current = expr
        while true {
            switch ast.arena[current].kind {
            case .member(let base, let name):
                if case .nominal(let id, _) = builder.program.types[exprType(base)],
                   case .struct(let owner) = builder.program.symbols[id], owner.isPacked,
                   let field = owner.fields.first(where: { $0.name == name }),
                   field.bits != nil || (builder.program.rules.layout(of: field.type)?.align ?? .max) > owner.packLimit {
                    builder.diagnostics.error(.typeMismatch, "`\(name)` of a packed struct is read as a copy, and this one does not copy implicitly: write `copy` (§6.3)", at: span)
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

    private func lowerPlaceUse(_ place: Place, type: TypeID, mode: ParamMode, span: SourceSpan) -> LoweredValue {
        let rootInfo = fn.locals[place.root.rawValue]
        let isImplicitCopy = builder.isImplicitlyCopyable(type, typeParamBounds: typeParamBounds)

        switch mode {
        case .read:
            recordOuterCaptureAccess(localID: place.root, mode: .read, isMoved: false, span: span)
            emit(.readPlace(place, span: span))
            return LoweredValue(operand: .place(place), type: type, localID: place.projections.isEmpty ? place.root : nil, place: place)

        case .inout:
            recordOuterCaptureAccess(localID: place.root, mode: .inoutMut, isMoved: false, span: span)
            emit(.readPlace(place, isMut: true, span: span))
            return LoweredValue(operand: .place(place), type: type, localID: place.projections.isEmpty ? place.root : nil, place: place)

        case .sink:
            if !isImplicitCopy && boundCapabilities.contains(place.root) {
                builder.diagnostics.error(.typeMismatch, "the capability `\(rootInfo.name)` cannot be moved: it is borrowed for the block (§8.1)", at: span)
            }
            if isImplicitCopy {
                recordOuterCaptureAccess(localID: place.root, mode: .read, isMoved: false, span: span)
                let dst = makeTemp(type: type, span: span)
                emit(.copyPlace(place, explicit: false, dest: dst, span: span))
                if builder.isNonescapingType(type, typeParamBounds: typeParamBounds) {
                    emit(.loanDerive(dest: dst, from: [place.root], span: span))
                }
                return LoweredValue(operand: .local(dst), type: type, localID: dst, place: place)
            } else {
                recordOuterCaptureAccess(localID: place.root, mode: .inoutMut, isMoved: true, span: span)
                let dst = makeTemp(type: type, span: span)
                emit(.movePlace(place, dest: dst, span: span))
                if builder.isNonescapingType(type, typeParamBounds: typeParamBounds) {
                    emit(.loanDerive(dest: dst, from: [place.root], span: span))
                }
                _ = rootInfo
                return LoweredValue(operand: .local(dst), type: type, localID: dst, place: place)
            }
        }
    }

    // MARK: - Call Lowering (§5.4, §5.6)

    /// What a call with no declaration of its own is called in a message.
    private func writtenName(of callee: ExprID) -> String {
        switch ast.arena[callee].kind {
        case .ident(let name): return name
        case .selfLower: return "self"
        case .member(let base, let name):
            let owner = writtenName(of: base)
            return owner.isEmpty ? name : "\(owner).\(name)"
        case .bracketApply(let base, _): return writtenName(of: base)
        default: return ""
        }
    }

    /// What a value of `type` is called as: its own signature, or the function type
    /// that bounds it (§7.2).
    private func signature(of type: TypeID) -> TypeID {
        if let info = builder.program.types.closureInfo(type) { return info.signature }
        let bounds: [TypeID]
        switch builder.program.types[type] {
        case .typeParam(let param): bounds = typeParamBounds[param] ?? []
        case .someBound(let written, _): bounds = written
        default: return type
        }
        return bounds.first { if case .function = builder.program.types[$0] { return true } else { return false } } ?? type
    }

    /// The receiver and name of `a.f` or `a?.f`, and whether it was the second.
    private func memberAccess(_ expr: ExprID) -> (base: ExprID, name: String, isChained: Bool)? {
        switch ast.arena[expr].kind {
        case .member(let base, let name): return (base, name, false)
        case .optionalMember(let base, let name): return (base, name, true)
        default: return nil
        }
    }

    /// Whether `expr` is `Type.of(Self).fields`.
    private func isFieldsOfSelf(_ expr: ExprID) -> Bool {
        guard case .member(let typeOf, "fields") = ast.arena[expr].kind, case .typeOf(let type) = ast.arena[typeOf].kind,
              case .named(let path, let args) = ast.arena[type].kind else { return false }
        return path.joined == "Self" && args.isEmpty
    }

    /// Whether this is `Self.make({ f => ... })`.
    private func isMakeOfSelf(_ callee: ExprID, _ args: [CallArg]) -> Bool {
        guard builder.program.calleeFuncSymbols[fileID]?[callee] == nil, args.count == 1,
              case .member(let base, "make") = ast.arena[callee].kind,
              ast.arena[base].kind == .selfUpper || ast.arena[base].kind == .ident("Self"),
              case .closure = ast.arena[args[0].expr].kind else { return false }
        return true
    }

    private func lowerCall(
        calleeExpr: ExprID,
        args: [CallArg],
        resultType: TypeID,
        span: SourceSpan
    ) -> LoweredValue {
        // `Self.make` runs its closure once for each field, in order, and each
        // gives a part of what is made (§10).
        if let adopting = builder.adopting, !isWalking, isMakeOfSelf(calleeExpr, args) {
            let outerTables = fileID, held = pendingLinear
            isWalking = true
            let values = adopting.copies.map { copy in
                fileID = copy
                let part = lowerCall(calleeExpr: calleeExpr, args: args, resultType: resultType, span: span)
                hold(part)
                return part
            }
            (fileID, isWalking, pendingLinear) = (outerTables, false, held)
            let whole = makeTemp(type: resultType, span: span)
            build(whole, from: values, span: span)
            emit(.initPlace(Place(root: whole), value: .unit, isNilInit: false, span: span))
            return LoweredValue(operand: .local(whole), type: resultType, localID: whole)
        }
        // 1. Check built-in method calls on a receiver: `.span()`, `.mutSpan()`, `.split(at:)`, `.chunks(n)`, `.take()`, `.put(v)`, `.replace(v)`, `.to[T]()`, `.toWrapping[T]()`, `.str()`, `Span.raw`, `MutSpan.raw`, `panic(...)`
        if case .ident("panic") = ast.arena[calleeExpr].kind {
            for a in args { _ = lowerExpr(a.expr, mode: .read) }
            emit(.panicCall(span: span))
            terminate(.panic(span: span))
            return LoweredValue(operand: .unit, type: builder.program.types.neverType)
        }

        // What follows goes by the name written, and is the built-in's alone: a
        // function somebody declared with that name is called like any other.
        var callsDeclared = false
        if let symbol = builder.program.calleeFuncSymbols[fileID]?[calleeExpr],
           case .func(let declared) = builder.program.symbols[symbol] {
            callsDeclared = !declared.isBuiltin
        }

        // `.to[T]()` / `.toWrapping[T]()`
        if !callsDeclared, case .bracketApply(let innerCallee, _) = ast.arena[calleeExpr].kind,
           let (recvExpr, mName, isChained) = memberAccess(innerCallee),
           ["to", "toWrapping", "toChecked", "toSaturating"].contains(mName)
        {
            _ = lowerExpr(recvExpr, mode: .read)
            // Through `?.` the conversion is of what the two Optionals hold.
            var from = exprType(recvExpr), target = resultType
            if isChained, case .optional(let held) = builder.program.types[from],
               case .optional(let made) = builder.program.types[target] { (from, target) = (held, made) }
            if mName == "to" && !trapRules.isLossless(from: from, to: target) { emit(.checkedCast(span: span)) }
            return LoweredValue(operand: .constant(mName), type: resultType)
        }

        if !callsDeclared, case .member(let recvExpr, let mName) = ast.arena[calleeExpr].kind {
            let recvTy = exprType(recvExpr)

            // The bytes of a `Str` are what it views, not the place that holds it,
            // which may be a parameter passed by value (§5.4, §13).
            if mName == "bytes" && recvTy == builder.program.types.strType {
                let recvVal = lowerExpr(recvExpr, mode: .read)
                let dst = makeTemp(type: resultType, span: span)
                derive(dst, from: [recvVal], span: span)
                return LoweredValue(operand: .local(dst), type: resultType, localID: dst)
            }

            // `a.span()` / `a.mutSpan()`
            if mName == "span" || mName == "mutSpan" {
                let isMut = (mName == "mutSpan")
                let recvVal = lowerExpr(recvExpr, mode: isMut ? .inout : .read)
                let dst = makeTemp(type: resultType, span: span)
                // A constant is viewed where it is in the program, so the view holds nothing.
                if !isMut && builder.program.isConstantData(recvExpr, in: fileID) {}
                else if let p = recvVal.place { emit(.loanBorrow(dest: dst, place: p, mode: isMut ? .inoutMut : .read, span: span)) }
                else if let held = recvVal.loanFrom.first { emit(.loanBorrow(dest: dst, place: Place(root: held), mode: isMut ? .inoutMut : .read, span: span)) }
                else { emit(.loanBorrow(dest: dst, place: lowerToLocal(recvVal, span: span), mode: isMut ? .inoutMut : .read, span: span)) }
                return LoweredValue(operand: .local(dst), type: resultType, localID: dst)
            }

            // `StrConst.str()` -> static data view (empty/unbounded)
            if (mName == "str" || mName == "bytes") && recvTy == builder.program.types.strConstType {
                _ = lowerExpr(recvExpr, mode: .read)
                let dst = makeTemp(type: resultType, span: span)
                return LoweredValue(operand: .local(dst), type: resultType, localID: dst)
            }

            // `Span.of(place)` / `MutSpan.of(&place)`: a view of the place, like `.span()`
            if mName == "of", args.count == 1, case .metatype(let inner) = builder.program.types[recvTy],
               case .nominal(let sym, _) = builder.program.types[inner],
               (sym == builder.program.symbols.spanSym || sym == builder.program.symbols.mutSpanSym)
            {
                let isMut = sym == builder.program.symbols.mutSpanSym
                let argVal = lowerExpr(args[0].expr, mode: isMut ? .inout : .read)
                let dst = makeTemp(type: resultType, span: span)
                // A constant is viewed where it is in the program, so the view holds nothing.
                if !isMut && builder.program.isConstantData(args[0].expr, in: fileID) {}
                else if let p = argVal.place { emit(.loanBorrow(dest: dst, place: p, mode: isMut ? .inoutMut : .read, span: span)) }
                else if let held = argVal.loanFrom.first { emit(.loanBorrow(dest: dst, place: Place(root: held), mode: isMut ? .inoutMut : .read, span: span)) }
                else { emit(.loanBorrow(dest: dst, place: lowerToLocal(argVal, span: span), mode: isMut ? .inoutMut : .read, span: span)) }
                return LoweredValue(operand: .local(dst), type: resultType, localID: dst)
            }

            // `Span.raw` / `MutSpan.raw` -> tied to enclosing `with` discharge block
            if mName == "raw", case .metatype(let inner) = builder.program.types[recvTy],
               case .nominal(let sym, _) = builder.program.types[inner],
               (sym == builder.program.symbols.spanSym || sym == builder.program.symbols.mutSpanSym)
            {
                for a in args { _ = lowerExpr(a.expr, mode: .read) }
                let dst = makeTemp(type: resultType, span: span)
                let block = anchor("$with", depth: activeWithDepth ?? scopeDepth, span: span)
                emit(.loanBorrow(dest: dst, place: Place(root: block), mode: .read, span: span))
                return LoweredValue(operand: .local(dst), type: resultType, localID: dst)
            }

            // `Span.slice(from:to:)` / `Span.split(at:)`: copies of the view, with
            // its own bound and not the place that holds it (§5.4).
            if (mName == "slice" || mName == "split"),
               case .nominal(let sym, _) = builder.program.types[recvTy], sym == builder.program.symbols.spanSym
            {
                let recvVal = lowerExpr(recvExpr, mode: .read)
                for a in args { _ = lowerExpr(a.expr, mode: .read) }
                if mName == "split" { emit(.splitOrChunks(span: span)) }
                let dst = makeTemp(type: resultType, span: span)
                emit(.initPlace(Place(root: dst), value: .constant(mName), isNilInit: false, span: span))
                derive(dst, from: [recvVal], span: span)
                return LoweredValue(operand: .local(dst), type: resultType, localID: dst)
            }

            // `MutSpan.slice(from:to:)` / `.split(at: i)` / `.chunks(n)` (§5.3 rule 5, §9.1)
            if (mName == "slice" || mName == "split" || mName == "chunks"),
               case .nominal(let sym, _) = builder.program.types[recvTy], sym == builder.program.symbols.mutSpanSym
            {
                let recvVal = lowerExpr(recvExpr, mode: .inout)
                // The receiver's access lasts while the argument is evaluated (§5.6).
                var access: LocalID?
                if let p = recvVal.place {
                    let temp = makeTemp(type: recvTy, span: span)
                    emit(.initPlace(Place(root: temp), value: .constant(mName), isNilInit: false, span: span))
                    emit(.loanBorrow(dest: temp, place: p, mode: .inoutMut, span: span))
                    access = temp
                }
                for a in args { _ = lowerExpr(a.expr, mode: .read) }
                if let access {
                    emit(.loanCall(
                        args: [LoanArg(mode: .inout, value: access, root: recvVal.place?.root, declaredType: recvTy, isView: true, contribution: .none)],
                        dest: nil, resultType: builder.program.types.unitType, span: span))
                    emit(.tempEnd([access], span: span))
                }
                if mName != "slice" { emit(.splitOrChunks(span: span)) }
                let dst = makeTemp(type: resultType, span: span)
                emit(.initPlace(Place(root: dst), value: .constant(mName), isNilInit: false, span: span))
                // The pieces view the array, never a temporary span of it.
                if let p = recvVal.place { emit(.loanBorrow(dest: dst, place: p, mode: .inoutMut, span: span)) }
                else { derive(dst, from: [recvVal], span: span) }
                return LoweredValue(operand: .local(dst), type: resultType, localID: dst)
            }

            // `MutChunks.next()` writes the sequence. The piece takes the sequence's
            // bound and holds no loan on it, so pieces stay apart (§5.3 rule 5).
            if mName == "next", case .nominal(let sym, _) = builder.program.types[recvTy], sym == builder.program.symbols.mutChunksSym {
                let recvVal = lowerExpr(recvExpr, mode: .inout)
                if let p = recvVal.place {
                    let access = makeTemp(type: recvTy, span: span)
                    emit(.initPlace(Place(root: access), value: .constant("next"), isNilInit: false, span: span))
                    emit(.loanBorrow(dest: access, place: p, mode: .inoutMut, span: span))
                }
                let dst = makeTemp(type: resultType, span: span)
                emit(.initPlace(Place(root: dst), value: .constant("next"), isNilInit: false, span: span))
                derive(dst, from: [recvVal], span: span)
                return LoweredValue(operand: .local(dst), type: resultType, localID: dst)
            }

            // `RawCell.unwrap()` consumes the cell (§12.4).
            if mName == "unwrap", args.isEmpty, case .nominal(let cell, _) = builder.program.types[recvTy],
               cell == builder.program.symbols.rawCellSym
            {
                let value = lowerExpr(recvExpr, mode: .sink)
                // The result is what was taken from the cell, under another type:
                // nothing is left of the cell to destroy.
                return LoweredValue(operand: value.operand, type: resultType, localID: value.localID)
            }

            // `Optional.take()` / `.put(v)` / `.replace(v)` (§5.5, §5.7)
            if case .optional = builder.program.types[recvTy] {
                if mName == "take" {
                    let place = lowerLValuePlace(recvExpr)
                    let dst = makeTemp(type: resultType, span: span)
                    emit(.optTake(place, dest: dst, span: span))
                    if builder.isNonescapingType(resultType, typeParamBounds: typeParamBounds) {
                        emit(.loanDerive(dest: dst, from: [place.root], span: span))
                    }
                    return LoweredValue(operand: .local(dst), type: resultType, localID: dst)
                }
                if mName == "put", let a0 = args.first {
                    let place = lowerLValuePlace(recvExpr)
                    let val = lowerExpr(a0.expr, mode: .sink)
                    emit(.optPut(place, value: val.operand, span: span))
                    emit(.loanStore(dest: place, value: loanStored(val, into: recvTy), span: span))
                    return LoweredValue(operand: .unit, type: resultType)
                }
                if mName == "replace", let a0 = args.first {
                    let place = lowerLValuePlace(recvExpr)
                    let val = lowerExpr(a0.expr, mode: .sink)
                    let dst = makeTemp(type: resultType, span: span)
                    emit(.optReplace(place, value: val.operand, dest: dst, span: span))
                    if builder.isNonescapingType(resultType, typeParamBounds: typeParamBounds) {
                        emit(.loanDerive(dest: dst, from: [place.root], span: span))
                    }
                    emit(.loanStore(dest: place, value: loanStored(val, into: recvTy), span: span))
                    return LoweredValue(operand: .local(dst), type: resultType, localID: dst)
                }
            }

            // `Atomic` operations (§9.1: dynamic MemoryOrder traps)
            if case .nominal(let sym, _) = builder.program.types[recvTy], sym == builder.program.symbols.atomicSym {
                _ = lowerExpr(recvExpr, mode: .read)
                var isDynOrder = false
                for a in args {
                    _ = lowerExpr(a.expr, mode: .read)
                    let aTy = exprType(a.expr)
                    if case .nominal(let aSym, _) = builder.program.types[aTy], aSym == builder.program.symbols.memoryOrderSym {
                        // A constant ordering is checked at compile time.
                        if builder.program.constantOrderings[fileID]?.contains(a.expr) != true {
                            isDynOrder = true
                        }
                    }
                }
                emit(.atomicOp(isDynamicOrder: isDynOrder, span: span))
                return LoweredValue(operand: .constant("atomic"), type: resultType)
            }
        }

        // 2. Struct / RawCell / Numeric constructor call
        let calleeTy = exprType(calleeExpr)
        var constructs = false
        if case .metatype = builder.program.types[calleeTy] { constructs = true }
        if case .implicitMember = ast.arena[calleeExpr].kind { constructs = true }
        if constructs {
            let held = pendingLinear
            let values = args.map { arg in
                let value = lowerExpr(arg.expr, mode: .sink)
                hold(value)
                return value
            }
            pendingLinear = held
            let tmp = makeTemp(type: resultType, span: span)
            build(tmp, from: values, span: span)
            emit(.initPlace(Place(root: tmp), value: .unit, isNilInit: false, span: span))
            // A field given `nil` is known to hold nothing (§5.7).
            for (arg, value) in zip(args, values) {
                if let label = arg.label {
                    let field = Place(root: tmp).appending(.field(name: label, index: fieldIndex(of: label, on: resultType)))
                    if value.isNilLiteral {
                        emit(.assumeKnownNil(field, span: span))
                    } else {
                        emit(.carryKnownNil(from: value.operand, to: field, span: span))
                    }
                }
            }
            return LoweredValue(operand: .local(tmp), type: resultType, localID: tmp)
        }

        // 3. Regular function / method / indirect closure call
        let calleeSym = builder.program.calleeFuncSymbols[fileID]?[calleeExpr]
        var fSym: FuncSymbol? = nil
        if let s = calleeSym, case .func(let f) = builder.program.symbols[s] {
            fSym = f
        }

        var activeBorrows: [BorrowID] = []
        var callArgs: [VILCallArg] = []

        // §5.6: what this call's arguments borrow is told from what was already.
        nextCall += 1
        let call = nextCall
        let parent = openCalls.last
        openCalls.append(call)
        defer { openCalls.removeLast() }
        emit(.callOpen(call, span: span))

        // `Self.make` in a reflective default: what its closure gives is a part of
        // the result (§10).
        var made: (closure: Written, captures: [LoanCapture])?
        let isMake = isMakeOfSelf(calleeExpr, args)
        if isMake { fn.makeClosures.insert(Written(ast.arena[args[0].expr].span, in: fileID)) }

        let heldBefore = pendingLinear
        // Calling a `linear` function value consumes it (§7.4).
        let consumesCallee = fSym == nil && builder.isLinearType(exprType(calleeExpr), typeParamBounds: typeParamBounds)
        if consumesCallee { hold(lowerExpr(calleeExpr, mode: .sink)) }

        // What the signature says about where the result's views come from (§5.4).
        var bounded: [BoundedEntry] = []
        if fSym != nil, let (declFID, declID) = builder.program.symbolDecls[calleeSym!],
           let declAST = builder.program.asts[declFID],
           case .function(let fnDecl) = declAST.arena[declID].kind
        {
            bounded = builder.parseBoundedAttributes(fnDecl.attributes, ast: declAST)
        }
        func contribution(of name: String) -> Contribution {
            if bounded.isEmpty { return .by }
            guard let entry = bounded.first(where: { $0.paramName == name }) else { return .none }
            return entry.kind == .by ? .by : .through
        }
        var loanArgs: [LoanArg] = []

        // Calling a function value uses it until the call returns.
        let lent = fSym == nil && !consumesCallee && isExclusiveFunctionValue(exprType(calleeExpr))
            ? tryBuildPlace(calleeExpr) : nil

        // Whether the result and the thrown error can hold no view, so that no
        // argument bounds them (§5.4), judged with the types of this call.
        var thrownType: TypeID? = nil
        if case .function(_, _, _, _, _, _, let thrown, _) = builder.program.types[signature(of: calleeTy)] { thrownType = thrown }
        let resultsEscape = !mayHoldView(resultType) && thrownType.map { !mayHoldView($0) } != false

        // Evaluate receiver if method call (`obj.method(...)`)
        let rawCallee: ExprID
        if case .bracketApply(let inner, _) = ast.arena[calleeExpr].kind { rawCallee = inner } else { rawCallee = calleeExpr }
        // After `?.` nothing more happens when the receiver is `nil` (§9).
        var skipped: (block: BlockID, merge: BlockID)? = nil
        var receiver: ExprID? = nil
        var isChained = false
        switch ast.arena[rawCallee].kind {
        case .member(let base, _): receiver = base
        case .optionalMember(let base, _): receiver = base; isChained = true
        default: break
        }
        if !consumesCallee, let recvExpr = receiver {
            let recvTy = exprType(recvExpr)
            switch builder.program.types[recvTy] {
            case .module, .metatype:
                break
            default:
                let recvMode = fSym?.receiverMode ?? .read
                var rv = lowerExpr(recvExpr, mode: recvMode)
                if recvMode != .sink { rejectUnconsumedTemporary(rv, of: recvExpr, at: ast.arena[recvExpr].span) }
                if recvMode != .sink, !isChained { rv = heldTemporary(rv, span: ast.arena[recvExpr].span) }
                var bid: BorrowID? = nil
                if recvMode != .sink, let p = rv.place {
                    let b = freshBorrow()
                    emit(.beginBorrow(b, p, mode: recvMode == .inout ? .inoutMut : .read, span: ast.arena[recvExpr].span))
                    activeBorrows.append(b)
                    bid = b
                }
                if recvMode == .sink { hold(rv) }
                callArgs.append(VILCallArg(mode: recvMode, operand: rv.operand, borrowID: bid, span: ast.arena[recvExpr].span))
                if isChained {
                    let call = fn.addBlock(label: "chain.call")
                    skipped = (fn.addBlock(label: "chain.nil"), fn.addBlock(label: "chain.done"))
                    terminate(.condBr(thenBlock: call, elseBlock: skipped!.block))
                    switchToBlock(call)
                }
                // Calling a function held in a field borrows that field, not all of the receiver.
                if lent == nil {
                    var selfType = recvTy
                    if isChained, case .optional(let wrapped) = builder.program.types[recvTy] { selfType = wrapped }
                    var lentSelf = loanArgument(
                        rv, mode: recvMode, declaredType: selfType, contribution: contribution(of: "self"), span: ast.arena[recvExpr].span,
                        copied: isCopiedOut(rv.type, mode: recvMode, declaredType: selfType, contribution: contribution(of: "self"), resultsEscape: resultsEscape))
                    if isCapabilityWords(rv) { lentSelf.words = .behind }
                    loanArgs.append(lentSelf)
                }

            }
        } else if fSym == nil && !builder.isLinearType(calleeTy, typeParamBounds: typeParamBounds) {
            // Indirect call through a closure/function variable
            _ = lowerExpr(calleeExpr, mode: .read)
        }

        if let lent {
            let borrow = makeTemp(type: exprType(calleeExpr), span: span)
            emit(.loanLend(dest: borrow, place: lent, span: ast.arena[calleeExpr].span))
            loanArgs.append(LoanArg(mode: .read, value: borrow, root: lent.root, declaredType: exprType(calleeExpr), isView: true, contribution: .none))
        }

        // Determine parameter modes & declared types from FuncSymbol or function type
        var paramModes: [ParamMode] = []
        var paramNames: [String] = []
        var declaredParamTypes: [TypeID] = []
        // The signature as declared says what a function value may be a source of (§5.4).
        var signatureBounds = typeParamBounds
        var declaredResults: [TypeID] = []
        if let f = fSym {
            var generics = f.genericParams
            if let owner = f.ownerType {
                switch builder.program.symbols[owner] {
                case .struct(let s): generics += s.genericParams
                case .enum(let e): generics += e.genericParams
                default: break
                }
            }
            for param in generics {
                if case .type(let written) = param.kind { signatureBounds[param.symbol] = written }
            }
            declaredResults = [f.returnType] + (f.throwsType.map { [$0] } ?? [])
            paramModes = f.params.map(\.mode)
            paramNames = f.params.map(\.name)
            declaredParamTypes = f.params.map(\.type)
        } else if case .function(_, _, _, _, let fnParams, _, let thrown, let result) = builder.program.types[signature(of: calleeTy)] {
            declaredResults = [result] + (thrown.map { [$0] } ?? [])
            paramModes = fnParams.map(\.mode)
            paramNames = fnParams.enumerated().map { "arg\($0.offset)" }
            declaredParamTypes = fnParams.map(\.type)
        }

        let holdsFunction = declaredResults.isEmpty || declaredResults.contains {
            builder.program.rules.mayHoldFunctionValue($0, typeParamBounds: signatureBounds)
        }

        // Evaluate arguments left-to-right (§5.6), emitting borrows as each arg is evaluated!
        let slots = fSym.map { argumentSlots(labels: args.map(\.label), params: $0.params) } ?? Array(args.indices)
        for (position, arg) in args.enumerated() {
            let i = slots[position]
            let pMode = i < paramModes.count ? paramModes[i] : .read
            let pName = i < paramNames.count ? paramNames[i] : "arg\(i)"
            let declTy = i < declaredParamTypes.count ? declaredParamTypes[i] : exprType(arg.expr)

            var av = lowerExpr(arg.expr, mode: pMode)
            if pMode != .sink { av = heldTemporary(av, span: arg.span) }
            if pMode == .sink { hold(av) } else { rejectUnconsumedTemporary(av, of: arg.expr, at: arg.span) }
            var bid: BorrowID? = nil
            if pMode != .sink, let p = av.place {
                let b = freshBorrow()
                emit(.beginBorrow(b, p, mode: pMode == .inout ? .inoutMut : .read, span: arg.span))
                activeBorrows.append(b)
                bid = b
            }

            // If this argument is a closure, emit borrows for every outer place it captures! (§5.6, A6)
            if case .closure = ast.arena[arg.expr].kind, builder.program.types.closureInfo(exprType(arg.expr)) == nil,
               let nested = fn.nestedClosures.last {
                // Each place the body names, not the whole variable (§7.4).
                let borrowed = Set(nested.capturedOuterAccesses.map(\.outerName))
                for access in captureLog(nested) where borrowed.contains(access.name) {
                    if let outerLocal = lookupLocal(access.name) {
                        let b = freshBorrow()
                        emit(.beginBorrow(b, Place(root: outerLocal, projections: access.projections), mode: access.mode, span: arg.span))
                        activeBorrows.append(b)
                    }
                }
            }

            callArgs.append(VILCallArg(mode: pMode, operand: av.operand, borrowID: bid, span: arg.span))
            let forgotten = bounded.isEmpty && !holdsFunction
                && builder.program.rules.isFunctionValue(declTy, typeParamBounds: signatureBounds)
            let given = forgotten || isMake ? .none : contribution(of: pName)
            if isMake, let value = av.closureLocal {
                for case .loanClosure(let dest, let captures, let written) in fn.blocks[currentBlock.rawValue].instructions where dest == value {
                    made = (written, captures)
                }
            }
            var lentArg = loanArgument(
                av, mode: pMode, declaredType: declTy, contribution: given, span: arg.span,
                copied: isCopiedOut(av.type, mode: pMode, declaredType: declTy, contribution: given, resultsEscape: resultsEscape))
            if pMode == .inout && isCapabilityWords(av) { lentArg.words = .taken }
            loanArgs.append(lentArg)

        }

        var calleeRow = fSym?.capabilities ?? []
        if fSym == nil, case .function(_, _, _, _, _, let row, _, _) = builder.program.types[signature(of: calleeTy)] { calleeRow = row }
        for entry in calleeRow {
            guard let (name, type) = capabilityValue(entry.cap), let local = lookupLocal(name) else { continue }
            let mode: ParamMode = entry.isInout ? .inout : .read
            let borrowID = freshBorrow()
            emit(.beginBorrow(borrowID, Place(root: local), mode: entry.isInout ? .inoutMut : .read, span: span))
            activeBorrows.append(borrowID)
            callArgs.append(VILCallArg(mode: mode, operand: .local(local), borrowID: borrowID, span: span))
            let value = LoweredValue(operand: .local(local), type: type, localID: local, place: Place(root: local))
            var lent = loanArgument(value, mode: mode, declaredType: type, contribution: contribution(of: name), span: span)
            if isDynBoundType(type) { lent.words = .taken }
            loanArgs.append(lent)
        }

        // Determine @nopanic status
        let calleeIsNoPanic: Bool
        let isIndirect: Bool
        if builder.program.standardCallees[fileID]?.contains(rawCallee) == true,
           case .function(_, let np, _, _, _, _, _, _) = builder.program.types[calleeTy] {
            calleeIsNoPanic = np
            isIndirect = false
        } else if let f = fSym {
            calleeIsNoPanic = f.attributes.contains { $0.name == "nopanic" } || f.isBuiltin
            isIndirect = false
        } else if case .function(_, let np, _, _, _, _, _, _) = builder.program.types[calleeTy] {
            calleeIsNoPanic = np
            isIndirect = true
        } else {
            calleeIsNoPanic = false
            isIndirect = true
        }
        // The operations of a raw pointer are not calls and do not trap (§9.1).
        var isPointerOperation = false
        if fSym == nil, case .member(let recvExpr, _) = ast.arena[rawCallee].kind {
            var recv = exprType(recvExpr)
            if case .metatype(let inner) = builder.program.types[recv] { recv = inner }
            if case .nominal(let sym, _) = builder.program.types[recv] {
                isPointerOperation = sym == builder.program.symbols.ptrSym || sym == builder.program.symbols.mutPtrSym
            }
        }
        // `p.store(v)` destroys what was there.
        if isPointerOperation, case .member(let recvExpr, "store") = ast.arena[rawCallee].kind,
           case .nominal(_, let targs) = builder.program.types[exprType(recvExpr)], case .type(let element) = targs.first {
            let old = makeTemp(type: element, span: span)
            emit(.initPlace(Place(root: old), value: .constant("old"), isNilInit: false, span: span))
            emit(.tempEnd([old], span: span))
        }

        pendingLinear = heldBefore
        let dst = (resultType == builder.program.types.unitType) ? nil : makeTemp(type: resultType, span: span)
        emit(.call(
            calleeSym: calleeSym,
            calleeName: fSym?.name ?? writtenName(of: rawCallee),
            isNoPanic: calleeIsNoPanic || isPointerOperation,
            isIndirect: isIndirect,
            args: callArgs,
            dest: dst,
            span: span
        ))

        emit(.loanCall(args: loanArgs, dest: dst, resultType: resultType, span: span, call: call, parent: parent))
        if let made, let dst {
            emit(.loanMade(dest: dst, closure: made.closure, captures: made.captures))
        }

        // End all argument borrows after the call returns (§5.6)
        for b in activeBorrows.reversed() {
            emit(.endBorrow(b, span: span))
        }

        if let skipped {
            terminate(.br(skipped.merge))
            switchToBlock(skipped.block)
            if let dst { emit(.initPlace(Place(root: dst), value: .nilConst, isNilInit: true, span: span)) }
            for b in activeBorrows.prefix(1) { emit(.endBorrow(b, span: span)) }
            terminate(.br(skipped.merge))
            switchToBlock(skipped.merge)
        }

        return LoweredValue(operand: dst.map { .local($0) } ?? .unit, type: resultType, localID: dst)
    }

    // MARK: - If / Match / Closure Lowering

    private func lowerIf(
        condition: IfCondition,
        thenBlock: Block,
        elseBranch: ElseBranch?,
        resultType: TypeID,
        span: SourceSpan,
        isComptime: Bool
    ) -> LoweredValue {
        let thenBB = fn.addBlock(label: "if.then")
        let elseBB = fn.addBlock(label: "if.else")
        let mergeBB = fn.addBlock(label: "if.merge")
        let wantRes = resultType != builder.program.types.unitType

        var nilCheckPlace: (Place, isEqNil: Bool)? = nil
        var ifLetInfo: (PatternID, Bool, LoweredValue)? = nil

        switch condition {
        case .expr(let condExpr):
            // A `comptime` condition is not run. Where the generic arguments decide
            // it, either branch may be taken.
            if !isComptime {
                nilCheckPlace = detectNilComparison(condExpr)
                lowerCondition(condExpr)
            }
            terminate(.condBr(thenBlock: thenBB, elseBlock: elseBB))

        case .let(let patID, let isSink, let scrutExpr):
            let scrutVal = lowerExpr(scrutExpr, mode: isSink ? .sink : .read)
            // §5.5 / A17: `if let` over an owned linear non-Optional enum leaves unmatched cases unconsumed!
            if isSink {
                let isOptional: Bool
                if case .optional = builder.program.types[scrutVal.type] { isOptional = true } else { isOptional = false }
                if !isOptional && builder.isLinearType(scrutVal.type, typeParamBounds: typeParamBounds) {
                    builder.diagnostics.error(
                        .linearNotConsumed,
                        "`if let` over owned `linear` value of type `\(builder.program.types.format(scrutVal.type, symbols: builder.program.symbols))` leaves unmatched cases unconsumed; use exhaustive `match sink` (§5.5, §5.6)",
                        at: span
                    )
                }
            }
            ifLetInfo = (patID, isSink, scrutVal)
            terminate(.condBr(thenBlock: thenBB, elseBlock: elseBB))
        }

        let dst = wantRes ? makeTemp(type: resultType, span: span) : nil

        // Then branch
        switchToBlock(thenBB)
        if let (p, isEq) = nilCheckPlace, isEq {
            emit(.assumeKnownNil(p, span: span))
        }
        if let (patID, isSink, scrutVal) = ifLetInfo {
            pushScope()
            let innerTy = unwrapOptionalType(scrutVal.type)
            let innerVal = LoweredValue(operand: .constant("unwrapped"), type: innerTy, carried: scrutVal.loanFrom)
            var holder: LocalID? = nil
            if isInoutBinding(patID), let place = scrutVal.place {
                holder = holdScrutinee(place, type: scrutVal.type, span: span)
            }
            bindPattern(patID, value: innerVal, isMutable: false, isBorrowed: !isSink && (scrutVal.place != nil), borrowSource: scrutVal.place, span: span, holder: holder)
            if let tv = lowerBlock(thenBlock, expectedResult: wantRes) { forward([tv]); derive(dst, from: [tv], span: span) }
            if !currentBlockTerminated { popScope(span: span); terminate(.br(mergeBB)) }
            else { scopes.removeLast(); scopeLocals.removeLast() }
        } else {
            if let tv = lowerBlock(thenBlock, expectedResult: wantRes) { forward([tv]); derive(dst, from: [tv], span: span) }
            let thenTerminated = currentBlockTerminated
            if !thenTerminated { terminate(.br(mergeBB)) }
            // Else branch
            switchToBlock(elseBB)
            if let (p, isEq) = nilCheckPlace, !isEq {
                // `if x != nil { return }` -> after the if, `x` is known nil (§5.7)
                emit(.assumeKnownNil(p, span: span))
            }
            if let elseBranch {
                switch elseBranch {
                case .block(let eb):
                    if let ev = lowerBlock(eb, expectedResult: wantRes) { forward([ev]); derive(dst, from: [ev], span: span) }
                case .expr(let ee):
                    let ev = lowerExpr(ee, mode: wantRes ? .sink : .read)
                    forward([ev]); derive(dst, from: [ev], span: span)
                }
            }
            if !currentBlockTerminated { terminate(.br(mergeBB)) }
            switchToBlock(mergeBB)
            return LoweredValue(operand: dst.map { .local($0) } ?? .unit, type: resultType, localID: dst)
        }

        // Else branch for `if let`
        switchToBlock(elseBB)
        if let (_, isSink, scrutVal) = ifLetInfo, isSink, let p = scrutVal.place {
            emit(.assumeKnownNil(p, span: span))
        }
        if let elseBranch {
            switch elseBranch {
            case .block(let eb):
                if let ev = lowerBlock(eb, expectedResult: wantRes) { forward([ev]); derive(dst, from: [ev], span: span) }
            case .expr(let ee):
                let ev = lowerExpr(ee, mode: wantRes ? .sink : .read)
                forward([ev]); derive(dst, from: [ev], span: span)
            }
        }
        if !currentBlockTerminated { terminate(.br(mergeBB)) }
        switchToBlock(mergeBB)
        return LoweredValue(operand: dst.map { .local($0) } ?? .unit, type: resultType, localID: dst)
    }

    private func activeChoice(_ expr: ExprID) -> Int? {
        guard comptimeBranches.contains(expr) else { return nil }
        if let choice = builder.program.lowering.cfgChoices[fileID]?[expr] { return choice }
        // In one field's copy, the branch not taken was not checked for it (§10).
        return fileID == ast.fileID ? nil : builder.program.lowering.fieldChoices[fileID]?[expr]
    }

    /// The active branch of a `comptime if` or `match`, as part of the function.
    private func lowerChosen(_ branch: ElseBranch?, resultType: TypeID, span: SourceSpan) -> LoweredValue {
        let wantRes = resultType != builder.program.types.unitType
        let dst = wantRes ? makeTemp(type: resultType, span: span) : nil
        switch branch {
        case .block(let block):
            if let value = lowerBlock(block, expectedResult: wantRes) { forward([value]); derive(dst, from: [value], span: span) }
        case .expr(let chained):
            let value = lowerExpr(chained, mode: wantRes ? .sink : .read)
            forward([value]); derive(dst, from: [value], span: span)
        case nil:
            break
        }
        return LoweredValue(operand: dst.map { .local($0) } ?? .unit, type: resultType, localID: dst)
    }

    private func detectNilComparison(_ exprID: ExprID) -> (Place, isEqNil: Bool)? {
        guard case .binary(let op, let lhs, let rhs) = ast.arena[exprID].kind,
              (op == .eq || op == .neq) else { return nil }
        if case .nilLiteral = ast.arena[rhs].kind, let p = tryBuildPlace(lhs) {
            return (p, op == .eq)
        }
        if case .nilLiteral = ast.arena[lhs].kind, let p = tryBuildPlace(rhs) {
            return (p, op == .eq)
        }
        return nil
    }

    private func lowerMatch(
        isSink: Bool,
        isInout: Bool,
        scrutinee: ExprID,
        arms: [MatchArm],
        resultType: TypeID,
        span: SourceSpan
    ) -> LoweredValue {
        let scrutVal = lowerExpr(scrutinee, mode: isSink ? .sink : .read)
        let mergeBB = fn.addBlock(label: "match.merge")
        var armBBs: [BlockID] = []
        for (i, _) in arms.enumerated() {
            armBBs.append(fn.addBlock(label: "match.arm\(i)"))
        }
        // §5.6: what the guards of a match over a place do is followed by more
        // tests of it, so it is borrowed until an arm is taken, bindings or not.
        var guarded: LocalID? = nil
        if arms.contains(where: { $0.guardExpr != nil }), let place = scrutVal.place,
           !isSink || builder.isImplicitlyCopyable(scrutVal.type, typeParamBounds: typeParamBounds) {
            let borrow = makeTemp(type: scrutVal.type, span: ast.arena[scrutinee].span)
            emit(.loanBorrow(dest: borrow, place: place, mode: .read, span: ast.arena[scrutinee].span))
            guarded = borrow
            fn.guardedScrutinees.insert(borrow)
        }
        // With guards the arms are tried in turn, so that what a failing guard did
        // reaches the arms below it (§6.2).
        var testBBs: [BlockID] = []
        if arms.contains(where: { $0.guardExpr != nil }) {
            testBBs = arms.indices.map { fn.addBlock(label: "match.test\($0)") }
            terminate(.br(testBBs[0]))
            for (i, arm) in arms.enumerated() {
                switchToBlock(testBBs[i])
                if i == arms.count - 1 || arm.patterns.allSatisfy(isIrrefutable) {
                    terminate(.br(armBBs[i]))
                } else {
                    terminate(.condBr(thenBlock: armBBs[i], elseBlock: testBBs[i + 1]))
                }
            }
        } else {
            terminate(.switchEnum(targets: armBBs))
        }
        let ownsScrutinee = isSink || (scrutVal.place == nil && isTemporary(scrutinee))

        let wantRes = resultType != builder.program.types.unitType
        let dst = wantRes ? makeTemp(type: resultType, span: span) : nil

        for (i, arm) in arms.enumerated() {
            switchToBlock(armBBs[i])
            // §6.2 / A22: If arm has a `where` guard, the guard sees bindings as read-only borrows
            // and CANNOT move them!
            if let guardExpr = arm.guardExpr {
                pushScope()
                if let pat = arm.patterns.first {
                    bindPattern(pat, value: scrutVal, isMutable: false, isBorrowed: true, borrowSource: scrutVal.place, span: arm.span)
                }
                lowerCondition(guardExpr)
                if let guarded { emit(.loanUse(guarded, span: ast.arena[guardExpr].span)) }
                popScope(span: arm.span)
                let body = fn.addBlock(label: "match.body\(i)")
                terminate(.condBr(thenBlock: body, elseBlock: i + 1 < arms.count ? testBBs[i + 1] : mergeBB))
                switchToBlock(body)
            }

            pushScope()
            if let pat = arm.patterns.first {
                var holder: LocalID? = nil
                if isInout, let place = scrutVal.place { holder = holdScrutinee(place, type: scrutVal.type, span: arm.span) }
                bindPattern(pat, value: scrutVal, isMutable: false, isBorrowed: !isSink && scrutVal.place != nil, borrowSource: scrutVal.place, span: arm.span, holder: holder)
            } else if arm.isDefault && ownsScrutinee && builder.isLinearType(scrutVal.type, typeParamBounds: typeParamBounds)
                        && defaultMayDiscard(scrutVal.type, after: Array(arms[..<i])) {
                builder.diagnostics.error(.linearNotConsumed, "`default` cannot discard a `linear` scrutinee (§5.5)", at: arm.span)
            }
            // §5.7: a `case nil:` arm finds its place `nil`, as `if x == nil` does.
            if let place = scrutVal.place, !arm.patterns.isEmpty, arm.patterns.allSatisfy({ ast.arena[$0].kind == .nilLiteral }) {
                emit(.assumeKnownNil(place, span: arm.span))
            }
            switch arm.body {
            case .block(let b):
                if let av = lowerBlock(b, expectedResult: wantRes) { forward([av]); derive(dst, from: [av], span: arm.span) }
            case .stmt(let s):
                if let av = lowerStmt(s, wantResult: wantRes) { forward([av]); derive(dst, from: [av], span: arm.span) }
            }
            if !currentBlockTerminated {
                popScope(span: arm.span)
                terminate(.br(mergeBB))
            } else {
                scopes.removeLast(); scopeLocals.removeLast()
            }
        }

        switchToBlock(mergeBB)
        return LoweredValue(operand: dst.map { .local($0) } ?? .unit, type: resultType, localID: dst)
    }

    private func bindsWhole(_ pattern: PatternID) -> Bool {
        switch ast.arena[pattern].kind {
        case .ident, .letBinding: return true
        case .typedMember(_, _, let sub): return bindsWhole(sub)
        default: return false
        }
    }

    private func isIrrefutable(_ pattern: PatternID) -> Bool {
        switch ast.arena[pattern].kind {
        case .wildcard, .ident, .letBinding: return true
        case .inoutBinding(let inner): return isIrrefutable(inner)
        case .tuple(let elements): return elements.allSatisfy(isIrrefutable)
        default: return false
        }
    }

    /// Whether a `default` below these arms could take a `linear` value with it (§5.5).
    private func defaultMayDiscard(_ type: TypeID, after arms: [MatchArm]) -> Bool {
        var named: Set<String> = []
        for arm in arms where arm.guardExpr == nil {
            for pattern in arm.patterns {
                switch ast.arena[pattern].kind {
                case .optionalSome(let inner) where isIrrefutable(inner): named.insert("some")
                case .enumCase(let name, let parts) where parts.allSatisfy(isIrrefutable): named.insert(name)
                default: break
                }
            }
        }
        switch builder.program.types[type] {
        case .optional:
            return !named.contains("some")
        case .nominal(let sym, let args):
            guard case .enum(let e) = builder.program.symbols[sym], !e.modifiers.contains(.linear) else { return true }
            let subst = builder.program.rules.buildSubstitution(params: e.genericParams, args: args)
            return e.cases.contains { c in
                !named.contains(c.name) && c.payloads.contains {
                    builder.isLinearType(builder.program.rules.substitute($0.type, with: subst), typeParamBounds: typeParamBounds)
                }
            }
        default:
            return true
        }
    }

    private func lowerClosure(_ exprID: ExprID, params: [String], body: Block, closureType: TypeID, span: SourceSpan) -> LoweredValue {
        let isNoPanic: Bool
        let paramTypes: [TypeID]
        let retTy: TypeID
        let throwsTy: TypeID?
        // A closure with a type of its own escapes: it takes its captures by value.
        let info = builder.program.types.closureInfo(closureType)
        var paramModes: [ParamMode] = []
        var isOnce = false
        var ownRow: [CapEntry] = []
        if case .function(_, _, _, _, _, let row, _, _) = builder.program.types[info?.signature ?? closureType] { ownRow = row }
        if case .function(let traits, let np, _, _, let ps, _, let th, let r) = builder.program.types[info?.signature ?? closureType] {
            isOnce = info == nil && traits.contains(.linear)
            isNoPanic = np
            paramTypes = ps.map(\.type)
            paramModes = ps.map(\.mode)
            retTy = r
            throwsTy = th
        } else {
            isNoPanic = false
            paramTypes = []
            retTy = builder.program.types.unitType
            throwsTy = nil
        }

        let closureFn = VILFunction(
            name: "\(fn.name).$closure\(fn.nestedClosures.count)",
            symbol: nil,
            fileID: fileID,
            moduleID: moduleID,
            isClosure: true,
            isNoPanic: isNoPanic,
            returnType: retTy,
            throwsType: throwsTy,
            span: span
        )
        closureFn.without = fn.without + builder.program.types.without(ofType: info?.signature ?? closureType)
            .filter { !fn.without.contains($0) }.sorted()
        closureFn.isNoFloat = fn.isNoFloat

        // Snapshot current lexical scopes for capture resolution
        var outerSnap: [[String: (type: TypeID, isMutable: Bool)]] = []
        for scope in scopes {
            var map: [String: (type: TypeID, isMutable: Bool)] = [:]
            for (k, lid) in scope {
                let info = fn.locals[lid.rawValue]
                map[k] = (info.type, info.isMutable)
            }
            outerSnap.append(map)
        }
        if let parentOuter = outerScopes {
            outerSnap = parentOuter + outerSnap
        }

        let cCtx = FnLowerCtx(
            builder: builder,
            fn: closureFn,
            ast: ast,
            fileID: fileID,
            moduleID: moduleID,
            typeParamBounds: typeParamBounds,
            outerScopes: outerSnap
        )
        cCtx.isWalking = isWalking

        cCtx.pushScope()
        // A `linear` closure owns what it captured, and must consume the `linear` part.
        for cap in info?.captures ?? [] where cCtx.captureLocals[cap.name] == nil {
            guard let outer = lookupLocal(cap.name) else { continue }
            let isMutable = fn.locals[outer.rawValue].isMutable
            let kind: LocalKind = info?.isLinear == true
                ? .local
                : .closureCapture(outerName: cap.name, isMutable: isMutable, outerType: cap.rootType)
            let local = cCtx.declareLocal(name: cap.name, type: cap.rootType, isMutable: isMutable, kind: kind, span: span)
            cCtx.emit(.initPlace(Place(root: local), value: .constant("capture"), isNilInit: false, span: span))
            cCtx.captureLocals[cap.name] = local
            if info?.isLinear == true { closureFn.ownedCaptures[local] = (cap.name, outer) }
        }

        for (i, pName) in params.enumerated() {
            let pTy = i < paramTypes.count ? paramTypes[i] : builder.program.types.errorType
            let mode = i < paramModes.count ? paramModes[i] : .read
            let pl = cCtx.declareLocal(name: pName, type: pTy, isMutable: mode == .inout, kind: .param(mode: mode), span: span)
            cCtx.emit(.initPlace(Place(root: pl), value: .constant("param"), isNilInit: false, span: span))
        }

        cCtx.declareRow(ownRow, span: span)

        let res = cCtx.lowerBlock(body, expectedResult: retTy != builder.program.types.unitType)
        if !cCtx.currentBlockTerminated {
            cCtx.emitAllScopeExits(downTo: 0, span: body.span.closing)
            cCtx.terminate(.returnValue(res?.operand, span: body.span))
        }
        closureFn.computePredecessors()
        fn.nestedClosures.append(closureFn)

        // A `nonescaping linear` closure runs once: what its body moves out of is
        // moved into it, and the rest it borrows (§7.4).
        // Read before the moved captures become locals, which it no longer sees.
        let named = isOnce ? captureLog(closureFn) : []
        let moved = isOnce ? ownMovedCaptures(closureFn) : []
        // The parts of a variable that has parts moved, other than those.
        var lent: [(name: String, projections: [PlaceProjection], mode: BorrowMode)] = []
        if isOnce, var captures = builder.program.lowering.closureCaptures[fileID]?[exprID] {
            func steps(_ path: [PlaceProjection]) -> [CaptureStep]? {
                let steps: [CaptureStep] = path.compactMap {
                    switch $0 {
                    case .field(let name, let index): return .field(name: name, index: index)
                    case .constIndex(let index): return .element(index)
                    case .dynIndex, .deref: return nil
                    }
                }
                return steps.count == path.count ? steps : nil
            }
            for index in captures.indices {
                let name = captures[index].name
                let places = moved.filter { $0.name == name }.map(\.projections)
                captures[index].isMoved = !places.isEmpty
                captures[index].movedParts = []
                captures[index].borrowedParts = []
                guard !places.isEmpty, !places.contains([]) else { continue }
                captures[index].movedParts = places.compactMap(steps)
                for access in named where access.name == name && !places.contains(where: { access.projections.starts(with: $0) }) {
                    // A value that a part was moved out of, used as one after
                    // the part is given back, is not yet borrowed around it.
                    guard !places.contains(where: { $0.starts(with: access.projections) }),
                          let path = steps(access.projections) else {
                        builder.diagnostics.error(
                            .unimplemented,
                            "this compiler does not yet handle a closure that runs once, moves part of `\(name)` and uses the value that holds it: move the part into a local first (§7.4)",
                            at: span)
                        break
                    }
                    captures[index].borrowedParts.append(path)
                    lent.append(access)
                }
            }
            builder.program.lowering.closureCaptures[fileID]?[exprID] = captures
        }
        for local in closureFn.locals where local.kind == .local {
            // Only what `ownMovedCaptures` has just made a local is named by a capture.
            if moved.contains(where: { $0.name == local.name }), cCtx.captureLocals[local.name] == local.id,
               let outer = lookupLocal(local.name) {
                closureFn.ownedCaptures[local.id] = (local.name, outer)
                let paths = moved.filter { $0.name == local.name }.map(\.projections)
                if !paths.contains([]) { closureFn.ownedParts[local.id] = paths }
            }
        }

        closureFn.capturedOuterAccesses.removeAll { access in moved.contains { $0.name == access.outerName } }

        var closureLocal: LocalID? = nil
        if info == nil {
            var captures: [LoanCapture] = []
            for access in captureLog(closureFn, skipping: Set(moved.map(\.name))) + lent {
                guard let outer = lookupLocal(access.name) else { continue }
                captures.append(LoanCapture(place: Place(root: outer, projections: access.projections), mode: access.mode))
            }
            for place in moved {
                guard let outer = lookupLocal(place.name) else { continue }
                emit(.movePlace(Place(root: outer, projections: place.projections), dest: nil, span: span))
            }
            // What it captured is kept in the block that wrote it.
            let frame = anchor("$frame", depth: scopeDepth, span: span)
            captures.append(LoanCapture(place: Place(root: frame), mode: .read))
            let dest = makeTemp(type: closureType, span: span)
            emit(.loanClosure(dest: dest, captures: captures, closure: closureFn.written))
            closureLocal = dest
        }

        // The captures of an escaping closure are copied or moved in where it is written.
        for cap in info?.captures ?? [] {
            guard let outer = lookupLocal(cap.name) else { continue }
            let place = Place(root: outer, projections: cap.path.map { step in
                switch step {
                case .field(let name, let index): return .field(name: name, index: index)
                case .element(let index): return .constIndex(index)
                }
            })
            if builder.isImplicitlyCopyable(cap.type, typeParamBounds: typeParamBounds) {
                emit(.copyPlace(place, explicit: false, dest: nil, span: span))
            } else {
                emit(.movePlace(place, dest: nil, span: span))
            }
        }

        // §5.5: only a closure that runs once may move a linear value in; any other
        // may still borrow one.
        var movedByBody: Set<LocalID> = []
        for block in closureFn.blocks {
            for inst in block.instructions {
                switch inst {
                case .movePlace(let p, _, _), .destructure(let p, _): movedByBody.insert(p.root)
                default: break
                }
            }
        }
        for cap in info?.captures ?? [] where !isOnce && info?.isLinear != true && builder.isLinearType(cap.type, typeParamBounds: typeParamBounds) {
            builder.diagnostics.error(.linearNotConsumed, "closure cannot capture `linear` value `\(cap.name)` (§5.5)", at: span)
        }
        for cap in closureFn.locals where !isOnce && info == nil && movedByBody.contains(cap.id) {
            if case .closureCapture(let oName, _, let oTy) = cap.kind,
               builder.isLinearType(oTy, typeParamBounds: typeParamBounds)
            {
                builder.diagnostics.error(.linearNotConsumed, "closure cannot capture `linear` value `\(oName)` (§5.5)", at: span)
            }
        }

        if info != nil, builder.isNonescapingType(closureType, typeParamBounds: typeParamBounds) {
            let dest = makeTemp(type: closureType, span: span)
            emit(.loanDerive(dest: dest, from: (info?.captures ?? []).compactMap { lookupLocal($0.name) }, span: span))
            closureLocal = dest
        }
        return LoweredValue(operand: .constant(closureFn.name), type: closureType, closureLocal: closureLocal)
    }

    // MARK: - Pattern Binding

    /// The exclusive borrow of the scrutinee that `inout` bindings are taken from.
    private func holdScrutinee(_ place: Place, type: TypeID, span: SourceSpan) -> LocalID {
        let holder = makeTemp(type: type, span: span)
        emit(.loanBorrow(dest: holder, place: place, mode: .inoutMut, span: span))
        return holder
    }

    private func isInoutBinding(_ pattern: PatternID) -> Bool {
        if case .inoutBinding = ast.arena[pattern].kind { return true }
        return false
    }

    private func partSource(of value: LoweredValue) -> Place? {
        if let source = value.nilFrom { return source }
        switch value.operand {
        case .place(let place): return place
        case .local(let local): return Place(root: local)
        default: return nil
        }
    }

    private func bindPattern(
        _ patID: PatternID,
        value: LoweredValue,
        isMutable: Bool,
        isBorrowed: Bool,
        borrowSource: Place?,
        span: SourceSpan,
        holder: LocalID? = nil,
        isInout: Bool = false
    ) {
        let pat = ast.arena[patID]
        switch pat.kind {
        case .inoutBinding(let inner):
            bindPattern(inner, value: value, isMutable: isMutable, isBorrowed: isBorrowed, borrowSource: borrowSource, span: span, holder: holder, isInout: holder != nil)

        case .optionalSome(let inner):
            var wrapped = builder.program.types.errorType
            if case .optional(let w) = builder.program.types[value.type] { wrapped = w }
            let subVal = LoweredValue(operand: .constant("unwrapped"), type: wrapped, carried: value.loanFrom)
            bindPattern(inner, value: subVal, isMutable: isMutable, isBorrowed: isBorrowed, borrowSource: borrowSource, span: pat.span, holder: holder, isInout: isInout)

        case .typedMember(_, _, let sub):
            var value = value
            if let member = builder.program.catchTypes[fileID]?[patID] {
                value = LoweredValue(operand: .constant("member"), type: member, carried: value.loanFrom)
            }
            bindPattern(sub, value: value, isMutable: isMutable, isBorrowed: isBorrowed, borrowSource: borrowSource, span: span, holder: holder, isInout: isInout)

        case .wildcard:
            if !isBorrowed && builder.isLinearType(value.type, typeParamBounds: typeParamBounds) {
                builder.diagnostics.error(.linearNotConsumed, "wildcard `_` cannot discard a `linear` value (§5.5)", at: pat.span)
            }

        case .ident(let name), .letBinding(let name):
            if let holder, let source = borrowSource {
                // Among `inout` bindings, `let x` only reads.
                var writes = isInout
                if case .letBinding = pat.kind { writes = false }
                let lid = declareLocal(name: name, type: value.type, isMutable: writes,
                                       kind: writes ? .inoutPattern(source: source) : .borrowedPattern(source: source), span: pat.span)
                emit(.initPlace(Place(root: lid), value: value.operand, isNilInit: false, span: pat.span))
                emit(.loanDerive(dest: lid, from: [holder], span: pat.span))
                return
            }
            let kind: LocalKind = isBorrowed ? .borrowedPattern(source: borrowSource) : .local
            let lid = declareLocal(name: name, type: value.type, isMutable: isMutable, kind: kind, span: pat.span)
            emit(.initPlace(Place(root: lid), value: value.operand, isNilInit: value.isNilLiteral, span: pat.span))
            if let source = value.nilFrom {
                emit(.carryKnownNil(from: .place(source), to: Place(root: lid), span: pat.span))
            }
            // Propagate element-level known-nil from array literals!
            if let srcLid = value.localID, case .array(_, let count) = builder.program.types[value.type], let n = count.asInt {
                for idx in 0..<n {
                    // Copy array element nil state if the array literal initialized them as nil
                    if hasArrayInitNil(local: srcLid, index: idx) {
                        emit(.assumeKnownNil(Place(root: lid, projections: [.constIndex(idx)]), span: pat.span))
                    }
                }
            }
            // A binding of a part borrows it, and holds it while it is used.
            if isBorrowed, let source = borrowSource, !builder.isNonescapingType(value.type, typeParamBounds: typeParamBounds)
            {
                emit(.loanBorrow(dest: lid, place: source, mode: .read, span: pat.span))
            }
            if builder.isNonescapingType(value.type, typeParamBounds: typeParamBounds) {
                if isBorrowed, let source = borrowSource, fn.locals[lid.rawValue].isNonescaping {
                    // A view is pointed into like anything else, and also views.
                    let part = makeTemp(type: value.type, span: pat.span)
                    emit(.loanBorrow(dest: part, place: source, mode: .read, span: pat.span))
                    emit(.loanDerive(dest: lid, from: [part] + value.loanFrom, span: pat.span))
                } else {
                    derive(lid, from: [value], span: pat.span)
                }
            }

        case .tuple(let subPats):
            let elemTypes: [TypeID]
            if case .tuple(let ts) = builder.program.types[value.type] { elemTypes = ts } else { elemTypes = [] }
            for (i, sub) in subPats.enumerated() {
                let eTy = i < elemTypes.count ? elemTypes[i] : builder.program.types.errorType
                var subVal = LoweredValue(
                    operand: .constant("tuple.\(i)"),
                    type: eTy,
                    carried: value.loanFrom
                )
                subVal.nilFrom = partSource(of: value)?.appending(.field(name: "\(i)", index: i))
                bindPattern(sub, value: subVal, isMutable: isMutable, isBorrowed: isBorrowed, borrowSource: borrowSource, span: pat.span, holder: holder, isInout: isInout)
            }

        case .structPattern(_, let fieldPats, let hasRest):
            // Note: `value` was already moved by `lowerExpr(..., mode: .sink)` when `!isBorrowed`.
            var structFields: [FieldInfo] = []
            var subst: [SymbolID: TypeArg] = [:]
            if case .nominal(let sym, let args) = builder.program.types[value.type],
               case .struct(let s) = builder.program.symbols[sym]
            {
                structFields = s.fields
                subst = builder.program.rules.buildSubstitution(params: s.genericParams, args: args)
            }
            if hasRest && !isBorrowed && builder.isLinearType(value.type, typeParamBounds: typeParamBounds) {
                builder.diagnostics.error(.linearNotConsumed, "`..` cannot omit fields of a `linear` struct (§5.5, §6.2)", at: pat.span)
            }
            for fp in fieldPats {
                let fTy = structFields.first(where: { $0.name == fp.name }).map { builder.program.rules.substitute($0.type, with: subst) } ?? builder.program.types.errorType
                var subVal = LoweredValue(operand: .constant("field.\(fp.name)"), type: fTy, carried: value.loanFrom)
                if let index = structFields.firstIndex(where: { $0.name == fp.name }) {
                    subVal.nilFrom = partSource(of: value)?.appending(.field(name: fp.name, index: index))
                }
                bindPattern(fp.pattern, value: subVal, isMutable: isMutable, isBorrowed: isBorrowed, borrowSource: borrowSource, span: fp.span, holder: holder, isInout: isInout)
            }

        case .enumCase(let caseName, let subPats):
            var payloadTypes: [TypeID] = []
            if case .nominal(let sym, let args) = builder.program.types[value.type],
               case .enum(let e) = builder.program.symbols[sym],
               let c = e.cases.first(where: { $0.name == caseName })
            {
                let subst = builder.program.rules.buildSubstitution(params: e.genericParams, args: args)
                payloadTypes = c.payloads.map { builder.program.rules.substitute($0.type, with: subst) }
            }
            if subPats.isEmpty && !isBorrowed {
                for pTy in payloadTypes where builder.isLinearType(pTy, typeParamBounds: typeParamBounds) {
                    builder.diagnostics.error(.linearNotConsumed, "enum case pattern `.\(caseName)` omits a `linear` payload (§5.5)", at: pat.span)
                }
            }
            for (i, sub) in subPats.enumerated() {
                let pTy = i < payloadTypes.count ? payloadTypes[i] : builder.program.types.errorType
                let subVal = LoweredValue(operand: .constant("payload.\(i)"), type: pTy, carried: value.loanFrom)
                bindPattern(sub, value: subVal, isMutable: isMutable, isBorrowed: isBorrowed, borrowSource: borrowSource, span: pat.span, holder: holder, isInout: isInout)
            }

        default:
            break
        }
    }

    private func hasArrayInitNil(local: LocalID, index: Int) -> Bool {
        for inst in fn.blocks[currentBlock.rawValue].instructions.reversed() {
            if case .arrayInitElement(let p, let isNil, _) = inst,
               p.root == local, p.projections == [.constIndex(index)]
            {
                return isNil
            }
        }
        return false
    }

    // MARK: - Helpers

    /// §9.1: every value of the source fits the target.
    private var trapRules: TrapRules { TrapRules(program: builder.program, file: fileID, ast: ast) }

    /// §9.1: a fixed array indexed by a constant in `0..<N` needs no check.
    private func emitBoundsCheck(_ base: ExprID, _ args: [BracketArg], span: SourceSpan) {
        if !trapRules.indexCannotTrap(of: exprType(base), args) { emit(.boundsCheck(span: span)) }
    }

    private func emitBinaryArithInst(op: BinaryOp, type: TypeID, span: SourceSpan) {
        switch op {
        case .add, .sub, .mul, .div, .rem, .shl, .shr:
            // Lane-wise operators on vectors trap as the scalar ones do (§11).
            var lane = type
            if case .array(let element, _) = builder.program.types[type] { lane = element }
            if builder.program.types.isInteger(lane) {
                emit(.checkedArith(op: op, span: span))
            }
        case .wrapAdd, .wrapSub, .wrapMul:
            emit(.wrappingArith(op: op, span: span))
        default:
            break
        }
    }

    private func emitCheckedAssignOp(_ op: AssignOp, span: SourceSpan) {
        switch op {
        case .addAssign: emit(.checkedArith(op: .add, span: span))
        case .subAssign: emit(.checkedArith(op: .sub, span: span))
        case .mulAssign: emit(.checkedArith(op: .mul, span: span))
        case .divAssign: emit(.checkedArith(op: .div, span: span))
        case .remAssign: emit(.checkedArith(op: .rem, span: span))
        case .shlAssign: emit(.checkedArith(op: .shl, span: span))
        case .shrAssign: emit(.checkedArith(op: .shr, span: span))
        default: break
        }
    }

    private func unwrapOptionalType(_ ty: TypeID) -> TypeID {
        if case .optional(let inner) = builder.program.types[ty] { return inner }
        return ty
    }

    private func elementTypeOfIterable(_ ty: TypeID) -> TypeID {
        switch builder.program.types[ty] {
        case .array(let elem, _): return elem
        case .nominal(let sym, let args) where sym == builder.program.symbols.spanSym || sym == builder.program.symbols.mutSpanSym:
            if case .type(let elem) = args.first { return elem }
            return builder.program.types.errorType
        default:
            return builder.program.types.intType
        }
    }

    private func fieldIndex(of name: String, on ty: TypeID) -> Int {
        if case .nominal(let sym, _) = builder.program.types[ty],
           case .struct(let s) = builder.program.symbols[sym],
           let idx = s.fields.firstIndex(where: { $0.name == name })
        {
            return idx
        }
        return Int(name) ?? 0
    }

    private func extractConstInt(_ exprID: ExprID) -> Int? {
        if case .intLiteral(let s) = ast.arena[exprID].kind {
            return Int(s.replacingOccurrences(of: "_", with: ""))
        }
        return nil
    }
}

extension SourceSpan {
    /// The `}` that ends what this spans, where a value that is still owed
    /// something is reported.
    var closing: SourceSpan { SourceSpan(fileID: fileID, start: max(start, end &- 1), end: end) }
}
