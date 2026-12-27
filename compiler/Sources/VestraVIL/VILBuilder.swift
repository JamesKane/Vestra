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

    public init(program: TypedProgram, diagnostics: DiagnosticEngine) {
        self.program = program
        self.layout = TargetLayout(program: program)
        self.diagnostics = diagnostics
    }

    public func buildAll() -> [VILFunction] {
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
        case .function(let fn):
            if fn.body != nil, let symID = program.declSymbols[fileID]?[declID] {
                out.append(buildFunction(fn, symID: symID, ownerType: nil, fileID: fileID, ast: ast, moduleID: moduleID))
            }
        case .struct(let s):
            let sSym = program.declSymbols[fileID]?[declID]
            let selfTy = sSym.map { nominalSelfType($0) }
            for m in s.members {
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
                if case .decl(let mDeclID) = m,
                   case .function(let fn) = ast.arena[mDeclID].kind,
                   fn.body != nil,
                   let mSymID = program.declSymbols[fileID]?[mDeclID]
                {
                    out.append(buildFunction(fn, symID: mSymID, ownerType: selfTy, fileID: fileID, ast: ast, moduleID: moduleID))
                }
            }
        case .extension(let ext):
            let selfTy = resolveExtSelfType(ext.targetType, fileID: fileID, ast: ast, moduleID: moduleID)
            for m in ext.members {
                if case .decl(let mDeclID) = m,
                   case .function(let fn) = ast.arena[mDeclID].kind,
                   fn.body != nil,
                   let mSymID = program.declSymbols[fileID]?[mDeclID]
                {
                    out.append(buildFunction(fn, symID: mSymID, ownerType: selfTy, fileID: fileID, ast: ast, moduleID: moduleID))
                }
            }
        default:
            break
        }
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

    private func resolveExtSelfType(_ tyExpr: TypeExprID, fileID: FileID, ast: SourceFileAST, moduleID: ModuleID) -> TypeID? {
        guard case .named(let path, _) = ast.arena[tyExpr].kind, path.parts.count == 1 else { return nil }
        let name = path.parts[0]
        if let prim = PrimitiveKind(rawValue: name) {
            return program.types.intern(.primitive(prim))
        }
        if let sym = program.symbols[moduleID].members[name] {
            return nominalSelfType(sym)
        }
        return nil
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
            name: fSym.ownerType.map { "\(program.symbols.name(of: $0)).\(fn.name)" } ?? fn.name,
            symbol: symID,
            fileID: fileID,
            moduleID: moduleID,
            isNoPanic: isNoPanic || isPanicHandler,
            isPanicHandler: isPanicHandler,
            isInterrupt: isInterrupt,
            returnType: fSym.returnType,
            throwsType: fSym.throwsType,
            boundedEntries: bounded,
            span: fn.span
        )

        var typeParamBounds: [SymbolID: [TypeID]] = [:]
        if let owner = fSym.ownerType {
            switch program.symbols[owner] {
            case .struct(let s):
                for gp in s.genericParams { if case .type(let bs) = gp.kind { typeParamBounds[gp.symbol] = bs } }
            case .enum(let e):
                for gp in e.genericParams { if case .type(let bs) = gp.kind { typeParamBounds[gp.symbol] = bs } }
            default: break
            }
        }
        for gp in fSym.genericParams {
            if case .type(let bs) = gp.kind { typeParamBounds[gp.symbol] = bs }
        }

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
                type: p.type,
                isMutable: p.mode == .inout,
                kind: .param(mode: p.mode),
                span: fn.span
            )
            ctx.emit(.initPlace(Place(root: pLocal), value: .constant("param"), isNilInit: false, span: fn.span))
        }

        if let body = fn.body {
            let result = ctx.lowerBlock(body, expectedResult: fSym.returnType != program.types.unitType, resultIsDynBorrow: ctx.isDynBoundType(fSym.returnType))
            if !ctx.currentBlockTerminated {
                ctx.emitAllScopeExits(downTo: 0, span: body.span)
                ctx.terminate(.returnValue(result?.operand, span: body.span))
            }
        }

        vilFn.computePredecessors()
        return vilFn
    }

    // MARK: - Type Property Queries

    public func isLinearType(_ ty: TypeID, typeParamBounds: [SymbolID: [TypeID]]) -> Bool {
        if ty == program.types.errorType { return false }
        return !program.rules.conforms(ty, to: program.symbols.discardableProtoSym, typeParamBounds: typeParamBounds)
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
            if sym == program.symbols.mutSpanSym { return true }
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

    public func isImplicitlyCopyable(_ ty: TypeID) -> Bool {
        switch program.types[ty] {
        case .error, .intLiteral, .floatLiteral, .metatype, .module:
            return true
        case .primitive(.str):
            return true
        case .nominal(let sym, _) where sym == program.symbols.spanSym:
            return true
        default:
            guard program.rules.isTrivial(ty) else { return false }
            let size = layout.layout(of: ty)?.size ?? 0
            return size <= 64
        }
    }

    public func hasDeinitType(_ ty: TypeID, visited: Set<TypeID> = []) -> Bool {
        if visited.contains(ty) { return false }
        var next = visited
        next.insert(ty)
        if case .nominal(let sym, _) = program.types[ty], case .struct(let s) = program.symbols[sym] {
            if s.hasDeinit { return true }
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
    let operand: VILOperand
    let type: TypeID
    let localID: LocalID?
    let place: Place?
    let isNilLiteral: Bool
    let viewSources: [ViewSource]
    let isSplitPiece: Bool
    let splitGroupID: Int?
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
        viewSources: [ViewSource] = [],
        isSplitPiece: Bool = false,
        splitGroupID: Int? = nil,
        carried: [LocalID] = [],
        closureLocal: LocalID? = nil
    ) {
        self.operand = operand
        self.type = type
        self.localID = localID
        self.place = place
        self.isNilLiteral = isNilLiteral
        self.viewSources = viewSources
        self.isSplitPiece = isSplitPiece
        self.splitGroupID = splitGroupID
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
    let fileID: FileID
    let moduleID: ModuleID
    let typeParamBounds: [SymbolID: [TypeID]]
    let outerScopes: [[String: (type: TypeID, isMutable: Bool)]]?

    var currentBlock: BlockID
    var currentBlockTerminated: Bool = false
    var scopes: [[String: LocalID]] = [[:]]
    var scopeLocals: [[LocalID]] = [[]]
    var loopStack: [LoopTargets] = []
    /// The enclosing `do` blocks: where an error goes and which scopes it leaves.
    var handlerStack: [(dispatch: BlockID, depth: Int)] = []
    var nextBorrowID: Int = 0
    var nextLoopID: Int = 0
    var nextSplitGroupID: Int = 0
    var activeWithDepth: Int? = nil

    /// Tracks known view sources for locals during lowering so copies/moves propagate bounds.
    var localViewSources: [LocalID: [ViewSource]] = [:]
    var localSplitGroup: [LocalID: Int] = [:]
    /// Tracks outer names already bound as closure captures in this closure.
    var captureLocals: [String: LocalID] = [:]
    /// Temporaries that end with the statement being lowered.
    var pendingTemps: [LocalID] = []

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
        scopes.append([:])
        scopeLocals.append([])
    }

    func popScope(span: SourceSpan) {
        guard scopes.count > 1 else { return }
        let locals = scopeLocals.removeLast()
        scopes.removeLast()
        if !locals.isEmpty {
            emit(.scopeExit(locals: locals, span: span))
        }
    }

    func emitAllScopeExits(downTo targetDepth: Int, span: SourceSpan) {
        guard targetDepth < scopeLocals.count else { return }
        for d in stride(from: scopeLocals.count - 1, through: targetDepth, by: -1) {
            if !scopeLocals[d].isEmpty {
                emit(.scopeExit(locals: scopeLocals[d], span: span))
            }
        }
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
            isImplicitlyCopyable: builder.isImplicitlyCopyable(type),
            isCopyable: builder.program.rules.isCopyable(type),
            hasDeinit: builder.hasDeinitType(type)
        )
        fn.addLocal(info)
        if kind == .temp { pendingTemps.append(id) }
        if kind != .temp && kind != .dropFlag {
            scopes[scopes.count - 1][name] = id
            scopeLocals[scopeLocals.count - 1].append(id)
        }
        // If this is a nonescaping param, its own bound is `.paramBound(id)`.
        if case .param = kind, info.isNonescaping {
            localViewSources[id] = [.paramBound(id)]
        }
        return id
    }

    func makeTemp(type: TypeID, span: SourceSpan) -> LocalID {
        declareLocal(name: "_tmp\(fn.locals.count)", type: type, isMutable: false, kind: .temp, span: span)
    }

    /// `dest` takes the views of `values`, if its type can hold any.
    func derive(_ dest: LocalID?, from values: [LoweredValue], span: SourceSpan) {
        guard let dest, fn.locals[dest.rawValue].isNonescaping else { return }
        emit(.loanDerive(dest: dest, from: values.flatMap(\.loanFrom), span: span))
    }

    /// One argument of a call. A `read` or `inout` argument is a borrow of its place,
    /// or of the temporary that holds it, from here to the call.
    func loanArgument(
        _ value: LoweredValue, mode: ParamMode, declaredType: TypeID, contribution: Contribution, span: SourceSpan
    ) -> LoanArg {
        var passed = value.loanFrom.first
        let root = value.place?.root ?? value.localID ?? value.closureLocal
        if mode != .sink, let place = value.place ?? (value.localID ?? value.closureLocal).map({ Place(root: $0) }) {
            let borrow = makeTemp(type: value.type, span: span)
            if isExclusiveFunctionValue(value.type) {
                emit(.loanLend(dest: borrow, place: place, span: span))
            } else {
                emit(.loanBorrow(dest: borrow, place: place, mode: mode == .inout ? .inoutMut : .read, span: span))
            }
            passed = borrow
        }
        let exempt = mode == .read && builder.isDeclaredTypeExemptFromViewBound(declaredType)
        return LoanArg(
            mode: mode, value: passed, root: root, declaredType: declaredType,
            isView: builder.isNonescapingType(value.type, typeParamBounds: typeParamBounds),
            contribution: exempt ? .none : contribution)
    }

    /// A `nonescaping` function value may change what it borrows, so using it is exclusive (§7.4).
    func isExclusiveFunctionValue(_ type: TypeID) -> Bool {
        guard case .function(let traits, _, _, _, _, _, _, _) = builder.program.types[type] else { return false }
        return !traits.contains(.pointer) && !traits.contains(.named)
            && builder.isNonescapingType(type, typeParamBounds: typeParamBounds)
    }

    /// What a closure's body does to the places it captured, one access for each.
    private func captureLog(_ body: VILFunction) -> [(name: String, projections: [PlaceProjection], mode: BorrowMode)] {
        var log: [(name: String, projections: [PlaceProjection], mode: BorrowMode)] = []
        func note(_ place: Place, _ mode: BorrowMode) {
            guard case .closureCapture(let name, _, _) = body.locals[place.root.rawValue].kind else { return }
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
                case .readPlace(let p, _), .copyPlace(let p, _, _, _): note(p, .read)
                case .movePlace(let p, _, _), .destructure(let p, _), .optTake(let p, _, _),
                     .assignPlace(let p, _, _, _), .optPut(let p, _, _), .optReplace(let p, _, _, _),
                     .loanStore(let p, _, _), .loanLend(_, let p, _):
                    note(p, .inoutMut)
                case .loanBorrow(_, let p, let mode, _): note(p, mode)
                case .loanClosure(_, let captures, _): for c in captures { note(c.place, c.mode) }
                default: break
                }
            }
        }
        return log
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
                    emit(.initPlace(Place(root: capID), value: .constant("capture"), isNilInit: false, span: fn.span))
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
        builder.program.exprTypes[fileID]?[exprID] ?? builder.program.types.errorType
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
            popScope(span: block.span)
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
        let kept = value?.loanFrom ?? []
        let ended = pendingTemps[mark...].filter { !kept.contains($0) }
        if !ended.isEmpty { emit(.tempEnd(ended, span: ast.arena[stmtID].span)) }
        pendingTemps.removeSubrange(mark...)
        pendingTemps.append(contentsOf: kept.filter { fn.locals[$0.rawValue].kind == .temp })
        return value
    }

    private func lowerStmtBody(_ stmtID: StmtID, wantResult: Bool, resultIsDynBorrow: Bool) -> LoweredValue? {
        let node = ast.arena[stmtID]
        switch node.kind {
        case .binding(let isMut, let patID, _, let valExpr):
            let val = lowerExpr(valExpr, mode: .sink)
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
            let rhsVal = lowerExpr(valueExpr, mode: .sink)
            if op != .assign {
                emitCheckedAssignOp(op, span: node.span)
            }
            if let place = targetPlace {
                let rootInfo = fn.locals[place.root.rawValue]
                recordOuterCaptureAccess(localID: place.root, mode: .inoutMut, isMoved: false, span: node.span)
                let isThroughView = rootInfo.isWritableView || rootInfo.isNonescaping
                if let valLocal = rhsVal.localID, builder.isNonescapingType(rhsVal.type, typeParamBounds: typeParamBounds) {
                    emit(.storeView(destPlace: place, valueLocal: valLocal, isThroughView: isThroughView, span: node.span))
                    localViewSources[place.root] = (localViewSources[place.root] ?? []) + rhsVal.viewSources
                }
                defer { emit(.loanStore(dest: place, value: rhsVal.loanFrom.first, span: node.span)) }
                if isThroughView && !place.projections.isEmpty {
                    // Writing through a MutSpan element (`dst[0] = v`) reads/borrows `dst` inout without overwriting `dst` itself.
                    let b = freshBorrow()
                    emit(.beginBorrow(b, Place(root: place.root), mode: .inoutMut, span: node.span))
                    emit(.endBorrow(b, span: node.span))
                }
                emit(.assignPlace(place, value: rhsVal.operand, isNilAssign: rhsVal.isNilLiteral, span: node.span))
            }
            return nil

        case .expr(let exprID):
            let exprMode: ParamMode = (wantResult && !resultIsDynBorrow) ? .sink : .read
            let val = lowerExpr(exprID, mode: exprMode)
            if !wantResult && val.type != builder.program.types.unitType && val.type != builder.program.types.neverType {
                if builder.isLinearType(val.type, typeParamBounds: typeParamBounds) {
                    let lid = val.localID ?? makeTemp(type: val.type, span: node.span)
                    emit(.discardValue(lid, type: val.type, span: node.span))
                }
            }
            if wantResult && resultIsDynBorrow && !isDynBoundType(val.type) {
                let tmp = makeTemp(type: fn.returnType, span: node.span)
                let srcs = val.place.map { [ViewSource.place($0, mode: .read)] } ?? val.viewSources
                localViewSources[tmp] = srcs
                emit(.mintView(dest: tmp, sources: srcs, isWritable: false, isSplitPiece: false, splitGroupID: nil, span: node.span))
                if let p = val.place { emit(.loanBorrow(dest: tmp, place: p, mode: .read, span: node.span)) }
                else { derive(tmp, from: [val], span: node.span) }
                return LoweredValue(operand: .local(tmp), type: fn.returnType, localID: tmp, viewSources: srcs)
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
            let val = exprID.map { lowerExpr($0, mode: retDyn ? .read : .sink) }
            emitAllScopeExits(downTo: 0, span: node.span)
            terminate(.returnValue(val?.operand, span: node.span))
            return nil

        case .break(let label):
            if let target = findLoopTarget(label: label) {
                if target.isConsuming {
                    builder.diagnostics.error(
                        .linearNotConsumed,
                        "cannot `break` out of a consuming `for ... in sink` loop (§5.5)",
                        at: node.span
                    )
                }
                emitAllScopeExits(downTo: target.scopeDepth, span: node.span)
                terminate(.br(target.exitBlock))
            }
            return nil

        case .continue(let label):
            if let target = findLoopTarget(label: label) {
                emitAllScopeExits(downTo: target.scopeDepth, span: node.span)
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
            for wb in bindings {
                if let valExpr = wb.value {
                    let val = lowerExpr(valExpr, mode: .read)
                    if let p = val.place {
                        let b = freshBorrow()
                        emit(.beginBorrow(b, p, mode: .read, span: wb.span))
                        borrows.append(b)
                    } else if builder.isLinearType(val.type, typeParamBounds: typeParamBounds) {
                        builder.diagnostics.error(.linearNotConsumed, "`with` binding cannot own a `linear` temporary (§8.2)", at: wb.span)
                    }
                }
            }
            let savedWith = activeWithDepth
            activeWithDepth = scopeDepth + 1
            _ = lowerBlock(body, expectedResult: false)
            activeWithDepth = savedWith
            for b in borrows.reversed() {
                emit(.endBorrow(b, span: node.span))
            }
            return nil

        case .asm:
            return nil

        case .defer, .declare:
            // Rejected by the type checker as unimplemented; never lowered.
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
            _ = lowerExpr(condExpr, mode: .read)
            terminate(.condBr(thenBlock: bodyBB, elseBlock: exitBB))
            switchToBlock(bodyBB)
            loopStack.append(LoopTargets(label: label, headerBlock: headerBB, exitBlock: exitBB, scopeDepth: scopeDepth, isConsuming: false))
            _ = lowerBlock(body, expectedResult: false)
            loopStack.removeLast()
            if !currentBlockTerminated { terminate(.br(headerBB)) }

        case .let(let patID, let isSink, let scrutExpr):
            let scrutVal = lowerExpr(scrutExpr, mode: isSink ? .sink : .read)
            terminate(.condBr(thenBlock: bodyBB, elseBlock: exitBB))
            switchToBlock(bodyBB)
            pushScope()
            let innerTy = unwrapOptionalType(scrutVal.type)
            let innerVal = LoweredValue(operand: .constant("unwrapped"), type: innerTy, viewSources: scrutVal.viewSources, carried: scrutVal.loanFrom)
            bindPattern(patID, value: innerVal, isMutable: false, isBorrowed: !isSink && scrutVal.place != nil, borrowSource: scrutVal.place, span: span)
            loopStack.append(LoopTargets(label: label, headerBlock: headerBB, exitBlock: exitBB, scopeDepth: scopeDepth, isConsuming: false))
            _ = lowerBlock(body, expectedResult: false)
            loopStack.removeLast()
            if !currentBlockTerminated {
                popScope(span: span)
                terminate(.br(headerBB))
            } else {
                scopes.removeLast(); scopeLocals.removeLast()
            }
        }

        switchToBlock(exitBB)
    }

    private func lowerFor(label: String?, pattern patID: PatternID, isSink: Bool, iterable iterExpr: ExprID, body: Block, span: SourceSpan) {
        let iterVal = lowerExpr(iterExpr, mode: isSink ? .sink : .read)
        let elemTy = elementTypeOfIterable(iterVal.type)

        if isSink, let p = iterVal.place {
            emit(.consumingLoopBegin(place: p, span: span))
        }

        var sequence: LocalID? = nil
        if !isSink, let p = iterVal.place {
            let held = makeTemp(type: iterVal.type, span: span)
            emit(.loanBorrow(dest: held, place: p, mode: .read, span: ast.arena[iterExpr].span))
            sequence = held
        }

        let headerBB = fn.addBlock(label: "for.cond")
        let bodyBB = fn.addBlock(label: "for.body")
        let exitBB = fn.addBlock(label: "for.exit")

        terminate(.br(headerBB))
        switchToBlock(headerBB)
        let loopID = nextLoopID; nextLoopID += 1
        emit(.loopHead(id: loopID, span: span))
        terminate(.condBr(thenBlock: bodyBB, elseBlock: exitBB))

        switchToBlock(bodyBB)
        if let sequence { emit(.loanUse(sequence, span: span)) }
        pushScope()
        let elemLocal = makeTemp(type: elemTy, span: span)
        let elemVal = LoweredValue(operand: .local(elemLocal), type: elemTy, localID: elemLocal, viewSources: iterVal.viewSources)
        bindPattern(patID, value: elemVal, isMutable: false, isBorrowed: !isSink, borrowSource: iterVal.place, span: span)
        loopStack.append(LoopTargets(label: label, headerBlock: headerBB, exitBlock: exitBB, scopeDepth: scopeDepth, isConsuming: isSink))
        _ = lowerBlock(body, expectedResult: false)
        loopStack.removeLast()
        if !currentBlockTerminated {
            popScope(span: span)
            terminate(.br(headerBB))
        } else {
            scopes.removeLast(); scopeLocals.removeLast()
        }

        switchToBlock(exitBB)
        if isSink {
            emit(.consumingLoopEnd(span: span))
        }
    }

    // MARK: - Expression Lowering

    func lowerExpr(_ exprID: ExprID, mode: ParamMode) -> LoweredValue {
        let node = ast.arena[exprID]
        let ty = exprType(exprID)

        switch node.kind {
        case .unitLiteral:
            return LoweredValue(operand: .unit, type: ty)

        case .statement:
            // Rejected by the type checker as unimplemented; never lowered.
            return LoweredValue(operand: .unit, type: ty)

        case .nilLiteral:
            // §5.4: `nil` has an empty view bound (static/empty, may go anywhere — X5).
            return LoweredValue(operand: .nilConst, type: ty, isNilLiteral: true, viewSources: [.staticData])

        case .boolLiteral(let b):
            return LoweredValue(operand: .constant(b ? "true" : "false"), type: ty)

        case .intLiteral(let s), .floatLiteral(let s), .stringLiteral(let s), .byteStringLiteral(let s), .byteCharLiteral(let s):
            return LoweredValue(operand: .constant(s), type: ty, viewSources: [.staticData])

        case .implicitMember(let name):
            // Fieldless enum case has empty view bound (§5.4)
            return LoweredValue(operand: .constant(".\(name)"), type: ty, viewSources: [.staticData])

        case .ident(let name):
            guard let localID = lookupLocal(name) else {
                return LoweredValue(operand: .constant(name), type: ty, viewSources: [.staticData])
            }
            return lowerPlaceUse(Place(root: localID), type: ty, mode: mode, span: node.span)

        case .selfLower:
            guard let localID = lookupLocal("self") else {
                return LoweredValue(operand: .constant("self"), type: ty)
            }
            return lowerPlaceUse(Place(root: localID), type: ty, mode: mode, span: node.span)

        case .selfUpper, .typeOf, .addr:
            return LoweredValue(operand: .constant("const"), type: ty, viewSources: [.staticData])

        case .member(let baseExpr, let fieldName):
            if let place = tryBuildPlace(exprID) {
                return lowerPlaceUse(place, type: ty, mode: mode, span: node.span)
            }
            let baseVal = lowerExpr(baseExpr, mode: .read)
            return LoweredValue(operand: .constant(".\(fieldName)"), type: ty, viewSources: baseVal.viewSources, carried: baseVal.loanFrom)

        case .optionalMember(let baseExpr, let fieldName):
            let baseVal = lowerExpr(baseExpr, mode: .read)
            return LoweredValue(operand: .constant("?.\(fieldName)"), type: ty, viewSources: baseVal.viewSources, carried: baseVal.loanFrom)

        case .bracketApply(let baseExpr, let args):
            // Check if this is indexing on array/Span/MutSpan
            let baseTy = exprType(baseExpr)
            let isIndexable: Bool
            switch builder.program.types[baseTy] {
            case .array: isIndexable = true
            case .nominal(let sym, _): isIndexable = (sym == builder.program.symbols.spanSym || sym == builder.program.symbols.mutSpanSym)
            default: isIndexable = false
            }
            if isIndexable {
                if let place = tryBuildPlace(exprID) {
                    emit(.boundsCheck(span: node.span))
                    return lowerPlaceUse(place, type: ty, mode: mode, span: node.span)
                }
                let baseVal = lowerExpr(baseExpr, mode: .read)
                for a in args { if case .arg(let ca) = a.kind { _ = lowerExpr(ca.expr, mode: .read) } }
                emit(.boundsCheck(span: node.span))
                return LoweredValue(operand: .constant("elem"), type: ty, viewSources: baseVal.viewSources, carried: baseVal.loanFrom)
            }
            return LoweredValue(operand: .constant("inst"), type: ty)

        case .copy(let innerExpr):
            if let place = tryBuildPlace(innerExpr) {
                let dst = makeTemp(type: ty, span: node.span)
                emit(.copyPlace(place, explicit: true, dest: dst, span: node.span))
                let srcs = viewSourcesOfPlace(place, mode: .read)
                if builder.isNonescapingType(ty, typeParamBounds: typeParamBounds) {
                    localViewSources[dst] = srcs
                    emit(.loanDerive(dest: dst, from: [place.root], span: node.span))
                }
                return LoweredValue(operand: .local(dst), type: ty, localID: dst, viewSources: srcs)
            }
            let inner = lowerExpr(innerExpr, mode: .read)
            if !builder.program.rules.conforms(inner.type, to: builder.program.symbols.copyableProtoSym, typeParamBounds: typeParamBounds) {
                builder.diagnostics.error(.copyOfMoveOnly, "cannot `copy` move-only type `\(builder.program.types.format(inner.type, symbols: builder.program.symbols))` (§5.2)", at: node.span)
            }
            return inner

        case .unary(let op, let operand):
            let v = lowerExpr(operand, mode: .read)
            if op == .negate && builder.program.types.isInteger(ty) {
                emit(.checkedUnaryNeg(span: node.span))
            }
            return LoweredValue(operand: .constant("unop"), type: ty, viewSources: v.viewSources, carried: v.loanFrom)

        case .binary(let op, let lhs, let rhs):
            _ = lowerExpr(lhs, mode: .read)
            _ = lowerExpr(rhs, mode: .read)
            emitBinaryArithInst(op: op, type: exprType(lhs), span: node.span)
            return LoweredValue(operand: .constant("binop"), type: ty)

        case .bitCast(let inner, _):
            _ = lowerExpr(inner, mode: .read)
            return LoweredValue(operand: .constant("bitcast"), type: ty)

        case .forceUnwrap(let inner):
            let v = lowerExpr(inner, mode: mode)
            emit(.forceUnwrap(span: node.span))
            return LoweredValue(operand: .constant("unwrap"), type: ty, viewSources: v.viewSources, carried: v.loanFrom)

        case .try(let kind, let inner):
            let v = lowerExpr(inner, mode: mode)
            if kind == .force {
                emit(.tryForce(span: node.span))
            } else if kind == .propagate {
                if loopStack.contains(where: { $0.isConsuming }) {
                    builder.diagnostics.error(.linearNotConsumed, "cannot use `try` inside a consuming `for ... in sink` loop (§5.5)", at: node.span)
                }
                lowerErrorEdge(span: node.span)
            } else if kind == .optional {
                // `try?` requires error type to be Discardable (§5.5)
            }
            return v

        case .throw(let errExpr):
            if loopStack.contains(where: { $0.isConsuming }) {
                builder.diagnostics.error(.linearNotConsumed, "cannot `throw` inside a consuming `for ... in sink` loop (§5.5)", at: node.span)
            }
            let ev = lowerExpr(errExpr, mode: .sink)
            emitAllScopeExits(downTo: 0, span: node.span)
            terminate(.throwErr(ev.operand, span: node.span))
            return LoweredValue(operand: .unit, type: builder.program.types.neverType)

        case .tuple(let elems):
            var allSources: [ViewSource] = []
            var values: [LoweredValue] = []
            for e in elems {
                let ev = lowerExpr(e, mode: .sink)
                allSources.append(contentsOf: ev.viewSources)
                values.append(ev)
            }
            let tmp = makeTemp(type: ty, span: node.span)
            if builder.isNonescapingType(ty, typeParamBounds: typeParamBounds) {
                let srcs = allSources.isEmpty ? [.scope(scopeDepth)] : allSources
                localViewSources[tmp] = srcs
                emit(.mintView(dest: tmp, sources: srcs, isWritable: builder.isWritableViewType(ty), isSplitPiece: false, splitGroupID: nil, span: node.span))
                derive(tmp, from: values, span: node.span)
                return LoweredValue(operand: .local(tmp), type: ty, localID: tmp, viewSources: srcs)
            }
            return LoweredValue(operand: .local(tmp), type: ty, localID: tmp)

        case .arrayLiteral(let elems):
            var allSources: [ViewSource] = []
            var elemIsNil: [Bool] = []
            var values: [LoweredValue] = []
            for e in elems {
                let ev = lowerExpr(e, mode: .sink)
                values.append(ev)
                allSources.append(contentsOf: ev.viewSources)
                elemIsNil.append(ev.isNilLiteral)
            }
            let tmp = makeTemp(type: ty, span: node.span)
            for (idx, isNil) in elemIsNil.enumerated() {
                emit(.arrayInitElement(Place(root: tmp, projections: [.constIndex(idx)]), isNil: isNil, span: node.span))
            }
            derive(tmp, from: values, span: node.span)
            return LoweredValue(operand: .local(tmp), type: ty, localID: tmp, viewSources: allSources)

        case .arrayRepeat(let valExpr, let countExpr):
            let v = lowerExpr(valExpr, mode: .read)
            _ = lowerExpr(countExpr, mode: .read)
            let tmp = makeTemp(type: ty, span: node.span)
            return LoweredValue(operand: .local(tmp), type: ty, localID: tmp, isNilLiteral: v.isNilLiteral, viewSources: v.viewSources)

        case .call(let calleeExpr, let args):
            return lowerCall(calleeExpr: calleeExpr, args: args, resultType: ty, span: node.span)

        case .if(let cond, let thenBlock, let elseBranch):
            return lowerIf(condition: cond, thenBlock: thenBlock, elseBranch: elseBranch, resultType: ty, span: node.span)

        case .match(let isSink, let scrutExpr, let arms):
            return lowerMatch(isSink: isSink, scrutinee: scrutExpr, arms: arms, resultType: ty, span: node.span)

        case .do(let body, let catches):
            return lowerDo(body: body, catches: catches, resultType: ty, span: node.span)

        case .closure(_, let params, let body):
            return lowerClosure(params: params, body: body, closureType: ty, span: node.span)

        case .comptimeBlock, .comptimeExpr:
            return LoweredValue(operand: .constant("comptime"), type: ty, viewSources: [.staticData])
        }
    }

    /// After a `try`: an error leaves for the innermost `do`, or for the caller.
    private func lowerErrorEdge(span: SourceSpan) {
        guard !currentBlockTerminated, !handlerStack.isEmpty || fn.throwsType != nil else { return }
        let before = currentBlock
        let errBB = fn.addBlock(label: "try.error")
        let contBB = fn.addBlock(label: "try.ok")
        terminate(.condBr(thenBlock: contBB, elseBlock: errBB))

        switchToBlock(errBB)
        if let handler = handlerStack.last {
            emitAllScopeExits(downTo: handler.depth, span: span)
            terminate(.br(handler.dispatch))
        } else {
            emitAllScopeExits(downTo: 0, span: span)
            terminate(.throwErr(nil, span: span))
        }

        switchToBlock(contBB)
        fn.blocks[contBB.rawValue].continues = before
    }

    private func lowerDo(body: Block, catches: [CatchClause], resultType: TypeID, span: SourceSpan) -> LoweredValue {
        let wantRes = resultType != builder.program.types.unitType
        let dispatchBB = fn.addBlock(label: "catch.dispatch")
        let mergeBB = fn.addBlock(label: "do.merge")
        var sources: [ViewSource] = []

        handlerStack.append((dispatchBB, scopeLocals.count))
        if let value = lowerBlock(body, expectedResult: wantRes) { sources.append(contentsOf: value.viewSources) }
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
                bindPattern(pat, value: LoweredValue(operand: .constant("err"), type: errorTy), isMutable: false, isBorrowed: false, borrowSource: nil, span: clause.span)
            }
            if let value = lowerBlock(clause.body, expectedResult: wantRes) { sources.append(contentsOf: value.viewSources) }
            if !currentBlockTerminated { popScope(span: clause.span); terminate(.br(mergeBB)) }
            else { scopes.removeLast(); scopeLocals.removeLast() }
        }

        switchToBlock(mergeBB)
        let dst = wantRes ? makeTemp(type: resultType, span: span) : nil
        if let dst, builder.isNonescapingType(resultType, typeParamBounds: typeParamBounds) {
            localViewSources[dst] = sources
            emit(.mintView(dest: dst, sources: sources, isWritable: builder.isWritableViewType(resultType), isSplitPiece: false, splitGroupID: nil, span: span))
        }
        return LoweredValue(operand: dst.map { .local($0) } ?? .unit, type: resultType, localID: dst, viewSources: sources)
    }

    // MARK: - Place & LValue Lowering

    private func tryBuildPlace(_ exprID: ExprID) -> Place? {
        switch ast.arena[exprID].kind {
        case .ident(let name):
            guard let id = lookupLocal(name) else { return nil }
            return Place(root: id)
        case .selfLower:
            guard let id = lookupLocal("self") else { return nil }
            return Place(root: id)
        case .member(let baseExpr, let name):
            guard let basePlace = tryBuildPlace(baseExpr) else { return nil }
            let idx = fieldIndex(of: name, on: exprType(baseExpr))
            return basePlace.appending(.field(name: name, index: idx))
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

    private func lowerLValuePlace(_ exprID: ExprID) -> Place? {
        if case .bracketApply(let baseExpr, let args) = ast.arena[exprID].kind {
            for a in args { if case .arg(let ca) = a.kind { _ = lowerExpr(ca.expr, mode: .read) } }
            emit(.boundsCheck(span: ast.arena[exprID].span))
            _ = baseExpr
        }
        return tryBuildPlace(exprID)
    }

    private func lowerPlaceUse(_ place: Place, type: TypeID, mode: ParamMode, span: SourceSpan) -> LoweredValue {
        let rootInfo = fn.locals[place.root.rawValue]
        let isImplicitCopy = builder.isImplicitlyCopyable(type)

        switch mode {
        case .read:
            recordOuterCaptureAccess(localID: place.root, mode: .read, isMoved: false, span: span)
            emit(.readPlace(place, span: span))
            let srcs = viewSourcesOfPlace(place, mode: .read)
            return LoweredValue(operand: .place(place), type: type, localID: place.projections.isEmpty ? place.root : nil, place: place, viewSources: srcs)

        case .inout:
            recordOuterCaptureAccess(localID: place.root, mode: .inoutMut, isMoved: false, span: span)
            emit(.readPlace(place, span: span))
            let srcs = viewSourcesOfPlace(place, mode: .inoutMut)
            return LoweredValue(operand: .place(place), type: type, localID: place.projections.isEmpty ? place.root : nil, place: place, viewSources: srcs)

        case .sink:
            if isImplicitCopy {
                recordOuterCaptureAccess(localID: place.root, mode: .read, isMoved: false, span: span)
                let dst = makeTemp(type: type, span: span)
                emit(.copyPlace(place, explicit: false, dest: dst, span: span))
                let srcs = viewSourcesOfPlace(place, mode: .read)
                if builder.isNonescapingType(type, typeParamBounds: typeParamBounds) {
                    localViewSources[dst] = srcs
                    emit(.mintView(dest: dst, sources: srcs, isWritable: builder.isWritableViewType(type), isSplitPiece: false, splitGroupID: nil, span: span))
                    emit(.loanDerive(dest: dst, from: [place.root], span: span))
                }
                return LoweredValue(operand: .local(dst), type: type, localID: dst, place: place, viewSources: srcs)
            } else {
                recordOuterCaptureAccess(localID: place.root, mode: .inoutMut, isMoved: true, span: span)
                let dst = makeTemp(type: type, span: span)
                emit(.movePlace(place, dest: dst, span: span))
                let srcs = viewSourcesOfPlace(place, mode: .read)
                if builder.isNonescapingType(type, typeParamBounds: typeParamBounds) {
                    localViewSources[dst] = srcs
                    let splitG = place.projections.isEmpty ? localSplitGroup[place.root] : nil
                    if let sg = splitG { localSplitGroup[dst] = sg }
                    emit(.mintView(dest: dst, sources: srcs, isWritable: builder.isWritableViewType(type), isSplitPiece: splitG != nil, splitGroupID: splitG, span: span))
                    emit(.loanDerive(dest: dst, from: [place.root], span: span))
                }
                _ = rootInfo
                return LoweredValue(operand: .local(dst), type: type, localID: dst, place: place, viewSources: srcs)
            }
        }
    }

    private func viewSourcesOfPlace(_ place: Place, mode: BorrowMode) -> [ViewSource] {
        let rootInfo = fn.locals[place.root.rawValue]
        // Reading a view field of `self` (e.g., `self.rest` where `rest: Span[UInt8]`):
        // Its sources are `self`'s own bound (`.paramBound(self)`), NOT `self`'s inline storage!
        if !place.projections.isEmpty, rootInfo.isNonescaping {
            if let existing = localViewSources[place.root], !existing.isEmpty {
                return existing
            }
            return [.paramBound(place.root)]
        }
        if place.projections.isEmpty, let existing = localViewSources[place.root], !existing.isEmpty {
            return existing
        }
        return [.place(place, mode: mode)]
    }

    // MARK: - Call Lowering (§5.4, §5.6)

    private func lowerCall(
        calleeExpr: ExprID,
        args: [CallArg],
        resultType: TypeID,
        span: SourceSpan
    ) -> LoweredValue {
        // 1. Check built-in method calls on a receiver: `.span()`, `.mutSpan()`, `.split(at:)`, `.chunks(n)`, `.take()`, `.put(v)`, `.replace(v)`, `.to[T]()`, `.toWrapping[T]()`, `.str()`, `Span.raw`, `MutSpan.raw`, `panic(...)`
        if case .ident("panic") = ast.arena[calleeExpr].kind {
            for a in args { _ = lowerExpr(a.expr, mode: .read) }
            emit(.panicCall(span: span))
            terminate(.panic(span: span))
            return LoweredValue(operand: .unit, type: builder.program.types.neverType)
        }

        // `.to[T]()` / `.toWrapping[T]()`
        if case .bracketApply(let innerCallee, _) = ast.arena[calleeExpr].kind,
           case .member(let recvExpr, let mName) = ast.arena[innerCallee].kind,
           (mName == "to" || mName == "toWrapping")
        {
            _ = lowerExpr(recvExpr, mode: .read)
            if mName == "to" { emit(.checkedCast(span: span)) }
            return LoweredValue(operand: .constant(mName), type: resultType)
        }

        if case .member(let recvExpr, let mName) = ast.arena[calleeExpr].kind {
            let recvTy = exprType(recvExpr)

            // `a.span()` / `a.mutSpan()`
            if mName == "span" || mName == "mutSpan" {
                let isMut = (mName == "mutSpan")
                let recvVal = lowerExpr(recvExpr, mode: isMut ? .inout : .read)
                let dst = makeTemp(type: resultType, span: span)
                var srcs: [ViewSource] = []
                if let p = recvVal.place {
                    srcs.append(.place(p, mode: isMut ? .inoutMut : .read))
                } else {
                    srcs.append(.scope(scopeDepth))
                }
                localViewSources[dst] = srcs
                emit(.mintView(dest: dst, sources: srcs, isWritable: isMut, isSplitPiece: false, splitGroupID: nil, span: span))
                if let p = recvVal.place { emit(.loanBorrow(dest: dst, place: p, mode: isMut ? .inoutMut : .read, span: span)) }
                else { derive(dst, from: [recvVal], span: span) }
                return LoweredValue(operand: .local(dst), type: resultType, localID: dst, viewSources: srcs)
            }

            // `StrConst.str()` -> static data view (empty/unbounded)
            if mName == "str" && recvTy == builder.program.types.strConstType {
                _ = lowerExpr(recvExpr, mode: .read)
                let dst = makeTemp(type: resultType, span: span)
                localViewSources[dst] = [.staticData]
                emit(.mintView(dest: dst, sources: [.staticData], isWritable: false, isSplitPiece: false, splitGroupID: nil, span: span))
                return LoweredValue(operand: .local(dst), type: resultType, localID: dst, viewSources: [.staticData])
            }

            // `Span.of(place)` / `MutSpan.of(&place)`: a view of the place, like `.span()`
            if mName == "of", args.count == 1, case .metatype(let inner) = builder.program.types[recvTy],
               case .nominal(let sym, _) = builder.program.types[inner],
               (sym == builder.program.symbols.spanSym || sym == builder.program.symbols.mutSpanSym)
            {
                let isMut = sym == builder.program.symbols.mutSpanSym
                let argVal = lowerExpr(args[0].expr, mode: isMut ? .inout : .read)
                let dst = makeTemp(type: resultType, span: span)
                let srcs: [ViewSource] = argVal.place.map { [.place($0, mode: isMut ? .inoutMut : .read)] } ?? [.scope(scopeDepth)]
                localViewSources[dst] = srcs
                emit(.mintView(dest: dst, sources: srcs, isWritable: isMut, isSplitPiece: false, splitGroupID: nil, span: span))
                if let p = argVal.place { emit(.loanBorrow(dest: dst, place: p, mode: isMut ? .inoutMut : .read, span: span)) }
                else { derive(dst, from: [argVal], span: span) }
                return LoweredValue(operand: .local(dst), type: resultType, localID: dst, viewSources: srcs)
            }

            // `Span.raw` / `MutSpan.raw` -> tied to enclosing `with` discharge block
            if mName == "raw", case .metatype(let inner) = builder.program.types[recvTy],
               case .nominal(let sym, _) = builder.program.types[inner],
               (sym == builder.program.symbols.spanSym || sym == builder.program.symbols.mutSpanSym)
            {
                for a in args { _ = lowerExpr(a.expr, mode: .read) }
                let dst = makeTemp(type: resultType, span: span)
                let srcs: [ViewSource] = [.scope(activeWithDepth ?? scopeDepth)]
                localViewSources[dst] = srcs
                emit(.mintView(dest: dst, sources: srcs, isWritable: sym == builder.program.symbols.mutSpanSym, isSplitPiece: false, splitGroupID: nil, span: span))
                return LoweredValue(operand: .local(dst), type: resultType, localID: dst, viewSources: srcs)
            }

            // `MutSpan.split(at: i)` / `MutSpan.chunks(n)` (§5.3 rule 5, §9.1)
            if (mName == "split" || mName == "chunks"),
               case .nominal(let sym, _) = builder.program.types[recvTy], sym == builder.program.symbols.mutSpanSym
            {
                let recvVal = lowerExpr(recvExpr, mode: .inout)
                for a in args { _ = lowerExpr(a.expr, mode: .read) }
                emit(.splitOrChunks(span: span))
                let dst = makeTemp(type: resultType, span: span)
                var srcs = recvVal.viewSources
                if let p = recvVal.place { srcs.append(.place(p, mode: .inoutMut)) }
                let sg = nextSplitGroupID; nextSplitGroupID += 1
                localViewSources[dst] = srcs
                localSplitGroup[dst] = sg
                emit(.mintView(dest: dst, sources: srcs, isWritable: true, isSplitPiece: true, splitGroupID: sg, span: span))
                // The pieces view the array, never a temporary span of it.
                if let p = recvVal.place { emit(.loanBorrow(dest: dst, place: p, mode: .inoutMut, span: span)) }
                else { derive(dst, from: [recvVal], span: span) }
                return LoweredValue(operand: .local(dst), type: resultType, localID: dst, viewSources: srcs, isSplitPiece: true, splitGroupID: sg)
            }

            // `Optional.take()` / `.put(v)` / `.replace(v)` (§5.5, §5.7)
            if case .optional = builder.program.types[recvTy] {
                if mName == "take" {
                    let place = lowerLValuePlace(recvExpr)
                    let dst = makeTemp(type: resultType, span: span)
                    var srcs: [ViewSource] = []
                    if let p = place {
                        emit(.optTake(p, dest: dst, span: span))
                        srcs = viewSourcesOfPlace(p, mode: .read)
                    }
                    if builder.isNonescapingType(resultType, typeParamBounds: typeParamBounds) {
                        localViewSources[dst] = srcs
                        emit(.mintView(dest: dst, sources: srcs, isWritable: builder.isWritableViewType(resultType), isSplitPiece: false, splitGroupID: nil, span: span))
                        if let p = place { emit(.loanDerive(dest: dst, from: [p.root], span: span)) }
                    }
                    return LoweredValue(operand: .local(dst), type: resultType, localID: dst, viewSources: srcs)
                }
                if mName == "put", let a0 = args.first {
                    let place = lowerLValuePlace(recvExpr)
                    let val = lowerExpr(a0.expr, mode: .sink)
                    if let p = place {
                        emit(.optPut(p, value: val.operand, span: span))
                        emit(.loanStore(dest: p, value: val.loanFrom.first, span: span))
                    }
                    return LoweredValue(operand: .unit, type: resultType)
                }
                if mName == "replace", let a0 = args.first {
                    let place = lowerLValuePlace(recvExpr)
                    let val = lowerExpr(a0.expr, mode: .sink)
                    let dst = makeTemp(type: resultType, span: span)
                    if let p = place {
                        emit(.optReplace(p, value: val.operand, dest: dst, span: span))
                        if builder.isNonescapingType(resultType, typeParamBounds: typeParamBounds) {
                            emit(.loanDerive(dest: dst, from: [p.root], span: span))
                        }
                        emit(.loanStore(dest: p, value: val.loanFrom.first, span: span))
                    }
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
                        if case .implicitMember = ast.arena[a.expr].kind {
                            // Literal ordering is compile-time checked
                        } else {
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
        if case .metatype = builder.program.types[calleeTy] {
            var allSources: [ViewSource] = []
            var values: [LoweredValue] = []
            for a in args {
                let av = lowerExpr(a.expr, mode: .sink)
                allSources.append(contentsOf: av.viewSources)
                values.append(av)
            }
            let tmp = makeTemp(type: resultType, span: span)
            if builder.isNonescapingType(resultType, typeParamBounds: typeParamBounds) {
                let srcs = allSources.isEmpty ? [.scope(scopeDepth)] : allSources
                localViewSources[tmp] = srcs
                emit(.mintView(dest: tmp, sources: srcs, isWritable: builder.isWritableViewType(resultType), isSplitPiece: false, splitGroupID: nil, span: span))
                derive(tmp, from: values, span: span)
                return LoweredValue(operand: .local(tmp), type: resultType, localID: tmp, viewSources: srcs)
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
        var viewSourceByParamName: [String: [ViewSource]] = [:]
        var viewSourceThroughByParamName: [String: [ViewSource]] = [:]
        var defaultViewSources: [ViewSource] = []

        let resultIsNonescaping = builder.isNonescapingType(resultType, typeParamBounds: typeParamBounds)

        // Calling a `linear` function value consumes it (§7.4).
        let consumesCallee = fSym == nil && builder.isLinearType(exprType(calleeExpr), typeParamBounds: typeParamBounds)
        if consumesCallee { _ = lowerExpr(calleeExpr, mode: .sink) }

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

        // Evaluate receiver if method call (`obj.method(...)`)
        let rawCallee: ExprID
        if case .bracketApply(let inner, _) = ast.arena[calleeExpr].kind { rawCallee = inner } else { rawCallee = calleeExpr }
        if !consumesCallee, case .member(let recvExpr, _) = ast.arena[rawCallee].kind {
            let recvTy = exprType(recvExpr)
            switch builder.program.types[recvTy] {
            case .module, .metatype:
                break
            default:
                let recvMode = fSym?.receiverMode ?? .read
                let rv = lowerExpr(recvExpr, mode: recvMode)
                var bid: BorrowID? = nil
                if recvMode != .sink, let p = rv.place {
                    let b = freshBorrow()
                    emit(.beginBorrow(b, p, mode: recvMode == .inout ? .inoutMut : .read, span: ast.arena[recvExpr].span))
                    activeBorrows.append(b)
                    bid = b
                }
                callArgs.append(VILCallArg(mode: recvMode, operand: rv.operand, borrowID: bid, span: ast.arena[recvExpr].span))
                // Calling a function held in a field borrows that field, not all of the receiver.
                if lent == nil {
                    loanArgs.append(loanArgument(rv, mode: recvMode, declaredType: recvTy, contribution: contribution(of: "self"), span: ast.arena[recvExpr].span))
                }

                // Collect view sources from receiver (§5.4)
                let bySrcs = computeCallArgViewSources(argVal: rv, declaredType: recvTy, mode: recvMode, resultMayHoldDyn: resultIsNonescaping)
                let throughSrcs = rv.viewSources
                viewSourceByParamName["self"] = bySrcs
                viewSourceThroughByParamName["self"] = throughSrcs
                defaultViewSources.append(contentsOf: bySrcs)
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
        if let f = fSym {
            paramModes = f.params.map(\.mode)
            paramNames = f.params.map(\.name)
            declaredParamTypes = f.params.map(\.type)
        } else if case .function(_, _, _, _, let fnParams, _, _, _) = builder.program.types[calleeTy] {
            paramModes = fnParams.map(\.mode)
            paramNames = fnParams.enumerated().map { "arg\($0.offset)" }
            declaredParamTypes = fnParams.map(\.type)
        }

        // Evaluate arguments left-to-right (§5.6), emitting borrows as each arg is evaluated!
        for (i, arg) in args.enumerated() {
            let pMode = i < paramModes.count ? paramModes[i] : .read
            let pName = i < paramNames.count ? paramNames[i] : "arg\(i)"
            let declTy = i < declaredParamTypes.count ? declaredParamTypes[i] : exprType(arg.expr)

            let av = lowerExpr(arg.expr, mode: pMode)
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
                for cap in nested.capturedOuterAccesses {
                    if let outerLocal = lookupLocal(cap.outerName) {
                        let b = freshBorrow()
                        emit(.beginBorrow(b, Place(root: outerLocal), mode: cap.mode, span: arg.span))
                        activeBorrows.append(b)
                    }
                }
            }

            callArgs.append(VILCallArg(mode: pMode, operand: av.operand, borrowID: bid, span: arg.span))
            loanArgs.append(loanArgument(av, mode: pMode, declaredType: declTy, contribution: contribution(of: pName), span: arg.span))

            let bySrcs = computeCallArgViewSources(argVal: av, declaredType: declTy, mode: pMode, resultMayHoldDyn: resultIsNonescaping)
            viewSourceByParamName[pName] = bySrcs
            viewSourceThroughByParamName[pName] = av.viewSources
            defaultViewSources.append(contentsOf: bySrcs)
        }

        // Determine @nopanic status
        let calleeIsNoPanic: Bool
        let isIndirect: Bool
        if let f = fSym {
            calleeIsNoPanic = f.attributes.contains { $0.name == "nopanic" } || f.isBuiltin
            isIndirect = false
        } else if case .function(_, let np, _, _, _, _, _, _) = builder.program.types[calleeTy] {
            calleeIsNoPanic = np
            isIndirect = true
        } else {
            calleeIsNoPanic = false
            isIndirect = true
        }

        let dst = (resultType == builder.program.types.unitType) ? nil : makeTemp(type: resultType, span: span)
        emit(.call(
            calleeSym: calleeSym,
            calleeName: fSym?.name ?? "indirect",
            isNoPanic: calleeIsNoPanic,
            isIndirect: isIndirect,
            args: callArgs,
            dest: dst,
            span: span
        ))

        emit(.loanCall(args: loanArgs, dest: dst, resultType: resultType, span: span))

        // End all argument borrows after the call returns (§5.6)
        for b in activeBorrows.reversed() {
            emit(.endBorrow(b, span: span))
        }

        // Compute result view sources (respecting @bounded if present on callee, §5.4)
        var resultSources: [ViewSource] = []
        if resultIsNonescaping {
            if fSym != nil, let (declFID, declID) = builder.program.symbolDecls[calleeSym!],
               let declAST = builder.program.asts[declFID],
               case .function(let fnDecl) = declAST.arena[declID].kind
            {
                let bounded = builder.parseBoundedAttributes(fnDecl.attributes, ast: declAST)
                if !bounded.isEmpty {
                    for entry in bounded {
                        switch entry.kind {
                        case .by:
                            resultSources.append(contentsOf: viewSourceByParamName[entry.paramName] ?? [])
                        case .through:
                            resultSources.append(contentsOf: viewSourceThroughByParamName[entry.paramName] ?? [])
                        }
                    }
                } else {
                    resultSources = defaultViewSources
                }
            } else {
                resultSources = defaultViewSources
            }
            if let dst {
                localViewSources[dst] = resultSources
                emit(.mintView(dest: dst, sources: resultSources, isWritable: builder.isWritableViewType(resultType), isSplitPiece: false, splitGroupID: nil, span: span))
            }
        }

        return LoweredValue(
            operand: dst.map { .local($0) } ?? .unit,
            type: resultType,
            localID: dst,
            viewSources: resultSources
        )
    }

    /// §5.4: Computes the view sources contributed by a single call argument based on its **declared** type and mode.
    private func computeCallArgViewSources(
        argVal: LoweredValue,
        declaredType: TypeID,
        mode: ParamMode,
        resultMayHoldDyn: Bool
    ) -> [ViewSource] {
        switch mode {
        case .sink:
            // §5.4: A nonescaping argument passed sink contributes its own bound. Other sink arguments contribute nothing.
            if builder.isNonescapingType(argVal.type, typeParamBounds: typeParamBounds) {
                return argVal.viewSources
            }
            return []
        case .read:
            // §5.4: Exempt if declared type is Primitive, Ptr/MutPtr, or StrConst.
            if builder.isDeclaredTypeExemptFromViewBound(declaredType) {
                return []
            }
            // Span / Str / dyn P pass on their own bound (not temporary place).
            if isReadOnlyViewType(declaredType) {
                return argVal.viewSources
            }
            // MutSpan passes on its own bound + its place when named.
            if isMutSpanType(declaredType) {
                var s = argVal.viewSources
                if let p = argVal.place { s.append(.place(p, mode: .read)) }
                return s
            }
            var s: [ViewSource] = []
            if let p = argVal.place {
                s.append(.place(p, mode: .read))
            } else {
                s.append(.scope(scopeDepth))
            }
            if builder.isNonescapingType(argVal.type, typeParamBounds: typeParamBounds) {
                s.append(contentsOf: argVal.viewSources)
            }
            _ = resultMayHoldDyn
            return s
        case .inout:
            var s: [ViewSource] = []
            if let p = argVal.place {
                s.append(.place(p, mode: .inoutMut))
            } else {
                s.append(.scope(scopeDepth))
            }
            if builder.isNonescapingType(argVal.type, typeParamBounds: typeParamBounds) {
                s.append(contentsOf: argVal.viewSources)
            }
            return s
        }
    }

    private func isReadOnlyViewType(_ ty: TypeID) -> Bool {
        switch builder.program.types[ty] {
        case .primitive(.str), .dynBound: return true
        case .nominal(let sym, _): return sym == builder.program.symbols.spanSym
        default: return false
        }
    }

    private func isMutSpanType(_ ty: TypeID) -> Bool {
        if case .nominal(let sym, _) = builder.program.types[ty] {
            return sym == builder.program.symbols.mutSpanSym
        }
        return false
    }

    // MARK: - If / Match / Closure Lowering

    private func lowerIf(
        condition: IfCondition,
        thenBlock: Block,
        elseBranch: ElseBranch?,
        resultType: TypeID,
        span: SourceSpan
    ) -> LoweredValue {
        let thenBB = fn.addBlock(label: "if.then")
        let elseBB = fn.addBlock(label: "if.else")
        let mergeBB = fn.addBlock(label: "if.merge")
        let wantRes = resultType != builder.program.types.unitType

        var nilCheckPlace: (Place, isEqNil: Bool)? = nil
        var ifLetInfo: (PatternID, Bool, LoweredValue)? = nil

        switch condition {
        case .expr(let condExpr):
            nilCheckPlace = detectNilComparison(condExpr)
            _ = lowerExpr(condExpr, mode: .read)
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

        var mergedSources: [ViewSource] = []

        // Then branch
        switchToBlock(thenBB)
        if let (p, isEq) = nilCheckPlace, isEq {
            emit(.assumeKnownNil(p, span: span))
        }
        if let (patID, isSink, scrutVal) = ifLetInfo {
            pushScope()
            let innerTy = unwrapOptionalType(scrutVal.type)
            let innerVal = LoweredValue(operand: .constant("unwrapped"), type: innerTy, viewSources: scrutVal.viewSources, carried: scrutVal.loanFrom)
            bindPattern(patID, value: innerVal, isMutable: false, isBorrowed: !isSink && scrutVal.place != nil, borrowSource: scrutVal.place, span: span)
            if let tv = lowerBlock(thenBlock, expectedResult: wantRes) { mergedSources.append(contentsOf: tv.viewSources) }
            if !currentBlockTerminated { popScope(span: span); terminate(.br(mergeBB)) }
            else { scopes.removeLast(); scopeLocals.removeLast() }
        } else {
            if let tv = lowerBlock(thenBlock, expectedResult: wantRes) { mergedSources.append(contentsOf: tv.viewSources) }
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
                    if let ev = lowerBlock(eb, expectedResult: wantRes) { mergedSources.append(contentsOf: ev.viewSources) }
                case .expr(let ee):
                    let ev = lowerExpr(ee, mode: wantRes ? .sink : .read)
                    mergedSources.append(contentsOf: ev.viewSources)
                }
            }
            if !currentBlockTerminated { terminate(.br(mergeBB)) }
            switchToBlock(mergeBB)
            let dst = wantRes ? makeTemp(type: resultType, span: span) : nil
            if let dst, builder.isNonescapingType(resultType, typeParamBounds: typeParamBounds) {
                localViewSources[dst] = mergedSources
                emit(.mintView(dest: dst, sources: mergedSources, isWritable: builder.isWritableViewType(resultType), isSplitPiece: false, splitGroupID: nil, span: span))
            }
            return LoweredValue(operand: dst.map { .local($0) } ?? .unit, type: resultType, localID: dst, viewSources: mergedSources)
        }

        // Else branch for `if let`
        switchToBlock(elseBB)
        if let (_, isSink, scrutVal) = ifLetInfo, isSink, let p = scrutVal.place {
            emit(.assumeKnownNil(p, span: span))
        }
        if let elseBranch {
            switch elseBranch {
            case .block(let eb):
                if let ev = lowerBlock(eb, expectedResult: wantRes) { mergedSources.append(contentsOf: ev.viewSources) }
            case .expr(let ee):
                let ev = lowerExpr(ee, mode: wantRes ? .sink : .read)
                mergedSources.append(contentsOf: ev.viewSources)
            }
        }
        if !currentBlockTerminated { terminate(.br(mergeBB)) }
        switchToBlock(mergeBB)
        let dst = wantRes ? makeTemp(type: resultType, span: span) : nil
        return LoweredValue(operand: dst.map { .local($0) } ?? .unit, type: resultType, localID: dst, viewSources: mergedSources)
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
        terminate(.switchEnum(targets: armBBs))

        let wantRes = resultType != builder.program.types.unitType
        var mergedSources: [ViewSource] = []

        for (i, arm) in arms.enumerated() {
            switchToBlock(armBBs[i])
            // §6.2 / A22: If arm has a `where` guard, the guard sees bindings as read-only borrows
            // and CANNOT move them!
            if let guardExpr = arm.guardExpr {
                pushScope()
                if let pat = arm.patterns.first {
                    bindPattern(pat, value: scrutVal, isMutable: false, isBorrowed: true, borrowSource: scrutVal.place, span: arm.span)
                }
                _ = lowerExpr(guardExpr, mode: .read)
                popScope(span: arm.span)
            }

            pushScope()
            if let pat = arm.patterns.first {
                bindPattern(pat, value: scrutVal, isMutable: false, isBorrowed: !isSink && scrutVal.place != nil, borrowSource: scrutVal.place, span: arm.span)
            } else if arm.isDefault && isSink && builder.isLinearType(scrutVal.type, typeParamBounds: typeParamBounds) {
                builder.diagnostics.error(.linearNotConsumed, "`default` cannot discard a `linear` scrutinee (§5.5)", at: arm.span)
            }
            switch arm.body {
            case .block(let b):
                if let av = lowerBlock(b, expectedResult: wantRes) { mergedSources.append(contentsOf: av.viewSources) }
            case .stmt(let s):
                if let av = lowerStmt(s, wantResult: wantRes) { mergedSources.append(contentsOf: av.viewSources) }
            }
            if !currentBlockTerminated {
                popScope(span: arm.span)
                terminate(.br(mergeBB))
            } else {
                scopes.removeLast(); scopeLocals.removeLast()
            }
        }

        switchToBlock(mergeBB)
        let dst = wantRes ? makeTemp(type: resultType, span: span) : nil
        return LoweredValue(operand: dst.map { .local($0) } ?? .unit, type: resultType, localID: dst, viewSources: mergedSources)
    }

    private func lowerClosure(params: [String], body: Block, closureType: TypeID, span: SourceSpan) -> LoweredValue {
        let isNoPanic: Bool
        let paramTypes: [TypeID]
        let retTy: TypeID
        let throwsTy: TypeID?
        // A closure with a type of its own escapes: it takes its captures by value.
        let info = builder.program.types.closureInfo(closureType)
        var paramModes: [ParamMode] = []
        if case .function(_, let np, _, _, let ps, _, let th, let r) = builder.program.types[info?.signature ?? closureType] {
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

        cCtx.pushScope()
        // A `linear` closure owns what it captured, and must consume the `linear` part.
        for cap in info?.captures ?? [] {
            guard let outer = lookupLocal(cap.name) else { continue }
            let isMutable = fn.locals[outer.rawValue].isMutable
            let kind: LocalKind = info?.isLinear == true
                ? .local
                : .closureCapture(outerName: cap.name, isMutable: isMutable, outerType: cap.type)
            let local = cCtx.declareLocal(name: cap.name, type: cap.type, isMutable: isMutable, kind: kind, span: span)
            cCtx.emit(.initPlace(Place(root: local), value: .constant("capture"), isNilInit: false, span: span))
            cCtx.captureLocals[cap.name] = local
        }

        for (i, pName) in params.enumerated() {
            let pTy = i < paramTypes.count ? paramTypes[i] : builder.program.types.errorType
            let mode = i < paramModes.count ? paramModes[i] : .read
            let pl = cCtx.declareLocal(name: pName, type: pTy, isMutable: mode == .inout, kind: .param(mode: mode), span: span)
            cCtx.emit(.initPlace(Place(root: pl), value: .constant("param"), isNilInit: false, span: span))
        }

        let res = cCtx.lowerBlock(body, expectedResult: retTy != builder.program.types.unitType)
        if !cCtx.currentBlockTerminated {
            cCtx.emitAllScopeExits(downTo: 0, span: body.span)
            cCtx.terminate(.returnValue(res?.operand, span: body.span))
        }
        closureFn.computePredecessors()
        fn.nestedClosures.append(closureFn)

        var closureLocal: LocalID? = nil
        if info == nil {
            var captures: [LoanCapture] = []
            for access in captureLog(closureFn) {
                guard let outer = lookupLocal(access.name) else { continue }
                captures.append(LoanCapture(place: Place(root: outer, projections: access.projections), mode: access.mode))
            }
            // What it captured is kept in the block that wrote it.
            let frame = declareLocal(name: "$frame\(fn.locals.count)", type: builder.program.types.unitType, isMutable: false, kind: .temp, span: span)
            pendingTemps.removeLast()
            scopeLocals[scopeLocals.count - 1].append(frame)
            captures.append(LoanCapture(place: Place(root: frame), mode: .read))
            let dest = makeTemp(type: closureType, span: span)
            emit(.loanClosure(dest: dest, captures: captures, span: span))
            closureLocal = dest
        }

        // The captures of an escaping closure are copied or moved in where it is written.
        for cap in info?.captures ?? [] {
            guard let outer = lookupLocal(cap.name) else { continue }
            if builder.isImplicitlyCopyable(cap.type) {
                emit(.copyPlace(Place(root: outer), explicit: false, dest: nil, span: span))
            } else {
                emit(.movePlace(Place(root: outer), dest: nil, span: span))
            }
        }

        // §5.5: A closure may not capture a linear value.
        for cap in closureFn.locals {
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

    private func bindPattern(
        _ patID: PatternID,
        value: LoweredValue,
        isMutable: Bool,
        isBorrowed: Bool,
        borrowSource: Place?,
        span: SourceSpan
    ) {
        let pat = ast.arena[patID]
        switch pat.kind {
        case .typedMember(_, _, let sub):
            bindPattern(sub, value: value, isMutable: isMutable, isBorrowed: isBorrowed, borrowSource: borrowSource, span: span)

        case .wildcard:
            if !isBorrowed && builder.isLinearType(value.type, typeParamBounds: typeParamBounds) {
                builder.diagnostics.error(.linearNotConsumed, "wildcard `_` cannot discard a `linear` value (§5.5)", at: pat.span)
            }

        case .ident(let name), .letBinding(let name):
            let kind: LocalKind = isBorrowed ? .borrowedPattern(source: borrowSource) : .local
            let lid = declareLocal(name: name, type: value.type, isMutable: isMutable, kind: kind, span: pat.span)
            emit(.initPlace(Place(root: lid), value: value.operand, isNilInit: value.isNilLiteral, span: pat.span))
            // Propagate element-level known-nil from array literals!
            if let srcLid = value.localID, case .array(_, let count) = builder.program.types[value.type], let n = count.asInt {
                for idx in 0..<n {
                    // Copy array element nil state if the array literal initialized them as nil
                    if hasArrayInitNil(local: srcLid, index: idx) {
                        emit(.assumeKnownNil(Place(root: lid, projections: [.constIndex(idx)]), span: pat.span))
                    }
                }
            }
            // A binding of a move-only part borrows it, and holds it while it is used.
            if isBorrowed, let source = borrowSource, !builder.isImplicitlyCopyable(value.type),
               !builder.isNonescapingType(value.type, typeParamBounds: typeParamBounds)
            {
                emit(.loanBorrow(dest: lid, place: source, mode: .read, span: pat.span))
            }
            if builder.isNonescapingType(value.type, typeParamBounds: typeParamBounds) {
                localViewSources[lid] = value.viewSources
                if let sg = value.splitGroupID { localSplitGroup[lid] = sg }
                emit(.mintView(dest: lid, sources: value.viewSources, isWritable: builder.isWritableViewType(value.type), isSplitPiece: value.isSplitPiece, splitGroupID: value.splitGroupID, span: pat.span))
                derive(lid, from: [value], span: pat.span)
            }

        case .tuple(let subPats):
            let elemTypes: [TypeID]
            if case .tuple(let ts) = builder.program.types[value.type] { elemTypes = ts } else { elemTypes = [] }
            for (i, sub) in subPats.enumerated() {
                let eTy = i < elemTypes.count ? elemTypes[i] : builder.program.types.errorType
                let subVal = LoweredValue(
                    operand: .constant("tuple.\(i)"),
                    type: eTy,
                    viewSources: value.viewSources,
                    isSplitPiece: value.isSplitPiece,
                    splitGroupID: value.splitGroupID,
                    carried: value.loanFrom
                )
                bindPattern(sub, value: subVal, isMutable: isMutable, isBorrowed: isBorrowed, borrowSource: borrowSource, span: pat.span)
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
                let subVal = LoweredValue(operand: .constant("field.\(fp.name)"), type: fTy, viewSources: value.viewSources, carried: value.loanFrom)
                bindPattern(fp.pattern, value: subVal, isMutable: isMutable, isBorrowed: isBorrowed, borrowSource: borrowSource, span: fp.span)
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
                let subVal = LoweredValue(operand: .constant("payload.\(i)"), type: pTy, viewSources: value.viewSources, carried: value.loanFrom)
                bindPattern(sub, value: subVal, isMutable: isMutable, isBorrowed: isBorrowed, borrowSource: borrowSource, span: pat.span)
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

    private func emitBinaryArithInst(op: BinaryOp, type: TypeID, span: SourceSpan) {
        switch op {
        case .add, .sub, .mul, .div, .rem, .shl, .shr:
            if builder.program.types.isInteger(type) {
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
