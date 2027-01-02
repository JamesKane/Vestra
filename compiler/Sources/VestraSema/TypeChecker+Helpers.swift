import VestraCore
import VestraDiagnostics
import VestraSyntax

// Lvalues, scopes, generic unification and brands.
extension TypeChecker {
    // MARK: - LValue, Addr & Literal Helpers

    /// Whether the place may be written. `throughView` asks only that the `MutSpan`
    /// in it may be written through (§5.3 rule 3).
    /// `self[f]` reads: a field is never written reflectively (§10).
    private func refuseReflectedWrite(_ exprID: ExprID, at span: SourceSpan) {
        if case .bracketApply(_, let args) = currentAST.arena[exprID].kind,
           args.count == 1, case .arg(let index) = args[0].kind, let type = exprTypes[currentFile]?[index.expr],
           case .nominal(let sym, _) = types[type], sym == symbols.fieldSym {
            diagnostics.error(.typeMismatch, "`self[f]` reads a field: it cannot be assigned or borrowed `inout` (§10)", at: span)
        }
    }

    /// `unwrapping` lets the place be reached through `!`, as a receiver's is.
    func checkMutableLValue(
        _ exprID: ExprID, at span: SourceSpan, throughView: Bool = false, unwrapping: Bool = false
    ) {
        refuseReflectedWrite(exprID, at: span)
        switch currentAST.arena[exprID].kind {
        case .ident(let name):
            if let local = lookupLocal(name) {
                if !local.isMutable && !(throughView && local.isOwned) {
                    diagnostics.error(.typeMismatch, "cannot mutate immutable binding `\(name)`", at: span)
                }
                if !mutatedCaptureStack.isEmpty {
                    // Check if `name` is declared outside any active closure
                    for idx in stride(from: scopes.count - 1, through: 0, by: -1) {
                        if scopes[idx][name] != nil {
                            for cIdx in 0..<mutatedCaptureStack.count {
                                if idx < scopeDepthAtClosure[cIdx] {
                                    mutatedCaptureStack[cIdx][name] = span
                                }
                            }
                            break
                        }
                    }
                }
                return
            }
            if let own = exprTypes[currentFile]?[exprID], case .nominal(let sym, _) = types[own],
               case .struct(let s) = symbols[sym], s.modifiers.contains(.capability), activeCapabilities[own] != nil {
                if activeCapabilities[own] != true && !useInoutWhileInferring(own) {
                    diagnostics.error(.typeMismatch, "`\(name)` is in scope `read`: writing it needs `inout \(name)` (§8.1)", at: span)
                }
                return
            }
            diagnostics.error(.typeMismatch, "cannot assign to non-mutable identifier `\(name)`", at: span)

        case .selfLower:
            for cIdx in mutatedCaptureStack.indices { mutatedCaptureStack[cIdx]["self"] = span }
            if currentReceiverMode != .inout && !(throughView && currentReceiverMode == .sink) {
                diagnostics.error(.typeMismatch, "cannot mutate `self` in a non-`inout` method", at: span)
            }

        case .member(let base, let name):
            if case .capability(let cap)? = tables.names[currentFile]?[exprID], activeCapabilities[cap] != nil {
                if activeCapabilities[cap] != true && !useInoutWhileInferring(cap) {
                    diagnostics.error(.typeMismatch, "`\(name)` is in scope `read`: writing it needs `inout \(name)` (§8.1)", at: span)
                }
                return
            }
            if let baseTy = exprTypes[currentFile]?[base],
               case .nominal(let sym, _) = types[baseTy],
               case .struct(let s) = symbols[sym],
               let field = s.fields.first(where: { $0.name == name }) {
                if !field.isMutable {
                    diagnostics.error(.typeMismatch, "cannot mutate `let` field `\(name)` of `\(s.name)`", at: span)
                    return
                }
            }
            checkMutableLValue(base, at: currentAST.arena[base].span, throughView: throughView, unwrapping: unwrapping)

        case .bracketApply(let base, _):
            if let baseTy = exprTypes[currentFile]?[base] {
                switch types[baseTy] {
                case .nominal(let sym, _) where sym == symbols.mutSpanSym:
                    checkMutableLValue(base, at: currentAST.arena[base].span, throughView: true, unwrapping: unwrapping)
                    return
                case .nominal(let sym, _) where sym == symbols.spanSym:
                    diagnostics.error(.typeMismatch, "cannot mutate element through immutable `Span`", at: span)
                    return
                default:
                    break
                }
            }
            // An element of a fixed array is part of it, like a field.
            var isArray = false
            if let baseTy = exprTypes[currentFile]?[base], case .array = types[baseTy] { isArray = true }
            checkMutableLValue(base, at: currentAST.arena[base].span, throughView: throughView && isArray, unwrapping: unwrapping)

        case .forceUnwrap(let inner) where unwrapping:
            checkMutableLValue(inner, at: currentAST.arena[inner].span, throughView: throughView, unwrapping: true)

        default:
            // A view just made is nobody else's.
            if throughView { return }
            diagnostics.error(.typeMismatch, "expression is not a mutable lvalue", at: span)
        }
    }

    /// Whether an element of the view that `exprID` names could be written: what
    /// `checkMutableLValue` asks of one, with nothing reported.
    func isWritableView(_ exprID: ExprID, throughView: Bool = true) -> Bool {
        switch currentAST.arena[exprID].kind {
        case .ident(let name):
            guard let local = lookupLocal(name) else { return true }
            return local.isMutable || (throughView && local.isOwned)
        case .selfLower:
            return currentReceiverMode == .inout || (throughView && currentReceiverMode == .sink)
        case .member(let base, let name):
            if case .capability? = tables.names[currentFile]?[exprID] { return true }
            if let baseTy = exprTypes[currentFile]?[base], case .nominal(let sym, _) = types[baseTy],
               case .struct(let s) = symbols[sym], let field = s.fields.first(where: { $0.name == name }),
               !field.isMutable {
                return false
            }
            return isWritableView(base, throughView: throughView)
        case .bracketApply(let base, _):
            var isArray = false
            if let baseTy = exprTypes[currentFile]?[base] {
                switch types[baseTy] {
                case .nominal(let sym, _) where sym == symbols.mutSpanSym: return isWritableView(base, throughView: true)
                case .nominal(let sym, _) where sym == symbols.spanSym: return false
                case .array: isArray = true
                default: break
                }
            }
            return isWritableView(base, throughView: throughView && isArray)
        default:
            // A view just made is nobody else's.
            return true
        }
    }

    private func constInteger(_ value: ConstArgValue) -> Int? {
        switch value {
        case .int(let i): return Int(exactly: i)
        case .uint(let u): return Int(exactly: u)
        default: return nil
        }
    }

    /// The declaration that `path` names in `addr(...)` and `sym:` (§12.3): a
    /// member of this module or of another, or a method of a type.
    func declaration(at path: DottedName) -> SymbolID? {
        var targetSym: SymbolID?
        if path.parts.count == 1 {
            targetSym = symbols[currentModule].members[path.parts[0]]
        } else {
            let modKey = path.parts.dropLast().joined(separator: ".")
            let member = path.parts.last!
            targetSym = (importedModule(modKey, at: path.span) ?? symbols.findModule(fullName: modKey))
                .flatMap { symbols[$0].members[member] }
        }
        // `Type.method` (§12.3).
        if targetSym == nil && path.parts.count >= 2 {
            let prefix = Array(path.parts.dropLast(2))
            let module = prefix.isEmpty ? currentModule
                : importedModule(prefix.joined(separator: "."), at: path.span) ?? symbols.findModule(fullName: prefix.joined(separator: "."))
            if let module, let owner = symbols[module].members[path.parts[path.parts.count - 2]]
                ?? (prefix.isEmpty ? symbols[symbols.coreModuleID].members[path.parts[0]] : nil) {
                switch symbols[owner] {
                case .struct(let s): targetSym = s.staticMethods[path.parts.last!] ?? s.methods[path.parts.last!]
                case .enum(let e): targetSym = e.staticMethods[path.parts.last!] ?? e.methods[path.parts.last!]
                default: break
                }
            }
        }
        return targetSym
    }

    func checkAddrExpr(path: DottedName, indexExpr: ExprID?, exprID: ExprID, expected: TypeID?, at span: SourceSpan) -> TypeID {
        let targetSym = declaration(at: path)
        guard let sym = targetSym else {
            diagnostics.error(.noMember, "cannot find `static` declaration `\(path.joined)` for `addr(...)`", at: path.span)
            return types.errorType
        }
        checkVisibility(of: sym, name: path.joined, at: path.span)
        tables.names[currentFile, default: [:]][exprID] = .symbol(sym)
        var targetTy: TypeID
        var isMutPtr = false
        var mayBeMissing = false
        switch symbols[sym] {
        case .staticVar(let sv):
            if sv.isThreadLocal {
                diagnostics.error(.typeMismatch, "a `@thread_local static` has no `addr`: it is reached only by `\(sv.name).access(f)` (§4.3)", at: path.span)
            }
            targetTy = sv.type
            isMutPtr = sv.isNoInit || sv.isExtern
            mayBeMissing = sv.isWeak
        case .func(let f) where indexExpr == nil:
            // §12.3: the address of a function is a function pointer; a handler's
            // cannot be called.
            if f.attributes.contains(where: { $0.name == "interrupt" }) { return handlerPointerType }
            // A generic function takes its type arguments from the `fn` type expected.
            if f.ownerType != nil && !f.isStatic {
                diagnostics.error(.typeMismatch, "a method with a receiver has no address: write a closure that calls it (§12.3)", at: span)
                return types.errorType
            }
            requireFeatures(of: f, at: span)
            // A foreign function's value has `Extern` in its row (§7.3).
            var row = f.capabilities
            if case .function(_, _, _, _, _, let full, _, _) = types[funcType(of: f, subst: [:])] { row = full }
            if !f.genericParams.isEmpty {
                pendingGenericFunc[exprID] = (sym, [])
                if let made = instantiatedFunctionValue(exprID, funcType(of: f, subst: [:]), expected: expected, at: span) {
                    return expected ?? made
                }
                pendingGenericFunc[exprID] = nil
                diagnostics.error(.typeMismatch, "`addr` of a generic function needs an `fn` type that fixes its arguments (§7.3)", at: span)
                return types.errorType
            }
            return types.function(
                traits: FnTraits.pointer.union(.convention(allASTs[f.declFileID].map { conventionIndex(f.attributes, in: $0) } ?? 0)),
                isNoPanic: f.attributes.contains { $0.name == "nopanic" },
                params: f.params.map { FnParamType(mode: $0.mode, type: $0.type) }, capabilities: row,
                throwsType: f.throwsType, returnType: f.returnType)
        default:
            diagnostics.error(.typeMismatch, "`addr(...)` requires a `static` declaration, found `\(path.joined)`", at: path.span)
            return types.errorType
        }
        if let idx = indexExpr {
            let idxTy = checkExpr(idx, expected: types.intType)
            if idxTy != types.errorType && !types.isInteger(idxTy) {
                diagnostics.error(.typeMismatch, "`addr` index must be an integer", at: currentAST.arena[idx].span)
            }
            if case .array(let elem, let count) = types[targetTy] {
                if let at = evalConstExpr(idx), let index = constInteger(at), let length = constInteger(count),
                   index < 0 || index >= length {
                    diagnostics.error(.typeMismatch, "index \(index) is out of bounds for `\(path.joined)` (§12.3)", at: currentAST.arena[idx].span)
                }
                targetTy = elem
            } else {
                diagnostics.error(.typeMismatch, "cannot index non-array static `\(path.joined)` in `addr(...)`", at: span)
            }
        }
        let ptrSym = isMutPtr ? symbols.mutPtrSym : symbols.ptrSym
        let pointer = types.intern(.nominal(ptrSym, [.type(targetTy)]))
        return mayBeMissing ? types.optional(pointer) : pointer
    }

    /// Decodes the exact byte length of a `b"..."` literal, handling escapes (`\n`, `\xHH`, `\u{...}`).
    func decodedByteStringLength(_ raw: String) -> Int {
        let bytes = Array(raw.utf8)
        guard bytes.count >= 3, bytes[0] == 0x62, bytes[1] == 0x22, bytes[bytes.count - 1] == 0x22 else {
            return 0
        }
        var count = 0
        var i = 2
        let end = bytes.count - 1
        while i < end {
            if bytes[i] == 0x5C && i + 1 < end { // '\'
                let code = bytes[i + 1]
                if code == 0x78 && i + 3 < end { // \xHH
                    i += 4
                } else if code == 0x75 && i + 2 < end && bytes[i + 2] == 0x7B { // \u{...}
                    i += 3
                    while i < end && bytes[i] != 0x7D { i += 1 }
                    if i < end { i += 1 }
                } else {
                    i += 2
                }
                count += 1
            } else {
                i += 1
                count += 1
            }
        }
        return count
    }

    // MARK: - Helpers

    func funcType(of f: FuncSymbol, subst: [SymbolID: TypeArg]) -> TypeID {
        var row = rules.substituteRow(f.capabilities, with: subst)
        if f.isForeign, let externSym = symbols.builtinCapabilities["Extern"] {
            row.append(CapEntry(cap: types.intern(.nominal(externSym, [])), isInout: false))
        }
        var traits: FnTraits = f.isBuiltin || f.attributes.contains { $0.name == "nofp" } ? [.named, .nofp] : .named
        if !f.without.isEmpty { traits.formUnion(types.withoutTraits(f.without)) }
        if let ast = allASTs[f.declFileID] { traits.formUnion(.convention(conventionIndex(f.attributes, in: ast))) }
        return types.function(
            traits: traits,
            isNoPanic: f.isBuiltin || f.attributes.contains { $0.name == "nopanic" },
            params: f.params.map { FnParamType(mode: $0.mode, type: rules.substitute($0.type, with: subst)) },
            capabilities: row,
            throwsType: types.errorSet([f.throwsType.map { rules.substitute($0, with: subst) }].compactMap { $0 }),
            returnType: rules.substitute(f.returnType, with: subst)
        )
    }

    func unwrapOptionalIfNeeded(_ ty: TypeID) -> TypeID {
        if case .optional(let inner) = types[ty] { return inner }
        return ty
    }

    func unwrapOptionalOrKeep(_ ty: TypeID) -> TypeID {
        if case .optional(let inner) = types[ty] { return inner }
        return ty
    }

    /// Whether `expr` is `Type.of(Self).fields`.
    func isFieldsOfSelf(_ expr: ExprID) -> Bool {
        guard case .member(let typeOf, "fields") = currentAST.arena[expr].kind,
              case .typeOf(let type) = currentAST.arena[typeOf].kind,
              case .named(let path, let args) = currentAST.arena[type].kind else { return false }
        return path.joined == "Self" && args.isEmpty
    }

    func isSelfName(_ expr: ExprID) -> Bool {
        switch currentAST.arena[expr].kind {
        case .selfUpper: return true
        case .ident(let name): return name == "Self"
        default: return false
        }
    }

    /// Enters a walk of `Self`'s fields whose field is bound to `name`, just now.
    func enterWalk(_ name: String?) {
        walk = walkDepth == 0 ? name.map { (scopes.count - 1, $0) } : nil
        walkDepth += 1
    }

    /// Whether `expr` is `f.type.kind`, `f` being the field a walk is at.
    private func isKindOfWalkField(_ expr: ExprID) -> Bool {
        guard case .member(let type, "kind") = currentAST.arena[expr].kind,
              case .member(let field, "type") = currentAST.arena[type].kind else { return false }
        return isWalkField(field)
    }

    /// The kind of the field's type, if it is known where the copy is checked.
    private var walkFieldKind: String? {
        guard let field = reflectedField else { return nil }
        switch types[field] {
        case .typeParam, .assocType, .someBound, .error: return nil
        default: return symbols.reflectionKind(of: field, in: types)
        }
    }

    /// Checks what the compiler runs. It reads no local of the code around it,
    /// and, not being run with that code, cannot leave it.
    func checkComptime(_ check: () -> TypeID) -> TypeID {
        if isInComptimeContext { return sealed("comptime", check) }
        let savedFloor = comptimeFloor
        comptimeFloor = scopes.count
        isInComptimeContext = true
        defer {
            comptimeFloor = savedFloor
            isInComptimeContext = false
        }
        return sealed("comptime", check)
    }

    /// Checks what neither `return`, `break`, `continue`, `throw` nor `try` may leave.
    func sealed<T>(_ block: String, _ check: () -> T) -> T {
        let saved = (sealedBlock, sealedLoopBase, doErrors, currentThrowsType)
        sealedBlock = block
        sealedLoopBase = loopStack.count
        doErrors = nil
        currentThrowsType = nil
        defer { (sealedBlock, sealedLoopBase, doErrors, currentThrowsType) = saved }
        return check()
    }

    /// Which way a condition goes that the configuration and the constants decide.
    /// One that names a local or a generic parameter is not decided here.
    func activeBranch(of condition: ExprID) -> Bool? {
        namesLocal(condition) ? nil : evalGate(condition)
    }

    private func namesLocal(_ expr: ExprID) -> Bool {
        let within = currentAST.arena[expr].span
        return currentAST.arena.exprs.contains { node in
            guard case .ident(let name) = node.kind, node.span.fileID == within.fileID,
                  within.start <= node.span.start, node.span.end <= within.end else { return false }
            return lookupLocal(name) != nil || genericScope[name] != nil
        }
    }

    /// What a `comptime if` on the kind of the walk's field comes to (§10).
    func decidedByField(_ condition: ExprID) -> Bool? {
        switch currentAST.arena[condition].kind {
        case .unary(.logicalNot, let inner):
            return decidedByField(inner).map { !$0 }
        case .binary(let op, let lhs, let rhs):
            if op == .logicalAnd || op == .logicalOr {
                guard let l = decidedByField(lhs), let r = decidedByField(rhs) else { return nil }
                return op == .logicalAnd ? l && r : l || r
            }
            guard op == .eq || op == .neq, let kind = walkFieldKind else { return nil }
            for (side, other) in [(lhs, rhs), (rhs, lhs)] where isKindOfWalkField(side) {
                if case .implicitMember(let name) = currentAST.arena[other].kind {
                    return (kind == name) == (op == .eq)
                }
            }
            return nil
        default:
            return nil
        }
    }

    /// The arm a `comptime match` on the kind of the walk's field takes.
    func armDecidedByField(_ scrutinee: ExprID, _ arms: [MatchArm]) -> Int? {
        guard isKindOfWalkField(scrutinee), let kind = walkFieldKind else { return nil }
        for (index, arm) in arms.enumerated() {
            if arm.guardExpr != nil { return nil }
            if arm.isDefault { return index }
            for pattern in arm.patterns {
                switch currentAST.arena[pattern].kind {
                case .wildcard: return index
                case .enumCase(let name, let parts) where parts.isEmpty:
                    if name == kind { return index }
                default: return nil
                }
            }
        }
        return nil
    }

    func isWalkField(_ expr: ExprID) -> Bool {
        guard case .ident(let name) = currentAST.arena[expr].kind, let walk, walk.name == name,
              localScopeDepth(of: name) == walk.scope else { return false }
        return lookupLocal(name)?.isMutable == false
    }

    func pushScope() {
        scopes.append([:])
    }

    /// The innermost scope holds what the next block's header binds, or its
    /// parameters: they belong to that block (§4.3).
    func joinNextBlock() {
        headerScopes.insert(scopes.count - 1)
    }

    /// §4.3: a block binds a name once.
    func requireUnbound(_ name: String, at span: SourceSpan) {
        let top = scopes.count - 1
        guard name != "_", top >= 0 else { return }
        if scopes[top][name] != nil || (headerScopes.contains(top - 1) && scopes[top - 1][name] != nil) {
            diagnostics.error(.duplicateMember, "`\(name)` is already bound in this block (§4.3)", at: span)
        }
    }

    func popScope() {
        headerScopes.remove(scopes.count - 1)
        _ = scopes.popLast()
    }

    /// `isOwned` marks a `sink` parameter: not assignable, yet a view in it is the
    /// function's own to write through.
    /// The first assignment to a `let` declared without a value gives it one; that
    /// it happens exactly once is checked on the lowered body.
    func initializesLateLocal(_ target: ExprID, at span: SourceSpan) -> Bool {
        guard case .ident(let name) = currentAST.arena[target].kind,
              let index = scopes.lastIndex(where: { $0[name] != nil }),
              scopes[index][name]?.isMutable == false,
              lateNames.contains(where: { $0.scope == index && $0.name == name }) else { return false }
        if scopeDepthAtClosure.contains(where: { index < $0 }) {
            diagnostics.error(.typeMismatch, "a closure cannot give the captured `\(name)` its value", at: span)
        }
        return true
    }

    /// An `out`, `lateout` or `inout` operand of `asm` writes a mutable place (§12.3).
    func checkAsmResult(_ operand: AsmOperand, reads: Bool) {
        let span = currentAST.arena[operand.expr].span
        if !reads { assignedPlace = operand.expr }
        _ = checkExpr(operand.expr, expected: nil)
        assignedPlace = nil
        if !operand.isInout {
            diagnostics.error(.typeMismatch, "an operand `asm` writes is written `&place` (§12.3)", at: operand.span)
        }
        if reads || !initializesLateLocal(operand.expr, at: span) {
            checkMutableLValue(operand.expr, at: span)
        }
    }

    /// What one block's operands must agree on (§12.3).
    /// §12.3: a block is written out wherever its function is, so what it defines
    /// is a number, which may be defined again.
    private func checkAsmLabels(_ templates: [String], at span: SourceSpan) {
        let x86 = target.triple.hasPrefix("x86_64")
        // A template starts in Intel syntax and may switch to AT&T and back, where
        // `1b` is a label's use and not a number.
        var isATT = false
        var binaryInATT: Set<String> = [], intelWords: Set<String> = []
        defer {
            for label in binaryInATT.sorted() where intelWords.contains("\(label)b") || intelWords.contains("\(label)f") {
                diagnostics.error(.typeMismatch, "on `x86_64` a use of the label `\(label)` in Intel syntax reads as a binary number: write `2:` (§12.3)", at: span)
            }
        }
        for line in templates.map(templateText).joined(separator: "\n").split(whereSeparator: { $0 == "\n" || $0 == ";" }) {
            let directive = line.drop { $0 == " " || $0 == "\t" }.prefix { $0 != " " && $0 != "\t" }
            if directive == ".att_syntax" { isATT = true }
            if directive == ".intel_syntax" { isATT = false }
            if x86 && !isATT {
                intelWords.formUnion(line.split { !($0.isLetter || $0.isNumber || $0 == "_") }.map(String.init))
            }
            var rest = line.drop { $0 == " " || $0 == "\t" }
            while true {
                let label = rest.prefix { $0.isLetter || $0.isNumber || "_.$".contains($0) }
                guard !label.isEmpty, rest.dropFirst(label.count).first == ":" else { break }
                if label.allSatisfy(\.isNumber) {
                    if x86 && label.allSatisfy({ $0 == "0" || $0 == "1" }) {
                        if isATT { binaryInATT.insert(String(label)) } else { diagnostics.error(.typeMismatch, "on `x86_64` the label `\(label)` reads as a binary number where it is used: write `2:` (§12.3)", at: span) }
                    }
                } else if !namedAsmLabels {
                    diagnostics.error(.typeMismatch, "an `asm` block defines numbered labels only: write `2:` for `\(label):`, and `2b` or `2f` to reach it (§12.3)", at: span)
                }
                rest = rest.dropFirst(label.count + 1).drop { $0 == " " || $0 == "\t" }
            }
        }
    }

    func checkAsmShape(_ args: [AsmArg], templates: [String], at span: SourceSpan) {
        checkAsmLabels(templates, at: span)
        var names: Set<String> = []
        var inputRegisters: Set<String> = [], outputRegisters: Set<String> = []
        var hasOutput = false, isVolatile = true
        for arg in args {
            let operands: [AsmOperand]
            var reads = false, writes = false
            switch arg.kind {
            case .input(let ops): (operands, reads) = (ops, true)
            case .output(let ops), .lateOutput(let ops): (operands, writes) = (ops, true)
            case .inout(let ops): (operands, reads, writes) = (ops, true, true)
            case .constant(let ops), .symbol(let ops): operands = ops
            case .volatile(let value):
                isVolatile = value
                continue
            case .clobbers, .options: continue
            }
            if writes && !operands.isEmpty { hasOutput = true }
            for operand in operands {
                // A pinned register may carry one value in and one out.
                var repeated = false
                if operand.isRegisterString {
                    if reads && !inputRegisters.insert(operand.register).inserted { repeated = true }
                    if writes && !outputRegisters.insert(operand.register).inserted { repeated = true }
                } else {
                    repeated = !names.insert(operand.register).inserted
                }
                if repeated {
                    diagnostics.error(.typeMismatch, "`\(operand.register)` names two operands (§12.3)", at: operand.span)
                }
                // The value has the size of the register that is named.
                if operand.isRegisterString, let bytes = registerBytes(operand.register),
                   let type = exprTypes[currentFile]?[operand.expr], type != types.errorType,
                   let layout = rules.layout(of: types.defaultLiteralType(type)), layout.size != bytes {
                    diagnostics.error(.typeMismatch, "`\(operand.register)` holds \(bytes) byte(s), and the value has \(layout.size) (§12.3)", at: operand.span)
                }
            }
        }
        let named = args.reduce(into: names) { found, arg in
            if case .constant(let ops) = arg.kind { found.formUnion(ops.map(\.register)) }
            if case .symbol(let ops) = arg.kind { found.formUnion(ops.map(\.register)) }
        }
        for template in templates { checkBraces(template, operands: named, at: span) }
        if !isVolatile && !hasOutput {
            diagnostics.error(.typeMismatch, "a block with no outputs must be volatile (§12.3)", at: span)
        }
    }

    /// The size of an integer register, where its name says it.
    private func registerBytes(_ name: String) -> Int? {
        if target.triple.hasPrefix("x86_64") {
            let letters = ["a", "b", "c", "d"], pointers = ["si", "di", "bp", "sp"]
            if letters.contains(where: { name == $0 + "l" || name == $0 + "h" }) || pointers.contains(where: { name == $0 + "l" }) { return 1 }
            if letters.contains(where: { name == $0 + "x" }) || pointers.contains(name) { return 2 }
            if letters.contains(where: { name == "e" + $0 + "x" }) || pointers.contains(where: { name == "e" + $0 }) { return 4 }
            if letters.contains(where: { name == "r" + $0 + "x" }) || pointers.contains(where: { name == "r" + $0 }) { return 8 }
            if name.hasPrefix("r"), let n = Int(name.dropFirst().prefix(while: \.isNumber)), (8...15).contains(n) {
                switch name.drop(while: { $0 == "r" }).drop(while: \.isNumber) {
                case "b": return 1
                case "w": return 2
                case "d": return 4
                case "": return 8
                default: return nil
                }
            }
        } else if target.triple.hasPrefix("aarch64") || target.triple.hasPrefix("arm64") {
            if let n = Int(name.dropFirst()), (0...30).contains(n) {
                if name.hasPrefix("w") { return 4 }
                if name.hasPrefix("x") { return 8 }
            }
        }
        return nil
    }

    /// A brace of the assembly's own is doubled; a single one encloses the name of
    /// an operand (§12.3).
    private func checkBraces(_ template: String, operands: Set<String>, at span: SourceSpan) {
        var rest = Substring(template)
        while let brace = rest.firstIndex(where: { $0 == "{" || $0 == "}" }) {
            let after = rest.index(after: brace)
            if after < rest.endIndex && rest[after] == rest[brace] {
                rest = rest[rest.index(after: after)...]
                continue
            }
            if rest[brace] == "{", let close = rest[after...].firstIndex(of: "}"), operands.contains(String(rest[after..<close])) {
                rest = rest[rest.index(after: close)...]
                continue
            }
            diagnostics.error(.typeMismatch, "a single brace encloses the name of an operand; one of the assembly's own is doubled (§12.3)", at: span)
            return
        }
    }

    func bindLocal(_ name: String, type: TypeID, isMutable: Bool, isOwned: Bool = false, id: BindingID) {
        if name == "_" { return }
        if scopes.isEmpty { scopes.append([:]) }
        if let walk, walk.name == name, walk.scope == scopes.count - 1 { self.walk = nil }
        lateNames.removeAll { $0.scope >= scopes.count || ($0.scope == scopes.count - 1 && $0.name == name) }
        // A binding of a `dyn` is a read view, `var` or not (§7.3); an `inout`
        // parameter takes its name out again.
        if case .dynBound = types[type] { readDynBindings.insert(name) } else { readDynBindings.remove(name) }
        scopes[scopes.count - 1][name] = (type, isMutable, isOwned, id)
    }

    func localScopeDepth(of name: String) -> Int? {
        for idx in stride(from: scopes.count - 1, through: 0, by: -1) {
            if scopes[idx][name] != nil { return idx }
        }
        return nil
    }

    func rootIdentName(of exprID: ExprID) -> String? {
        switch currentAST.arena[exprID].kind {
        case .ident(let name): return name
        case .selfLower: return "self"
        case .member(let base, _), .bracketApply(let base, _): return rootIdentName(of: base)
        default: return nil
        }
    }

    /// Every closure written in a method that names `self` captures it (§7.4).
    func noteSelfCapture(_ span: SourceSpan) {
        guard let type = currentSelfType else { return }
        for cIdx in captureStack.indices {
            captureStack[cIdx]["self"] = (type, span)
            captureUses[cIdx]["self", default: []].insert(span)
        }
    }

    /// Note that `expr`, if it names a captured place, is moved out of.
    func noteMoved(_ expr: ExprID) {
        guard !movedCaptureStack.isEmpty else { return }
        if case .selfLower = currentAST.arena[expr].kind {
            for cIdx in movedCaptureStack.indices { movedCaptureStack[cIdx].insert("self") }
            return
        }
        guard case .ident(let name) = currentAST.arena[expr].kind,
              let idx = scopes.lastIndex(where: { $0[name] != nil }) else { return }
        for cIdx in movedCaptureStack.indices where idx < scopeDepthAtClosure[cIdx] {
            movedCaptureStack[cIdx].insert(name)
        }
    }

    /// `expr` is the part `step` of `base`, which may be part of a named variable.
    func noteFieldChain(_ expr: ExprID, of base: ExprID, _ step: CaptureStep, type: TypeID) {
        let node = currentAST.arena[base]
        var chain: (root: SourceSpan, path: [CaptureStep])
        var isRoot = false
        switch node.kind {
        case .ident, .selfLower: isRoot = true
        default: break
        }
        if isRoot {
            chain = (node.span, [step])
        } else if let outer = fieldChains[currentFile]?[base] {
            chain = (outer.root, outer.path + [step])
        } else {
            return
        }
        fieldChains[currentFile, default: [:]][expr] = chain
        namedPlaces[chain.root] = (chain.path, type)
    }

    /// The places of `name` that an escaping closure holds: each that its body
    /// names, unless it names one they are in (§7.4).
    func capturedPlaces(_ name: String, rootType: TypeID, uses: Set<SourceSpan>, isWhole: Bool) -> [ClosureCapture] {
        let whole = [ClosureCapture(name: name, path: [], type: rootType, rootType: rootType)]
        if isWhole || uses.isEmpty { return whole }
        var places: [ClosureCapture] = []
        for use in uses.sorted(by: { $0.start < $1.start }) {
            guard let named = namedPlaces[use] else { return whole }
            if places.contains(where: { named.path.starts(with: $0.path) }) { continue }
            places.removeAll { $0.path.starts(with: named.path) }
            places.append(ClosureCapture(name: name, path: named.path, type: named.type, rootType: rootType))
        }
        return places
    }

    func lookupLocal(_ name: String, at span: SourceSpan? = nil) -> (type: TypeID, isMutable: Bool, isOwned: Bool, id: BindingID)? {
        for idx in stride(from: scopes.count - 1, through: 0, by: -1) {
            if let entry = scopes[idx][name] {
                if idx < comptimeFloor, let span {
                    diagnostics.error(.typeMismatch, "`\(name)` is known only at run time, so a `comptime` expression cannot read it (§10)", at: span)
                }
                if let span, !captureStack.isEmpty {
                    for cIdx in 0..<captureStack.count {
                        if idx < scopeDepthAtClosure[cIdx] {
                            captureStack[cIdx][name] = (entry.type, span)
                            captureUses[cIdx][name, default: []].insert(span)
                        }
                    }
                }
                return entry
            }
        }
        return nil
    }

    // MARK: - Generic Unification, Bounds & Rank-2 Brand Helpers

    func unifyGeneric(
        pattern: TypeID,
        concrete: TypeID,
        genericParams: Set<SymbolID>,
        subst: inout [SymbolID: TypeArg]
    ) {
        if concrete == types.errorType { return }
        switch (types[pattern], types[concrete]) {
        case (.typeParam(let sym), _) where genericParams.contains(sym) && errorSetParams.contains(sym):
            if subst[sym] == nil {
                subst[sym] = .errors(types.errorMembers(concrete))
            }
        case (.errorSet(let members), _):
            unifyErrorSet(pattern: members, concrete: types.errorMembers(concrete), genericParams: genericParams, subst: &subst)
        case (.function(_, _, _, _, let pParams, _, _, let pResult), .function(_, _, _, _, let cParams, _, _, let cResult))
            where pParams.count == cParams.count:
            for (p, c) in zip(pParams, cParams) {
                unifyGeneric(pattern: p.type, concrete: c.type, genericParams: genericParams, subst: &subst)
            }
            unifyGeneric(pattern: pResult, concrete: cResult, genericParams: genericParams, subst: &subst)
        case (.typeParam(let sym), _) where genericParams.contains(sym):
            if subst[sym] == nil {
                subst[sym] = .type(concrete)
            }
        case (.optional(let pInner), .optional(let cInner)):
            unifyGeneric(pattern: pInner, concrete: cInner, genericParams: genericParams, subst: &subst)
        case (.optional(let pInner), _):
            // A value given where an optional is wanted is wrapped.
            unifyGeneric(pattern: pInner, concrete: concrete, genericParams: genericParams, subst: &subst)
        case (.array(let pElem, let pCount), .array(let cElem, let cCount)):
            unifyGeneric(pattern: pElem, concrete: cElem, genericParams: genericParams, subst: &subst)
            if case .param(let cSym) = pCount, genericParams.contains(cSym), subst[cSym] == nil {
                subst[cSym] = .const(cCount)
            }
        case (.tuple(let ps), .tuple(let cs)) where ps.count == cs.count:
            for (p, c) in zip(ps, cs) {
                unifyGeneric(pattern: p, concrete: c, genericParams: genericParams, subst: &subst)
            }
        case (.nominal(let s1, let a1), .nominal(let s2, let a2)) where s1 == s2 && a1.count == a2.count:
            for (x, y) in zip(a1, a2) {
                switch (x, y) {
                case (.type(let t1), .type(let t2)):
                    unifyGeneric(pattern: t1, concrete: t2, genericParams: genericParams, subst: &subst)
                case (.errors(let pMembers), .errors(let cMembers)):
                    unifyErrorSet(pattern: pMembers, concrete: cMembers, genericParams: genericParams, subst: &subst)
                case (.const(.param(let cSym)), .const(let cv)) where genericParams.contains(cSym):
                    if subst[cSym] == nil { subst[cSym] = .const(cv) }
                default:
                    break
                }
            }
        default:
            break
        }
    }

    /// The one unknown member of an error set stands for what the known ones leave over.
    private func unifyErrorSet(
        pattern: [TypeID], concrete: [TypeID], genericParams: Set<SymbolID>, subst: inout [SymbolID: TypeArg]
    ) {
        var unknown: [SymbolID] = []
        var known: [TypeID] = []
        for member in pattern {
            if case .typeParam(let s) = types[member], genericParams.contains(s), subst[s] == nil { unknown.append(s) }
            else { known.append(member) }
        }
        guard unknown.count == 1 else { return }
        subst[unknown[0]] = .errors(concrete.filter { !known.contains($0) })
    }

    /// The error of a `Result` may be a set (§9).
    private func isResultParameter(_ param: SymbolID) -> Bool {
        guard case .enum(let e) = symbols[symbols.resultSym] else { return false }
        return e.genericParams.contains { $0.symbol == param }
    }

    /// A `const` parameter takes a value its type holds, and a type parameter a
    /// type (§7.2).
    private func checkArgumentKind(_ param: GenericParamInfo, _ argument: TypeArg, at span: SourceSpan) {
        switch (param.kind, argument) {
        case (.type, .const(let value)):
            // What is not known to be a type is none, whatever else it is.
            if case .unevaluated = value {
                diagnostics.error(.typeMismatch, "`\(param.name)` takes a type, and this argument names none that is known here (§7.2)", at: span)
                return
            }
            diagnostics.error(.typeMismatch, "`\(param.name)` takes a type, not a constant (§7.2)", at: span)
        case (.constant, .type(let type)):
            if type != types.errorType {
                diagnostics.error(.typeMismatch, "`\(param.name)` takes a constant, not the type `\(types.format(type, symbols: symbols))` (§7.2)", at: span)
            }
        case (.constant, .row), (.type, .row):
            diagnostics.error(.typeMismatch, "`\(param.name)` does not take a capability row (§7.2)", at: span)
        case (.constant, .const(let value)):
            guard case .genericConstParam(_, let wanted) = symbols[param.symbol],
                  case .primitive(let primitive) = types[wanted] else { return }
            // A string is for a `StrConst` and nothing else is.
            switch value {
            case .string where wanted != types.strConstType,
                 .int where wanted == types.strConstType, .uint where wanted == types.strConstType, .bool where wanted == types.strConstType:
                diagnostics.error(.typeMismatch, "`\(param.name)` has type `\(types.format(wanted, symbols: symbols))`, which does not hold this value (§7.2)", at: span)
                return
            default: break
            }
            let fits: Bool
            switch value {
            case .bool: fits = primitive == .bool
            case .int(let n): fits = primitive != .bool && holds(primitive, negative: n < 0, magnitude: n.magnitude)
            case .uint(let n): fits = primitive != .bool && holds(primitive, negative: false, magnitude: n)
            default: return
            }
            if !fits {
                diagnostics.error(.typeMismatch, "`\(param.name)` has type `\(types.format(wanted, symbols: symbols))`, which does not hold this value (§7.2)", at: span)
            }
        default:
            break
        }
    }

    private func holds(_ primitive: PrimitiveKind, negative: Bool, magnitude: UInt64) -> Bool {
        let type = types.primitive(primitive)
        guard types.isInteger(type) else { return true }
        let bits = primitive.byteSize(pointerBytes: rules.target.pointerBytes) * 8
        let signed = "\(primitive)".lowercased().hasPrefix("int")
        if signed { return magnitude <= (UInt64(1) << (bits - 1)) - (negative ? 0 : 1) }
        return !negative && (bits >= 64 || magnitude < UInt64(1) << bits)
    }

    func verifyGenericBounds(params: [GenericParamInfo], subst: [SymbolID: TypeArg], at span: SourceSpan) {
        // A type written among the declarations may name a conformance not yet read.
        if isResolvingDeclarations {
            return afterDeclarations { [unowned self] in verifyGenericBounds(params: params, subst: subst, at: span) }
        }
        for p in params {
            if case .type(let argument) = subst[p.symbol] { typeArgumentUses.append((p.symbol, argument, span)) }
            if case .const(.list(let positions)) = subst[p.symbol] {
                for width in shuffleWidths[p.symbol] ?? [] { for position in positions { checkLane(position, within: width, at: span) } }
            }
            checkWhereRequirements(of: p.symbol, subst: subst, at: span)
            // §11: `select` takes lanes of a numeric type or `Bool`.
            if p.symbol == symbols.selectLaneParam, case .type(let lane) = subst[p.symbol],
               !types.isNumeric(lane), lane != types.boolType, lane != types.errorType {
                diagnostics.error(.typeMismatch, "`select` takes lanes of a numeric type or `Bool`, not `\(types.format(lane, symbols: symbols))` (§11)", at: span)
            }
            if let argument = subst[p.symbol] { checkArgumentKind(p, argument, at: span) }
            if case .errorSet(let bounds) = p.kind, case .errors(let members) = subst[p.symbol] {
                for b in bounds {
                    guard case .nominal(let protoSym, _) = types[b] else { continue }
                    for member in members where !rules.conforms(member, to: protoSym, typeParamBounds: typeParamBounds) {
                        diagnostics.error(.typeMismatch, "error type `\(types.format(member, symbols: symbols))` does not conform to protocol `\(symbols.name(of: protoSym))`", at: span)
                    }
                }
            }
            if case .capabilityRow = p.kind, case .row(let row) = subst[p.symbol] {
                checkRowArgument(row, of: p, at: span)
            }
            if case .type = p.kind, !isResultParameter(p.symbol), case .type(let argument) = subst[p.symbol], case .errorSet = types[argument] {
                diagnostics.error(.typeMismatch, "an error set, `\(types.format(argument, symbols: symbols))`, cannot fill an ordinary type parameter (§9)", at: span)
            }
            guard case .type(let bounds) = p.kind, !bounds.isEmpty else { continue }
            guard case .type(let argTy) = subst[p.symbol] else { continue }
            for b in bounds {
                if case .function = types[b] {
                    let wanted = rules.substitute(b, with: subst)
                    // The bound implies `Escapable`, which a `nonescaping` value is not (§7.4).
                    if case .function(_, _, true, _, _, _, _, _) = types[argTy] {
                        diagnostics.error(
                            .typeMismatch,
                            "a `nonescaping` function value does not meet the bound `\(types.format(wanted, symbols: symbols))`, which implies `Escapable` (§7.4)",
                            at: span
                        )
                        continue
                    }
                    if !isAssignable(from: argTy, to: wanted) {
                        diagnostics.error(
                            .typeMismatch,
                            "type `\(types.format(argTy, symbols: symbols))` does not meet the bound `\(types.format(wanted, symbols: symbols))`",
                            at: span
                        )
                    }
                    continue
                }
                if case .nominal(let protoSym, _) = types[b] {
                    checkPins(of: argTy, against: b, at: span)
                    let wanted = rules.substitute(b, with: subst)
                    if rules.conforms(argTy, to: protoSym, typeParamBounds: typeParamBounds),
                       !rules.matchesProtocolArguments(argTy, wanted, typeParamBounds: typeParamBounds) {
                        diagnostics.error(
                            .typeMismatch,
                            "type `\(types.format(argTy, symbols: symbols))` does not conform to `\(types.format(wanted, symbols: symbols))`",
                            at: span
                        )
                    } else if !rules.conforms(argTy, to: protoSym, typeParamBounds: typeParamBounds) {
                        diagnostics.error(
                            .typeMismatch,
                            "type `\(types.format(argTy, symbols: symbols))` does not conform to protocol `\(symbols.name(of: protoSym))`",
                            at: span
                        )
                    }
                }
            }
        }
    }

    func collectBrandSymbols(in typeIDs: [TypeID]) -> [SymbolID] {
        var result: [SymbolID] = []
        func walk(_ ty: TypeID) {
            switch types[ty] {
            case .typeParam(let sym):
                if case .genericTypeParam(_, let isBrand) = symbols[sym], isBrand {
                    result.append(sym)
                }
            case .nominal(_, let args):
                for a in args { if case .type(let t) = a { walk(t) } }
            case .array(let e, _): walk(e)
            case .optional(let i): walk(i)
            case .tuple(let es): es.forEach(walk)
            case .errorSet(let es):
                es.forEach(walk)
        case .function(_, _, _, _, let ps, let cs, let th, let r):
                ps.forEach { walk($0.type) }
                cs.map(\.cap).forEach(walk)
                if let th { walk(th) }
                walk(r)
            default: break
            }
        }
        typeIDs.forEach(walk)
        return result
    }

    func typeContainsAnySymbol(_ ty: TypeID, in set: Set<SymbolID>) -> Bool {
        switch types[ty] {
        case .typeParam(let sym): return set.contains(sym)
        case .assocType(let base, _, _): return typeContainsAnySymbol(base, in: set)
        case .nominal(_, let args):
            return args.contains { arg in
                switch arg {
                case .type(let t): return typeContainsAnySymbol(t, in: set)
                case .const(let c): return c.mentions(set)
                case .row(let r): return r.contains { typeContainsAnySymbol($0.cap, in: set) }
                case .errors(let es): return es.contains { typeContainsAnySymbol($0, in: set) }
                case .pin(_, .type(let t)): return typeContainsAnySymbol(t, in: set)
                case .pin(_, .errors(let es)): return es.contains { typeContainsAnySymbol($0, in: set) }
                case .pin(_, .row(let r)): return r.contains { typeContainsAnySymbol($0.cap, in: set) }
                case .pin: return false
                }
            }
        case .array(let e, let c):
            if c.mentions(set) { return true }
            return typeContainsAnySymbol(e, in: set)
        case .optional(let i): return typeContainsAnySymbol(i, in: set)
        case .tuple(let es): return es.contains { typeContainsAnySymbol($0, in: set) }
        case .errorSet(let es): return es.contains { typeContainsAnySymbol($0, in: set) }
        case .function(_, _, _, _, let ps, let cs, let th, let r):
            return ps.contains { typeContainsAnySymbol($0.type, in: set) }
                || cs.contains { typeContainsAnySymbol($0.cap, in: set) }
                || (th.map { typeContainsAnySymbol($0, in: set) } ?? false)
                || typeContainsAnySymbol(r, in: set)
        default: return false
        }
    }
}

/// The text of an `asm` template, without quotes and with escapes read.
public func templateText(_ written: String) -> String {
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
