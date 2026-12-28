import Foundation
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax

/// Result of running Phase 4 (`VestraComptime`) over a `TypedProgram`.
public struct ComptimeResult: Sendable {
    public let evaluatedConsts: [SymbolID: ComptimeValue]
    public let expandedDerives: [ExpandedDerive]

    public init(evaluatedConsts: [SymbolID: ComptimeValue], expandedDerives: [ExpandedDerive]) {
        self.evaluatedConsts = evaluatedConsts
        self.expandedDerives = expandedDerives
    }
}

/// Record of a `derive(P) for T` expansion validated by `VestraComptime` (§10).
public struct ExpandedDerive: Equatable, Sendable {
    public let targetType: TypeID
    public let protocolSym: SymbolID
    public let methodNames: [String]
    public let fieldNames: [String]
    public let span: SourceSpan

    public init(targetType: TypeID, protocolSym: SymbolID, methodNames: [String], fieldNames: [String], span: SourceSpan) {
        self.targetType = targetType
        self.protocolSym = protocolSym
        self.methodNames = methodNames
        self.fieldNames = fieldNames
        self.span = span
    }
}

/// Deterministic, sandboxed compile-time interpreter & reflection engine (§10).
public final class ComptimeEvaluator {
    public let program: TypedProgram
    public let layout: TargetLayout
    public let diagnostics: DiagnosticEngine
    public let stepBudget: Int
    public let cfgProfile: String
    public let cfgFeatures: Set<String>
    public let cfgOptions: [String: String]
    private var checkedTypes: Set<TypeID> = []
    /// That of the evaluation under way: the package it is written in sets it (§13.2).
    private var budget = 0

    private func startSteps(in file: FileID) {
        steps = 0
        budget = program.build.packages[file]?.comptimeSteps ?? stepBudget
    }

    private var steps: Int = 0
    /// Each call nests the interpreter, so how deep calls go is bounded before
    /// the compiler's own stack is.
    public var maxCallDepth = 2000
    private var callDepth = 0
    private var constCache: [SymbolID: ComptimeValue] = [:]
    private var constEvaluating: Set<SymbolID> = []
    private var expandedDerives: [ExpandedDerive] = []

    private enum EvalSignal: Error {
        case returnValue(ComptimeValue)
        case breakLoop(label: String?)
        case continueLoop(label: String?)
        case fail(tag: DiagnosticTag, message: String, span: SourceSpan)
    }

    private final class EvalFrame {
        let fileID: FileID
        let ast: SourceFileAST
        let moduleID: ModuleID
        var locals: [[String: ComptimeValue]]
        var typeSubst: [SymbolID: TypeArg]
        var selfType: TypeID?
        var instantiationLabel: String?

        init(
            fileID: FileID,
            ast: SourceFileAST,
            moduleID: ModuleID,
            typeSubst: [SymbolID: TypeArg] = [:],
            selfType: TypeID? = nil,
            instantiationLabel: String? = nil
        ) {
            self.fileID = fileID
            self.ast = ast
            self.moduleID = moduleID
            self.locals = [[:]]
            self.typeSubst = typeSubst
            self.selfType = selfType
            self.instantiationLabel = instantiationLabel
        }

        func pushScope() { locals.append([:]) }
        func popScope() { if locals.count > 1 { locals.removeLast() } }

        func bind(_ name: String, _ value: ComptimeValue) {
            locals[locals.count - 1][name] = value
        }

        func lookup(_ name: String) -> ComptimeValue? {
            for scope in locals.reversed() {
                if let v = scope[name] { return v }
            }
            return nil
        }

        func assign(_ name: String, _ value: ComptimeValue) -> Bool {
            for i in stride(from: locals.count - 1, through: 0, by: -1) {
                if locals[i][name] != nil {
                    locals[i][name] = value
                    return true
                }
            }
            return false
        }
    }

    public init(
        program: TypedProgram,
        diagnostics: DiagnosticEngine,
        stepBudget: Int = 1_000_000,
        cfgProfile: String? = nil,
        cfgFeatures: Set<String>? = nil,
        cfgOptions: [String: String]? = nil
    ) {
        self.program = program
        self.layout = TargetLayout(program: program)
        self.diagnostics = diagnostics
        self.stepBudget = stepBudget
        self.cfgProfile = cfgProfile ?? program.build.profile
        self.cfgFeatures = cfgFeatures ?? program.build.features
        self.cfgOptions = cfgOptions ?? program.build.options
    }

    /// Runs all Phase 4 compile-time checks, layout validations, assertions, and derive expansions.
    @discardableResult
    public func runAll() -> ComptimeResult {
        // 1. Validate @repr and @bits layout attributes on all user declarations.
        layout.validateAllDeclarations(diagnostics: diagnostics)

        // 2. Evaluate module-scope `const` declarations.
        for fileID in program.fileOrder {
            guard let ast = program.asts[fileID] else { continue }
            for declID in ast.declarations {
                if case .const = ast.arena[declID].kind,
                   let symID = program.declSymbols[fileID]?[declID]
                {
                    _ = evaluateConst(symID: symID)
                }
            }
        }

        // 3. Evaluate module-scope `comptime { ... }` blocks (e.g., E15).
        for fileID in program.fileOrder {
            guard let ast = program.asts[fileID],
                  let modID = program.fileModules[fileID] else { continue }
            for declID in ast.declarations {
                if case .comptimeBlock(let block) = ast.arena[declID].kind {
                    runTopLevelComptimeBlock(
                        block,
                        fileID: fileID,
                        ast: ast,
                        moduleID: modID,
                        typeSubst: [:],
                        selfType: nil,
                        instantiationLabel: nil
                    )
                }
            }
        }

        // 4. Evaluate `comptime { ... }` blocks inside non-generic functions and methods.
        for fileID in program.fileOrder {
            guard let ast = program.asts[fileID],
                  let modID = program.fileModules[fileID] else { continue }
            for declID in ast.declarations {
                collectAndRunNonGenericComptimeBlocks(declID: declID, fileID: fileID, ast: ast, moduleID: modID)
            }
        }

        for obligation in program.predicateObligations {
            checkPredicates([obligation.predicate], in: obligation.file,
                            typeSubst: obligation.values.mapValues { .const($0) }, at: obligation.span)
        }

        checkTypePredicates()

        // 5. Evaluate `comptime { ... }` blocks inside every concrete generic instantiation (e.g., E11, E14).
        var seenInstantiations: Set<String> = []
        // A generic body instantiates what it calls with its own arguments, so those follow.
        var pending = program.genericInstantiations.map { (inst: $0, depth: 0) }
        var next = 0
        while next < pending.count {
            let (inst, depth) = pending[next]
            next += 1
            guard case .func(let fSym) = program.symbols[inst.symbol],
                  let (declFileID, declID) = program.symbolDecls[inst.symbol],
                  let ast = program.asts[declFileID],
                  case .function(let fnDecl) = ast.arena[declID].kind,
                  let body = fnDecl.body else { continue }

            let key = "\(inst.symbol.rawValue):\(inst.ownerArgs):\(inst.typeArgs)"
            if !seenInstantiations.insert(key).inserted { continue }

            var subst: [SymbolID: TypeArg] = [:]
            var selfTy: TypeID? = nil
            if let owner = fSym.ownerType {
                switch program.symbols[owner] {
                case .struct(let s):
                    subst.merge(program.rules.buildSubstitution(params: s.genericParams, args: inst.ownerArgs)) { _, n in n }
                    selfTy = program.types.intern(.nominal(owner, inst.ownerArgs))
                case .enum(let e):
                    subst.merge(program.rules.buildSubstitution(params: e.genericParams, args: inst.ownerArgs)) { _, n in n }
                    selfTy = program.types.intern(.nominal(owner, inst.ownerArgs))
                default:
                    break
                }
            }
            subst.merge(program.rules.buildSubstitution(params: fSym.genericParams, args: inst.typeArgs)) { _, n in n }
            checkPredicates(fSym.wherePredicates, in: declFileID, typeSubst: subst, at: inst.span)
            for type in typesWithin(fnDecl.span, of: declFileID, ast: ast) + fSym.params.map(\.type) + [fSym.returnType] {
                checkType(program.rules.substitute(type, with: subst), at: inst.span)
            }

            // The bound stops a function that instantiates itself at ever larger types.
            if depth < 32 {
                for call in program.genericCalls
                where call.span.fileID == fnDecl.span.fileID && fnDecl.span.start <= call.span.start && call.span.end <= fnDecl.span.end {
                    let arguments = call.arguments.mapValues { program.rules.substitute(argument: $0, with: subst) }
                    guard arguments.values.allSatisfy({ program.rules.isFixed($0) }),
                          case .func(let callee) = program.symbols[call.callee] else { continue }
                    var ownerParams: [GenericParamInfo] = []
                    if let owner = callee.ownerType {
                        if case .struct(let s) = program.symbols[owner] { ownerParams = s.genericParams }
                        if case .enum(let e) = program.symbols[owner] { ownerParams = e.genericParams }
                    }
                    let typeArgs = callee.genericParams.compactMap { arguments[$0.symbol] }
                    let ownerArgs = ownerParams.compactMap { arguments[$0.symbol] }
                    guard typeArgs.count == callee.genericParams.count, ownerArgs.count == ownerParams.count else { continue }
                    pending.append((GenericInstantiation(symbol: call.callee, typeArgs: typeArgs, ownerArgs: ownerArgs, span: inst.span), depth + 1))
                }
            }

            let argDesc = inst.typeArgs.map { formatTypeArg($0) }.joined(separator: ", ")
            let label = "\(fSym.name)[\(argDesc)]"
            let blocks = collectComptimeBlocks(in: body, ast: ast)
            for block in blocks {
                runTopLevelComptimeBlock(
                    block,
                    fileID: declFileID,
                    ast: ast,
                    moduleID: fSym.declModuleID,
                    typeSubst: subst,
                    selfType: selfTy,
                    instantiationLabel: label,
                    reportSpanOverride: inst.span
                )
            }
        }

        // 6. Evaluate protocol `comptime { ... }` conformance requirements (§7.3, §10).
        // Those of a generic target run with its instantiations, in `checkType`.
        for check in program.protocolComptimeChecks where program.rules.isFixed(.type(check.targetType)) {
            runRequirements(check, of: check.targetType, at: check.span)
        }

        // 7. Expand & validate `derive(P) for T` declarations (§10).
        expandDerives()

        return ComptimeResult(evaluatedConsts: constCache, expandedDerives: expandedDerives)
    }

    // MARK: - Top-Level Entry Helpers

    private func collectAndRunNonGenericComptimeBlocks(
        declID: DeclID,
        fileID: FileID,
        ast: SourceFileAST,
        moduleID: ModuleID
    ) {
        switch ast.arena[declID].kind {
        case .function(let fn):
            if fn.generics.isEmpty, let body = fn.body {
                for block in collectComptimeBlocks(in: body, ast: ast) {
                    runTopLevelComptimeBlock(block, fileID: fileID, ast: ast, moduleID: moduleID, typeSubst: [:], selfType: nil, instantiationLabel: fn.name)
                }
            }
        case .struct(let s):
            guard s.generics.isEmpty, let symID = program.declSymbols[fileID]?[declID] else { return }
            let selfTy = program.types.intern(.nominal(symID, []))
            for m in s.members {
                if case .decl(let mDeclID) = m, case .function(let fn) = ast.arena[mDeclID].kind, fn.generics.isEmpty, let body = fn.body {
                    for block in collectComptimeBlocks(in: body, ast: ast) {
                        runTopLevelComptimeBlock(block, fileID: fileID, ast: ast, moduleID: moduleID, typeSubst: [:], selfType: selfTy, instantiationLabel: "\(s.name).\(fn.name)")
                    }
                }
            }
        case .enum(let e):
            guard e.generics.isEmpty, let symID = program.declSymbols[fileID]?[declID] else { return }
            let selfTy = program.types.intern(.nominal(symID, []))
            for m in e.members {
                if case .decl(let mDeclID) = m, case .function(let fn) = ast.arena[mDeclID].kind, fn.generics.isEmpty, let body = fn.body {
                    for block in collectComptimeBlocks(in: body, ast: ast) {
                        runTopLevelComptimeBlock(block, fileID: fileID, ast: ast, moduleID: moduleID, typeSubst: [:], selfType: selfTy, instantiationLabel: "\(e.name).\(fn.name)")
                    }
                }
            }
        case .extension(let ext):
            // Run non-generic extension method comptime blocks
            if case .named(_, let gargs) = ast.arena[ext.targetType].kind, gargs.isEmpty {
                for m in ext.members {
                    if case .decl(let mDeclID) = m, case .function(let fn) = ast.arena[mDeclID].kind, fn.generics.isEmpty, let body = fn.body {
                        for block in collectComptimeBlocks(in: body, ast: ast) {
                            runTopLevelComptimeBlock(block, fileID: fileID, ast: ast, moduleID: moduleID, typeSubst: [:], selfType: nil, instantiationLabel: fn.name)
                        }
                    }
                }
            }
        default:
            break
        }
    }

    private func collectComptimeBlocks(in block: Block, ast: SourceFileAST) -> [Block] {
        var found: [Block] = []
        for stmtID in block.statements {
            switch ast.arena[stmtID].kind {
            case .expr(let eID):
                collectComptimeBlocks(inExpr: eID, ast: ast, into: &found)
            case .binding(_, _, _, let val):
                collectComptimeBlocks(inExpr: val, ast: ast, into: &found)
            case .discard(let eID):
                collectComptimeBlocks(inExpr: eID, ast: ast, into: &found)
            case .return(let eID):
                if let eID { collectComptimeBlocks(inExpr: eID, ast: ast, into: &found) }
            case .for(_, _, _, let iter, let body):
                collectComptimeBlocks(inExpr: iter, ast: ast, into: &found)
                found.append(contentsOf: collectComptimeBlocks(in: body, ast: ast))
            case .while(_, let cond, let body):
                switch cond {
                case .expr(let e): collectComptimeBlocks(inExpr: e, ast: ast, into: &found)
                case .let(_, _, let s): collectComptimeBlocks(inExpr: s, ast: ast, into: &found)
                }
                found.append(contentsOf: collectComptimeBlocks(in: body, ast: ast))
            case .with(_, let body, _):
                found.append(contentsOf: collectComptimeBlocks(in: body, ast: ast))
            case .assign(_, _, let rhs):
                collectComptimeBlocks(inExpr: rhs, ast: ast, into: &found)
            default:
                break
            }
        }
        return found
    }

    private func collectComptimeBlocks(inExpr exprID: ExprID, ast: SourceFileAST, into found: inout [Block]) {
        switch ast.arena[exprID].kind {
        case .comptimeBlock(let b):
            found.append(b)
        case .if(let cond, let thenB, let elseBr):
            switch cond {
            case .expr(let e): collectComptimeBlocks(inExpr: e, ast: ast, into: &found)
            case .let(_, _, let s): collectComptimeBlocks(inExpr: s, ast: ast, into: &found)
            }
            found.append(contentsOf: collectComptimeBlocks(in: thenB, ast: ast))
            if case .block(let eb) = elseBr { found.append(contentsOf: collectComptimeBlocks(in: eb, ast: ast)) }
            if case .expr(let ee) = elseBr { collectComptimeBlocks(inExpr: ee, ast: ast, into: &found) }
        case .match(_, let scrut, let arms):
            collectComptimeBlocks(inExpr: scrut, ast: ast, into: &found)
            for arm in arms {
                switch arm.body {
                case .block(let b): found.append(contentsOf: collectComptimeBlocks(in: b, ast: ast))
                case .stmt(let s):
                    if case .expr(let e) = ast.arena[s].kind { collectComptimeBlocks(inExpr: e, ast: ast, into: &found) }
                }
            }
        case .do(let body, let catches):
            found.append(contentsOf: collectComptimeBlocks(in: body, ast: ast))
            for c in catches { found.append(contentsOf: collectComptimeBlocks(in: c.body, ast: ast)) }
        default:
            break
        }
    }

    /// The `where` of every concrete type the program writes or builds (§7.2).
    private func runRequirements(_ check: ProtocolComptimeCheck, of type: TypeID, at span: SourceSpan) {
        guard case .protocol(let proto) = program.symbols[check.protocolSym] else { return }
        for req in proto.comptimeRequirements {
            guard let ast = program.asts[req.fileID],
                  let modID = program.fileModules[req.fileID] else { continue }
            let label = "conformance of `\(program.types.format(type, symbols: program.symbols))` to `\(proto.name)`"
            runTopLevelComptimeBlock(
                req.block,
                fileID: req.fileID,
                ast: ast,
                moduleID: modID,
                typeSubst: [:],
                selfType: type,
                instantiationLabel: label,
                reportSpanOverride: span
            )
        }
    }

    private func checkTypePredicates() {
        for fileID in program.fileOrder {
            guard let ast = program.asts[fileID], let types = program.exprTypes[fileID] else { continue }
            for (expr, type) in types.sorted(by: { $0.key.rawValue < $1.key.rawValue }) {
                checkType(type, at: ast.arena[expr].span)
            }
        }
        for symbol in program.symbols.symbols {
            switch symbol {
            case .func(let f) where !f.isBuiltin:
                for type in f.params.map(\.type) + [f.returnType] { checkType(type, at: f.span) }
            case .struct(let s):
                for field in s.fields { checkType(field.type, at: field.span) }
            case .enum(let e):
                for one in e.cases { for payload in one.payloads { checkType(payload.type, at: one.span) } }
            default:
                break
            }
        }
    }

    private func typesWithin(_ span: SourceSpan, of file: FileID, ast: SourceFileAST) -> [TypeID] {
        (program.exprTypes[file] ?? [:]).sorted { $0.key.rawValue < $1.key.rawValue }.compactMap { expr, type in
            let at = ast.arena[expr].span
            return span.start <= at.start && at.end <= span.end ? type : nil
        }
    }

    /// The predicates of `type`, and of what it holds under its arguments.
    private func checkType(_ type: TypeID, at span: SourceSpan, depth: Int = 0) {
        // The bound stops a type that holds ever larger instantiations of itself.
        guard depth < 32, !checkedTypes.contains(type) else { return }
        switch program.types[type] {
        case .array(let element, let count):
            // A length worked out from `const` parameters is known only here.
            if count == .unevaluated("overflow") || (count.asInt ?? 0) < 0,
               !diagnostics.diagnostics.contains(where: { $0.primarySpan == span }) {
                diagnostics.error(.typeMismatch, "an array length here is negative or does not fit (§11)", at: span)
            }
            checkType(element, at: span, depth: depth + 1)
        case .optional(let inner): checkType(inner, at: span, depth: depth + 1)
        case .tuple(let elements): for element in elements { checkType(element, at: span, depth: depth + 1) }
        case .nominal(let symbol, let args):
            guard args.allSatisfy({ program.rules.isFixed($0) }) else { return }
            checkedTypes.insert(type)
            for case .type(let argument) in args { checkType(argument, at: span, depth: depth + 1) }
            let params: [GenericParamInfo], predicates: [ExprID], file: FileID, held: [TypeID]
            switch program.symbols[symbol] {
            case .struct(let s):
                (params, predicates, file, held) = (s.genericParams, s.wherePredicates, s.declFileID, s.fields.map(\.type))
            case .enum(let e):
                (params, predicates, file, held) = (e.genericParams, e.wherePredicates, e.declFileID, e.cases.flatMap { $0.payloads.map(\.type) })
            default:
                return
            }
            let subst = program.rules.buildSubstitution(params: params, args: args)
            checkPredicates(predicates, in: file, typeSubst: subst, at: span)
            // §7.3: each instantiation that conforms is a conformance.
            for check in program.protocolComptimeChecks where !program.rules.isFixed(.type(check.targetType)) {
                guard case .nominal(symbol, _) = program.types[check.targetType],
                      program.rules.conforms(type, to: check.protocolSym) else { continue }
                runRequirements(check, of: type, at: span)
            }
            for type in held { checkType(program.rules.substitute(type, with: subst), at: span, depth: depth + 1) }
        default:
            break
        }
    }

    /// `where` predicates, for one instantiation (§7.2).
    private func checkPredicates(_ predicates: [ExprID], in file: FileID, typeSubst: [SymbolID: TypeArg], at span: SourceSpan) {
        guard !predicates.isEmpty, let ast = program.asts[file], let moduleID = program.fileModules[file] else { return }
        for predicate in predicates {
            startSteps(in: file)
            let frame = EvalFrame(
                fileID: file, ast: ast, moduleID: moduleID, typeSubst: typeSubst, selfType: nil, instantiationLabel: nil)
            do {
                guard case .bool(false) = try evalExpr(predicate, frame: frame, expectedType: program.types.boolType),
                      !diagnostics.diagnostics.contains(where: { $0.primarySpan == span }) else { continue }
                diagnostics.error(.typeMismatch, "these arguments do not satisfy the `where` clause (§7.2)", at: span)
            } catch EvalSignal.fail(let tag, let message, let inner) {
                diagnostics.error(tag, message, at: span, labels: [DiagnosticLabel(span: inner, message: "evaluated here")])
            } catch {
                // Unexpected control flow in a predicate
            }
        }
    }

    private func runTopLevelComptimeBlock(
        _ block: Block,
        fileID: FileID,
        ast: SourceFileAST,
        moduleID: ModuleID,
        typeSubst: [SymbolID: TypeArg],
        selfType: TypeID?,
        instantiationLabel: String?,
        reportSpanOverride: SourceSpan? = nil
    ) {
        startSteps(in: fileID)
        let frame = EvalFrame(
            fileID: fileID,
            ast: ast,
            moduleID: moduleID,
            typeSubst: typeSubst,
            selfType: selfType,
            instantiationLabel: instantiationLabel
        )
        do {
            _ = try evalBlock(block, frame: frame)
        } catch EvalSignal.fail(let tag, let message, let span) {
            let primary = reportSpanOverride ?? span
            var labels: [DiagnosticLabel] = []
            if let override = reportSpanOverride, override != span {
                labels.append(DiagnosticLabel(span: span, message: "assertion failed here"))
            }
            labels.append(DiagnosticLabel(span: block.span, message: "evaluated here"))
            diagnostics.error(tag, message, at: primary, labels: labels)
        } catch {
            // Unexpected control flow at top level
        }
    }

    /// Which way the `if` or `match` after a `comptime` goes in one instantiation:
    /// 0 for `then`, 1 for `else`, or the arm. `nil` if it cannot be told.
    public func evaluateChoice(of expr: ExprID, in fileID: FileID, typeSubst: [SymbolID: TypeArg]) -> Int? {
        guard let ast = program.asts[fileID], let module = program.fileModules[fileID] else { return nil }
        startSteps(in: fileID)
        let frame = EvalFrame(fileID: fileID, ast: ast, moduleID: module, typeSubst: typeSubst)
        switch ast.arena[expr].kind {
        case .if(.expr(let condition), _, _):
            guard case .bool(let value)? = try? evalExpr(condition, frame: frame, expectedType: program.types.boolType) else { return nil }
            return value ? 0 : 1
        case .match(_, let scrutinee, let arms):
            guard let value = try? evalExpr(scrutinee, frame: frame, expectedType: nil) else { return nil }
            for (index, arm) in arms.enumerated() {
                if arm.guardExpr != nil { return nil }
                if arm.isDefault || (try? arm.patterns.contains(where: { try matchPattern($0, against: value, frame: frame, bindVariables: false) })) == true {
                    return index
                }
            }
            return nil
        default:
            return nil
        }
    }

    /// The value of an integer expression written in a file, such as an array length.
    public func evaluateInteger(_ expr: ExprID, in fileID: FileID) -> Int64? {
        guard let ast = program.asts[fileID], let module = program.fileModules[fileID] else { return nil }
        startSteps(in: fileID)
        let frame = EvalFrame(fileID: fileID, ast: ast, moduleID: module)
        guard case .int(let value)? = try? evalExpr(expr, frame: frame, expectedType: nil),
              value.hi == (value.isNegative ? UInt64.max : 0) else { return nil }
        return Int64(bitPattern: value.lo)
    }

    /// What a `static`'s initializer writes into it (§4.3).
    public func evaluateValue(_ expr: ExprID, in fileID: FileID, expected: TypeID) -> ComptimeValue? {
        guard let ast = program.asts[fileID], let module = program.fileModules[fileID] else { return nil }
        startSteps(in: fileID)
        let frame = EvalFrame(fileID: fileID, ast: ast, moduleID: module)
        do {
            return try evalExpr(expr, frame: frame, expectedType: expected)
        } catch EvalSignal.fail(let tag, let message, let span) {
            diagnostics.error(tag, message, at: span)
            return nil
        } catch {
            return nil
        }
    }

    /// Evaluates and memoizes a `const` declaration.
    public func evaluateConst(symID: SymbolID) -> ComptimeValue? {
        if let cached = constCache[symID] { return cached }
        guard case .const(let cSym) = program.symbols[symID] else { return nil }
        if constEvaluating.contains(symID) {
            diagnostics.error(.comptimeAssert, "cyclic `const` evaluation involving `\(cSym.name)`", at: cSym.span)
            return nil
        }
        guard let (fileID, declID) = program.symbolDecls[symID],
              let ast = program.asts[fileID],
              case .const(let cDecl) = ast.arena[declID].kind else {
            // Fallback to simple ConstArgValue if no AST decl (e.g., built-in `cfg`).
            if cSym.name == "cfg" {
                constCache[symID] = .cfgValue
                return .cfgValue
            }
            if let simple = cSym.value {
                let v = constArgToValue(simple, expectedType: cSym.type)
                constCache[symID] = v
                return v
            }
            return nil
        }

        constEvaluating.insert(symID)
        defer { constEvaluating.remove(symID) }

        let savedSteps = steps, savedBudget = budget
        startSteps(in: cSym.declFileID)
        let frame = EvalFrame(fileID: fileID, ast: ast, moduleID: cSym.declModuleID)
        defer { steps = savedSteps; budget = savedBudget }
        do {
            let val = try evalExpr(cDecl.value, frame: frame, expectedType: cSym.type)
            constCache[symID] = val
            return val
        } catch EvalSignal.fail(let tag, let msg, let span) {
            diagnostics.error(tag, msg, at: span, labels: [DiagnosticLabel(span: cSym.span, message: "evaluated here")])
            return nil
        } catch {
            return nil
        }
    }

    // MARK: - Step Budget

    private func tick(at span: SourceSpan, frame: EvalFrame) throws {
        steps += 1
        if steps > budget {
            let ctx = frame.instantiationLabel.map { " in `\($0)`" } ?? ""
            throw EvalSignal.fail(
                tag: .comptimeAssert,
                message: "comptime evaluation\(ctx) exceeded step budget of \(budget) steps (§10)",
                span: span
            )
        }
    }

    // MARK: - Block & Statement Evaluation

    private func evalBlock(_ block: Block, frame: EvalFrame) throws -> ComptimeValue {
        frame.pushScope()
        defer { frame.popScope() }
        var last: ComptimeValue = .unit
        for stmtID in block.statements {
            last = try evalStmt(stmtID, frame: frame)
        }
        return last
    }

    private func evalStmt(_ stmtID: StmtID, frame: EvalFrame) throws -> ComptimeValue {
        let node = frame.ast.arena[stmtID]
        try tick(at: node.span, frame: frame)

        switch node.kind {
        case .binding(_, let pat, _, let valueExpr):
            let expTy = program.exprTypes[frame.fileID]?[valueExpr].map { substitute($0, frame: frame) }
            let val = try evalExpr(valueExpr, frame: frame, expectedType: expTy)
            guard try matchPattern(pat, against: val, frame: frame, bindVariables: true) else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "irrefutable binding pattern failed at compile time", span: node.span)
            }
            return .unit

        case .expr(let exprID):
            return try evalExpr(exprID, frame: frame, expectedType: nil)

        case .discard(let exprID):
            _ = try evalExpr(exprID, frame: frame, expectedType: nil)
            return .unit

        case .return(let exprID):
            let v: ComptimeValue
            if let exprID {
                let expTy = program.exprTypes[frame.fileID]?[exprID].map { substitute($0, frame: frame) }
                v = try evalExpr(exprID, frame: frame, expectedType: expTy)
            } else {
                v = .unit
            }
            throw EvalSignal.returnValue(v)

        case .break(let label):
            throw EvalSignal.breakLoop(label: label)

        case .continue(let label):
            throw EvalSignal.continueLoop(label: label)

        case .while(let label, let cond, let body):
            switch cond {
            case .expr(let condExpr):
                while true {
                    try tick(at: node.span, frame: frame)
                    let condVal = try evalExpr(condExpr, frame: frame, expectedType: program.types.boolType)
                    guard case .bool(let b) = condVal else {
                        throw EvalSignal.fail(tag: .comptimeAssert, message: "`while` condition did not evaluate to `Bool`", span: frame.ast.arena[condExpr].span)
                    }
                    if !b { break }
                    do {
                        _ = try evalBlock(body, frame: frame)
                    } catch EvalSignal.breakLoop(let bLabel) {
                        if bLabel == nil || bLabel == label { break }
                        throw EvalSignal.breakLoop(label: bLabel)
                    } catch EvalSignal.continueLoop(let cLabel) {
                        if cLabel == nil || cLabel == label { continue }
                        throw EvalSignal.continueLoop(label: cLabel)
                    }
                }
            case .let(let pat, _, let scrutExpr):
                while true {
                    try tick(at: node.span, frame: frame)
                    let scrutVal = try evalExpr(scrutExpr, frame: frame, expectedType: nil)
                    frame.pushScope()
                    let matched = try matchPattern(pat, against: scrutVal, frame: frame, bindVariables: true)
                    if !matched {
                        frame.popScope()
                        break
                    }
                    do {
                        _ = try evalBlock(body, frame: frame)
                        frame.popScope()
                    } catch EvalSignal.breakLoop(let bLabel) {
                        frame.popScope()
                        if bLabel == nil || bLabel == label { break }
                        throw EvalSignal.breakLoop(label: bLabel)
                    } catch EvalSignal.continueLoop(let cLabel) {
                        frame.popScope()
                        if cLabel == nil || cLabel == label { continue }
                        throw EvalSignal.continueLoop(label: cLabel)
                    }
                }
            }
            return .unit

        case .for(let label, let pat, _, let iterExpr, let body):
            let iterVal = try evalExpr(iterExpr, frame: frame, expectedType: nil)
            let elements: [ComptimeValue]
            switch iterVal {
            case .array(_, let elems):
                elements = elems
            case .range(let start, let end, let inclusive):
                var items: [ComptimeValue] = []
                var cur = start
                let one = TargetInt(signed: 1, kind: start.kind, pointerBits: layout.target.pointerBits)
                while inclusive ? (cur.compare(to: end) <= 0) : (cur.compare(to: end) < 0) {
                    try tick(at: node.span, frame: frame)
                    items.append(.int(cur))
                    guard let next = cur.adding(one, wrapping: false, pointerBits: layout.target.pointerBits) else { break }
                    cur = next
                }
                elements = items
            default:
                throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot iterate over value in `comptime` `for` loop", span: frame.ast.arena[iterExpr].span)
            }

            for elem in elements {
                try tick(at: node.span, frame: frame)
                frame.pushScope()
                guard try matchPattern(pat, against: elem, frame: frame, bindVariables: true) else {
                    frame.popScope()
                    continue
                }
                do {
                    _ = try evalBlock(body, frame: frame)
                    frame.popScope()
                } catch EvalSignal.breakLoop(let bLabel) {
                    frame.popScope()
                    if bLabel == nil || bLabel == label { break }
                    throw EvalSignal.breakLoop(label: bLabel)
                } catch EvalSignal.continueLoop(let cLabel) {
                    frame.popScope()
                    if cLabel == nil || cLabel == label { continue }
                    throw EvalSignal.continueLoop(label: cLabel)
                }
            }
            return .unit

        case .assign(let lhsExpr, let op, let rhsExpr):
            let rhsVal = try evalExpr(rhsExpr, frame: frame, expectedType: nil)
            try assignLValue(lhsExpr, op: op, rhs: rhsVal, frame: frame, span: node.span)
            return .unit

        case .with, .asm, .defer, .declare:
            throw EvalSignal.fail(tag: .comptimeAssert, message: "statement is not permitted in `comptime` evaluation (§10)", span: node.span)
        }
    }

    // MARK: - LValue Assignment

    private func assignLValue(
        _ lhsExpr: ExprID,
        op: AssignOp,
        rhs: ComptimeValue,
        frame: EvalFrame,
        span: SourceSpan
    ) throws {
        func applyAssign(_ cur: ComptimeValue) throws -> ComptimeValue {
            switch op {
            case .assign: return rhs
            case .addAssign: return try evalBinaryOp(.add, cur, rhs, frame: frame, span: span)
            case .subAssign: return try evalBinaryOp(.sub, cur, rhs, frame: frame, span: span)
            case .mulAssign: return try evalBinaryOp(.mul, cur, rhs, frame: frame, span: span)
            case .divAssign: return try evalBinaryOp(.div, cur, rhs, frame: frame, span: span)
            case .remAssign: return try evalBinaryOp(.rem, cur, rhs, frame: frame, span: span)
            case .bitAndAssign: return try evalBinaryOp(.bitAnd, cur, rhs, frame: frame, span: span)
            case .bitOrAssign: return try evalBinaryOp(.bitOr, cur, rhs, frame: frame, span: span)
            case .bitXorAssign: return try evalBinaryOp(.bitXor, cur, rhs, frame: frame, span: span)
            case .shlAssign: return try evalBinaryOp(.shl, cur, rhs, frame: frame, span: span)
            case .shrAssign: return try evalBinaryOp(.shr, cur, rhs, frame: frame, span: span)
            }
        }

        switch frame.ast.arena[lhsExpr].kind {
        case .ident(let name):
            guard let cur = frame.lookup(name) else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot assign to unknown binding `\(name)` in `comptime`", span: span)
            }
            let updated = try applyAssign(cur)
            _ = frame.assign(name, updated)

        case .member(let baseExpr, let fieldName):
            let baseVal = try evalExpr(baseExpr, frame: frame, expectedType: nil)
            guard case .struct(let sTy, var fields) = baseVal, let cur = fields[fieldName] else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot assign to member `.\(fieldName)` in `comptime`", span: span)
            }
            fields[fieldName] = try applyAssign(cur)
            try assignLValue(baseExpr, op: .assign, rhs: .struct(typeID: sTy, fields: fields), frame: frame, span: span)

        case .bracketApply(let baseExpr, let args):
            guard let first = args.first, case .arg(let idxArg) = first.kind else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "invalid index lvalue in `comptime`", span: span)
            }
            let baseVal = try evalExpr(baseExpr, frame: frame, expectedType: nil)
            let idxVal = try evalExpr(idxArg.expr, frame: frame, expectedType: program.types.intType)
            guard case .array(let elemTy, var elems) = baseVal,
                  case .int(let ti) = idxVal, let idx = ti.asInt else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "invalid array index assignment in `comptime`", span: span)
            }
            guard idx >= 0 && idx < elems.count else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "comptime array index \(idx) out of bounds for length \(elems.count)", span: span)
            }
            elems[idx] = try applyAssign(elems[idx])
            try assignLValue(baseExpr, op: .assign, rhs: .array(elementType: elemTy, elements: elems), frame: frame, span: span)

        default:
            throw EvalSignal.fail(tag: .comptimeAssert, message: "unsupported assignment target in `comptime`", span: span)
        }
    }

    // MARK: - Expression Evaluation

    private func evalExpr(_ exprID: ExprID, frame: EvalFrame, expectedType: TypeID?) throws -> ComptimeValue {
        let node = frame.ast.arena[exprID]
        try tick(at: node.span, frame: frame)

        let exprTy = program.exprTypes[frame.fileID]?[exprID].map { substitute($0, frame: frame) }
        let targetTy = expectedType ?? exprTy

        switch node.kind {
        case .unitLiteral:
            return .unit

        case .boolLiteral(let b):
            return .bool(b)

        case .nilLiteral:
            let inner: TypeID
            if let t = targetTy, case .optional(let i) = program.types[t] { inner = i } else { inner = program.types.errorType }
            return .optional(innerType: inner, value: nil)

        case .intLiteral(let text):
            let kind = resolveIntKind(from: targetTy)
            return try parseTargetInt(text, kind: kind, span: node.span)

        case .floatLiteral(let text):
            let cleaned = text.replacingOccurrences(of: "_", with: "")
            let isF32: Bool
            if let t = targetTy, case .primitive(.float32) = program.types[t] { isF32 = true } else { isF32 = false }
            if isF32 {
                guard let f = Float(cleaned) else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "invalid Float32 literal `\(text)`", span: node.span)
                }
                return .float32(f.bitPattern)
            } else {
                guard let d = Double(cleaned) else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "invalid Float64 literal `\(text)`", span: node.span)
                }
                return .float64(d.bitPattern)
            }

        case .stringLiteral(let raw):
            return .string(decodeStringLiteral(raw))

        case .byteStringLiteral(let raw):
            let decoded = decodeStringLiteral(raw)
            let bytes = decoded.utf8.map { ComptimeValue.int(TargetInt(unsigned: UInt64($0), kind: .uint8, pointerBits: layout.target.pointerBits)) }
            return .array(elementType: program.types.uint8Type, elements: bytes)

        case .byteCharLiteral(let raw):
            let decoded = decodeStringLiteral(raw)
            let byte = decoded.utf8.first ?? 0
            return .int(TargetInt(unsigned: UInt64(byte), kind: .uint8, pointerBits: layout.target.pointerBits))

        case .selfLower:
            if let v = frame.lookup("self") { return v }
            throw EvalSignal.fail(tag: .comptimeAssert, message: "`self` is not available in this `comptime` context", span: node.span)

        case .selfUpper:
            if let st = frame.selfType { return .typeValue(st) }
            throw EvalSignal.fail(tag: .comptimeAssert, message: "`Self` is not available in this `comptime` context", span: node.span)

        case .implicitMember(let caseName):
            let ty = targetTy ?? program.types.errorType
            return .enum(typeID: ty, caseName: caseName, payloads: [])

        case .ident(let name):
            return try evalIdent(name, frame: frame, expectedType: targetTy, span: node.span)

        case .copy(let inner):
            return try evalExpr(inner, frame: frame, expectedType: targetTy)

        case .unary(let op, let operand):
            // Special case: negated int literal like `-128` for Int8!
            if op == .negate, case .intLiteral(let text) = frame.ast.arena[operand].kind {
                let kind = resolveIntKind(from: targetTy)
                return try parseTargetInt("-" + text, kind: kind, span: node.span)
            }
            let val = try evalExpr(operand, frame: frame, expectedType: targetTy)
            switch op {
            case .negate:
                switch val {
                case .int(let ti):
                    guard let neg = ti.negated(pointerBits: layout.target.pointerBits) else {
                        throw EvalSignal.fail(tag: .comptimeAssert, message: "integer overflow in unary `-`", span: node.span)
                    }
                    return .int(neg)
                case .float32(let bits):
                    return .float32((-Float(bitPattern: bits)).bitPattern)
                case .float64(let bits):
                    return .float64((-Double(bitPattern: bits)).bitPattern)
                default:
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot negate non-numeric value in `comptime`", span: node.span)
                }
            case .logicalNot:
                guard case .bool(let b) = val else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "`!` requires `Bool`", span: node.span)
                }
                return .bool(!b)
            case .bitNot:
                guard case .int(let ti) = val else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "`~` requires an integer", span: node.span)
                }
                return .int(TargetInt(lo: ~ti.lo, hi: ~ti.hi, kind: ti.kind, pointerBits: layout.target.pointerBits))
            }

        case .binary(let op, let lhsExpr, let rhsExpr):
            // Short-circuiting operators
            if op == .logicalAnd {
                let lv = try evalExpr(lhsExpr, frame: frame, expectedType: program.types.boolType)
                guard case .bool(let lb) = lv else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "`&&` requires `Bool`", span: node.span)
                }
                if !lb { return .bool(false) }
                return try evalExpr(rhsExpr, frame: frame, expectedType: program.types.boolType)
            }
            if op == .logicalOr {
                let lv = try evalExpr(lhsExpr, frame: frame, expectedType: program.types.boolType)
                guard case .bool(let lb) = lv else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "`||` requires `Bool`", span: node.span)
                }
                if lb { return .bool(true) }
                return try evalExpr(rhsExpr, frame: frame, expectedType: program.types.boolType)
            }
            if op == .nilCoalesce {
                let lv = try evalExpr(lhsExpr, frame: frame, expectedType: nil)
                if case .optional(_, let inner) = lv {
                    if let someVal = inner { return someVal.value }
                    return try evalExpr(rhsExpr, frame: frame, expectedType: targetTy)
                }
                return lv
            }

            let lhsTy = program.exprTypes[frame.fileID]?[lhsExpr].map { substitute($0, frame: frame) }
            let rhsTy = program.exprTypes[frame.fileID]?[rhsExpr].map { substitute($0, frame: frame) }
            let isCmp = (op == .eq || op == .neq || op == .lt || op == .lte || op == .gt || op == .gte)
            let unifiedOpTy: TypeID? = isCmp ? (lhsTy ?? rhsTy) : (targetTy ?? lhsTy ?? rhsTy)

            let lv = try evalExpr(lhsExpr, frame: frame, expectedType: unifiedOpTy)
            let rv = try evalExpr(rhsExpr, frame: frame, expectedType: (op == .shl || op == .shr) ? rhsTy : inferRhsType(lhsVal: lv, fallback: unifiedOpTy))
            return try evalBinaryOp(op, lv, rv, frame: frame, span: node.span)

        case .arrayLiteral(let elemExprs):
            let elemExpected: TypeID?
            if let t = targetTy, case .array(let e, _) = program.types[t] { elemExpected = e } else { elemExpected = nil }
            var elems: [ComptimeValue] = []
            elems.reserveCapacity(elemExprs.count)
            for e in elemExprs {
                elems.append(try evalExpr(e, frame: frame, expectedType: elemExpected))
            }
            let finalElemTy = elemExpected ?? (elemExprs.first.flatMap { program.exprTypes[frame.fileID]?[$0] }.map { substitute($0, frame: frame) }) ?? program.types.errorType
            return .array(elementType: finalElemTy, elements: elems)

        case .arrayRepeat(let valExpr, let countExpr):
            let elemExpected: TypeID?
            if let t = targetTy, case .array(let e, _) = program.types[t] { elemExpected = e } else { elemExpected = nil }
            let v = try evalExpr(valExpr, frame: frame, expectedType: elemExpected)
            let cVal = try evalExpr(countExpr, frame: frame, expectedType: program.types.intType)
            guard case .int(let ti) = cVal, let n = ti.asInt, n >= 0 else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "array repeat count must be a non-negative integer", span: node.span)
            }
            let finalElemTy = elemExpected ?? program.types.errorType
            return .array(elementType: finalElemTy, elements: Array(repeating: v, count: n))

        case .tuple(let exprs):
            var vals: [ComptimeValue] = []
            vals.reserveCapacity(exprs.count)
            for e in exprs {
                vals.append(try evalExpr(e, frame: frame, expectedType: nil))
            }
            return .tuple(vals)

        case .typeOf(let tyExpr):
            return .typeValue(resolveTypeExpr(tyExpr, frame: frame))

        case .closure(_, let params, let body):
            return .closure(fileID: frame.fileID, params: params, body: body)

        case .member(let baseExpr, let name):
            return try evalMemberAccess(baseExpr: baseExpr, name: name, frame: frame, span: node.span)

        case .optionalMember(let baseExpr, let name):
            let baseVal = try evalExpr(baseExpr, frame: frame, expectedType: nil)
            if case .optional(let innerTy, let opt) = baseVal {
                guard let some = opt else {
                    return .optional(innerType: innerTy, value: nil)
                }
                if case .struct(_, let fields) = some.value, let fv = fields[name] {
                    return .optional(innerType: valueType(of: fv) ?? program.types.errorType, value: Box(fv))
                }
            }
            throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot evaluate optional chaining `?.` in `comptime`", span: node.span)

        case .bracketApply(let baseExpr, let args):
            return try evalIndexOrInstantiate(baseExpr: baseExpr, args: args, frame: frame, span: node.span)

        case .call(let calleeExpr, let args):
            return try evalCall(calleeExpr: calleeExpr, args: args, frame: frame, expectedType: targetTy, span: node.span)

        case .if(let cond, let thenBlock, let elseBranch):
            switch cond {
            case .expr(let condExpr):
                let cv = try evalExpr(condExpr, frame: frame, expectedType: program.types.boolType)
                guard case .bool(let b) = cv else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "`if` condition must be `Bool`", span: frame.ast.arena[condExpr].span)
                }
                if b {
                    return try evalBlock(thenBlock, frame: frame)
                } else if let elseBranch {
                    switch elseBranch {
                    case .block(let eb): return try evalBlock(eb, frame: frame)
                    case .expr(let ee): return try evalExpr(ee, frame: frame, expectedType: targetTy)
                    }
                }
                return .unit
            case .let(let pat, _, let scrutExpr):
                let sv = try evalExpr(scrutExpr, frame: frame, expectedType: nil)
                frame.pushScope()
                if try matchPattern(pat, against: sv, frame: frame, bindVariables: true) {
                    defer { frame.popScope() }
                    return try evalBlock(thenBlock, frame: frame)
                }
                frame.popScope()
                if let elseBranch {
                    switch elseBranch {
                    case .block(let eb): return try evalBlock(eb, frame: frame)
                    case .expr(let ee): return try evalExpr(ee, frame: frame, expectedType: targetTy)
                    }
                }
                return .unit
            }

        case .match(_, let scrutExpr, let arms):
            let sv = try evalExpr(scrutExpr, frame: frame, expectedType: nil)
            for arm in arms {
                frame.pushScope()
                let matched: Bool
                if arm.isDefault {
                    matched = true
                } else {
                    matched = try arm.patterns.contains { try matchPattern($0, against: sv, frame: frame, bindVariables: true) }
                }
                if matched {
                    if let guardExpr = arm.guardExpr {
                        let gv = try evalExpr(guardExpr, frame: frame, expectedType: program.types.boolType)
                        guard case .bool(true) = gv else {
                            frame.popScope()
                            continue
                        }
                    }
                    let result: ComptimeValue
                    switch arm.body {
                    case .block(let b): result = try evalBlock(b, frame: frame)
                    case .stmt(let s): result = try evalStmt(s, frame: frame)
                    }
                    frame.popScope()
                    return result
                }
                frame.popScope()
            }
            throw EvalSignal.fail(tag: .comptimeAssert, message: "non-exhaustive `match` in `comptime`", span: node.span)

        case .comptimeBlock(let b):
            return try evalBlock(b, frame: frame)

        case .comptimeExpr(let e):
            return try evalExpr(e, frame: frame, expectedType: targetTy)

        case .forceUnwrap(let inner):
            let v = try evalExpr(inner, frame: frame, expectedType: nil)
            if case .optional(_, let opt) = v {
                guard let some = opt else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "force-unwrap (`!`) of `nil` in `comptime`", span: node.span)
                }
                return some.value
            }
            return v

        case .bitCast(let operand, let targetTyExpr):
            let v = try evalExpr(operand, frame: frame, expectedType: nil)
            let dstTy = resolveTypeExpr(targetTyExpr, frame: frame)
            return try evalBitCast(v, to: dstTy, span: node.span)

        default:
            throw EvalSignal.fail(tag: .comptimeAssert, message: "expression cannot be evaluated at compile time (§10)", span: node.span)
        }
    }

    // MARK: - Paths & Member Access & Reflection

    private func evalIdent(
        _ name: String,
        frame: EvalFrame,
        expectedType: TypeID?,
        span: SourceSpan
    ) throws -> ComptimeValue {
        if name == "cfg" { return .cfgValue }
        if let local = frame.lookup(name) { return local }
        // Check generic const parameters in active typeSubst
        for (symID, arg) in frame.typeSubst {
            if case .genericConstParam(let pName, let pTy) = program.symbols[symID], pName == name {
                if case .const(let cv) = arg {
                    return constArgToValue(cv, expectedType: pTy)
                }
            }
        }
        // Check module-level const or type
        if let sym = lookupSymbol(name: name, in: frame) {
            switch program.symbols[sym] {
            case .const:
                if let v = evaluateConst(symID: sym) { return v }
            case .struct, .enum:
                return .typeValue(program.types.intern(.nominal(sym, [])))
            default:
                break
            }
        }
        throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot resolve `\(name)` in `comptime`", span: span)
    }

    private func evalMemberAccess(
        baseExpr: ExprID,
        name: String,
        frame: EvalFrame,
        span: SourceSpan
    ) throws -> ComptimeValue {
        // Static primitive members (e.g. `UInt32.max`, `Int.bitWidth`) or imported module members (e.g. `model.CONST`)
        if case .ident(let baseName) = frame.ast.arena[baseExpr].kind {
            if let prim = PrimitiveKind(rawValue: baseName), prim.isInteger {
                switch name {
                case "min": return .int(TargetInt.minValue(kind: prim, pointerBits: layout.target.pointerBits))
                case "max": return .int(TargetInt.maxValue(kind: prim, pointerBits: layout.target.pointerBits))
                case "bitWidth":
                    return .int(TargetInt(signed: Int64(TargetInt.width(of: prim, pointerBits: layout.target.pointerBits)), kind: .int, pointerBits: layout.target.pointerBits))
                default: break
                }
            }
            if let targetMod = program.fileImports[frame.fileID]?[baseName],
               let sym = program.symbols[targetMod].members[name]
            {
                switch program.symbols[sym] {
                case .const:
                    if let v = evaluateConst(symID: sym) { return v }
                case .struct, .enum:
                    return .typeValue(program.types.intern(.nominal(sym, [])))
                default:
                    break
                }
            }
            if let sym = lookupSymbol(name: baseName, in: frame) {
                switch program.symbols[sym] {
                case .enum:
                    return .enum(typeID: program.types.intern(.nominal(sym, [])), caseName: name, payloads: [])
                case .struct(let s):
                    if let cSym = s.consts[name], let v = evaluateConst(symID: cSym) { return v }
                default:
                    break
                }
            }
        }

        let baseVal = try evalExpr(baseExpr, frame: frame, expectedType: nil)
        switch baseVal {
        case .struct(_, let fields):
            guard let v = fields[name] else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "struct value has no field `\(name)`", span: span)
            }
            return v

        case .tuple(let elems):
            guard let idx = Int(name), idx >= 0, idx < elems.count else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "invalid tuple index `.\(name)`", span: span)
            }
            return elems[idx]

        case .array(_, let elems):
            if name == "count" {
                return .int(TargetInt(signed: Int64(elems.count), kind: .int, pointerBits: layout.target.pointerBits))
            }
            throw EvalSignal.fail(tag: .comptimeAssert, message: "array has no comptime member `.\(name)`", span: span)

        case .typeValue(let ty):
            return try evalTypeReflectionMember(ty, name: name, span: span)

        case .fieldValue(_, let field):
            switch name {
            case "name": return .string(field.name)
            case "type": return .typeValue(field.type)
            case "offset", "size", "bitOffset", "bitSize":
                // A `@bits` field has only its place in bits (§10).
                if field.bitWidth != nil && (name == "offset" || name == "size") {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "`\(field.name)` is a `@bits` field: it has `.bitOffset` and `.bitSize` only", span: span)
                }
                let value: Int
                switch name {
                case "offset": value = field.offset
                case "size": value = field.size
                case "bitOffset": value = field.bitOffset ?? field.offset * 8
                default: value = field.bitWidth ?? field.size * 8
                }
                return .int(TargetInt(signed: Int64(value), kind: .int, pointerBits: layout.target.pointerBits))
            default:
                throw EvalSignal.fail(tag: .comptimeAssert, message: "`Field` has no member `.\(name)`", span: span)
            }

        case .caseValue(let ownerTy, let caseName, let fields):
            switch name {
            case "name": return .string(caseName)
            case "fields":
                let fieldTy = program.types.intern(.nominal(program.symbols.fieldSym, []))
                return .array(elementType: fieldTy, elements: fields.map { .fieldValue(ownerType: ownerTy, field: $0) })
            default:
                throw EvalSignal.fail(tag: .comptimeAssert, message: "`Case` has no member `.\(name)`", span: span)
            }

        case .cfgValue:
            return try evalCfgMember(name: name, span: span)

        case .enum(let typeID, let caseName, _) where name == "rawValue":
            guard case .nominal(let sym, _) = program.types[typeID], case .enum(let e) = program.symbols[sym],
                  let raw = e.rawType else { fallthrough }
            // A case without a value has the one after the case before it.
            var next: Int64 = 0
            for c in e.cases {
                var value = next
                switch c.rawValue {
                case .int(let v): value = v
                case .uint(let v): value = Int64(truncatingIfNeeded: v)
                default: break
                }
                if c.name == caseName { return constArgToValue(.int(value), expectedType: raw) }
                next = value &+ 1
            }
            fallthrough

        default:
            throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot access member `.\(name)` in `comptime`", span: span)
        }
    }

    /// Evaluates `.kind`, `.name`, `.size`, `.alignment`, `.fields`, `.cases`, `.element`, `.count` on `Type.of(T)` (§10).
    private func evalTypeReflectionMember(_ typeID: TypeID, name: String, span: SourceSpan) throws -> ComptimeValue {
        let ptrBits = layout.target.pointerBits
        let typeKindTy = program.types.intern(.nominal(program.symbols.typeKindSym, []))
        let fieldTy = program.types.intern(.nominal(program.symbols.fieldSym, []))
        let caseTy = program.types.intern(.nominal(program.symbols.caseSym, []))

        switch name {
        case "kind":
            let kindCase = reflectionTypeKindCase(of: typeID)
            return .enum(typeID: typeKindTy, caseName: kindCase, payloads: [])

        case "name":
            return .string(program.types.format(typeID, symbols: program.symbols))

        case "size":
            guard let l = layout.layout(of: typeID) else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "type `\(program.types.format(typeID, symbols: program.symbols))` has no compile-time size", span: span)
            }
            return .int(TargetInt(signed: Int64(l.size), kind: .int, pointerBits: ptrBits))

        case "alignment":
            guard let l = layout.layout(of: typeID) else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "type `\(program.types.format(typeID, symbols: program.symbols))` has no compile-time alignment", span: span)
            }
            return .int(TargetInt(signed: Int64(l.alignment), kind: .int, pointerBits: ptrBits))

        case "fields":
            guard let l = layout.layout(of: typeID) else {
                return .array(elementType: fieldTy, elements: [])
            }
            return .array(elementType: fieldTy, elements: l.fields.map { .fieldValue(ownerType: typeID, field: $0) })

        case "cases":
            if case .nominal(let sym, let args) = program.types[typeID] {
                if sym == program.symbols.resultSym, args.count == 2,
                   case .type(let okTy) = args[0], case .type(let errTy) = args[1]
                {
                    let okSize = layout.layout(of: okTy)?.size ?? 0
                    let errSize = layout.layout(of: errTy)?.size ?? 0
                    // `Result[T, Never]` is laid out as `T` (§9); otherwise the tag comes first.
                    let align = max(layout.layout(of: okTy)?.alignment ?? 1, layout.layout(of: errTy)?.alignment ?? 1)
                    let start = errTy == program.types.neverType ? 0 : align
                    let c1 = ComptimeValue.caseValue(ownerType: typeID, caseName: "ok", fields: [FieldLayout(name: "0", type: okTy, offset: start, size: okSize, declIndex: 0)])
                    let c2 = ComptimeValue.caseValue(ownerType: typeID, caseName: "err", fields: [FieldLayout(name: "0", type: errTy, offset: start, size: errSize, declIndex: 0)])
                    return .array(elementType: caseTy, elements: [c1, c2])
                }
                if case .enum(let e) = program.symbols[sym] {
                    let cases = e.cases.enumerated().map { (idx, c) in
                        ComptimeValue.caseValue(
                            ownerType: typeID,
                            caseName: c.name,
                            fields: layout.caseFieldsInValue(enumType: typeID, caseIndex: idx)
                        )
                    }
                    return .array(elementType: caseTy, elements: cases)
                }
            }
            return .array(elementType: caseTy, elements: [])

        case "members":
            guard case .errorSet(let members) = program.types[typeID] else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "type `\(program.types.format(typeID, symbols: program.symbols))` has no `.members`", span: span)
            }
            let typeTy = program.types.intern(.nominal(program.symbols.typeSym, []))
            return .array(elementType: typeTy, elements: members.map { .typeValue($0) })

        case "element":
            switch program.types[typeID] {
            case .array(let elem, _): return .typeValue(elem)
            case .optional(let inner): return .typeValue(inner)
            case .primitive(.str), .primitive(.strConst): return .typeValue(program.types.uint8Type)
            case .nominal(let sym, let args):
                if sym == program.symbols.ptrSym || sym == program.symbols.mutPtrSym
                    || sym == program.symbols.spanSym || sym == program.symbols.mutSpanSym
                    || sym == program.symbols.mutChunksSym || sym == program.symbols.rawCellSym || sym == program.symbols.atomicSym,
                   case .type(let elem) = args.first
                {
                    return .typeValue(elem)
                }
                throw EvalSignal.fail(tag: .comptimeAssert, message: "type `\(program.types.format(typeID, symbols: program.symbols))` has no `.element`", span: span)
            default:
                throw EvalSignal.fail(tag: .comptimeAssert, message: "type `\(program.types.format(typeID, symbols: program.symbols))` has no `.element`", span: span)
            }

        case "count":
            if case .array(_, let count) = program.types[typeID], let n = count.asInt {
                return .int(TargetInt(signed: Int64(n), kind: .int, pointerBits: ptrBits))
            }
            throw EvalSignal.fail(tag: .comptimeAssert, message: "type `\(program.types.format(typeID, symbols: program.symbols))` has no `.count`", span: span)

        default:
            throw EvalSignal.fail(tag: .comptimeAssert, message: "`Type` has no member `.\(name)`", span: span)
        }
    }

    /// Maps any `TypeID` to its exact SPEC §10 12-case `TypeKind` enum case name.
    public func reflectionTypeKindCase(of typeID: TypeID) -> String {
        program.symbols.reflectionKind(of: typeID, in: program.types)
    }

    private func evalCfgMember(name: String, span: SourceSpan) throws -> ComptimeValue {
        switch name {
        case "arch":
            return .enum(typeID: program.types.intern(.nominal(program.symbols.cfgArchSym, [])), caseName: layout.target.archName, payloads: [])
        case "os":
            return .enum(typeID: program.types.intern(.nominal(program.symbols.cfgOsSym, [])), caseName: layout.target.osName, payloads: [])
        case "endian":
            return .enum(typeID: program.types.intern(.nominal(program.symbols.cfgEndianSym, [])), caseName: layout.target.endianness.rawValue, payloads: [])
        case "pointerBits":
            return .int(TargetInt(signed: Int64(layout.target.pointerBits), kind: .int, pointerBits: layout.target.pointerBits))
        case "profile":
            return .enum(typeID: program.types.intern(.nominal(program.symbols.cfgProfileSym, [])), caseName: cfgProfile, payloads: [])
        default:
            throw EvalSignal.fail(tag: .comptimeAssert, message: "`cfg` has no member `.\(name)`", span: span)
        }
    }

    // MARK: - Indexing & Calls

    private func evalIndexOrInstantiate(
        baseExpr: ExprID,
        args: [BracketArg],
        frame: EvalFrame,
        span: SourceSpan
    ) throws -> ComptimeValue {
        guard let first = args.first, case .arg(let idxArg) = first.kind else {
            throw EvalSignal.fail(tag: .comptimeAssert, message: "unsupported bracket expression in `comptime`", span: span)
        }
        let baseVal = try evalExpr(baseExpr, frame: frame, expectedType: nil)
        let idxVal = try evalExpr(idxArg.expr, frame: frame, expectedType: nil)

        // Reflective `self[f]` field access (§10)
        if case .struct(_, let fields) = baseVal, case .fieldValue(_, let field) = idxVal {
            guard let v = fields[field.name] else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "reflective field `\(field.name)` not found on struct value", span: span)
            }
            return v
        }

        guard case .array(_, let elems) = baseVal, case .int(let ti) = idxVal, let idx = ti.asInt else {
            throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot index value in `comptime`", span: span)
        }
        guard idx >= 0 && idx < elems.count else {
            throw EvalSignal.fail(tag: .comptimeAssert, message: "comptime array index \(idx) out of bounds for length \(elems.count)", span: span)
        }
        return elems[idx]
    }

    private func evalCall(
        calleeExpr: ExprID,
        args: [CallArg],
        frame: EvalFrame,
        expectedType: TypeID?,
        span: SourceSpan
    ) throws -> ComptimeValue {
        // `embedBytes(path)` and `embedSize(path)` (§10).
        if case .ident(let name) = frame.ast.arena[calleeExpr].kind, name == "embedBytes" || name == "embedSize",
           args.count == 1, case .string(let path) = try evalExpr(args[0].expr, frame: frame, expectedType: program.types.strConstType),
           let bytes = program.embedded["\(frame.fileID.rawValue):\(path)"] {
            let bits = layout.target.pointerBits
            if name == "embedSize" { return .int(TargetInt(signed: Int64(bytes.count), kind: .int, pointerBits: bits)) }
            return .array(
                elementType: program.types.uint8Type,
                elements: bytes.map { .int(TargetInt(unsigned: UInt64($0), kind: .uint8, pointerBits: bits)) })
        }

        // 1. Built-in `assert(cond, msg?)`
        if case .ident("assert") = frame.ast.arena[calleeExpr].kind {
            guard !args.isEmpty else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "`assert` requires a condition", span: span)
            }
            let condVal = try evalExpr(args[0].expr, frame: frame, expectedType: program.types.boolType)
            guard case .bool(let ok) = condVal else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "`assert` condition did not evaluate to `Bool`", span: span)
            }
            if !ok {
                var msg = "compile-time assertion failed"
                if args.count >= 2, case .string(let s) = try evalExpr(args[1].expr, frame: frame, expectedType: program.types.strConstType) {
                    msg = s
                }
                if let label = frame.instantiationLabel {
                    msg += " (in instantiation `\(label)`)"
                }
                throw EvalSignal.fail(tag: .comptimeAssert, message: msg, span: span)
            }
            return .unit
        }

        // `Type.of(T).field("name")` is that field, or an error (§10).
        if case .member(let baseExpr, "field") = frame.ast.arena[calleeExpr].kind, args.count == 1,
           case .typeValue(let owner) = try evalExpr(baseExpr, frame: frame, expectedType: nil) {
            guard case .string(let wanted) = try evalExpr(args[0].expr, frame: frame, expectedType: program.types.strConstType),
                  let field = layout.layout(of: owner)?.fields.first(where: { $0.name == wanted }) else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "`\(program.types.format(owner, symbols: program.symbols))` has no such field", span: span)
            }
            return .fieldValue(ownerType: owner, field: field)
        }

        // 2. Built-in `Type.of(T)` (legacy call fallback if not parsed as `.typeOf`)
        if case .member(let baseExpr, let mName) = frame.ast.arena[calleeExpr].kind,
           mName == "of",
           case .ident("Type") = frame.ast.arena[baseExpr].kind
        {
            guard let firstArg = args.first else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "`Type.of` requires a type argument", span: span)
            }
            let resolvedTy = resolveExprAsType(firstArg.expr, frame: frame)
            return .typeValue(resolvedTy)
        }

        // 2b. Reflective `Self.make({ f => ... })` (§10)
        if case .member(let baseExpr, let mName) = frame.ast.arena[calleeExpr].kind,
           mName == "make",
           case .selfUpper = frame.ast.arena[baseExpr].kind,
           let selfTy = frame.selfType,
           let firstArg = args.first
        {
            let closureVal = try evalExpr(firstArg.expr, frame: frame, expectedType: nil)
            guard case .closure(let cFileID, let cParams, let cBody) = closureVal,
                  let cAST = program.asts[cFileID],
                  let selfLayout = layout.layout(of: selfTy) else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "`Self.make` requires a closure argument over a record type", span: span)
            }
            var constructedFields: [String: ComptimeValue] = [:]
            for field in selfLayout.fields {
                let cFrame = EvalFrame(
                    fileID: cFileID,
                    ast: cAST,
                    moduleID: frame.moduleID,
                    typeSubst: frame.typeSubst,
                    selfType: selfTy,
                    instantiationLabel: frame.instantiationLabel
                )
                // Copy enclosing locals for closure captures
                for scope in frame.locals {
                    for (k, v) in scope { cFrame.bind(k, v) }
                }
                if let p0 = cParams.first {
                    cFrame.bind(p0, .fieldValue(ownerType: selfTy, field: field))
                }
                let fVal: ComptimeValue
                do {
                    fVal = try evalBlock(cBody, frame: cFrame)
                } catch EvalSignal.returnValue(let rv) {
                    fVal = rv
                }
                constructedFields[field.name] = fVal
            }
            return .struct(typeID: selfTy, fields: constructedFields)
        }

        // 3. `cfg.has("...")` / `cfg.option("...")`
        if case .member(let baseExpr, let mName) = frame.ast.arena[calleeExpr].kind,
           case .ident("cfg") = frame.ast.arena[baseExpr].kind
        {
            if mName == "has", let a0 = args.first, case .string(let key) = try evalExpr(a0.expr, frame: frame, expectedType: program.types.strConstType) {
                return .bool((program.build.packages[frame.fileID]?.features ?? cfgFeatures).contains(key))
            }
            if mName == "option", let a0 = args.first, case .string(let key) = try evalExpr(a0.expr, frame: frame, expectedType: program.types.strConstType) {
                if let val = program.build.packages[frame.fileID].map({ $0.options[key] }) ?? cfgOptions[key] {
                    return .string(val)
                }
                throw EvalSignal.fail(
                    tag: .comptimeAssert, message: "`cfg.option(\"\(key)\")` has no value: give it one with `--option`", span: span)
            }
        }

        // 4. `.to[T]()` / `.toWrapping[T]()` numeric conversions
        if case .bracketApply(let innerCallee, let bArgs) = frame.ast.arena[calleeExpr].kind,
           case .member(let recvExpr, let mName) = frame.ast.arena[innerCallee].kind,
           (mName == "to" || mName == "toWrapping"),
           let b0 = bArgs.first
        {
            let recvVal = try evalExpr(recvExpr, frame: frame, expectedType: nil)
            let dstTy = resolveBracketArgAsType(b0, frame: frame)
            guard case .primitive(let dstPrim) = program.types[dstTy], dstPrim.isInteger,
                  case .int(let srcInt) = recvVal else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "unsupported `.\(mName)` conversion in `comptime`", span: span)
            }
            guard let converted = srcInt.converted(to: dstPrim, wrapping: mName == "toWrapping", pointerBits: layout.target.pointerBits) else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "integer value \(srcInt) out of range for `\(dstPrim.rawValue)`", span: span)
            }
            return .int(converted)
        }

        // 5. Primitive literal constructor `UInt32(42)` / `Int64(-1)`
        if case .ident(let pName) = frame.ast.arena[calleeExpr].kind,
           let prim = PrimitiveKind(rawValue: pName), prim.isNumeric, let a0 = args.first
        {
            return try evalExpr(a0.expr, frame: frame, expectedType: program.types.intern(.primitive(prim)))
        }

        // `Atomic(v)` and `RawCell(v)` hold `v` and nothing else (§12.1).
        if case .ident(let name) = frame.ast.arena[calleeExpr].kind, name == "Atomic" || name == "RawCell",
           lookupSymbol(name: name, in: frame) != nil, args.count == 1 {
            var inner: TypeID? = nil
            if let expectedType, case .nominal(_, let typeArgs) = program.types[expectedType], case .type(let t)? = typeArgs.first {
                inner = t
            }
            return try evalExpr(args[0].expr, frame: frame, expectedType: inner)
        }

        // A case with payloads, as the checker recorded it.
        if case .enumCase(let owner, let index)? = program.lowering.calls[frame.fileID]?[calleeExpr]?.callee,
           case .enum(let e) = program.symbols[owner] {
            var typeArgs: [TypeArg] = []
            if let expectedType, case .nominal(owner, let found) = program.types[expectedType] { typeArgs = found }
            let type = expectedType.flatMap { nominal($0)?.symbol == owner ? $0 : nil }
                ?? program.types.intern(.nominal(owner, typeArgs))
            let subst = program.rules.buildSubstitution(params: e.genericParams, args: typeArgs)
            var payloads: [ComptimeValue] = []
            for (i, arg) in args.enumerated() {
                let wanted = i < e.cases[index].payloads.count
                    ? substitute(program.rules.substitute(e.cases[index].payloads[i].type, with: subst), frame: frame) : nil
                payloads.append(try evalExpr(arg.expr, frame: frame, expectedType: wanted))
            }
            return .enum(typeID: type, caseName: e.cases[index].name, payloads: payloads)
        }

        // 6. Struct memberwise construction `Win(base: ..., size: ...)` or `model.Win(...)`
        if let constructedStructSym = resolveStructConstructor(calleeExpr: calleeExpr, frame: frame),
           case .struct(let sSym) = program.symbols[constructedStructSym]
        {
            var fieldMap: [String: ComptimeValue] = [:]
            for (i, arg) in args.enumerated() {
                let field = arg.label.flatMap { lbl in sSym.fields.first { $0.name == lbl } } ?? (i < sSym.fields.count ? sSym.fields[i] : nil)
                if let field {
                    let fTy = substitute(field.type, frame: frame)
                    fieldMap[field.name] = try evalExpr(arg.expr, frame: frame, expectedType: fTy)
                }
            }
            // Where a type parameter is expected, the value says what it is itself.
            let structTy = expectedType.flatMap { nominal($0)?.symbol == constructedStructSym ? $0 : nil }
                ?? program.types.intern(.nominal(constructedStructSym, []))
            return .struct(typeID: structTy, fields: fieldMap)
        }

        // 7. User `comptime func` call (including generic functions like `model.machineOk(WINDOWS)` and recursive `isPlain`)
        if let (fnSym, explicitArgs, receiverVal) = try resolveComptimeFuncCall(calleeExpr: calleeExpr, frame: frame) {
            // A requirement of a standard protocol: what the value's type has for it.
            if let receiverVal, case .func(let f) = program.symbols[fnSym], let above = f.ownerType,
               [program.symbols.eqProtoSym, program.symbols.ordProtoSym, program.symbols.cloneProtoSym,
                program.symbols.hashProtoSym].contains(above) {
                let others = try args.map { try evalExpr($0.expr, frame: frame, expectedType: nil) }
                switch (f.name, others.count) {
                case ("eq", 1):
                    return .bool(try equal(receiverVal, others[0], frame: frame, span: span))
                case ("compare", 1):
                    let order = try compare(receiverVal, others[0], frame: frame, span: span)
                    let ordering = program.symbols.orderingSym
                    return .enum(
                        typeID: program.types.intern(.nominal(ordering, [])),
                        caseName: order < 0 ? "less" : order > 0 ? "greater" : "equal", payloads: [])
                case ("clone", 0):
                    return try clone(receiverVal, frame: frame, span: span)
                default:
                    throw EvalSignal.fail(
                        tag: .unimplemented, message: "this compiler does not run `\(f.name)` at compile time", span: span)
                }
            }
            // What `Self` stands for in the callee: the type it is called on.
            var owner: TypeID? = nil
            if case .member(let base, _) = frame.ast.arena[calleeExpr].kind, let baseTy = program.exprTypes[frame.fileID]?[base] {
                if case .metatype(let inner) = program.types[baseTy] { owner = substitute(inner, frame: frame) }
            }
            if case .struct(let typeID, _) = receiverVal { owner = typeID }
            return try invokeComptimeFunc(
                selfType: owner,
                fnSym: fnSym,
                explicitTypeArgs: explicitArgs,
                receiver: receiverVal,
                args: args,
                callerFrame: frame,
                span: span
            )
        }

        throw EvalSignal.fail(tag: .comptimeAssert, message: "unsupported call in `comptime` evaluation", span: span)
    }

    private func resolveComptimeFuncCall(
        calleeExpr: ExprID,
        frame: EvalFrame
    ) throws -> (SymbolID, [TypeArg], ComptimeValue?)? {
        // Explicit generic call: `f[T, 4](...)`
        if case .bracketApply(let innerCallee, let bArgs) = frame.ast.arena[calleeExpr].kind {
            if let (fnSym, _, recv) = try resolveComptimeFuncCall(calleeExpr: innerCallee, frame: frame) {
                let resolved = try bArgs.map { try resolveBracketArgAsTypeArg($0, frame: frame) }
                return (fnSym, resolved, recv)
            }
        }
        // Recorded callee symbol from Sema
        if let sym = program.calleeFuncSymbols[frame.fileID]?[calleeExpr] {
            var recv: ComptimeValue? = nil
            if case .member(let baseExpr, _) = frame.ast.arena[calleeExpr].kind {
                let baseTy = program.exprTypes[frame.fileID]?[baseExpr]
                if let bt = baseTy {
                    switch program.types[bt] {
                    case .module, .metatype: break
                    default: recv = try evalExpr(baseExpr, frame: frame, expectedType: nil)
                    }
                }
            }
            return (sym, [], recv)
        }
        // Fallback ident/member lookup (e.g., `model.machineOk` or `isPlain`)
        if case .ident(let fnName) = frame.ast.arena[calleeExpr].kind {
            if let sym = lookupSymbol(name: fnName, in: frame), case .func = program.symbols[sym] {
                return (sym, [], nil)
            }
        }
        if case .member(let baseExpr, let mName) = frame.ast.arena[calleeExpr].kind {
            if case .ident(let modName) = frame.ast.arena[baseExpr].kind,
               let modID = program.fileImports[frame.fileID]?[modName],
               let sym = program.symbols[modID].members[mName],
               case .func = program.symbols[sym]
            {
                return (sym, [], nil)
            }
        }
        return nil
    }

    private func invokeComptimeFunc(
        selfType: TypeID? = nil,
        fnSym: SymbolID,
        explicitTypeArgs: [TypeArg],
        receiver: ComptimeValue?,
        args: [CallArg],
        callerFrame: EvalFrame,
        span: SourceSpan
    ) throws -> ComptimeValue {
        guard case .func(let fSym) = program.symbols[fnSym],
              let (declFileID, declID) = program.symbolDecls[fnSym],
              let declAST = program.asts[declFileID],
              case .function(let fnDecl) = declAST.arena[declID].kind,
              let body = fnDecl.body else {
            throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot invoke function in `comptime`", span: span)
        }
        guard fSym.isComptime else {
            throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot call non-`comptime` function `\(fSym.name)` during `comptime` evaluation (§10)", span: span)
        }

        // Evaluate arguments in caller frame
        var argVals: [ComptimeValue] = []
        argVals.reserveCapacity(args.count)
        for (i, arg) in args.enumerated() {
            let expTy = (i < fSym.params.count) ? substitute(fSym.params[i].type, frame: callerFrame) : nil
            argVals.append(try evalExpr(arg.expr, frame: callerFrame, expectedType: expTy))
        }

        // Build callee generic substitution (explicit + inferred from array/struct args)
        var calleeSubst = program.rules.buildSubstitution(params: fSym.genericParams, args: explicitTypeArgs)
        for (i, param) in fSym.params.enumerated() where i < argVals.count {
            inferGenericArgsFromValue(paramType: param.type, value: argVals[i], into: &calleeSubst)
        }

        return try run(
            fnSym, substitution: calleeSubst, selfType: selfType ?? callerFrame.selfType, receiver: receiver,
            arguments: argVals, label: callerFrame.instantiationLabel, span: span)
    }

    /// Runs a `comptime func` on values already worked out.
    private func run(
        _ fnSym: SymbolID, substitution: [SymbolID: TypeArg], selfType: TypeID?, receiver: ComptimeValue?,
        arguments: [ComptimeValue], label: String?, span: SourceSpan
    ) throws -> ComptimeValue {
        guard case .func(let fSym) = program.symbols[fnSym],
              let (declFileID, declID) = program.symbolDecls[fnSym],
              let declAST = program.asts[declFileID],
              case .function(let fnDecl) = declAST.arena[declID].kind,
              let body = fnDecl.body else {
            throw EvalSignal.fail(tag: .comptimeAssert, message: "cannot invoke function in `comptime`", span: span)
        }
        let calleeFrame = EvalFrame(
            fileID: declFileID,
            ast: declAST,
            moduleID: fSym.declModuleID,
            typeSubst: substitution,
            selfType: selfType,
            instantiationLabel: label
        )
        if let receiver {
            calleeFrame.bind("self", receiver)
        }
        for (param, value) in zip(fSym.params, arguments) {
            calleeFrame.bind(param.name, value)
        }

        guard callDepth < maxCallDepth else {
            throw EvalSignal.fail(
                tag: .comptimeAssert, message: "`comptime` calls are nested more than \(maxCallDepth) deep in `\(fSym.name)`", span: span)
        }
        callDepth += 1
        defer { callDepth -= 1 }
        do {
            return try evalBlock(body, frame: calleeFrame)
        } catch EvalSignal.returnValue(let rv) {
            return rv
        }
    }

    private func inferGenericArgsFromValue(
        paramType: TypeID,
        value: ComptimeValue,
        into subst: inout [SymbolID: TypeArg]
    ) {
        switch (program.types[paramType], value) {
        case (.array(let elemParam, let countParam), .array(let elemTy, let elems)):
            if case .param(let sym) = countParam, subst[sym] == nil {
                subst[sym] = .const(.int(Int64(elems.count)))
            }
            if case .typeParam(let sym) = program.types[elemParam], subst[sym] == nil {
                subst[sym] = .type(elemTy)
            }
        case (.typeParam(let sym), _):
            if subst[sym] == nil, let vTy = valueType(of: value) {
                subst[sym] = .type(vTy)
            }
        default:
            break
        }
    }

    private func valueType(of value: ComptimeValue) -> TypeID? {
        switch value {
        case .unit: return program.types.unitType
        case .bool: return program.types.boolType
        case .int(let ti): return program.types.intern(.primitive(ti.kind))
        case .float32: return program.types.intern(.primitive(.float32))
        case .float64: return program.types.intern(.primitive(.float64))
        case .string: return program.types.strConstType
        case .struct(let ty, _): return ty
        case .enum(let ty, _, _): return ty
        case .array(let elemTy, let elems): return program.types.array(element: elemTy, count: .int(Int64(elems.count)))
        case .optional(let inner, _): return program.types.optional(inner)
        case .typeValue: return program.types.intern(.nominal(program.symbols.typeSym, []))
        case .fieldValue: return program.types.intern(.nominal(program.symbols.fieldSym, []))
        case .caseValue: return program.types.intern(.nominal(program.symbols.caseSym, []))
        default: return nil
        }
    }

    // MARK: - Binary Ops & Bit-Cast

    private func evalBinaryOp(
        _ op: BinaryOp,
        _ lhs: ComptimeValue,
        _ rhs: ComptimeValue,
        frame: EvalFrame,
        span: SourceSpan
    ) throws -> ComptimeValue {
        let ptrBits = layout.target.pointerBits

        // `==` and the comparisons of structs and enums are calls, as at run time (§7.3).
        if op == .eq || op == .neq { return .bool(try equal(lhs, rhs, frame: frame, span: span) == (op == .eq)) }
        if op == .lt || op == .lte || op == .gt || op == .gte {
            switch lhs {
            case .struct, .enum:
                let order = try compare(lhs, rhs, frame: frame, span: span)
                return .bool(op == .lt ? order < 0 : op == .lte ? order <= 0 : op == .gt ? order > 0 : order >= 0)
            default:
                break
            }
        }

        // Integer ops
        if case .int(let a) = lhs, case .int(let bRaw) = rhs {
            let b = (a.kind == bRaw.kind) ? bRaw : TargetInt(lo: bRaw.lo, hi: bRaw.hi, kind: a.kind, pointerBits: ptrBits)
            switch op {
            case .add:
                guard let r = a.adding(b, wrapping: false, pointerBits: ptrBits) else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "integer overflow in `\(a) + \(b)` (`\(a.kind.rawValue)`)", span: span)
                }
                return .int(r)
            case .sub:
                guard let r = a.subtracting(b, wrapping: false, pointerBits: ptrBits) else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "integer overflow in `\(a) - \(b)` (`\(a.kind.rawValue)`)", span: span)
                }
                return .int(r)
            case .mul:
                guard let r = a.multiplying(b, wrapping: false, pointerBits: ptrBits) else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "integer overflow in `\(a) * \(b)` (`\(a.kind.rawValue)`)", span: span)
                }
                return .int(r)
            case .wrapAdd:
                return .int(a.adding(b, wrapping: true, pointerBits: ptrBits)!)
            case .wrapSub:
                return .int(a.subtracting(b, wrapping: true, pointerBits: ptrBits)!)
            case .wrapMul:
                return .int(a.multiplying(b, wrapping: true, pointerBits: ptrBits)!)
            case .div:
                guard let r = a.divided(by: b, pointerBits: ptrBits) else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "integer division error (divide by zero or overflow)", span: span)
                }
                return .int(r)
            case .rem:
                guard let r = a.remainder(dividingBy: b, pointerBits: ptrBits) else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "integer remainder error (divide by zero or overflow)", span: span)
                }
                return .int(r)
            case .shl:
                guard let r = a.shiftedLeft(by: bRaw, pointerBits: ptrBits) else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "shift amount `\(bRaw)` out of range for `\(a.kind.rawValue)`", span: span)
                }
                return .int(r)
            case .shr:
                guard let r = a.shiftedRight(by: bRaw, pointerBits: ptrBits) else {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "shift amount `\(bRaw)` out of range for `\(a.kind.rawValue)`", span: span)
                }
                return .int(r)
            case .bitAnd:
                return .int(TargetInt(lo: a.lo & b.lo, hi: a.hi & b.hi, kind: a.kind, pointerBits: ptrBits))
            case .bitOr:
                return .int(TargetInt(lo: a.lo | b.lo, hi: a.hi | b.hi, kind: a.kind, pointerBits: ptrBits))
            case .bitXor:
                return .int(TargetInt(lo: a.lo ^ b.lo, hi: a.hi ^ b.hi, kind: a.kind, pointerBits: ptrBits))
            case .lt: return .bool(a.compare(to: b) < 0)
            case .lte: return .bool(a.compare(to: b) <= 0)
            case .gt: return .bool(a.compare(to: b) > 0)
            case .gte: return .bool(a.compare(to: b) >= 0)
            case .rangeHalfOpen: return .range(start: a, end: b, inclusive: false)
            case .rangeClosed: return .range(start: a, end: b, inclusive: true)
            default: break
            }
        }

        // IEEE-754 Float32 ops
        if case .float32(let aBits) = lhs, case .float32(let bBits) = rhs {
            let a = Float(bitPattern: aBits)
            let b = Float(bitPattern: bBits)
            switch op {
            case .add: return .float32((a + b).bitPattern)
            case .sub: return .float32((a - b).bitPattern)
            case .mul: return .float32((a * b).bitPattern)
            case .div: return .float32((a / b).bitPattern)
            case .lt: return .bool(a < b)
            case .lte: return .bool(a <= b)
            case .gt: return .bool(a > b)
            case .gte: return .bool(a >= b)
            default: break
            }
        }

        // IEEE-754 Float64 ops
        if case .float64(let aBits) = lhs, case .float64(let bBits) = rhs {
            let a = Double(bitPattern: aBits)
            let b = Double(bitPattern: bBits)
            switch op {
            case .add: return .float64((a + b).bitPattern)
            case .sub: return .float64((a - b).bitPattern)
            case .mul: return .float64((a * b).bitPattern)
            case .div: return .float64((a / b).bitPattern)
            case .lt: return .bool(a < b)
            case .lte: return .bool(a <= b)
            case .gt: return .bool(a > b)
            case .gte: return .bool(a >= b)
            default: break
            }
        }

        throw EvalSignal.fail(tag: .comptimeAssert, message: "unsupported binary operator `\(op)` in `comptime`", span: span)
    }

    // MARK: - The standard protocols (§7.3, §10)

    /// The struct or enum a value is of, as far as it says.
    private func nominal(_ type: TypeID) -> (symbol: SymbolID, arguments: [TypeArg])? {
        switch program.types[type] {
        case .optional(let inner): return nominal(inner)
        case .nominal(let symbol, let arguments): return (symbol, arguments)
        default: return nil
        }
    }

    /// The method the type writes for itself, where it does not leave `name` to
    /// the compiler.
    private func writtenMethod(_ name: String, of protocolSym: SymbolID, on type: TypeID) -> (SymbolID, [SymbolID: TypeArg])? {
        guard let (symbol, arguments) = nominal(type) else { return nil }
        var candidate: SymbolID?
        let generics: [GenericParamInfo]
        switch program.symbols[symbol] {
        case .struct(let s): (candidate, generics) = (s.methods[name], s.genericParams)
        case .enum(let e): (candidate, generics) = (e.methods[name], e.genericParams)
        default: return nil
        }
        candidate = candidate ?? program.symbols.conformances[
            ConformanceKey(target: .nominal(symbol), protocolSym: protocolSym)]?.methods[name]
        guard let candidate, case .func(let f) = program.symbols[candidate], f.ownerType != protocolSym, !f.isStatic,
              f.params.count == (name == "clone" ? 0 : 1), let (file, decl) = program.symbolDecls[candidate],
              let ast = program.asts[file], case .function(let written) = ast.arena[decl].kind, written.body != nil else { return nil }
        return (candidate, program.rules.buildSubstitution(params: generics, args: arguments))
    }

    private func callWritten(
        _ found: (SymbolID, [SymbolID: TypeArg]), on type: TypeID, receiver: ComptimeValue, arguments: [ComptimeValue],
        frame: EvalFrame, span: SourceSpan
    ) throws -> ComptimeValue {
        guard case .func(let f) = program.symbols[found.0] else { return .unit }
        guard f.isComptime else {
            let owner = program.types.format(type, symbols: program.symbols)
            throw EvalSignal.fail(
                tag: .typeMismatch,
                message: "`\(f.name)` of `\(owner)` is not `comptime`, so neither it nor its operator may be used at compile time (§10)",
                span: span)
        }
        return try run(
            found.0, substitution: found.1, selfType: type, receiver: receiver, arguments: arguments,
            label: frame.instantiationLabel, span: span)
    }

    /// `a == b`: a call of `eq` where the type writes one, and else part by part.
    private func equal(_ a: ComptimeValue, _ b: ComptimeValue, frame: EvalFrame, span: SourceSpan) throws -> Bool {
        try tick(at: span, frame: frame)
        func all(_ x: [ComptimeValue], _ y: [ComptimeValue]) throws -> Bool {
            guard x.count == y.count else { return false }
            for (l, r) in zip(x, y) where !(try equal(l, r, frame: frame, span: span)) { return false }
            return true
        }
        let protocolSym = program.symbols.eqProtoSym
        switch (a, b) {
        case (.optional(_, let x), .optional(_, let y)):
            guard let x, let y else { return x == nil && y == nil }
            return try equal(x.value, y.value, frame: frame, span: span)
        case (.optional(_, let held), _):
            return try held.map { try equal($0.value, b, frame: frame, span: span) } ?? false
        case (_, .optional):
            return try equal(b, a, frame: frame, span: span)
        case (.struct(let type, let x), .struct(_, let y)):
            if let found = writtenMethod("eq", of: protocolSym, on: type) {
                return try callWritten(found, on: type, receiver: a, arguments: [b], frame: frame, span: span) == .bool(true)
            }
            let names = fieldNames(type) ?? x.keys.sorted()
            return try all(names.compactMap { x[$0] }, names.compactMap { y[$0] })
        case (.enum(let left, let c1, let p1), .enum(let right, let c2, let p2)):
            let type = nominal(left) != nil ? left : right
            if let found = writtenMethod("eq", of: protocolSym, on: type) {
                return try callWritten(found, on: type, receiver: a, arguments: [b], frame: frame, span: span) == .bool(true)
            }
            return try c1 == c2 && all(p1, p2)
        case (.array(_, let x), .array(_, let y)):
            return try all(x, y)
        case (.tuple(let x), .tuple(let y)):
            return try all(x, y)
        default:
            return valuesEqual(a, b)
        }
    }

    private func fieldNames(_ type: TypeID) -> [String]? {
        guard let (symbol, _) = nominal(type), case .struct(let s) = program.symbols[symbol] else { return nil }
        return s.fields.map(\.name)
    }

    /// Below zero, zero or above, as `compare` gives it (§10 for the provided one).
    private func compare(_ a: ComptimeValue, _ b: ComptimeValue, frame: EvalFrame, span: SourceSpan) throws -> Int {
        try tick(at: span, frame: frame)
        func parts(_ x: [ComptimeValue], _ y: [ComptimeValue]) throws -> Int {
            for (l, r) in zip(x, y) {
                let order = try compare(l, r, frame: frame, span: span)
                if order != 0 { return order }
            }
            return 0
        }
        /// The written `compare`'s answer, as a number.
        func written(_ type: TypeID) throws -> Int? {
            guard let found = writtenMethod("compare", of: program.symbols.ordProtoSym, on: type) else { return nil }
            guard case .enum(_, let name, _) = try callWritten(
                found, on: type, receiver: a, arguments: [b], frame: frame, span: span) else { return 0 }
            return name == "less" ? -1 : name == "greater" ? 1 : 0
        }
        switch (a, b) {
        case (.int(let x), .int(let y)):
            return x.compare(to: y)
        case (.float32(let x), .float32(let y)):
            let (l, r) = (Float(bitPattern: x), Float(bitPattern: y))
            return l < r ? -1 : r < l ? 1 : 0
        case (.float64(let x), .float64(let y)):
            let (l, r) = (Double(bitPattern: x), Double(bitPattern: y))
            return l < r ? -1 : r < l ? 1 : 0
        case (.string(let x), .string(let y)):
            return x.utf8.lexicographicallyPrecedes(y.utf8) ? -1 : x.utf8.elementsEqual(y.utf8) ? 0 : 1
        case (.struct(let type, let x), .struct(_, let y)):
            if let order = try written(type) { return order }
            let names = fieldNames(type) ?? []
            return try parts(names.compactMap { x[$0] }, names.compactMap { y[$0] })
        case (.enum(let left, let c1, let p1), .enum(let right, let c2, let p2)):
            let type = nominal(left) != nil ? left : right
            if let order = try written(type) { return order }
            if c1 == c2 { return try parts(p1, p2) }
            guard let (symbol, _) = nominal(type), case .enum(let e) = program.symbols[symbol] else { break }
            // Cases rank by raw value if they have one, and else in the order declared.
            func rank(_ name: String) -> Int64 {
                let index = e.cases.firstIndex { $0.name == name } ?? 0
                return e.cases[index].rawValue?.asInt.map { Int64($0) } ?? Int64(index)
            }
            return rank(c1) < rank(c2) ? -1 : 1
        default:
            break
        }
        throw EvalSignal.fail(tag: .comptimeAssert, message: "these values cannot be ordered at compile time", span: span)
    }

    private func clone(_ value: ComptimeValue, frame: EvalFrame, span: SourceSpan) throws -> ComptimeValue {
        try tick(at: span, frame: frame)
        func each(_ parts: [ComptimeValue]) throws -> [ComptimeValue] {
            try parts.map { try clone($0, frame: frame, span: span) }
        }
        let protocolSym = program.symbols.cloneProtoSym
        switch value {
        case .struct(let type, let fields):
            if let found = writtenMethod("clone", of: protocolSym, on: type) {
                return try callWritten(found, on: type, receiver: value, arguments: [], frame: frame, span: span)
            }
            return .struct(typeID: type, fields: try fields.mapValues { try clone($0, frame: frame, span: span) })
        case .enum(let type, let name, let payloads):
            if let found = writtenMethod("clone", of: protocolSym, on: type) {
                return try callWritten(found, on: type, receiver: value, arguments: [], frame: frame, span: span)
            }
            return .enum(typeID: type, caseName: name, payloads: try each(payloads))
        case .array(let element, let elements):
            return .array(elementType: element, elements: try each(elements))
        case .tuple(let elements):
            return .tuple(try each(elements))
        default:
            return value
        }
    }

    private func valuesEqual(_ a: ComptimeValue, _ b: ComptimeValue) -> Bool {
        switch (a, b) {
        case (.optional(_, let held), .string), (.optional(_, let held), .int), (.optional(_, let held), .bool):
            return held.map { valuesEqual($0.value, b) } ?? false
        case (.string, .optional), (.int, .optional), (.bool, .optional):
            return valuesEqual(b, a)
        case (.int(let x), .int(let y)):
            return x.lo == y.lo && x.hi == y.hi && x.isNegative == y.isNegative
        case (.float32(let x), .float32(let y)):
            return Float(bitPattern: x) == Float(bitPattern: y)
        case (.float64(let x), .float64(let y)):
            return Double(bitPattern: x) == Double(bitPattern: y)
        case (.enum(_, let c1, let p1), .enum(_, let c2, let p2)):
            guard c1 == c2 && p1.count == p2.count else { return false }
            return zip(p1, p2).allSatisfy { valuesEqual($0, $1) }
        default:
            return a == b
        }
    }

    private func evalBitCast(_ value: ComptimeValue, to dstTy: TypeID, span: SourceSpan) throws -> ComptimeValue {
        let ptrBits = layout.target.pointerBits
        switch (value, program.types[dstTy]) {
        case (.int(let ti), .primitive(let p)) where p.isInteger:
            return .int(TargetInt(lo: ti.lo, hi: ti.hi, kind: p, pointerBits: ptrBits))
        case (.float32(let bits), .primitive(.uint32)):
            return .int(TargetInt(unsigned: UInt64(bits), kind: .uint32, pointerBits: ptrBits))
        case (.int(let ti), .primitive(.float32)):
            return .float32(UInt32(truncatingIfNeeded: ti.lo))
        case (.float64(let bits), .primitive(.uint64)):
            return .int(TargetInt(unsigned: bits, kind: .uint64, pointerBits: ptrBits))
        case (.int(let ti), .primitive(.float64)):
            return .float64(ti.lo)
        default:
            return value
        }
    }

    // MARK: - Pattern Matching

    private func matchPattern(
        _ patID: PatternID,
        against value: ComptimeValue,
        frame: EvalFrame,
        bindVariables: Bool
    ) throws -> Bool {
        let pat = frame.ast.arena[patID]
        // A constant is compared as `==` compares it (§6.2), and binds nothing.
        if case .constant(let symbol)? = program.lowering.patternReferences[frame.fileID]?[patID],
           let constant = evaluateConst(symID: symbol) {
            return try equal(value, constant, frame: frame, span: pat.span)
        }
        switch pat.kind {
        case .wildcard:
            return true
        case .letBinding(let name):
            if bindVariables { frame.bind(name, value) }
            return true
        case .ident(let name):
            if bindVariables { frame.bind(name, value); return true }
            if let sym = lookupSymbol(name: name, in: frame), case .const = program.symbols[sym],
               let cv = evaluateConst(symID: sym) {
                return valuesEqual(value, cv)
            }
            return false
        case .boolLiteral(let b):
            if case .bool(let v) = value { return v == b }
            return false
        case .nilLiteral:
            if case .optional(_, let opt) = value { return opt == nil }
            return false
        case .intLiteral(let text, let isNeg):
            guard case .int(let ti) = value else { return false }
            let full = isNeg ? "-" + text : text
            if let parsed = try? parseTargetInt(full, kind: ti.kind, span: pat.span),
               case .int(let pti) = parsed {
                return ti == pti
            }
            return false
        case .stringLiteral(let raw):
            if case .string(let s) = value { return s == decodeStringLiteral(raw) }
            return false
        case .enumCase(let caseName, let subPats):
            if case .optional(_, let opt) = value {
                if caseName == "none" { return opt == nil }
                if caseName == "some", let some = opt, let first = subPats.first {
                    return try matchPattern(first, against: some.value, frame: frame, bindVariables: bindVariables)
                }
                return false
            }
            guard case .enum(_, let vCase, let payloads) = value, vCase == caseName, payloads.count == subPats.count else {
                return false
            }
            return try zip(subPats, payloads).allSatisfy { try matchPattern($0, against: $1, frame: frame, bindVariables: bindVariables) }
        case .tuple(let subPats):
            guard case .tuple(let elems) = value, elems.count == subPats.count else { return false }
            return try zip(subPats, elems).allSatisfy { try matchPattern($0, against: $1, frame: frame, bindVariables: bindVariables) }
        case .structPattern(_, let fields, _):
            guard case .struct(_, let valFields) = value else { return false }
            for f in fields {
                guard let fv = valFields[f.name],
                      try matchPattern(f.pattern, against: fv, frame: frame, bindVariables: bindVariables) else {
                    return false
                }
            }
            return true
        default:
            return false
        }
    }

    // MARK: - Reflective `derive` Expansion (§10)

    private func expandDerives() {
        for site in program.deriveSites {
            guard let targetLayout = layout.layout(of: site.targetType) else { continue }
            let fieldNames = targetLayout.fields.map(\.name)

            for protoSym in site.protocolSyms {
                guard case .protocol(let proto) = program.symbols[protoSym] else { continue }
                var methodNames: [String] = []

                if protoSym == program.symbols.eqProtoSym {
                    methodNames = ["eq"]
                } else if protoSym == program.symbols.hashProtoSym {
                    methodNames = ["hash"]
                } else if protoSym == program.symbols.cloneProtoSym {
                    methodNames = ["clone"]
                } else if protoSym == program.symbols.ordProtoSym {
                    methodNames = ["compare"]
                } else {
                    // User protocol with `comptime func` reflective defaults (§10)
                    methodNames = Array(proto.reflectiveDefaults.keys).sorted()
                }

                expandedDerives.append(ExpandedDerive(
                    targetType: site.targetType,
                    protocolSym: protoSym,
                    methodNames: methodNames,
                    fieldNames: fieldNames,
                    span: site.span
                ))
            }
        }
    }

    // MARK: - Helpers

    private func substitute(_ ty: TypeID, frame: EvalFrame) -> TypeID {
        frame.typeSubst.isEmpty ? ty : program.rules.substitute(ty, with: frame.typeSubst)
    }

    private func lookupSymbol(name: String, in frame: EvalFrame) -> SymbolID? {
        if let sym = program.symbols[frame.moduleID].members[name] { return sym }
        if let sym = program.symbols[program.symbols.coreModuleID].members[name] { return sym }
        return nil
    }

    private func resolveStructConstructor(calleeExpr: ExprID, frame: EvalFrame) -> SymbolID? {
        switch frame.ast.arena[calleeExpr].kind {
        case .ident(let name):
            if let sym = lookupSymbol(name: name, in: frame), case .struct = program.symbols[sym] {
                return sym
            }
        case .member(let baseExpr, let name):
            if case .ident(let modName) = frame.ast.arena[baseExpr].kind,
               let modID = program.fileImports[frame.fileID]?[modName],
               let sym = program.symbols[modID].members[name],
               case .struct = program.symbols[sym]
            {
                return sym
            }
        default:
            break
        }
        return nil
    }

    private func resolveExprAsType(_ exprID: ExprID, frame: EvalFrame) -> TypeID {
        switch frame.ast.arena[exprID].kind {
        case .selfUpper:
            return frame.selfType ?? program.types.errorType
        case .ident(let name):
            if let prim = PrimitiveKind(rawValue: name) {
                return program.types.intern(.primitive(prim))
            }
            // Check generic type param in frame.typeSubst
            for (symID, arg) in frame.typeSubst {
                if case .genericTypeParam(let pName, _) = program.symbols[symID], pName == name,
                   case .type(let t) = arg {
                    return t
                }
            }
            if let sym = lookupSymbol(name: name, in: frame) {
                return program.types.intern(.nominal(sym, []))
            }
        case .member(let baseExpr, let member):
            if case .ident(let modName) = frame.ast.arena[baseExpr].kind,
               let modID = program.fileImports[frame.fileID]?[modName],
               let sym = program.symbols[modID].members[member]
            {
                return program.types.intern(.nominal(sym, []))
            }
        default:
            break
        }
        if let ty = program.exprTypes[frame.fileID]?[exprID] {
            let sub = substitute(ty, frame: frame)
            if case .metatype(let inner) = program.types[sub] { return inner }
            return sub
        }
        return program.types.errorType
    }

    private func resolveTypeExpr(_ tyExprID: TypeExprID, frame: EvalFrame) -> TypeID {
        switch frame.ast.arena[tyExprID].kind {
        case .named(let path, let gargs):
            if path.parts.count == 1 {
                let name = path.parts[0]
                if name == "Self" {
                    return frame.selfType ?? program.types.errorType
                }
                if let prim = PrimitiveKind(rawValue: name) {
                    return program.types.intern(.primitive(prim))
                }
                for (symID, arg) in frame.typeSubst {
                    if case .genericTypeParam(let pName, _) = program.symbols[symID], pName == name,
                       case .type(let t) = arg {
                        return t
                    }
                }
                if let sym = lookupSymbol(name: name, in: frame) {
                    let resolvedArgs: [TypeArg] = gargs.map { garg in
                        switch garg.kind {
                        case .type(let t): return .type(resolveTypeExpr(t, frame: frame))
                        case .expr(let e):
                            if let v = try? evalExpr(e, frame: frame, expectedType: nil), case .int(let ti) = v, let i64 = ti.asInt64 {
                                return .const(.int(i64))
                            }
                            return .const(.unevaluated("const"))
                        case .assocBinding(_, let t): return .type(resolveTypeExpr(t, frame: frame))
                        case .row, .errorSet, .assocRow, .assocSet: return .type(program.types.errorType)
                        }
                    }
                    return program.types.intern(.nominal(sym, resolvedArgs))
                }
            } else if path.parts.count == 2,
                      let modID = program.fileImports[frame.fileID]?[path.parts[0]],
                      let sym = program.symbols[modID].members[path.parts[1]]
            {
                let resolvedArgs: [TypeArg] = gargs.map { garg in
                    switch garg.kind {
                    case .type(let t): return .type(resolveTypeExpr(t, frame: frame))
                    case .expr(let e):
                        if let v = try? evalExpr(e, frame: frame, expectedType: nil), case .int(let ti) = v, let i64 = ti.asInt64 {
                            return .const(.int(i64))
                        }
                        return .const(.unevaluated("const"))
                    case .assocBinding(_, let t): return .type(resolveTypeExpr(t, frame: frame))
                    case .row, .errorSet, .assocRow, .assocSet: return .type(program.types.errorType)
                    }
                }
                return program.types.intern(.nominal(sym, resolvedArgs))
            }
            return program.types.errorType
        case .optional(let inner):
            return program.types.optional(resolveTypeExpr(inner, frame: frame))
        case .tuple(let es):
            return program.types.intern(.tuple(es.map { resolveTypeExpr($0, frame: frame) }))
        case .array(let countExpr, let elemExpr):
            let elem = resolveTypeExpr(elemExpr, frame: frame)
            if let v = try? evalExpr(countExpr, frame: frame, expectedType: program.types.intType), case .int(let ti) = v, let i64 = ti.asInt64 {
                return program.types.array(element: elem, count: .int(i64))
            }
            return program.types.array(element: elem, count: .unevaluated("count"))
        default:
            return program.types.errorType
        }
    }

    private func resolveBracketArgAsType(_ arg: BracketArg, frame: EvalFrame) -> TypeID {
        switch arg.kind {
        case .type(let t): return resolveTypeExpr(t, frame: frame)
        case .arg(let a): return resolveExprAsType(a.expr, frame: frame)
        case .assocBinding(_, let t): return resolveTypeExpr(t, frame: frame)
        case .row, .errorSet, .assocRow, .assocSet: return program.types.errorType
        }
    }

    private func resolveBracketArgAsTypeArg(_ arg: BracketArg, frame: EvalFrame) throws -> TypeArg {
        switch arg.kind {
        case .type(let t):
            return .type(resolveTypeExpr(t, frame: frame))
        case .assocBinding(_, let t):
            return .type(resolveTypeExpr(t, frame: frame))
        case .row, .errorSet, .assocRow, .assocSet:
            return .type(program.types.errorType)
        case .arg(let a):
            if let val = try? evalExpr(a.expr, frame: frame, expectedType: nil) {
                switch val {
                case .int(let ti):
                    if let i64 = ti.asInt64 { return .const(.int(i64)) }
                    if let u64 = ti.asUInt64 { return .const(.uint(u64)) }
                case .bool(let b): return .const(.bool(b))
                case .typeValue(let t): return .type(t)
                default: break
                }
            }
            return .type(resolveExprAsType(a.expr, frame: frame))
        }
    }

    private func resolveIntKind(from typeID: TypeID?) -> PrimitiveKind {
        if let t = typeID, case .primitive(let p) = program.types[t], p.isInteger {
            return p
        }
        return .int
    }

    private func inferRhsType(lhsVal: ComptimeValue, fallback: TypeID?) -> TypeID? {
        if case .int(let ti) = lhsVal {
            return program.types.intern(.primitive(ti.kind))
        }
        return fallback
    }

    private func constArgToValue(_ cv: ConstArgValue, expectedType: TypeID) -> ComptimeValue {
        let ptrBits = layout.target.pointerBits
        switch cv {
        case .int(let i):
            let kind = resolveIntKind(from: expectedType)
            return .int(TargetInt(signed: i, kind: kind, pointerBits: ptrBits))
        case .uint(let u):
            let kind = resolveIntKind(from: expectedType)
            return .int(TargetInt(unsigned: u, kind: kind, pointerBits: ptrBits))
        case .bool(let b):
            return .bool(b)
        case .list(let values):
            var element = program.types.intType
            if case .array(let held, _) = program.types[expectedType] { element = held }
            return .array(elementType: element, elements: values.map { constArgToValue($0, expectedType: element) })
        case .param, .op, .unevaluated:
            return .unit
        }
    }

    private func parseTargetInt(_ text: String, kind: PrimitiveKind, span: SourceSpan) throws -> ComptimeValue {
        let ptrBits = layout.target.pointerBits
        let cleaned = text.replacingOccurrences(of: "_", with: "")
        let isNeg = cleaned.hasPrefix("-")
        let body = isNeg ? String(cleaned.dropFirst()) : cleaned

        let radix: Int
        let digits: String
        if body.hasPrefix("0x") || body.hasPrefix("0X") { radix = 16; digits = String(body.dropFirst(2)) }
        else if body.hasPrefix("0o") || body.hasPrefix("0O") { radix = 8; digits = String(body.dropFirst(2)) }
        else if body.hasPrefix("0b") || body.hasPrefix("0B") { radix = 2; digits = String(body.dropFirst(2)) }
        else { radix = 10; digits = body }

        if isNeg {
            guard kind.isSignedInteger else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "negative literal `\(text)` out of range for unsigned `\(kind.rawValue)`", span: span)
            }
            guard let (magLo, magHi) = parseUnsigned128(digits, radix: radix) else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "integer literal `\(text)` out of range for `\(kind.rawValue)`", span: span)
            }
            let minV = TargetInt.minValue(kind: kind, pointerBits: ptrBits)
            // Compute two's-complement negation of magnitude
            let (negLo, c1) = (~magLo).addingReportingOverflow(1)
            let negHi = (~magHi) &+ (c1 ? 1 : 0)
            let ti = TargetInt(lo: negLo, hi: negHi, kind: kind, pointerBits: ptrBits)
            if ti.lo != negLo || ti.hi != negHi {
                // Allow exact MIN value
                if !(magLo == minV.lo && (kind == .int128 ? magHi == (1 << 63) : magHi == 0)) {
                    throw EvalSignal.fail(tag: .comptimeAssert, message: "integer literal `\(text)` out of range for `\(kind.rawValue)`", span: span)
                }
            }
            return .int(ti)
        } else {
            guard let (uLo, uHi) = parseUnsigned128(digits, radix: radix) else {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "integer literal `\(text)` out of range for `\(kind.rawValue)`", span: span)
            }
            let ti = TargetInt(lo: uLo, hi: uHi, kind: kind, pointerBits: ptrBits)
            if ti.isNegative || ti.lo != uLo || ti.hi != uHi {
                throw EvalSignal.fail(tag: .comptimeAssert, message: "integer literal `\(text)` out of range for `\(kind.rawValue)`", span: span)
            }
            return .int(ti)
        }
    }

    private func parseUnsigned128(_ digits: String, radix: Int) -> (UInt64, UInt64)? {
        guard !digits.isEmpty else { return nil }
        var lo: UInt64 = 0
        var hi: UInt64 = 0
        let base = UInt64(radix)
        for ch in digits {
            guard let d = Int(String(ch), radix: radix) else { return nil }
            let (pHi, pLo) = lo.multipliedFullWidth(by: base)
            let (hiMul, ovf1) = hi.multipliedReportingOverflow(by: base)
            let (hiSum, ovf2) = hiMul.addingReportingOverflow(pHi)
            let (newLo, carry) = pLo.addingReportingOverflow(UInt64(d))
            let (newHi, ovf3) = hiSum.addingReportingOverflow(carry ? 1 : 0)
            if ovf1 || ovf2 || ovf3 { return nil }
            lo = newLo
            hi = newHi
        }
        return (lo, hi)
    }

    private func decodeStringLiteral(_ raw: String) -> String {
        var s = raw
        if s.hasPrefix("b\"") && s.hasSuffix("\"") {
            s = String(s.dropFirst(2).dropLast())
        } else if s.hasPrefix("b'") && s.hasSuffix("'") {
            s = String(s.dropFirst(2).dropLast())
        } else if s.hasPrefix("\"") && s.hasSuffix("\"") {
            s = String(s.dropFirst().dropLast())
        }
        var out = ""
        var i = s.startIndex
        while i < s.endIndex {
            let ch = s[i]
            if ch == "\\" {
                let next = s.index(after: i)
                if next < s.endIndex {
                    switch s[next] {
                    case "n": out.append("\n"); i = s.index(after: next); continue
                    case "r": out.append("\r"); i = s.index(after: next); continue
                    case "t": out.append("\t"); i = s.index(after: next); continue
                    case "0": out.append("\0"); i = s.index(after: next); continue
                    case "\\": out.append("\\"); i = s.index(after: next); continue
                    case "\"": out.append("\""); i = s.index(after: next); continue
                    case "'": out.append("'"); i = s.index(after: next); continue
                    case "x":
                        let h1 = s.index(after: next)
                        if h1 < s.endIndex {
                            let h2 = s.index(after: h1)
                            if h2 < s.endIndex {
                                let end = s.index(after: h2)
                                if let byte = UInt32(s[h1..<end], radix: 16), let scalar = Unicode.Scalar(byte) {
                                    out.append(Character(scalar))
                                    i = end
                                    continue
                                }
                            }
                        }
                    case "u":
                        let brace = s.index(after: next)
                        if brace < s.endIndex && s[brace] == "{",
                           let close = s[brace...].firstIndex(of: "}")
                        {
                            let hexStart = s.index(after: brace)
                            if let code = UInt32(s[hexStart..<close], radix: 16), let scalar = Unicode.Scalar(code) {
                                out.append(Character(scalar))
                                i = s.index(after: close)
                                continue
                            }
                        }
                    default:
                        out.append(s[next]); i = s.index(after: next); continue
                    }
                }
            }
            out.append(ch)
            i = s.index(after: i)
        }
        return out
    }

    private func formatTypeArg(_ arg: TypeArg) -> String {
        switch arg {
        case .type(let t): return program.types.format(t, symbols: program.symbols)
        case .row(let r):
            return "using (" + r.map { program.types.format($0.cap, symbols: program.symbols) }.joined(separator: ", ") + ")"
        case .pin(let n, let value):
            return "\(n) = \(formatTypeArg(value))"
        case .errors(let es):
            return "throws (" + es.map { program.types.format($0, symbols: program.symbols) }.joined(separator: " | ") + ")"
        case .const(let c):
            switch c {
            case .int(let i): return "\(i)"
            case .uint(let u): return "\(u)"
            case .bool(let b): return "\(b)"
            case .param(let s): return program.symbols.name(of: s)
            case .unevaluated(let s): return s
            case .list, .op: return c.description
            }
        }
    }
}
