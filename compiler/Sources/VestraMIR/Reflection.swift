import VestraComptime
import VestraCore
import VestraSema
import VestraSyntax

// A reflective default, lowered once for each type that adopts it. A walk of
// the fields and the closure of `Self.make` are written out once per field, and
// each copy reads the tables of the check made for that field's type
// (docs/09-backend.md §9.2, §9.8).

/// What the builder of one adopted default knows of its walks.
struct Reflection {
    /// The adopting type.
    let target: TypeID
    /// The file number under which each field's tables are.
    let copies: [Int: FileID]
    /// Which field each walk variable in scope stands for.
    var fields: [BindingID: Int] = [:]
    /// What each of them is called, for what runs at compile time.
    var names: [BindingID: String] = [:]
}

/// Where a `return` goes inside the closure of `Self.make`, which is written
/// out in the function.
struct ClosureReturn {
    let destination: MIRPlace?
    let exit: BlockID
    /// The frames that stay when it is taken.
    let depth: Int
}

extension MIRLowering {
    /// Whether `symbol` is a default that a type adopts by `derive`.
    func isReflectiveDefault(_ symbol: SymbolID) -> Bool {
        guard case .func(let f) = program.symbols[symbol], let owner = f.ownerType,
              case .protocol(let p) = program.symbols[owner] else { return false }
        return p.reflectiveDefaults[f.name]?.symID == symbol
    }

    func reflection(of symbol: SymbolID, _ arguments: Arguments) -> Reflection? {
        guard isReflectiveDefault(symbol), case .func(let f) = program.symbols[symbol], let owner = f.ownerType,
              case .type(let written) = arguments[owner] else { return nil }
        let target = concrete(written, arguments)
        guard case .nominal(let record, _) = program.types[target] else { return nil }
        let key = ReflectiveDefaultKey(protocolSym: owner, target: record, name: f.name)
        return Reflection(target: target, copies: program.reflectiveCopies[key] ?? [:])
    }
}

extension FunctionBuilder {
    /// Whether `expr` is `Type.of(Self).fields`.
    private func isFieldsOfSelf(_ expr: ExprID) -> Bool {
        guard case .member(let typeOf, "fields") = ast.arena[expr].kind, case .typeOf(let type) = ast.arena[typeOf].kind,
              case .named(let path, let args) = ast.arena[type].kind else { return false }
        return path.joined == "Self" && args.isEmpty
    }

    /// The field that `expr` names, if it is the variable of a walk.
    private func walkField(_ expr: ExprID) -> Int? {
        guard let reflection, case .local(let id)? = program.lowering.names[file]?[expr] else { return nil }
        return reflection.fields[id]
    }

    /// Runs `body` with the tables of one field's copy, `binding` being it.
    private mutating func inCopy(
        _ field: Int, _ binding: BindingID, named name: String?, _ body: (inout FunctionBuilder) throws -> Void
    ) throws {
        let saved = file
        defer {
            file = saved
            reflection?.fields[binding] = nil
            reflection?.names[binding] = nil
        }
        // Of two walks, one in the other, the check knows the field of the outer.
        if reflection?.fields.isEmpty == true { file = reflection?.copies[field] ?? saved }
        reflection?.fields[binding] = field
        reflection?.names[binding] = name
        try body(&self)
    }

    /// The fields that the walks in scope are at, as compile-time code reads them.
    var walkedFields: [String: ComptimeValue] {
        guard let reflection, !reflection.names.isEmpty,
              let fields = properties.layout.layout(of: reflection.target)?.fields else { return [:] }
        var found: [String: ComptimeValue] = [:]
        for (binding, name) in reflection.names {
            guard let index = reflection.fields[binding], let field = fields.first(where: { $0.declIndex == index }) else { continue }
            found[name] = .fieldValue(ownerType: reflection.target, field: field)
        }
        return found
    }

    /// `for f in Type.of(Self).fields`: the body once for each field, in order.
    /// `false` if the loop is another.
    mutating func lowerWalk(
        label: String?, pattern: PatternID, iterable: ExprID, body: Block, _ span: SourceSpan
    ) throws -> Bool {
        guard let target = reflection?.target, isFieldsOfSelf(iterable) else { return false }
        let after = newBlock(span)
        for field in properties.fields(of: target).indices {
            let next = newBlock(span)
            loops.append(Loop(label: label, continueTo: next, breakTo: after, breakDepth: frames.count, continueDepth: frames.count))
            try inCopy(field, .pattern(pattern), named: ast.arena.boundName(of: pattern)) { try $0.lowerBlock(body, into: nil) }
            loops.removeLast()
            go(to: next)
        }
        go(to: after)
        return true
    }

    /// `Self.make({ f => ... })`: each field is what the body gives for it.
    /// `false` if the call is another.
    mutating func lowerMake(_ callee: ExprID, _ args: [CallArg], into destination: MIRPlace?) throws -> Bool {
        guard let target = reflection?.target, args.count == 1,
              case .member(let base, "make") = ast.arena[callee].kind,
              ast.arena[base].kind == .selfUpper || ast.arena[base].kind == .ident("Self"),
              case .closure(_, let params, let body) = ast.arena[args[0].expr].kind else { return false }
        let span = ast.arena[callee].span
        var parts: [Operand] = []
        for (field, type) in properties.fields(of: target).enumerated() {
            let made = temporary(type, span)
            let into = type == types.unitType ? nil : MIRPlace.local(made)
            let exit = newBlock(span)
            let outer = closureReturn, outerLoops = loops
            closureReturn = ClosureReturn(destination: into, exit: exit, depth: frames.count)
            loops = []
            try inCopy(field, .closureParameter(args[0].expr, 0), named: params.first) { try $0.lowerBlock(body, into: into) }
            go(to: exit)
            (closureReturn, loops) = (outer, outerLoops)
            parts.append(consumption(.local(made)))
        }
        if let destination { emit(.assign(destination, .aggregate(target, case: nil, parts)), span) }
        return true
    }

    /// `value[f]`, the field of `value` that a walk is at.
    mutating func reflectedPlace(_ base: ExprID, _ args: [BracketArg], _ span: SourceSpan) throws -> LazyPlace? {
        guard args.count == 1, case .arg(let argument) = args[0].kind, let field = walkField(argument.expr) else {
            return nil
        }
        let inner: LazyPlace
        if let lazy = try lazyPlace(base) {
            inner = lazy
        } else {
            let value = try materialize(base)
            inner = { _ in value }
        }
        return { b in try inner(&b).appending(.field(field)) }
    }

    /// What is read of the field itself: `f.name`, `f.offset` and `f.size`.
    mutating func lowerFieldFact(_ base: ExprID, _ name: String, into destination: MIRPlace?, _ span: SourceSpan) throws -> Bool {
        guard let target = reflection?.target, let field = walkField(base), case .nominal(let record, _) = types[target],
              case .struct(let s) = symbols[record] else { return false }
        let value: Constant
        if name == "name" {
            value = .string(Array(s.fields[field].name.utf8), types.strConstType)
        } else {
            guard name == "offset" || name == "size",
                  let found = properties.layout.layout(of: target)?.fields.first(where: { $0.name == s.fields[field].name })
            else { throw Unlowered(span: span, what: "this of a field") }
            value = .int(UInt64(name == "offset" ? found.offset : found.size), types.intType)
        }
        if let destination { emit(.assign(destination, .use(.constant(value))), span) }
        return true
    }

    /// A `comptime if` or `match` on the field's kind, or on the configuration,
    /// keeps one branch. `false` if `expr` is not one in this copy.
    mutating func lowerFieldChoice(_ expr: ExprID, into destination: MIRPlace?) throws -> Bool {
        let field = reflection == nil ? nil : program.lowering.fieldChoices[file]?[expr]
        guard let choice = field ?? program.lowering.cfgChoices[file]?[expr] else { return false }
        return try lowerChoice(choice, of: expr, into: destination)
    }

    /// The `if` or `match` after a `comptime`, where the generic arguments decide
    /// it: only the branch they choose is there.
    mutating func lowerComptimeChoice(_ expr: ExprID, into destination: MIRPlace?) throws -> Bool {
        if try lowerFieldChoice(expr, into: destination) { return true }
        switch ast.arena[expr].kind {
        case .if(.expr, _, _), .match: break
        default: return false
        }
        if let choice = lowering.evaluator.evaluateChoice(of: expr, in: ast.fileID, typeSubst: arguments, locals: walkedFields, reading: file) {
            return try lowerChoice(choice, of: expr, into: destination)
        }
        // What could not be decided is not decided when the program runs.
        if lowering.diagnostics.hasErrors { return true }
        throw Unlowered(span: ast.arena[expr].span, what: "the choice of this `comptime if` or `match`")
    }

    private mutating func lowerChoice(_ choice: Int, of expr: ExprID, into destination: MIRPlace?) throws -> Bool {
        switch ast.arena[expr].kind {
        case .if(_, let thenBlock, let elseBranch):
            if choice == 0 {
                try lowerBlock(thenBlock, into: elseBranch == nil ? nil : destination)
            } else {
                switch elseBranch {
                case .block(let block): try lowerBlock(block, into: destination)
                // An `else if` of a `comptime if` is one too.
                case .expr(let other):
                    if !(try lowerComptimeChoice(other, into: destination)) { try lower(other, into: destination) }
                case nil: break
                }
            }
        case .match(_, _, let arms):
            switch arms[choice].body {
            case .block(let block): try lowerBlock(block, into: destination)
            case .stmt(let id):
                if let destination, case .expr(let value) = ast.arena[id].kind, type(of: value) != types.neverType {
                    try scoped(block: false, ast.arena[id].span) { try $0.lower(value, into: destination) }
                } else {
                    try lowerStatement(id)
                }
            }
        default:
            return false
        }
        return true
    }
}
