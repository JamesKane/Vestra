import VestraCore
import VestraSyntax

/// Exact syntactic roles for context-sensitive tokens, derived from the parsed AST.
///
/// Storing byte-start offsets lets the token-stream formatter disambiguate every
/// context-dependent token (`-`, `!`, `&`, `?`, `??`, `.`, `..`, `..<`, `]`, `{`, `@attr`)
/// without heuristics.
struct TokenRoles: Sendable {
    /// Prefix unary operators: `-x`, `!x`, `~x`, `&x` (inout args / `with` / `asm`), `-1` in patterns.
    var unaryOpStarts: Set<UInt32> = []
    /// Postfix operators: `expr!`, `T?`, `T??`, `pat?`, `pat??`.
    var postfixStarts: Set<UInt32> = []
    /// `?` or `!` immediately following `try` (`try?`, `try!`).
    var tryModStarts: Set<UInt32> = []
    /// Binary range operators `..` and `..<`.
    var rangeOpStarts: Set<UInt32> = []
    /// Closing `]` of a fixed array type `[N]T` (no space between `]` and `T`).
    var arrayTypeRBracketStarts: Set<UInt32> = []
    /// Leading-dot implicit member / enum case shorthand (`.ok`, `.dot`).
    var leadingDotStarts: Set<UInt32> = []
    /// Opening `{` of a `match` expression body.
    var matchBraceStarts: Set<UInt32> = []
    /// Identifier token of an attribute that takes no parenthesized argument list (e.g. `@nopanic`).
    var noArgAttributeNameStarts: Set<UInt32> = []
    /// Contextual `read` parameter mode keyword (needs space before `(` or `[` in `read (Int, Int)` / `read [4]UInt8`).
    var contextualReadStarts: Set<UInt32> = []

    static func analyze(ast: SourceFileAST, file: SourceFile, tokens: [Token]) -> TokenRoles {
        var roles = TokenRoles()

        // Fast lookup tables from token start/end byte offset to token index.
        var byStart: [UInt32: Int] = [:]
        var byEnd: [UInt32: Int] = [:]
        byStart.reserveCapacity(tokens.count)
        byEnd.reserveCapacity(tokens.count)
        for (i, tok) in tokens.enumerated() where tok.kind != .eof {
            byStart[tok.span.start] = i
            byEnd[tok.span.end] = i
        }

        func tokenIndex(atOrAfter offset: UInt32) -> Int? {
            var lo = 0
            var hi = tokens.count
            while lo < hi {
                let mid = (lo + hi) / 2
                if tokens[mid].span.start < offset {
                    lo = mid + 1
                } else {
                    hi = mid
                }
            }
            return lo < tokens.count && tokens[lo].kind != .eof ? lo : nil
        }

        func markInoutAmp(before exprSpan: SourceSpan, within containerSpan: SourceSpan) {
            guard var idx = tokenIndex(atOrAfter: containerSpan.start) else { return }
            var found: UInt32? = nil
            while idx < tokens.count && tokens[idx].span.start < exprSpan.start {
                if tokens[idx].kind == .amp {
                    found = tokens[idx].span.start
                }
                idx += 1
            }
            if let ampStart = found {
                roles.unaryOpStarts.insert(ampStart)
            }
        }

        func markContextualRead(before typeSpan: SourceSpan) {
            guard let typeIdx = byStart[typeSpan.start], typeIdx > 0 else { return }
            let prev = tokens[typeIdx - 1]
            if prev.kind == .ident {
                let text = String(decoding: file.bytes[Int(prev.span.start)..<Int(prev.span.end)], as: UTF8.self)
                if text == "read" {
                    roles.contextualReadStarts.insert(prev.span.start)
                }
            }
        }

        // 1. Expressions
        for expr in ast.arena.exprs {
            switch expr.kind {
            case .unary:
                roles.unaryOpStarts.insert(expr.span.start)

            case .forceUnwrap:
                if let idx = byEnd[expr.span.end], tokens[idx].kind == .bang {
                    roles.postfixStarts.insert(tokens[idx].span.start)
                }

            case .try(let kind, _):
                if (kind == .optional || kind == .force),
                   let tryIdx = byStart[expr.span.start],
                   tryIdx + 1 < tokens.count
                {
                    let next = tokens[tryIdx + 1]
                    if next.kind == .question || next.kind == .bang {
                        roles.tryModStarts.insert(next.span.start)
                    }
                }

            case .binary(let op, let lhs, let rhs):
                if op == .rangeClosed || op == .rangeHalfOpen {
                    let lhsEnd = ast.arena[lhs].span.end
                    let rhsStart = ast.arena[rhs].span.start
                    if var idx = tokenIndex(atOrAfter: lhsEnd) {
                        var opStart: UInt32? = nil
                        while idx < tokens.count && tokens[idx].span.start < rhsStart {
                            if tokens[idx].kind == .dotDot || tokens[idx].kind == .dotDotLt {
                                opStart = tokens[idx].span.start
                            }
                            idx += 1
                        }
                        if let opStart {
                            roles.rangeOpStarts.insert(opStart)
                        }
                    }
                }

            case .implicitMember:
                roles.leadingDotStarts.insert(expr.span.start)

            case .call(_, let args):
                for arg in args where arg.isInout {
                    markInoutAmp(before: ast.arena[arg.expr].span, within: arg.span)
                }

            case .bracketApply(_, let args):
                for arg in args {
                    if case .arg(let callArg) = arg.kind, callArg.isInout {
                        markInoutAmp(before: ast.arena[callArg.expr].span, within: callArg.span)
                    }
                }

            case .match(_, _, let arms):
                if let firstArm = arms.first, let armIdx = byStart[firstArm.span.start] {
                    var idx = armIdx - 1
                    while idx >= 0 && tokens[idx].kind == .semicolon {
                        idx -= 1
                    }
                    if idx >= 0 && tokens[idx].kind == .lBrace {
                        roles.matchBraceStarts.insert(tokens[idx].span.start)
                    }
                } else if let endIdx = byEnd[expr.span.end] {
                    var idx = endIdx - 1
                    while idx >= 0 && tokens[idx].kind == .semicolon {
                        idx -= 1
                    }
                    if idx >= 0 && tokens[idx].kind == .lBrace {
                        roles.matchBraceStarts.insert(tokens[idx].span.start)
                    }
                }

            default:
                break
            }
        }

        // 2. Type expressions
        for ty in ast.arena.types {
            switch ty.kind {
            case .optional:
                if let idx = byEnd[ty.span.end],
                   tokens[idx].kind == .question || tokens[idx].kind == .questionQuestion
                {
                    roles.postfixStarts.insert(tokens[idx].span.start)
                }

            case .array(let count, let element):
                let countEnd = ast.arena[count].span.end
                let elemStart = ast.arena[element].span.start
                if var idx = tokenIndex(atOrAfter: countEnd) {
                    var rBracket: UInt32? = nil
                    while idx < tokens.count && tokens[idx].span.start < elemStart {
                        if tokens[idx].kind == .rBracket {
                            rBracket = tokens[idx].span.start
                        }
                        idx += 1
                    }
                    if let rBracket {
                        roles.arrayTypeRBracketStarts.insert(rBracket)
                    }
                }

            case .function(_, _, _, _, _, let params, _, _):
                for param in params where param.mode == .read {
                    markContextualRead(before: ast.arena[param.type].span)
                }

            default:
                break
            }
        }

        // 2b. Declarations & closure heads (`read` parameter mode)
        for decl in ast.arena.decls {
            if case .function(let fn) = decl.kind {
                for param in fn.params where param.mode == .read {
                    markContextualRead(before: ast.arena[param.type].span)
                }
            }
        }
        for head in ast.arena.closureHeads.values {
            for (mode, ty) in zip(head.paramModes, head.paramTypes) {
                if mode == .read, let ty {
                    markContextualRead(before: ast.arena[ty].span)
                }
            }
        }

        // 3. Patterns
        for pat in ast.arena.patterns {
            switch pat.kind {
            case .intLiteral(_, let isNegative) where isNegative:
                roles.unaryOpStarts.insert(pat.span.start)

            case .floatLiteral(let text) where text.hasPrefix("-"):
                roles.unaryOpStarts.insert(pat.span.start)

            case .enumCase:
                roles.leadingDotStarts.insert(pat.span.start)

            case .optionalSome:
                if let idx = byEnd[pat.span.end],
                   tokens[idx].kind == .question || tokens[idx].kind == .questionQuestion
                {
                    roles.postfixStarts.insert(tokens[idx].span.start)
                }

            default:
                break
            }
        }

        // 4. Statements (`with` and `asm` inout `&` operands)
        for stmt in ast.arena.stmts {
            switch stmt.kind {
            case .with(let bindings, _, _):
                for binding in bindings where binding.isInout {
                    if let val = binding.value {
                        markInoutAmp(before: ast.arena[val].span, within: binding.span)
                    }
                }

            case .asm(let args, _):
                for arg in args {
                    let operands: [AsmOperand]
                    switch arg.kind {
                    case .input(let ops), .output(let ops), .inout(let ops),
                         .lateOutput(let ops), .constant(let ops), .symbol(let ops):
                        operands = ops
                    case .volatile, .clobbers, .options:
                        operands = []
                    }
                    for op in operands where op.isInout {
                        markInoutAmp(before: ast.arena[op.expr].span, within: op.span)
                    }
                }

            default:
                break
            }
        }

        // 5. Attributes
        for attr in ast.allAttributes {
            for arg in attr.args where arg.isInout {
                markInoutAmp(before: ast.arena[arg.expr].span, within: arg.span)
            }
            if let atIdx = byStart[attr.span.start], atIdx + 1 < tokens.count {
                let nameTok = tokens[atIdx + 1]
                if nameTok.span.end == attr.span.end {
                    roles.noArgAttributeNameStarts.insert(nameTok.span.start)
                }
            }
        }

        return roles
    }
}
