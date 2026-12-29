import VestraCore

public enum TokenKind: Equatable, Hashable, Sendable {
    // End of file
    case eof

    // Identifiers & Literals
    case ident
    case intLiteral
    case floatLiteral
    case stringLiteral
    case byteStringLiteral
    case byteCharLiteral

    // Keywords (56 from SPEC.md §14; `addr` and `asm` are contextual)
    case kwModule
    case kwImport
    case kwForbid
    case kwFunc
    case kwStruct
    case kwEnum
    case kwProtocol
    case kwExtension
    case kwDeinit
    case kwLet
    case kwVar
    case kwConst
    case kwStatic
    case kwReturn
    case kwIf
    case kwElse
    case kwMatch
    case kwCase
    case kwDefault
    case kwFor
    case kwIn
    case kwWhile
    case kwBreak
    case kwContinue
    case kwDo
    case kwCatch
    case kwThrow
    case kwThrows
    case kwWith
    case kwUsing
    case kwWhere
    case kwComptime
    case kwCopy
    case kwInout
    case kwSink
    case kwNonescaping
    case kwSome
    case kwDyn
    case kwLinear
    case kwUnique
    case kwTry
    case kwAs
    case kwDerive
    case kwTrue
    case kwFalse
    case kwNil
    case kwSelfLower // self
    case kwSelfUpper // Self
    case kwTypealias
    case kwDefer
    case kwCapability
    case kwFn
    case kwPrivate
    case kwInternal
    case kwPackage
    case kwPublic

    // Delimiters & Punctuation
    case lParen       // (
    case rParen       // )
    case lBracket     // [
    case rBracket     // ]
    case lBrace       // {
    case rBrace       // }
    case comma        // ,
    case colon        // :
    case semicolon    // ;
    case at           // @
    case dot          // .
    case dotDot       // ..
    case dotDotLt     // ..<
    case questionDot  // ?.
    case question     // ?
    case questionQuestion // ??
    case arrow        // ->
    case fatArrow     // =>

    // Operators
    case plus         // +
    case minus        // -
    case star         // *
    case slash        // /
    case percent      // %
    case ampPlus      // &+
    case ampMinus     // &-
    case ampStar      // &*
    case amp          // &
    case pipe         // |
    case caret        // ^
    case tilde        // ~
    case bang         // !
    case lt           // <
    case ltEq         // <=
    case gt           // >
    case gtEq         // >=
    case eq           // =
    case eqEq         // ==
    case bangEq       // !=
    case ampAmp       // &&
    case pipePipe     // ||
    case ltLt         // <<
    case gtGt         // >>

    // Compound assignment
    case plusEq       // +=
    case minusEq      // -=
    case ampPlusEq    // &+=
    case ampMinusEq   // &-=
    case ampStarEq    // &*=
    case starEq       // *=
    case slashEq      // /=
    case percentEq    // %=
    case ampEq        // &=
    case pipeEq       // |=
    case caretEq      // ^=
    case ltLtEq       // <<=
    case gtGtEq       // >>=

    /// Whether this token is a binary operator that has NO prefix form (SPEC §3 rule 3).
    /// Every binary operator except `-` and `&`.
    public var isNonPrefixBinaryOp: Bool {
        switch self {
        case .star, .slash, .percent, .ampStar,
             .plus, .ampPlus, .ampMinus,
             .ltLt, .gtGt,
             .caret, .pipe,
             .dotDot, .dotDotLt,
             .eqEq, .bangEq, .lt, .ltEq, .gt, .gtEq,
             .ampAmp, .pipePipe, .questionQuestion,
             .kwAs:
            return true
        default:
            return false
        }
    }

    /// Whether a line ending with this token continues the statement across a newline (SPEC §3 rule 2).
    public var continuesLineAtEnd: Bool {
        switch self {
        case .dot, .questionDot, .comma, .eq, .colon,
             .plus, .minus, .star, .slash, .percent,
             .ampPlus, .ampMinus, .ampStar,
             .amp, .pipe, .caret,
             .lt, .ltEq, .gt, .gtEq, .eqEq, .bangEq,
             .ampAmp, .pipePipe, .ltLt, .gtGt,
             .dotDot, .dotDotLt, .questionQuestion,
             .ampPlusEq, .ampMinusEq, .ampStarEq, .plusEq, .minusEq, .starEq, .slashEq, .percentEq,
             .ampEq, .pipeEq, .caretEq, .ltLtEq, .gtGtEq,
             .arrow, .fatArrow, .kwAs:
            return true
        default:
            return false
        }
    }

    public var isAssignOp: Bool {
        switch self {
        case .eq, .ampPlusEq, .ampMinusEq, .ampStarEq, .plusEq, .minusEq, .starEq, .slashEq, .percentEq,
             .ampEq, .pipeEq, .caretEq, .ltLtEq, .gtGtEq:
            return true
        default:
            return false
        }
    }

    public static func keyword(for text: String) -> TokenKind? {
        switch text {
        case "module": return .kwModule
        case "import": return .kwImport
        case "forbid": return .kwForbid
        case "func": return .kwFunc
        case "struct": return .kwStruct
        case "enum": return .kwEnum
        case "protocol": return .kwProtocol
        case "extension": return .kwExtension
        case "deinit": return .kwDeinit
        case "let": return .kwLet
        case "var": return .kwVar
        case "const": return .kwConst
        case "static": return .kwStatic
        case "return": return .kwReturn
        case "if": return .kwIf
        case "else": return .kwElse
        case "match": return .kwMatch
        case "case": return .kwCase
        case "default": return .kwDefault
        case "for": return .kwFor
        case "in": return .kwIn
        case "while": return .kwWhile
        case "break": return .kwBreak
        case "continue": return .kwContinue
        case "do": return .kwDo
        case "catch": return .kwCatch
        case "throw": return .kwThrow
        case "throws": return .kwThrows
        case "with": return .kwWith
        case "using": return .kwUsing
        case "where": return .kwWhere
        case "comptime": return .kwComptime
        case "copy": return .kwCopy
        case "inout": return .kwInout
        case "sink": return .kwSink
        case "nonescaping": return .kwNonescaping
        case "some": return .kwSome
        case "dyn": return .kwDyn
        case "linear": return .kwLinear
        case "unique": return .kwUnique
        case "try": return .kwTry
        case "as": return .kwAs
        case "derive": return .kwDerive
        case "true": return .kwTrue
        case "false": return .kwFalse
        case "nil": return .kwNil
        case "self": return .kwSelfLower
        case "Self": return .kwSelfUpper
        case "typealias": return .kwTypealias
        case "defer": return .kwDefer
        case "capability": return .kwCapability
        case "fn": return .kwFn
        case "private": return .kwPrivate
        case "internal": return .kwInternal
        case "package": return .kwPackage
        case "public": return .kwPublic
        default: return nil
        }
    }
}

public struct Token: Equatable, Sendable {
    public let kind: TokenKind
    public let span: SourceSpan
    public let hasLeadingNewline: Bool
    /// Captured `// Safety: ...` comment immediately preceding this token, if any.
    public let leadingSafetyComment: String?

    public init(
        kind: TokenKind,
        span: SourceSpan,
        hasLeadingNewline: Bool,
        leadingSafetyComment: String? = nil
    ) {
        self.kind = kind
        self.span = span
        self.hasLeadingNewline = hasLeadingNewline
        self.leadingSafetyComment = leadingSafetyComment
    }
}
