import VestraCore
import VestraDiagnostics
import VestraSyntax

/// Computed ABI layout for a single struct/tuple/enum-payload field (§6.3, §10).
public struct FieldLayout: Equatable, Sendable {
    public let name: String
    public let type: TypeID
    public let offset: Int
    public let size: Int
    public let bitOffset: Int?
    public let bitWidth: Int?
    public let declIndex: Int

    public init(
        name: String,
        type: TypeID,
        offset: Int,
        size: Int,
        bitOffset: Int? = nil,
        bitWidth: Int? = nil,
        declIndex: Int
    ) {
        self.name = name
        self.type = type
        self.offset = offset
        self.size = size
        self.bitOffset = bitOffset
        self.bitWidth = bitWidth
        self.declIndex = declIndex
    }
}

/// Complete target-specific ABI layout for a Vestra type (§6.3, §9, §12.1).
public struct TypeLayoutInfo: Equatable, Sendable {
    public let size: Int
    public let alignment: Int
    public let hasPadding: Bool
    public let fields: [FieldLayout]
    public let isUnion: Bool
    public let isPacked: Bool

    public init(
        size: Int,
        alignment: Int,
        hasPadding: Bool,
        fields: [FieldLayout] = [],
        isUnion: Bool = false,
        isPacked: Bool = false
    ) {
        self.size = size
        self.alignment = alignment
        self.hasPadding = hasPadding
        self.fields = fields
        self.isUnion = isUnion
        self.isPacked = isPacked
    }
}

/// Parsed `@repr(...)` configuration on a struct or enum declaration (§6.3).
public struct ReprOptions: Equatable, Sendable {
    public var isC: Bool = false
    public var isPacked: Bool = false
    public var isUnion: Bool = false
    public var minAlign: Int = 1

    public init(isC: Bool = false, isPacked: Bool = false, isUnion: Bool = false, minAlign: Int = 1) {
        self.isC = isC
        self.isPacked = isPacked
        self.isUnion = isUnion
        self.minAlign = minAlign
    }
}

/// The one layout engine: `Type.of(T)` in `comptime` and in types, the checker's
/// size questions and code generation all read it, so they cannot disagree (§6.3).
public final class TargetLayout {
    public let target: TargetConfig
    private let types: TypeTable
    private let symbols: SymbolTable
    private let rules: SemaRules
    private let asts: [FileID: SourceFileAST]
    private var cache: [TypeID: TypeLayoutInfo] = [:]
    private var visiting: Set<TypeID> = []

    public init(program: TypedProgram, target: TargetConfig? = nil) {
        self.target = target ?? program.target
        self.types = program.types
        self.symbols = program.symbols
        self.rules = program.rules
        self.asts = program.asts
    }

    public init(
        target: TargetConfig,
        types: TypeTable,
        symbols: SymbolTable,
        rules: SemaRules,
        asts: [FileID: SourceFileAST]
    ) {
        self.target = target
        self.types = types
        self.symbols = symbols
        self.rules = rules
        self.asts = asts
    }

    /// Validates `@repr(...)` and `@bits(N)` attributes on all user-defined structs and enums.
    public func validateAllDeclarations(diagnostics: DiagnosticEngine) {
        for symIdx in 0..<symbols.symbols.count {
            let symID = SymbolID(UInt32(symIdx))
            guard case .struct(let s) = symbols[symID], !s.isBuiltin else { continue }
            let repr = parseRepr(attributes: s.attributes, declFileID: s.declFileID, diagnostics: diagnostics)

            if repr.isPacked && repr.isUnion {
                diagnostics.error(.typeMismatch, "`@repr(packed)` and `@repr(union)` cannot be combined on `\(s.name)`", at: s.span)
            }
            if repr.isUnion {
                for f in s.fields {
                    if !rules.isTrivial(f.type) {
                        diagnostics.error(
                            .typeMismatch,
                            "`@repr(union)` field `\(f.name)` of `\(s.name)` must be `Trivial` (§6.3)",
                            at: f.span
                        )
                    }
                }
            }
            for f in s.fields {
                if let bits = parseBitsAttribute(attributes: f.attributes, declFileID: s.declFileID, diagnostics: diagnostics) {
                    if !repr.isPacked {
                        diagnostics.error(
                            .typeMismatch,
                            "`@bits(\(bits))` on field `\(f.name)` is only allowed in a `@repr(packed)` struct (§6.3)",
                            at: f.span
                        )
                    }
                    if case .nominal(let inner, _) = types[f.type], case .enum(let e) = symbols[inner], e.rawType != nil {
                        // The cases are the values of the field and no others: one that did
                        // not fit could not be stored (§6.3).
                        let values = Set(e.cases.compactMap { c -> Int64? in
                            if case .int(let n) = c.rawValue, c.payloads.isEmpty { return n }
                            return nil
                        })
                        if !(bits > 0 && bits <= 16 && e.cases.count == 1 << bits
                            && (0..<(1 << bits)).allSatisfy { values.contains(Int64($0)) }) {
                            diagnostics.error(
                                .typeMismatch,
                                "`@bits(\(bits))` on field `\(f.name)` needs an enum whose cases are exactly the values of \(bits) bits\(bits > 0 && bits <= 16 ? ", `0..<\(1 << bits)`" : ": an enum takes 1 to 16") (§6.3)",
                                at: f.span
                            )
                        }
                    } else if let maxBits = bitWidthOfBitfieldType(f.type) {
                        if bits <= 0 || bits > maxBits {
                            diagnostics.error(
                                .typeMismatch,
                                "`@bits(\(bits))` on field `\(f.name)` must be in `1...\(maxBits)`",
                                at: f.span
                            )
                        }
                    } else {
                        diagnostics.error(
                            .typeMismatch,
                            "`@bits(\(bits))` on field `\(f.name)` requires an integer or `Bool` field type",
                            at: f.span
                        )
                    }
                }
            }
        }
    }

    /// Computes the full target ABI layout of `typeID`, returning `nil` for unsized or unresolved generic types.
    public func layout(of typeID: TypeID) -> TypeLayoutInfo? {
        if let cached = cache[typeID] { return cached }
        if visiting.contains(typeID) { return nil }
        visiting.insert(typeID)
        defer { visiting.remove(typeID) }

        guard let computed = computeLayout(of: typeID) else { return nil }
        cache[typeID] = computed
        return computed
    }

    /// Computes payload field layouts for an enum case (used by `Type.of(T).cases`).
    /// Where an enum's tag and payloads are: the tag first, and every payload
    /// at the same offset (§9.6).
    public func enumShape(of typeID: TypeID) -> (tagSize: Int, payloadOffset: Int)? {
        if case .optional(let inner) = types[typeID], let whole = layout(of: typeID) {
            // No tag where null stands for `nil`.
            if isNeverNull(inner) { return (0, 0) }
            return (1, alignUp(1, to: max(1, whole.alignment)))
        }
        if case .errorSet = types[typeID], let whole = layout(of: typeID) {
            let align = max(1, whole.alignment)
            return (1, alignUp(1, to: align))
        }
        guard case .nominal(let sym, let args) = types[typeID], case .enum(let e) = symbols[sym],
              let whole = layout(of: typeID) else { return nil }
        // `Result[T, Never]` is `T`, with no tag (§9).
        if sym == symbols.resultSym, args.count == 2, case .type(let error) = args[1], error == types.neverType { return (0, 0) }
        let fieldless = e.cases.allSatisfy { $0.payloads.isEmpty }
        if fieldless { return (whole.size, whole.size) }
        let tag = e.cases.count <= 256 ? 1 : (e.cases.count <= 65536 ? 2 : 4)
        let align = max(1, whole.alignment)
        return (tag, (tag + align - 1) / align * align)
    }

    public func enumCaseFields(
        enumSym: SymbolID,
        typeArgs: [TypeArg],
        caseIndex: Int
    ) -> [FieldLayout] {
        guard case .enum(let e) = symbols[enumSym], caseIndex < e.cases.count else { return [] }
        let subst = rules.buildSubstitution(params: e.genericParams, args: typeArgs)
        let c = e.cases[caseIndex]
        var offset = 0
        var result: [FieldLayout] = []
        for (i, payload) in c.payloads.enumerated() {
            let pTy = rules.substitute(payload.type, with: subst)
            guard let pl = layout(of: pTy) else { continue }
            offset = alignUp(offset, to: pl.alignment)
            result.append(FieldLayout(
                name: payload.label ?? "\(i)",
                type: pTy,
                offset: offset,
                size: pl.size,
                declIndex: i
            ))
            offset += pl.size
        }
        return result
    }

    /// A case's fields with offsets from the start of the whole value (§10).
    public func caseFieldsInValue(enumType typeID: TypeID, caseIndex: Int) -> [FieldLayout] {
        guard case .nominal(let sym, let args) = types[typeID], let shape = enumShape(of: typeID) else { return [] }
        return enumCaseFields(enumSym: sym, typeArgs: args, caseIndex: caseIndex).map {
            FieldLayout(name: $0.name, type: $0.type, offset: shape.payloadOffset + $0.offset,
                        size: $0.size, declIndex: $0.declIndex)
        }
    }

    // MARK: - Core Layout Computation

    private func computeLayout(of typeID: TypeID) -> TypeLayoutInfo? {
        let ptrBytes = target.pointerBytes
        switch types[typeID] {
        case .primitive(let p):
            return TypeLayoutInfo(
                size: p.byteSize(pointerBytes: ptrBytes),
                alignment: p.alignment(pointerBytes: ptrBytes),
                hasPadding: false
            )

        case .intLiteral:
            return TypeLayoutInfo(size: ptrBytes, alignment: ptrBytes, hasPadding: false)

        case .floatLiteral:
            return TypeLayoutInfo(size: 8, alignment: 8, hasPadding: false)

        case .function(_, _, let isNonescaping, _, _, let row, _, _):
            // §7.4: a `nonescaping` value is a code address and the address of
            // its captures, and, where its row holds `Suspend`, the stack the
            // call needs (§12.7). Any other function value is one address.
            let words = !isNonescaping ? 1 : row.contains { isSuspend($0.cap) } ? 3 : 2
            return TypeLayoutInfo(size: ptrBytes * words, alignment: ptrBytes, hasPadding: false)

        case .closure(let index):
            // §7.4: an escaping closure holds its captures inline, at their own size.
            let captures = types.closures[index].captures
            return computeAggregateLayout(captures.map { (name: $0.name, type: $0.type) })

        case .errorSet(let members):
            // §9: unspecified; a tagged union of the members.
            return computeSumLayout(variantPayloadTypes: members.map { [$0] }, rawType: nil)

        case .dynBound:
            // Fat pointer (data ptr + witness table ptr)
            return TypeLayoutInfo(size: ptrBytes * 2, alignment: ptrBytes, hasPadding: false)

        case .array(let elem, let count):
            guard let n = count.asInt, n >= 0, let elemL = layout(of: elem) else { return nil }
            let stride = alignUp(elemL.size, to: elemL.alignment)
            let hasPad = elemL.hasPadding || (n > 0 && stride != elemL.size)
            return TypeLayoutInfo(size: stride * n, alignment: elemL.alignment, hasPadding: hasPad)

        case .tuple(let elems):
            return computeTupleLayout(elems)

        case .optional(let inner):
            // §9: an optional pointer or function pointer is one machine word,
            // with null as `nil`. No other niche is used.
            if isNeverNull(inner) {
                return TypeLayoutInfo(size: ptrBytes, alignment: ptrBytes, hasPadding: false)
            }
            guard let innerL = layout(of: inner) else { return nil }
            let payloadOff = alignUp(1, to: innerL.alignment)
            let total = alignUp(payloadOff + innerL.size, to: innerL.alignment)
            let hasPad = innerL.hasPadding || payloadOff > 1 || total > payloadOff + innerL.size
            return TypeLayoutInfo(size: total, alignment: innerL.alignment, hasPadding: hasPad)

        case .nominal(let sym, let args):
            if sym == symbols.ptrSym || sym == symbols.mutPtrSym {
                return TypeLayoutInfo(size: ptrBytes, alignment: ptrBytes, hasPadding: false)
            }
            if sym == symbols.fiberSym {
                // §12.7: one word.
                return TypeLayoutInfo(size: ptrBytes, alignment: ptrBytes, hasPadding: false)
            }
            if sym == symbols.spanSym || sym == symbols.mutSpanSym {
                return TypeLayoutInfo(size: ptrBytes * 2, alignment: ptrBytes, hasPadding: false)
            }
            if sym == symbols.mutChunksSym {
                return TypeLayoutInfo(size: ptrBytes * 3, alignment: ptrBytes, hasPadding: false)
            }
            if sym == symbols.rawCellSym, case .type(let inner) = args.first {
                // §12.1: RawCell[T] has the size, alignment, and layout of T.
                return layout(of: inner)
            }
            if sym == symbols.atomicSym, case .type(let inner) = args.first, let innerL = layout(of: inner) {
                // §12.1: Atomic[T] has the size of T and alignment equal to its size.
                return TypeLayoutInfo(
                    size: innerL.size,
                    alignment: max(1, innerL.size),
                    hasPadding: innerL.hasPadding
                )
            }
            if sym == symbols.resultSym, args.count == 2,
               case .type(let okTy) = args[0], case .type(let errTy) = args[1]
            {
                // §9: `Result[T, Never]` has the layout of `T`.
                if errTy == types.neverType { return layout(of: okTy) }
                return computeSumLayout(variantPayloadTypes: [[okTy], [errTy]], rawType: nil)
            }

            switch symbols[sym] {
            case .struct(let s):
                return computeStructLayout(s, args: args)
            case .enum(let e):
                let subst = rules.buildSubstitution(params: e.genericParams, args: args)
                let variants = e.cases.map { c in c.payloads.map { rules.substitute($0.type, with: subst) } }
                return computeSumLayout(variantPayloadTypes: variants, rawType: e.rawType)
            default:
                return nil
            }

        default:
            return nil
        }
    }

    private func isSuspend(_ cap: TypeID) -> Bool {
        if case .nominal(let sym, _) = types[cap] { return sym == symbols.builtinCapabilities["Suspend"] }
        return false
    }

    /// Whether no value of `type` is the zero word (§9).
    private func isNeverNull(_ type: TypeID) -> Bool {
        switch types[type] {
        case .nominal(let sym, _):
            return sym == symbols.ptrSym || sym == symbols.mutPtrSym
        case .function(let traits, _, let isNonescaping, _, _, _, _, _):
            return !isNonescaping && !traits.isDisjoint(with: [.pointer, .named, .interrupt])
        default:
            return false
        }
    }

    /// Members that the compiler orders as it likes, by descending alignment (§6.3).
    private func computeAggregateLayout(_ members: [(name: String, type: TypeID)]) -> TypeLayoutInfo? {
        var resolved: [(index: Int, layout: TypeLayoutInfo)] = []
        for (index, member) in members.enumerated() {
            guard let l = layout(of: member.type) else { return nil }
            resolved.append((index, l))
        }
        resolved.sort { ($1.layout.alignment, $0.index) < ($0.layout.alignment, $1.index) }
        var offset = 0
        var maxAlign = 1
        var hasPad = false
        var fields = [FieldLayout?](repeating: nil, count: members.count)
        for (index, l) in resolved {
            let aligned = alignUp(offset, to: l.alignment)
            if aligned > offset || l.hasPadding { hasPad = true }
            fields[index] = FieldLayout(
                name: members[index].name, type: members[index].type,
                offset: aligned, size: l.size, declIndex: index)
            offset = aligned + l.size
            maxAlign = max(maxAlign, l.alignment)
        }
        let total = alignUp(offset, to: maxAlign)
        if total > offset { hasPad = true }
        return TypeLayoutInfo(size: total, alignment: maxAlign, hasPadding: hasPad, fields: fields.compactMap { $0 })
    }

    private func computeTupleLayout(_ elems: [TypeID]) -> TypeLayoutInfo? {
        var offset = 0
        var maxAlign = 1
        var hasPad = false
        var fields: [FieldLayout] = []

        for (i, elemTy) in elems.enumerated() {
            guard let el = layout(of: elemTy) else { return nil }
            let aligned = alignUp(offset, to: el.alignment)
            if aligned > offset || el.hasPadding { hasPad = true }
            fields.append(FieldLayout(
                name: "\(i)",
                type: elemTy,
                offset: aligned,
                size: el.size,
                declIndex: i
            ))
            offset = aligned + el.size
            maxAlign = max(maxAlign, el.alignment)
        }
        let total = alignUp(offset, to: maxAlign)
        if total > offset { hasPad = true }
        return TypeLayoutInfo(size: total, alignment: maxAlign, hasPadding: hasPad, fields: fields)
    }

    private func computeStructLayout(_ s: StructSymbol, args: [TypeArg]) -> TypeLayoutInfo? {
        let subst = rules.buildSubstitution(params: s.genericParams, args: args)
        // What `@repr` and `@bits` say is read once, when the struct is declared.
        var repr = ReprOptions(isC: s.isC, isPacked: s.isPacked, isUnion: s.isUnion)
        repr.minAlign = max(repr.minAlign, s.minAlign)

        // Resolve each field's concrete type, layout, and optional @bits(N)
        struct ResolvedField {
            let declIndex: Int
            let name: String
            let type: TypeID
            let layout: TypeLayoutInfo
            let bitWidth: Int?
        }

        var resolved: [ResolvedField] = []
        resolved.reserveCapacity(s.fields.count)
        for (idx, f) in s.fields.enumerated() {
            let fTy = rules.substitute(f.type, with: subst)
            guard let fl = layout(of: fTy) else { return nil }
            resolved.append(ResolvedField(declIndex: idx, name: f.name, type: fTy, layout: fl, bitWidth: f.bits))
        }

        // Case 1: @repr(union)
        if repr.isUnion {
            var maxSize = 0
            var maxAlign = repr.minAlign
            var fields: [FieldLayout] = []
            for f in resolved {
                maxSize = max(maxSize, f.layout.size)
                maxAlign = max(maxAlign, f.layout.alignment)
                fields.append(FieldLayout(
                    name: f.name,
                    type: f.type,
                    offset: 0,
                    size: f.layout.size,
                    declIndex: f.declIndex
                ))
            }
            let total = alignUp(maxSize, to: maxAlign)
            let hasPad = total > maxSize || resolved.contains { $0.layout.hasPadding || $0.layout.size < total }
            return TypeLayoutInfo(
                size: total,
                alignment: maxAlign,
                hasPadding: hasPad,
                fields: fields,
                isUnion: true,
                isPacked: false
            )
        }

        // Case 2: @repr(packed) (with optional @bits(N) bitfields)
        if repr.isPacked {
            var bitCursor = 0
            var fields: [FieldLayout] = []
            for f in resolved {
                if let bw = f.bitWidth {
                    let byteOff = bitCursor / 8
                    let bitOff = bitCursor % 8
                    let byteSpan = (bitOff + bw + 7) / 8
                    fields.append(FieldLayout(
                        name: f.name,
                        type: f.type,
                        offset: byteOff,
                        size: byteSpan,
                        bitOffset: bitOff,
                        bitWidth: bw,
                        declIndex: f.declIndex
                    ))
                    bitCursor += bw
                } else {
                    if bitCursor % 8 != 0 {
                        bitCursor = ((bitCursor + 7) / 8) * 8
                    }
                    // `packed(N)` caps each field's alignment at `N`.
                    let byteOff = alignUp(bitCursor / 8, to: min(f.layout.alignment, s.packLimit))
                    bitCursor = byteOff * 8
                    fields.append(FieldLayout(
                        name: f.name,
                        type: f.type,
                        offset: byteOff,
                        size: f.layout.size,
                        declIndex: f.declIndex
                    ))
                    bitCursor += f.layout.size * 8
                }
            }
            let rawBytes = (bitCursor + 7) / 8
            let align = max(repr.minAlign, resolved.map { min($0.layout.alignment, s.packLimit) }.max() ?? 1)
            let total = alignUp(rawBytes, to: align)
            let hasPad = total > rawBytes || (bitCursor % 8 != 0)
            return TypeLayoutInfo(
                size: total,
                alignment: align,
                hasPadding: hasPad,
                fields: fields,
                isUnion: false,
                isPacked: true
            )
        }

        // Case 3: @repr(C) or default (reordered by descending alignment)
        let ordered: [ResolvedField]
        if repr.isC {
            ordered = resolved
        } else {
            // Stable sort by descending alignment, preserving declaration order for equal alignment.
            ordered = resolved.sorted { lhs, rhs in
                if lhs.layout.alignment != rhs.layout.alignment {
                    return lhs.layout.alignment > rhs.layout.alignment
                }
                return lhs.declIndex < rhs.declIndex
            }
        }

        var offset = 0
        var maxAlign = max(1, repr.minAlign)
        var hasPad = false
        var fieldByDeclIndex = [FieldLayout?](repeating: nil, count: resolved.count)

        for f in ordered {
            let aligned = alignUp(offset, to: f.layout.alignment)
            if aligned > offset || f.layout.hasPadding { hasPad = true }
            fieldByDeclIndex[f.declIndex] = FieldLayout(
                name: f.name,
                type: f.type,
                offset: aligned,
                size: f.layout.size,
                declIndex: f.declIndex
            )
            offset = aligned + f.layout.size
            maxAlign = max(maxAlign, f.layout.alignment)
        }

        let total = alignUp(offset, to: maxAlign)
        if total > offset { hasPad = true }
        // Return fields in declaration order (each carrying its computed layout offset).
        let finalFields = fieldByDeclIndex.compactMap { $0 }
        return TypeLayoutInfo(
            size: total,
            alignment: maxAlign,
            hasPadding: hasPad,
            fields: finalFields,
            isUnion: false,
            isPacked: false
        )
    }

    private func computeSumLayout(
        variantPayloadTypes: [[TypeID]],
        rawType: TypeID?
    ) -> TypeLayoutInfo? {
        let allFieldless = variantPayloadTypes.allSatisfy { $0.isEmpty }
        if let rawTy = rawType, allFieldless {
            return layout(of: rawTy)
        }
        let tagSize = variantPayloadTypes.count <= 256 ? 1 : (variantPayloadTypes.count <= 65536 ? 2 : 4)
        if allFieldless {
            return TypeLayoutInfo(size: tagSize, alignment: tagSize, hasPadding: false)
        }

        var maxPayloadSize = 0
        var maxAlign = tagSize
        var hasPad = false
        for payloads in variantPayloadTypes {
            guard let pl = computeTupleLayout(payloads) else { return nil }
            if pl.hasPadding { hasPad = true }
            maxPayloadSize = max(maxPayloadSize, pl.size)
            maxAlign = max(maxAlign, pl.alignment)
        }
        let payloadOff = alignUp(tagSize, to: maxAlign)
        let total = alignUp(payloadOff + maxPayloadSize, to: maxAlign)
        if payloadOff > tagSize || total > payloadOff + maxPayloadSize { hasPad = true }
        if variantPayloadTypes.count > 1 && maxPayloadSize > 0 { hasPad = true }
        return TypeLayoutInfo(size: total, alignment: maxAlign, hasPadding: hasPad)
    }

    // MARK: - Attribute Parsing

    public func parseRepr(
        attributes: [Attribute],
        declFileID: FileID,
        diagnostics: DiagnosticEngine?
    ) -> ReprOptions {
        var opts = ReprOptions()
        guard let ast = asts[declFileID] else { return opts }
        for attr in attributes where attr.name == "repr" {
            for arg in attr.args {
                switch ast.arena[arg.expr].kind {
                case .ident(let name):
                    switch name {
                    case "C": opts.isC = true
                    case "packed": opts.isPacked = true
                    case "union": opts.isUnion = true
                    default:
                        diagnostics?.error(.typeMismatch, "unknown `@repr` option `\(name)`", at: arg.span)
                    }
                case .call(let callee, let callArgs):
                    // The type checker reads and checks the arguments.
                    if case .ident("packed") = ast.arena[callee].kind {
                        opts.isPacked = true
                    } else if case .ident("align") = ast.arena[callee].kind,
                       let first = callArgs.first,
                       let n = extractPositiveInt(first.expr, in: ast)
                    {
                        if n > 0 && (n & (n - 1)) == 0 {
                            opts.minAlign = max(opts.minAlign, n)
                        } else {
                            diagnostics?.error(.typeMismatch, "`@repr(align(\(n)))` alignment must be a power of two (§6.3)", at: arg.span)
                        }
                    } else if case .ident("align") = ast.arena[callee].kind {
                        break
                    } else {
                        diagnostics?.error(.typeMismatch, "invalid `@repr(...)` argument", at: arg.span)
                    }
                default:
                    diagnostics?.error(.typeMismatch, "invalid `@repr(...)` argument", at: arg.span)
                }
            }
        }
        return opts
    }

    public func parseBitsAttribute(
        attributes: [Attribute],
        declFileID: FileID,
        diagnostics: DiagnosticEngine?
    ) -> Int? {
        guard let ast = asts[declFileID] else { return nil }
        for attr in attributes where attr.name == "bits" {
            guard let first = attr.args.first,
                  let n = extractPositiveInt(first.expr, in: ast) else {
                diagnostics?.error(.typeMismatch, "`@bits(N)` requires an integer bit width", at: attr.span)
                return nil
            }
            return n
        }
        return nil
    }

    private func extractPositiveInt(_ exprID: ExprID, in ast: SourceFileAST) -> Int? {
        switch ast.arena[exprID].kind {
        case .intLiteral(let text):
            let cleaned = text.replacingOccurrences(of: "_", with: "")
            if cleaned.hasPrefix("0x") || cleaned.hasPrefix("0X") {
                return Int(cleaned.dropFirst(2), radix: 16)
            } else if cleaned.hasPrefix("0o") || cleaned.hasPrefix("0O") {
                return Int(cleaned.dropFirst(2), radix: 8)
            } else if cleaned.hasPrefix("0b") || cleaned.hasPrefix("0B") {
                return Int(cleaned.dropFirst(2), radix: 2)
            }
            return Int(cleaned)
        case .member(let base, let name):
            if case .typeOf(let tyExpr) = ast.arena[base].kind,
               case .named(let path, _) = ast.arena[tyExpr].kind,
               path.parts.count == 1
            {
                let tyName = path.parts[0]
                if let prim = PrimitiveKind(rawValue: tyName),
                   let l = layout(of: types.intern(.primitive(prim)))
                {
                    if name == "size" { return l.size }
                    if name == "alignment" { return l.alignment }
                }
                for (idx, sym) in symbols.symbols.enumerated() {
                    if case .struct(let s) = sym, s.name == tyName,
                       let l = layout(of: types.intern(.nominal(SymbolID(UInt32(idx)), [])))
                    {
                        if name == "size" { return l.size }
                        if name == "alignment" { return l.alignment }
                    }
                }
            }
            return nil
        default:
            return nil
        }
    }

    private func bitWidthOfBitfieldType(_ typeID: TypeID) -> Int? {
        guard case .primitive(let p) = types[typeID] else { return nil }
        switch p {
        case .bool: return 1
        case .int8, .uint8: return 8
        case .int16, .uint16: return 16
        case .int32, .uint32: return 32
        case .int64, .uint64: return 64
        case .int128, .uint128: return 128
        case .int, .uint: return target.pointerBits
        default: return nil
        }
    }

    private func alignUp(_ value: Int, to align: Int) -> Int {
        guard align > 1 else { return value }
        return (value + align - 1) & ~(align - 1)
    }
}
