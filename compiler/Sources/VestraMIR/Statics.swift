import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax

// The storage of `static`s and of constants that are not one register, holding
// what `comptime` worked out (§4.3, docs/09-backend.md §9.3).
extension MIRLowering {
    /// The `static` that `symbol` declares.
    func staticID(_ symbol: SymbolID, span: SourceSpan) throws -> Int {
        if let known = staticIDs[symbol] { return known }
        guard case .staticVar(let s) = program.symbols[symbol], let (file, declID) = program.symbolDecls[symbol],
              let ast = program.asts[file], case .static(let decl) = ast.arena.decls[Int(declID.rawValue)].kind else {
            throw Unlowered(span: span, what: "this `static`")
        }
        let linkName = attribute("symbol", decl.attributes, in: file)
        var made = MIRStatic(
            symbolName: linkName ?? (s.isExtern ? s.name : "_V\(program.symbols[s.declModuleID].fullName).\(s.name)"),
            size: properties.size(s.type),
            alignment: max(1, properties.layout.layout(of: s.type)?.alignment ?? 1))
        // `@repr(align(N))` on the `static` raises its alignment (§6.3).
        for one in decl.attributes where one.name == "repr" {
            let asked = properties.layout.parseRepr(attributes: [one], declFileID: file, diagnostics: nil)
            // An amount this cannot evaluate is not quietly dropped.
            guard asked.minAlign > 1 || isAlignOne(one, in: file) else { throw Unlowered(span: span, what: "this `@repr`") }
            made.alignment = max(made.alignment, asked.minAlign)
        }
        made.type = s.type
        made.section = attribute("section", decl.attributes, in: file)
        made.visibility = visibility(decl.attributes, in: file)
        made.isWeak = s.isWeak
        made.isThreadLocal = s.isThreadLocal
        made.isExternal = s.isExtern || s.isOpaque
        made.isExported = linkName != nil || made.section != nil || decl.attributes.contains { $0.name == "weak" }
        made.isWeak = decl.attributes.contains { $0.name == "weak" }
        if s.isOpaque {
            // One is reached by a call (§13.1), and never as storage.
            if s.isThreadLocal { throw Unlowered(span: span, what: "the storage of a `@thread_local` of another image") }
            made.isImported = true
            made.section = nil
            made.visibility = nil
            made.isWeak = false
        }
        if exported.statics.contains(symbol) && !s.isThreadLocal {
            made.isInterfaceExport = true
            made.isExported = true
            made.visibility = "protected"
        }
        made.isConstant = !s.isNoInit && !holdsInterior(s.type, [])
        let id = out.statics.count
        staticIDs[symbol] = id
        out.statics.append(made)
        if !s.isExtern && !s.isOpaque && !s.isNoInit {
            guard let value = decl.value else { throw Unlowered(span: decl.span, what: "a `static` without a value") }
            try initialize(id, with: value, in: file, type: s.type)
        }
        return id
    }

    private func initialize(_ id: Int, with value: ExprID, in file: FileID, type: TypeID) throws {
        let span = program.asts[file]!.arena[value].span
        guard let found = evaluator.evaluateValue(value, in: file, expected: type) else {
            throw Unlowered(span: span, what: "this initializer")
        }
        var image = StaticImage(size: out.statics[id].size)
        try write(found, type, at: 0, into: &image, span)
        out.statics[id].bytes = image.bytes
        out.statics[id].strings = image.strings
    }

    /// A read-only copy of a constant's value, for the uses that copy it.
    func constantStorage(
        _ symbol: SymbolID?, _ type: TypeID, _ value: ComptimeValue, copied: Bool = false, span: SourceSpan
    ) throws -> Int {
        // What is copied and what is viewed differ in a `pie` image alone.
        let copied = copied && positionIndependent
        if let symbol, let known = (copied ? copiedIDs : staticIDs)[symbol] { return known }
        var made = MIRStatic(
            symbolName: "_Vconst.\(out.statics.count)", size: properties.size(type),
            alignment: max(1, properties.layout.layout(of: type)?.alignment ?? 1))
        made.isConstant = true
        var image = StaticImage(size: made.size)
        try write(value, type, at: 0, into: &image, span)
        made.bytes = image.bytes
        made.strings = image.strings
        made.isCopiedWithoutAddresses = copied && !image.strings.isEmpty
        let id = out.statics.count
        if let symbol {
            if copied { copiedIDs[symbol] = id } else { staticIDs[symbol] = id }
        }
        out.statics.append(made)
        return id
    }

    /// The bytes of a byte-string literal that is viewed.
    func literalStorage(_ bytes: [UInt8]) -> Int {
        var made = MIRStatic(symbolName: "_Vconst.\(out.statics.count)", size: bytes.count, alignment: 1)
        made.isConstant = true
        made.bytes = bytes
        out.statics.append(made)
        return out.statics.count - 1
    }

    /// Whether a value of the type may be written through a `read` borrow (§12.4).
    private func holdsInterior(_ type: TypeID, _ seen: Set<TypeID>) -> Bool {
        if seen.contains(type) { return false }
        if case .nominal(let sym, _) = program.types[type],
           sym == program.symbols.rawCellSym || sym == program.symbols.atomicSym { return true }
        return program.rules.directHeldTypes(of: type).contains { holdsInterior($0, seen.union([type])) }
    }

    func attribute(_ name: String, _ attributes: [Attribute], in file: FileID) -> String? {
        attributes.first { $0.name == name }.flatMap { string(of: $0, in: file) }
    }

    /// Whether the attribute is `@repr(align(1))`, which asks for nothing.
    private func isAlignOne(_ attribute: Attribute, in file: FileID) -> Bool {
        guard let ast = program.asts[file], let arg = attribute.args.first,
              case .call(_, let amounts) = ast.arena[arg.expr].kind, let amount = amounts.first,
              case .intLiteral("1") = ast.arena[amount.expr].kind else { return false }
        return true
    }

    func visibility(_ attributes: [Attribute], in file: FileID) -> String? {
        guard let ast = program.asts[file],
              let arg = attributes.first(where: { $0.name == "visibility" })?.args.first else { return nil }
        if case .implicitMember(let name) = ast.arena[arg.expr].kind { return name }
        return nil
    }

    private struct StaticImage {
        var bytes: [UInt8]
        var strings: [MIRStatic.StringReference] = []
        init(size: Int) { bytes = [UInt8](repeating: 0, count: size) }

        mutating func put(_ value: UInt64, _ high: UInt64, at offset: Int, size: Int) {
            for i in 0..<size {
                let word = i < 8 ? value >> (8 * i) : high >> (8 * (i - 8))
                bytes[offset + i] = UInt8(truncatingIfNeeded: word)
            }
        }
    }

    private func write(
        _ value: ComptimeValue, _ type: TypeID, at offset: Int, into image: inout StaticImage, _ span: SourceSpan
    ) throws {
        let failure = Unlowered(span: span, what: "a `\(program.types.format(type, symbols: program.symbols))` of this value")
        let size = properties.size(type)
        if size == 0 { return }
        switch program.types[type] {
        case .primitive(let p):
            switch value {
            case .int(let v): image.put(v.lo, v.hi, at: offset, size: size)
            case .bool(let v): image.put(v ? 1 : 0, 0, at: offset, size: size)
            case .float32(let v): image.put(UInt64(v), 0, at: offset, size: size)
            case .float64(let v): image.put(v, 0, at: offset, size: size)
            case .string(let text) where p == .str || p == .strConst:
                let bytes = Array(text.utf8)
                image.strings.append(.init(offset: offset, bytes: bytes))
                image.put(UInt64(bytes.count), 0, at: offset + program.target.pointerBytes, size: program.target.pointerBytes)
            default: throw failure
            }
        case .array(let element, _):
            guard case .array(_, let elements) = value else { throw failure }
            for (i, one) in elements.enumerated() {
                try write(one, element, at: offset + i * properties.stride(element), into: &image, span)
            }
        case .tuple(let elements):
            guard case .tuple(let values) = value, values.count == elements.count,
                  let layout = properties.layout.layout(of: type) else { throw failure }
            for field in layout.fields {
                try write(values[field.declIndex], elements[field.declIndex], at: offset + field.offset, into: &image, span)
            }
        case .optional(let inner):
            var wrapped = value
            if case .optional(_, let box) = value {
                // `nil` is all zeros, as a tag or as a null pointer.
                guard let box else { return }
                wrapped = box.value
            }
            guard let shape = properties.layout.enumShape(of: type) else { throw failure }
            if shape.tagSize > 0 { image.put(1, 0, at: offset, size: shape.tagSize) }
            try write(wrapped, inner, at: offset + shape.payloadOffset, into: &image, span)
        case .nominal(let sym, let args):
            if sym == program.symbols.rawCellSym || sym == program.symbols.atomicSym, case .type(let inner)? = args.first {
                try write(value, inner, at: offset, into: &image, span)
                return
            }
            switch program.symbols[sym] {
            case .struct:
                guard case .struct(_, let values) = value, let layout = properties.layout.layout(of: type) else { throw failure }
                let fields = properties.fields(of: type)
                for field in layout.fields {
                    guard let found = values[field.name] else { continue }
                    if let bit = field.bitOffset, let width = field.bitWidth {
                        let raw: (low: UInt64, high: UInt64)
                        switch found {
                        case .int(let v): raw = (v.lo, v.hi)
                        case .bool(let v): raw = (v ? 1 : 0, 0)
                        // A case of a raw-value enum is its value.
                        case .enum(_, let name, _):
                            guard case .nominal(let inner, _) = program.types[fields[field.declIndex]],
                                  case .enum(let e) = program.symbols[inner],
                                  let index = e.cases.firstIndex(where: { $0.name == name }) else { throw failure }
                            let tag = properties.tags(of: fields[field.declIndex])[index]
                            raw = (tag.low, tag.high)
                        default: throw failure
                        }
                        for i in 0..<width where (i < 64 ? raw.low >> i : raw.high >> (i - 64)) & 1 == 1 {
                            let at = (offset + field.offset) * 8 + bit + i
                            image.bytes[at / 8] |= 1 << (at % 8)
                        }
                        continue
                    }
                    try write(found, fields[field.declIndex], at: offset + field.offset, into: &image, span)
                }
            case .enum(let e):
                guard case .enum(_, let name, let payloads) = value, let index = e.cases.firstIndex(where: { $0.name == name }),
                      let shape = properties.layout.enumShape(of: type), let cases = properties.cases(of: type) else { throw failure }
                if shape.tagSize > 0 { image.put(properties.tags(of: type)[index].low, properties.tags(of: type)[index].high, at: offset, size: shape.tagSize) }
                let fields = properties.layout.enumCaseFields(enumSym: sym, typeArgs: args, caseIndex: index)
                for (i, payload) in payloads.enumerated() {
                    try write(payload, cases[index][i], at: offset + shape.payloadOffset + fields[i].offset, into: &image, span)
                }
            default:
                throw failure
            }
        default:
            throw failure
        }
    }
}
