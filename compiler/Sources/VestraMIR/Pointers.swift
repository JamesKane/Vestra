import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax

// Raw pointers, views over them, and volatile access (§12.1, §12.2). The
// compiler does not track what raw storage holds.
extension FunctionBuilder {
    /// What `type` points to, if it is a `Ptr` or a `MutPtr`.
    func pointee(of type: TypeID) -> TypeID? {
        guard case .nominal(let sym, let args) = types[type], sym == symbols.ptrSym || sym == symbols.mutPtrSym,
              case .type(let element)? = args.first else { return nil }
        return element
    }

    /// The storage at the address `pointer`, as a place of `element`.
    private mutating func storage(at pointer: Operand, _ element: TypeID, _ span: SourceSpan) -> MIRPlace {
        let address = newLocal(.address(element, writable: true), .temporary, span)
        emit(.assign(.local(address), .reinterpret(pointer, element)), span)
        return MIRPlace(.pointee(address))
    }

    mutating func lowerPointerBuiltin(
        _ member: BuiltinMember, _ expr: ExprID, named: ExprID, args: [CallArg], into destination: MIRPlace?
    ) throws -> Bool {
        let span = ast.arena[expr].span
        let target = type(of: expr)
        func result(_ b: inout FunctionBuilder) -> MIRPlace { destination ?? .local(b.temporary(target, span)) }

        if member == .volatileLoad || member == .volatileStore {
            guard let first = args.first, let element = pointee(of: type(of: first.expr)) else {
                throw Unlowered(span: span, what: "`\(member.rawValue)`")
            }
            let place = storage(at: try operand(first.expr), element, span)
            if member == .volatileLoad {
                emit(.assign(result(&self), .volatileLoad(place)), span)
            } else {
                emit(.volatileStore(place, try operand(args[1].expr)), span)
            }
            return true
        }

        guard case .member(let base, _) = ast.arena[named].kind else { return false }
        var source = type(of: base)
        if case .metatype(let inner) = types[source] { source = concrete(inner) }

        // `Span.raw(p, count:)` and `Ptr.fromAddress(a)` are named through the type.
        if member == .raw, args.count == 2, let view = properties.span(target),
           let element = pointee(of: type(of: args[0].expr)), element == view.element {
            let place = storage(at: try operand(args[0].expr), element, span)
            let count = scratch(indexType, span)
            emit(.assign(.local(count), .convert(try operand(args[1].expr), indexType, saturating: false)), span)
            emit(.assign(result(&self), .makeView(data: place, count: .copy(.local(count)))), span)
            return true
        }
        if member == .fromAddress, args.count == 1 {
            emit(.assign(result(&self), .reinterpret(try operand(args[0].expr), target)), span)
            return true
        }
        // The same address, called as C calls (§12.3).
        if member == .asFunction {
            emit(.assign(result(&self), .reinterpret(try operand(base), target)), span)
            return true
        }
        if member == .address, pointee(of: source) != nil || properties.isFunctionPointer(source) {
            emit(.assign(result(&self), .reinterpret(try operand(base), target)), span)
            return true
        }
        if member == .pointer || member == .baseAddress {
            let element: TypeID
            if let view = properties.span(source) {
                element = view.element
            } else if member == .baseAddress, case .primitive(let p) = types[source], p == .str || p == .strConst {
                emit(.assign(result(&self), .reinterpret(try operand(base), target)), span)
                return true
            } else {
                return false
            }
            let view = try materialize(base)
            let found = data(of: view, element: element, span)
            emit(.assign(result(&self), .addressOf(found)), span)
            return true
        }

        guard let element = pointee(of: source) else { return false }
        switch member {
        case .cast:
            emit(.assign(result(&self), .reinterpret(try operand(base), target)), span)
        case .offset, .byteOffset:
            let unit = member == .offset ? element : types.uint8Type
            let pointer = try operand(base)
            let count = scratch(indexType, span)
            emit(.assign(.local(count), .convert(try operand(args[0].expr), indexType, saturating: false)), span)
            let place = storage(at: pointer, unit, span)
            emit(.assign(result(&self), .addressOf(place.appending(.element(count)))), span)
        case .load, .take:
            let place = storage(at: try operand(base), element, span)
            emit(.assign(result(&self), .use(.copy(place))), span)
        case .store, .initialize:
            let pointer = try operand(base)
            let value = try consume(args[0].expr)
            let place = storage(at: pointer, element, span)
            if member == .store && properties.needsDrop(element) { emit(.drop(place), span) }
            emit(.assign(place, .use(value)), span)
        case .loadUnaligned:
            let place = storage(at: try operand(base), element, span)
            emit(.assign(result(&self), .loadUnaligned(place)), span)
        case .storeUnaligned:
            let pointer = try operand(base)
            let value = try operand(args[0].expr)
            emit(.storeUnaligned(storage(at: pointer, element, span), value), span)
        default:
            return false
        }
        return true
    }
}
