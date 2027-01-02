import VestraSema

// What the stack needs of the calls a suspending function makes are made of
// (docs/10-fibers.md §5.3). Only a parameter, a local initialized from one, a
// capture and a value just formed may hold a suspending `nonescaping` function
// value (§7.4), so following the assignments finds what a value may be.

public struct SuspendingValues {
    private let functions: [MIRFunction]
    private let function: MIRFunction
    private let properties: TypeProperties
    /// What has a need of its own that whoever calls must know: the suspending
    /// function values among the parameters, then those the captures reach.
    public let sources: [LocalID]

    public init(_ function: MIRFunction, in program: MIRProgram, properties: TypeProperties) {
        self.init(function, functions: program.functions, properties: properties)
    }

    init(_ function: MIRFunction, functions: [MIRFunction], properties: TypeProperties) {
        self.function = function
        self.functions = functions
        self.properties = properties
        sources = function.parameters.map(\.local).filter {
            properties.isSuspendingValue(function.locals[$0].type.type)
        } + function.capturedNeeds
    }

    /// What the stack need of a call of a suspending function is the largest of,
    /// or `nil` where that cannot be told.
    public func need(of call: Call) -> [NeedTerm]? {
        let callee = functions[call.callee]
        // A value carries what a call of it needs.
        if call.code != nil, let value = call.value { return terms(value, []) }
        var arguments: [[NeedTerm]] = []
        for (position, parameter) in callee.parameters.enumerated()
        where properties.isSuspendingValue(callee.locals[parameter.local].type.type) {
            guard position < call.arguments.count, let place = call.arguments[position].place,
                  let found = terms(place, []) else { return nil }
            arguments.append(found)
        }
        // Through a table or an `fn` the body is unknown, and the budget counts.
        // So it is with a function of another image (§13.1).
        if call.code != nil || callee.isImported { return callee.budget.map { [.budget($0, arguments)] } }
        return [.of(call.callee, arguments)]
    }

    private func terms(_ place: MIRPlace, _ seen: Set<LocalID>) -> [NeedTerm]? {
        guard place.path.isEmpty else { return nil }
        let local = place.localID
        if let index = sources.firstIndex(of: local) { return [.source(index)] }
        guard !seen.contains(local) else { return [] }
        let seen = seen.union([local])
        var isAddress = false
        if case .address = function.locals[local].type { isAddress = true }
        var out: [NeedTerm] = []
        var assigned = false
        for block in function.blocks {
            for (statement, _) in block.statements {
                if case .call(_, let destination?) = statement, destination.localID == local { return nil }
                guard case .assign(let destination, let rvalue) = statement, destination.localID == local else { continue }
                guard destination.path.isEmpty else { return nil }
                // What is written through an address is another assignment to
                // what it is the address of.
                if isAddress, case .pointee = destination.base { return nil }
                let found: [NeedTerm]?
                switch rvalue {
                case .makeFunction(let id, _, let captured):
                    var arguments: [[NeedTerm]] = []
                    for one in captured {
                        guard let inner = terms(one, seen) else { return nil }
                        arguments.append(inner)
                    }
                    found = [.of(id, arguments)]
                case .addressOf(let source) where isAddress:
                    found = terms(source, seen)
                case .use(let operand), .reinterpret(let operand, _):
                    guard let source = operand.place else { return nil }
                    found = terms(source, seen)
                default:
                    return nil
                }
                guard let found else { return nil }
                out += found
                assigned = true
            }
        }
        return assigned ? out : nil
    }
}

extension TypeProperties {
    /// Whether values of the type carry the stack need of a call: a
    /// `nonescaping` function type whose row holds `Suspend` (§7.4).
    public func isSuspendingValue(_ type: TypeID) -> Bool {
        guard case .function(_, _, true, _, _, _, _, _) = program.types[type] else { return false }
        return size(type) == 3 * program.target.pointerBytes
    }
}
