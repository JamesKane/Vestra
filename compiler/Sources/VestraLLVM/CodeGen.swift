import CLLVM
import VestraCore
import VestraMIR
import VestraSema
import VestraSyntax

/// The toolchain's `@panic_handler`, which a manifest chooses (§9).
public enum PanicChoice: String, Sendable {
    case abort, hang, reset
}

/// Emits one LLVM module for a `MIRProgram`. LLVM lays nothing out: every
/// offset and size is `TargetLayout`'s (docs/09-backend.md §9.6).
public final class CodeGenerator {
    public struct Location: Sendable {
        public let file: String
        public let line: Int
        public init(file: String, line: Int) {
            self.file = file
            self.line = line
        }
    }

    var program: MIRProgram
    let properties: TypeProperties
    let target: TargetConfig
    let module: LLVMModuleContext
    let locate: (SourceSpan) -> Location
    var context: LLVMContextRef { module.context }
    var builder: LLVMBuilderRef { module.builder }

    var functions: [LLVMValueRef] = []
    var functionTypes: [LLVMTypeRef] = []
    /// The names declared so far with no body.
    var foreignDeclarations: Set<String> = []
    var strings: [[UInt8]: LLVMValueRef] = [:]
    var statics: [LLVMValueRef] = []
    var tables: [LLVMValueRef] = []
    var panic: (value: LLVMValueRef, type: LLVMTypeRef)!

    /// `[build] nofp`.
    public var noFloat = false
    var fiberRuntime: FiberRuntime?
    /// Whether what is being written runs on a fiber's stack.
    var inSuspending = false
    /// Whether the module goes through an LLVM pipeline.
    public var optimizing = false
    /// Whether size comes before speed.
    public var forSize = false
    /// What `forSize` marks at the end.
    private var small: [LLVMValueRef] = []
    private var hasFloatRemainder = false
    /// Where the statement being written is, for a trap made while writing it.
    var currentSpan = SourceSpan(fileID: FileID(0), start: 0, end: 0)
    /// Whether what is written is part of a `@nofp` function in a build that
    /// is not all so: it expands its copies and comparisons (§12.3).
    var expandsCopies = false
    var summary = FiberSummary()
    /// The pack that the thunks of an optimized suspending function share.
    var pack: (value: LLVMValueRef, count: Int)? = nil
    /// What each suspending function calls, from which its stack need follows.
    public internal(set) var summaries: [InstanceID: FiberSummary] = [:]
    /// The functions whose need the object loads.
    public internal(set) var needRequests: Set<NeedSymbol> = []
    /// The image can be loaded at any address (§13.2).
    public var positionIndependent = false
    /// Whether a method table holds how far each entry is, and no address. All
    /// images that one system loads agree, as a `dyn` value may pass between
    /// them; a `pie` image has to (§13.2).
    private var tablesHoldDistances: Bool { positionIndependent || target.system != nil }
    /// Other images use the `@panic_handler` of this one (§13.1).
    public var offersPanic = false
    /// The system calls `vestra_start` itself, and there is no `main` (§13.3).
    public var startedBySystem = false
    /// A shared object that is loaded before `main` runs, so that its
    /// thread-locals are at a fixed offset from the thread pointer (§13.3) and no
    /// call that the program does not name is needed for one.
    public var loadedAtStart = false
    /// `std.process` is in another image, with the words that hold the arguments.
    public var argumentsElsewhere = false
    /// What this image says of itself, if it is one of several, and the symbol of
    /// the function that compares it with the others (§13.1).
    public var record: ImageRecord?
    public var startCheck: String?
    /// What it takes from other images is bound by their records, when it is
    /// opened, and not by the loader (§13.4).
    public var bindsByRecords = false
    /// The symbol of the word that the package `image` keeps, if it is here.
    public var programWord: String?
    /// The place of each such item in the image's table of addresses.
    var slots: [String: Int] = [:]
    var slotTable: LLVMValueRef?
    private var askedToBeSeen: Set<LLVMValueRef> = []

    public func size(_ type: TypeID) -> Int { properties.size(type) }

    /// What destroys what is at `place`, if anything does.
    public func glue(_ place: MIRPlace, in function: MIRFunction) -> InstanceID? {
        var type = function.locals[place.localID].type.type
        for step in place.path { type = properties.type(of: step, in: type) }
        return program.dropGlue[type]
    }

    /// The name of an instance in the object.
    /// The name of each function as it was generated. An optimizer pass that
    /// changes a signature puts another function in its place, so `functions`
    /// is not to be read once the passes have run.
    private var generatedNames: [String] = []
    public func symbol(of instance: InstanceID) -> String { generatedNames[instance] }

    var types: TypeTable { properties.types }
    var symbols: SymbolTable { properties.symbols }
    var pointerBytes: Int { target.pointerBytes }

    public init(
        program: MIRProgram, properties: TypeProperties, target: TargetConfig, module: LLVMModuleContext,
        locate: @escaping (SourceSpan) -> Location
    ) {
        self.program = program
        self.properties = properties
        self.target = target
        self.module = module
        self.locate = locate
    }

    // MARK: - LLVM types

    var voidType: LLVMTypeRef { LLVMVoidTypeInContext(context) }
    var pointerType: LLVMTypeRef { LLVMPointerTypeInContext(context, 0) }
    func intType(_ bits: Int) -> LLVMTypeRef { LLVMIntTypeInContext(context, UInt32(bits)) }
    var wordType: LLVMTypeRef { intType(target.pointerBits) }
    var byteType: LLVMTypeRef { intType(8) }

    /// An integer constant of `type` with the low bits of `value`; a `signed`
    /// one of more than 64 bits keeps its sign. LLVM is given no bit above the
    /// width: it does not clear them, and code generation then reads them.
    func constant(_ type: LLVMTypeRef, _ value: UInt64, signed: Bool = false) -> LLVMValueRef {
        let width = Int(LLVMGetIntTypeWidth(type))
        if width < 64 { return LLVMConstInt(type, value & (1 << UInt64(width) - 1), 0) }
        return LLVMConstInt(type, value, signed && width > 64 ? 1 : 0)
    }

    /// An enum's tag, which has up to 128 bits.
    func constant(_ type: LLVMTypeRef, _ tag: Tag) -> LLVMValueRef {
        if Int(LLVMGetIntTypeWidth(type)) <= 64 { return constant(type, tag.low) }
        var words = [tag.low, tag.high]
        return LLVMConstIntOfArbitraryPrecision(type, 2, &words)
    }

    func functionType(_ result: LLVMTypeRef, _ parameters: [LLVMTypeRef], variadic: Bool = false) -> LLVMTypeRef {
        var list: [LLVMTypeRef?] = parameters
        return LLVMFunctionType(result, &list, UInt32(list.count), variadic ? 1 : 0)
    }

    /// The type of a value held in one register, or `nil` for an aggregate.
    func scalar(_ type: TypeID) -> LLVMTypeRef? {
        switch types[type] {
        case .primitive(let p):
            switch p {
            case .float32: return LLVMFloatTypeInContext(context)
            case .float64: return LLVMDoubleTypeInContext(context)
            case .bool: return byteType
            case .unit, .never, .str, .strConst: return nil
            default: return intType(properties.size(type) * 8)
            }
        case .nominal(let sym, _) where sym == symbols.ptrSym || sym == symbols.mutPtrSym || sym == symbols.fiberSym:
            return pointerType
        case .function(let traits, _, let isNonescaping, _, _, _, _, _) where !isNonescaping && !traits.isEmpty:
            return pointerType
        default:
            return nil
        }
    }

    func isSigned(_ type: TypeID) -> Bool {
        if case .primitive(let p) = types[type] { return p.rawValue.hasPrefix("Int") }
        return false
    }

    /// The words that carry a value of `type` in registers (§9.7).
    func words(_ type: TypeID) -> [(offset: Int, type: LLVMTypeRef)] {
        let size = properties.size(type)
        if size == 0 { return [] }
        if let single = scalar(type) { return [(0, single)] }
        let addresses = addressOffsets(type)
        var out: [(Int, LLVMTypeRef)] = []
        var offset = 0
        while offset < size {
            let length = min(pointerBytes, size - offset)
            out.append((offset, addresses.contains(offset) ? pointerType : intType(length * 8)))
            offset += length
        }
        return out
    }

    /// Where a value holds an address, which stays a pointer.
    func addressOffsets(_ type: TypeID) -> Set<Int> {
        switch types[type] {
        case .nominal(let sym, _) where sym == symbols.ptrSym || sym == symbols.mutPtrSym || sym == symbols.fiberSym:
            return [0]
        case .primitive(.str), .primitive(.strConst):
            return [0]
        case .dynBound:
            return [0, pointerBytes]
        case .function(_, _, let isNonescaping, _, _, _, _, _):
            return isNonescaping ? [0, pointerBytes] : [0]
        case .closure:
            return (properties.layout.layout(of: type)?.fields ?? []).reduce(into: []) { out, field in
                out.formUnion(addressOffsets(field.type).map { $0 + field.offset })
            }
        case .optional(let inner):
            let offset = properties.layout.enumShape(of: type)?.payloadOffset ?? 0
            return Set(addressOffsets(inner).map { $0 + offset })
        case .array:
            guard let (element, count) = properties.array(type) else { return [] }
            let inner = addressOffsets(element), stride = properties.stride(element)
            return Set((0..<count).flatMap { i in inner.map { $0 + i * stride } })
        case .errorSet(let members):
            let offset = properties.layout.enumShape(of: type)?.payloadOffset ?? 0
            return Set(members.flatMap { addressOffsets($0).map { $0 + offset } })
        case .nominal(let sym, _) where sym == symbols.spanSym || sym == symbols.mutSpanSym:
            return [0]
        case .nominal(let sym, let args):
            if case .struct = symbols[sym], let layout = properties.layout.layout(of: type) {
                return layout.fields.reduce(into: []) { out, field in
                    out.formUnion(addressOffsets(field.type).map { $0 + field.offset })
                }
            }
            if let shape = properties.layout.enumShape(of: type), let cases = properties.cases(of: type) {
                var out: Set<Int> = []
                for index in cases.indices {
                    for field in properties.layout.enumCaseFields(enumSym: sym, typeArgs: args, caseIndex: index) {
                        out.formUnion(addressOffsets(field.type).map { $0 + shape.payloadOffset + field.offset })
                    }
                }
                return out
            }
            return []
        case .tuple:
            return (properties.layout.layout(of: type)?.fields ?? []).reduce(into: []) { out, field in
                out.formUnion(addressOffsets(field.type).map { $0 + field.offset })
            }
        default:
            return []
        }
    }

    func alignment(_ type: TypeID) -> Int { max(1, properties.layout.layout(of: type)?.alignment ?? 1) }

    // MARK: - Module

    /// What every function is compiled for. With the memory unit off, an access
    /// that is not aligned faults.
    public var targetFeatures: String {
        // No Vestra code may use a register that a switch does not then save.
        // UEFI leaves `x18` to the platform, and promises no unaligned access.
        let uefi = target.isUEFI && target.archName == "aarch64" ? "+strict-align,+reserve-x18" : ""
        if noFloat && target.archName == "aarch64" {
            if target.isUEFI { return uefi + ",-fp-armv8,-neon" }
            return (target.triple.hasPrefix("aarch64-unknown-none") ? "+strict-align,+el3," : "") + "-fp-armv8,-neon"
        }
        if !uefi.isEmpty { return uefi }
        // Without a system the program may be the one that calls the monitor:
        // `el3` is what lets `smc` be assembled. It changes no code.
        if target.triple.hasPrefix("aarch64-unknown-none") { return "+strict-align,+el3" }
        // RV64GC: without `A` an atomic is a call that takes a lock.
        if target.triple.hasPrefix("riscv64") { return "+m,+a,+f,+d,+c" }
        return ""
    }

    /// What a `@nofp` function reaches is written as it is: what it calls is
    /// `@nofp` as written, except what the compiler makes, which is then so too.
    private func spreadNoFloat() {
        var waiting = program.functions.indices.filter { program.functions[$0].usesNoFloat }
        while let index = waiting.popLast() {
            let f = program.functions[index]
            var reached: [InstanceID] = []
            for block in f.blocks {
                for (statement, _) in block.statements {
                    switch statement {
                    case .call(let call, _):
                        reached.append(call.callee)
                    case .drop(let place):
                        var type = f.locals[place.localID].type.type
                        for step in place.path { type = properties.type(of: step, in: type) }
                        if let glue = program.dropGlue[type] { reached.append(glue) }
                    case .assign(_, let rvalue):
                        switch rvalue {
                        case .functionAddress(let id), .makeFunction(let id, _, _): reached.append(id)
                        case .makeDyn(_, let table):
                            // A view of one of its parents may be made from it.
                            var tables = [table]
                            while let next = tables.popLast() {
                                reached += program.witnessTables[next].methods
                                tables += program.witnessTables[next].parents
                            }
                        default: break
                        }
                    default:
                        break
                    }
                }
            }
            for id in reached where !program.functions[id].usesNoFloat && !program.functions[id].blocks.isEmpty {
                program.functions[id].usesNoFloat = true
                program.functions[id].features += f.features.filter {
                    $0.hasPrefix("-") && !program.functions[id].features.contains($0)
                }
                waiting.append(id)
            }
        }
    }

    public func generate(panicChoice: PanicChoice?, runtimeSymbols: Bool = false) throws {
        if target.triple.hasPrefix("riscv64") {
            let abi = "lp64d"
            LLVMAddModuleFlag(
                module.module, LLVMModuleFlagBehaviorError, "target-abi", 10,
                LLVMMDStringInContext2(context, abi, abi.utf8.count))
        }
        if !noFloat { spreadNoFloat() }
        for text in program.assembly { LLVMAppendModuleInlineAsm(module.module, text, text.utf8.count) }
        if program.functions.contains(where: { $0.fiber != nil || ($0.suspendLocal != nil && !$0.blocks.isEmpty) }) {
            guard let runtime = FiberRuntime(target: target, noFloat: noFloat) else {
                throw LLVMBackendError.emissionFailed("fibers are not implemented for \(target.triple)")
            }
            fiberRuntime = runtime
            let text = runtime.assembly
            LLVMAppendModuleInlineAsm(module.module, text, text.utf8.count)
        }
        for function in program.functions { declare(function) }
        for one in program.statics { statics.append(define(one)) }
        for table in program.witnessTables { tables.append(declare(table)) }
        for (index, table) in program.witnessTables.enumerated() { define(table, as: tables[index]) }
        declarePanic(panicChoice)
        if bindsByRecords { bindThroughSlots() }
        for (index, function) in program.functions.enumerated() where !function.blocks.isEmpty {
            define(index, function)
        }
        let own = record.map { $0.kind == .loadable ? defineLoadableRecord($0) : defineRecord($0) }
        if let main = program.main { defineStart(main, record: own) }
        if runtimeSymbols {
            defineRuntimeSymbols()
            try defineArithmeticHelpers()
        }
        if optimizing { keepSuspending() }
        if positionIndependent { reachWithoutAddresses() }
        if loadedAtStart {
            var global = LLVMGetFirstGlobal(module.module)
            while let one = global {
                if LLVMIsThreadLocal(one) != 0 { LLVMSetThreadLocalMode(one, LLVMInitialExecTLSModel) }
                global = LLVMGetNextGlobal(one)
            }
        }
        markSmall()
        generatedNames = functions.map(symbolName(of:))
        try checkExports()
        try module.verify()
        try checkAccesses()
    }

    private struct ExportRenamed: Error, CustomStringConvertible { let description: String }

    /// LLVM numbers the second of two equal names, and then the table of dynamic
    /// symbols would lack an item without a word.
    private func checkExports() throws {
        let wanted = zip(program.functions, functions).filter { $0.0.isInterfaceExport && !$0.0.blocks.isEmpty }.map { ($0.0.symbolName, $0.1) }
            + zip(program.statics, statics).filter { $0.0.isInterfaceExport }.map { ($0.0.symbolName, $0.1) }
        for (name, value) in wanted where symbolName(of: value) != name {
            throw ExportRenamed(description: "internal error: the exported `\(name)` shares its symbol with another item")
        }
    }

    /// `optsize` makes a float remainder a call of `trunc`, which is not there
    /// without a system. As any function may be inlined into any other, one
    /// remainder keeps it from all of them.
    private func markSmall() {
        if target.isBare && hasFloatRemainder { return }
        for function in small { attribute(function, functionIndex, "optsize") }
    }

    struct Signature {
        var type: LLVMTypeRef
        var indirectResult: Bool
    }

    /// Each suspending function stays as it is, called or not: the stack need of
    /// its frame is read from what is generated (§12.7).
    private func keepSuspending() {
        var kept: [LLVMValueRef?] = program.functions.enumerated()
            .filter { $0.element.suspendLocal != nil && !$0.element.blocks.isEmpty && !$0.element.isShape }
            .map { functions[$0.offset] }
        guard !kept.isEmpty else { return }
        let type = LLVMArrayType2(pointerType, UInt64(kept.count))
        let list = LLVMAddGlobal(module.module, type, "llvm.compiler.used")!
        LLVMSetInitializer(list, LLVMConstArray2(pointerType, &kept, UInt64(kept.count)))
        LLVMSetLinkage(list, LLVMAppendingLinkage)
        LLVMSetSection(list, "llvm.metadata")
    }

    func signature(of f: MIRFunction) -> Signature {
        if f.convention == .c && f.foreign != nil { return foreignSignature(of: f) }
        var parameters: [LLVMTypeRef] = []
        var result = voidType
        var indirect = false
        let size = properties.size(f.result)
        if !f.returnsNever && size > 0 {
            if size <= 2 * pointerBytes {
                let parts = words(f.result)
                if parts.count == 1 {
                    result = parts[0].type
                } else {
                    var list: [LLVMTypeRef?] = parts.map(\.type)
                    result = LLVMStructTypeInContext(context, &list, UInt32(list.count), 0)
                }
            } else {
                indirect = true
                parameters.append(pointerType)
            }
        }
        for parameter in f.parameters {
            if parameter.byPointer {
                parameters.append(pointerType)
            } else {
                parameters += words(f.locals[parameter.local].type.type).map(\.type)
            }
        }
        return Signature(type: functionType(result, parameters), indirectResult: indirect)
    }

    func foreignSignature(of f: MIRFunction) -> Signature {
        let (made, values) = foreignValues(of: f)
        var parameters: [LLVMTypeRef] = []
        var result = voidType
        let indirect = made?.indirect == true
        if indirect {
            parameters.append(pointerType)
        } else if let made {
            if made.parts.count == 1 {
                result = made.parts[0].type
            } else {
                var list: [LLVMTypeRef?] = made.parts.map(\.type)
                result = LLVMStructTypeInContext(context, &list, UInt32(list.count), 0)
            }
        }
        for value in values { parameters += value.indirect ? [pointerType] : value.parts.map(\.type) }
        return Signature(type: functionType(result, parameters, variadic: f.isVariadic), indirectResult: indirect)
    }

    var functionIndex: LLVMAttributeIndex { LLVMAttributeIndex(bitPattern: -1) }

    func attribute(_ function: LLVMValueRef, _ index: LLVMAttributeIndex, _ name: String, _ value: String? = nil) {
        if let value {
            let made = LLVMCreateStringAttribute(context, name, UInt32(name.utf8.count), value, UInt32(value.utf8.count))
            LLVMAddAttributeAtIndex(function, index, made)
        } else {
            let kind = LLVMGetEnumAttributeKindForName(name, name.utf8.count)
            LLVMAddAttributeAtIndex(function, index, LLVMCreateEnumAttribute(context, kind, 0))
        }
    }

    /// Without a system, an interrupt is pushed just below the stack pointer of
    /// `x86_64`, where the red zone would be.
    var redZoneForbidden: Bool { target.triple.hasPrefix("x86_64") && target.isBare }

    /// What every function defined here carries.
    func decorate(_ function: LLVMValueRef, suspending: Bool = false) {
        attribute(function, functionIndex, "nounwind")
        if suspending {
            // One frame for each, whose size is its own; and no guard is needed,
            // since its use is computed beforehand (§12.7).
            attribute(function, functionIndex, "noinline")
            attribute(function, functionIndex, "disable-tail-calls", "true")
            attribute(function, functionIndex, "no-builtins", "")
            attribute(function, functionIndex, "nooutline", "")
            // LLVM probes a large frame on `x86_64` UEFI unless told not to.
            if target.isUEFI { attribute(function, functionIndex, "no-stack-arg-probe", "") }
            // What lies below the stack pointer is not part of the need (§12.7).
            attribute(function, functionIndex, "noredzone")
        } else {
            // Frames are touched in order, in steps below the guard size (§9.1),
            // which the target fixes.
            let guardSize = target.guardSize ?? (target.triple.contains("apple") ? 16384 : 4096)
            // On `x86_64` UEFI a large frame calls `__chkstk`, as LLVM has it
            // there, and `probe-stack` would name the function to call.
            if !(target.isUEFI && target.archName == "x86_64") {
                attribute(function, functionIndex, "probe-stack", "inline-asm")
                attribute(function, functionIndex, "stack-probe-size", String(guardSize / 2))
            }
            if redZoneForbidden { attribute(function, functionIndex, "noredzone") }
        }
        if optimizing {
            // A suspending function is left as it is written: its frame holds
            // what §12.7 counts, and no address of thread-local storage is kept
            // across a switch.
            if suspending {
                attribute(function, functionIndex, "optnone")
            } else if forSize {
                small.append(function)
            }
            // Without a system, no loop or comparison becomes a call of a
            // library routine that is not there.
            if target.isBare || noFloat { attribute(function, functionIndex, "no-builtins", "") }
            // Stacks are small without a system, and a callee's large arrays,
            // once inlined, stay on the caller's while it calls others.
            if target.isBare { attribute(function, functionIndex, "inline-max-stacksize", "1024") }
        }
        if noFloat { attribute(function, functionIndex, "noimplicitfloat") }
        if !targetFeatures.isEmpty { attribute(function, functionIndex, "target-features", targetFeatures) }
    }

    /// What is not local to the object is hidden, which has it reached without a
    /// table of addresses, whether it is defined here or elsewhere.
    private func hide(_ value: LLVMValueRef) {
        // A definition whose `@visibility` says it is seen stays so (§12.3).
        if askedToBeSeen.contains(value) && LLVMIsDeclaration(value) == 0 { return }
        let linkage = LLVMGetLinkage(value)
        if linkage != LLVMInternalLinkage && linkage != LLVMPrivateLinkage && linkage != LLVMAppendingLinkage {
            LLVMSetVisibility(value, LLVMHiddenVisibility)
        }
    }

    /// What a `pie` image reaches, it reaches from where the code is: no entry
    /// of a global offset table, no table of addresses for a `match`, and no
    /// thread-local offset that a loader writes (§13.2).
    private func reachWithoutAddresses() {
        for (name, level) in [("PIC Level", 2), ("PIE Level", 2)] {
            LLVMAddModuleFlag(
                module.module, LLVMModuleFlagBehaviorError, name, name.utf8.count,
                LLVMValueAsMetadata(constant(intType(32), UInt64(level))))
        }
        var function = LLVMGetFirstFunction(module.module)
        while let one = function {
            if LLVMGetIntrinsicID(one) == 0 { hide(one) }
            if LLVMIsDeclaration(one) == 0 {
                attribute(one, functionIndex, "no-jump-tables", "true")
            }
            function = LLVMGetNextFunction(one)
        }
        var global = LLVMGetFirstGlobal(module.module)
        while let one = global {
            hide(one)
            if LLVMIsThreadLocal(one) != 0 { LLVMSetThreadLocalMode(one, LLVMLocalExecTLSModel) }
            global = LLVMGetNextGlobal(one)
        }
    }

    /// A table is declared before any is filled, as one points at others.
    func declare(_ table: MIRWitnessTable) -> LLVMValueRef {
        // How far what it names is from its table: an address would have to be
        // relocated (§13.2).
        let entry = tablesHoldDistances ? intType(32) : pointerType
        let type = LLVMArrayType2(entry, UInt64(table.methods.count + table.parents.count))
        return LLVMAddGlobal(module.module, type, table.symbolName)!
    }

    func define(_ table: MIRWitnessTable, as made: LLVMValueRef) {
        let entry = tablesHoldDistances ? intType(32) : pointerType
        let named: [LLVMValueRef] = table.methods.map { functions[$0] } + table.parents.map { tables[$0] }
        var values: [LLVMValueRef?] = named.map { one in
            guard tablesHoldDistances else { return one }
            let distance = LLVMConstSub(
                LLVMConstPtrToInt(one, intType(64)), LLVMConstPtrToInt(made, intType(64)))
            return LLVMConstTrunc(distance, intType(32))
        }
        LLVMSetInitializer(made, LLVMConstArray2(entry, &values, UInt64(values.count)))
        LLVMSetGlobalConstant(made, 1)
        LLVMSetLinkage(made, LLVMInternalLinkage)
    }

    func declare(_ f: MIRFunction) {
        let made = signature(of: f)
        var name = f.symbolName
        if f.isShape {
            // Nothing is declared: only the type of the calls is wanted.
            functions.append(LLVMConstNull(pointerType))
            functionTypes.append(made.type)
            return
        }
        // Two declarations of one foreign function are one symbol.
        if f.blocks.isEmpty, let existing = LLVMGetNamedFunction(module.module, name) {
            functions.append(existing)
            functionTypes.append(made.type)
            return
        }
        // The definition of what was declared foreign before it takes its place:
        // beside it, it would be given another name and the declaration be left
        // for the linker to find.
        let declared = f.blocks.isEmpty || !foreignDeclarations.contains(name) ? nil : LLVMGetNamedFunction(module.module, name)
        if declared == nil && LLVMGetNamedFunction(module.module, name) != nil { name += ".\(functions.count)" }
        let function = LLVMAddFunction(module.module, name, made.type)!
        if let declared {
            functions = functions.map { $0 == declared ? function : $0 }
            LLVMReplaceAllUsesWith(declared, function)
            LLVMDeleteFunction(declared)
            LLVMSetValueName2(function, name, name.utf8.count)
            foreignDeclarations.remove(name)
        } else if f.blocks.isEmpty {
            foreignDeclarations.insert(name)
        }
        functions.append(function)
        functionTypes.append(made.type)
        if f.returnsNever { attribute(function, functionIndex, "noreturn") }
        if let section = f.section {
            LLVMSetSection(function, section)
            // Its code stays where it is placed.
            if optimizing && f.inline != "always" { attribute(function, functionIndex, "noinline") }
        }
        setVisibility(function, f.visibility)
        if f.isWeak { LLVMSetLinkage(function, f.blocks.isEmpty ? LLVMExternalWeakLinkage : LLVMWeakAnyLinkage) }
        // A function's own list stands for the whole of the module's.
        if !f.features.isEmpty {
            let features = (targetFeatures.isEmpty ? [] : [targetFeatures]) + f.features
            attribute(function, functionIndex, "target-features", features.joined(separator: ","))
        }
        if f.usesNoFloat {
            attribute(function, functionIndex, "noimplicitfloat")
            // No loop is turned back into a call of `memcpy`.
            attribute(function, functionIndex, "no-builtins", "")
        }
        let suspending = f.suspendLocal != nil
        if f.inline == "always" && !suspending { attribute(function, functionIndex, "alwaysinline") }
        if f.inline == "never" && !suspending { attribute(function, functionIndex, "noinline") }
        if f.inline == "hint" && !suspending { attribute(function, functionIndex, "inlinehint") }
        if f.isInterrupt && !f.isNaked && f.parameters.isEmpty { attribute(function, functionIndex, "interrupt", "machine") }
        if f.isNaked {
            attribute(function, functionIndex, "naked")
            attribute(function, functionIndex, "noinline")
        }
        if !f.blocks.isEmpty {
            decorate(function, suspending: suspending)
            if !f.isExported { LLVMSetLinkage(function, LLVMInternalLinkage) }
        }
        if f.convention == .c && f.foreign != nil { markForeign(function, f, isCall: false) }
        if let abi = f.foreign, f.convention == .c {
            // Narrow integers are widened by whoever passes them.
            if let name = extensionName(f.result, abi) { attribute(function, 0, name) }
            var position = 1
            let (result, values) = foreignValues(of: f)
            if result?.indirect == true { position += 1 }
            for (parameter, value) in zip(f.parameters, values) {
                if !parameter.byPointer, let name = extensionName(f.locals[parameter.local].type.type, abi) {
                    attribute(function, LLVMAttributeIndex(position), name)
                }
                position += value.indirect ? 1 : value.parts.count
            }
        }
    }

    func declarePanic(_ choice: PanicChoice?) {
        let type = functionType(voidType, [pointerType, wordType, intType(32)])
        let function = LLVMAddFunction(module.module, "__vestra_panic", type)!
        attribute(function, functionIndex, "noreturn")
        panic = (function, type)
        if program.panicHandler == nil && choice == nil { return }
        decorate(function)
        if offersPanic { setVisibility(function, "protected") }
        LLVMPositionBuilderAtEnd(builder, LLVMAppendBasicBlockInContext(context, function, "entry"))
        var arguments: [LLVMValueRef?] = (0..<3).map { LLVMGetParam(function, UInt32($0)) }
        if let handler = program.panicHandler {
            LLVMBuildCall2(builder, functionTypes[handler], functions[handler], &arguments, 3, "")
        } else if choice == .abort {
            let fflushType = functionType(intType(32), [pointerType])
            let fflushFn = LLVMGetNamedFunction(module.module, "fflush") ?? LLVMAddFunction(module.module, "fflush", fflushType)!
            var nullStream: [LLVMValueRef?] = [LLVMConstNull(pointerType)]
            LLVMBuildCall2(builder, fflushType, fflushFn, &nullStream, 1, "")
            let dprintfType = functionType(intType(32), [intType(32), pointerType], variadic: true)
            let dprintf = LLVMGetNamedFunction(module.module, "dprintf") ?? LLVMAddFunction(module.module, "dprintf", dprintfType)!
            let format = global(Array("panic at %.*s:%u\n".utf8) + [0])
            var print: [LLVMValueRef?] = [
                constant(intType(32), 2), format,
                LLVMBuildTrunc(builder, arguments[1], intType(32), ""), arguments[0], arguments[2],
            ]
            LLVMBuildCall2(builder, dprintfType, dprintf, &print, 5, "")
            let abortType = functionType(voidType, [])
            let abort = LLVMGetNamedFunction(module.module, "abort") ?? LLVMAddFunction(module.module, "abort", abortType)!
            LLVMBuildCall2(builder, abortType, abort, nil, 0, "")
        } else if choice == .hang {
            let loop = LLVMAppendBasicBlockInContext(context, function, "hang")
            LLVMBuildBr(builder, loop)
            LLVMPositionBuilderAtEnd(builder, loop)
            LLVMBuildBr(builder, loop)
            return
        } else {
            intrinsic("llvm.trap", [], [])
        }
        LLVMBuildUnreachable(builder)
    }

    /// `memcpy` and the others that the compiler may call, linked weakly, for a
    /// program without an operating system (§13). One byte at a time.
    func defineRuntimeSymbols() {
        let i32 = intType(32), word = wordType
        func define(_ name: String, _ result: LLVMTypeRef, _ parameters: [LLVMTypeRef]) -> LLVMValueRef? {
            let existing = LLVMGetNamedFunction(module.module, name)
            if let existing, LLVMCountBasicBlocks(existing) > 0 { return nil }
            // Nor one that module-level `asm` has.
            if program.assembly.contains(where: { text in
                text.split(whereSeparator: \.isNewline).contains { $0.trimmingCharacters(in: .whitespaces).hasPrefix("\(name):") }
            }) { return nil }
            let function = existing ?? LLVMAddFunction(module.module, name, functionType(result, parameters))!
            attribute(function, functionIndex, "nounwind")
            // Or the loop is turned back into a call of itself.
            attribute(function, functionIndex, "no-builtins", "")
            // Nor may a copy use a vector register where the whole build is `@nofp`.
            if noFloat { attribute(function, functionIndex, "noimplicitfloat") }
            if redZoneForbidden { attribute(function, functionIndex, "noredzone") }
            if !targetFeatures.isEmpty { attribute(function, functionIndex, "target-features", targetFeatures) }
            LLVMSetLinkage(function, LLVMWeakAnyLinkage)
            LLVMSetVisibility(function, LLVMHiddenVisibility)
            return function
        }
        func block(_ function: LLVMValueRef, _ name: String) -> LLVMBasicBlockRef {
            LLVMAppendBasicBlockInContext(context, function, name)
        }
        func at(_ base: LLVMValueRef, _ index: LLVMValueRef) -> LLVMValueRef {
            var list: [LLVMValueRef?] = [index]
            return LLVMBuildGEP2(builder, byteType, base, &list, 1, "")
        }
        /// Runs `body` for each index below `count`, from either end.
        func loop(_ function: LLVMValueRef, _ count: LLVMValueRef, backwards: Bool, _ body: (LLVMValueRef) -> Void) {
            let before = LLVMGetInsertBlock(builder)!
            let head = block(function, "head"), round = block(function, "round"), done = block(function, "done")
            LLVMBuildBr(builder, head)
            LLVMPositionBuilderAtEnd(builder, head)
            let i = LLVMBuildPhi(builder, word, "")!
            LLVMBuildCondBr(builder, LLVMBuildICmp(builder, LLVMIntULT, i, count, ""), round, done)
            LLVMPositionBuilderAtEnd(builder, round)
            let index = backwards
                ? LLVMBuildSub(builder, LLVMBuildSub(builder, count, i, ""), constant(word, 1), "")! : i
            body(index)
            let end = LLVMGetInsertBlock(builder)!
            let next = LLVMBuildAdd(builder, i, constant(word, 1), "")!
            LLVMBuildBr(builder, head)
            var values: [LLVMValueRef?] = [constant(word, 0), next]
            var blocks: [LLVMBasicBlockRef?] = [before, end]
            LLVMAddIncoming(i, &values, &blocks, 2)
            LLVMPositionBuilderAtEnd(builder, done)
        }
        func copy(_ function: LLVMValueRef, backwards: Bool) {
            let to = LLVMGetParam(function, 0)!, from = LLVMGetParam(function, 1)!
            loop(function, LLVMGetParam(function, 2), backwards: backwards) { i in
                LLVMBuildStore(builder, LLVMBuildLoad2(builder, byteType, at(from, i), ""), at(to, i))
            }
            LLVMBuildRet(builder, to)
        }
        if let function = define("memcpy", pointerType, [pointerType, pointerType, word]) {
            LLVMPositionBuilderAtEnd(builder, block(function, "entry"))
            copy(function, backwards: false)
        }
        if let function = define("memmove", pointerType, [pointerType, pointerType, word]) {
            LLVMPositionBuilderAtEnd(builder, block(function, "entry"))
            let up = block(function, "up"), down = block(function, "down")
            let below = LLVMBuildICmp(builder, LLVMIntULT, LLVMGetParam(function, 0), LLVMGetParam(function, 1), "")
            LLVMBuildCondBr(builder, below, up, down)
            LLVMPositionBuilderAtEnd(builder, up)
            copy(function, backwards: false)
            LLVMPositionBuilderAtEnd(builder, down)
            copy(function, backwards: true)
        }
        if let function = define("memset", pointerType, [pointerType, i32, word]) {
            LLVMPositionBuilderAtEnd(builder, block(function, "entry"))
            let to = LLVMGetParam(function, 0)!
            let byte = LLVMBuildTrunc(builder, LLVMGetParam(function, 1), byteType, "")!
            loop(function, LLVMGetParam(function, 2), backwards: false) { i in
                LLVMBuildStore(builder, byte, at(to, i))
            }
            LLVMBuildRet(builder, to)
        }
        if let function = define("memcmp", i32, [pointerType, pointerType, word]) {
            LLVMPositionBuilderAtEnd(builder, block(function, "entry"))
            let a = LLVMGetParam(function, 0)!, b = LLVMGetParam(function, 1)!
            loop(function, LLVMGetParam(function, 2), backwards: false) { i in
                let x = LLVMBuildZExt(builder, LLVMBuildLoad2(builder, byteType, at(a, i), ""), i32, "")!
                let y = LLVMBuildZExt(builder, LLVMBuildLoad2(builder, byteType, at(b, i), ""), i32, "")!
                let differ = block(function, "differ"), same = block(function, "same")
                LLVMBuildCondBr(builder, LLVMBuildICmp(builder, LLVMIntNE, x, y, ""), differ, same)
                LLVMPositionBuilderAtEnd(builder, differ)
                LLVMBuildRet(builder, LLVMBuildSub(builder, x, y, ""))
                LLVMPositionBuilderAtEnd(builder, same)
            }
            LLVMBuildRet(builder, constant(i32, 0))
        }
    }

    /// -1, 0 or 1 as the first text comes before, at or after the second: by
    /// their bytes, and a prefix before what is longer (§7.3).
    func textOrder(_ a: LLVMValueRef, _ b: LLVMValueRef, into destination: LLVMValueRef) {
        let i32 = intType(32)
        var parameters: [LLVMTypeRef?] = [pointerType, pointerType, wordType]
        let type = LLVMFunctionType(i32, &parameters, 3, 0)!
        let compare = expandsCopies ? nil
            : LLVMGetNamedFunction(module.module, "memcmp") ?? LLVMAddFunction(module.module, "memcmp", type)!
        let first = load(pointerType, a, pointerBytes), second = load(pointerType, b, pointerBytes)
        let m = load(wordType, gep(a, pointerBytes), pointerBytes), n = load(wordType, gep(b, pointerBytes), pointerBytes)
        let shorter = LLVMBuildICmp(builder, LLVMIntULT, m, n, "")!
        let count = LLVMBuildSelect(builder, shorter, m, n, "")!
        let bytes: LLVMValueRef
        if expandsCopies {
            bytes = expandedCompare(first, second, count)
        } else {
            var arguments: [LLVMValueRef?] = [first, second, count]
            bytes = LLVMBuildCall2(builder, type, compare!, &arguments, 3, "")!
        }
        func sign(_ x: LLVMValueRef, _ y: LLVMValueRef, _ less: LLVMIntPredicate, _ more: LLVMIntPredicate) -> LLVMValueRef {
            let above = LLVMBuildZExt(builder, LLVMBuildICmp(builder, more, x, y, ""), wordType, "")!
            let below = LLVMBuildZExt(builder, LLVMBuildICmp(builder, less, x, y, ""), wordType, "")!
            return LLVMBuildSub(builder, above, below, "")!
        }
        let zero = constant(i32, 0)
        let byBytes = sign(bytes, zero, LLVMIntSLT, LLVMIntSGT)
        let byLength = sign(m, n, LLVMIntULT, LLVMIntUGT)
        let same = LLVMBuildICmp(builder, LLVMIntEQ, bytes, zero, "")!
        store(LLVMBuildSelect(builder, same, byLength, byBytes, ""), destination, pointerBytes)
    }

    /// Whether the bytes a span views are well-formed UTF-8 (§4.4, RFC 3629):
    /// no overlong form, no surrogate, nothing above U+10FFFF. It is written
    /// out where it is asked, so that nothing is called.
    func validUTF8(_ view: LLVMValueRef, _ frame: Frame, into destination: LLVMValueRef) {
        let bit = LLVMInt1TypeInContext(context)!
        let data = load(pointerType, view, pointerBytes)
        let count = load(wordType, gep(view, pointerBytes), pointerBytes)
        func block(_ name: String) -> LLVMBasicBlockRef { LLVMAppendBasicBlockInContext(context, frame.llvm, name)! }
        func word(_ n: UInt64) -> LLVMValueRef { constant(wordType, n) }
        func byte(_ n: UInt64) -> LLVMValueRef { constant(byteType, n) }
        func add(_ a: LLVMValueRef, _ b: LLVMValueRef) -> LLVMValueRef { LLVMBuildAdd(builder, a, b, "") }
        func compare(_ p: LLVMIntPredicate, _ a: LLVMValueRef, _ b: LLVMValueRef) -> LLVMValueRef { LLVMBuildICmp(builder, p, a, b, "") }
        func select(_ c: LLVMValueRef, _ a: LLVMValueRef, _ b: LLVMValueRef) -> LLVMValueRef { LLVMBuildSelect(builder, c, a, b, "") }
        func byteAt(_ index: LLVMValueRef) -> LLVMValueRef {
            var list: [LLVMValueRef?] = [index]
            return load(byteType, LLVMBuildGEP2(builder, byteType, data, &list, 1, "")!, 1)
        }
        /// Whether `low <= x` and `x < low + span`, for bytes.
        func within(_ x: LLVMValueRef, _ low: UInt64, _ span: UInt64) -> LLVMValueRef {
            compare(LLVMIntULT, LLVMBuildSub(builder, x, byte(low), ""), byte(span))
        }
        func incoming(_ phi: LLVMValueRef, _ value: LLVMValueRef, _ from: LLVMBasicBlockRef) {
            var values: [LLVMValueRef?] = [value]
            var blocks: [LLVMBasicBlockRef?] = [from]
            LLVMAddIncoming(phi, &values, &blocks, 1)
        }

        let entry = LLVMGetInsertBlock(builder)!
        let head = block("utf8"), lead = block("utf8.lead"), longer = block("utf8.longer")
        let second = block("utf8.second"), rest = block("utf8.rest"), more = block("utf8.more")
        let valid = block("utf8.valid"), invalid = block("utf8.invalid"), done = block("utf8.done")
        LLVMBuildBr(builder, head)

        // One character at a time, from `index`.
        LLVMPositionBuilderAtEnd(builder, head)
        let index = LLVMBuildPhi(builder, wordType, "")!
        incoming(index, word(0), entry)
        LLVMBuildCondBr(builder, compare(LLVMIntEQ, index, count), valid, lead)

        LLVMPositionBuilderAtEnd(builder, lead)
        let first = byteAt(index)
        let next = add(index, word(1))
        incoming(index, next, lead)
        LLVMBuildCondBr(builder, compare(LLVMIntULT, first, byte(0x80)), head, longer)

        // How many bytes follow, or none where this one begins no character.
        LLVMPositionBuilderAtEnd(builder, longer)
        let follow = select(within(first, 0xC2, 0x1E), word(1),
            select(within(first, 0xE0, 0x10), word(2), select(within(first, 0xF0, 5), word(3), word(0))))
        // The second byte has a narrower range after four of the first bytes.
        let low = select(compare(LLVMIntEQ, first, byte(0xE0)), byte(0xA0),
            select(compare(LLVMIntEQ, first, byte(0xF0)), byte(0x90), byte(0x80)))
        let high = select(compare(LLVMIntEQ, first, byte(0xED)), byte(0x9F),
            select(compare(LLVMIntEQ, first, byte(0xF4)), byte(0x8F), byte(0xBF)))
        let fits = LLVMBuildAnd(builder, compare(LLVMIntNE, follow, word(0)),
            compare(LLVMIntUGT, LLVMBuildSub(builder, count, index, ""), follow), "")!
        LLVMBuildCondBr(builder, fits, second, invalid)

        LLVMPositionBuilderAtEnd(builder, second)
        let after = byteAt(next)
        let inRange = LLVMBuildAnd(builder, compare(LLVMIntUGE, after, low), compare(LLVMIntULE, after, high), "")!
        LLVMBuildCondBr(builder, inRange, rest, invalid)

        // The bytes after the second.
        LLVMPositionBuilderAtEnd(builder, rest)
        let place = LLVMBuildPhi(builder, wordType, "")!
        incoming(place, word(2), second)
        let end = add(index, add(follow, word(1)))
        let finished = compare(LLVMIntUGT, place, follow)
        incoming(index, end, rest)
        LLVMBuildCondBr(builder, finished, head, more)

        LLVMPositionBuilderAtEnd(builder, more)
        let following = byteAt(add(index, place))
        incoming(place, add(place, word(1)), more)
        LLVMBuildCondBr(builder, within(following, 0x80, 0x40), rest, invalid)

        LLVMPositionBuilderAtEnd(builder, valid)
        LLVMBuildBr(builder, done)
        LLVMPositionBuilderAtEnd(builder, invalid)
        LLVMBuildBr(builder, done)
        LLVMPositionBuilderAtEnd(builder, done)
        let result = LLVMBuildPhi(builder, bit, "")!
        incoming(result, constant(bit, 1), valid)
        incoming(result, constant(bit, 0), invalid)
        store(boolean(result), destination, 1)
    }

    /// The address of a `static`, or of a copy made here of a `const` whose
    /// data holds no address (§13.2).
    private func addressOfStatic(_ id: Int) -> LLVMValueRef {
        let one = program.statics[id]
        guard one.isCopiedWithoutAddresses else { return staticPointer(id) }
        let room = alloca(one.size, one.alignment)
        memcpy(room, UInt32(one.alignment), staticPointer(id), UInt32(one.alignment), constant(wordType, UInt64(one.size)))
        for string in one.strings {
            store(global(string.bytes.isEmpty ? [0] : string.bytes), gep(room, string.offset), pointerBytes)
        }
        return room
    }

    /// `vestra_start` runs `main` and returns its status (§13.1).
    func defineStart(_ main: InstanceID, record: LLVMValueRef?) {
        let i32 = intType(32)
        let startType = functionType(i32, [])
        let start = LLVMAddFunction(module.module, "vestra_start", startType)!
        decorate(start)
        LLVMPositionBuilderAtEnd(builder, LLVMAppendBasicBlockInContext(context, start, "entry"))
        let error = LLVMAddGlobal(module.module, pointerType, "vestra_start_error")!
        LLVMSetInitializer(error, LLVMConstPointerNull(pointerType))
        if let record, let startCheck, let index = program.functions.firstIndex(where: { $0.symbolName == startCheck && !$0.blocks.isEmpty }) {
            var given: [LLVMValueRef?] = [LLVMBuildPtrToInt(builder, record, wordType, "")]
            let found = LLVMBuildCall2(builder, functionTypes[index], functions[index], &given, 1, "")
            let fits = LLVMAppendBasicBlockInContext(context, start, "fits"), refused = LLVMAppendBasicBlockInContext(context, start, "refused")
            LLVMBuildCondBr(builder, LLVMBuildICmp(builder, LLVMIntEQ, found, constant(wordType, 0), ""), fits, refused)
            LLVMPositionBuilderAtEnd(builder, refused)
            let text = LLVMBuildIntToPtr(builder, found, pointerType, "")!
            LLVMBuildStore(builder, text, error)
            if !startedBySystem {
                // There is no one else to say it.
                let dprintfType = functionType(i32, [i32, pointerType], variadic: true)
                let dprintf = LLVMGetNamedFunction(module.module, "dprintf") ?? LLVMAddFunction(module.module, "dprintf", dprintfType)!
                var print: [LLVMValueRef?] = [constant(i32, 2), global(Array("the program cannot start: %s\n".utf8) + [0]), text]
                LLVMBuildCall2(builder, dprintfType, dprintf, &print, 3, "")
            }
            LLVMBuildRet(builder, constant(i32, 0xffff_ffff))
            LLVMPositionBuilderAtEnd(builder, fits)
        }
        let result = LLVMBuildCall2(builder, functionTypes[main], functions[main], nil, 0, "")
        let returnsStatus = properties.size(program.functions[main].result) == 4
        LLVMBuildRet(builder, returnsStatus ? result : constant(i32, 0))
        if startedBySystem {
            for one in [start, error] { setVisibility(one, "protected") }
            return
        }
        // The system's `main` is given the arguments. They are kept where
        // `std.process` reads them, if the program has it (§13.2).
        var passed: [LLVMTypeRef?] = [i32, pointerType]
        let mainType = LLVMFunctionType(i32, &passed, 2, 0)!
        let entry = LLVMAddFunction(module.module, "main", mainType)!
        decorate(entry)
        LLVMPositionBuilderAtEnd(builder, LLVMAppendBasicBlockInContext(context, entry, "entry"))
        for (index, name) in ["vestra_argc", "vestra_argv"].enumerated() {
            var word = LLVMGetNamedGlobal(module.module, name)
            if word == nil && argumentsElsewhere {
                word = LLVMAddGlobal(module.module, LLVMArrayType2(byteType, index == 0 ? 4 : UInt64(pointerBytes)), name)
                LLVMSetAlignment(word, index == 0 ? 4 : UInt32(pointerBytes))
            }
            if let word { LLVMBuildStore(builder, LLVMGetParam(entry, UInt32(index)), word) }
        }
        LLVMBuildRet(builder, LLVMBuildCall2(builder, startType, start, nil, 0, ""))
    }

    /// A `static`: its bytes, with an address wherever it holds one (§4.3).
    func define(_ one: MIRStatic) -> LLVMValueRef {
        func bytes(_ slice: ArraySlice<UInt8>) -> LLVMValueRef {
            var values: [LLVMValueRef?] = slice.map { constant(byteType, UInt64($0)) }
            return LLVMConstArray2(byteType, &values, UInt64(values.count))
        }
        let holdsArguments = MIRStatic.argumentWords.contains(one.symbolName) && !argumentsElsewhere
        let initial: LLVMValueRef?
        let type: LLVMTypeRef
        if one.strings.isEmpty || one.isCopiedWithoutAddresses {
            type = LLVMArrayType2(byteType, UInt64(one.size))
            // The words that hold the arguments are the compiler's own, though
            // `std` declares them as from elsewhere. They are zero until `main`.
            if one.isExternal && !holdsArguments {
                initial = nil
            } else {
                initial = one.bytes.allSatisfy { $0 == 0 } ? LLVMConstNull(type) : bytes(one.bytes[...])
            }
        } else {
            var parts: [LLVMValueRef?] = []
            var offset = 0
            for string in one.strings.sorted(by: { $0.offset < $1.offset }) {
                parts.append(bytes(one.bytes[offset..<string.offset]))
                parts.append(global(string.bytes.isEmpty ? [0] : string.bytes))
                offset = string.offset + pointerBytes
            }
            parts.append(bytes(one.bytes[offset...]))
            let made = LLVMConstStructInContext(context, &parts, UInt32(parts.count), 1)!
            initial = made
            type = LLVMTypeOf(made)
        }
        if one.isExternal, let existing = LLVMGetNamedGlobal(module.module, one.symbolName) { return existing }
        // The definition of what was declared before it takes its place.
        let declared = one.isExternal ? nil : LLVMGetNamedGlobal(module.module, one.symbolName)
        let made = LLVMAddGlobal(module.module, type, one.symbolName)!
        if let declared, LLVMGetInitializer(declared) == nil {
            statics = statics.map { $0 == declared ? made : $0 }
            LLVMReplaceAllUsesWith(declared, made)
            LLVMDeleteGlobal(declared)
            LLVMSetValueName2(made, one.symbolName, one.symbolName.utf8.count)
        }
        LLVMSetAlignment(made, UInt32(one.alignment))
        if let initial {
            LLVMSetInitializer(made, initial)
            if one.isWeak { LLVMSetLinkage(made, LLVMWeakAnyLinkage) }
            else if !one.isExported { LLVMSetLinkage(made, LLVMInternalLinkage) }
        } else if one.isWeak {
            LLVMSetLinkage(made, LLVMExternalWeakLinkage)
        }
        // `main` writes the words that hold the arguments.
        if one.isConstant && !holdsArguments { LLVMSetGlobalConstant(made, 1) }
        if one.isThreadLocal { LLVMSetThreadLocal(made, 1) }
        if let section = one.section { LLVMSetSection(made, section) }
        setVisibility(made, one.visibility)
        return made
    }

    func setVisibility(_ value: LLVMValueRef, _ visibility: String?) {
        if visibility == "default" || visibility == "protected" { askedToBeSeen.insert(value) }
        if visibility == "hidden" { LLVMSetVisibility(value, LLVMHiddenVisibility) }
        if visibility == "protected" { LLVMSetVisibility(value, LLVMProtectedVisibility) }
    }

    func global(_ bytes: [UInt8]) -> LLVMValueRef {
        if let known = strings[bytes] { return known }
        var values: [LLVMValueRef?] = bytes.map { constant(byteType, UInt64($0)) }
        let array = LLVMConstArray2(byteType, &values, UInt64(values.count))
        let made = LLVMAddGlobal(module.module, LLVMArrayType2(byteType, UInt64(bytes.count)), ".str")!
        LLVMSetInitializer(made, array)
        LLVMSetGlobalConstant(made, 1)
        LLVMSetLinkage(made, LLVMPrivateLinkage)
        strings[bytes] = made
        return made
    }

    @discardableResult
    func intrinsic(_ name: String, _ overloads: [LLVMTypeRef], _ arguments: [LLVMValueRef]) -> LLVMValueRef {
        let id = LLVMLookupIntrinsicID(name, name.utf8.count)
        var chosen: [LLVMTypeRef?] = overloads
        let declaration = LLVMGetIntrinsicDeclaration(module.module, id, &chosen, chosen.count)!
        let type = LLVMIntrinsicGetType(context, id, &chosen, chosen.count)!
        var list: [LLVMValueRef?] = arguments
        return LLVMBuildCall2(builder, type, declaration, &list, UInt32(list.count), "")
    }

    // MARK: - Bodies

    struct Frame {
        var function: MIRFunction
        var llvm: LLVMValueRef
        var slots: [LLVMValueRef]
        var blocks: [LLVMBasicBlockRef]
        var result: LLVMValueRef?
        var suspending = false
        var needs: SuspendingValues? = nil
        /// Where the storage of its locals begins and ends, when optimized.
        var storage: FrameStorage? = nil
        /// The slots that stand for the `@bits` fields a statement writes.
        var fieldSlots: [MIRPlace: LLVMValueRef] = [:]
        /// The temporaries that live where they go (InPlace.swift).
        var inPlace: [LocalID: InPlace] = [:]
    }

    /// Room in the frame. It is made in the first block, whatever asks: made
    /// where it is used, it would be taken again at every use in a loop.
    func alloca(_ size: Int, _ alignment: Int) -> LLVMValueRef {
        let current = LLVMGetInsertBlock(builder)!
        let entry = LLVMGetEntryBasicBlock(LLVMGetBasicBlockParent(current))!
        if let first = LLVMGetFirstInstruction(entry) {
            LLVMPositionBuilderBefore(builder, first)
        } else {
            LLVMPositionBuilderAtEnd(builder, entry)
        }
        defer { LLVMPositionBuilderAtEnd(builder, current) }
        // A suspending function's stack is never realigned: what that takes is
        // in no report of its frame (§12.7). Room for the alignment is part of
        // the slot, and the address is rounded up in it.
        let extra = inSuspending ? max(0, alignment - 16) : 0
        var made = LLVMBuildAlloca(builder, LLVMArrayType2(byteType, UInt64(size + extra)), "")!
        LLVMSetAlignment(made, UInt32(alignment - extra))
        if extra > 0 {
            var past: [LLVMValueRef?] = [constant(wordType, UInt64(alignment - 1))]
            let up = LLVMBuildGEP2(builder, byteType, made, &past, 1, "")!
            made = intrinsic(
                "llvm.ptrmask", [pointerType, wordType],
                [up, constant(wordType, UInt64(bitPattern: Int64(-alignment)))])
        }
        return made
    }

    func gep(_ base: LLVMValueRef, _ offset: Int) -> LLVMValueRef {
        if offset == 0 { return base }
        var index: [LLVMValueRef?] = [constant(wordType, UInt64(offset))]
        let made = LLVMBuildGEP2(builder, byteType, base, &index, 1, "")!
        if let known = underAligned[base] { underAligned[made] = min(known, divisor(offset)) }
        return made
    }

    /// The addresses that are aligned to less than what is there needs, as in a
    /// `@repr(packed)` struct (§6.3). No access claims more than it has (§13).
    var underAligned: [LLVMValueRef: Int] = [:]

    func aligned(_ address: LLVMValueRef, atMost alignment: Int) -> Int {
        max(1, min(alignment, underAligned[address] ?? alignment))
    }

    /// The largest power of two that divides an offset.
    func divisor(_ offset: Int) -> Int { offset == 0 ? 1 << 30 : offset & -offset }

    func memcpy(
        _ destination: LLVMValueRef, _ destinationAlignment: UInt32,
        _ source: LLVMValueRef, _ sourceAlignment: UInt32, _ length: LLVMValueRef
    ) {
        let to = UInt32(aligned(destination, atMost: Int(destinationAlignment)))
        let from = UInt32(aligned(source, atMost: Int(sourceAlignment)))
        if expandsCopies {
            expandedCopy(destination, to, source, from, length)
            return
        }
        if inSuspending {
            suspendingCopy(destination, to, source, from, length)
            return
        }
        LLVMBuildMemCpy(builder, destination, to, source, from, length)
    }

    func load(_ type: LLVMTypeRef, _ address: LLVMValueRef, _ alignment: Int) -> LLVMValueRef {
        let value = LLVMBuildLoad2(builder, type, address, "")!
        LLVMSetAlignment(value, UInt32(aligned(address, atMost: alignment)))
        return value
    }

    @discardableResult
    func store(_ value: LLVMValueRef, _ address: LLVMValueRef, _ alignment: Int) -> LLVMValueRef {
        let made = LLVMBuildStore(builder, value, address)!
        LLVMSetAlignment(made, UInt32(aligned(address, atMost: alignment)))
        return made
    }

    /// The largest alignment that both allow.
    func aligned(_ alignment: Int, _ offset: Int) -> Int {
        offset == 0 ? alignment : min(alignment, offset & -offset)
    }

    /// Marks the branch back of a loop as that of one not to be unrolled.
    private func keepRolled(_ branch: LLVMValueRef) {
        let name = "llvm.loop.unroll.disable"
        var text: [LLVMMetadataRef?] = [LLVMMDStringInContext2(context, name, name.utf8.count)]
        // A loop's node is its own first operand.
        let itself = LLVMTemporaryMDNode(context, nil, 0)!
        var operands: [LLVMMetadataRef?] = [itself, LLVMMDNodeInContext2(context, &text, 1)]
        let node = LLVMMDNodeInContext2(context, &operands, 2)!
        LLVMMetadataReplaceAllUsesWith(itself, node)
        LLVMSetMetadata(branch, LLVMGetMDKindIDInContext(context, "llvm.loop", 9), LLVMMetadataAsValue(context, node))
    }

    func copy(_ source: LLVMValueRef, to destination: LLVMValueRef, _ type: TypeID) {
        let size = properties.size(type)
        guard size > 0 else { return }
        if let single = scalar(type) {
            store(load(single, source, alignment(type)), destination, alignment(type))
        } else {
            let align = UInt32(alignment(type))
            memcpy(destination, align, source, align, constant(wordType, UInt64(size)))
        }
    }

    func offset(of projection: Projection, in type: TypeID) -> Int {
        switch projection {
        case .field(let i), .tupleElement(let i):
            return properties.layout.layout(of: type)!.fields.first { $0.declIndex == i }!.offset
        case .payload(let c, let i):
            if case .optional = types[type] { return properties.layout.enumShape(of: type)!.payloadOffset }
            if case .errorSet = types[type] { return properties.layout.enumShape(of: type)!.payloadOffset }
            guard case .nominal(let sym, let args) = types[type] else { return 0 }
            return properties.layout.enumShape(of: type)!.payloadOffset
                + properties.layout.enumCaseFields(enumSym: sym, typeArgs: args, caseIndex: c)[i].offset
        case .word(let i):
            return i * pointerBytes
        case .index, .element:
            fatalError("an offset known only when it runs")
        }
    }

    func address(of place: MIRPlace, _ frame: Frame) -> (LLVMValueRef, TypeID) {
        if let slot = frame.fieldSlots[place] { return (slot, properties.type(of: place, in: frame.function)) }
        // What is read of a `@bits` field is a copy (§6.3).
        if let (parent, field) = bitFieldPlace(place, frame) {
            let slot = alloca(size(field.type), alignment(field.type))
            loadBits(field, from: address(of: parent, frame).0, into: slot)
            return (slot, field.type)
        }
        let base: LLVMValueRef
        switch place.base {
        case .local(let l): base = frame.slots[l]
        case .pointee(let l): base = load(pointerType, frame.slots[l], pointerBytes)
        }
        var type = frame.function.locals[place.localID].type.type
        var offset = 0
        var address = base
        // What the address is certain to be a multiple of, from the layout.
        var known = alignment(type)
        for step in place.path {
            let next = properties.type(of: step, in: type)
            switch step {
            case .index(let l), .element(let l):
                let index = load(intType(64), frame.slots[l], 8)
                let narrow = target.pointerBits == 64 ? index : LLVMBuildTrunc(builder, index, wordType, "")!
                var bytes: [LLVMValueRef?] = [LLVMBuildMul(builder, narrow, constant(wordType, UInt64(properties.stride(next))), "")]
                address = LLVMBuildGEP2(builder, byteType, gep(address, offset), &bytes, 1, "")
                offset = 0
                known = min(known, divisor(properties.stride(next)))
            default:
                let here = self.offset(of: step, in: type)
                offset += here
                known = min(known, divisor(here))
            }
            type = next
        }
        let made = gep(address, offset)
        if known < alignment(type) { underAligned[made] = known }
        return (made, type)
    }

    /// Writes a constant to `destination`.
    func write(_ constant: Constant, _ destination: LLVMValueRef) {
        switch constant {
        case .int(let value, let type):
            guard let scalar = scalar(type) else { return }
            store(self.constant(scalar, value, signed: isSigned(type)), destination, alignment(type))
        case .wide(let value, let type):
            guard let scalar = scalar(type) else { return }
            store(self.constant(scalar, value), destination, alignment(type))
        case .float(let value, let type):
            guard let scalar = scalar(type) else { return }
            store(LLVMConstReal(scalar, value), destination, alignment(type))
        case .bool(let value):
            store(self.constant(byteType, value ? 1 : 0), destination, 1)
        case .unit:
            break
        case .string(let bytes, let type):
            // A byte string is an array of its bytes.
            if case .array = types[type] {
                if !bytes.isEmpty {
                    memcpy(destination, 1, global(bytes), 1, self.constant(wordType, UInt64(bytes.count)))
                }
                return
            }
            store(global(bytes.isEmpty ? [0] : bytes), destination, pointerBytes)
            store(self.constant(wordType, UInt64(bytes.count)), gep(destination, pointerBytes), pointerBytes)
        }
    }

    func type(of operand: Operand, _ frame: Frame) -> TypeID {
        switch operand {
        case .copy(let p), .move(let p): return properties.type(of: p, in: frame.function)
        case .constant(.int(_, let t)), .constant(.wide(_, let t)), .constant(.float(_, let t)), .constant(.string(_, let t)): return t
        case .constant(.bool): return types.boolType
        case .constant(.unit): return types.unitType
        }
    }

    /// Where the value of an operand is, a constant being put somewhere.
    func location(_ operand: Operand, _ frame: Frame) -> LLVMValueRef {
        if let place = operand.place { return address(of: place, frame).0 }
        let type = type(of: operand, frame)
        let slot = alloca(properties.size(type), alignment(type))
        if case .constant(let c) = operand { write(c, slot) }
        return slot
    }

    func value(_ operand: Operand, _ frame: Frame) -> LLVMValueRef {
        let type = type(of: operand, frame)
        guard let scalar = scalar(type) else { fatalError("no scalar for \(types.format(type, symbols: symbols)) in \(frame.function.symbolName): \(operand)") }
        switch operand {
        case .constant(.int(let v, let t)): return constant(scalar, v, signed: isSigned(t))
        case .constant(.float(let v, _)): return LLVMConstReal(scalar, v)
        case .constant(.bool(let v)): return constant(byteType, v ? 1 : 0)
        default: return load(scalar, location(operand, frame), alignment(type))
        }
    }

    func define(_ index: Int, _ f: MIRFunction) {
        let function = functions[index]
        let entry = LLVMAppendBasicBlockInContext(context, function, "entry")
        LLVMPositionBuilderAtEnd(builder, entry)
        underAligned = [:]
        inSuspending = f.suspendLocal != nil
        expandsCopies = f.usesNoFloat && !noFloat
        summary = FiberSummary()
        pack = nil
        summary.span = f.span
        summary.symbol = symbolName(of: function)
        defer {
            if inSuspending { summaries[index] = summary }
            inSuspending = false
            expandsCopies = false
        }
        if f.isNaked {
            // The block is the whole body: no frame, and nothing moved (§12.3).
            let none = Frame(function: f, llvm: function, slots: [], blocks: [], result: nil)
            for block in f.blocks {
                for (statement, _) in block.statements { if case .asm(let body) = statement { emit(body, none) } }
            }
            LLVMBuildUnreachable(builder)
            return
        }
        let indirect = signature(of: f).indirectResult
        var frame = Frame(
            function: f, llvm: function, slots: Array(repeating: LLVMConstNull(pointerType), count: f.locals.count),
            blocks: [], result: indirect ? LLVMGetParam(function, 0) : nil)
        // §9.7: the result is built where the caller wants it. Not behind the C
        // ABI, where nothing says that the pointer aliases nothing.
        let inPlace = indirect && f.foreign == nil
        var argument: UInt32 = indirect ? 1 : 0
        if f.suspendLocal != nil {
            summary.counted = FrameFloor.locals(of: f, program: program, keeps: keepsSome)
                .filter { !(inPlace && $0 == 0) }
            summary.floor = summary.counted.reduce(0) { $0 + properties.size(f.locals[$1].type.type) }
            summary.keepsAll = !optimizing
        }
        if f.suspendLocal != nil && optimizing {
            frame.storage = FrameStorage(function: f, program: program, keeps: keepsSome)
        }
        frame.inPlace = inPlaceTemporaries(f)
        let scopes = f.suspendLocal == nil && optimizing ? scopeStorage(f, frame.inPlace) : ScopeStorage()
        for (id, local) in f.locals.enumerated()
        where frame.storage?.pinned.contains(id) != true && !(inPlace && id == 0) && frame.inPlace[id] == nil {
            switch local.type {
            case .value(let t): frame.slots[id] = alloca(properties.size(t), alignment(t))
            case .address: frame.slots[id] = alloca(pointerBytes, pointerBytes)
            }
        }
        if let storage = frame.storage { pin(storage.pinned.sorted().filter { !(inPlace && $0 == 0) }, &frame) }
        if inPlace { frame.slots[0] = frame.result! }
        // Each after what it goes into, which may go further itself.
        var placed: Set<LocalID> = []
        func place(_ id: LocalID) {
            guard let into = frame.inPlace[id], placed.insert(id).inserted else { return }
            place(into.parent)
            frame.slots[id] = gep(frame.slots[into.parent], into.offset)
        }
        for id in frame.inPlace.keys.sorted() { place(id) }
        let foreign = f.foreign != nil ? foreignValues(of: f).parameters : nil
        frame.suspending = f.suspendLocal != nil
        if frame.suspending { frame.needs = SuspendingValues(f, in: program, properties: properties) }
        // What moves the other arguments may already need the worker's stack.
        if let record = f.suspendLocal {
            store(LLVMGetParam(function, LLVMCountParams(function) - 1), frame.slots[record], pointerBytes)
        }
        for (position, parameter) in f.parameters.enumerated() {
            let type = f.locals[parameter.local].type.type
            let slot = frame.slots[parameter.local]
            if let foreign, !parameter.byPointer {
                let value = foreign[position]
                if value.indirect {
                    copyBytes(LLVMGetParam(function, argument), slot, type)
                    argument += 1
                } else if foreignScalar(type) != nil {
                    store(LLVMGetParam(function, argument), slot, alignment(type))
                    argument += 1
                } else {
                    let room = padded(type)
                    for part in value.parts {
                        store(LLVMGetParam(function, argument), gep(room, part.offset), aligned(16, part.offset))
                        argument += 1
                    }
                    copyBytes(room, slot, type)
                }
            } else if parameter.byPointer {
                let incoming = LLVMGetParam(function, argument)!
                argument += 1
                if case .address = f.locals[parameter.local].type {
                    store(incoming, slot, pointerBytes)
                } else {
                    copy(incoming, to: slot, type)
                }
            } else {
                for word in words(type) {
                    store(LLVMGetParam(function, argument), gep(slot, word.offset), aligned(alignment(type), word.offset))
                    argument += 1
                }
            }
        }
        frame.blocks = f.blocks.indices.map { LLVMAppendBasicBlockInContext(context, function, "bb\($0)") }
        LLVMBuildBr(builder, frame.blocks[0])
        for (id, block) in f.blocks.enumerated() {
            LLVMPositionBuilderAtEnd(builder, frame.blocks[id])
            for local in frame.storage?.endsOnEntry[id] ?? [] { mark("end", local, frame) }
            for (index, (statement, span)) in block.statements.enumerated() {
                currentSpan = span
                for local in frame.storage?.starts[id]?[index] ?? [] { mark("start", local, frame) }
                for local in scopes.starts[id]?[index] ?? [] { mark("start", local, frame) }
                emit(statement, frame)
                for local in scopes.ends[id]?[index] ?? [] { mark("end", local, frame) }
                for local in frame.storage?.ends[id]?[index] ?? [] { mark("end", local, frame) }
            }
            emit(block.terminator, block.span, frame)
        }
    }

    /// Gives what is live across a suspension one block of the frame, each at
    /// an offset of its own, and hands its address to assembly that does
    /// nothing: no pass may then split it, promote it or leave a part out, and
    /// with no lifetime markers code generation shares none of it (§12.7).
    private func pin(_ pinned: [LocalID], _ frame: inout Frame) {
        let held = pinned.map { id -> (id: LocalID, size: Int, alignment: Int) in
            switch frame.function.locals[id].type {
            case .value(let t): return (id, properties.size(t), alignment(t))
            case .address: return (id, pointerBytes, pointerBytes)
            }
        }
        // One aligned above 16 has a slot of its own, which `alloca` rounds up.
        var offsets: [(id: LocalID, offset: Int)] = []
        var end = 0, most = 1
        for one in held.sorted(by: { ($1.alignment, $0.id) < ($0.alignment, $1.id) }) where one.alignment <= 16 {
            end = (end + one.alignment - 1) / one.alignment * one.alignment
            offsets.append((one.id, end))
            end += one.size
            most = max(most, one.alignment)
        }
        var rooms: [LLVMValueRef] = []
        if end > 0 {
            let block = alloca(end, most)
            LLVMSetValueName2(block, "pinned", 6)
            for (id, offset) in offsets { frame.slots[id] = gep(block, offset) }
            rooms.append(block)
        } else {
            for (id, _) in offsets { frame.slots[id] = alloca(0, 1) }
        }
        summary.pinned = end
        for one in held where one.alignment > 16 {
            frame.slots[one.id] = alloca(one.size, one.alignment)
            summary.pinned += one.size
            rooms.append(frame.slots[one.id])
        }
        var parameters: [LLVMTypeRef?] = [pointerType]
        let type = LLVMFunctionType(voidType, &parameters, 1, 0)!
        let nothing = LLVMGetInlineAsm(type, "", 0, "r", 1, 1, 0, LLVMInlineAsmDialectATT, 0)!
        for room in rooms {
            var arguments: [LLVMValueRef?] = [room]
            LLVMBuildCall2(builder, type, nothing, &arguments, 1, "")
        }
    }

    /// Says that the storage of a local begins or ends, where its slot is the
    /// room itself: a slot that is rounded up into one, or of no size, keeps it.
    private func mark(_ which: String, _ local: LocalID, _ frame: Frame) {
        let slot = frame.slots[local]
        guard LLVMIsAAllocaInst(slot) != nil, LLVMGetArrayLength2(LLVMGetAllocatedType(slot)) > 0 else { return }
        intrinsic("llvm.lifetime.\(which)", [pointerType], [slot])
    }

    /// Whether what an assignment writes leaves some of what was there: a case
    /// of a `@repr(union)`, or `@bits` fields, which are merged into words.
    func keepsSome(_ rvalue: Rvalue) -> Bool {
        guard case .aggregate(let whole, let index, let parts) = rvalue,
              case .nominal(let symbol, _) = types[whole], case .struct(let s) = symbols[symbol] else { return false }
        if s.isUnion && index != nil { return true }
        return parts.indices.contains { bitField($0, of: whole) != nil }
    }

    func emit(_ statement: Statement, _ frame: Frame) {
        if frame.suspending && needsWorker(statement, frame) {
            onWorker(statement, frame)
            return
        }
        var frame = frame
        var stores: [(MIRPlace, BitField, LLVMValueRef)] = []
        for place in written(by: statement) where frame.fieldSlots[place] == nil {
            guard let (parent, field) = bitFieldPlace(place, frame) else { continue }
            let slot = alloca(size(field.type), alignment(field.type))
            loadBits(field, from: address(of: parent, frame).0, into: slot)
            frame.fieldSlots[place] = slot
            stores.append((parent, field, slot))
        }
        defer {
            for (parent, field, slot) in stores { storeBits(field, from: slot, into: address(of: parent, frame).0, frame) }
        }
        switch statement {
        case .assign(let place, let rvalue):
            // An address local is given its address.
            if case .address = frame.function.locals[place.localID].type, case .local = place.base, place.path.isEmpty {
                if case .addressOf(let source) = rvalue {
                    store(address(of: source, frame).0, frame.slots[place.localID], pointerBytes)
                } else if case .staticAddress(let id) = rvalue {
                    store(addressOfStatic(id), frame.slots[place.localID], pointerBytes)
                } else if case .reinterpret(let pointer, _) = rvalue {
                    store(load(pointerType, location(pointer, frame), pointerBytes), frame.slots[place.localID], pointerBytes)
                } else if case .spanData(let source) = rvalue {
                    store(load(pointerType, address(of: source, frame).0, pointerBytes), frame.slots[place.localID], pointerBytes)
                } else if case .use(let pointer) = rvalue {
                    // An address taken from where one is held.
                    store(load(pointerType, location(pointer, frame), pointerBytes), frame.slots[place.localID], pointerBytes)
                }
                return
            }
            let (destination, type) = address(of: place, frame)
            emit(rvalue, into: destination, type, frame)
        case .call(let call, let result):
            emit(call, into: result, frame)
        case .drop(let place):
            let (value, type) = address(of: place, frame)
            guard let glue = program.dropGlue[type] else { return }
            var list: [LLVMValueRef?] = [value]
            LLVMBuildCall2(builder, functionTypes[glue], functions[glue], &list, 1, "")
        case .volatileStore(let place, let operand):
            let (destination, type) = address(of: place, frame)
            LLVMSetVolatile(store(value(operand, frame), destination, alignment(type)), 1)
        case .storeUnaligned(let place, let operand):
            let (destination, type) = address(of: place, frame)
            let size = properties.size(type)
            if size > 0 {
                memcpy(destination, 1, location(operand, frame), UInt32(alignment(type)), constant(wordType, UInt64(size)))
            }
        case .atomic(let op):
            emit(op, frame)
        case .asm(let block):
            emit(block, frame)
        case .fence(let order):
            _ = LLVMBuildFence(builder, order.map(atomicOrdering) ?? LLVMAtomicOrderingSequentiallyConsistent, order == nil ? 1 : 0, "")
        case .dissolve, .forget, .scopeEnd:
            break
        }
    }

    func atomicOrdering(_ position: Int) -> LLVMAtomicOrdering {
        [LLVMAtomicOrderingMonotonic, LLVMAtomicOrderingAcquire, LLVMAtomicOrderingRelease,
         LLVMAtomicOrderingAcquireRelease, LLVMAtomicOrderingSequentiallyConsistent][position]
    }

    func emit(_ op: AtomicOp, _ frame: Frame) {
        let (address, whole) = address(of: op.place, frame)
        guard case .nominal(_, let arguments) = types[whole], case .type(let element)? = arguments.first else {
            fatalError("an atomic access of what is not an `Atomic`")
        }
        let width = alignment(element)
        let order = atomicOrdering(op.order)
        func keep(_ made: LLVMValueRef, at offset: Int = 0) {
            guard let destination = op.destination else { return }
            store(made, gep(self.address(of: destination, frame).0, offset), width)
        }
        // A double word, `[2]UInt`, is accessed as one integer of 128 bits, and an
        // optional pointer as the one integer it takes up.
        let double: LLVMTypeRef? = scalar(element) == nil ? intType(size(element) * 8) : nil
        let access = double == nil ? width : size(element)
        func word(_ operand: Operand) -> LLVMValueRef {
            guard let double else { return value(operand, frame) }
            guard case .copy(let place) = operand else {
                guard case .move(let place) = operand else { fatalError("a double word that is not in memory") }
                return load(double, self.address(of: place, frame).0, width)
            }
            return load(double, self.address(of: place, frame).0, width)
        }
        switch op.kind {
        case .load:
            let made = load(double ?? scalar(element)!, address, access)
            LLVMSetOrdering(made, order)
            keep(made)
        case .store:
            let made = LLVMBuildStore(builder, word(op.value!), address)!
            LLVMSetAlignment(made, UInt32(access))
            LLVMSetOrdering(made, order)
        case .exchange, .fetchAdd, .fetchSub, .fetchAnd, .fetchOr, .fetchXor:
            let operation: LLVMAtomicRMWBinOp
            switch op.kind {
            case .fetchAdd: operation = LLVMAtomicRMWBinOpAdd
            case .fetchSub: operation = LLVMAtomicRMWBinOpSub
            case .fetchAnd: operation = LLVMAtomicRMWBinOpAnd
            case .fetchOr: operation = LLVMAtomicRMWBinOpOr
            case .fetchXor: operation = LLVMAtomicRMWBinOpXor
            default: operation = LLVMAtomicRMWBinOpXchg
            }
            keep(LLVMBuildAtomicRMW(builder, operation, address, word(op.value!), order, 0)!)
        case .compareExchange, .compareExchangeWeak:
            let pair = LLVMBuildAtomicCmpXchg(
                builder, address, word(op.expected!), word(op.value!), order, atomicOrdering(op.failure), 0)!
            if op.kind == .compareExchangeWeak { LLVMSetWeak(pair, 1) }
            guard let destination = op.destination else { return }
            let tuple = self.address(of: destination, frame).1
            store(boolean(LLVMBuildExtractValue(builder, pair, 1, "")!), gep(self.address(of: destination, frame).0, offset(of: .tupleElement(0), in: tuple)), 1)
            keep(LLVMBuildExtractValue(builder, pair, 0, "")!, at: offset(of: .tupleElement(1), in: tuple))
        }
    }

    func emit(_ block: InlineAsm, _ frame: Frame) {
        var arguments: [LLVMValueRef?] = []
        var parameters: [LLVMTypeRef?] = []
        for input in block.inputs {
            let made: LLVMValueRef
            switch input {
            case .value(let operand): made = value(operand, frame)
            case .function(let id): made = functions[id]
            case .staticSymbol(let id): made = statics[id]
            }
            arguments.append(made)
            parameters.append(LLVMTypeOf(made))
        }
        let outputs = block.outputs.map { address(of: $0, frame) }
        var results: [LLVMTypeRef?] = outputs.map { scalar($0.1) }
        let result: LLVMTypeRef
        switch results.count {
        case 0: result = voidType
        case 1: result = results[0]!
        default: result = LLVMStructTypeInContext(context, &results, UInt32(results.count), 0)
        }
        let type = LLVMFunctionType(result, &parameters, UInt32(parameters.count), 0)!
        let constraints = block.constraints.joined(separator: ",")
        // x86 is written destination first, as `out dx, al` is.
        let dialect = target.triple.hasPrefix("x86_64") ? LLVMInlineAsmDialectIntel : LLVMInlineAsmDialectATT
        let assembly = LLVMGetInlineAsm(
            type, block.template, block.template.utf8.count, constraints, constraints.utf8.count,
            block.isVolatile ? 1 : 0, 0, dialect, 0)!
        let made = LLVMBuildCall2(builder, type, assembly, &arguments, UInt32(arguments.count), "")!
        for (i, output) in outputs.enumerated() {
            let part = outputs.count == 1 ? made : LLVMBuildExtractValue(builder, made, UInt32(i), "")!
            store(part, output.0, alignment(output.1))
        }
    }

    func emit(_ call: Call, into destination: MIRPlace?, _ frame: Frame) {
        let callee = program.functions[call.callee]
        if let operation = callee.fiber {
            emit(operation, call, into: destination, frame)
            return
        }
        if frame.suspending && callee.suspendLocal != nil {
            // Lowering has refused what cannot be told.
            summary.calls.append(frame.needs!.need(of: call)!)
            if call.code != nil { summary.indirect += 1 }
        }
        if callee.foreign != nil {
            emitForeign(call, callee, into: destination, frame)
            return
        }
        let made = signature(of: callee)
        var arguments: [LLVMValueRef?] = []
        var indirect: LLVMValueRef? = nil
        if made.indirectResult {
            indirect = destination.map { address(of: $0, frame).0 } ?? alloca(properties.size(callee.result), alignment(callee.result))
            arguments.append(indirect)
        }
        for (position, operand) in call.arguments.enumerated() {
            // The arguments of a variadic function beyond its parameters.
            guard position < callee.parameters.count else { arguments.append(value(operand, frame)); continue }
            let parameter = callee.parameters[position]
            if parameter.byPointer {
                if let place = operand.place, place.path.isEmpty, case .local = place.base,
                   case .address = frame.function.locals[place.localID].type {
                    arguments.append(load(pointerType, frame.slots[place.localID], pointerBytes))
                } else {
                    arguments.append(location(operand, frame))
                }
            } else {
                let type = callee.locals[parameter.local].type.type
                let parts = words(type)
                if parts.isEmpty { continue }
                let source = location(operand, frame)
                for word in parts {
                    arguments.append(load(word.type, gep(source, word.offset), aligned(alignment(type), word.offset)))
                }
            }
        }
        let code = call.code.map { load(pointerType, location($0, frame), pointerBytes) } ?? functions[call.callee]
        let result = LLVMBuildCall2(builder, functionTypes[call.callee], code, &arguments, UInt32(arguments.count), "")!
        guard !made.indirectResult, !callee.returnsNever, properties.size(callee.result) > 0, let destination else { return }
        let target = address(of: destination, frame).0
        let parts = words(callee.result)
        for (i, word) in parts.enumerated() {
            let part = parts.count == 1 ? result : LLVMBuildExtractValue(builder, result, UInt32(i), "")!
            store(part, gep(target, word.offset), aligned(alignment(callee.result), word.offset))
        }
    }

    func emitForeign(_ call: Call, _ callee: MIRFunction, into destination: MIRPlace?, _ frame: Frame) {
        let (result, values) = foreignValues(of: callee)
        var arguments: [LLVMValueRef?] = []
        var indirect: LLVMValueRef? = nil
        if result?.indirect == true {
            indirect = padded(callee.result)
            arguments.append(indirect)
        }
        for (position, operand) in call.arguments.enumerated() {
            // The arguments of a `...` are integers, floats and pointers.
            guard position < callee.parameters.count else { arguments.append(value(operand, frame)); continue }
            let parameter = callee.parameters[position]
            let type = callee.locals[parameter.local].type.type
            if parameter.byPointer {
                if let place = operand.place, place.path.isEmpty, case .local = place.base,
                   case .address = frame.function.locals[place.localID].type {
                    arguments.append(load(pointerType, frame.slots[place.localID], pointerBytes))
                } else {
                    arguments.append(location(operand, frame))
                }
                continue
            }
            if let single = foreignScalar(type) {
                arguments.append(load(single, location(operand, frame), alignment(type)))
                continue
            }
            // A copy, which the callee may write.
            let room = padded(type)
            copyBytes(location(operand, frame), room, type)
            if values[position].indirect {
                arguments.append(room)
            } else {
                for part in values[position].parts { arguments.append(load(part.type, gep(room, part.offset), aligned(16, part.offset))) }
            }
        }
        let code = call.code.map { load(pointerType, location($0, frame), pointerBytes) } ?? functions[call.callee]
        let made = LLVMBuildCall2(builder, functionTypes[call.callee], code, &arguments, UInt32(arguments.count), "")!
        markForeign(made, callee, isCall: true)
        guard let result, !callee.returnsNever, let destination else { return }
        let target = address(of: destination, frame).0
        if let indirect {
            copyBytes(indirect, target, callee.result)
        } else if foreignScalar(callee.result) != nil {
            store(made, target, alignment(callee.result))
        } else {
            let room = padded(callee.result)
            for (i, part) in result.parts.enumerated() {
                let one = result.parts.count == 1 ? made : LLVMBuildExtractValue(builder, made, UInt32(i), "")!
                store(one, gep(room, part.offset), aligned(16, part.offset))
            }
            copyBytes(room, target, callee.result)
        }
    }

    func emit(_ terminator: Terminator, _ span: SourceSpan, _ frame: Frame) {
        switch terminator {
        case .goto(let b):
            LLVMBuildBr(builder, frame.blocks[b])
        case .branch(let condition, let then, let otherwise):
            let bit = LLVMBuildTrunc(builder, value(condition, frame), intType(1), "")
            LLVMBuildCondBr(builder, bit, frame.blocks[then], frame.blocks[otherwise])
        case .switchInt(let operand, let cases, let otherwise):
            let subject = value(operand, frame)
            let made = LLVMBuildSwitch(builder, subject, frame.blocks[otherwise], UInt32(cases.count))
            for (number, block) in cases { LLVMAddCase(made, constant(LLVMTypeOf(subject), number), frame.blocks[block]) }
        case .check(let condition, let expected, _, let next):
            let bit = LLVMBuildTrunc(builder, value(condition, frame), intType(1), "")
            let failed = LLVMAppendBasicBlockInContext(context, frame.llvm, "trap")!
            if expected {
                LLVMBuildCondBr(builder, bit, frame.blocks[next], failed)
            } else {
                LLVMBuildCondBr(builder, bit, failed, frame.blocks[next])
            }
            LLVMPositionBuilderAtEnd(builder, failed)
            callPanic(span)
        case .panic:
            callPanic(span)
        case .returnNormally:
            let f = frame.function
            let size = properties.size(f.result)
            if f.returnsNever {
                LLVMBuildUnreachable(builder)
            } else if let indirect = frame.result {
                if f.foreign != nil { copy(frame.slots[0], to: indirect, f.result) }
                LLVMBuildRetVoid(builder)
            } else if size == 0 {
                LLVMBuildRetVoid(builder)
            } else {
                var parts: [(offset: Int, type: LLVMTypeRef)]
                var source = frame.slots[0]
                var sourceAlignment = alignment(f.result)
                if f.foreign != nil {
                    parts = foreignValues(of: f).result!.parts
                    if foreignScalar(f.result) == nil {
                        source = padded(f.result)
                        sourceAlignment = 16
                        copyBytes(frame.slots[0], source, f.result)
                    }
                } else {
                    parts = words(f.result)
                }
                let values = parts.map { load($0.type, gep(source, $0.offset), aligned(sourceAlignment, $0.offset)) }
                if values.count == 1 {
                    LLVMBuildRet(builder, values[0])
                } else {
                    var list: [LLVMValueRef?] = values
                    LLVMBuildAggregateRet(builder, &list, UInt32(list.count))
                }
            }
        case .unreachable:
            LLVMBuildUnreachable(builder)
        }
    }

    func callPanic(_ span: SourceSpan) {
        if inSuspending {
            outline([], [], noReturn: true) { _ in self.callPanic(span) }
            return
        }
        let location = locate(span)
        let file = Array(location.file.utf8)
        var arguments: [LLVMValueRef?] = [
            global(file), constant(wordType, UInt64(file.count)), constant(intType(32), UInt64(location.line)),
        ]
        LLVMBuildCall2(builder, panic.type, panic.value, &arguments, 3, "")
        LLVMBuildUnreachable(builder)
    }

    // MARK: - Rvalues

    func boolean(_ bit: LLVMValueRef) -> LLVMValueRef { LLVMBuildZExt(builder, bit, byteType, "") }

    func overflow(_ op: BinaryOp, _ signed: Bool, _ a: LLVMValueRef, _ b: LLVMValueRef) -> LLVMValueRef {
        let name: String
        switch op {
        case .add: name = "add"
        case .sub: name = "sub"
        default: name = "mul"
        }
        let pair = intrinsic("llvm.\(signed ? "s" : "u")\(name).with.overflow", [LLVMTypeOf(a)], [a, b])
        return LLVMBuildExtractValue(builder, pair, 1, "")
    }

    func emit(_ rvalue: Rvalue, into destination: LLVMValueRef, _ type: TypeID, _ frame: Frame) {
        func put(_ value: LLVMValueRef) { store(value, destination, alignment(type)) }
        switch rvalue {
        case .use(let operand):
            // What was built where it goes is there.
            if let place = operand.place, place.isLocal, frame.inPlace[place.localID] != nil { return }
            if let place = operand.place {
                copy(address(of: place, frame).0, to: destination, type)
            } else if case .constant(let c) = operand {
                write(c, destination)
            }
        case .unary(let op, let operand):
            let source = self.type(of: operand, frame)
            let v = value(operand, frame)
            switch op {
            case .negate: put(types.isFloat(source) ? LLVMBuildFNeg(builder, v, "") : LLVMBuildNeg(builder, v, ""))
            case .logicalNot: put(LLVMBuildXor(builder, v, constant(byteType, 1), ""))
            case .bitNot: put(LLVMBuildNot(builder, v, ""))
            }
        case .binary(let op, let lhs, let rhs, let mode):
            put(binary(op, lhs, rhs, mode, frame))
        case .overflows(let op, let lhs, let rhs):
            let source = self.type(of: lhs, frame)
            put(boolean(overflow(op, isSigned(source), value(lhs, frame), value(rhs, frame))))
        case .fits(let operand, let target):
            put(boolean(fits(operand, target, frame)))
        case .convert(let operand, let target, let saturating):
            put(convert(operand, target, saturating, frame))
        case .aggregate(let whole, let index, let parts):
            if let index, case .nominal(let symbol, _) = types[whole], case .struct(let s) = symbols[symbol], s.isUnion {
                // Its `case` is the one field written; the rest stays as it was.
                emit(.use(parts[0]), into: gep(destination, offset(of: .field(index), in: whole)),
                     properties.fields(of: whole)[index], frame)
            } else if let index {
                guard let shape = properties.layout.enumShape(of: whole) else { return }
                if shape.tagSize == 0 && index == 0, case .optional = types[whole] {
                    store(LLVMConstNull(pointerType), destination, pointerBytes)
                }
                if shape.tagSize > 0 {
                    store(constant(intType(shape.tagSize * 8), properties.tags(of: whole)[index]), destination, shape.tagSize)
                }
                for (i, part) in parts.enumerated() {
                    emit(.use(part), into: gep(destination, offset(of: .payload(case: index, field: i), in: whole)),
                         properties.cases(of: whole)![index][i], frame)
                }
            } else if let (element, _) = properties.array(whole) {
                for (i, part) in parts.enumerated() {
                    emit(.use(part), into: gep(destination, i * properties.stride(element)), element, frame)
                }
            } else {
                let isTuple: Bool
                if case .tuple = types[whole] { isTuple = true } else { isTuple = false }
                let fields = properties.fields(of: whole)
                let room = aligned(destination, atMost: alignment(whole))
                for (i, part) in parts.enumerated() {
                    if !isTuple, let bits = bitField(i, of: whole) {
                        let slot = alloca(size(bits.type), alignment(bits.type))
                        emit(.use(part), into: slot, bits.type, frame)
                        storeBits(bits, from: slot, into: destination, frame)
                        continue
                    }
                    let here = offset(of: isTuple ? .tupleElement(i) : .field(i), in: whole)
                    let field = gep(destination, here)
                    let known = min(room, divisor(here))
                    if known < alignment(fields[i]) { underAligned[field] = known }
                    emit(.use(part), into: field, fields[i], frame)
                }
            }
        case .addressOf(let place):
            store(address(of: place, frame).0, destination, pointerBytes)
        case .lanes(let op, let arguments):
            lanes(op, arguments, into: destination, type, frame)
        case .repeatElement(let operand, let count):
            guard count > 0, let (element, _) = properties.array(type) else { return }
            emit(.use(operand), into: destination, element, frame)
            guard count > 1 else { return }
            let stride = properties.stride(element)
            guard stride > 0 else { return }
            // Each element is copied from the one before it.
            let head = LLVMGetInsertBlock(builder)!
            let loop = LLVMAppendBasicBlockInContext(context, frame.llvm, "repeat")!
            let done = LLVMAppendBasicBlockInContext(context, frame.llvm, "repeated")!
            LLVMBuildBr(builder, loop)
            LLVMPositionBuilderAtEnd(builder, loop)
            let index = LLVMBuildPhi(builder, wordType, "")!
            var offset: [LLVMValueRef?] = [LLVMBuildMul(builder, index, constant(wordType, UInt64(stride)), "")]
            let at = LLVMBuildGEP2(builder, byteType, destination, &offset, 1, "")!
            copy(destination, to: at, element)
            let next = LLVMBuildAdd(builder, index, constant(wordType, 1), "")!
            var values: [LLVMValueRef?] = [constant(wordType, 1), next]
            var blocks: [LLVMBasicBlockRef?] = [head, loop]
            LLVMAddIncoming(index, &values, &blocks, 2)
            let again = LLVMBuildCondBr(builder, LLVMBuildICmp(builder, LLVMIntULT, next, constant(wordType, UInt64(count)), ""), loop, done)!
            // Where no loop becomes a `memset`, one that is unrolled writes the
            // element out field by field for each of its copies.
            if (target.isBare || noFloat) && count * stride > 128 { keepRolled(again) }
            LLVMPositionBuilderAtEnd(builder, done)
        case .reinterpret(let operand, _):
            let size = properties.size(type)
            guard size > 0 else { return }
            let align = UInt32(alignment(self.type(of: operand, frame)))
            memcpy(destination, UInt32(alignment(type)), location(operand, frame), align, constant(wordType, UInt64(size)))
        case .volatileLoad(let place):
            let (source, loaded) = address(of: place, frame)
            let made = load(scalar(loaded)!, source, alignment(loaded))
            LLVMSetVolatile(made, 1)
            store(made, destination, alignment(loaded))
        case .loadUnaligned(let place):
            let (source, loaded) = address(of: place, frame)
            let size = properties.size(loaded)
            if size > 0 {
                memcpy(destination, UInt32(alignment(loaded)), source, 1, constant(wordType, UInt64(size)))
            }
        case .staticAddress(let id):
            store(addressOfStatic(id), destination, pointerBytes)
        case .functionAddress(let id):
            store(functions[id], destination, pointerBytes)
        case .spanData(let place):
            store(load(pointerType, address(of: place, frame).0, pointerBytes), destination, pointerBytes)
        case .makeFunction(let id, let environment, let captured):
            store(functions[id], destination, pointerBytes)
            let data: LLVMValueRef
            switch environment {
            case .none: data = LLVMConstNull(pointerType)
            case .place(let place), .moved(let place): data = address(of: place, frame).0
            case .pointer(let operand): data = load(pointerType, location(operand, frame), pointerBytes)
            }
            store(data, gep(destination, pointerBytes), pointerBytes)
            if program.functions[id].suspendLocal != nil { storeNeed(id, captured, destination, frame) }
        case .makeDyn(let place, let table):
            store(address(of: place, frame).0, destination, pointerBytes)
            store(tables[table], gep(destination, pointerBytes), pointerBytes)
        case .tableSlot(let table, let index):
            let start = load(pointerType, location(table, frame), pointerBytes)
            guard tablesHoldDistances else {
                store(load(pointerType, gep(start, index * pointerBytes), pointerBytes), destination, pointerBytes)
                break
            }
            let distance = LLVMBuildSExt(builder, load(intType(32), gep(start, index * 4), 4), intType(64), "")
            var offsets: [LLVMValueRef?] = [distance]
            store(LLVMBuildGEP2(builder, byteType, start, &offsets, 1, ""), destination, pointerBytes)
        case .validUTF8(let view):
            validUTF8(address(of: view, frame).0, frame, into: destination)
        case .textOrder(let a, let b):
            textOrder(address(of: a, frame).0, address(of: b, frame).0, into: destination)
        case .length(let place):
            var length = load(wordType, gep(address(of: place, frame).0, pointerBytes), pointerBytes)
            if properties.size(type) * 8 > target.pointerBits { length = LLVMBuildZExt(builder, length, intType(properties.size(type) * 8), "")! }
            put(length)
        case .makeView(let data, let count):
            store(address(of: data, frame).0, destination, pointerBytes)
            store(value(count, frame), gep(destination, pointerBytes), pointerBytes)
        case .discriminant(let place):
            let (base, whole) = address(of: place, frame)
            guard let shape = properties.layout.enumShape(of: whole) else { return }
            // As wide as what is written: `rawValue` may be narrower than a word.
            let result = scalar(type)!
            var tag = constant(result, 0)
            if shape.tagSize == 0, case .optional = types[whole] {
                let pointer = load(pointerType, base, pointerBytes)
                let some = LLVMBuildICmp(builder, LLVMIntNE, pointer, LLVMConstNull(pointerType), "")!
                tag = LLVMBuildZExt(builder, some, result, "")
            }
            if shape.tagSize > 0 {
                let narrow = load(intType(shape.tagSize * 8), base, shape.tagSize)
                // A raw value keeps its sign.
                var signed = false
                if case .nominal(let sym, _) = types[whole], case .enum(let e) = symbols[sym], let raw = e.rawType { signed = isSigned(raw) }
                tag = resized(narrow, to: result, signed: signed)
            }
            put(tag)
        }
    }

    func binary(_ op: BinaryOp, _ lhs: Operand, _ rhs: Operand, _ mode: ArithMode, _ frame: Frame) -> LLVMValueRef {
        let source = type(of: lhs, frame)
        let a = value(lhs, frame), b = value(rhs, frame)
        let float = types.isFloat(source), signed = isSigned(source)
        func integers(_ s: LLVMIntPredicate, _ u: LLVMIntPredicate) -> LLVMValueRef {
            boolean(LLVMBuildICmp(builder, signed ? s : u, a, b, ""))
        }
        func floats(_ predicate: LLVMRealPredicate) -> LLVMValueRef { boolean(LLVMBuildFCmp(builder, predicate, a, b, "")) }
        if mode == .saturating {
            let prefix = signed ? "s" : "u"
            switch op {
            case .add: return intrinsic("llvm.\(prefix)add.sat", [LLVMTypeOf(a)], [a, b])
            case .sub: return intrinsic("llvm.\(prefix)sub.sat", [LLVMTypeOf(a)], [a, b])
            default:
                // The sign of the product says which end it passed.
                let product = LLVMBuildMul(builder, a, b, "")!
                // All ones, without the sign bit for a signed type: at any width.
                let ones = LLVMConstAllOnes(LLVMTypeOf(a))!
                let most = signed ? LLVMBuildLShr(builder, ones, constant(LLVMTypeOf(a), 1), "")! : ones
                var bound = most
                if signed {
                    let negative = LLVMBuildICmp(builder, LLVMIntSLT, LLVMBuildXor(builder, a, b, ""), constant(LLVMTypeOf(a), 0), "")
                    bound = LLVMBuildSelect(builder, negative, LLVMBuildNot(builder, most, ""), most, "")
                }
                return LLVMBuildSelect(builder, overflow(.mul, signed, a, b), bound, product, "")
            }
        }
        switch op {
        case .add, .wrapAdd: return float ? LLVMBuildFAdd(builder, a, b, "") : LLVMBuildAdd(builder, a, b, "")
        case .sub, .wrapSub: return float ? LLVMBuildFSub(builder, a, b, "") : LLVMBuildSub(builder, a, b, "")
        case .mul, .wrapMul: return float ? LLVMBuildFMul(builder, a, b, "") : LLVMBuildMul(builder, a, b, "")
        case .div: return float ? LLVMBuildFDiv(builder, a, b, "") : signed ? LLVMBuildSDiv(builder, a, b, "") : LLVMBuildUDiv(builder, a, b, "")
        case .rem:
            if float { hasFloatRemainder = true }
            return float ? LLVMBuildFRem(builder, a, b, "") : signed ? LLVMBuildSRem(builder, a, b, "") : LLVMBuildURem(builder, a, b, "")
        // The amount may be of another type; it has been seen to be in range.
        case .shl: return LLVMBuildShl(builder, a, resized(b, to: LLVMTypeOf(a), signed: false), "")
        case .shr:
            let amount = resized(b, to: LLVMTypeOf(a), signed: false)
            return signed ? LLVMBuildAShr(builder, a, amount, "") : LLVMBuildLShr(builder, a, amount, "")
        case .bitAnd: return LLVMBuildAnd(builder, a, b, "")
        case .bitOr: return LLVMBuildOr(builder, a, b, "")
        case .bitXor: return LLVMBuildXor(builder, a, b, "")
        case .eq: return float ? floats(LLVMRealOEQ) : integers(LLVMIntEQ, LLVMIntEQ)
        case .neq: return float ? floats(LLVMRealUNE) : integers(LLVMIntNE, LLVMIntNE)
        case .lt: return float ? floats(LLVMRealOLT) : integers(LLVMIntSLT, LLVMIntULT)
        case .lte: return float ? floats(LLVMRealOLE) : integers(LLVMIntSLE, LLVMIntULE)
        case .gt: return float ? floats(LLVMRealOGT) : integers(LLVMIntSGT, LLVMIntUGT)
        case .gte: return float ? floats(LLVMRealOGE) : integers(LLVMIntSGE, LLVMIntUGE)
        case .rangeClosed, .rangeHalfOpen, .logicalAnd, .logicalOr, .nilCoalesce:
            fatalError("lowered before code generation")
        }
    }

    /// An integer as one of type `wanted`.
    func resized(_ value: LLVMValueRef, to wanted: LLVMTypeRef, signed: Bool) -> LLVMValueRef {
        let given = LLVMGetIntTypeWidth(LLVMTypeOf(value)), width = LLVMGetIntTypeWidth(wanted)
        if given == width { return value }
        if given > width { return LLVMBuildTrunc(builder, value, wanted, "") }
        return signed ? LLVMBuildSExt(builder, value, wanted, "") : LLVMBuildZExt(builder, value, wanted, "")
    }

    /// Whether the value is in the range of the integer type `target` (§4.2).
    func fits(_ operand: Operand, _ target: TypeID, _ frame: Frame) -> LLVMValueRef {
        let source = type(of: operand, frame)
        let v = value(operand, frame)
        if types.isFloat(target) {
            // It fits unless it becomes infinite without having been so.
            let made = convert(operand, target, false, frame)
            let infinite = { (x: LLVMValueRef, test: LLVMRealPredicate) in
                let real = LLVMTypeOf(x)!
                let size = self.intrinsic("llvm.fabs", [real], [x])
                return LLVMBuildFCmp(self.builder, test, size, LLVMConstReal(real, .infinity), "")!
            }
            let finite = infinite(made, LLVMRealUNE)
            return types.isFloat(source) ? LLVMBuildOr(builder, finite, infinite(v, LLVMRealOEQ), "") : finite
        }
        let bits = properties.size(target) * 8, signed = isSigned(target)
        if types.isFloat(source) {
            let real = LLVMTypeOf(v)
            let limit = Double(sign: .plus, exponent: signed ? bits - 1 : bits, significand: 1.0)
            let least = signed ? -limit : 0
            // Truncation toward zero takes what is within one below the least.
            // Both bounds as the source holds them: `Float32` has no -2^31 - 1.
            let narrow = properties.size(source) == 4
            let exact = narrow ? Float(least - 1) == Float(least) : least - 1 == least
            let below = exact ? LLVMBuildFCmp(builder, LLVMRealOGE, v, LLVMConstReal(real, least), "")
                : LLVMBuildFCmp(builder, LLVMRealOGT, v, LLVMConstReal(real, least - 1), "")
            let above = LLVMBuildFCmp(builder, LLVMRealOLT, v, LLVMConstReal(real, limit), "")
            return LLVMBuildAnd(builder, below, above, "")
        }
        // Compared in a width that holds both types.
        let wide = intType(130)
        let value = isSigned(source) ? LLVMBuildSExt(builder, v, wide, "")! : LLVMBuildZExt(builder, v, wide, "")!
        let one = LLVMConstInt(wide, 1, 0)!
        let top = LLVMBuildShl(builder, one, LLVMConstInt(wide, UInt64(signed ? bits - 1 : bits), 0), "")!
        let least = signed ? LLVMBuildNeg(builder, top, "")! : LLVMConstInt(wide, 0, 0)!
        let above = LLVMBuildICmp(builder, LLVMIntSLT, value, top, "")
        let below = LLVMBuildICmp(builder, LLVMIntSGE, value, least, "")
        return LLVMBuildAnd(builder, above, below, "")
    }

    func convert(_ operand: Operand, _ target: TypeID, _ saturating: Bool, _ frame: Frame) -> LLVMValueRef {
        let source = type(of: operand, frame)
        var v = value(operand, frame)
        let result = scalar(target)!
        switch (types.isFloat(source), types.isFloat(target)) {
        case (true, true):
            return properties.size(target) > properties.size(source)
                ? LLVMBuildFPExt(builder, v, result, "") : LLVMBuildFPTrunc(builder, v, result, "")
        case (false, true):
            return isSigned(source) ? LLVMBuildSIToFP(builder, v, result, "") : LLVMBuildUIToFP(builder, v, result, "")
        case (true, false):
            if saturating {
                return intrinsic("llvm.\(isSigned(target) ? "fptosi" : "fptoui").sat", [result, LLVMTypeOf(v)], [v])
            }
            return isSigned(target) ? LLVMBuildFPToSI(builder, v, result, "") : LLVMBuildFPToUI(builder, v, result, "")
        case (false, false):
            let from = properties.size(source) * 8, to = properties.size(target) * 8
            if saturating {
                let wide = intType(130)
                var value = isSigned(source) ? LLVMBuildSExt(builder, v, wide, "")! : LLVMBuildZExt(builder, v, wide, "")!
                let one = LLVMConstInt(wide, 1, 0)!
                let top = LLVMBuildShl(builder, one, LLVMConstInt(wide, UInt64(isSigned(target) ? to - 1 : to), 0), "")!
                let most = LLVMBuildSub(builder, top, one, "")!
                let least = isSigned(target) ? LLVMBuildNeg(builder, top, "")! : LLVMConstInt(wide, 0, 0)!
                value = intrinsic("llvm.smin", [wide], [value, most])
                value = intrinsic("llvm.smax", [wide], [value, least])
                return LLVMBuildTrunc(builder, value, result, "")
            }
            if to < from { v = LLVMBuildTrunc(builder, v, result, "") }
            if to > from { v = isSigned(source) ? LLVMBuildSExt(builder, v, result, "") : LLVMBuildZExt(builder, v, result, "") }
            return v
        }
    }
}
