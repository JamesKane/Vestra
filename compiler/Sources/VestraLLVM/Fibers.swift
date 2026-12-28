import CLLVM
import VestraCore
import VestraMIR
import VestraSema
import VestraSyntax

// Code of suspending functions and the fiber operations (docs/10-fibers.md §4).

/// What a suspending function's need is made of.
public struct FiberSummary: Sendable {
    /// The name of the function in the object.
    public var symbol = ""
    public var span: SourceSpan? = nil
    /// The suspending functions it calls, once for each call.
    public var calls: [InstanceID] = []
    public var usesWorker = false
    public var pauses = false
    /// The largest alignment of anything in the frame.
    public var alignment = 16

    public init() {}
}

extension CodeGenerator {
    /// Constant copies up to this size are done in place.
    static var inlineCopyLimit: UInt64 { 256 }

    /// The bytes a switch keeps on the stack it leaves.
    public var savedSize: Int { fiberRuntime?.savedSize ?? 0 }

    func symbolName(of function: LLVMValueRef) -> String {
        var length = 0
        let name = LLVMGetValueName2(function, &length)!
        return String(decoding: UnsafeRawBufferPointer(start: name, count: length), as: UTF8.self)
    }

    /// Whether a statement of a suspending function calls something that does
    /// not suspend, which runs on the worker's stack (§12.7).
    func needsWorker(_ statement: Statement, _ frame: Frame) -> Bool {
        switch statement {
        case .call(let call, _):
            let callee = program.functions[call.callee]
            if let operation = callee.fiber { return operation != .pause && operation != .stackAddress }
            return callee.suspendLocal == nil
        case .drop(let place):
            return program.dropGlue[type(of: place, frame)] != nil
        case .assign(let place, let rvalue):
            // What LLVM may turn into a call of a helper.
            func wide(_ type: TypeID) -> Bool {
                if case .primitive(let p) = types[type] { return p == .int128 || p == .uint128 }
                return false
            }
            switch rvalue {
            case .textOrder: return true
            case .binary(let op, let a, _, _):
                let source = self.type(of: a, frame)
                return wide(source) || (op == .rem && types.isFloat(source))
            case .overflows(_, let a, _), .unary(_, let a), .fits(let a, _): return wide(self.type(of: a, frame))
            case .convert(let a, let target, _): return wide(self.type(of: a, frame)) || wide(target)
            default: return wide(type(of: place, frame)) && rvalue.places.isEmpty
            }
        default:
            return false
        }
    }

    func type(of place: MIRPlace, _ frame: Frame) -> TypeID {
        var type = frame.function.locals[place.localID].type.type
        for step in place.path { type = properties.type(of: step, in: type) }
        return type
    }

    /// Writes the statement into a thunk, which is called on the worker's stack.
    func onWorker(_ statement: Statement, _ frame: Frame) {
        var used: Set<LocalID> = []
        func use(_ place: MIRPlace) {
            used.insert(place.localID)
            for step in place.path {
                if case .index(let l) = step { used.insert(l) }
                if case .element(let l) = step { used.insert(l) }
            }
        }
        func use(_ operand: Operand) { if let place = operand.place { use(place) } }
        switch statement {
        case .call(let call, let destination):
            call.arguments.forEach(use)
            if let code = call.code { use(code) }
            if let destination { use(destination) }
        case .drop(let place):
            use(place)
        case .assign(let place, let rvalue):
            use(place)
            rvalue.places.forEach(use)
        default:
            break
        }
        let locals = used.sorted()
        outline(locals.map { frame.slots[$0] }, frame.function.features) { values in
            var inner = frame
            inner.suspending = false
            inner.llvm = LLVMGetBasicBlockParent(LLVMGetInsertBlock(self.builder))
            for (local, value) in zip(locals, values) { inner.slots[local] = value }
            self.emit(statement, inner)
        }
    }

    /// Makes a function of what `body` writes and calls it on the worker's
    /// stack, with `values` as it found them.
    func outline(
        _ values: [LLVMValueRef], _ features: [String], noReturn: Bool = false, _ body: ([LLVMValueRef]) -> Void
    ) {
        let current = LLVMGetInsertBlock(builder)!
        let caller = LLVMGetBasicBlockParent(current)!
        let pack = alloca(max(1, values.count) * pointerBytes, pointerBytes)
        for (i, value) in values.enumerated() { store(value, gep(pack, i * pointerBytes), pointerBytes) }
        var parameters: [LLVMTypeRef?] = [pointerType]
        let type = LLVMFunctionType(LLVMVoidTypeInContext(context), &parameters, 1, 0)!
        let thunk = LLVMAddFunction(module.module, "__vestra_thunk", type)!
        decorate(thunk)
        attribute(thunk, functionIndex, "noinline")
        // As the function it was part of, `@nofp` included.
        if !features.isEmpty {
            let all = (targetFeatures.isEmpty ? [] : [targetFeatures]) + features
            attribute(thunk, functionIndex, "target-features", all.joined(separator: ","))
            attribute(thunk, functionIndex, "noimplicitfloat")
        }
        LLVMSetLinkage(thunk, LLVMInternalLinkage)
        LLVMPositionBuilderAtEnd(builder, LLVMAppendBasicBlockInContext(context, thunk, "entry"))
        inSuspending = false
        let loaded = values.indices.map {
            load(LLVMTypeOf(values[$0]), gep(LLVMGetParam(thunk, 0), $0 * pointerBytes), pointerBytes)
        }
        body(loaded)
        if !noReturn { LLVMBuildRetVoid(builder) }
        inSuspending = true
        LLVMPositionBuilderAtEnd(builder, current)
        summary.usesWorker = true
        call(FiberRuntime.onWorkerName, nil, [pack, thunk, record(of: caller)])
        if noReturn { LLVMBuildUnreachable(builder) }
    }

    /// The `Suspend` word of the function being written, its last parameter.
    private func record(of function: LLVMValueRef) -> LLVMValueRef {
        LLVMGetParam(function, LLVMCountParams(function) - 1)
    }

    /// Calls a routine of the fiber runtime, whose parameters are pointers.
    @discardableResult
    private func call(_ name: String, _ result: LLVMTypeRef?, _ arguments: [LLVMValueRef]) -> LLVMValueRef {
        var parameters: [LLVMTypeRef?] = arguments.map { _ in pointerType }
        let type = LLVMFunctionType(result ?? LLVMVoidTypeInContext(context), &parameters, UInt32(arguments.count), 0)!
        let function = LLVMGetNamedFunction(module.module, name) ?? {
            let made = LLVMAddFunction(module.module, name, type)!
            attribute(made, functionIndex, "nounwind")
            return made
        }()
        var list: [LLVMValueRef?] = arguments
        return LLVMBuildCall2(builder, type, function, &list, UInt32(list.count), "")
    }

    /// A copy in a suspending function calls nothing on the fiber's stack.
    func suspendingCopy(
        _ destination: LLVMValueRef, _ destinationAlignment: UInt32,
        _ source: LLVMValueRef, _ sourceAlignment: UInt32, _ length: LLVMValueRef
    ) {
        if LLVMIsAConstantInt(length) != nil && LLVMConstIntGetZExtValue(length) <= Self.inlineCopyLimit {
            let name = "llvm.memcpy.inline"
            let id = LLVMLookupIntrinsicID(name, name.utf8.count)
            var chosen: [LLVMTypeRef?] = [pointerType, pointerType, wordType]
            let declaration = LLVMGetIntrinsicDeclaration(module.module, id, &chosen, chosen.count)!
            let type = LLVMIntrinsicGetType(context, id, &chosen, chosen.count)!
            var arguments: [LLVMValueRef?] = [destination, source, length, constant(intType(1), 0)]
            LLVMBuildCall2(builder, type, declaration, &arguments, 4, "")
            return
        }
        outline([destination, source, length], []) { values in
            LLVMBuildMemCpy(self.builder, values[0], destinationAlignment, values[1], sourceAlignment, values[2])
        }
    }

    // MARK: - The operations

    func emit(_ operation: FiberOperation, _ call: Call, into destination: MIRPlace?, _ frame: Frame) {
        let callee = program.functions[call.callee]
        func argument(_ i: Int) -> LLVMValueRef { value(call.arguments[i], frame) }
        func put(_ made: LLVMValueRef) {
            guard let destination else { return }
            store(made, address(of: destination, frame).0, pointerBytes)
        }
        switch operation {
        case .pause:
            summary.pauses = true
            self.call(FiberRuntime.pauseName, nil, [argument(0)])
        case .stackAddress:
            put(load(wordType, gep(argument(0), FiberRuntime.baseOffset), pointerBytes))
        case .resume:
            let next = self.call(FiberRuntime.resumeName, pointerType, [argument(0)])
            guard let destination else { return }
            let (target, type) = address(of: destination, frame)
            guard let shape = properties.layout.enumShape(of: type) else { return }
            let some = LLVMBuildICmp(builder, LLVMIntNE, next, LLVMConstNull(pointerType), "")!
            store(LLVMBuildZExt(builder, some, intType(shape.tagSize * 8), ""), target, shape.tagSize)
            store(next, gep(target, shape.payloadOffset), pointerBytes)
        case .stackSize:
            let body = callee.locals[callee.parameters[0].local].type.type
            put(stackSize(callee.fiberEntry!, body))
        case .start:
            start(callee, argument(0), location(call.arguments[1], frame), put)
        }
    }

    /// The need of a function, which the link gives.
    private func need(_ instance: InstanceID) -> LLVMValueRef {
        needRequests.insert(instance)
        let name = Self.needSymbol(instance)
        let global = LLVMGetNamedGlobal(module.module, name) ?? {
            let made = LLVMAddGlobal(module.module, intType(64), name)!
            LLVMSetVisibility(made, LLVMHiddenVisibility)
            return made
        }()
        return load(intType(64), global, 8)
    }

    public static func needSymbol(_ instance: InstanceID) -> String { "__vestra_need.\(instance).0" }

    /// Where the captures of a body go below the record, and their alignment.
    private func captures(_ body: TypeID) -> (size: Int, alignment: Int) {
        let align = max(16, alignment(body))
        return ((properties.size(body) + 15) & ~15, align)
    }

    /// The need, the reserve, the record, the captures and what aligning them
    /// may take (§12.7).
    private func stackSize(_ entry: InstanceID, _ body: TypeID) -> LLVMValueRef {
        let word = intType(64)
        let needed = need(entry)
        // The first context is popped before the frames are made.
        let saved = constant(word, UInt64(fiberRuntime!.savedSize))
        let more = LLVMBuildICmp(builder, LLVMIntUGT, needed, saved, "")!
        let most = LLVMBuildSelect(builder, more, needed, saved, "")!
        let rounded = LLVMBuildAnd(
            builder, LLVMBuildAdd(builder, most, constant(word, 15), ""), constant(word, ~15), "")!
        let held = captures(body)
        let extra = FiberRuntime.reserve + FiberRuntime.recordSize + held.size
            + (held.alignment > 16 ? held.alignment : 0)
        return LLVMBuildAdd(builder, rounded, constant(word, UInt64(extra)), "")
    }

    private func start(
        _ callee: MIRFunction, _ stack: LLVMValueRef, _ body: LLVMValueRef, _ put: (LLVMValueRef) -> Void
    ) {
        let runtime = fiberRuntime!
        let type = callee.locals[callee.parameters[1].local].type.type
        let entry = callee.fiberEntry!
        func offset(_ base: LLVMValueRef, _ bytes: LLVMValueRef) -> LLVMValueRef {
            var index: [LLVMValueRef?] = [bytes]
            return LLVMBuildGEP2(builder, byteType, base, &index, 1, "")
        }
        func down(_ base: LLVMValueRef, _ bytes: Int) -> LLVMValueRef {
            offset(base, constant(wordType, UInt64(bitPattern: Int64(-bytes))))
        }
        let record = down(offset(stack, stackSize(entry, type)), FiberRuntime.recordSize)
        let held = captures(type)
        var moved = down(record, held.size)
        if held.alignment > 16 {
            let address = LLVMBuildPtrToInt(builder, moved, wordType, "")!
            let low = LLVMBuildAnd(builder, address, constant(wordType, UInt64(held.alignment - 1)), "")!
            moved = offset(moved, LLVMBuildNeg(builder, low, ""))
        }
        let size = properties.size(type)
        if size > 0 {
            let align = UInt32(alignment(type))
            memcpy(moved, align, body, align, constant(wordType, UInt64(size)))
        }
        let area = down(moved, runtime.savedSize)
        for word in stride(from: 0, to: runtime.savedSize, by: pointerBytes) {
            store(constant(wordType, 0), gep(area, word), pointerBytes)
        }
        let code = functions[entry]
        let registers = runtime.initialRegisters
        let resumeAt = LLVMGetNamedFunction(module.module, FiberRuntime.entryName) ?? {
            var none: [LLVMTypeRef?] = []
            let type = LLVMFunctionType(LLVMVoidTypeInContext(context), &none, 0, 0)!
            return LLVMAddFunction(module.module, FiberRuntime.entryName, type)!
        }()
        store(record, gep(area, runtime.offset(of: registers.record)), pointerBytes)
        store(code, gep(area, runtime.offset(of: registers.body)), pointerBytes)
        store(moved, gep(area, runtime.offset(of: registers.environment)), pointerBytes)
        store(resumeAt, gep(area, runtime.offset(of: registers.link)), pointerBytes)
        store(area, record, pointerBytes)
        store(stack, gep(record, FiberRuntime.baseOffset), pointerBytes)
        store(code, gep(record, FiberRuntime.entryOffset), pointerBytes)
        store(moved, gep(record, FiberRuntime.environmentOffset), pointerBytes)
        put(record)
    }
}

extension CodeGenerator {
    /// The address of a `static`: for a `@thread_local`, of this thread's one.
    func staticPointer(_ id: Int) -> LLVMValueRef {
        guard program.statics[id].isThreadLocal else { return statics[id] }
        return intrinsic("llvm.threadlocal.address", [pointerType], [statics[id]])
    }
}
