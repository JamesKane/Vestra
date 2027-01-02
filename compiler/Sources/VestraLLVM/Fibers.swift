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
    /// What each of its suspending calls needs is the largest of.
    public var calls: [[NeedTerm]] = []
    public var usesWorker = false
    /// The bytes of what is live across a suspension, which its frame holds.
    public var pinned = 0
    /// What §12.7 counts of the frame whatever a build does, and the locals
    /// that make it up.
    public var floor = 0
    public var counted: [LocalID] = []
    /// Built without a pipeline, so that each local has a slot of its own.
    public var keepsAll = false
    public var pauses = false
    /// How many of its suspending calls are through a value: the only calls
    /// through a register that its code may have.
    public var indirect = 0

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
            // Lane-wise division and conversions of 128-bit lanes call one too,
            // and `mulAdd` where there is no fused instruction (§11).
            case .lanes(let op, let operands):
                if op == .mulAdd && target.archName == "x86_64" && !frame.function.features.contains("+fma") {
                    return true
                }
                return operands.contains { one in
                    let source = self.type(of: one, frame)
                    if case .array(let element, _) = types[source] { return wide(element) }
                    return wide(source)
                }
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
        // A scalar that no one holds the address of goes to the thunk as a
        // value, and comes back as one if it is written. Then nothing but this
        // function can reach it, and it need not stay in memory.
        // Only a write of the local itself: one through the address it holds
        // reads it.
        var written: LocalID? = nil
        switch statement {
        case .call(_, let destination?): written = destination.isLocal ? destination.localID : nil
        case .assign(let place, _): written = place.isLocal ? place.localID : nil
        default: break
        }
        var read: Set<LocalID> = []
        if case .call(let call, _) = statement {
            read.formUnion((call.arguments + (call.code.map { [$0] } ?? [])).compactMap(\.place?.localID))
        }
        if case .assign(_, let rvalue) = statement { read.formUnion(rvalue.places.map(\.localID)) }
        let locals = used.sorted()
        let passed = locals.map { local -> Passed in
            let slot = frame.slots[local]
            guard let type = byValue(local, frame) else { return .value(slot) }
            return .copy(slot, type, into: local != written || read.contains(local), back: local == written)
        }
        outline(passed, frame.function.features) { values in
            var inner = frame
            inner.suspending = false
            inner.llvm = LLVMGetBasicBlockParent(LLVMGetInsertBlock(self.builder))
            for (local, value) in zip(locals, values) { inner.slots[local] = value }
            self.emit(statement, inner)
        }
    }

    /// The type a local of an optimized function is passed to a thunk as, if
    /// it goes by value.
    private func byValue(_ local: LocalID, _ frame: Frame) -> LLVMTypeRef? {
        guard let storage = frame.storage, !storage.pinned.contains(local),
              !storage.addressTaken.contains(local) else { return nil }
        switch frame.function.locals[local].type {
        case .address: return pointerType
        case .value(let type):
            return properties.size(type) <= pointerBytes ? scalar(type) : nil
        }
    }

    /// What a thunk is given.
    enum Passed {
        /// A value, such as the address of a slot.
        case value(LLVMValueRef)
        /// What a slot holds: the thunk has a slot of its own for it.
        case copy(LLVMValueRef, LLVMTypeRef, into: Bool, back: Bool)
    }

    /// Makes a function of what `body` writes and calls it on the worker's
    /// stack. `body` is given each value as it was passed, and for a copy the
    /// thunk's slot.
    func outline(
        _ passed: [Passed], _ features: [String], noReturn: Bool = false, _ body: ([LLVMValueRef]) -> Void
    ) {
        let current = LLVMGetInsertBlock(builder)!
        let caller = LLVMGetBasicBlockParent(current)!
        let pack = threadPack(passed.count)
        for (i, one) in passed.enumerated() {
            switch one {
            case .value(let value): store(value, gep(pack, i * pointerBytes), pointerBytes)
            case .copy(let slot, let type, let into, _):
                if into { store(load(type, slot, pointerBytes), gep(pack, i * pointerBytes), pointerBytes) }
            }
        }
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
            attribute(thunk, functionIndex, "no-builtins", "")
        }
        LLVMSetLinkage(thunk, LLVMInternalLinkage)
        LLVMPositionBuilderAtEnd(builder, LLVMAppendBasicBlockInContext(context, thunk, "entry"))
        inSuspending = false
        let given = LLVMGetParam(thunk, 0)!
        let loaded = passed.enumerated().map { i, one -> LLVMValueRef in
            let at = gep(given, i * pointerBytes)
            switch one {
            case .value(let value): return load(LLVMTypeOf(value), at, pointerBytes)
            case .copy(_, let type, let into, _):
                let slot = alloca(pointerBytes, pointerBytes)
                if into { store(load(type, at, pointerBytes), slot, pointerBytes) }
                return slot
            }
        }
        body(loaded)
        if !noReturn {
            for (i, one) in passed.enumerated() {
                if case .copy(_, let type, _, true) = one {
                    store(load(type, loaded[i], pointerBytes), gep(given, i * pointerBytes), pointerBytes)
                }
            }
            LLVMBuildRetVoid(builder)
        }
        inSuspending = true
        LLVMPositionBuilderAtEnd(builder, current)
        summary.usesWorker = true
        call(FiberRuntime.onWorkerName, nil, [pack, thunk, record(of: caller)])
        if noReturn {
            LLVMBuildUnreachable(builder)
            return
        }
        for (i, one) in passed.enumerated() {
            if case .copy(let slot, let type, _, true) = one {
                store(load(type, gep(pack, i * pointerBytes), pointerBytes), slot, pointerBytes)
            }
        }
    }

    /// Where the arguments of a thunk are put. A thunk has returned before the
    /// next is called, so an optimized function has one for all of them. A
    /// thunk that takes nothing is given no pack.
    private func threadPack(_ count: Int) -> LLVMValueRef {
        if optimizing && count == 0 { return LLVMConstNull(pointerType) }
        if !optimizing { return alloca(max(1, count) * pointerBytes, pointerBytes) }
        if let pack, count <= pack.count { return pack.value }
        let made = alloca(count * pointerBytes, pointerBytes)
        if let pack {
            LLVMReplaceAllUsesWith(pack.value, made)
            LLVMInstructionEraseFromParent(pack.value)
        }
        pack = (made, count)
        return made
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
        let made = LLVMBuildCall2(builder, type, function, &list, UInt32(list.count), "")!
        if fiberRuntime?.callsAsSystemV == true {
            let convention = UInt32(LLVMX8664SysVCallConv.rawValue)
            LLVMSetFunctionCallConv(function, convention)
            LLVMSetInstructionCallConv(made, convention)
        }
        return made
    }

    private func isShort(_ length: LLVMValueRef) -> Bool {
        LLVMIsAConstantInt(length) != nil && LLVMConstIntGetZExtValue(length) <= Self.inlineCopyLimit
    }

    private func inlineCopy(_ destination: LLVMValueRef, _ source: LLVMValueRef, _ length: LLVMValueRef) {
        let name = "llvm.memcpy.inline"
        let id = LLVMLookupIntrinsicID(name, name.utf8.count)
        var chosen: [LLVMTypeRef?] = [pointerType, pointerType, wordType]
        let declaration = LLVMGetIntrinsicDeclaration(module.module, id, &chosen, chosen.count)!
        let type = LLVMIntrinsicGetType(context, id, &chosen, chosen.count)!
        var arguments: [LLVMValueRef?] = [destination, source, length, constant(intType(1), 0)]
        LLVMBuildCall2(builder, type, declaration, &arguments, 4, "")
    }

    /// A copy that calls nothing, for `@nofp` code (§12.3).
    func expandedCopy(
        _ destination: LLVMValueRef, _ destinationAlignment: UInt32,
        _ source: LLVMValueRef, _ sourceAlignment: UInt32, _ length: LLVMValueRef
    ) {
        if isShort(length) {
            inlineCopy(destination, source, length)
            return
        }
        let words = min(destinationAlignment, sourceAlignment) >= 8 && LLVMIsAConstantInt(length) != nil
            && LLVMConstIntGetZExtValue(length) % 8 == 0
        let step = words ? 8 : 1
        let element = intType(step * 8)
        count(length, by: step) { offset in
            self.store(self.load(element, self.byte(source, offset), step), self.byte(destination, offset), step)
            return nil
        }
    }

    /// What `memcmp` would say: negative, 0 or positive.
    func expandedCompare(_ first: LLVMValueRef, _ second: LLVMValueRef, _ length: LLVMValueRef) -> LLVMValueRef {
        let i32 = intType(32)
        let result = alloca(4, 4)
        store(constant(i32, 0), result, 4)
        count(length, by: 1) { offset in
            let a = self.load(self.intType(8), self.byte(first, offset), 1)
            let b = self.load(self.intType(8), self.byte(second, offset), 1)
            let difference = LLVMBuildSub(
                self.builder, LLVMBuildZExt(self.builder, a, i32, ""), LLVMBuildZExt(self.builder, b, i32, ""), "")!
            self.store(difference, result, 4)
            return LLVMBuildICmp(self.builder, LLVMIntNE, difference, self.constant(i32, 0), "")
        }
        return load(i32, result, 4)
    }

    private func byte(_ base: LLVMValueRef, _ offset: LLVMValueRef) -> LLVMValueRef {
        var index: [LLVMValueRef?] = [offset]
        return LLVMBuildGEP2(builder, intType(8), base, &index, 1, "")!
    }

    /// Runs `body` for the offsets 0, `step`, and so on below `length`, until
    /// it says to stop.
    private func count(_ length: LLVMValueRef, by step: Int, _ body: (LLVMValueRef) -> LLVMValueRef?) {
        let function = LLVMGetBasicBlockParent(LLVMGetInsertBlock(builder))!
        let index = alloca(pointerBytes, pointerBytes)
        store(constant(wordType, 0), index, pointerBytes)
        let head = LLVMAppendBasicBlockInContext(context, function, "each")!
        let inside = LLVMAppendBasicBlockInContext(context, function, "one")!
        let done = LLVMAppendBasicBlockInContext(context, function, "done")!
        LLVMBuildBr(builder, head)
        LLVMPositionBuilderAtEnd(builder, head)
        let offset = load(wordType, index, pointerBytes)
        LLVMBuildCondBr(builder, LLVMBuildICmp(builder, LLVMIntULT, offset, length, ""), inside, done)
        LLVMPositionBuilderAtEnd(builder, inside)
        let stop = body(offset)
        store(LLVMBuildAdd(builder, offset, constant(wordType, UInt64(step)), ""), index, pointerBytes)
        if let stop {
            LLVMBuildCondBr(builder, stop, done, head)
        } else {
            LLVMBuildBr(builder, head)
        }
        LLVMPositionBuilderAtEnd(builder, done)
    }

    /// A copy in a suspending function calls nothing on the fiber's stack.
    func suspendingCopy(
        _ destination: LLVMValueRef, _ destinationAlignment: UInt32,
        _ source: LLVMValueRef, _ sourceAlignment: UInt32, _ length: LLVMValueRef
    ) {
        if isShort(length) {
            inlineCopy(destination, source, length)
            return
        }
        outline([destination, source, length].map(Passed.value), []) { values in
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
            if let entry = callee.fiberEntry {
                let body = callee.locals[callee.parameters[0].local].type.type
                put(stackSize(need(entry), captures(body)))
            } else {
                // A function value says what it needs (§7.4).
                put(stackSize(needWord(location(call.arguments[0], frame)), (0, 16)))
            }
        case .start:
            let body = callee.locals[callee.parameters[1].local].type.type
            let entry = callee.fiberEntry!
            let held = captures(body)
            start(argument(0), stackSize(need(entry), held), functions[entry], held, put) { moved in
                let size = self.properties.size(body)
                if size > 0 {
                    let align = UInt32(self.alignment(body))
                    self.memcpy(
                        moved, align, self.location(call.arguments[1], frame), align,
                        self.constant(self.wordType, UInt64(size)))
                }
                return moved
            }
        case .startBorrowed:
            // The captures stay where they are.
            let value = location(call.arguments[1], frame)
            let code = load(pointerType, value, pointerBytes)
            let environment = load(pointerType, gep(value, pointerBytes), pointerBytes)
            start(argument(0), stackSize(needWord(value), (0, 16)), code, (0, 16), put) { _ in environment }
        }
    }

    /// The third word of a suspending function value.
    private func needWord(_ value: LLVMValueRef) -> LLVMValueRef {
        load(wordType, gep(value, 2 * pointerBytes), pointerBytes)
    }

    /// Writes the third word of a value that is formed: what the code needs of
    /// itself, or through a capture what that needs and what the code adds.
    func storeNeed(_ code: InstanceID, _ captured: [MIRPlace], _ value: LLVMValueRef, _ frame: Frame) {
        var most = need(code)
        for (index, place) in captured.enumerated() {
            let added = need(code, index + 1)
            let through = LLVMBuildAdd(builder, added, needWord(address(of: place, frame).0), "")!
            let more = LLVMBuildICmp(builder, LLVMIntSGT, through, most, "")!
            most = LLVMBuildSelect(builder, more, through, most, "")!
        }
        store(most, gep(value, 2 * pointerBytes), pointerBytes)
    }

    /// The need of a function, which the link gives: with `term` 0 what it needs
    /// by itself, and else what it adds to the need of that captured value.
    private func need(_ instance: InstanceID, _ term: Int = 0) -> LLVMValueRef {
        needRequests.insert(NeedSymbol(instance: instance, term: term))
        let name = NeedSymbol(instance: instance, term: term).name
        let global = LLVMGetNamedGlobal(module.module, name) ?? {
            let made = LLVMAddGlobal(module.module, intType(64), name)!
            LLVMSetVisibility(made, LLVMHiddenVisibility)
            return made
        }()
        return load(intType(64), global, 8)
    }

    /// Where the captures of a body go below the record, and their alignment.
    private func captures(_ body: TypeID) -> (size: Int, alignment: Int) {
        let align = max(16, alignment(body))
        return ((properties.size(body) + 15) & ~15, align)
    }

    /// The need, the reserve, the record, the captures and what aligning them
    /// may take (§12.7).
    private func stackSize(_ needed: LLVMValueRef, _ held: (size: Int, alignment: Int)) -> LLVMValueRef {
        let word = intType(64)
        // The first context is popped before the frames are made.
        let saved = constant(word, UInt64(fiberRuntime!.savedSize))
        let more = LLVMBuildICmp(builder, LLVMIntUGT, needed, saved, "")!
        let most = LLVMBuildSelect(builder, more, needed, saved, "")!
        let rounded = LLVMBuildAnd(
            builder, LLVMBuildAdd(builder, most, constant(word, 15), ""), constant(word, ~15), "")!
        let extra = FiberRuntime.reserve + FiberRuntime.recordSize + held.size
            + (held.alignment > 16 ? held.alignment : 0)
        return LLVMBuildAdd(builder, rounded, constant(word, UInt64(extra)), "")
    }

    /// Builds the record and the first context of a fiber that runs `code`.
    /// `captures` are given room below the record, which `environment` fills or
    /// ignores for what the code takes as its environment.
    private func start(
        _ stack: LLVMValueRef, _ bytes: LLVMValueRef, _ code: LLVMValueRef,
        _ held: (size: Int, alignment: Int), _ put: (LLVMValueRef) -> Void,
        environment: (LLVMValueRef) -> LLVMValueRef
    ) {
        let runtime = fiberRuntime!
        func offset(_ base: LLVMValueRef, _ bytes: LLVMValueRef) -> LLVMValueRef {
            var index: [LLVMValueRef?] = [bytes]
            return LLVMBuildGEP2(builder, byteType, base, &index, 1, "")
        }
        func down(_ base: LLVMValueRef, _ bytes: Int) -> LLVMValueRef {
            offset(base, constant(wordType, UInt64(bitPattern: Int64(-bytes))))
        }
        let record = down(offset(stack, bytes), FiberRuntime.recordSize)
        var moved = down(record, held.size)
        if held.alignment > 16 {
            let address = LLVMBuildPtrToInt(builder, moved, wordType, "")!
            let low = LLVMBuildAnd(builder, address, constant(wordType, UInt64(held.alignment - 1)), "")!
            moved = offset(moved, LLVMBuildNeg(builder, low, ""))
        }
        let held = environment(moved)
        let area = down(moved, runtime.savedSize)
        for word in stride(from: 0, to: runtime.savedSize, by: pointerBytes) {
            store(constant(wordType, 0), gep(area, word), pointerBytes)
        }
        let registers = runtime.initialRegisters
        let resumeAt = LLVMGetNamedFunction(module.module, FiberRuntime.entryName) ?? {
            var none: [LLVMTypeRef?] = []
            let type = LLVMFunctionType(LLVMVoidTypeInContext(context), &none, 0, 0)!
            return LLVMAddFunction(module.module, FiberRuntime.entryName, type)!
        }()
        store(record, gep(area, runtime.offset(of: registers.record)), pointerBytes)
        store(code, gep(area, runtime.offset(of: registers.body)), pointerBytes)
        store(held, gep(area, runtime.offset(of: registers.environment)), pointerBytes)
        store(resumeAt, gep(area, runtime.offset(of: registers.link)), pointerBytes)
        store(area, record, pointerBytes)
        store(stack, gep(record, FiberRuntime.baseOffset), pointerBytes)
        store(code, gep(record, FiberRuntime.entryOffset), pointerBytes)
        store(held, gep(record, FiberRuntime.environmentOffset), pointerBytes)
        put(record)
    }
}

extension CodeGenerator {
    /// The address of a `static`: for a `@thread_local`, of this thread's one.
    func staticPointer(_ id: Int) -> LLVMValueRef {
        if bindsByRecords, program.statics[id].isImported { return boundAddress(program.statics[id].symbolName) }
        guard program.statics[id].isThreadLocal else { return statics[id] }
        return intrinsic("llvm.threadlocal.address", [pointerType], [statics[id]])
    }
}
