import CLLVM

// What the backend asks of its own output in every build. A failure is a bug in
// the compiler, and the build fails rather than give a program that may write
// outside a stack.

extension CodeGenerator {
    private var definedFunctions: [LLVMValueRef] {
        var out: [LLVMValueRef] = []
        var next = LLVMGetFirstFunction(module.module)
        while let function = next {
            if LLVMCountBasicBlocks(function) > 0 { out.append(function) }
            next = LLVMGetNextFunction(function)
        }
        return out
    }

    private func instructions(of function: LLVMValueRef, _ body: (LLVMValueRef) throws -> Void) rethrows {
        var block = LLVMGetFirstBasicBlock(function)
        while let one = block {
            var next = LLVMGetFirstInstruction(one)
            while let instruction = next {
                try body(instruction)
                next = LLVMGetNextInstruction(instruction)
            }
            block = LLVMGetNextBasicBlock(one)
        }
    }

    private func internalError(_ text: String) -> LLVMBackendError {
        .emissionFailed("internal error: " + text)
    }

    /// No load or store goes past the slot of the frame that it is in, as far
    /// as the offset is a constant.
    func checkAccesses() throws {
        func size(_ type: LLVMTypeRef) -> Int? {
            switch LLVMGetTypeKind(type) {
            case LLVMIntegerTypeKind: return (Int(LLVMGetIntTypeWidth(type)) + 7) / 8
            case LLVMFloatTypeKind: return 4
            case LLVMDoubleTypeKind: return 8
            case LLVMPointerTypeKind: return pointerBytes
            case LLVMVectorTypeKind:
                return size(LLVMGetElementType(type)).map { $0 * Int(LLVMGetVectorSize(type)) }
            default: return nil
            }
        }
        /// The size of the slot an address is in, and where in it.
        func slot(_ address: LLVMValueRef) -> (size: Int, offset: Int)? {
            if LLVMIsAAllocaInst(address) != nil {
                return (Int(LLVMGetArrayLength2(LLVMGetAllocatedType(address))), 0)
            }
            guard LLVMIsAGetElementPtrInst(address) != nil, LLVMGetNumOperands(address) == 2,
                  let index = LLVMIsAConstantInt(LLVMGetOperand(address, 1)),
                  let base = slot(LLVMGetOperand(address, 0)) else { return nil }
            return (base.size, base.offset + Int(LLVMConstIntGetSExtValue(index)))
        }
        for function in definedFunctions {
            try instructions(of: function) { one in
                let opcode = LLVMGetInstructionOpcode(one)
                guard opcode == LLVMLoad || opcode == LLVMStore,
                      let found = slot(LLVMGetOperand(one, opcode == LLVMLoad ? 0 : 1)),
                      let width = size(LLVMTypeOf(opcode == LLVMLoad ? one : LLVMGetOperand(one, 0)))
                else { return }
                if found.offset < 0 || found.offset + width > found.size {
                    throw internalError(
                        "`\(symbolName(of: function))` accesses \(width) bytes at \(found.offset) of a slot of \(found.size)")
                }
            }
        }
    }

    /// Suspending code runs on a fiber's stack, which holds what §12.7 counts
    /// and no more (docs/10-fibers.md §4): it calls only what suspends and the
    /// switch routines, holds no address of thread-local storage, which a
    /// switch to another thread would make stale, and never realigns the
    /// stack. What is pinned in its frame keeps its place throughout.
    public func checkSuspending(assembly: String) throws {
        let prefix = target.triple.contains("apple") ? "_" : ""
        var indirect: [String: Int] = [:]
        for summary in summaries.values { indirect[prefix + summary.symbol] = summary.indirect }
        // One of another image is held to its budget there (§13.1).
        let allowed = Set(indirect.keys).union(
            ([FiberRuntime.onWorkerName, FiberRuntime.pauseName]
                + program.functions.filter { $0.isImported && $0.suspendLocal != nil }.map(\.symbolName)).map { prefix + $0 })

        for function in definedFunctions {
            let name = symbolName(of: function)
            guard indirect[prefix + name] != nil else { continue }
            try instructions(of: function) { one in
                if LLVMIsAIntrinsicInst(one) != nil, let callee = LLVMGetCalledValue(one) {
                    let called = symbolName(of: callee)
                    if called.hasPrefix("llvm.threadlocal") {
                        throw internalError("suspending `\(name)` holds \(called)")
                    }
                    if called.hasPrefix("llvm.lifetime") {
                        var length = 0
                        let text = LLVMGetValueName2(LLVMGetOperand(one, 0), &length)!
                        if String(cString: text).hasPrefix("pinned") {
                            throw internalError("suspending `\(name)` ends what is pinned")
                        }
                    }
                }
                for index in 0..<UInt32(LLVMGetNumOperands(one)) {
                    if let global = LLVMIsAGlobalVariable(LLVMGetOperand(one, index)), LLVMIsThreadLocal(global) != 0 {
                        throw internalError("suspending `\(name)` holds the address of thread-local storage")
                    }
                }
            }
        }

        var current: String? = nil
        var through = 0, seen = 0
        for line in assembly.split(separator: "\n") {
            if let first = line.first, first != " ", first != "\t" {
                // A label. A local one does not end the function it is in.
                guard let colon = line.lastIndex(of: ":") else { continue }
                var label = line[..<colon]
                if label.hasPrefix("\"") { label = label.dropFirst().prefix { $0 != "\"" } }
                if [".L", "LBB", "Ltmp", "Lloh", "Lfunc", "LCPI", "LJTI", "ltmp"].contains(where: label.hasPrefix) {
                    continue
                }
                current = indirect[String(label)] != nil ? String(label) : nil
                through = 0
                if current != nil { seen += 1 }
                continue
            }
            guard let name = current else { continue }
            let parts = line.split(whereSeparator: { $0 == " " || $0 == "\t" || $0 == "," })
            guard let mnemonic = parts.first, parts.count > 1 else { continue }
            if mnemonic.hasPrefix(".") {
                if mnemonic == ".section" { current = nil }
                continue
            }
            // How the address of a thread's own is asked for, by object format
            // and processor.
            let lowered = line.lowercased()
            if [
                "@tlvp", "@tpoff", "@gottpoff", "@tlsgd", "@tlsld", "@tlsdesc", ":tlsdesc", ":tprel", ":gottprel",
                "%tprel", "%tls_", "__tls_get_addr", "tpidr_el0", "tpidrro_el0", "%fs:", "%gs:",
            ]
                .contains(where: lowered.contains) {
                throw internalError("suspending `\(name)` takes the address of thread-local storage")
            }
            let first = parts[1]
            // `x86_64` names the destination last.
            if mnemonic.hasPrefix("and") && (first == "sp" || parts.last == "%rsp") {
                let mask = parts.count > 2 ? Int(parts[1].dropFirst()) ?? 0 : 0
                if !(parts.last == "%rsp" && mask >= -16) {
                    throw internalError("suspending `\(name)` realigns the stack")
                }
            }
            let isCall = ["bl", "blr", "call", "callq", "jal", "jalr", "tail"].contains(mnemonic)
            let isJump = ["b", "j", "jmp"].contains(mnemonic)
            guard isCall || isJump else { continue }
            if mnemonic == "blr" || mnemonic == "jalr" || first.hasPrefix("*") {
                // A jump through a register is one of a table.
                guard isCall else { continue }
                through += 1
                if through > indirect[name]! { throw internalError("suspending `\(name)` calls through a register") }
                continue
            }
            // The whole operand: a quoted name has commas and spaces in it.
            var called = line.drop { $0 == " " || $0 == "\t" }.dropFirst(mnemonic.count).drop { $0 == " " || $0 == "\t" }
            if called.hasPrefix("\"") {
                called = called.dropFirst().prefix { $0 != "\"" }
            } else {
                called = called.prefix { $0 != " " && $0 != "\t" && $0 != "," }
            }
            if let at = called.firstIndex(of: "@") { called = called[..<at] }
            if [".L", "LBB", "Ltmp"].contains(where: called.hasPrefix) { continue }
            if !allowed.contains(String(called)) { throw internalError("suspending `\(name)` calls `\(called)`") }
        }
        if seen != indirect.count {
            throw internalError("\(indirect.count - seen) suspending functions are not in the assembly")
        }
    }
}
