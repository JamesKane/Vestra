import CLLVM
import Foundation
import VestraCore
import VestraMIR

public enum LLVMBackendError: Error, CustomStringConvertible {
    case verificationFailed(String)
    case targetLookupFailed(String)
    case targetMachineCreationFailed(String)
    case unknownProcessor(String, String)
    case emissionFailed(String)
    /// What LLVM refused, such as an instruction of an `asm` template.
    case rejected([String])

    public var description: String {
        switch self {
        case .verificationFailed(let msg): return "LLVM verification failed: \(msg)"
        case .targetLookupFailed(let msg): return "LLVM target lookup failed: \(msg)"
        case .targetMachineCreationFailed(let msg): return "LLVM target machine creation failed: \(msg)"
        case .unknownProcessor(let cpu, let triple): return "`cpu = \"\(cpu)\"` is not a processor that LLVM knows for \(triple) (§13.2)"
        case .emissionFailed(let msg): return "LLVM emission failed: \(msg)"
        case .rejected(let errors): return errors.joined(separator: "\n")
        }
    }
}

/// Thread-safe one-time LLVM target registration.
public enum LLVMTargets {
    private static let initialized: Void = {
        LLVMInitializeAllTargetInfos()
        LLVMInitializeAllTargets()
        LLVMInitializeAllTargetMCs()
        LLVMInitializeAllAsmParsers()
        LLVMInitializeAllAsmPrinters()
    }()

    public static func initializeAll() {
        _ = initialized
    }

    public static var defaultTriple: String {
        let raw = LLVMGetDefaultTargetTriple()
        defer { LLVMDisposeMessage(raw) }
        return raw.map { String(cString: $0) } ?? TargetConfig.macOSArm64.triple
    }
}

/// Optimization level for LLVM's machine code generation (`LLVMCreateTargetMachine`).
public enum CodeGenOptLevel: Sendable {
    case none
    case less
    case `default`
    case aggressive

    var llvmLevel: LLVMCodeGenOptLevel {
        switch self {
        case .none: return LLVMCodeGenLevelNone
        case .less: return LLVMCodeGenLevelLess
        case .default: return LLVMCodeGenLevelDefault
        case .aggressive: return LLVMCodeGenLevelAggressive
        }
    }
}

/// Thin RAII wrapper over `LLVMContextRef`, `LLVMModuleRef`, and `LLVMBuilderRef`.
public final class LLVMModuleContext {
    public let context: LLVMContextRef
    public let module: LLVMModuleRef
    public let builder: LLVMBuilderRef

    public init(name: String, targetTriple: String? = nil) {
        LLVMTargets.initializeAll()
        self.context = LLVMContextCreate()
        self.module = LLVMModuleCreateWithNameInContext(name, self.context)
        self.builder = LLVMCreateBuilderInContext(self.context)
        let triple = targetTriple ?? LLVMTargets.defaultTriple
        LLVMSetTarget(self.module, triple)
    }

    deinit {
        LLVMDisposeBuilder(builder)
        LLVMDisposeModule(module)
        LLVMContextDispose(context)
    }

    /// Verifies module IR integrity using `LLVMVerifyModule`.
    public func verify() throws {
        var errorMsg: UnsafeMutablePointer<CChar>? = nil
        let failed = LLVMVerifyModule(module, LLVMReturnStatusAction, &errorMsg)
        if failed != 0 {
            let message = errorMsg.map { String(cString: $0) } ?? "unknown LLVM verification error"
            if let errorMsg { LLVMDisposeMessage(errorMsg) }
            throw LLVMBackendError.verificationFailed(message)
        }
        if let errorMsg { LLVMDisposeMessage(errorMsg) }
    }

    /// Returns textual LLVM IR (`.ll`) for debugging and snapshot testing.
    public func printIR() -> String {
        let raw = LLVMPrintModuleToString(module)
        defer { LLVMDisposeMessage(raw) }
        return raw.map { String(cString: $0) } ?? ""
    }

    /// Defines each need as a constant, for the object that loads it.
    public func defineNeeds(_ needs: [(NeedSymbol, Int)]) {
        let word = LLVMInt64TypeInContext(context)
        for (symbol, value) in needs {
            let global = LLVMAddGlobal(module, word, symbol.name)!
            LLVMSetInitializer(global, LLVMConstInt(word, UInt64(bitPattern: Int64(value)), 0))
            LLVMSetGlobalConstant(global, 1)
            LLVMSetVisibility(global, LLVMHiddenVisibility)
            LLVMSetAlignment(global, 8)
        }
    }

    /// A copy or fill that a pass wrote again is one that may be made a call of
    /// `memcpy` or `memset`. It is put back to the intrinsic that may not: what
    /// a suspending function writes of them has a constant length, and so has
    /// each part of one.
    private func keepCopiesInline(_ function: LLVMValueRef) {
        var block = LLVMGetFirstBasicBlock(function)
        while let one = block {
            var next = LLVMGetFirstInstruction(one)
            while let instruction = next {
                next = LLVMGetNextInstruction(instruction)
                guard LLVMIsAMemCpyInst(instruction) != nil || LLVMIsAMemSetInst(instruction) != nil,
                      LLVMIsAConstantInt(LLVMGetOperand(instruction, 2)) != nil else { continue }
                let callee = LLVMGetCalledValue(instruction)!
                var length = 0
                let text = LLVMGetValueName2(callee, &length)!
                let called = String(cString: text)
                guard !called.contains(".inline.") else { continue }
                let copies = LLVMIsAMemCpyInst(instruction) != nil
                let name = copies ? "llvm.memcpy.inline" : "llvm.memset.inline"
                let id = LLVMLookupIntrinsicID(name, name.utf8.count)
                let types: [LLVMTypeRef?] = copies
                    ? [LLVMTypeOf(LLVMGetOperand(instruction, 0)), LLVMTypeOf(LLVMGetOperand(instruction, 1)),
                       LLVMTypeOf(LLVMGetOperand(instruction, 2))]
                    : [LLVMTypeOf(LLVMGetOperand(instruction, 0)), LLVMTypeOf(LLVMGetOperand(instruction, 2))]
                var chosen = types
                let declaration = LLVMGetIntrinsicDeclaration(module, id, &chosen, chosen.count)!
                // The callee is the last operand, and the two have one signature.
                LLVMSetOperand(instruction, UInt32(LLVMGetNumOperands(instruction) - 1), declaration)
            }
            block = LLVMGetNextBasicBlock(one)
        }
    }

    /// What `body` gives, and what LLVM writes to standard error meanwhile, which
    /// is the only way it says some things. Unheard, it goes where it would.
    private func hearingStandardError<T>(_ listening: Bool, _ body: () -> T) -> (T, String) {
        guard listening, let file = tmpfile() else { return (body(), "") }
        defer { fclose(file) }
        let saved = dup(2)
        guard saved >= 0 else { return (body(), "") }
        dup2(fileno(file), 2)
        let result = body()
        dup2(saved, 2)
        close(saved)
        rewind(file)
        var bytes = [UInt8](repeating: 0, count: 4096)
        let count = fread(&bytes, 1, bytes.count, file)
        return (result, String(decoding: bytes[..<count], as: UTF8.self))
    }

    /// Emits a native object file (`.o`) for the given target triple.
    public func emitObject(
        to outputPath: String,
        targetTriple: String? = nil,
        cpu: String = "generic",
        features: String = "",
        optLevel: CodeGenOptLevel = .default,
        positionIndependent: Bool = false,
        passes: String? = nil,
        refine: [String] = [],
        frames: FrameSizes? = nil,
        inspect: ((String) throws -> Void)? = nil,
        assembly: String? = nil,
        bitcode: String? = nil
    ) throws {
        let heard = frames ?? FrameSizes()
        heard.listen(to: context, measuring: frames != nil)
        defer {
            LLVMContextSetDiagnosticHandler(context, nil, nil)
            withExtendedLifetime(heard) {}
        }
        func refused() throws {
            if !heard.errors.isEmpty { throw LLVMBackendError.rejected(heard.errors) }
        }
        LLVMTargets.initializeAll()
        let triple = targetTriple ?? LLVMTargets.defaultTriple
        LLVMSetTarget(module, triple)

        var target: LLVMTargetRef? = nil
        var errorMsg: UnsafeMutablePointer<CChar>? = nil
        if LLVMGetTargetFromTriple(triple, &target, &errorMsg) != 0 {
            let msg = errorMsg.map { String(cString: $0) } ?? "unknown target error for \(triple)"
            if let errorMsg { LLVMDisposeMessage(errorMsg) }
            throw LLVMBackendError.targetLookupFailed(msg)
        }
        guard let target else {
            throw LLVMBackendError.targetLookupFailed("null target for \(triple)")
        }

        let (made, said) = hearingStandardError(cpu != "generic") {
            LLVMCreateTargetMachine(
                target,
                triple,
                cpu,
                features,
                optLevel.llvmLevel,
                // Without a system the image is linked where it runs; a `riscv64`
                // one may be above the low 2 GiB.
                triple.contains("-none-") && !positionIndependent ? LLVMRelocStatic : LLVMRelocPIC,
                triple.hasPrefix("riscv64-unknown-none") ? LLVMCodeModelMedium : LLVMCodeModelDefault
            )
        }
        guard let machine = made else { throw LLVMBackendError.targetMachineCreationFailed(triple) }
        defer { LLVMDisposeTargetMachine(machine) }
        // LLVM only warns of a `cpu` it does not know, and goes on without it.
        if said.contains("is not a recognized processor") { throw LLVMBackendError.unknownProcessor(cpu, triple) }

        let dataLayout = LLVMCreateTargetDataLayout(machine)
        defer { LLVMDisposeTargetData(dataLayout) }
        LLVMSetModuleDataLayout(module, dataLayout)

        if let passes {
            let options = LLVMCreatePassBuilderOptions()
            defer { LLVMDisposePassBuilderOptions(options) }
            if let error = LLVMRunPasses(module, passes, machine, options) {
                let message = LLVMGetErrorMessage(error)!
                defer { LLVMDisposeErrorMessage(message) }
                throw LLVMBackendError.emissionFailed(String(cString: message))
            }
            // The pipeline has left the suspending functions as they were
            // written, `optnone`. They now have passes of their own, each
            // within one function: none inlines, adds a call or looks into
            // another (docs/10-fibers.md §13).
            let optnone = LLVMGetEnumAttributeKindForName("optnone", 7)
            for name in refine {
                guard let function = LLVMGetNamedFunction(module, name) else {
                    throw LLVMBackendError.emissionFailed("internal error: `\(name)` is gone")
                }
                LLVMRemoveEnumAttributeAtIndex(function, LLVMAttributeIndex(bitPattern: -1), optnone)
                let few = "sroa,early-cse,instcombine<no-verify-fixpoint>,simplifycfg,gvn,dse,adce"
                if let error = LLVMRunPassesOnFunction(function, few, machine, options) {
                    let message = LLVMGetErrorMessage(error)!
                    defer { LLVMDisposeErrorMessage(message) }
                    throw LLVMBackendError.emissionFailed(String(cString: message))
                }
                keepCopiesInline(function)
            }
            try verify()
        }

        // The module as the code generator takes it, and its assembly, made from
        // a copy since generating code changes a module.
        if let bitcode, LLVMWriteBitcodeToFile(module, bitcode) != 0 {
            throw LLVMBackendError.emissionFailed("failed to write \(bitcode)")
        }
        if let assembly {
            let copy = LLVMCloneModule(module)
            defer { LLVMDisposeModule(copy) }
            var failure: UnsafeMutablePointer<CChar>? = nil
            let failed = assembly.withCString {
                LLVMTargetMachineEmitToFile(machine, copy, UnsafeMutablePointer(mutating: $0), LLVMAssemblyFile, &failure)
            }
            let message = failure.map { String(cString: $0) } ?? "failed to emit \(assembly)"
            if let failure { LLVMDisposeMessage(failure) }
            if !heard.errors.isEmpty { unlink(assembly) }
            try refused()
            if failed != 0 { throw LLVMBackendError.emissionFailed(message) }
        }

        if let inspect {
            let copy = LLVMCloneModule(module)
            defer { LLVMDisposeModule(copy) }
            var failure: UnsafeMutablePointer<CChar>? = nil
            var buffer: LLVMMemoryBufferRef? = nil
            if LLVMTargetMachineEmitToMemoryBuffer(machine, copy, LLVMAssemblyFile, &failure, &buffer) != 0 {
                let message = failure.map { String(cString: $0) } ?? "failed to emit assembly"
                if let failure { LLVMDisposeMessage(failure) }
                throw LLVMBackendError.emissionFailed(message)
            }
            defer { LLVMDisposeMemoryBuffer(buffer) }
            try refused()
            let bytes = UnsafeRawBufferPointer(start: LLVMGetBufferStart(buffer), count: LLVMGetBufferSize(buffer))
            try inspect(String(decoding: bytes, as: UTF8.self))
        }

        var emitError: UnsafeMutablePointer<CChar>? = nil
        let status = outputPath.withCString { cPath in
            LLVMTargetMachineEmitToFile(
                machine,
                module,
                UnsafeMutablePointer(mutating: cPath),
                LLVMObjectFile,
                &emitError
            )
        }
        if status != 0 {
            let msg = emitError.map { String(cString: $0) } ?? "failed to emit \(outputPath)"
            if let emitError { LLVMDisposeMessage(emitError) }
            throw LLVMBackendError.emissionFailed(msg)
        }
        if let emitError { LLVMDisposeMessage(emitError) }
        try refused()
        // On `x86_64` a call pushes where to go back to, which the report of
        // a frame leaves out and is part of the stack it takes.
        if triple.hasPrefix("x86_64") { frames?.addToEach(8) }
    }

    /// Helper for Phase 0 smoke testing: constructs `define i32 @main() { entry: ret i32 0 }`.
    public func buildTrivialMain(returnCode: Int32 = 0) {
        let i32 = LLVMInt32TypeInContext(context)
        let fnType = LLVMFunctionType(i32, nil, 0, 0)
        let fn = LLVMAddFunction(module, "main", fnType)
        let entry = LLVMAppendBasicBlockInContext(context, fn, "entry")
        LLVMPositionBuilderAtEnd(builder, entry)
        let retVal = LLVMConstInt(i32, UInt64(bitPattern: Int64(returnCode)), 1)
        LLVMBuildRet(builder, retVal)
    }
}
