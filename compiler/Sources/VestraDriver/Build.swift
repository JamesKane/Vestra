import Foundation
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraLLVM
import VestraMIR
import VestraSema
import VestraSyntax
import VestraVIL

/// `vestrac build` and `run`: check, lower, emit one object and link it.
struct Build {
    let options: DriverOptions
    let sources = SourceManager()
    let diagnostics = DiagnosticEngine()
    /// `audit --stack`: print what stack each function takes and link nothing.
    var reportsStack = false

    /// What a checked program starts at and how it is built.
    private struct Plan {
        var typed: TypedProgram
        var files: [FileID]
        /// `nil` without an operating system: only an object is made.
        var main: SymbolID?
        var target: TargetConfig
        var panic: PanicChoice?
        /// What a panic calls a file (§9).
        var names: [FileID: String]
        var name: String
        /// Without an operating system: where it starts, and what else the
        /// linker is given (§13.2).
        var entry: String? = nil
        var objects: [String] = []
        var linkerScript: String? = nil
        var positionIndependent = false
        /// `[build] nofp`.
        var noFloat = false
        /// The `stack-factor` of the profile (§12.7).
        var stackFactor: UInt64 = 1
        /// The `optimize` of the profile (§13.2).
        var optimize: String? = nil
        /// `c-libraries`, which a hosted program is linked with (§13).
        var libraries: [String] = []
    }

    private func forSize(_ plan: Plan) -> Bool {
        options.optimization.map { $0 == "Oz" } ?? (plan.optimize == "size")
    }

    /// The LLVM middle-end pass pipeline and backend codegen optimization level.
    /// A release build is optimized for speed unless its profile says otherwise.
    private func optimization(_ plan: Plan) -> (passes: String?, codeGen: CodeGenOptLevel) {
        // LLVM 23 has no `Oz` pipeline: it is `O2` over functions marked small.
        if let level = options.optimization {
            switch level {
            case "O0": return (nil, .none)
            case "O1": return ("default<O1>", .less)
            case "O2": return ("default<O2>", .default)
            case "O3": return ("default<O3>", .aggressive)
            case "Oz": return ("default<O2>", .default)
            default: return ("default<\(level)>", .default)
            }
        }
        switch plan.optimize ?? (options.build.profile == "release" ? "speed" : "none") {
        case "speed": return ("default<O2>", .default)
        case "size": return ("default<O2>", .default)
        default: return (nil, .none)
        }
    }

    /// Runs the command and returns the exit status.
    func execute(run: Bool) -> Int32 {
        if options.listsRuntimeSymbols { return listRuntimeSymbols() }
        diagnostics.generatesCode = true
        let plan = options.package.map(packagePlan) ?? loosePlan()
        guard let plan, !diagnostics.hasErrors else { return report(1) }

        let lowering = MIRLowering(program: plan.typed, diagnostics: diagnostics)
        lowering.positionIndependent = plan.positionIndependent
        var program = lowering.lower(files: plan.files, main: plan.main)
        if diagnostics.hasErrors { return report(1) }
        lowering.checkInstances(into: diagnostics)
        if diagnostics.hasErrors { return report(1) }
        if plan.target.isUEFI {
            // What COFF has in an image (§13.2).
            let sections = program.functions.compactMap(\.section) + program.statics.compactMap(\.section)
            for name in sections where name.prefix(while: { $0 != "$" }).utf8.count > 8 {
                diagnostics.error(
                    .typeMismatch, "the section `\(name)`: a `uefi` image has names of at most 8 bytes before any `$` (§13.2)")
                return report(1)
            }
        }
        if plan.target.isUEFI {
            // On `aarch64` LLVM reads the word at a missing symbol for its
            // address.
            if plan.target.archName == "aarch64", let weak = program.statics.first(where: { $0.isWeak && $0.isExternal }) {
                diagnostics.error(.unimplemented, "`@weak` on the `@extern static` `\(weak.symbolName)` is not built for `aarch64-uefi` yet")
                return report(1)
            }
        }
        let properties = lowering.properties
        let violations = MIRVerifier(properties: properties).verify(program)
        if !violations.isEmpty {
            for one in violations { writeStderr("internal error: MIR rule \(one.rule) in \(one.function): \(one.message)\n") }
            return report(70)
        }
        let elaboration = DropElaboration(properties: properties)
        program.functions = program.functions.map { $0.blocks.isEmpty ? $0 : elaboration.elaborate($0) }
        if options.emitMIR {
            for function in program.functions {
                print(MIRPrinter.print(function, types: plan.typed.types, symbols: plan.typed.symbols))
            }
        }

        let module = LLVMModuleContext(name: plan.name, targetTriple: plan.target.triple)
        let sources = self.sources
        let generator = CodeGenerator(program: program, properties: properties, target: plan.target, module: module) { span in
            CodeGenerator.Location(
                file: plan.names[span.fileID] ?? "",
                line: sources.file(for: span.fileID).lineColumn(for: span.start).line)
        }
        let scratch = FileManager.default.temporaryDirectory.appendingPathComponent("vestrac-\(UUID().uuidString)")
        defer { try? FileManager.default.removeItem(at: scratch) }
        do {
            try FileManager.default.createDirectory(at: scratch, withIntermediateDirectories: true)
            let links = plan.main == nil && !options.emitObject
            generator.noFloat = plan.noFloat
            generator.positionIndependent = plan.positionIndependent
            if options.listsRelocations && !plan.positionIndependent {
                writeStderr("error[cli]: `--relocations` lists the records of a `pie` image\n")
                return 2
            }
            let (passes, codeGen) = optimization(plan)
            generator.optimizing = passes != nil
            generator.forSize = forSize(plan)
            try generator.generate(panicChoice: plan.panic, runtimeSymbols: links)
            if options.emitLLVM { print(module.printIR()) }
            let object = scratch.appendingPathComponent("\(plan.name).o").path
            let frames = FrameSizes()
            try module.emitObject(
                to: object, targetTriple: plan.target.triple, cpu: plan.target.cpu ?? "generic", features: generator.targetFeatures,
                optLevel: codeGen, positionIndependent: plan.positionIndependent, passes: passes, refine: passes == nil ? [] : generator.summaries.values.map(\.symbol), frames: generator.summaries.isEmpty && !reportsStack ? nil : frames,
                inspect: generator.summaries.isEmpty ? nil : generator.checkSuspending,
                assembly: options.emitAssembly ? "\(options.output ?? plan.name).s" : nil,
                bitcode: options.emitBitcode ? "\(options.output ?? plan.name).bc" : nil)
            var objects = [object]
            if reportsStack {
                return try stackReport(generator, frames, program, plan, scratch) ? report(0) : report(1)
            }
            if !generator.summaries.isEmpty {
                guard let data = try needs(of: generator, frames, program, plan, scratch) else { return report(1) }
                objects += data
            }
            if run && (plan.main == nil || !Self.canRunOnHost(plan.target)) {
                writeStderr("error[cli]: a program for another system cannot be run here\n")
                return 2
            }
            if options.emitObject {
                let output = options.output ?? "\(plan.name).o"
                try? FileManager.default.removeItem(atPath: output)
                if objects.count == 1 {
                    try FileManager.default.copyItem(atPath: object, toPath: output)
                    return report(0)
                }
                if plan.target.isUEFI {
                    writeStderr("error[cli]: this program needs more than one object, which `--emit-object` cannot join for a `uefi` target\n")
                    return 2
                }
                let linker = plan.target.triple.contains("apple")
                    ? ["ld", "-r", "-arch", plan.target.triple.hasPrefix("arm64") ? "arm64" : "x86_64"]
                    : ["ld.lld", "-r"]
                return try spawn("/usr/bin/env", linker + objects + ["-o", output]) == 0 ? report(0) : 1
            }
            guard plan.main != nil else {
                guard let entry = plan.entry else {
                    writeStderr("error[cli]: the image has no `entry`\n")
                    return 1
                }
                if plan.target.isUEFI {
                    let output = options.output ?? "\(plan.name).efi"
                    // `/Brepro`: the same program is the same bytes.
                    // The linker writes no base relocation for a 32-bit
                    // address on `aarch64`, so the objects are read for one.
                    if plan.target.archName == "aarch64" {
                        for object in objects + plan.objects {
                            do { try PEImage.checkARM64(object: object) } catch let refused as PEImage.Refused {
                                diagnostics.error(.typeMismatch, "image `\(plan.name)`: \(refused.message) (§13.2)")
                                return report(1)
                            }
                        }
                    }
                    let linked = try spawn(
                        "/usr/bin/env",
                        ["lld-link", "/subsystem:efi_application", "/entry:\(entry)", "/nodefaultlib", "/Brepro",
                         "/out:\(output)"] + objects + plan.objects)
                    if linked != 0 { return report(1) }
                    do { try PEImage.check(path: output) } catch let refused as PEImage.Refused {
                        try? FileManager.default.removeItem(atPath: output)
                        diagnostics.error(.typeMismatch, "image `\(plan.name)`: \(refused.message) (§13.2)")
                        return report(1)
                    }
                    return report(0)
                }
                // A missing entry symbol is a warning to the linker.
                let output = options.output ?? (options.listsRelocations ? scratch.appendingPathComponent(plan.name).path : plan.name)
                var arguments = ["ld.lld", "--fatal-warnings", "-e", entry, "-o", output]
                var script = plan.linkerScript
                if plan.positionIndependent {
                    // A reference that would need the loader to write to the
                    // code is an error to the linker, as it stands.
                    arguments += ["-pie", "--no-dynamic-linker", "-z", "text", "--pack-dyn-relocs=none"]
                    // The linker's own choice on `aarch64` is 64 KiB, which pads
                    // the file. A script that aligns a section further is obeyed.
                    arguments += ["-z", "max-page-size=4096"]
                    if script == nil {
                        let made = scratch.appendingPathComponent("pie.ld")
                        try PIEImage.script.write(to: made, atomically: true, encoding: .utf8)
                        script = made.path
                    }
                }
                if let script { arguments += ["-T", script] }
                let linked = try spawn("/usr/bin/env", arguments + objects + plan.objects)
                if linked != 0 { return report(1) }
                if plan.positionIndependent {
                    let image: PIEImage
                    do { image = try PIEImage(path: output) } catch let refused as PIEImage.Refused {
                        try? FileManager.default.removeItem(atPath: output)
                        diagnostics.error(.typeMismatch, "image `\(plan.name)`: \(refused.message) (§13.2)")
                        return report(1)
                    }
                    if options.listsRelocations {
                        for record in image.records {
                            print("0x\(String(record.offset, radix: 16)) 0x\(String(record.addend, radix: 16))")
                        }
                    }
                }
                return report(0)
            }
            let output = options.output ?? (run ? scratch.appendingPathComponent(plan.name).path : plan.name)
            var inputs = objects + plan.objects + plan.libraries.map { "-l\($0)" }
            let linked: Int32
            if plan.target.osName == "linux" {
                if let script = plan.linkerScript { inputs += ["-T", script] }
                if Self.isNativeLinux(plan.target) {
                    // Every symbol is bound before the program starts (§13).
                    linked = try spawn("/usr/bin/cc", ["-Wl,-z,now"] + inputs + ["-lm", "-o", output])
                } else {
                    // The system's C compiler cannot cross-link for this Linux target;
                    // `zig` brings a linker and a C library, where it is installed.
                    guard Self.isOnPath("zig") else {
                        writeStderr("error[build]: linking for Linux needs `zig`, which is not on the PATH; `--emit-object` writes the object\n")
                        return 1
                    }
                    // Every symbol is bound before the program starts (§13).
                    linked = try spawn(
                        "/usr/bin/env",
                        ["zig", "cc", "-target", "\(plan.target.archName)-linux-gnu", "-Wl,-z,now"] + inputs + ["-o", output])
                }
            } else {
                linked = try spawn("/usr/bin/cc", ["-target", plan.target.triple] + inputs + ["-o", output])
            }
            if linked != 0 { return report(1) }
            _ = report(0)
            if !run { return 0 }
            fflush(nil)
            return try exec(output, passing: options.programArguments.count)
        } catch {
            writeStderr("error[build]: \(error)\n")
            RunLog.shared.found(severity: "error", code: "build", message: "\(error)", file: nil, line: nil)
            return 1
        }
    }

    private static func canRunOnHost(_ target: TargetConfig) -> Bool {
        #if os(macOS)
        return target.osName == "macos"
        #elseif os(Linux)
        return target.osName == "linux" && target.archName == TargetConfig.host.archName
        #else
        return target.osName == TargetConfig.host.osName && target.archName == TargetConfig.host.archName
        #endif
    }

    private static func isNativeLinux(_ target: TargetConfig) -> Bool {
        #if os(Linux)
        return target.osName == "linux" && target.archName == TargetConfig.host.archName
        #else
        return false
        #endif
    }

    private static func isOnPath(_ program: String) -> Bool {
        (ProcessInfo.processInfo.environment["PATH"] ?? "").split(separator: ":").contains {
            FileManager.default.isExecutableFile(atPath: "\($0)/\(program)")
        }
    }

    /// `build --runtime-symbols`: the exact list for a target (§13).
    private func listRuntimeSymbols() -> Int32 {
        let name = options.target ?? TargetConfig.hostName
        var target = TargetConfig.known[name]
        var noFloat = false
        if let directory = options.package {
            guard let graph = PackageGraph.load(
                directory, features: options.build.features, options: options.build.options,
                sources: sources, diagnostics: diagnostics), !diagnostics.hasErrors else { return report(1) }
            target = graph.targets[name]
            noFloat = graph.root.noFloat
        }
        guard let target else {
            fail("`\(name)` is not a target that is known (§13.2)")
            return report(1)
        }
        guard let list = RuntimeSymbols.list(for: target, noFloat: noFloat) else {
            diagnostics.error(.unimplemented, "no program is built for `\(name)` yet")
            return report(1)
        }
        for symbol in list { print(symbol) }
        return 0
    }

    /// The object that defines what `objects` of the program load, if it loads
    /// any; `nil` if the program is in error.
    private func needs(
        of generator: CodeGenerator, _ frames: FrameSizes, _ program: MIRProgram, _ plan: Plan, _ scratch: URL
    ) throws -> [String]? {
        var solver = StackNeeds(
            summaries: generator.summaries, frames: frames.sizes, savedSize: generator.savedSize,
            factor: Int(clamping: plan.stackFactor))
        let found: [InstanceID: Need]
        do {
            found = try solver.solve()
        } catch StackNeeds.Failure.recursion(let chain) {
            let names = chain.map { readable(generator.summaries[$0]?.symbol ?? program.functions[$0].symbolName) }
            diagnostics.error(
                .suspendingRecursion, "suspending functions may not recurse: \(names.joined(separator: " → ")) (§12.7)",
                at: generator.summaries[chain[0]]?.span)
            return nil
        } catch StackNeeds.Failure.noFrame(let name) {
            writeStderr("internal error: no frame size was reported for `\(name)`\n")
            return nil
        }
        guard checkBudgets(program, generator, solver, found) else { return nil }
        if generator.needRequests.isEmpty { return [] }
        let module = LLVMModuleContext(name: "\(plan.name).needs", targetTriple: plan.target.triple)
        var needs: [(NeedSymbol, Int)] = []
        for symbol in generator.needRequests.sorted(by: { ($0.instance, $0.term) < ($1.instance, $1.term) }) {
            guard let need = found[symbol.instance] else {
                writeStderr("internal error: no stack need for instance \(symbol.instance)\n")
                return nil
            }
            needs.append((symbol, need[symbol.term]))
        }
        module.defineNeeds(needs)
        let object = scratch.appendingPathComponent("\(plan.name).needs.o").path
        try module.emitObject(to: object, targetTriple: plan.target.triple, cpu: plan.target.cpu ?? "generic", features: generator.targetFeatures)
        return [object]
    }

    /// Writes what `audit --stack` lists (§9.1); false if the program is in error.
    private func stackReport(
        _ generator: CodeGenerator, _ frames: FrameSizes, _ program: MIRProgram, _ plan: Plan, _ scratch: URL
    ) throws -> Bool {
        var needs: [InstanceID: Need] = [:]
        var solver = StackNeeds(
            summaries: generator.summaries, frames: frames.sizes, savedSize: generator.savedSize,
            factor: Int(clamping: plan.stackFactor))
        if !generator.summaries.isEmpty {
            // Which also reports recursion and what is over its budget.
            guard try self.needs(of: generator, frames, program, plan, scratch) != nil else { return false }
            needs = try solver.solve()
        }
        print("== stack ==")
        print("(Depths leave out failed checks and the helpers the compiler calls.)")
        // `nil` where it is not known: a call through a value, a foreign
        // function or recursion.
        var depths: [InstanceID: Int?] = [:]
        var entered: Set<InstanceID> = []
        func depth(_ id: InstanceID) -> Int? {
            if let found = depths[id] { return found }
            let function = program.functions[id]
            guard !function.blocks.isEmpty, entered.insert(id).inserted else { return nil }
            defer { entered.remove(id) }
            var deepest = 0
            var known = true
            for block in function.blocks {
                for (statement, _) in block.statements {
                    var callee: InstanceID? = nil
                    switch statement {
                    case .call(let call, _):
                        let operation = program.functions[call.callee].fiber
                        if call.code != nil || operation == .resume { known = false }
                        else if operation == nil { callee = call.callee }
                    case .drop(let place):
                        callee = generator.glue(place, in: function)
                    default:
                        break
                    }
                    if let callee {
                        if let below = depth(callee) { deepest = max(deepest, below) } else { known = false }
                    }
                }
            }
            // A function that was inlined away has no frame of its own.
            let made = known ? deepest + (frames.sizes[generator.symbol(of: id)] ?? 0) : nil
            depths[id] = .some(made)
            return made
        }
        for id in program.functions.indices where !program.functions[id].blocks.isEmpty {
            let symbol = generator.symbol(of: id)
            guard let frame = frames.sizes[symbol] else { continue }
            if let need = needs[id] {
                var line = "\(readable(symbol)): frame \(frame)"
                if let counted = generator.summaries[id]?.floor, counted > frame { line += ", counted \(counted) (§12.7)" }
                line += ", needs \(need.own)"
                for (source, value) in need.sources.sorted(by: { $0.key < $1.key }) {
                    line += ", or \(value) plus the need of suspending value \(source + 1)"
                }
                print(line)
                print("    " + chain([.function(id)] + need.chain, program, generator, solver))
            } else {
                print("\(readable(symbol)): frame \(frame), depth \(depth(id).map { String($0) } ?? "unknown")")
            }
        }
        return true
    }

    /// Whether every need fits the budget declared for it; each that does not is
    /// an error that shows the chain responsible (§12.7).
    private func checkBudgets(
        _ program: MIRProgram, _ generator: CodeGenerator, _ solver: StackNeeds, _ found: [InstanceID: Need]
    ) -> Bool {
        var reported: Set<SourceSpan> = []
        var instances: Set<InstanceID> = []
        for check in program.budgets.sorted(by: { ($0.instance, $0.bytes) < ($1.instance, $1.bytes) }) {
            guard let need = found[check.instance] else { continue }
            let budget = solver.scaled(check.bytes)
            // Each constant of it; what its callers pass in is theirs.
            var worst = (bytes: need.own, chain: need.chain)
            for (source, value) in need.sources.sorted(by: { $0.key < $1.key }) where value > worst.bytes {
                worst = (value, need.sourceChains[source] ?? [])
            }
            guard worst.bytes > budget, instances.insert(check.instance).inserted,
                  reported.insert(check.span).inserted else { continue }
            diagnostics.error(
                .stackBudget,
                "a function needs \(worst.bytes) bytes of stack where its budget is \(budget): "
                    + chain([.function(check.instance)] + worst.chain, program, generator, solver) + " (§12.7)",
                at: check.span)
        }
        return reported.isEmpty
    }

    /// The functions of a chain with their frames, and the largest locals of
    /// the one with the largest frame.
    private func chain(
        _ steps: [NeedStep], _ program: MIRProgram, _ generator: CodeGenerator, _ solver: StackNeeds
    ) -> String {
        var written: [String] = []
        var largest: (frame: Int, instance: InstanceID)? = nil
        for step in steps {
            switch step {
            case .budget(let bytes):
                written.append("a budget of \(bytes)")
            case .function(let id):
                let frame = (try? solver.frame(id)) ?? 0
                written.append("`\(readable(generator.summaries[id]?.symbol ?? program.functions[id].symbolName))` (frame \(frame))")
                if frame > largest?.frame ?? -1 { largest = (frame, id) }
            }
        }
        var out = written.joined(separator: " → ")
        if let largest {
            let locals = largestLocals(largest.instance, program, generator)
            if !locals.isEmpty { out += "; its largest locals are \(locals)" }
        }
        return out
    }

    /// A symbol as a diagnostic shows it.
    private func readable(_ symbol: String) -> String {
        symbol.hasPrefix("_V") ? String(symbol.dropFirst(2)) : symbol
    }

    /// The largest of what a suspending function counts, with their sizes.
    private func largestLocals(_ id: InstanceID, _ program: MIRProgram, _ generator: CodeGenerator) -> String {
        var found: [(name: String, size: Int)] = []
        for local in generator.summaries[id]?.counted ?? [] {
            let info = program.functions[id].locals[local]
            let size = generator.size(info.type.type)
            guard size > 2 * 8 else { continue }
            var name = "a temporary"
            if case .binding(let written) = info.kind, !written.isEmpty { name = "`\(written)`" }
            found.append((name, size))
        }
        return found.sorted { ($1.size, $0.name) < ($0.size, $1.name) }.prefix(3)
            .map { "\($0.name) (\($0.size) bytes)" }.joined(separator: ", ")
    }

    /// The program's own status, or 128 plus the signal that ended it.
    private func spawn(_ path: String, _ arguments: [String]) throws -> Int32 {
        let process = Process()
        process.executableURL = URL(fileURLWithPath: path)
        process.arguments = arguments
        try process.run()
        process.waitUntilExit()
        return process.terminationReason == .uncaughtSignal ? 128 + process.terminationStatus : process.terminationStatus
    }

    /// Runs the program that was built with the last `count` arguments of this
    /// one, byte for byte: `Process` rewrites accented characters, and a Swift
    /// `String` repairs what is not UTF-8.
    private func exec(_ path: String, passing count: Int) throws -> Int32 {
        var arguments: [UnsafeMutablePointer<CChar>?] = [strdup(path)]
        let all = Int(CommandLine.argc)
        for i in (all - count)..<all { arguments.append(strdup(CommandLine.unsafeArgv[i]!)) }
        arguments.append(nil)
        defer { for one in arguments { free(one) } }
        var child: pid_t = 0
        let failed = posix_spawn(&child, path, nil, nil, arguments, environ)
        if failed != 0 { throw POSIXError(POSIXErrorCode(rawValue: failed) ?? .EIO) }
        var status: Int32 = 0
        while waitpid(child, &status, 0) < 0 {
            if errno != EINTR { throw POSIXError(POSIXErrorCode(rawValue: errno) ?? .EIO) }
        }
        // The program's own status, or 128 plus the signal that ended it.
        let signal = status & 0x7f
        return signal == 0 ? (status >> 8) & 0xff : 128 + signal
    }

    private func report(_ status: Int32) -> Int32 {
        if !diagnostics.diagnostics.isEmpty { writeStderr(diagnostics.renderAll(using: sources) + "\n") }
        return status
    }

    private func fail(_ message: String) {
        diagnostics.error(.typeMismatch, message)
    }

    /// One file without a manifest, a program for the host (§13.2).
    private func loosePlan() -> Plan? {
        guard options.inputFiles.count == 1 else {
            fail("a build without a manifest takes one file (§13.2)")
            return nil
        }
        var libASTs = Driver.loadAndParse(paths: options.libFiles, sources: sources, diagnostics: diagnostics)
        let inputASTs = Driver.loadAndParse(paths: options.inputFiles, sources: sources, diagnostics: diagnostics)
        libASTs += Driver.toolchainImports(of: libASTs + inputASTs, sources: sources, diagnostics: diagnostics)
        if diagnostics.hasErrors { return nil }
        let target = TargetConfig.host
        let typed = checkProgram(
            libFiles: libASTs, sourceFiles: inputASTs, diagnostics: diagnostics, target: target, build: options.build)
        if diagnostics.hasErrors { return nil }
        _ = ComptimeEvaluator(program: typed, diagnostics: diagnostics).runAll()
        if diagnostics.hasErrors { return nil }
        let functions = VILBuilder(program: typed, diagnostics: diagnostics).buildAll()
        VILVerifier(program: typed, diagnostics: diagnostics).verifyAll(functions)
        Attributes.reportUnknown(in: libASTs + inputASTs, to: diagnostics)
        diagnostics.flushDeferred()
        if diagnostics.hasErrors { return nil }

        let input = inputASTs[0].fileID
        let found = typed.declSymbols[input]?.values.filter {
            if case .func(let f) = typed.symbols[$0] { return f.name == "main" && f.ownerType == nil }
            return false
        } ?? []
        guard found.count == 1, case .func(let f) = typed.symbols[found[0]] else {
            fail("a program without a manifest starts at its only `main` (§13.2)")
            return nil
        }
        let int32 = typed.types.intern(.primitive(.int32))
        if !f.params.isEmpty || !f.capabilities.isEmpty || f.throwsType != nil || !f.genericParams.isEmpty
            || !(f.returnType == typed.types.unitType || f.returnType == int32) {
            fail("`main` has no parameters, no row and no `throws`, and returns `Unit` or `Int32` (§13.2)")
        }
        let handles = typed.symbols.symbols.contains {
            if case .func(let f) = $0 { return f.attributes.contains { $0.name == "panic_handler" } }
            return false
        }
        if handles && options.panic != nil {
            fail("a program has one `@panic_handler`, its own or the one `--panic` chooses (§9)")
        }
        let asts = libASTs + inputASTs
        let names = Dictionary(uniqueKeysWithValues: asts.map {
            ($0.fileID, (sources.file(for: $0.fileID).path as NSString).lastPathComponent)
        })
        return Plan(
            typed: typed, files: asts.map(\.fileID), main: found[0], target: target,
            panic: handles ? nil : PanicChoice(rawValue: options.panic ?? "abort"),
            names: names, name: (names[input]! as NSString).deletingPathExtension)
    }

    /// The first program that the manifest lists for the target.
    private func packagePlan(_ directory: String) -> Plan? {
        guard let graph = PackageGraph.load(
            directory, features: options.build.features, options: options.build.options,
            sources: sources, diagnostics: diagnostics), !diagnostics.hasErrors else { return nil }
        var asts: [SourceFileAST] = []
        var packageOfFile: [FileID: String] = [:]
        var libraries: Set<FileID> = []
        var names: [FileID: String] = [:]
        for file in graph.files {
            for ast in Driver.loadAndParse(paths: [file.path], sources: sources, diagnostics: diagnostics) {
                if let declared = ast.moduleName?.joined, declared != file.module {
                    diagnostics.error(.closedModule, "`[modules]` lists this file under `\(file.module)`, not `\(declared)` (§13.2)", at: ast.moduleName?.span)
                }
                packageOfFile[ast.fileID] = file.package
                if file.package != graph.root.config.name { libraries.insert(ast.fileID) }
                asts.append(ast)
                let root = graph.packages[file.package]!.config.root + "/"
                let path = URL(fileURLWithPath: file.path).resolvingSymlinksInPath().standardizedFileURL.path
                names[ast.fileID] = file.package + "/" + (path.hasPrefix(root) ? String(path.dropFirst(root.count)) : path)
            }
        }
        if diagnostics.hasErrors { return nil }
        let name = options.target ?? TargetConfig.hostName
        guard let target = graph.targets[name] else {
            fail("`\(name)` is not a target that is known (§13.2)")
            return nil
        }
        let hosted = ["aarch64", "x86_64"].contains(target.archName)
        guard target.osName == "macos" || target.osName == "freestanding" || target.isUEFI || target.osName == "linux" && hosted else {
            fail("programs are built for macOS, for `aarch64` and `x86_64` Linux, and without a system")
            return nil
        }
        let check = ManifestCheck(
            graph: graph, asts: asts, libraries: libraries, packageOfFile: packageOfFile, profile: options.build.profile)
        check.checkNames(into: diagnostics)
        let typed = check.run(target: name, into: diagnostics)
        Attributes.reportUnknown(in: asts, to: diagnostics)
        diagnostics.flushDeferred()
        guard let typed, !diagnostics.hasErrors else { return nil }
        guard let image = graph.root.images.first(where: { $0.kind == "program" && ($0.targets?.contains(name) ?? true) }) else {
            fail("the package lists no program for `\(name)`")
            return nil
        }
        var main: SymbolID? = nil
        if let written = image.main {
            let parts = written.split(separator: ".").map(String.init)
            guard let module = typed.symbols.findModule(fullName: parts.dropLast().joined(separator: ".")),
                  let found = typed.symbols[module].members[parts.last!] else {
                fail("there is no function `\(written)` (§13.2)")
                return nil
            }
            main = found
        }
        return Plan(
            typed: typed, files: asts.map(\.fileID), main: main, target: target,
            panic: image.panic.flatMap(PanicChoice.init(rawValue:)), names: names, name: image.name,
            entry: image.entry, objects: image.objects.map { graph.root.config.root + "/" + $0 },
            linkerScript: image.linkerScript.map { graph.root.config.root + "/" + $0 },
            positionIndependent: image.pie, noFloat: graph.root.noFloat,
            stackFactor: graph.root.stackFactors[options.build.profile] ?? 1,
            optimize: graph.root.optimize[options.build.profile], libraries: image.cLibraries)
    }
}
