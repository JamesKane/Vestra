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
    /// The stack of each image that was built, for that and for its record.
    private let stacks = StackTable()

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
        /// A `c-library` (§13): what it is linked as, and the files of the
        /// package built, whose `public` C functions it exports.
        var isLibrary = false
        var ownFiles: Set<FileID> = []
        /// Whether the same build makes a `c-library`, which the program may
        /// name.
        var besideLibraries = false
        /// Where the image is written, if it is not by its name here.
        var output: String? = nil
        /// What it shares with other images, if it is one of several (§13.1).
        var shared: Shared? = nil
    }

    private struct Shared {
        var exports = MIRLowering.Exports()
        /// The image of a system, or a library, or what a system loads (§13.3).
        var isSystem = false
        var isLibrary = false
        var isLoaded = false
        /// Opened while the program runs (§13.4).
        var isLoadable = false
        /// Built since another image uses it, and not for itself.
        var isUsed = false
        var libraries: [(name: String, folder: String?)] = []
        /// The interface files to write: for each package, its file.
        var interfaces: [PackageInterface] = []
        var targetName = ""
        var argumentsElsewhere = false
        /// The symbols of other images that do not carry the name of a package.
        var elsewhere: [String: String] = [:]
        var record = ImageRecord()
        /// It has the package `image`.
        var keepsProgram = false
        /// The names whose `@weak` definition here gave way to one of `objects`.
        var fromObjects: Set<String> = []
    }

    /// What a dynamic library is called on a system (§13).
    private func libraryName(_ plan: Plan) -> String {
        // No program is linked with a `loadable` one.
        "\(plan.shared?.isLoadable == true ? "" : "lib")\(plan.name).\(plan.target.osName == "macos" ? "dylib" : "so")"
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
        let plans = options.package.map(packagePlan) ?? loosePlan().map { [$0] }
        guard let plans, !diagnostics.hasErrors else { return report(1) }
        if run {
            guard let program = plans.first(where: { !$0.isLibrary && $0.shared?.isLibrary != true && $0.shared?.isLoadable != true }) else {
                writeStderr("error[cli]: there is no program to run\n")
                return 2
            }
            // The libraries are loaded from beside it.
            let folder = FileManager.default.temporaryDirectory.appendingPathComponent("vestrac-run-\(UUID().uuidString)")
            defer { try? FileManager.default.removeItem(at: folder) }
            var needed: [String] = program.shared?.libraries.filter { $0.folder == nil }.map(\.name) ?? []
            var libraries: [Plan] = []
            while let name = needed.popLast() {
                guard !libraries.contains(where: { $0.name == name }), let found = plans.first(where: { $0.name == name && $0.shared?.isLibrary == true }) else { continue }
                libraries.append(found)
                needed += found.shared!.libraries.filter { $0.folder == nil }.map(\.name)
            }
            if libraries.isEmpty { return build(program, run: true) }
            do { try FileManager.default.createDirectory(at: folder, withIntermediateDirectories: true) } catch {
                writeStderr("error[build]: \(error)\n")
                return 1
            }
            for var plan in plans where libraries.contains(where: { $0.name == plan.name }) && plan.shared?.isLibrary == true {
                plan.output = folder.appendingPathComponent(libraryName(plan)).path
                let status = build(plan, run: false)
                if status != 0 { return status }
            }
            var placed = program
            placed.output = folder.appendingPathComponent(program.name).path
            return build(placed, run: true)
        }
        if plans.count(where: { $0.shared?.isUsed != true }) > 1 && (options.output != nil || options.emitObject) {
            writeStderr("error[cli]: this package builds more than one image, and `-o` or `--emit-object` names one file\n")
            return 2
        }
        // The libraries first, since the program may name one of them.
        // Images that share packages are in the order they need each other.
        let listed = options.listsRelocations ? plans.count { $0.shared?.isUsed != true } : 0
        // A list without `-o` leaves no file, nor one of a library it was linked with.
        let listing = FileManager.default.temporaryDirectory.appendingPathComponent("vestrac-list-\(UUID().uuidString)")
        defer { try? FileManager.default.removeItem(at: listing) }
        for var plan in plans.filter(\.isLibrary) + plans.filter({ !$0.isLibrary }) {
            if listed > 0, options.output == nil, let shared = plan.shared, shared.isLibrary || shared.isLoaded {
                try? FileManager.default.createDirectory(at: listing, withIntermediateDirectories: true)
                plan.output = listing.appendingPathComponent(shared.isLibrary || shared.isLoadable ? libraryName(plan) : plan.name).path
            }
            if listed > 1 && plan.shared?.isUsed != true { print("== \(plan.name) ==") }
            let status = build(plan, run: false)
            if status != 0 { return status }
        }
        if reportsStack { print(stacks.text(), terminator: "") }
        return 0
    }

    /// What the start of a program rests on (§13.1), and what a system's loader
    /// would run by its name before that.
    private func isReserved(_ name: String, _ shared: Shared, _ target: TargetConfig, isShown: Bool, isWritten: Bool) -> Bool {
        // Every other symbol says by its name whose it is.
        if isWritten && name.hasPrefix("_V") { return true }
        // The system's image is started in its own way, and only what it shows counts.
        if shared.isSystem { return isShown && ["vestra_start", "vestra_start_error"].contains(name) }
        if ["vestra_start", "vestra_start_error"].contains(name) { return true }
        if name == "__vestra_panic" { return shared.isLibrary || shared.isLoaded || shared.isLoadable }
        if ["_init", "_fini"].contains(name) { return target.osName != "macos" }
        // What the compiler's own code calls in the C library, and has to find there.
        return !shared.isLoaded && (isShown || !shared.isLibrary && !shared.isLoadable)
            && (["dprintf", "fflush", "abort"] + (RuntimeSymbols.list(for: target, noFloat: false) ?? [])).contains(name)
    }

    /// A name has one definition, except that a `@weak` one gives way to one
    /// that is not (§12.3). The code generator would rename one of two, and what
    /// is meant by the name could not be known.
    private func oneDefinitionOfEachName(_ program: inout MIRProgram, shared: Shared?, _ target: TargetConfig, written: Set<String>) {
        let elsewhere = shared?.elsewhere ?? [:]
        var functions: [String: [Int]] = [:]
        for (index, function) in program.functions.enumerated()
        where function.isExported && !function.blocks.isEmpty && !function.isShape {
            functions[function.symbolName, default: []].append(index)
        }
        var statics: [String: [Int]] = [:]
        for (index, one) in program.statics.enumerated() where one.isExported && !one.isExternal {
            statics[one.symbolName, default: []].append(index)
        }
        func shape(_ f: MIRFunction) -> [String] {
            ["\(f.convention)", "\(String(describing: f.foreign))", "\(f.result.rawValue)", "\(f.returnsNever)", "\(f.isVariadic)"]
                + f.parameters.map { "\(f.locals[$0.local].type.type.rawValue) \($0.byPointer)" }
        }
        func refuse(_ name: String, _ what: String, at span: SourceSpan?) {
            diagnostics.error(.duplicateMember, "`\(name)` \(what) (§12.3)", at: span)
        }
        // None is ever used in place of another image's (§13.1).
        for (name, home) in elsewhere.sorted(by: { $0.key < $1.key }) {
            if functions[name] == nil && statics[name] == nil { continue }
            refuse(name, "is defined here, and in the package `\(home)` of another image", at: functions[name].map { program.functions[$0[0]].span })
        }
        if let shared {
            for name in Set(functions.keys).union(statics.keys).sorted() 
            where isReserved(
                name, shared, target,
                isShown: functions[name, default: []].contains { program.functions[$0].isInterfaceExport } || statics[name, default: []].contains { program.statics[$0].isInterfaceExport },
                isWritten: written.contains(name)) {
                refuse(name, "is a name that the compiler or the system's loader uses in an image that is one of several", at: functions[name].map { program.functions[$0[0]].span })
            }
        }
        // The program's entry is a `main` of the compiler's own, unless the
        // program's is itself called that.
        if let main = program.main, let index = functions["main"]?.first(where: { $0 != Int(main) }) {
            refuse("main", "is the name of the entry that the compiler makes for `main`", at: program.functions[index].span)
        }
        for (name, found) in functions.sorted(by: { $0.value[0] < $1.value[0] }) {
            if statics[name] != nil {
                refuse(name, "is defined both as a function and as a `static`", at: program.functions[found[0]].span)
            } else if found.count > 1 {
                let strong = found.filter { !program.functions[$0].isWeak }
                guard strong.count == 1 else {
                    refuse(name, "is defined twice: one of the two has to be `@weak`", at: program.functions[found.last!].span)
                    continue
                }
                // What is meant for one type cannot be read or called as another.
                let wanted = shape(program.functions[strong[0]])
                if found.contains(where: { shape(program.functions[$0]) != wanted }) {
                    refuse(name, "has a `@weak` definition and one of another signature", at: program.functions[found.last!].span)
                    continue
                }
                // What gives way is only declared, and the other takes its place.
                for index in found where index != strong[0] {
                    if program.functions[index].isInterfaceExport {
                        program.functions[strong[0]].isInterfaceExport = true
                        program.functions[strong[0]].visibility = program.functions[index].visibility
                        program.functions[index].isInterfaceExport = false
                    }
                    program.functions[index].blocks = []
                    program.functions[index].isWeak = false
                }
            }
        }
        for (name, found) in statics.sorted(by: { $0.value[0] < $1.value[0] }) where found.count > 1 {
            let strong = found.filter { !program.statics[$0].isWeak }
            guard strong.count == 1 else {
                diagnostics.error(.duplicateMember, "`\(name)` is defined twice: one of the two has to be `@weak` (§12.3)")
                continue
            }
            if found.contains(where: { program.statics[$0].type != program.statics[strong[0]].type }) {
                diagnostics.error(.duplicateMember, "`\(name)` has a `@weak` definition and one of another type (§12.3)")
                continue
            }
            for index in found where index != strong[0] {
                if program.statics[index].isInterfaceExport {
                    program.statics[strong[0]].isInterfaceExport = true
                    program.statics[strong[0]].visibility = program.statics[index].visibility
                    program.statics[index].isInterfaceExport = false
                }
                program.statics[index].isWeak = false
                program.statics[index].isExternal = true
            }
        }
    }

    private func build(_ plan: Plan, run: Bool) -> Int32 {
        let status = buildImage(plan, run: run)
        guard status == 0, let shared = plan.shared else { return status }
        // Only beside an image that is there.
        do { try writeInterfaces(shared, plan) } catch {
            writeStderr("error[build]: \(error)\n")
            return 1
        }
        return 0
    }

    private func buildImage(_ plan: Plan, run: Bool) -> Int32 {
        var plan = plan
        let lowering = MIRLowering(program: plan.typed, diagnostics: diagnostics)
        lowering.positionIndependent = plan.positionIndependent
        lowering.exported = plan.shared?.exports ?? .init()
        lowering.isOneOfSeveral = plan.shared != nil
        var program = lowering.lower(files: plan.files, main: plan.main)
        if diagnostics.hasErrors { return report(1) }
        lowering.checkInstances(into: diagnostics)
        if diagnostics.hasErrors { return report(1) }
        // The names that the source itself gives.
        let written = plan.shared == nil ? [] : Set(plan.typed.symbols.symbols.indices.compactMap { lowering.writtenSymbol(SymbolID(UInt32($0))) })
        oneDefinitionOfEachName(&program, shared: plan.shared, plan.target, written: written)
        if diagnostics.hasErrors { return report(1) }
        if let shared = plan.shared, !shared.isSystem && !shared.isLoaded {
            // `std.process` may be in a library, and the program writes what it reads.
            for index in program.statics.indices where MIRStatic.argumentWords.contains(program.statics[index].symbolName) && shared.isLibrary {
                program.statics[index].isInterfaceExport = true
                program.statics[index].isExported = true
                program.statics[index].visibility = "protected"
            }
            // No other image sees what is not in an interface.
            // A program shows what it has a C name for, as one without libraries
            // does: a C library may call it. `elsewhere` has refused the clashes.
            if shared.isLibrary || shared.isLoadable {
                for index in program.functions.indices where program.functions[index].isExported && !program.functions[index].isInterfaceExport
                    && !program.functions[index].blocks.isEmpty && program.functions[index].visibility == nil {
                    program.functions[index].visibility = "hidden"
                }
                for index in program.statics.indices where program.statics[index].isExported && !program.statics[index].isInterfaceExport
                    && !program.statics[index].isExternal && program.statics[index].visibility == nil {
                    program.statics[index].visibility = "hidden"
                }
            }
            // `@weak` has no effect between images (§13.1), but macOS uses one
            // definition of a weak name in all of them. So what gives way to one
            // of the image's `objects` is only declared, and the rest is as any other.
            var given: Set<String> = [], hidden: Set<String> = []
            if program.functions.contains(where: { $0.isWeak && !$0.blocks.isEmpty }) || program.statics.contains(where: { $0.isWeak && !$0.isExternal }) {
                for object in plan.objects {
                    guard let found = ObjectSymbols.defined(in: object) else {
                        diagnostics.error(.unimplemented, "image `\(plan.name)`: which names `\(object)` defines cannot be read, and a `@weak` item may have to give way to one: it is no 64-bit object file of one machine (§12.3)")
                        return report(1)
                    }
                    given.formUnion(found.shown.union(found.hidden))
                    hidden.formUnion(found.hidden)
                }
            }
            for one in program.functions where one.isWeak && !one.blocks.isEmpty && given.contains(one.symbolName) {
                if one.suspendLocal != nil {
                    diagnostics.error(.typeMismatch, "`\(one.symbolName)` suspends, and may not give way to what an object defines, as what that needs of the stack is not known (§12.7)", at: one.span)
                } else if one.isInterfaceExport && hidden.contains(one.symbolName) {
                    diagnostics.error(.typeMismatch, "`\(one.symbolName)` is in an interface, and gives way to what an object defines as hidden (§12.3)", at: one.span)
                }
            }
            for one in program.statics where one.isWeak && !one.isExternal && one.isInterfaceExport && hidden.contains(one.symbolName) {
                diagnostics.error(.typeMismatch, "`\(one.symbolName)` is in an interface, and gives way to what an object defines as hidden (§12.3)")
            }
            if diagnostics.hasErrors { return report(1) }
            for index in program.functions.indices where program.functions[index].isWeak && !program.functions[index].blocks.isEmpty {
                program.functions[index].isWeak = false
                if given.contains(program.functions[index].symbolName) {
                    program.functions[index].blocks = []
                    program.functions[index].visibility = nil
                    plan.shared!.fromObjects.insert(program.functions[index].symbolName)
                }
            }
            for index in program.statics.indices where program.statics[index].isWeak && !program.statics[index].isExternal {
                program.statics[index].isWeak = false
                if given.contains(program.statics[index].symbolName) {
                    program.statics[index].isExternal = true
                    program.statics[index].visibility = nil
                    plan.shared!.fromObjects.insert(program.statics[index].symbolName)
                }
            }
        }
        // It is the program's own, and no image calls it.
        for index in program.functions.indices where plan.shared != nil && program.functions[index].symbolName == StartCheck.symbol {
            program.functions[index].visibility = "hidden"
        }
        // A `@weak` export is defined as any other: on macOS a weak one is
        // shared with every image that has the name, and each library is a
        // program of its own (§13). With `objects`, one of them may yet take its
        // place, as `@weak` says.
        if plan.isLibrary && plan.objects.isEmpty {
            for index in program.functions.indices where program.functions[index].isLibraryExport {
                program.functions[index].isWeak = false
            }
        }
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
            let isLoaded = plan.shared?.isLoaded == true, isSharedLibrary = plan.shared?.isLibrary == true, isLoadable = plan.shared?.isLoadable == true
            let links = plan.main == nil && !plan.isLibrary && !isSharedLibrary && !isLoadable || isLoaded
            generator.offersPanic = plan.shared.map { $0.isSystem || !$0.isLibrary && !$0.isLoaded && !$0.isLoadable } ?? false
            generator.bindsByRecords = isLoadable
            generator.programWord = plan.shared?.keepsProgram == true ? "_Vimage.PROGRAM" : nil
            generator.startedBySystem = isLoaded
            generator.loadedAtStart = isLoaded || isSharedLibrary
            generator.argumentsElsewhere = plan.shared?.argumentsElsewhere ?? false
            generator.record = plan.shared.map { shared in
                var record = shared.record
                record.names = shownNames(program, shared).map {
                    .init(key: $0, hash: "", messages: ["the symbol `\($0)` is defined in `\(plan.name)`, and in another image that is loaded with it"])
                }
                if shared.isLoadable { record.foreign = foreignNames(program) }
                return record
            }
            generator.startCheck = StartCheck.symbol
            generator.noFloat = plan.noFloat
            generator.positionIndependent = plan.positionIndependent
            if options.listsRelocations && !plan.positionIndependent && !isLoaded {
                writeStderr("error[cli]: `--relocations` lists those of a `pie` image, or of one that a system loads\n")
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
                optLevel: codeGen, positionIndependent: plan.positionIndependent || isLoaded, passes: passes, refine: passes == nil ? [] : generator.summaries.values.map(\.symbol), frames: generator.summaries.isEmpty && !reportsStack && !isSharedLibrary ? nil : frames,
                inspect: generator.summaries.isEmpty ? nil : generator.checkSuspending,
                assembly: options.emitAssembly ? "\(plan.output ?? plan.name).s" : nil,
                bitcode: options.emitBitcode ? "\(plan.output ?? plan.name).bc" : nil)
            var objects = [object]
            if !generator.summaries.isEmpty || !program.budgets.isEmpty {
                // Which also reports recursion and what is over its budget.
                guard let data = try needs(of: generator, frames, program, plan, scratch) else { return report(1) }
                objects += data
            }
            if reportsStack || isSharedLibrary { stacks.add(plan.name, try stackEntries(generator, frames, program, plan)) }
            if reportsStack { return report(0) }
            if run && (plan.main == nil || !Self.canRunOnHost(plan.target)) {
                writeStderr("error[cli]: a program for another system cannot be run here\n")
                return 2
            }
            if options.emitObject {
                let output = plan.output ?? "\(plan.name).o"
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
            if isLoaded { return try linkLoaded(plan, program, objects, scratch) }
            guard plan.main != nil || plan.isLibrary || isSharedLibrary || isLoadable else {
                guard let entry = plan.entry else {
                    writeStderr("error[cli]: the image has no `entry`\n")
                    return 1
                }
                if plan.target.isUEFI {
                    let output = plan.output ?? "\(plan.name).efi"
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
                let output = plan.output ?? (options.listsRelocations ? scratch.appendingPathComponent(plan.name).path : plan.name)
                var arguments = ["ld.lld", "--fatal-warnings", "-e", entry, "-o", output]
                var script = plan.linkerScript
                if plan.positionIndependent {
                    // A reference that would need the loader to write to the
                    // code is an error to the linker, as it stands.
                    arguments += ["-pie", "--no-dynamic-linker", "-z", "text", "--pack-dyn-relocs=none"]
                    // The linker's own choice on `aarch64` is 64 KiB, which pads
                    // the file. A script that aligns a section further is obeyed.
                    arguments += ["-z", "max-page-size=4096"]
                    // It writes its own data while it relocates itself, so none
                    // is set apart to be made read-only.
                    if plan.target.system != nil { arguments += ["-z", "norelro"] }
                    if script == nil {
                        let made = scratch.appendingPathComponent("pie.ld")
                        try (plan.target.system == nil ? PIEImage.script : PIEImage.pagedScript).write(to: made, atomically: true, encoding: .utf8)
                        script = made.path
                    }
                }
                if let script { arguments += ["-T", script] }
                if let shared = plan.shared, shared.isSystem {
                    // The table of dynamic symbols has these and no others. A
                    // name in quotes is no pattern to the linker.
                    let names = (exportedNames(program, plan) + ["__vestra_panic", ImageRecord.symbol(plan.name)]).sorted()
                    let list = scratch.appendingPathComponent("\(plan.name).exports")
                    try ("{\n" + names.map { "  \"\($0)\";\n" }.joined() + "};\n").write(to: list, atomically: true, encoding: .utf8)
                    arguments += ["--hash-style=sysv", "--dynamic-list", list.path]
                    if !plan.positionIndependent {
                        // For an image at a fixed address the linker makes the
                        // table only beside a shared object. This one is empty,
                        // and as nothing needs it, it is not named in the image.
                        let empty = scratch.appendingPathComponent("empty"), beside = scratch.appendingPathComponent("beside.so").path
                        try Data().write(to: empty)
                        let format = ["aarch64": "aarch64elf", "x86_64": "elf_x86_64", "riscv64": "elf64lriscv"][plan.target.archName]!
                        let made = try spawn(
                            "/usr/bin/env", ["ld.lld", "-m", format, "-shared", "-o", beside, "--format=binary", empty.path])
                        if made != 0 { return report(1) }
                        // What is `@weak` and missing is 0, and no relocation.
                        arguments += ["--no-dynamic-linker", "-z", "nodynamic-undefined-weak", "--as-needed", beside]
                    }
                }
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
            let output = plan.output
                ?? (plan.isLibrary || isSharedLibrary || isLoadable ? libraryName(plan) : run ? scratch.appendingPathComponent(plan.name).path : plan.name)
            // Every library named is loaded, whether or not anything is taken
            // from it, in the order of the manifest (§13).
            let named = plan.target.osName == "linux" && !plan.libraries.isEmpty ? ["-Wl,--no-as-needed"] : []
            let here = plan.isLibrary || plan.libraries.isEmpty || !plan.besideLibraries
                ? [] : ["-L" + FileManager.default.currentDirectoryPath]
            var inputs = objects + plan.objects + named + here + plan.libraries.map { "-l\($0)" }
            if plan.isLibrary { inputs += try libraryArguments(plan, program, scratch) }
            if let shared = plan.shared { inputs += try sharedArguments(shared, plan, program, scratch) }
            // A `@weak` `static` may be missing (§4.3, §13): on macOS the linker
            // has to be told so of each one that no library it sees defines.
            if plan.target.osName == "macos" {
                inputs += program.statics.filter { $0.isWeak && $0.isExternal }.map { "-Wl,-U,_\($0.symbolName)" }
            }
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
            if isLoadable { try LoadableFile.seal(output) }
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

    /// The names that other images see and that do not carry a package's.
    private func shownNames(_ program: MIRProgram, _ shared: Shared) -> [String] {
        let showsAll = !shared.isSystem && !shared.isLibrary && !shared.isLoaded
        let functions = program.functions.filter {
            $0.isExported && (!$0.blocks.isEmpty || shared.fromObjects.contains($0.symbolName)) && !$0.isShape && ($0.isInterfaceExport || showsAll && $0.visibility != "hidden")
        }.map(\.symbolName)
        let statics = program.statics.filter {
            $0.isExported && (!$0.isExternal || shared.fromObjects.contains($0.symbolName)) && ($0.isInterfaceExport || showsAll && $0.visibility != "hidden")
        }.map(\.symbolName)
        return Set(functions + statics).subtracting(MIRStatic.argumentWords).subtracting(["__vestra_panic"])
            .filter { !$0.hasPrefix("_V") }.sorted()
    }

    private func exportedNames(_ program: MIRProgram, _ plan: Plan) -> [String] {
        program.functions.filter { $0.isInterfaceExport && (!$0.blocks.isEmpty || plan.shared?.fromObjects.contains($0.symbolName) == true) }.map(\.symbolName)
            + program.statics.filter(\.isInterfaceExport).map(\.symbolName)
    }

    /// The names of C that a `loadable` image asks for, which the program's C
    /// libraries have (§13.4). What may be missing is not asked for.
    private func foreignNames(_ program: MIRProgram) -> [String] {
        Set(program.functions.filter { $0.foreign != nil && $0.blocks.isEmpty && !$0.isImported && !$0.isShape }.map(\.symbolName)
            + program.statics.filter { $0.isExternal && !$0.isImported && !$0.isWeak }.map(\.symbolName)).sorted()
    }

    private func folder(of plan: Plan) -> String {
        plan.output.map { URL(fileURLWithPath: $0).deletingLastPathComponent().path } ?? FileManager.default.currentDirectoryPath
    }

    /// One for each package that the image offers, beside it (§13.1).
    private func writeInterfaces(_ shared: Shared, _ plan: Plan) throws {
        // A list without `-o` leaves no file.
        if options.emitObject || reportsStack || options.listsRelocations && plan.output == nil { return }
        for one in shared.interfaces {
            let path = folder(of: plan) + "/" + PackageInterface.fileName(one.package, shared.targetName)
            try Data(one.written()).write(to: URL(fileURLWithPath: path), options: .atomic)
        }
        if shared.isLibrary { try writeAudit(shared, plan) }
    }

    /// What `audit` lists of a library whose sources are not at hand (§13.1).
    private func writeAudit(_ shared: Shared, _ plan: Plan) throws {
        var made = AuditRecord()
        made.image = plan.name
        made.target = shared.targetName
        made.library = SHA256.hash([UInt8](try Data(contentsOf: URL(fileURLWithPath: plan.output ?? libraryName(plan)))))
        // Each file is called `package/file`.
        let packages = Dictionary(grouping: plan.files) { plan.names[$0]?.split(separator: "/").first.map(String.init) ?? "" }
        made.read(packages.map { ($0.key, $0.value.compactMap { plan.typed.asts[$0] }) }, of: sources) {
            Audit(asts: $0, sources: sources, typed: plan.typed, targetOnly: true, names: plan.names)
        }
        made.stack = stacks.images.last { $0.name == plan.name }?.entries ?? []
        let path = folder(of: plan) + "/" + AuditRecord.fileName(plan.name, shared.targetName)
        try Data(made.written()).write(to: URL(fileURLWithPath: path), options: .atomic)
    }

    /// The files of the libraries that an image is built against.
    private func libraryFiles(_ shared: Shared, _ plan: Plan) -> [String] {
        shared.libraries.map { library in
            (library.folder ?? folder(of: plan)) + "/lib\(library.name).\(plan.target.osName == "macos" ? "dylib" : "so")"
        }
    }

    /// How an image that shares packages is linked for a system that the
    /// compiler knows (§13.1).
    private func sharedArguments(_ shared: Shared, _ plan: Plan, _ program: MIRProgram, _ scratch: URL) throws -> [String] {
        let isMac = plan.target.osName == "macos"
        if shared.isLoadable {
            if isMac {
                let list = scratch.appendingPathComponent("\(plan.name).exports")
                try "_\(ImageRecord.loadableSymbol)\n".write(to: list, atomically: true, encoding: .utf8)
                // What is C's is in a library that the host is loaded with.
                return ["-dynamiclib", "-install_name", "@rpath/\(libraryName(plan))", "-Wl,-exported_symbols_list,\(list.path)"]
                    + foreignNames(program).map { "-Wl,-U,_\($0)" }
            }
            // No code of it runs while it is opened, that of C's start-up files included.
            return ["-shared", "-nostartfiles", "-Wl,-Bsymbolic", "-Wl,--version-script=\(try versionScript([ImageRecord.loadableSymbol], plan, scratch))"]
        }
        var made = libraryFiles(shared, plan)
        if !isMac && !made.isEmpty { made.insert("-Wl,--no-as-needed", at: 0) }
        // A library is found beside what needs it, or where it was built.
        for folder in [isMac ? "@loader_path" : "$ORIGIN"] + Set(shared.libraries.compactMap(\.folder)).sorted() {
            made += ["-Wl,-rpath,\(folder)"]
        }
        guard shared.isLibrary else {
            // The libraries call its `@panic_handler`.
            return made + (isMac ? [] : ["-rdynamic"])
        }
        let name = "lib\(plan.name).\(isMac ? "dylib" : "so")"
        if isMac { return made + ["-dynamiclib", "-install_name", "@rpath/\(name)", "-Wl,-U,___vestra_panic"] }
        return made + ["-shared", "-Wl,-soname,\(name)", "-Wl,-Bsymbolic", "-Wl,--version-script=\(try versionScript(exportedNames(program, plan) + [ImageRecord.symbol(plan.name)], plan, scratch))"]
    }

    /// The linker shows these names and no others. One in quotes is no pattern.
    private func versionScript(_ names: [String], _ plan: Plan, _ scratch: URL) throws -> String {
        let list = scratch.appendingPathComponent("\(plan.name).exports")
        let global = names.isEmpty ? "" : "global:\n" + names.sorted().map { "  \"\($0)\";\n" }.joined()
        try "{\n\(global)local: *;\n};\n".write(to: list, atomically: true, encoding: .utf8)
        return list.path
    }

    /// The shared object that a system of §13.3 loads: a program or a library.
    private func linkLoaded(_ plan: Plan, _ program: MIRProgram, _ objects: [String], _ scratch: URL) throws -> Int32 {
        let shared = plan.shared!
        let output = plan.output ?? (shared.isLibrary || shared.isLoadable ? libraryName(plan) : plan.name)
        let names = shared.isLoadable ? [ImageRecord.loadableSymbol] : exportedNames(program, plan) + (shared.isLibrary ? [ImageRecord.symbol(plan.name)] : ["vestra_start", "vestra_start_error"])
        var arguments = [
            "ld.lld", "--fatal-warnings", "-shared", "-o", output, "-z", "now", "-z", "text", "-z", "max-page-size=4096",
            "-z", "separate-loadable-segments", "-z", "nocopyreloc", "--pack-dyn-relocs=none", "--hash-style=sysv", "-Bsymbolic",
            "--version-script", try versionScript(names, plan, scratch),
        ]
        if shared.isLibrary { arguments += ["-soname", libraryName(plan)] }
        if let script = plan.linkerScript { arguments += ["-T", script] }
        arguments += objects + plan.objects + ["--no-as-needed"] + libraryFiles(shared, plan)
        if try spawn("/usr/bin/env", arguments) != 0 { return report(1) }
        // The system's image is not given to the linker, so what is missing is
        // found here: whatever no interface says another image has.
        let imported = Set(program.functions.filter(\.isImported).map(\.symbolName) + program.statics.filter(\.isImported).map(\.symbolName) + ["__vestra_panic"]
            + shared.record.images.map { ImageRecord.symbol($0.image) } + (shared.isLoadable ? foreignNames(program) : []))
        let missing: [String], relocations: [SharedObject.Relocation]
        do {
            let made = try SharedObject(path: output)
            (missing, relocations) = (try made.undefined(), try made.relocations())
        } catch let refused as PIEImage.Refused {
            try? FileManager.default.removeItem(atPath: output)
            diagnostics.error(.typeMismatch, "image `\(plan.name)`: \(refused.message) (§13.3)")
            return report(1)
        }
        if let name = missing.first(where: { !imported.contains($0) }) {
            try? FileManager.default.removeItem(atPath: output)
            diagnostics.error(.typeMismatch, "image `\(plan.name)`: nothing that it is loaded with defines `\(name)` (§13.3)")
            return report(1)
        }
        if shared.isLoadable { try LoadableFile.seal(output) }
        if options.listsRelocations && !shared.isUsed {
            for one in relocations {
                print("0x\(String(one.offset, radix: 16)) \(one.kind) \(one.symbol.isEmpty ? "-" : one.symbol) 0x\(String(UInt64(bitPattern: Int64(one.addend)), radix: 16))")
            }
        }
        return report(0)
    }

    private struct LibraryName: Error, CustomStringConvertible { let description: String }

    /// A `c-library` exports the `public` functions of its package that name a C
    /// convention and are not hidden, and nothing else (§13). The linker is told
    /// the list, which covers what other objects define too.
    private func libraryArguments(_ plan: Plan, _ program: MIRProgram, _ scratch: URL) throws -> [String] {
        let exports = program.functions
            .filter { $0.isLibraryExport && !$0.blocks.isEmpty && plan.ownFiles.contains($0.span.fileID) }
            .map(\.symbolName).sorted()
        let list = scratch.appendingPathComponent("\(plan.name).exports")
        // What is loaded is looked for by the name of the file that was linked.
        let name = plan.output.map { URL(fileURLWithPath: $0).lastPathComponent } ?? libraryName(plan)
        // Both linkers read these as patterns, which would export what is not named.
        if let pattern = exports.first(where: { $0.contains { "*?[]".contains($0) } }) {
            throw LibraryName(description: "a `c-library` cannot export `\(pattern)`, which a linker reads as a pattern (§13)")
        }
        if plan.target.osName == "macos" {
            try exports.map { "_\($0)\n" }.joined().write(to: list, atomically: true, encoding: .utf8)
            return ["-dynamiclib", "-install_name", "@rpath/\(name)", "-Wl,-exported_symbols_list,\(list.path)"]
        }
        let global = exports.isEmpty ? "" : "global: " + exports.map { "\($0); " }.joined()
        try "{ \(global)local: *; };\n".write(to: list, atomically: true, encoding: .utf8)
        // Its own calls are bound to itself, whatever the program that loads it
        // calls by the same name.
        return ["-shared", "-Wl,-soname,\(name)", "-Wl,-Bsymbolic", "-Wl,--version-script=\(list.path)"]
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

    /// What `audit --stack` lists (§9.1) of one image.
    private func stackEntries(
        _ generator: CodeGenerator, _ frames: FrameSizes, _ program: MIRProgram, _ plan: Plan
    ) throws -> [StackEntry] {
        var needs: [InstanceID: Need] = [:]
        var solver = StackNeeds(
            summaries: generator.summaries, frames: frames.sizes, savedSize: generator.savedSize,
            factor: Int(clamping: plan.stackFactor))
        if !generator.summaries.isEmpty { needs = try solver.solve() }
        var depths: [InstanceID: StackEntry] = [:]
        var entered: Set<InstanceID> = []
        func depth(_ id: InstanceID) -> StackEntry {
            if let found = depths[id] { return found }
            let function = program.functions[id]
            if function.isImported { return StackEntry(through: [function.symbolName: 0]) }
            guard !function.blocks.isEmpty, entered.insert(id).inserted else { return StackEntry(isKnown: false) }
            defer { entered.remove(id) }
            var made = StackEntry()
            for block in function.blocks {
                for (statement, _) in block.statements {
                    var callee: InstanceID? = nil
                    switch statement {
                    case .call(let call, _):
                        let operation = program.functions[call.callee].fiber
                        if call.code != nil || operation == .resume { made.isKnown = false }
                        else if operation == nil { callee = call.callee }
                    case .drop(let place):
                        callee = generator.glue(place, in: function)
                    default:
                        break
                    }
                    if let callee {
                        let below = depth(callee)
                        made.isKnown = made.isKnown && below.isKnown
                        made.depth = max(made.depth, below.depth)
                        made.through.merge(below.through, uniquingKeysWith: max)
                    }
                }
            }
            // A function that was inlined away has no frame of its own.
            made.symbol = generator.symbol(of: id)
            made.frame = frames.sizes[made.symbol] ?? 0
            made.isShown = function.isInterfaceExport
            made.depth += made.frame
            made.through = made.through.mapValues { $0 + made.frame }
            if !made.isKnown { (made.depth, made.through) = (0, [:]) }
            depths[id] = made
            return made
        }
        var entries: [StackEntry] = []
        for id in program.functions.indices where !program.functions[id].blocks.isEmpty {
            let symbol = generator.symbol(of: id)
            guard let frame = frames.sizes[symbol] else { continue }
            var made = depth(id)
            if let need = needs[id] {
                var line = "\(readable(symbol)): frame \(frame)"
                if let counted = generator.summaries[id]?.floor, counted > frame { line += ", counted \(counted) (§12.7)" }
                line += ", needs \(need.own)"
                for (source, value) in need.sources.sorted(by: { $0.key < $1.key }) {
                    line += ", or \(value) plus the need of suspending value \(source + 1)"
                }
                made.said = [line, "    " + chain([.function(id)] + need.chain, program, generator, solver)]
            }
            entries.append(made)
        }
        return entries
    }

    /// Whether every need fits the budget declared for it; each that does not is
    /// an error that shows the chain responsible (§12.7).
    private func checkBudgets(
        _ program: MIRProgram, _ generator: CodeGenerator, _ solver: StackNeeds, _ found: [InstanceID: Need]
    ) -> Bool {
        var reported: Set<SourceSpan> = []
        var instances: Set<InstanceID> = []
        for check in program.budgets.sorted(by: { ($0.instance, $0.bytes) < ($1.instance, $1.bytes) }) {
            let budget = solver.scaled(check.bytes)
            // Of a function of another image only the budget is known (§13.1).
            let function = program.functions[check.instance]
            if function.isImported {
                guard function.budget.map({ solver.scaled($0) > budget }) ?? true, reported.insert(check.span).inserted else { continue }
                diagnostics.error(
                    .stackBudget,
                    "`\(readable(function.symbolName))` is in another image, where its budget is \(function.budget.map { "\(solver.scaled($0))" } ?? "not known"), and \(budget) is what it has here (§12.7)",
                    at: check.span)
                continue
            }
            guard let need = found[check.instance] else { continue }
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
            names: names, name: (names[input]! as NSString).deletingPathExtension, output: options.output)
    }

    /// The first program that the manifest lists for the target.
    private func packagePlan(_ directory: String) -> [Plan]? {
        guard var graph = PackageGraph.load(
            directory, features: options.build.features, options: options.build.options,
            sources: sources, diagnostics: diagnostics), !diagnostics.hasErrors else { return nil }
        var asts: [SourceFileAST] = []
        var packageOfFile: [FileID: String] = [:]
        var libraries: Set<FileID> = []
        var names: [FileID: String] = [:]
        var parsed: [(path: String, ast: SourceFileAST)] = []
        for file in graph.files {
            for ast in Driver.loadAndParse(paths: [file.path], sources: sources, diagnostics: diagnostics) {
                if let declared = ast.moduleName?.joined, declared != file.module {
                    diagnostics.error(.closedModule, "`[modules]` lists this file under `\(file.module)`, not `\(declared)` (§13.2)", at: ast.moduleName?.span)
                }
                packageOfFile[ast.fileID] = file.package
                if file.package != graph.root.config.name { libraries.insert(ast.fileID) }
                asts.append(ast)
                parsed.append((file.path, ast))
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
        guard target.osName == "macos" || target.osName == "freestanding" || target.hasNoKnownSystem || target.osName == "linux" && hosted else {
            fail("programs are built for macOS, for `aarch64` and `x86_64` Linux, and without a system")
            return nil
        }
        let several = Images(
            graph: graph, target: name, profile: options.build.profile, asts: parsed, sources: sources, diagnostics: diagnostics)
        // What is known by its interface is checked with that.
        guard let outside = several.outside() else { return nil }
        several.include(outside, in: &graph) { ast, package, path in
            asts.append(ast)
            packageOfFile[ast.fileID] = package
            libraries.insert(ast.fileID)
            names[ast.fileID] = path
        }
        let check = ManifestCheck(
            graph: graph, asts: asts, libraries: libraries, packageOfFile: packageOfFile, profile: options.build.profile)
        check.checkNames(into: diagnostics)
        let typed = check.run(target: name, into: diagnostics)
        Attributes.reportUnknown(in: asts, to: diagnostics)
        diagnostics.flushDeferred()
        guard let typed, !diagnostics.hasErrors else { return nil }
        // The program, if there is one, and every `c-library` (§13).
        let here = graph.root.images.filter { $0.targets?.contains(name) ?? true }
        // Beside a system, each program with an `entry` is an image to build.
        let programs = target.system != nil ? here.filter { $0.kind == "program" } : Array(here.filter { $0.kind == "program" }.prefix(1))
        let images = programs + here.filter { $0.kind == "library" || $0.kind == "loadable" || $0.kind == "c-library" && target.system == nil }
        if images.isEmpty {
            fail("the package lists no program or library for `\(name)`")
            return nil
        }
        let own = Set(asts.map(\.fileID).filter { packageOfFile[$0] == graph.root.config.name })
        var plans: [Plan] = []
        for image in images where Images.shares(image, in: graph, target: name) {
            guard several.part(image, of: graph.root) != nil else { return nil }
        }
        if diagnostics.hasErrors { return nil }
        for part in several.order {
            guard let plan = sharedPlan(part, graph, name, here) else { return nil }
            plans.append(plan)
        }
        // The stack is that of all images, also of those that are not built here.
        if reportsStack {
            if images.contains(where: { graph.isLoaded($0, name) }), let system = several.systemPart(), let theirs = several.systemGraph,
               !several.order.contains(where: { $0.isSystem }) {
                guard var plan = sharedPlan(system, theirs, name, []) else { return nil }
                plan.shared!.isUsed = true
                plans.insert(plan, at: 0)
            }
            let known = Set(asts.filter { !$0.isInterface }.compactMap { packageOfFile[$0.fileID] })
            guard let (records, _) = several.records(known: known) else { return nil }
            for one in records { stacks.add(one.image, one.stack) }
        }
        for image in images where !Images.shares(image, in: graph, target: name) {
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
            plans.append(Plan(
                typed: typed, files: asts.map(\.fileID), main: main, target: target,
                panic: image.panic.flatMap(PanicChoice.init(rawValue:)), names: names, name: image.name,
                entry: image.entry, objects: image.objects.map { graph.root.config.root + "/" + $0 },
                linkerScript: image.linkerScript.map { graph.root.config.root + "/" + $0 },
                positionIndependent: image.pie, noFloat: graph.root.noFloat,
                stackFactor: graph.root.stackFactors[options.build.profile] ?? 1,
                optimize: graph.root.optimize[options.build.profile], libraries: image.cLibraries,
                isLibrary: image.kind == "c-library", ownFiles: own,
                besideLibraries: images.contains { $0.kind == "c-library" }, output: options.output))
        }
        return plans
    }

    /// An image that shares packages with others (§13.1).
    private func sharedPlan(_ part: Images.Part, _ graph: PackageGraph, _ target: String, _ here: [Image]) -> Plan? {
        let image = part.image, isOwn = part.package.config.name == graph.root.config.name
        var main: SymbolID? = nil
        if let written = image.main {
            let parts = written.split(separator: ".").map(String.init)
            guard let module = part.typed.symbols.findModule(fullName: parts.dropLast().joined(separator: ".")),
                  let found = part.typed.symbols[module].members[parts.last!] else {
                if let home = part.read[parts[0]] {
                    fail("`\(written)` is in the library `\(home.image)`, and has to be `public` there for the program to start with it (§13.1)")
                    return nil
                }
                fail("there is no function `\(written)` (§13.2)")
                return nil
            }
            main = found
        }
        var shared = Shared(exports: part.exports)
        shared.isSystem = part.isSystem
        shared.isLibrary = image.kind == "library"
        shared.isLoadable = image.kind == "loadable"
        shared.keepsProgram = part.homes["image"] == image.name && graph.hasImagePackage
        shared.isLoaded = graph.isLoaded(image, target)
        shared.isUsed = !isOwn
        shared.libraries = part.libraries
        shared.interfaces = part.isSystem || shared.isLibrary || !image.exports.isEmpty ? part.offered.values.sorted { $0.package < $1.package } : []
        shared.targetName = target
        shared.record = part.record
        shared.elsewhere = part.symbols.filter { part.read[$0.value] != nil || part.homes[$0.value] != image.name }
        shared.argumentsElsewhere = part.read.values.contains { $0.files.contains { $0.module == "std.process" } }
        let root = part.package.config.root + "/"
        // A program writes its libraries beside itself.
        let folder = options.output.map { URL(fileURLWithPath: $0).deletingLastPathComponent().path + "/" } ?? ""
        let system = graph.targets[target]!
        let file = "lib\(image.name).\(system.osName == "macos" ? "dylib" : "so")"
        return Plan(
            typed: part.typed, files: part.files, main: main, target: system,
            panic: image.panic.flatMap(PanicChoice.init(rawValue:)), names: part.names, name: image.name,
            entry: image.entry, objects: image.objects.map { root + $0 }, linkerScript: image.linkerScript.map { root + $0 },
            positionIndependent: image.pie, noFloat: graph.root.noFloat, stackFactor: part.stackFactor,
            optimize: graph.root.optimize[options.build.profile], libraries: image.cLibraries,
            output: isOwn ? options.output : folder + file, shared: shared)
    }
}
