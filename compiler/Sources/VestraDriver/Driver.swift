import Foundation
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraFormat
import VestraSema
import VestraMIR
import VestraSyntax
import VestraVIL

public struct DriverOptions: Sendable {
    public enum Command: Equatable, Sendable {
        case check
        case explain(String)
        case log(String)
        case dumpAST
        case dumpVIL
        case build
        case run
        case audit
        case fmt
        case version
        case help
        case error(String)
    }

    public var command: Command
    public var libFiles: [String]
    public var inputFiles: [String]
    public var build: BuildInputs
    /// The folder of the package to check, in place of a list of files.
    public var package: String? = nil
    public var target: String? = nil
    public var allTargets = false
    public var output: String? = nil
    public var panic: String? = nil
    public var emitMIR = false
    public var emitLLVM = false
    public var emitAssembly = false
    public var emitBitcode = false
    /// Stop at the object of a program without an operating system.
    public var emitObject = false
    /// `build --relocations`: the records of a `pie` image (§13.2).
    public var listsRelocations = false
    /// Print what the compiler may call without the program naming it (§13).
    public var listsRuntimeSymbols = false
    /// What follows `--` in `run`, for the program.
    public var programArguments: [String] = []
    /// `-O0` to `-O3` or `-Oz`, over what the profile says.
    public var optimization: String? = nil
    /// What `audit` was asked for; empty asks for everything.
    public var reports: [AuditReport] = []
    /// Options for `fmt`.
    public var fmtCheck = false
    public var fmtStdout = false
    public var fmtStdin = false
    public var fmtIndentWidth: Int = 4
    public var fmtUseTabs = false

    public init(command: Command, libFiles: [String] = [], inputFiles: [String] = [], build: BuildInputs = BuildInputs()) {
        self.build = build
        self.command = command
        self.libFiles = libFiles
        self.inputFiles = inputFiles
    }
}

public enum Driver {
    public static let version = "vestrac 0.5.0-phase5"

    public static func parseArguments(_ args: [String]) -> DriverOptions {
        guard let first = args.first else {
            return DriverOptions(command: .help)
        }
        switch first {
        case "--version", "-v", "version":
            return DriverOptions(command: .version)
        case "--help", "-h", "help":
            return DriverOptions(command: .help)
        case "log":
            guard args.count == 2 else {
                return DriverOptions(command: .error("`log` takes the file that `VESTRAC_LOG` named"))
            }
            return DriverOptions(command: .log(args[1]))
        case "explain":
            guard args.count == 2 else {
                return DriverOptions(command: .error("`explain` takes one code, or `--markdown`"))
            }
            return DriverOptions(command: .explain(args[1]))
        case "check":
            return parseFileCommand(.check, args: Array(args.dropFirst()))
        case "dump-ast":
            return parseFileCommand(.dumpAST, args: Array(args.dropFirst()))
        case "build":
            return parseFileCommand(.build, args: Array(args.dropFirst()))
        case "run":
            return parseFileCommand(.run, args: Array(args.dropFirst()))
        case "audit":
            return parseFileCommand(.audit, args: Array(args.dropFirst()))
        case "dump-vil":
            return parseFileCommand(.dumpVIL, args: Array(args.dropFirst()))
        case "fmt":
            return parseFmtCommand(args: Array(args.dropFirst()))
        default:
            return DriverOptions(command: .error("unknown command '\(first)'"))
        }
    }

    private static func parseFmtCommand(args: [String]) -> DriverOptions {
        var options = DriverOptions(command: .fmt)
        var i = 0
        while i < args.count {
            let arg = args[i]
            switch arg {
            case "--check":
                options.fmtCheck = true
                i += 1
            case "--stdout":
                options.fmtStdout = true
                i += 1
            case "--stdin", "-":
                options.fmtStdin = true
                i += 1
            case "--tabs":
                options.fmtUseTabs = true
                i += 1
            case "--indent":
                guard i + 1 < args.count, let width = Int(args[i + 1]), width >= 1 else {
                    return DriverOptions(command: .error("`--indent` requires a positive integer"))
                }
                options.fmtIndentWidth = width
                i += 2
            default:
                if arg.hasPrefix("-") {
                    return DriverOptions(command: .error("unknown option '\(arg)' for `fmt`"))
                }
                options.inputFiles.append(arg)
                i += 1
            }
        }
        if options.fmtStdin && !options.inputFiles.isEmpty {
            return DriverOptions(command: .error("`fmt --stdin` does not take file paths"))
        }
        if options.fmtCheck && options.fmtStdout {
            return DriverOptions(command: .error("`--check` and `--stdout` cannot be combined"))
        }
        return options
    }

    private static func parseFileCommand(_ cmd: DriverOptions.Command, args: [String]) -> DriverOptions {
        var libs: [String] = []
        var inputs: [String] = []
        var build = BuildInputs()
        var package: String? = nil
        var target: String? = nil
        var allTargets = false
        var output: String? = nil
        var panic: String? = nil
        var emitMIR = false, listsRelocations = false, emitLLVM = false, emitObject = false, emitAssembly = false, emitBitcode = false
        var optimization: String? = nil
        var listsRuntimeSymbols = false
        let builds = cmd == .build || cmd == .run
        var reports: [AuditReport] = []
        var programArguments: [String] = []
        var i = 0
        while i < args.count {
            let arg = args[i]
            if cmd == .audit, arg.hasPrefix("--"), let report = AuditReport(rawValue: String(arg.dropFirst(2))) {
                reports.append(report)
                i += 1
            } else if arg == "--lib" {
                guard i + 1 < args.count, !args[i + 1].hasPrefix("-") else {
                    return DriverOptions(command: .error("`--lib` requires a file path argument"))
                }
                libs.append(args[i + 1])
                i += 2
            } else if cmd == .run && arg == "--" {
                programArguments = Array(args[(i + 1)...])
                break
            } else if builds && (arg == "-o" || arg == "--panic") {
                guard i + 1 < args.count, !args[i + 1].hasPrefix("-") else {
                    return DriverOptions(command: .error("`\(arg)` requires an argument"))
                }
                if arg == "-o" { output = args[i + 1] } else { panic = args[i + 1] }
                i += 2
            } else if builds && arg == "--emit-mir" {
                emitMIR = true
                i += 1
            } else if cmd == .build && arg == "--runtime-symbols" {
                listsRuntimeSymbols = true
                i += 1
            } else if cmd == .build && arg == "--relocations" {
                listsRelocations = true
                i += 1
            } else if builds && arg == "--emit-object" {
                emitObject = true
                i += 1
            } else if builds && ["-O0", "-O1", "-O2", "-O3", "-Oz"].contains(arg) {
                optimization = String(arg.dropFirst())
                i += 1
            } else if builds && (arg == "--emit-asm" || arg == "--emit-bitcode") {
                if arg == "--emit-asm" { emitAssembly = true } else { emitBitcode = true }
                i += 1
            } else if builds && arg == "--emit-llvm" {
                emitLLVM = true
                i += 1
            } else if arg == "--all-targets" {
                allTargets = true
                i += 1
            } else if arg == "--package" || arg == "--target" {
                guard i + 1 < args.count, !args[i + 1].hasPrefix("-") else {
                    return DriverOptions(command: .error("`\(arg)` requires an argument"))
                }
                if arg == "--package" { package = args[i + 1] } else { target = args[i + 1] }
                i += 2
            } else if arg == "--message-format" {
                guard i + 1 < args.count, DiagnosticEngine.Format(rawValue: args[i + 1]) != nil else {
                    return DriverOptions(command: .error("`--message-format` takes `long` or `short`"))
                }
                // Every engine of this run reads it, those of the passes it starts too.
                setenv("VESTRAC_MESSAGE_FORMAT", args[i + 1], 1)
                i += 2
            } else if arg == "--release" {
                build.profile = "release"
                i += 1
            } else if ["--feature", "--option", "--package-root"].contains(arg) {
                guard i + 1 < args.count, !args[i + 1].hasPrefix("-") else {
                    return DriverOptions(command: .error("`\(arg)` requires an argument"))
                }
                let value = args[i + 1]
                if arg == "--feature" {
                    build.features.insert(value)
                } else if arg == "--package-root" {
                    build.packageRoot = value
                } else if let eq = value.firstIndex(of: "=") {
                    build.options[String(value[..<eq])] = String(value[value.index(after: eq)...])
                } else {
                    return DriverOptions(command: .error("`--option` takes `key=value`"))
                }
                i += 2
            } else if arg.hasPrefix("-") {
                return DriverOptions(command: .error("unknown option '\(arg)'"))
            } else {
                inputs.append(arg)
                i += 1
            }
        }
        if build.packageRoot == nil, let first = inputs.first {
            build.packageRoot = (first as NSString).deletingLastPathComponent
            if build.packageRoot == "" { build.packageRoot = "." }
        }
        var options = DriverOptions(command: cmd, libFiles: libs, inputFiles: inputs, build: build)
        options.package = package
        options.target = target
        options.allTargets = allTargets
        options.output = output
        options.panic = panic
        options.emitMIR = emitMIR
        options.emitLLVM = emitLLVM
        options.emitAssembly = emitAssembly
        options.emitBitcode = emitBitcode
        options.emitObject = emitObject
        options.listsRelocations = listsRelocations
        options.optimization = optimization
        options.listsRuntimeSymbols = listsRuntimeSymbols
        options.programArguments = programArguments
        options.reports = reports
        if let panic, !["abort", "hang", "reset"].contains(panic) {
            return DriverOptions(command: .error("`--panic` is `abort`, `hang` or `reset`"))
        }
        if package != nil && panic != nil {
            return DriverOptions(command: .error("a manifest chooses `panic`"))
        }
        if package != nil && ((cmd != .check && cmd != .audit && !builds) || !inputs.isEmpty || !libs.isEmpty || build.packageRoot != nil) {
            return DriverOptions(command: .error("`--package` goes with `check`, `audit`, `build` and `run`, and takes the files from the manifest"))
        }
        if package == nil && (target != nil && !listsRuntimeSymbols || allTargets) {
            return DriverOptions(command: .error("`--target` and `--all-targets` go with `--package`"))
        }
        return options
    }

    /// Executes the requested CLI command and returns a process exit code.
    public static func run(arguments: [String]) -> Int32 {
        let status = dispatch(arguments)
        // Only what compiles is logged.
        if let command = arguments.first, ["check", "build", "run", "audit"].contains(command) {
            RunLog.shared.finish(compiler: version, command: command, status: status)
        }
        return status
    }

    private static func dispatch(_ arguments: [String]) -> Int32 {
        let options = parseArguments(arguments)
        switch options.command {
        case .version:
            print(version)
            return 0
        case .help:
            print(usageText)
            return 0
        case .error(let message):
            writeStderr("error[cli]: \(message)\n\n\(usageText)\n")
            return 2
        case .log(let path):
            guard let contents = try? String(contentsOfFile: path, encoding: .utf8) else {
                writeStderr("error[cli]: cannot read `\(path)`\n")
                return 2
            }
            print(LogReport.summary(of: contents), terminator: "")
            return 0
        case .explain(let code):
            if code == "--markdown" {
                print(DiagnosticTag.explanationsPage, terminator: "")
            } else if let tag = DiagnosticTag(rawValue: code) {
                print(tag.explanationText, terminator: "")
            } else {
                let codes = DiagnosticTag.allCases.map(\.rawValue).sorted().joined(separator: ", ")
                writeStderr("error[cli]: no code `\(code)`. The codes are: \(codes)\n")
                return 2
            }
            return 0
        case .dumpAST:
            return runDumpAST(options: options)
        case .dumpVIL:
            return runDumpVIL(options: options)
        case .check:
            return runCheck(options: options)
        case .audit:
            return runAudit(options: options)
        case .build:
            return Build(options: options).execute(run: false)
        case .run:
            return Build(options: options).execute(run: true)
        case .fmt:
            return runFmt(options: options)
        }
    }

    private static let usageText = """
        Usage: vestrac <command> [options]

        Commands:
          check [--lib <file.vst>]... <file.vst>...     Type- and safety-check Vestra sources
          explain <code>                                What a diagnostic code means and how to fix it
          log <file>                                    Summarize a log: with VESTRAC_LOG=<file>, each
                                                        check, build or run adds what it refused
          dump-ast [--lib <file.vst>]... <file.vst>...  Parse and print AST for Vestra sources
          dump-vil [--lib <file.vst>]... <file.vst>...  Lower and print VIL CFG for Vestra sources
          audit [--unsafe] [--capabilities] [--asm] [--linkage] [--stack] <file.vst>...
                                                        Report what needs review (all but the stack, if none
                                                        is named)
          build [-o <path>] [--panic <choice>] <file.vst>  Build a program (also -O0..-O3, -Oz;
                                                        --emit-llvm, --emit-mir print the IR; --emit-object,
                                                        --emit-asm, --emit-bitcode write .o, .s, .bc)
          build --runtime-symbols [--target <name>]     List what the compiler may call that a program
                                                        does not name
          build --relocations --package <dir>           Also list the relocations of a `pie` image, or of one a system loads
          run [--panic <choice>] <file.vst> [-- <arg>...]
                                                Build a program and run it with the arguments
          fmt [--check | --stdout | --stdin] [--indent <N>] [--tabs] <file.vst>...
                                                        Format Vestra source files
          version                                       Print compiler version

        A package, from its `Vestra.toml`:
          check --package <dir> [--target <name> | --all-targets]
          audit --package <dir> [--target <name>]  Every image that a program is loaded with
          build | run --package <dir> [--target <name>] (run takes `-- <arg>...` too)

        Build inputs, which a manifest may also state:
          --feature <name>     Turn on `cfg.has(name)`
          --option <key=value> Give `cfg.option(key)` a value
          --release            Build the `release` profile
          --package-root <dir> What `embedBytes` paths are relative to (default: the first file's folder)
          --message-format <f> Write each error `long`, with its source line (default), or
                               `short`, on one line. Also VESTRAC_MESSAGE_FORMAT
        """

    /// What a program that passed the check is made of.
    private struct Checked {
        var asts: [SourceFileAST]
        var sources: SourceManager
        var typed: TypedProgram
        /// The packages of `asts`, and what there is beside them (§13.1).
        var packages: Set<String> = []
        var others = OtherImages()
    }

    private static func runAudit(options: DriverOptions) -> Int32 {
        var checked: Checked? = nil
        let status = runCheck(options: options) { checked = $0 }
        guard status == 0, let checked else { return status == 0 ? 1 : status }
        let reports = options.reports.isEmpty ? AuditReport.unnamed : options.reports
        var found = 0 as Int32
        if reports != [.stack] {
            let (text, problems) = Audit(
                asts: checked.asts, sources: checked.sources, typed: checked.typed,
                targetOnly: options.target != nil, packages: checked.packages
            ).render(reports, with: checked.others)
            print(text, terminator: "")
            for problem in problems { writeStderr("error[audit]: \(problem)\n") }
            if !problems.isEmpty { found = 1 }
        }
        if reports == [.stack] && !checked.others.problems.isEmpty {
            for problem in checked.others.problems { writeStderr("error[audit]: \(problem)\n") }
            found = 1
        }
        if reports.contains(.stack) {
            fflush(nil)
            var build = Build(options: options)
            build.reportsStack = true
            found = max(found, build.execute(run: false))
        }
        return found
    }

    private static func runPackageCheck(_ directory: String, options: DriverOptions, then: (Checked) -> Void) -> Int32 {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        func finish() -> Int32 {
            if !diagnostics.diagnostics.isEmpty { writeStderr(diagnostics.renderAll(using: sources) + "\n") }
            return diagnostics.hasErrors ? 1 : 0
        }
        guard let graph = PackageGraph.load(
            directory, features: options.build.features, options: options.build.options,
            sources: sources, diagnostics: diagnostics), !diagnostics.hasErrors else { return finish() }

        var asts: [SourceFileAST] = []
        var packageOfFile: [FileID: String] = [:]
        var libraries: Set<FileID> = []
        for file in graph.files {
            let parsed = loadAndParse(paths: [file.path], sources: sources, diagnostics: diagnostics)
            for ast in parsed {
                if let declared = ast.moduleName?.joined, declared != file.module {
                    diagnostics.error(.closedModule, "`[modules]` lists this file under `\(file.module)`, not `\(declared)` (§13.2)", at: ast.moduleName?.span)
                }
                packageOfFile[ast.fileID] = file.package
                if file.package != graph.root.config.name { libraries.insert(ast.fileID) }
                asts.append(ast)
            }
        }
        if diagnostics.hasErrors { return finish() }

        let check = ManifestCheck(
            graph: graph, asts: asts, libraries: libraries, packageOfFile: packageOfFile, profile: options.build.profile)
        // The host, unless one is named.
        var targets = [options.target ?? TargetConfig.hostName]
        if options.allTargets {
            targets = graph.root.targets
            if targets.isEmpty { diagnostics.error(.typeMismatch, "the package lists no `targets` (§13.2)") }
        }
        check.checkNames(into: diagnostics)
        var said: Set<Diagnostic> = []
        for target in targets {
            guard graph.targets[target] != nil else {
                diagnostics.error(.noMember, "`\(target)` is not a target that is known (§13.2)")
                continue
            }
            let found = DiagnosticEngine()
            var check = check
            // What is known by its interface is checked with that.
            let several = Images(graph: graph, target: target, profile: options.build.profile, asts: [], sources: sources, diagnostics: diagnostics)
            guard let outside = several.outside() else { continue }
            if !outside.isEmpty {
                var (graph, asts, packages, libraries) = (graph, asts, packageOfFile, libraries)
                several.include(outside, in: &graph) { ast, package, _ in
                    asts.append(ast)
                    packages[ast.fileID] = package
                    libraries.insert(ast.fileID)
                }
                check = ManifestCheck(graph: graph, asts: asts, libraries: libraries, packageOfFile: packages, profile: options.build.profile)
            }
            let typed = check.run(target: target, into: found)
            if let typed, !found.hasErrors {
                var checked = Checked(asts: asts, sources: sources, typed: typed)
                if options.command == .audit {
                    // What an interface lacks is in the record of its image.
                    checked.asts = check.asts.filter { !$0.isInterface }
                    checked.packages = Set(checked.asts.compactMap { check.packageOfFile[$0.fileID] })
                    guard let others = several.others(
                        known: Dictionary(grouping: checked.asts) { check.packageOfFile[$0.fileID] ?? "" }.mapValues { AuditRecord.hash($0, sources) }) else { continue }
                    checked.others = others
                }
                then(checked)
            }
            for one in found.diagnostics where said.insert(one).inserted { diagnostics.emit(one) }
        }
        Attributes.reportUnknown(in: asts, to: diagnostics)
        diagnostics.flushDeferred()
        return finish()
    }

    /// The modules of `std` that the files import and do not declare themselves,
    /// and those that these import.
    static func toolchainImports(
        of files: [SourceFileAST], sources: SourceManager, diagnostics: DiagnosticEngine
    ) -> [SourceFileAST] {
        var seen = Set(files.compactMap { $0.moduleName?.joined })
        var pending = files, found: [SourceFileAST] = []
        var modules: [String: [String]]?
        while let file = pending.popLast() {
            for one in file.imports where one.path.parts.first == "std" && !seen.contains(one.path.joined) {
                seen.insert(one.path.joined)
                if modules == nil { modules = PackageGraph.standardModules(sources: sources, diagnostics: diagnostics) }
                let loaded = loadAndParse(paths: modules?[one.path.joined] ?? [], sources: sources, diagnostics: diagnostics)
                found += loaded
                pending += loaded
            }
        }
        return found
    }

    static func loadAndParse(
        paths: [String],
        sources: SourceManager,
        diagnostics: DiagnosticEngine
    ) -> [SourceFileAST] {
        var asts: [SourceFileAST] = []
        for path in paths {
            do {
                let fileID = try sources.loadFile(at: path)
                let file = sources.file(for: fileID)
                let ast = Parser.parse(file: file, diagnostics: diagnostics)
                asts.append(ast)
            } catch {
                diagnostics.error(.ioError, "could not read file '\(path)': \(error.localizedDescription)")
            }
        }
        return asts
    }

    private static func runFmt(options: DriverOptions) -> Int32 {
        let fmtOptions = FormatOptions(
            indentWidth: options.fmtIndentWidth,
            useTabs: options.fmtUseTabs
        )

        if options.fmtStdin {
            let data = FileHandle.standardInput.readDataToEndOfFile()
            let source = String(decoding: data, as: UTF8.self)
            switch VestraFormatter.format(source, path: "<stdin>", options: fmtOptions) {
            case .syntaxError(let diags):
                let sources = SourceManager()
                sources.addFile(path: "<stdin>", content: source)
                let engine = DiagnosticEngine()
                for d in diags { engine.emit(d) }
                writeStderr(engine.renderAll(using: sources) + "\n")
                return 1
            case .formatted(let formatted):
                if options.fmtCheck {
                    return formatted == source ? 0 : 1
                }
                print(formatted, terminator: "")
                return 0
            }
        }

        if options.inputFiles.isEmpty {
            writeStderr("error[cli]: no input files provided to `vestrac fmt` (pass file paths or `--stdin`)\n")
            return 2
        }

        var needsFormatting = false
        var hadError = false

        for path in options.inputFiles {
            let normalized = URL(fileURLWithPath: path).standardizedFileURL.path
            let source: String
            do {
                source = try String(contentsOfFile: normalized, encoding: .utf8)
            } catch {
                writeStderr("error[io-error]: could not read file '\(path)': \(error.localizedDescription)\n")
                hadError = true
                continue
            }

            switch VestraFormatter.format(source, path: normalized, options: fmtOptions) {
            case .syntaxError(let diags):
                let sources = SourceManager()
                sources.addFile(path: normalized, content: source)
                let engine = DiagnosticEngine()
                for d in diags { engine.emit(d) }
                writeStderr(engine.renderAll(using: sources) + "\n")
                hadError = true

            case .formatted(let formatted):
                if options.fmtStdout {
                    print(formatted, terminator: "")
                } else if options.fmtCheck {
                    if formatted != source {
                        print(path)
                        needsFormatting = true
                    }
                } else if formatted != source {
                    do {
                        try formatted.write(toFile: normalized, atomically: true, encoding: .utf8)
                    } catch {
                        writeStderr("error[io-error]: could not write file '\(path)': \(error.localizedDescription)\n")
                        hadError = true
                    }
                }
            }
        }

        if hadError { return 1 }
        return needsFormatting ? 1 : 0
    }

    private static func runDumpAST(options: DriverOptions) -> Int32 {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let paths = options.libFiles + options.inputFiles
        if paths.isEmpty {
            diagnostics.error(.ioError, "no input files provided to `vestrac dump-ast`")
            writeStderr(diagnostics.renderAll(using: sources) + "\n")
            return 2
        }

        let asts = loadAndParse(paths: paths, sources: sources, diagnostics: diagnostics)
        if diagnostics.hasErrors {
            writeStderr(diagnostics.renderAll(using: sources) + "\n")
            return 1
        }

        for ast in asts {
            var printer = ASTPrinter(ast: ast)
            print(printer.printFile(), terminator: "")
        }
        return 0
    }

    private static func runCheck(options: DriverOptions, then: (Checked) -> Void = { _ in }) -> Int32 {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()

        if let package = options.package { return runPackageCheck(package, options: options, then: then) }

        if options.inputFiles.isEmpty {
            diagnostics.error(.ioError, "no input files provided to `vestrac check`")
            writeStderr(diagnostics.renderAll(using: sources) + "\n")
            return 2
        }

        let inputASTs = loadAndParse(
            paths: options.inputFiles,
            sources: sources,
            diagnostics: diagnostics
        )
        var libASTs = loadAndParse(
            paths: options.libFiles,
            sources: sources,
            diagnostics: diagnostics
        )
        libASTs += toolchainImports(of: libASTs + inputASTs, sources: sources, diagnostics: diagnostics)

        if diagnostics.hasErrors {
            writeStderr(diagnostics.renderAll(using: sources) + "\n")
            return 1
        }

        let target: TargetConfig
        if let name = options.target {
            guard let resolved = TargetConfig.known[name] else {
                diagnostics.error(.noMember, "`\(name)` is not a target that is known (§13.2)")
                writeStderr(diagnostics.renderAll(using: sources) + "\n")
                return 1
            }
            target = resolved
        } else {
            target = .host
        }

        let (status, typed) = analyze(libASTs: libASTs, inputASTs: inputASTs, target: target, build: options.build, diagnostics: diagnostics)
        Attributes.reportUnknown(in: libASTs + inputASTs, to: diagnostics)
        diagnostics.flushDeferred()

        if diagnostics.hasErrors {
            writeStderr(diagnostics.renderAll(using: sources) + "\n")
            return 1
        }

        // Warnings, which do not fail the check.
        if !diagnostics.diagnostics.isEmpty {
            writeStderr(diagnostics.renderAll(using: sources) + "\n")
        }
        if status == 0, let typed { then(Checked(asts: libASTs + inputASTs, sources: sources, typed: typed)) }
        return status
    }

    /// The passes after parsing. Each runs only if the ones before it found no error.
    private static func analyze(libASTs: [SourceFileAST], inputASTs: [SourceFileAST], target: TargetConfig = .host, build: BuildInputs, diagnostics: DiagnosticEngine) -> (Int32, TypedProgram?) {
        let typed = checkProgram(libFiles: libASTs, sourceFiles: inputASTs, diagnostics: diagnostics, target: target, build: build)
        if diagnostics.hasErrors { return (1, nil) }

        let comptime = ComptimeEvaluator(program: typed, diagnostics: diagnostics)
        _ = comptime.runAll()
        if diagnostics.hasErrors { return (1, nil) }

        let vilBuilder = VILBuilder(program: typed, diagnostics: diagnostics)
        let vilFunctions = vilBuilder.buildAll()
        let verifier = VILVerifier(program: typed, diagnostics: diagnostics)
        verifier.verifyAll(vilFunctions)
        if !diagnostics.hasErrors { checkInstances(of: typed, into: diagnostics) }
        return (diagnostics.hasErrors ? 1 : 0, typed)
    }

    /// Finds every instance the program builds and runs its `comptime` blocks
    /// (§10). What lowering cannot yet do is for `build` to say.
    static func checkInstances(of typed: TypedProgram, into diagnostics: DiagnosticEngine) {
        let lowering = MIRLowering(program: typed, diagnostics: DiagnosticEngine())
        _ = lowering.lower(files: typed.fileOrder, main: nil)
        lowering.checkInstances(into: diagnostics)
    }

    private static func runDumpVIL(options: DriverOptions) -> Int32 {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()

        if options.inputFiles.isEmpty {
            diagnostics.error(.ioError, "no input files provided to `vestrac dump-vil`")
            writeStderr(diagnostics.renderAll(using: sources) + "\n")
            return 2
        }

        let libASTs = loadAndParse(paths: options.libFiles, sources: sources, diagnostics: diagnostics)
        let inputASTs = loadAndParse(paths: options.inputFiles, sources: sources, diagnostics: diagnostics)
        if diagnostics.hasErrors {
            writeStderr(diagnostics.renderAll(using: sources) + "\n")
            return 1
        }

        let typed = checkProgram(libFiles: libASTs, sourceFiles: inputASTs, diagnostics: diagnostics, target: .host, build: options.build)
        if diagnostics.hasErrors {
            writeStderr(diagnostics.renderAll(using: sources) + "\n")
            return 1
        }

        let vilBuilder = VILBuilder(program: typed, diagnostics: diagnostics)
        let vilFunctions = vilBuilder.buildAll()
        let verifier = VILVerifier(program: typed, diagnostics: diagnostics)
        verifier.verifyAll(vilFunctions)

        for fn in vilFunctions {
            print(VILPrinter.printFunction(fn, types: typed.types, symbols: typed.symbols))
        }
        return diagnostics.hasErrors ? 1 : 0
    }
}

func writeStderr(_ text: String) {
    FileHandle.standardError.write(Data(text.utf8))
}
