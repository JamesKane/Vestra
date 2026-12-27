import Foundation
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
import VestraVIL

public struct DriverOptions: Sendable {
    public enum Command: Equatable, Sendable {
        case check
        case dumpAST
        case dumpVIL
        case version
        case help
        case error(String)
    }

    public var command: Command
    public var libFiles: [String]
    public var inputFiles: [String]
    public var build: BuildInputs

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
        case "check":
            return parseFileCommand(.check, args: Array(args.dropFirst()))
        case "dump-ast":
            return parseFileCommand(.dumpAST, args: Array(args.dropFirst()))
        case "dump-vil":
            return parseFileCommand(.dumpVIL, args: Array(args.dropFirst()))
        default:
            return DriverOptions(command: .error("unknown command '\(first)'"))
        }
    }

    private static func parseFileCommand(_ cmd: DriverOptions.Command, args: [String]) -> DriverOptions {
        var libs: [String] = []
        var inputs: [String] = []
        var build = BuildInputs()
        var i = 0
        while i < args.count {
            let arg = args[i]
            if arg == "--lib" {
                guard i + 1 < args.count, !args[i + 1].hasPrefix("-") else {
                    return DriverOptions(command: .error("`--lib` requires a file path argument"))
                }
                libs.append(args[i + 1])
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
        return DriverOptions(command: cmd, libFiles: libs, inputFiles: inputs, build: build)
    }

    /// Executes the requested CLI command and returns a process exit code.
    public static func run(arguments: [String]) -> Int32 {
        let options = parseArguments(arguments)
        switch options.command {
        case .version:
            print(version)
            return 0
        case .help:
            print(usageText)
            return 0
        case .error(let message):
            fputs("error[cli]: \(message)\n\n\(usageText)\n", stderr)
            return 2
        case .dumpAST:
            return runDumpAST(options: options)
        case .dumpVIL:
            return runDumpVIL(options: options)
        case .check:
            return runCheck(options: options)
        }
    }

    private static let usageText = """
        Usage: vestrac <command> [options]

        Commands:
          check [--lib <file.vst>]... <file.vst>...     Type- and safety-check Vestra sources
          dump-ast [--lib <file.vst>]... <file.vst>...  Parse and print AST for Vestra sources
          dump-vil [--lib <file.vst>]... <file.vst>...  Lower and print VIL CFG for Vestra sources
          version                                       Print compiler version

        Build inputs, until there is a package manifest:
          --feature <name>     Turn on `cfg.has(name)`
          --option <key=value> Give `cfg.option(key)` a value
          --release            Build the `release` profile
          --package-root <dir> What `embedBytes` paths are relative to (default: the first file's folder)
        """

    private static func loadAndParse(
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

    private static func runDumpAST(options: DriverOptions) -> Int32 {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let paths = options.libFiles + options.inputFiles
        if paths.isEmpty {
            diagnostics.error(.ioError, "no input files provided to `vestrac dump-ast`")
            fputs(diagnostics.renderAll(using: sources) + "\n", stderr)
            return 2
        }

        let asts = loadAndParse(paths: paths, sources: sources, diagnostics: diagnostics)
        if diagnostics.hasErrors {
            fputs(diagnostics.renderAll(using: sources) + "\n", stderr)
            return 1
        }

        for ast in asts {
            var printer = ASTPrinter(ast: ast)
            print(printer.printFile(), terminator: "")
        }
        return 0
    }

    private static func runCheck(options: DriverOptions) -> Int32 {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()

        if options.inputFiles.isEmpty {
            diagnostics.error(.ioError, "no input files provided to `vestrac check`")
            fputs(diagnostics.renderAll(using: sources) + "\n", stderr)
            return 2
        }

        let libASTs = loadAndParse(
            paths: options.libFiles,
            sources: sources,
            diagnostics: diagnostics
        )
        let inputASTs = loadAndParse(
            paths: options.inputFiles,
            sources: sources,
            diagnostics: diagnostics
        )

        if diagnostics.hasErrors {
            fputs(diagnostics.renderAll(using: sources) + "\n", stderr)
            return 1
        }

        let status = analyze(libASTs: libASTs, inputASTs: inputASTs, build: options.build, diagnostics: diagnostics)
        Attributes.reportUnknown(in: libASTs + inputASTs, to: diagnostics)
        diagnostics.flushDeferred()

        if diagnostics.hasErrors {
            fputs(diagnostics.renderAll(using: sources) + "\n", stderr)
            return 1
        }

        // Warnings, which do not fail the check.
        if !diagnostics.diagnostics.isEmpty {
            fputs(diagnostics.renderAll(using: sources) + "\n", stderr)
        }
        return status
    }

    /// The passes after parsing. Each runs only if the ones before it found no error.
    private static func analyze(libASTs: [SourceFileAST], inputASTs: [SourceFileAST], build: BuildInputs, diagnostics: DiagnosticEngine) -> Int32 {
        let checker = TypeChecker(diagnostics: diagnostics)
        checker.build = build
        let typed = checker.check(libFiles: libASTs, sourceFiles: inputASTs)
        if diagnostics.hasErrors { return 1 }

        let comptime = ComptimeEvaluator(program: typed, diagnostics: diagnostics)
        _ = comptime.runAll()
        if diagnostics.hasErrors { return 1 }

        let vilBuilder = VILBuilder(program: typed, diagnostics: diagnostics)
        let vilFunctions = vilBuilder.buildAll()
        let verifier = VILVerifier(program: typed, diagnostics: diagnostics)
        verifier.verifyAll(vilFunctions)
        return diagnostics.hasErrors ? 1 : 0
    }

    private static func runDumpVIL(options: DriverOptions) -> Int32 {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()

        if options.inputFiles.isEmpty {
            diagnostics.error(.ioError, "no input files provided to `vestrac dump-vil`")
            fputs(diagnostics.renderAll(using: sources) + "\n", stderr)
            return 2
        }

        let libASTs = loadAndParse(paths: options.libFiles, sources: sources, diagnostics: diagnostics)
        let inputASTs = loadAndParse(paths: options.inputFiles, sources: sources, diagnostics: diagnostics)
        if diagnostics.hasErrors {
            fputs(diagnostics.renderAll(using: sources) + "\n", stderr)
            return 1
        }

        let checker = TypeChecker(diagnostics: diagnostics)
        checker.build = options.build
        let typed = checker.check(libFiles: libASTs, sourceFiles: inputASTs)
        if diagnostics.hasErrors {
            fputs(diagnostics.renderAll(using: sources) + "\n", stderr)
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
