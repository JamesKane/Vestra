import Foundation
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
import VestraVIL

/// One configuration that a branch is checked against (SPEC §10).
private struct Configuration: Hashable {
    let target: String
    let package: PackageConfig
    let profile: String

    func describe() -> String {
        var parts = [target, profile]
        parts += package.features.sorted().map { "feature \($0)" }
        parts += package.options.sorted { $0.key < $1.key }.map { "\($0.key)=\($0.value)" }
        return parts.joined(separator: ", ")
    }
}

/// A package build: its files, checked for the active target, and every branch
/// that `cfg` leaves out checked once under a configuration that takes it.
struct ManifestCheck {
    let graph: PackageGraph
    let asts: [SourceFileAST]
    let libraries: Set<FileID>
    let packageOfFile: [FileID: String]
    let profile: String

    /// What the build itself is checked with.
    var activeInputs: BuildInputs { inputs(nil) }

    private func inputs(_ configuration: Configuration?) -> BuildInputs {
        var build = BuildInputs()
        build.profile = configuration?.profile ?? profile
        for (file, name) in packageOfFile {
            var config = graph.packages[name]!.config
            if let configuration, configuration.package.name == name { config = configuration.package }
            build.packages[file] = config
        }
        build.noFloat = graph.root.noFloat
        build.opensImages = graph.hasImagePackage
        build.systems = graph.packages.keys.sorted().flatMap { name in
            graph.packages[name]!.targets.compactMap { graph.targets[$0]?.osName } + graph.packages[name]!.systems
        }
        return build
    }

    private func checker(_ target: TargetConfig, _ build: BuildInputs, _ diagnostics: DiagnosticEngine) -> TypeChecker {
        let checker = TypeChecker(diagnostics: diagnostics, target: target)
        checker.build = build
        return checker
    }

    /// The innermost branch around `span`, by its index.
    private func branch(around span: SourceSpan?, in branches: [(CfgBranch, SourceFileAST)]) -> Int? {
        guard let span else { return nil }
        return branches.indices.filter { branches[$0].0.contains(span) }
            .min { branches[$0].0.span.end - branches[$0].0.span.start < branches[$1].0.span.end - branches[$1].0.span.start }
    }

    /// The first configuration that takes the branch, in the order §10 gives.
    private func configuration(for branch: CfgBranch, in ast: SourceFileAST, active: String) -> Configuration? {
        let package = graph.packages[packageOfFile[ast.fileID]!]!
        var mentionedFeatures: Set<String> = [], mentionedOptions: Set<String> = [], mentionsProfile = false
        let guards: [ExprID] = branch.terms.map { term in
            switch term {
            case .gate(let expr, _): return expr
            case .arm(let scrutinee, _, _): return scrutinee
            }
        }
        for expr in guards {
            let within = ast.arena[expr].span
            for node in ast.arena.exprs where within.start <= node.span.start && node.span.end <= within.end {
                if case .member(let base, let name) = node.kind, case .ident("cfg") = ast.arena[base].kind, name == "profile" {
                    mentionsProfile = true
                }
                guard case .call(let callee, let args) = node.kind, args.count == 1,
                      case .member(let base, let member) = ast.arena[callee].kind, case .ident("cfg") = ast.arena[base].kind,
                      case .stringLiteral(let raw) = ast.arena[args[0].expr].kind else { continue }
                let name = String(raw.dropFirst().dropLast())
                if member == "has" { mentionedFeatures.insert(name) }
                if member == "option" { mentionedOptions.insert(name) }
            }
        }

        // The first-listed varies slowest.
        var choices: [(PackageConfig, String)] = [(package.config, profile)]
        for feature in package.config.declaredFeatures where mentionedFeatures.contains(feature) {
            choices = choices.flatMap { config, profile in
                [false, true].map { on in
                    var next = config
                    if on { next.features.insert(feature) } else { next.features.remove(feature) }
                    return (next, profile)
                }
            }
        }
        for option in package.config.declaredOptions where mentionedOptions.contains(option.name) {
            choices = choices.flatMap { config, profile in
                option.values.map { value in
                    var next = config
                    next.options[option.name] = value
                    return (next, profile)
                }
            }
        }
        if mentionsProfile {
            choices = choices.flatMap { config, _ in ["debug", "release"].map { (config, $0) } }
        }

        for target in [active] + package.targets.filter({ $0 != active }) {
            guard let config = graph.targets[target] else { continue }
            for (packageConfig, profile) in choices {
                let candidate = Configuration(target: target, package: packageConfig, profile: profile)
                if checker(config, inputs(candidate), DiagnosticEngine()).takes(branch, in: ast) { return candidate }
            }
        }
        return nil
    }

    /// `cfg.has` and `cfg.option` name what their own package declares, wherever
    /// they stand (§13.2).
    func checkNames(into diagnostics: DiagnosticEngine) {
        for ast in asts where !ast.isInterface {
            let package = graph.packages[packageOfFile[ast.fileID]!]!.config
            let known: Set<String> = Set(["macos", "linux", "windows", "freestanding", "uefi"]
                + graph.packages[packageOfFile[ast.fileID]!]!.targets.compactMap { graph.targets[$0]?.osName })
            for node in ast.arena.exprs {
                if case .binary(let op, let lhs, let rhs) = node.kind, op == .eq || op == .neq {
                    for (field, other) in [(lhs, rhs), (rhs, lhs)] {
                        if case .member(let base, "os") = ast.arena[field].kind, case .ident("cfg") = ast.arena[base].kind,
                           case .implicitMember(let name) = ast.arena[other].kind, !known.contains(name) {
                            diagnostics.error(.noMember, "`.\(name)` is the system of no target the compiler knows or the package lists (§13.2)", at: node.span)
                        }
                    }
                }
                // A comparison with a value the option does not have (§13.2).
                func optionValues(_ expr: ExprID) -> (name: String, values: [String])? {
                    guard case .call(let callee, let args) = ast.arena[expr].kind, args.count == 1,
                          case .member(let base, "option") = ast.arena[callee].kind, case .ident("cfg") = ast.arena[base].kind,
                          case .stringLiteral(let raw) = ast.arena[args[0].expr].kind else { return nil }
                    return package.declaredOptions.first { $0.name == String(raw.dropFirst().dropLast()) }
                }
                func checkValue(_ raw: String, of option: (name: String, values: [String]), at span: SourceSpan) {
                    let value = String(raw.dropFirst().dropLast())
                    if !option.values.contains(value) {
                        diagnostics.error(.typeMismatch, "option `\(option.name)` has no value `\(value)` (§13.2)", at: span)
                    }
                }
                if case .binary(let op, let lhs, let rhs) = node.kind, op == .eq || op == .neq {
                    for (side, other) in [(lhs, rhs), (rhs, lhs)] {
                        if let option = optionValues(side), case .stringLiteral(let raw) = ast.arena[other].kind {
                            checkValue(raw, of: option, at: ast.arena[other].span)
                        }
                    }
                }
                if case .match(_, let scrutinee, let arms) = node.kind, let option = optionValues(scrutinee) {
                    for pattern in arms.flatMap(\.patterns) {
                        if case .stringLiteral(let raw) = ast.arena[pattern].kind {
                            checkValue(raw, of: option, at: ast.arena[pattern].span)
                        }
                    }
                }
                guard case .call(let callee, let args) = node.kind, args.count == 1,
                      case .member(let base, let member) = ast.arena[callee].kind, case .ident("cfg") = ast.arena[base].kind,
                      case .stringLiteral(let raw) = ast.arena[args[0].expr].kind else { continue }
                let name = String(raw.dropFirst().dropLast())
                if member == "has" && !package.declaredFeatures.contains(name) {
                    diagnostics.error(.noMember, "package `\(package.name)` declares no feature `\(name)` (§13.2)", at: node.span)
                }
                if member == "option" && !package.declaredOptions.contains(where: { $0.name == name }) {
                    diagnostics.error(.noMember, "package `\(package.name)` declares no option `\(name)` (§13.2)", at: node.span)
                }
            }
        }
    }

    /// Checks for one active target, and returns that build's program.
    @discardableResult
    func run(target name: String, into diagnostics: DiagnosticEngine) -> TypedProgram? {
        let target = graph.targets[name]!
        let branches = asts.filter { graph.packages[packageOfFile[$0.fileID]!]!.interfaceFolder == nil }.flatMap { ast in CfgBranch.collect(ast).map { ($0, ast) } }
        let active = checker(target, inputs(nil), DiagnosticEngine())
        let inactive = Set(branches.indices.filter { !active.takes(branches[$0].0, in: branches[$0].1) })

        var groups: [Configuration: Set<Int>] = [:]
        var order: [Configuration] = []
        for index in inactive.sorted() {
            let (branch, ast) = branches[index]
            guard let chosen = configuration(for: branch, in: ast, active: name) else {
                diagnostics.error(.typeMismatch, "no configuration that this package lists takes this branch, so it could never be built (§10)", at: branch.span)
                continue
            }
            if groups[chosen] == nil { order.append(chosen) }
            groups[chosen, default: []].insert(index)
        }

        // The build itself, without what is said of the branches left out.
        var said: Set<String> = []
        let typed = pass(target, inputs(nil), into: diagnostics, lower: true) { one in
            said.insert(one.message)
            return branch(around: one.primarySpan, in: branches).map { !inactive.contains($0) } ?? true
        }
        if let typed { checkImages(typed, target: name, into: diagnostics) }

        for configuration in order {
            let group = groups[configuration]!
            let found = DiagnosticEngine()
            _ = pass(graph.targets[configuration.target]!, inputs(configuration), into: found, lower: false) { one in
                // What the branch causes may be reported elsewhere: in what it calls, or
                // on the declaration that it repeats.
                if ([one.primarySpan] + one.labels.map(\.span)).contains(where: { span in
                    branch(around: span, in: branches).map { group.contains($0) } ?? false
                }) { return true }
                return !said.contains(one.message) && (one.primarySpan == nil || one.tag == .duplicateMember
                    || one.message.hasPrefix("duplicate ") || one.message.hasPrefix("a second member")
                    || one.message.contains("there is no overloading"))
            }
            for one in found.diagnostics {
                diagnostics.emit(Diagnostic(
                    severity: one.severity, tag: one.tag, message: "\(one.message) (configuration: \(configuration.describe()))",
                    primarySpan: one.primarySpan, labels: one.labels))
            }
        }
        return typed
    }

    /// The passes, keeping only the diagnostics that `wanted` picks.
    func pass(
        _ target: TargetConfig, _ build: BuildInputs, into diagnostics: DiagnosticEngine, lower: Bool,
        wanted: (Diagnostic) -> Bool
    ) -> TypedProgram? {
        let found = DiagnosticEngine()
        func keep() -> Bool {
            found.flushDeferred()
            let kept = found.diagnostics.filter(wanted)
            found.removeAll()
            for one in kept { diagnostics.emit(one) }
            return !kept.contains { $0.severity == .error }
        }
        let typed = checkProgram(
            libFiles: asts.filter { libraries.contains($0.fileID) }, sourceFiles: asts.filter { !libraries.contains($0.fileID) },
            diagnostics: found, target: target, build: build)
        guard keep() else { return nil }
        _ = ComptimeEvaluator(program: typed, diagnostics: found).runAll()
        guard keep() else { return nil }
        if lower {
            let functions = VILBuilder(program: typed, diagnostics: found).buildAll()
            let verifier = VILVerifier(program: typed, diagnostics: found)
            verifier.stackFactor = graph.root.stackFactors[build.profile] ?? 1
            verifier.verifyAll(functions)
            guard keep() else { return nil }
            Driver.checkInstances(of: typed, into: found)
            guard keep() else { return nil }
        }
        return typed
    }

    /// What `[[image]]` says of the program (§13.2).
    private func checkImages(_ program: TypedProgram, target: String, into diagnostics: DiagnosticEngine) {
        let handlers: [FuncSymbol] = program.symbols.symbols.compactMap {
            if case .func(let f) = $0, f.attributes.contains(where: { $0.name == "panic_handler" }) { return f }
            return nil
        }
        // How a program starts, ends and loads is known for these systems alone.
        let hosted = TargetConfig.knownSystems.contains(graph.targets[target]!.osName)
        for image in graph.root.images where (image.targets?.contains(target) ?? true) {
            func error(_ message: String) {
                diagnostics.error(.typeMismatch, "image `\(image.name)`: \(message)", at: image.span)
            }
            let isSystem = graph.isSystem(image, target), isLoaded = graph.isLoaded(image, target)
            if image.kind == "program" && !image.exports.isEmpty && !isSystem && image.main == nil {
                error("`exports` is for a `library`, a program with `main` or the image of a system (§13.2)")
            }
            for name in image.entries where graph.packages[name] == nil {
                error("`entries` names `\(name)`, which is not linked into it (§13.4)")
            }
            for name in image.exports where graph.packages[name] == nil {
                error("`exports` names `\(name)`, which is not linked into it (§13.1)")
            }
            if graph.targets[target]!.system != nil {
                if image.panic == "abort" { error("`panic = \"abort\"` needs a system the compiler knows (§13.2)") }
                if !isLoaded {
                    if image.main != nil { error("it has an `entry`, and so no `main` (§13.3)") }
                    if image.usesLibraries {
                        error("neither the image of a system nor a program that stands alone has `uses` or `c-libraries` (§13.3)")
                    }
                } else {
                    if image.kind == "c-library" {
                        diagnostics.warning(
                            .unimplemented, "image `\(image.name)`: a `c-library` for the system of `\(target)` is not built yet (§13.3); its packages are only checked",
                            at: image.span)
                    }
                    if image.kind != "c-library" {
                        if image.panic != nil { error("the system has the `@panic_handler`, so it has no `panic` (§13.3)") }
                        // What the system exports comes from there.
                        let exported = graph.systems[target]?.image.exports ?? []
                        for handler in handlers where !exported.contains(packageOfFile[handler.declFileID] ?? "") {
                            diagnostics.error(
                                .typeMismatch, "image `\(image.name)`: the system has the `@panic_handler`, and this is another (§13.3)",
                                at: handler.span)
                        }
                    }
                }
            } else if !hosted {
                if image.kind != "program" { error("the kind `\(image.kind)` needs a system the compiler knows (§13.2)") }
                if image.panic == "abort" { error("`panic = \"abort\"` needs a system the compiler knows (§13.2)") }
                if image.main != nil || image.usesLibraries { error("`main`, `uses` and `c-libraries` need a system the compiler knows (§13.2)") }
            }
            checkUses(image, target: target, error)
            if image.kind == "c-library" && program.symbols.symbols.contains(where: {
                if case .staticVar(let s) = $0 { return s.isThreadLocal }
                return false
            }) {
                error("no package linked into a `c-library` declares a `@thread_local`, since it may be loaded when threads run already (§13)")
            }
            if graph.targets[target]!.isUEFI && image.kind == "program" {
                checkUEFI(image, program, error, into: diagnostics)
            }
            // A `uefi` target's are refused with the rest of what it is, below.
            if !graph.targets[target]!.threadLocal && !graph.targets[target]!.isUEFI {
                for case .staticVar(let s) in program.symbols.symbols where s.isThreadLocal {
                    diagnostics.error(.typeMismatch, "the target `\(target)` has no thread-local storage (§13.2)", at: s.span)
                }
            }
            if image.pie {
                if graph.targets[target]!.isUEFI { error("`pie` is not for a `uefi` target, whose images the firmware relocates (§13.2)") }
                if image.entry == nil || image.kind != "program" || hosted { error("`pie` is for an image with an `entry` (§13.2)") }
                if graph.targets[target]!.pointerBits != 64 { error("`pie` needs a 64-bit target (§13.2)") }
                for symbol in program.symbols.symbols {
                    switch symbol {
                    case .func(let f) where f.isForeign && f.attributes.contains { $0.name == "weak" }:
                        diagnostics.error(.typeMismatch, "`\(f.name)` is `@weak`: whether it is there could not be known in a `pie` image (§13.2)", at: f.span)
                    case .staticVar(let s) where s.isExtern && s.isWeak:
                        diagnostics.error(.typeMismatch, "`\(s.name)` is `@weak`: whether it is there could not be known in a `pie` image (§13.2)", at: s.span)
                    default: break
                    }
                }
            }
            guard image.kind != "library" && image.kind != "loadable" else { continue }
            if isLoaded && image.kind == "program" {
                if let main = image.main { checkMain(main, program, error) } else {
                    error("a program here has `main`, or an `entry` if it stands alone (§13.3)")
                }
                continue
            }
            let total = handlers.count + (image.panic == nil ? 0 : 1)
            if total != 1 {
                error("a program has exactly one `@panic_handler`, its own or the one `panic` chooses, and this has \(total) (§9)")
            }
            guard image.kind == "program" else { continue }
            if !hosted {
                if image.entry == nil { error("a program here has `entry` (§13.2)") }
                continue
            }
            guard let main = image.main, image.entry == nil else {
                error("a program under an operating system has `main`, not `entry` (§13.2)")
                continue
            }
            checkMain(main, program, error)
        }
    }

    /// The libraries and the copies that an image names (§13.2).
    private func checkUses(_ image: Image, target: String, _ error: (String) -> Void) {
        let hasInterfaces = graph.packages.values.contains { $0.interfaceFolder != nil }
        if hasInterfaces && (image.entry != nil || image.kind == "c-library") {
            error("a dependency given by its `interface` is for a `library`, a `loadable` image, or a `program` with `main` (§13.3)")
        }
        for name in image.uses {
            let found = Images.library(name, in: graph, from: graph.root, target: target)
            if found.isEmpty {
                error("`uses` names `\(name)`, which is no image of this package or of one it depends on for `\(target)` (§13.2)")
            } else if !found.contains(where: { $0.1.kind == "library" }) {
                error("`uses` names `\(name)`, which is not a `library` (§13.2)")
            } else if found.count > 1 {
                error("`uses` names `\(name)`, and more than one package has an image of that name (§13.2)")
            }
            if image.cLibraries.contains(name) { error("two libraries named `\(name)` cannot be loaded (§13.3)") }
        }
        for name in image.copies where graph.packages[name] == nil {
            error("`copies` names `\(name)`, which is not linked into it (§13.1)")
        }
    }

    /// What the first argument of an attribute says, if it is a string.
    private func written(_ attribute: Attribute, in file: FileID) -> String? {
        guard let argument = attribute.args.first, let ast = asts.first(where: { $0.fileID == file }),
              case .stringLiteral(let text) = ast.arena[argument.expr].kind else { return nil }
        return text.trimmingCharacters(in: ["\""])
    }

    /// What a UEFI application is (§13.2).
    private func checkUEFI(
        _ image: Image, _ program: TypedProgram, _ error: (String) -> Void, into diagnostics: DiagnosticEngine
    ) {
        if image.linkerScript != nil { error("a `uefi` target takes no `linker-script` (§13.2)") }
        // The functions that are linked as the entry, and those of that name
        // that are not linked by it.
        var entries: [FuncSymbol] = [], unmarked: [FuncSymbol] = []
        for symbol in program.symbols.symbols {
            switch symbol {
            case .func(let f):
                let renamed = f.attributes.first { $0.name == "symbol" }.flatMap { written($0, in: f.declFileID) }
                let external = f.attributes.contains { $0.name == "extern" }
                if (renamed ?? f.name) == image.entry && (external || renamed != nil) {
                    entries.append(f)
                } else if f.name == image.entry && f.ownerType == nil {
                    unmarked.append(f)
                }
            case .staticVar(let s):
                if s.isThreadLocal {
                    diagnostics.error(.typeMismatch, "a `uefi` target has no thread-local storage (§13.2)", at: s.span)
                }
            default: break
            }
        }
        // The linker would take any symbol of the name, data included.
        for ast in asts {
            for node in ast.arena.decls {
                guard case .static(let d) = node.kind, let renamed = d.attributes.first(where: { $0.name == "symbol" }),
                      written(renamed, in: ast.fileID) == image.entry else { continue }
                diagnostics.error(
                    .typeMismatch, "the entry of a UEFI application is a function, and `\(d.name)` is a `static` (§13.2)", at: node.span)
            }
        }
        for f in entries.isEmpty ? unmarked : entries {
                let external = f.attributes.first { $0.name == "extern" }
                let pointers = f.params.count == 2 && f.params.allSatisfy {
                    if case .nominal(let sym, _) = program.types[$0.type] {
                        return sym == program.symbols.ptrSym || sym == program.symbols.mutPtrSym
                    }
                    return false
                }
                let status: Bool = if case .primitive(.uint) = program.types[f.returnType] { true } else { false }
                if external.flatMap({ written($0, in: f.declFileID) }) != "efiapi" || !pointers || !status {
                    diagnostics.error(
                        .typeMismatch,
                        "the entry of a UEFI application is `@extern(\"efiapi\")`, takes two pointers and returns a `UInt` (§13.2)",
                        at: f.span)
                }
        }
    }

    private func checkMain(_ main: String, _ program: TypedProgram, _ error: (String) -> Void) {
        let parts = main.split(separator: ".").map(String.init)
        if parts.first != graph.root.config.name { error("`main` is in the package being built (§13.2)") }
        guard parts.count >= 2, let module = program.symbols.findModule(fullName: parts.dropLast().joined(separator: ".")),
              let symbol = program.symbols[module].members[parts.last!], case .func(let f) = program.symbols[symbol] else {
            error("there is no function `\(main)` (§13.2)")
            return
        }
        let int32 = program.types.intern(.primitive(.int32))
        if !f.params.isEmpty || !f.capabilities.isEmpty || f.throwsType != nil
            || !(f.returnType == program.types.unitType || f.returnType == int32) || !f.genericParams.isEmpty {
            error("`\(main)` has no parameters, no row and no `throws`, and returns `Unit` or `Int32` (§13.2)")
        }
    }
}
