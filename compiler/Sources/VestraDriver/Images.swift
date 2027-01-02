import Foundation
import VestraCore
import VestraDiagnostics
import VestraLLVM
import VestraMIR
import VestraSema
import VestraSyntax

/// The images of a build that share packages (SPEC §13.1): which package is in
/// which of them, the interface of each that one offers, and every image
/// checked with the interfaces of the others and none of their sources.
final class Images {
    /// One image, checked and ready to be compiled.
    struct Part {
        var image: Image
        var package: Package
        var isSystem = false
        var typed: TypedProgram
        var files: [FileID] = []
        /// What a panic calls a file (§9).
        var names: [FileID: String] = [:]
        var exports = MIRLowering.Exports()
        /// What it offers, with the packages that it copies.
        var offered: [String: PackageInterface] = [:]
        /// What it was compiled against.
        var read: [String: PackageInterface] = [:]
        /// Every package that is loaded with it, its own ones too, by image.
        var homes: [String: String] = [:]
        var copies: Set<String> = []
        /// The libraries it names, and the folder of one that was built before.
        var libraries: [(name: String, folder: String?)] = []
        var stackFactor: UInt64 = 1
    }

    let graph: PackageGraph
    let target: String
    let profile: String
    let sources: SourceManager
    let diagnostics: DiagnosticEngine
    private var parsed: [String: SourceFileAST] = [:]
    private var made: [String: Part?] = [:]
    private var open: [String] = []
    /// In the order they have to be linked.
    private(set) var order: [Part] = []
    private var outer: Images?

    init(graph: PackageGraph, target: String, profile: String, asts: [(path: String, ast: SourceFileAST)], sources: SourceManager, diagnostics: DiagnosticEngine) {
        self.graph = graph
        self.target = target
        self.profile = profile
        self.sources = sources
        self.diagnostics = diagnostics
        for one in asts { parsed[one.path] = one.ast }
    }

    private func error(_ message: String, at span: SourceSpan?) { diagnostics.error(.typeMismatch, message, at: span) }

    private var targetDescription: String {
        let config = graph.targets[target]!
        return [
            target, config.triple, config.osName, config.cpu ?? "generic", "guard \(config.guardSize.map(String.init) ?? "default")",
            "thread-local \(config.threadLocal)", "reserve \(FiberRuntime.reserve)", "system \(config.system?.image ?? "none")",
        ].joined(separator: ", ")
    }

    /// Whether this image is built here, and not by the way of a program that is
    /// one image.
    static func shares(_ image: Image, in graph: PackageGraph, target: String) -> Bool {
        if image.kind == "c-library" { return false }
        return image.kind == "library" || !image.uses.isEmpty || graph.isLoaded(image, target) || graph.isSystem(image, target)
            || image.kind == "program" && graph.packages.values.contains { $0.interfaceFolder != nil }
    }

    /// The image that `uses` names: of this manifest, or of a dependency's.
    static func library(_ name: String, in graph: PackageGraph, from package: Package, target: String) -> [(Package, Image)] {
        func named(_ package: Package) -> [(Package, Image)] {
            package.images.filter { $0.name == name && ($0.targets ?? package.targets).contains(target) || $0.name == name && $0.targets == nil }
                .map { (package, $0) }
        }
        let own = named(package)
        if !own.isEmpty { return own }
        return graph.packages.keys.sorted().filter { $0 != package.config.name }.flatMap { named(graph.packages[$0]!) }
    }

    /// The image with what it needs, or `nil` if something is in error.
    func part(_ image: Image, of package: Package) -> Part? {
        let key = "\(package.config.name)/\(image.name)"
        if let known = made[key] { return known }
        if open.contains(key) {
            error("image `\(image.name)`: libraries may not use each other in a circle, as each is built against the interface of the other (§13.1)", at: image.span)
            return nil
        }
        open.append(key)
        let found = make(image, of: package)
        open.removeLast()
        made[key] = .some(found)
        if let found { order.append(found) }
        return found
    }

    private func make(_ image: Image, of package: Package) -> Part? {
        func refuse(_ message: String) { error("image `\(image.name)`: \(message)", at: image.span) }
        let isSystem = graph.isSystem(image, target)
        var used: [(part: Part, isSystem: Bool)] = []
        for name in image.uses {
            guard let (home, library) = Self.library(name, in: graph, from: package, target: target).first(where: { $0.1.kind == "library" }) else { return nil }
            guard let found = part(library, of: home) else { return nil }
            used.append((found, false))
        }
        if graph.isLoaded(image, target) {
            guard let system = systemPart() else { return nil }
            used.append((system, true))
        }

        // Which packages come from where.
        var provided: [String: PackageInterface] = [:]
        var homes: [String: String] = [:]
        func join(_ others: [String: String]) -> Bool {
            for (package, home) in others.sorted(by: { $0.key < $1.key }) {
                if let other = homes[package], other != home {
                    refuse("the package `\(package)` is both in `\(other)` and in `\(home)`, and a package has one home (§13.1)")
                    return false
                }
                homes[package] = home
            }
            return true
        }
        func provide(_ one: PackageInterface) -> Bool {
            if let other = provided[one.package], other.hash != one.hash {
                refuse("two images it is loaded with were built against different interfaces of `\(one.package)` (§13.1)")
                return false
            }
            provided[one.package] = one
            return true
        }
        var copies = Set(image.copies)
        for (other, _) in used {
            guard join(other.homes) else { return nil }
            for one in other.read.values.sorted(by: { $0.package < $1.package }) + other.offered.values.sorted(by: { $0.package < $1.package }) where !one.isCopy {
                guard provide(one) else { return nil }
            }
            copies.formUnion(other.copies)
        }
        let outside = self.outside()
        guard let outside else { return nil }

        // What is linked in, and what is read.
        var contents: [String] = [], read: [String] = []
        var seen: Set<String> = []
        var fits = true
        func visit(_ name: String) {
            guard seen.insert(name).inserted else { return }
            if let one = outside[name], !one.isCopy {
                fits = fits && provide(one) && join(one.homes)
            }
            if let one = provided[name] {
                for next in one.dependencies { visit(next) }
                read.append(name)
                return
            }
            if let one = outside[name] {
                for next in one.dependencies { visit(next) }
                copies.insert(name)
                contents.append(name)
                return
            }
            guard let package = graph.packages[name] else {
                refuse("the interface of a package names `\(name)`, which is not at hand (§13.1)")
                fits = false
                return
            }
            for next in package.dependencies.map(\.name).sorted() { visit(next) }
            // One that only defines targets is in no image.
            if !package.modules.isEmpty { contents.append(name) }
        }
        // A library is what it exports, with what that needs.
        for name in image.kind == "library" ? image.exports : [package.config.name] { visit(name) }
        guard fits else { return nil }
        for name in contents where !copies.contains(name) {
            if let home = homes[name] {
                refuse("the package `\(name)` is in `\(home)`, which does not export it, and would have a second home here (§13.1)")
                return nil
            }
        }
        let isProgram = image.kind == "program"
        for name in image.exports where !contents.contains(name) {
            refuse("`exports` names `\(name)`, which comes from `\(homes[name] ?? "another image")` (§13.1)")
            return nil
        }
        for name in image.exports where copies.contains(name) {
            refuse("`\(name)` is copied, and so is not exported (§13.1)")
            return nil
        }

        // What all of them have to agree on.
        let written = graph.root.stackFactors[profile]
        var factor = package.config.name == graph.root.config.name || image.kind == "library" ? written : nil
        let elsewhere = used.filter(\.isSystem).map { ($0.part.image.name, $0.part.stackFactor) }
            + read.compactMap { provided[$0] }.map { ($0.image, $0.settings.stackFactor) }
        for (home, other) in elsewhere {
            if let factor, factor != other {
                refuse("its `stack-factor` is \(factor), and that of `\(home)` is \(other) (§13.1)")
                return nil
            }
            factor = other
        }
        for name in read {
            let one = provided[name]!
            if one.settings.compiler != PackageInterface.compiler {
                refuse("the interface of `\(name)` was written by another build of the compiler (§13.1)")
                return nil
            }
            if one.settings.target != targetDescription {
                refuse("the interface of `\(name)` is for `\(one.settings.target)`, not `\(targetDescription)` (§13.1)")
                return nil
            }
            if one.settings.noFloat != graph.root.noFloat {
                refuse("`[build] nofp` is \(graph.root.noFloat), and \(one.settings.noFloat) for `\(one.image)`, which has `\(name)` (§13.1)")
                return nil
            }
            guard agrees(one, in: contents) else { return nil }
        }

        // Every image was compiled against the same.
        for one in read.map({ provided[$0]! }) {
            for (name, hash) in one.reads.sorted(by: { $0.key < $1.key }) where provided[name].map({ $0.hash != hash }) == true {
                refuse("`\(one.image)` was built against another interface of `\(name)` than the one here (§13.1)")
                return nil
            }
        }

        let order = (read + contents).filter { provided[$0] != nil } + contents
        var seenNames: Set<String> = []
        let names = order.filter { seenNames.insert($0).inserted }
        let interfaces = provided.merging(outside.filter { contents.contains($0.key) }) { a, _ in a }
        guard let checked = check(names, interfaces, root: package.config.name, factor: factor ?? 1, lower: true, into: diagnostics) else { return nil }

        var made = Part(image: image, package: package, isSystem: isSystem, typed: checked.typed)
        made.files = checked.files.filter { !$0.ast.isInterface }.map(\.ast.fileID)
        made.names = checked.names
        made.copies = copies
        made.stackFactor = factor ?? 1
        made.read = Dictionary(uniqueKeysWithValues: read.map { ($0, provided[$0]!) })
        made.homes = homes
        for name in contents where !copies.contains(name) { made.homes[name] = image.name }
        // It names each library that it uses or was compiled against, and not the
        // system's image, which is there already (§13.3).
        let system = graph.targets[target]!.system?.image
        var libraries: [String: String?] = [:]
        for name in image.uses { libraries[name] = .some(nil) }
        for one in made.read.values where one.image != system { libraries[one.image] = .some(one.folder) }
        made.libraries = libraries.sorted { $0.key < $1.key }.map { ($0.key, $0.value) }

        guard checkHandlers(image, checked.typed, in: Set(made.files)) else { return nil }
        for name in copies.sorted() where contents.contains(name) {
            guard let one = copied(name, checked, factor: made.stackFactor) else { return nil }
            made.offered[name] = one
        }
        if !isProgram || isSystem {
            guard offer(&made, checked, provided: provided, contents: contents) else { return nil }
        }
        return made
    }

    /// Who uses a package takes it as it was built (§13.2).
    private func agrees(_ one: PackageInterface, in contents: [String]) -> Bool {
        for user in contents {
            for dependency in graph.packages[user]?.dependencies ?? [] where dependency.name == one.package {
                if let here = graph.packages[one.package]?.config.root, let there = one.root, here != there {
                    error("two packages are named `\(one.package)`: this one, and that in `\(one.image)` (§13.2)", at: dependency.span)
                    return false
                }
                if let missing = dependency.features.first(where: { !one.features.contains($0) }) {
                    error("`\(one.package)` is in `\(one.image)`, which was built without the feature `\(missing)` (§13.2)", at: dependency.span)
                    return false
                }
                if let (key, value) = dependency.options.first(where: { one.options[$0.0] != $0.1 }) {
                    error("`\(one.package)` is in `\(one.image)`, which was not built with the option `\(key)` as `\(value)` (§13.2)", at: dependency.span)
                    return false
                }
            }
        }
        return true
    }

    /// The image of the system, as the build of its own package makes it (§13.3).
    private func systemPart() -> Part? {
        guard let (package, image) = graph.systems[target] else { return nil }
        if package.config.root == graph.root.config.root { return part(image, of: graph.root) }
        if outer == nil {
            guard let loaded = PackageGraph.load(package.config.root, features: [], options: [:], sources: sources, diagnostics: diagnostics),
                  !diagnostics.hasErrors else { return nil }
            // The target may be one that only this package knows.
            guard loaded.targets[target] != nil else {
                error("the package `\(package.config.name)`, which has the system's image, does not know the target `\(target)` (§13.3)", at: image.span)
                return nil
            }
            outer = Images(graph: loaded, target: target, profile: profile, asts: [], sources: sources, diagnostics: diagnostics)
        }
        guard let image = outer!.graph.root.images.first(where: { outer!.graph.isSystem($0, target) }) else { return nil }
        return outer!.part(image, of: outer!.graph.root)
    }

    // MARK: - Interfaces that were written before

    private var readOutside: [String: PackageInterface]??

    /// The packages that are known by an interface file, with all they name.
    func outside() -> [String: PackageInterface]? {
        if let readOutside { return readOutside }
        var found: [String: PackageInterface] = [:]
        var fits = true
        func read(_ name: String, _ folder: String, _ span: SourceSpan) {
            if found[name] != nil { return }
            let path = folder + "/" + PackageInterface.fileName(name, target)
            guard let bytes = FileManager.default.contents(atPath: path) else {
                diagnostics.error(.ioError, "there is no interface of `\(name)` for `\(target)`: `\(path)` is missing (§13.2)", at: span)
                fits = false
                return
            }
            guard var one = PackageInterface([UInt8](bytes)), one.package == name else {
                error("`\(path)` is not an interface of `\(name)` that this compiler can read (§13.1)", at: span)
                fits = false
                return
            }
            one.folder = folder
            found[name] = one
            for next in one.dependencies { read(next, folder, span) }
        }
        for package in graph.packages.values.sorted(by: { $0.config.name < $1.config.name }) {
            if let folder = package.interfaceFolder { read(package.config.name, folder, package.span) }
        }
        let result = fits ? found : nil
        readOutside = .some(result)
        return result
    }

    // MARK: - Checking

    /// Puts packages that are known by an interface into a build that has the
    /// sources of all others.
    func include(_ outside: [String: PackageInterface], in graph: inout PackageGraph, _ add: (SourceFileAST, String, String) -> Void) {
        for (name, one) in outside.sorted(by: { $0.key < $1.key }) {
            var package = Package(config: one.config, span: graph.packages[name]?.span ?? graph.root.span)
            package.interfaceFolder = one.folder
            package.systems = one.systems
            graph.packages[name] = package
            for (ast, path) in files(of: name, one) { add(ast, name, path) }
        }
    }

    private struct Checked {
        var typed: TypedProgram
        var files: [(ast: SourceFileAST, package: String)]
        var names: [FileID: String]
    }

    /// The files of a package here: its sources, or its interface.
    func files(of name: String, _ interface: PackageInterface?) -> [(ast: SourceFileAST, name: String)] {
        if let interface {
            return interface.files.map { file in
                let key = "\(interface.hash)/\(file.path)"
                if let known = parsed[key] { return (known, file.path) }
                let id = sources.addFile(path: interface.isCopy ? file.path : "interface of \(file.path)", content: file.text)
                let ast = Parser.parse(file: sources.file(for: id), diagnostics: diagnostics, interface: !interface.isCopy)
                parsed[key] = ast
                return (ast, file.path)
            }
        }
        let package = graph.packages[name]!
        return package.modules.flatMap(\.files).compactMap { file in
            let path = package.config.root + "/" + file
            if parsed[path] == nil { parsed[path] = Driver.loadAndParse(paths: [path], sources: sources, diagnostics: diagnostics).first }
            return parsed[path].map { ($0, "\(name)/\(file)") }
        }
    }

    private func check(
        _ names: [String], _ interfaces: [String: PackageInterface], root: String, factor: UInt64, lower: Bool, into diagnostics: DiagnosticEngine
    ) -> Checked? {
        var here = graph
        here.packages = [:]
        var all: [(ast: SourceFileAST, package: String)] = [], called: [FileID: String] = [:]
        for name in names {
            if let one = interfaces[name] {
                var package = Package(config: one.config, span: graph.root.span)
                package.systems = one.systems
                here.packages[name] = package
            } else {
                here.packages[name] = graph.packages[name]!
            }
            for (ast, path) in files(of: name, interfaces[name]) {
                all.append((ast, name))
                called[ast.fileID] = path
            }
        }
        if self.diagnostics.hasErrors { return nil }
        here.root.stackFactors[profile] = factor
        let check = ManifestCheck(
            graph: here, asts: all.map(\.ast), libraries: Set(all.filter { $0.package != root }.map(\.ast.fileID)),
            packageOfFile: Dictionary(uniqueKeysWithValues: all.map { ($0.ast.fileID, $0.package) }), profile: profile)
        // The warnings have been given, where there are sources.
        guard let typed = check.pass(here.targets[target]!, check.activeInputs, into: diagnostics, lower: lower, wanted: { $0.severity == .error }) else { return nil }
        return Checked(typed: typed, files: all, names: called)
    }

    /// One image has the `@panic_handler`: the system's, or the program (§13.1).
    private func checkHandlers(_ image: Image, _ typed: TypedProgram, in files: Set<FileID>) -> Bool {
        if graph.isSystem(image, target) || image.kind == "program" && !graph.isLoaded(image, target) { return true }
        for case .func(let f) in typed.symbols.symbols
        where files.contains(f.declFileID) && f.attributes.contains(where: { $0.name == "panic_handler" }) {
            let who = graph.targets[target]!.system == nil ? "the program" : "the system"
            error("image `\(image.name)`: \(who) has the `@panic_handler`, and this is another (§13.1)", at: f.span)
            return false
        }
        return true
    }

    // MARK: - What an image offers

    private func settings(_ factor: UInt64) -> PackageInterface.Settings {
        .init(compiler: PackageInterface.compiler, target: targetDescription, stackFactor: factor, noFloat: graph.root.noFloat)
    }

    private func started(_ name: String, factor: UInt64) -> PackageInterface {
        let package = graph.packages[name]!
        var made = PackageInterface()
        made.package = name
        made.settings = settings(factor)
        made.profile = profile
        made.features = package.config.features
        made.options = package.config.options
        made.systems = Set(package.targets.compactMap { graph.targets[$0]?.osName }).sorted()
        made.root = package.config.root
        return made
    }

    /// A package that each image has a copy of (§13.1).
    private func copied(_ name: String, _ checked: Checked, factor: UInt64) -> PackageInterface? {
        if let one = outside()?[name] { return one }
        var made = started(name, factor: factor)
        made.dependencies = graph.packages[name]!.dependencies.map(\.name).sorted()
        var digested: [UInt8] = []
        for (ast, path) in files(of: name, nil) {
            if let found = Self.whyNotCopied(ast, checked.typed) {
                error("`\(name)` cannot be copied into several images, as it has \(found.what) (§13.1)", at: found.span)
                return nil
            }
            let source = sources.file(for: ast.fileID).bytes
            made.files.append(.init(path: path, module: ast.moduleName?.joined ?? "", text: String(decoding: source, as: UTF8.self)))
            digested += Array(path.utf8) + [0] + withUnsafeBytes(of: UInt64(source.count).littleEndian) { Array($0) } + source
        }
        made.seal(digested)
        return made
    }

    private static func whyNotCopied(_ ast: SourceFileAST, _ program: TypedProgram) -> (what: String, span: SourceSpan)? {
        let pruned = program.prunedDecls[ast.fileID] ?? []
        guard program.fileOrder.contains(ast.fileID) else { return nil }
        for node in ast.arena.decls where !pruned.contains(node.span) {
            switch node.kind {
            case .static: return ("a `static`", node.span)
            case .moduleAsm: return ("module-level `asm`", node.span)
            case .function(let f):
                if let one = f.attributes.first(where: { $0.name == "symbol" || $0.name == "section" }) { return ("a `@\(one.name)` item", node.span) }
            default: break
            }
        }
        return nil
    }

    private func offer(_ made: inout Part, _ checked: Checked, provided: [String: PackageInterface], contents: [String]) -> Bool {
        var available: [String: String] = [:]
        for (ast, package) in checked.files {
            guard let module = ast.moduleName?.joined else { continue }
            if made.image.exports.contains(package) || made.copies.contains(package) || provided[package] != nil { available[module] = package }
        }
        let before = diagnostics.errorCount
        for name in made.image.exports {
            let asts = files(of: name, nil).filter { checked.typed.fileOrder.contains($0.ast.fileID) }
            let text = InterfaceText(
                of: asts.map { ($0.ast, $0.name) }, in: checked.typed, sources: sources, diagnostics: diagnostics, package: name,
                isAvailable: { available[$0] != nil })
            var one = started(name, factor: made.stackFactor)
            one.image = made.image.name
            one.files = text.files
            one.dependencies = Set(text.reached.compactMap { available[$0] }).subtracting([name]).sorted()
            one.homes = made.homes
            one.reads = made.read.mapValues(\.hash)
            one.seal(text.digested)
            made.offered[name] = one
            made.exports.functions.formUnion(text.exports.functions)
            made.exports.statics.formUnion(text.exports.statics)
            made.exports.deinits.formUnion(text.exports.deinits)
        }
        if diagnostics.errorCount != before { return false }

        // A user has nothing else, so it has to be enough.
        var names: [String] = [], seen: Set<String> = []
        func visit(_ name: String) {
            guard seen.insert(name).inserted else { return }
            for next in (made.offered[name] ?? provided[name])?.dependencies ?? [] { visit(next) }
            names.append(name)
        }
        for name in made.image.exports { visit(name) }
        if names.isEmpty { return true }
        let found = DiagnosticEngine()
        let all = made.offered.merging(provided) { a, _ in a }
        if check(names, all, root: "", factor: made.stackFactor, lower: false, into: found) == nil {
            let first = found.diagnostics.first { $0.severity == .error }
            diagnostics.error(
                .unimplemented, "image `\(made.image.name)`: its interface cannot be compiled by a user: \(first?.message ?? "")", at: first?.primarySpan)
            return false
        }
        return true
    }
}
