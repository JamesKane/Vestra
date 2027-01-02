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
        /// The same three as an interface records, of all that is loaded with it.
        var copyHashes: [String: String] = [:]
        /// What the conformances of each copy use of a third package (§7.3).
        var copyWitnesses: [String: [String]] = [:]
        var images: [String: String] = [:]
        var symbols: [String: String] = [:]
        /// The libraries it names, and the folder of one that was built before.
        var libraries: [(name: String, folder: String?)] = []
        var stackFactor: UInt64 = 1
        /// Every interface and copy of the images that are loaded with it.
        var reaches: [String: PackageInterface] = [:]
        /// What it says of itself to the start function.
        var record = ImageRecord()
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
    /// The copied packages that a host's images bring, by image that they open.
    private var lent: [String: PackageInterface] = [:]

    init(graph: PackageGraph, target: String, profile: String, asts: [(path: String, ast: SourceFileAST)], sources: SourceManager, diagnostics: DiagnosticEngine) {
        self.graph = graph
        self.target = target
        self.profile = profile
        self.sources = sources
        self.diagnostics = diagnostics
        for one in asts { parsed[one.path] = one.ast }
    }

    func error(_ message: String, at span: SourceSpan?) { diagnostics.error(.typeMismatch, message, at: span) }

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
        // One that opens images has a record for them to be compared with (§13.4).
        if image.kind == "loadable" || image.kind == "program" && image.main != nil && (!image.exports.isEmpty || graph.hasImagePackage) { return true }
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
            let found = Self.library(name, in: graph, from: package, target: target)
            guard let (home, library) = found.first(where: { $0.1.kind == "library" }), found.count == 1 else {
                if !diagnostics.hasErrors { refuse("`uses` names `\(name)`, which is \(found.count > 1 ? "in more than one package" : "no `library` here") (§13.2)") }
                return nil
            }
            guard let found = part(library, of: home) else { return nil }
            used.append((found, false))
        }
        let isLoadable = image.kind == "loadable"
        if isLoadable {
            guard let host = hostPart(of: image) else { return nil }
            used.append((host, false))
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
        /// Takes what an image that it is loaded with records of itself and others.
        var copyHashes: [String: String] = [:], images: [String: String] = [:], symbols: [String: String] = [:]
        var copyWitnesses: [String: [String]] = [:]
        func record(_ otherCopies: [String: String], _ otherWitnesses: [String: [String]], _ otherImages: [String: String], _ otherSymbols: [String: String]) -> Bool {
            for (name, hash) in otherCopies.sorted(by: { $0.key < $1.key }) {
                if let other = copyHashes[name], other != hash {
                    refuse("two images have copies of `\(name)` that are not the same build: its source, configuration, profile or what it was compiled against differs (§13.1)")
                    return false
                }
                copyHashes[name] = hash
                let witnesses = otherWitnesses[name] ?? []
                if let other = copyWitnesses[name], let one = Set(other).symmetricDifference(witnesses).min() {
                    refuse("\(Self.conformance(one)) uses another \(Self.method(one)) in one copy of `\(name)` than in another, as only one of the two images has that of \(Self.adder(one)) (§13.1)")
                    return false
                }
                copyWitnesses[name] = witnesses
            }
            for (name, owner) in otherImages.sorted(by: { $0.key < $1.key }) {
                if let other = images[name], other != owner {
                    refuse("the packages `\(min(other, owner))` and `\(max(other, owner))` both have a library `\(name)`, and two that are loaded may not have one name (§13.3)")
                    return false
                }
                images[name] = owner
            }
            for (name, owner) in otherSymbols.sorted(by: { $0.key < $1.key }) {
                if let other = symbols[name], other != owner {
                    refuse("the symbol `\(name)` is defined both in `\(min(other, owner))` and in `\(max(other, owner))` (§12.3)")
                    return false
                }
                symbols[name] = owner
            }
            return true
        }
        var copies = Set(image.copies)
        for (other, _) in used {
            guard join(other.homes) else { return nil }
            for one in other.read.values.sorted(by: { $0.package < $1.package }) + other.offered.values.sorted(by: { $0.package < $1.package })
                + (isLoadable ? other.reaches.values.sorted { $0.package < $1.package } : []) where !one.isCopy {
                guard provide(one) else { return nil }
            }
            copies.formUnion(other.copies)
            guard record(other.copyHashes, other.copyWitnesses, other.images, other.symbols) else { return nil }
        }
        guard var outside = self.outside() else { return nil }
        lent = [:]
        if isLoadable {
            // Their text is the host's, as its interfaces name them.
            for one in used.flatMap(\.part.reaches.values) where one.isCopy && outside[one.package] == nil && !hasSource(one.package) {
                outside[one.package] = one
                lent[one.package] = one
            }
        }

        // What is linked in, and what is read.
        var contents: [String] = [], read: [String] = []
        var seen: Set<String> = []
        var fits = true
        func visit(_ name: String) {
            guard seen.insert(name).inserted else { return }
            if let one = outside[name], !one.isCopy {
                fits = fits && provide(one) && join(one.homes) && record(one.copies, one.copyWitnesses, one.images, one.symbols)
                copies.formUnion(one.copies.keys)
            }
            if let one = provided[name] {
                for next in one.dependencies { visit(next) }
                read.append(name)
                return
            }
            if let one = outside[name], !hasSource(name) {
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
            if outside[name] != nil { copies.insert(name) }
            // One that only defines targets is in no image.
            if !package.modules.isEmpty { contents.append(name) }
        }
        // A library is what it exports, with what that needs.
        // So is a `loadable` image what its entry points are in.
        for name in image.kind == "library" ? image.exports : isLoadable ? image.entries : [package.config.name] { visit(name) }
        guard fits else { return nil }
        for name in contents where !copies.contains(name) {
            if let home = homes[name] {
                refuse("the package `\(name)` is in `\(home)`, which does not export it, and would have a second home here (§13.1)")
                return nil
            }
        }
        // One that an image has a copy of and another is the home of (§13.1).
        for name in Set(copyHashes.keys).union(contents).intersection(copies).sorted() {
            if let home = homes[name] {
                refuse("the package `\(name)` is in `\(home)`, and an image has a copy of it, which would be a second home (§13.1)")
                return nil
            }
        }
        // A copy is what the host has one of (§13.4).
        if isLoadable { copies.formIntersection(copyHashes.keys) }
        for name in image.entries where !contents.contains(name) || copies.contains(name) {
            refuse("`entries` names `\(name)`, which is no package of its own, but \(homes[name].map { "in `\($0)`" } ?? "copied from the host") (§13.4)")
            return nil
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
        let elsewhere = used.filter { $0.isSystem || isLoadable }.map { ($0.part.image.name, $0.part.stackFactor) }
            + read.compactMap { provided[$0] }.map { ($0.image, $0.settings.stackFactor) }
            + contents.filter { !hasSource($0) }.compactMap { outside[$0] }.map { ($0.package, $0.settings.stackFactor) }
        for (home, other) in elsewhere {
            if let factor, factor != other {
                refuse("its `stack-factor` is \(factor), and that of `\(home)` is \(other) (§13.1)")
                return nil
            }
            factor = other
        }
        for name in read + contents.filter({ !hasSource($0) && outside[$0] != nil }) {
            let one = provided[name] ?? outside[name]!
            if one.settings.compiler != PackageInterface.compiler {
                refuse("the interface of `\(name)` was written by another build of the compiler (§13.1)")
                return nil
            }
            if one.settings.target != targetDescription {
                refuse("the interface of `\(name)` is for `\(one.settings.target)`, not `\(targetDescription)` (§13.1)")
                return nil
            }
            if one.settings.noFloat != graph.root.noFloat {
                refuse("`[build] nofp` is \(graph.root.noFloat), and \(one.settings.noFloat) for `\(one.isCopy ? "the copied package" : one.image)`, which has `\(name)` (§13.1)")
                return nil
            }
            guard agrees(one, in: contents) else { return nil }
        }

        // Every image was compiled against the same.
        var against: [String: String] = [:]
        for one in read.map({ provided[$0]! }) {
            for (name, hash) in one.reads.sorted(by: { $0.key < $1.key }) {
                if let other = provided[name]?.hash ?? against[name], other != hash {
                    refuse("`\(one.image)` was built against another interface of `\(name)` than the one here (§13.1)")
                    return nil
                }
                against[name] = hash
            }
        }

        let order = (read + contents).filter { provided[$0] != nil } + contents
        var seenNames: Set<String> = []
        let names = order.filter { seenNames.insert($0).inserted }
        let interfaces = provided.merging(outside.filter { contents.contains($0.key) && !hasSource($0.key) }) { a, _ in a }
        guard let checked = check(names, interfaces, root: package.config.name, factor: factor ?? 1, lower: true, starts: image.main != nil, into: diagnostics) else { return nil }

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

        made.reaches = made.read
        for (other, _) in used { made.reaches.merge(other.reaches) { a, _ in a } }
        if isLoadable {
            // It is bound by records, and nothing by the name of a library.
            made.libraries = []
            guard checkLoadable(image, checked, own: Set(contents).subtracting(copies)) else { return nil }
        }
        guard checkHandlers(image, checked.typed, in: Set(made.files)) else { return nil }
        guard checkHidden(checked, in: Set(made.files), provided), checkWitnesses(image, checked, provided, loaded: Set(names)) else { return nil }
        made.copyHashes = copyHashes
        made.copyWitnesses = copyWitnesses
        made.images = images
        made.symbols = symbols
        if !isProgram && !isLoadable || isSystem {
            guard record([:], [:], [image.name: package.config.name], [:]) else { return nil }
            made.images = images
        }
        guard offer(&made, checked, provided: provided, contents: contents, offers: !isLoadable) else { return nil }
        made.reaches.merge(made.offered) { a, _ in a }
        made.record = describe(made, checked, contents: contents)
        if isLoadable { addEntryPoints(&made, checked, own: Set(contents).subtracting(made.copies)) }
        return made
    }

    /// Whether the source of a package is at hand, and not an interface alone.
    func hasSource(_ name: String) -> Bool {
        graph.packages[name].map { $0.interfaceFolder == nil && !$0.modules.isEmpty } ?? false
    }

    /// A method that an interface leaves out may be what a conformance here would
    /// use (§7.3). Taking the default in its place would not be seen (§13.1).
    private func checkHidden(_ checked: Checked, in files: Set<FileID>, _ provided: [String: PackageInterface]) -> Bool {
        let program = checked.typed
        let hidden = Set(provided.values.flatMap(\.hidden))
        var added: [String: String] = [:]
        for one in provided.values.flatMap(\.added) {
            let parts = one.split(separator: " ").map(String.init)
            if parts.count == 3 { added["\(parts[0]) \(parts[1])"] = parts[2] }
        }
        if hidden.isEmpty && added.isEmpty { return true }
        var found: [(message: String, span: SourceSpan)] = []
        for (key, info) in program.symbols.conformances where files.contains(info.declFileID) {
            let target = InterfaceText.name(of: key.target, in: program)
            for name in InterfaceText.requirements(key, in: program).sorted()
            where InterfaceText.witness(of: name, key, info, in: program) == nil {
                if let package = added["\(target) \(name)"], !hidden.contains("\(target) \(name)") {
                    found.append((
                        "the package `\(package)`, which is loaded with this, adds a method `\(name)` to `\(target)` for `\(program.symbols.name(of: key.protocolSym))`: import it, so that it is used here too (§13.1)",
                        info.span))
                }
                if !hidden.contains("\(target) \(name)") { continue }
                found.append((
                    "`\(target)` has a method `\(name)` for `\(program.symbols.name(of: key.protocolSym))`, which is not in the interface of its package, as it is not `public` (§13.1)",
                    info.span))
            }
        }
        for one in found.sorted(by: { ($0.span.start, $0.message) < ($1.span.start, $1.message) }) { error(one.message, at: one.span) }
        return found.isEmpty
    }

    /// The methods that one package adds to a type of another, and the conformances
    /// that use one which is neither of the type's package nor of their own. Who
    /// does not have that package would see another conformance.
    private func additions(_ checked: Checked) -> (added: Set<String>, witnesses: Set<String>) {
        let program = checked.typed, symbols = program.symbols
        let packages = Dictionary(checked.files.map { ($0.ast.fileID, $0.package) }) { a, _ in a }
        func package(_ symbol: SymbolID) -> String? { program.symbolDecls[symbol].flatMap { packages[$0.0] } }
        var added: Set<String> = [], witnesses: Set<String> = []
        for (file, declared) in program.declSymbols {
            guard let here = packages[file] else { continue }
            for id in declared.values {
                guard case .func(let f) = symbols[id], let owner = f.ownerType, let name = InterfaceText.name(ofMethod: id, in: program) else { continue }
                if package(owner) != here { added.insert("\(name) \(here)") }
            }
        }
        for (key, info) in symbols.conformances {
            guard let here = packages[info.declFileID] else { continue }
            var type: String? = nil
            if case .nominal(let symbol) = key.target { type = package(symbol) }
            for name in InterfaceText.requirements(key, in: program) {
                guard let method = InterfaceText.witness(of: name, key, info, in: program), let from = package(method), from != here, from != type else { continue }
                var proto = symbols.name(of: key.protocolSym)
                if let declared = package(key.protocolSym) { proto = "\(declared):\(proto)" }
                witnesses.insert("\(here) \(InterfaceText.name(of: key.target, in: program)) \(proto) \(name) \(from)")
            }
        }
        return (added, witnesses)
    }

    /// The parts of a witness, to be read.
    private static func conformance(_ witness: String) -> String {
        let parts = witness.split(separator: " ")
        return "the conformance of `\(parts[1])` to `\(parts[2].split(separator: ":").last!)`"
    }
    private static func method(_ witness: String) -> String { "`\(witness.split(separator: " ")[3])`" }
    private static func adder(_ witness: String) -> String { "`\(witness.split(separator: " ")[4])`" }

    /// Every conformance uses the same methods here as where its package was
    /// compiled (§7.3, §13.1).
    private func checkWitnesses(_ image: Image, _ checked: Checked, _ provided: [String: PackageInterface], loaded: Set<String>) -> Bool {
        let here = additions(checked).witnesses
        func of(_ package: String, _ all: some Sequence<String>) -> Set<String> { Set(all.filter { $0.hasPrefix(package + " ") }) }
        for one in provided.values.sorted(by: { $0.package < $1.package }) {
            for package in ([one.package] + one.copies.keys.sorted()) where loaded.contains(package) {
                guard let other = of(package, here).symmetricDifference(of(package, one.witnesses)).min() else { continue }
                error(
                    "image `\(image.name)`: \(Self.conformance(other)) would use another \(Self.method(other)) here than in `\(one.image)`, as only one of the two has that of \(Self.adder(other)) (§13.1)",
                    at: image.span)
                return false
            }
        }
        return true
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

    /// The graph that `systemPart` is of, if that is another package's.
    var systemGraph: PackageGraph? { outer?.graph }

    /// The image of the system, as the build of its own package makes it (§13.3).
    func systemPart() -> Part? {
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
        var looked: Set<String> = []
        func read(_ name: String, _ folder: String, _ span: SourceSpan) {
            guard looked.insert("\(folder)/\(name)").inserted else { return }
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
            if let other = found[name], other.hash != one.hash || other.image != one.image {
                error("the interfaces of `\(name)` in `\(other.folder!)` and in `\(folder)` are not of one build (§13.1)", at: span)
                fits = false
                return
            }
            if !one.isCopy && hasSource(name) {
                error("the source of `\(name)` is a dependency here, and its image `\(one.image)` is given by its `interface` in `\(folder)`: one of the two is meant (§13.2)", at: span)
                fits = false
                return
            }
            if found[name] == nil { found[name] = one }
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
        // A copied package may be here with its source, which is compared later.
        for (name, one) in outside.sorted(by: { $0.key < $1.key }) where !hasSource(name) {
            var package = Package(config: one.config, span: graph.packages[name]?.span ?? graph.root.span)
            package.interfaceFolder = one.folder
            package.systems = one.systems
            graph.packages[name] = package
            for (ast, path) in files(of: name, one) { add(ast, name, path) }
        }
    }

    struct Checked {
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
        _ names: [String], _ interfaces: [String: PackageInterface], root: String, factor: UInt64, lower: Bool, starts: Bool = false,
        into diagnostics: DiagnosticEngine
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
        // The check that a program makes when it starts is compiled with it.
        if starts {
            here.packages[StartCheck.package] = Package(config: PackageConfig(name: StartCheck.package, root: ""), span: graph.root.span)
            let id = sources.addFile(path: "vestra/start.vst", content: StartCheck.source)
            all.append((Parser.parse(file: sources.file(for: id), diagnostics: diagnostics), StartCheck.package))
            called[id] = "vestra/start.vst"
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

    // MARK: - What an image says of itself

    private func describe(_ part: Part, _ checked: Checked, contents: [String]) -> ImageRecord {
        let name = part.image.name
        var made = ImageRecord()
        made.image = name
        made.kind = part.isSystem ? .system : part.image.kind == "library" ? .library : part.image.kind == "loadable" ? .loadable : .program
        made.compiler = PackageInterface.compiler
        made.settings = "\(targetDescription), nofp \(graph.root.noFloat)"
        made.stackFactor = part.stackFactor
        var others = part.libraries.map(\.name)
        if made.kind != .loadable, graph.isLoaded(part.image, target), let system = graph.targets[target]!.system?.image { others.append(system) }
        made.images = others.sorted().map {
            .init(image: $0, messages: [
                "`\($0)` was built by another compiler than `\(name)`",
                "`\($0)` was built for another target, or with another `nofp` or `stack-factor`, than `\(name)`",
            ])
        }
        // Two copies are of one build only if their conformances use the same.
        func build(ofCopy package: String) -> String {
            let hash = part.copyHashes[package] ?? "", used = part.copyWitnesses[package] ?? []
            return used.isEmpty ? hash : SHA256.hash(Array((hash + "\n" + used.joined(separator: "\n")).utf8))
        }
        for package in contents.sorted() {
            if part.copies.contains(package) {
                made.copies.append(.init(key: package, hash: build(ofCopy: package), messages: [
                    "`\(name)` has a copy of the package `\(package)`, and an image that is loaded with it has another build of it",
                ]))
            } else {
                made.packages.append(.init(key: package, hash: part.offered[package]?.hash ?? "", messages: [
                    "the package `\(package)` is in `\(name)`, and in another image that is loaded with it",
                ]))
            }
        }
        made.reads = part.read.values.sorted { $0.package < $1.package }.map {
            .init(key: $0.package, hash: $0.hash, messages: [
                "`\(name)` was built against another interface of the package `\($0.package)` than that of `\($0.image)` here",
                "`\(name)` was built against the package `\($0.package)`, which no image that is loaded offers",
            ])
        }
        // All that are compiled here, but for those that no other package could have.
        let program = checked.typed, symbols = program.symbols
        let packages = Dictionary(checked.files.map { ($0.ast.fileID, $0.package) }) { a, _ in a }
        func package(_ symbol: SymbolID) -> String? { program.symbolDecls[symbol].flatMap { packages[$0.0] } }
        for (key, info) in symbols.conformances {
            guard let here = packages[info.declFileID], contents.contains(here) else { continue }
            if case .nominal(let type) = key.target, package(type) == here, package(key.protocolSym) == here { continue }
            var proto = symbols.name(of: key.protocolSym)
            if package(key.protocolSym) != nil, case .protocol(let p) = symbols[key.protocolSym] { proto = "\(symbols[p.declModuleID].fullName).\(proto)" }
            let type = InterfaceText.name(of: key.target, in: program)
            made.conformances.append(.init(key: "\(type) \(proto)", hash: part.copies.contains(here) ? build(ofCopy: here) : "", messages: [
                "the conformance of `\(type)` to `\(proto)` is in the package `\(here)` of `\(name)`, and in another image that is loaded with it",
            ]))
        }
        return made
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
        made.comptimeSteps = package.config.comptimeSteps
        return made
    }

    /// A package that each image has a copy of (§13.1).
    /// `known` has the hash of what this build has compiled of its dependencies.
    private func copied(_ name: String, _ checked: Checked, factor: UInt64, known: (String) -> String?) -> PackageInterface? {
        if !hasSource(name), let one = outside()?[name] ?? lent[name] { return one }
        var made = started(name, factor: factor)
        made.dependencies = graph.packages[name]!.dependencies.map(\.name).filter { hasSource($0) || graph.packages[$0]?.interfaceFolder != nil }.sorted()
        // It is the same build only if these are (§13.1).
        for next in made.dependencies { made.reads[next] = known(next) }
        var digested: [UInt8] = made.reads.sorted { $0.key < $1.key }.flatMap { Array("\($0.key) \($0.value)\n".utf8) } + [0]
        for (ast, path) in files(of: name, nil) {
            if let found = Self.whyNotCopied(ast, checked.typed) {
                error("`\(name)` cannot be copied into several images, as it has \(found.what) (§13.1)", at: found.span)
                return nil
            }
            let source = sources.file(for: ast.fileID).bytes
            var lexer = Lexer(file: sources.file(for: ast.fileID), diagnostics: DiagnosticEngine())
            if let found = lexer.lexAll().first(where: {
                $0.kind == .ident && ["embedBytes", "embedSize"].contains(String(decoding: source[Int($0.span.start)..<Int($0.span.end)], as: UTF8.self))
            }) {
                diagnostics.error(.unimplemented, "the copied package `\(name)` reads a file with `embedBytes` or `embedSize`, which is not built yet (§13.1)", at: found.span)
                return nil
            }
            made.files.append(.init(path: path, module: ast.moduleName?.joined ?? "", text: String(decoding: source, as: UTF8.self)))
            digested += Array(path.utf8) + [0] + withUnsafeBytes(of: UInt64(source.count).littleEndian) { Array($0) } + source
        }
        made.seal(digested)
        return made
    }

    private static func whyNotCopied(_ ast: SourceFileAST, _ program: TypedProgram) -> (what: String, span: SourceSpan)? {
        let pruned = program.prunedDecls[ast.fileID] ?? []
        guard program.fileOrder.contains(ast.fileID) else { return nil }
        for node in ast.arena.decls where !pruned.contains(where: { $0.start <= node.span.start && node.span.end <= $0.end }) {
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

    private func offer(
        _ made: inout Part, _ checked: Checked, provided: [String: PackageInterface], contents: [String], offers: Bool
    ) -> Bool {
        var available: [String: String] = [:]
        for (ast, package) in checked.files {
            guard let module = ast.moduleName?.joined else { continue }
            if made.image.exports.contains(package) || made.copies.contains(package) || provided[package] != nil { available[module] = package }
        }
        let before = diagnostics.errorCount
        let (added, witnesses) = additions(checked)
        let allAdded = added.union(provided.values.flatMap(\.added)).sorted()
        // Each after what it depends on.
        for name in contents {
            func known(_ name: String) -> String? { (made.offered[name] ?? provided[name])?.hash }
            if made.copies.contains(name) {
                guard let one = copied(name, checked, factor: made.stackFactor, known: known) else { return false }
                if let other = made.copyHashes[name], other != one.hash {
                    error("image `\(made.image.name)`: its copy of `\(name)` is not the same build as that of an image it is loaded with: the source, configuration, profile or what it was compiled against differs (§13.1)", at: made.image.span)
                    return false
                }
                made.copyHashes[name] = one.hash
                let own = PackageInterface.witnesses(witnesses, of: name)
                if let other = made.copyWitnesses[name], let one = Set(other).symmetricDifference(own).min() {
                    error("image `\(made.image.name)`: \(Self.conformance(one)) would use another \(Self.method(one)) here than in the copy of `\(name)` of an image it is loaded with, as only one of the two has that of \(Self.adder(one)) (§13.1)", at: made.image.span)
                    return false
                }
                made.copyWitnesses[name] = own
                made.offered[name] = one
                continue
            }
            guard offers, made.image.exports.contains(name) else { continue }
            let asts = files(of: name, nil).filter { checked.typed.fileOrder.contains($0.ast.fileID) }
            let text = InterfaceText(
                of: asts.map { ($0.ast, $0.name) }, in: checked.typed, sources: sources, diagnostics: diagnostics, package: name,
                isAvailable: { available[$0] != nil })
            var one = started(name, factor: made.stackFactor)
            one.image = made.image.name
            one.files = text.files
            one.hidden = text.hidden.sorted()
            one.added = allAdded
            one.witnesses = witnesses.union(made.copyWitnesses.values.joined()).sorted()
            var needed = Set(text.reached.compactMap { available[$0] })
            // The text does not name what adds a method that a conformance uses.
            for one in one.witnesses where one.hasPrefix(name + " ") {
                let parts = one.split(separator: " ").map(String.init)
                guard available.values.contains(parts[4]) else {
                    error("the conformance of `\(parts[1])` to `\(parts[2].split(separator: ":").last!)` in `\(name)` uses `\(parts[3])` of the package `\(parts[4])`, which the image neither exports nor copies (§13.1)", at: made.image.span)
                    continue
                }
                needed.insert(parts[4])
            }
            one.dependencies = needed.subtracting([name]).sorted()
            // A copied type in a signature has no interface of a home to compare.
            let copied = one.dependencies.filter { made.copies.contains($0) }.map { "\($0) \(made.copyHashes[$0] ?? "")\n" }.joined()
            one.seal(Array(copied.utf8) + [0] + text.digested)
            made.offered[name] = one
            made.exports.functions.formUnion(text.exports.functions)
            made.exports.statics.formUnion(text.exports.statics)
            made.exports.deinits.formUnion(text.exports.deinits)
            for symbol in text.symbols.sorted() {
                // Two of one image are seen to where it is linked (§12.3).
                if let other = made.symbols[symbol], other != name, made.homes[other] != made.image.name {
                    error("the symbol `\(symbol)` is defined both in `\(other)` and in `\(name)` (§12.3)", at: made.image.span)
                }
                made.symbols[symbol] = name
            }
        }
        if diagnostics.errorCount != before { return false }
        if !offers { return true }
        for name in made.offered.keys where !made.offered[name]!.isCopy {
            made.offered[name]!.homes = made.homes
            made.offered[name]!.reads = made.read.mapValues(\.hash)
            made.offered[name]!.copies = made.copyHashes
            made.offered[name]!.images = made.images
            made.offered[name]!.symbols = made.symbols
        }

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
