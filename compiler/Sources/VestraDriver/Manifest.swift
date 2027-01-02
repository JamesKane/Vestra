import Foundation
import VestraCore
import VestraDiagnostics
import VestraSema

/// One `[[image]]` of the package being built (SPEC §13.2).
struct Image {
    var name = ""
    var kind = ""
    var targets: [String]? = nil
    var main: String? = nil
    var entry: String? = nil
    /// Relative to the package's root.
    var objects: [String] = []
    var linkerScript: String? = nil
    var panic: String? = nil
    /// Can be loaded at any address (§13.2).
    var pie = false
    var usesLibraries = false
    /// The libraries with a Vestra interface that it is loaded with (§13.1).
    var uses: [String] = []
    /// The packages that each image has a copy of (§13.1).
    var copies: [String] = []
    /// The packages whose interface it offers (§13.1).
    var exports: [String] = []
    /// The program that opens a `loadable` image: the folder of its package, and
    /// its name there; and the packages whose functions can be found (§13.4).
    var host: TargetConfig.SystemImage? = nil
    var entries: [String] = []
    /// The C libraries it is loaded with, in the order to be searched (§13).
    var cLibraries: [String] = []
    var span: SourceSpan
}

struct Dependency {
    var name: String
    var path: String?
    /// Comes with the compiler.
    var toolchain = false
    /// The folder with the interface files of one that was built elsewhere.
    var interface: String? = nil
    var features: [String] = []
    var options: [(String, String)] = []
    var span: SourceSpan
}

struct Package {
    var config: PackageConfig
    var targets: [String] = []
    var modules: [(name: String, files: [String])] = []
    var dependencies: [Dependency] = []
    var targetDefinitions: [(name: String, base: String, os: String?, cpu: String?, guardSize: Int?, threadLocal: Bool?, system: TargetConfig.SystemImage?, span: SourceSpan)] = []
    var images: [Image] = []
    var noFloat = false
    /// For a package known by its interface alone, where the files are (§13.1).
    var interfaceFolder: String? = nil
    /// What else `cfg.os` may be compared with in it.
    var systems: [String] = []
    /// What a profile multiplies every stack budget by (§12.7).
    var stackFactors: [String: UInt64] = [:]
    /// The `optimize` of each profile that says.
    var optimize: [String: String] = [:]
    var span: SourceSpan
}

/// A package and everything it depends on, one build of each.
struct PackageGraph {
    var root: Package
    var packages: [String: Package]
    var targets: [String: TargetConfig]
    /// The image of each target's `system`, as the manifest there has it, and
    /// the package it is in (§13.3).
    var systems: [String: (package: Package, image: Image)] = [:]

    /// Whether the toolchain's package `image` is among them, or is taken from
    /// an interface (§13.4).
    var hasImagePackage: Bool {
        packages["image"].map { $0.interfaceFolder != nil || $0.config.root == Toolchain.imagePackage.map(Self.canonical) } ?? false
    }

    /// Whether an image of the package being built is the target's system.
    func isSystem(_ image: Image, _ target: String) -> Bool {
        guard let system = targets[target]?.system else { return false }
        return system.package == root.config.root && system.image == image.name
    }

    /// Whether the system of the target loads it: all but the system itself
    /// and a program that stands alone (§13.3).
    func isLoaded(_ image: Image, _ target: String) -> Bool {
        targets[target]?.system != nil && !(image.kind == "program" && image.entry != nil)
    }

    /// The module and file of everything to check: each package after those it
    /// depends on, whatever they are called, and the one being built last.
    var files: [(path: String, module: String, package: String)] {
        var order: [String] = []
        var seen: Set<String> = []
        func visit(_ name: String) {
            guard let package = packages[name], seen.insert(name).inserted else { return }
            for dependency in package.dependencies.map(\.name).sorted() { visit(dependency) }
            order.append(name)
        }
        for name in packages.keys.sorted() where name != root.config.name { visit(name) }
        visit(root.config.name)
        return order.flatMap { name in
            packages[name]!.modules.flatMap { module in
                module.files.map { (packages[name]!.config.root + "/" + $0, module.name, name) }
            }
        }
    }
}

/// Reads one `Vestra.toml`. An unknown key is an error.
private struct ManifestReader {
    let file: FileID
    let directory: String
    let diagnostics: DiagnosticEngine

    func span(_ offset: Int) -> SourceSpan { SourceSpan(fileID: file, start: UInt32(offset), end: UInt32(offset + 1)) }

    func error(_ message: String, _ offset: Int) {
        diagnostics.error(.typeMismatch, message + " (§13.2)", at: span(offset))
    }

    func checkKeys(_ table: TOMLTable, _ known: Set<String>, in what: String) {
        for key in table.keys where !known.contains(key) { error("unknown key `\(key)` in \(what)", table[key]!.offset) }
    }

    func string(_ value: TOMLValue?, _ what: String) -> String? {
        guard let value else { return nil }
        if case .string(let s) = value.kind { return s }
        error("\(what) is a string", value.offset)
        return nil
    }

    func strings(_ value: TOMLValue?, _ what: String) -> [String] {
        guard let value else { return [] }
        guard case .array(let items) = value.kind else {
            error("\(what) is a list of strings", value.offset)
            return []
        }
        return items.compactMap { string($0, "each of \(what)") }
    }

    /// A list that names each thing once.
    func distinct(_ value: TOMLValue?, _ what: String) -> [String] {
        var seen: Set<String> = []
        return strings(value, what).filter { entry in
            if seen.insert(entry).inserted { return true }
            error("`\(entry)` is repeated in \(what)", value!.offset)
            return false
        }
    }

    func table(_ value: TOMLValue?, _ what: String) -> TOMLTable? {
        guard let value else { return nil }
        if case .table(let t) = value.kind { return t }
        error("\(what) is a table", value.offset)
        return nil
    }

    func tables(_ value: TOMLValue?, _ what: String) -> [(TOMLTable, Int)] {
        guard let value else { return [] }
        guard case .array(let items) = value.kind else {
            error("\(what) is written `[[\(what)]]`", value.offset)
            return []
        }
        return items.compactMap { item in table(item, what).map { ($0, item.offset) } }
    }

    func boolean(_ value: TOMLValue?, _ what: String) -> Bool? {
        guard let value else { return nil }
        if case .boolean(let b) = value.kind { return b }
        error("\(what) is `true` or `false`", value.offset)
        return nil
    }

    func positive(_ value: TOMLValue?, _ what: String) -> Int? {
        guard let value else { return nil }
        if case .integer(let n) = value.kind, n > 0 { return Int(n) }
        error("\(what) is a positive integer", value.offset)
        return nil
    }

    /// A path of the package: relative, with `/`, and inside it.
    /// `path` without its `.` and `..` parts.
    static func normal(_ path: String) -> String {
        var parts: [Substring] = []
        for part in path.split(separator: "/") where part != "." {
            if part == ".." && !parts.isEmpty { parts.removeLast() } else { parts.append(part) }
        }
        return parts.joined(separator: "/")
    }

    func inside(_ path: String, _ offset: Int) -> Bool {
        var depth = 0
        for part in path.split(separator: "/", omittingEmptySubsequences: false) {
            if part == ".." { depth -= 1 } else if part != "." && !part.isEmpty { depth += 1 }
            if depth < 0 { break }
        }
        if path.hasPrefix("/") || path.contains("\\") || depth <= 0 {
            error("`\(path)` is not a path inside the package", offset)
            return false
        }
        return true
    }

    func read(_ top: TOMLTable) -> Package? {
        checkKeys(top, ["package", "option", "modules", "dependencies", "target", "image", "profile", "build"], in: "the manifest")
        guard let info = table(top["package"], "[package]"), let name = string(info["name"], "`name`") else {
            error("a manifest has `[package]` with a `name`", 0)
            return nil
        }
        checkKeys(info, ["name", "targets", "features", "forbid", "comptime-steps"], in: "[package]")
        if name.wholeMatch(of: #/[A-Za-z_][A-Za-z0-9_]*/#) == nil { error("a package's name is one identifier", info["name"]!.offset) }
        if name == StartCheck.package { error("`\(name)` is the name of a package of the compiler's own", info["name"]!.offset) }
        var package = Package(config: PackageConfig(name: name, root: directory), span: span(info["name"]!.offset))
        package.targets = distinct(info["targets"], "`targets`")
        package.config.declaredFeatures = distinct(info["features"], "`features`")
        package.config.forbid = strings(info["forbid"], "`forbid`")
        package.config.comptimeSteps = positive(info["comptime-steps"], "`comptime-steps`")

        for (option, offset) in tables(top["option"], "option") {
            checkKeys(option, ["name", "values"], in: "[[option]]")
            guard let optionName = string(option["name"], "`name`") else { error("an option has a `name`", offset); continue }
            let values = distinct(option["values"], "`values`")
            if values.isEmpty { error("an option has `values`", offset); continue }
            if package.config.declaredOptions.contains(where: { $0.name == optionName }) { error("option `\(optionName)` is declared twice", offset) }
            package.config.declaredOptions.append((optionName, values))
        }

        var listed: Set<String> = []
        if let modules = table(top["modules"], "[modules]") {
            for module in modules.keys {
                let value = modules[module]!
                if module != name && !module.hasPrefix(name + ".") {
                    error("the name of a module begins with that of its package, `\(name)`", value.offset)
                }
                let files = strings(value, "the files of a module").filter { inside($0, value.offset) }
                for one in files where !listed.insert(Self.normal(one)).inserted {
                    error("`\(one)` is listed twice", value.offset)
                }
                package.modules.append((module, files.map(Self.normal)))
            }
        }

        if let dependencies = table(top["dependencies"], "[dependencies]") {
            for dependency in dependencies.keys {
                let offset = dependencies[dependency]!.offset
                guard let entry = table(dependencies[dependency], "a dependency") else { continue }
                checkKeys(entry, ["path", "toolchain", "interface", "features", "options"], in: "a dependency")
                let path = string(entry["path"], "`path`")
                let toolchain = boolean(entry["toolchain"], "`toolchain`") ?? false
                let interface = string(entry["interface"], "`interface`")
                if [path != nil, toolchain, interface != nil].filter({ $0 }).count != 1 {
                    error("a dependency has one of `path`, `toolchain = true` and `interface`", offset)
                }
                if toolchain && !["std", "image", "core"].contains(dependency) { error("the toolchain has no package `\(dependency)`", offset) }
                var read = Dependency(name: dependency, path: path, span: span(offset))
                read.toolchain = toolchain
                read.interface = interface
                read.features = strings(entry["features"], "`features`")
                if let options = table(entry["options"], "`options`") {
                    for key in options.keys { if let v = string(options[key], "an option's value") { read.options.append((key, v)) } }
                }
                package.dependencies.append(read)
                package.config.dependencies.insert(dependency)
            }
        }

        for (target, offset) in tables(top["target"], "target") {
            checkKeys(target, ["name", "base", "os", "cpu", "guard-size", "thread-local", "system"], in: "[[target]]")
            let cpu = string(target["cpu"], "`cpu`")
            var guardSize = positive(target["guard-size"], "`guard-size`")
            // Probes step by half of it, which keeps the stack aligned.
            if let size = guardSize, size < 32 || size & (size - 1) != 0 {
                error("`guard-size` is a power of two, 32 or more", target["guard-size"]!.offset)
                guardSize = nil
            }
            let threadLocal = boolean(target["thread-local"], "`thread-local`")
            var system: TargetConfig.SystemImage? = nil
            if let written = table(target["system"], "`system`") {
                checkKeys(written, ["path", "image"], in: "`system`")
                if let path = string(written["path"], "`path`"), let image = string(written["image"], "`image`") {
                    system = .init(package: PackageGraph.canonical(directory + "/" + path), image: image)
                } else {
                    error("a `system` has the `path` of a package and the name of an `image` there", offset)
                }
            }
            guard let n = string(target["name"], "`name`"), let base = string(target["base"], "`base`") else {
                error("a target has a `name` and a `base`", offset)
                continue
            }
            package.targetDefinitions.append((n, base, string(target["os"], "`os`"), cpu, guardSize, threadLocal, system, span(offset)))
        }

        for (image, offset) in tables(top["image"], "image") {
            checkKeys(image, ["name", "targets", "kind", "main", "entry", "exports", "copies", "uses", "host", "entries", "c-libraries", "objects", "linker-script", "panic", "pie"], in: "[[image]]")
            var read = Image(span: span(offset))
            read.name = string(image["name"], "`name`") ?? ""
            read.kind = string(image["kind"], "`kind`") ?? ""
            if read.name.isEmpty { error("an image has a `name`", offset) }
            if !["program", "library", "c-library", "loadable"].contains(read.kind) { error("`kind` is \"program\", \"library\", \"c-library\" or \"loadable\"", offset) }
            if image["targets"] != nil { read.targets = strings(image["targets"], "`targets`") }
            read.main = string(image["main"], "`main`")
            read.entry = string(image["entry"], "`entry`")
            read.panic = string(image["panic"], "`panic`")
            if let p = read.panic, !["abort", "hang", "reset"].contains(p) { error("`panic` is \"abort\", \"hang\" or \"reset\"", offset) }
            read.copies = distinct(image["copies"], "`copies`")
            read.uses = distinct(image["uses"], "`uses`")
            read.exports = distinct(image["exports"], "`exports`")
            read.entries = distinct(image["entries"], "`entries`")
            if let host = image["host"].flatMap({ table($0, "`host`") }) {
                checkKeys(host, ["path", "image"], in: "a `host`")
                if let path = string(host["path"], "`path`"), let name = string(host["image"], "`image`") {
                    read.host = .init(package: PackageGraph.canonical(directory + "/" + path), image: name)
                } else {
                    error("a `host` has the `path` of a package and the name of an `image` there", offset)
                }
            }
            if read.kind == "loadable" && image["host"] == nil { error("a `loadable` image names the `host` that opens it", offset) }
            if read.kind == "loadable" && read.entries.isEmpty { error("a `loadable` image names the packages of its `entries`", offset) }
            for key in ["uses", "c-libraries"] where !strings(image[key], "`\(key)`").isEmpty {
                read.usesLibraries = true
            }
            read.cLibraries = strings(image["c-libraries"], "`c-libraries`")
            for one in strings(image["objects"], "`objects`") {
                _ = inside(one, offset)
                read.objects.append(one)
            }
            if let script = string(image["linker-script"], "`linker-script`") {
                _ = inside(script, offset)
                read.linkerScript = script
            }
            read.pie = boolean(image["pie"], "`pie`") ?? false
            // The keys that are for some kinds only (§13.2).
            let only: [(String, [String])] = [
                ("main", ["program"]), ("entry", ["program"]), ("exports", ["program", "library"]),
                ("uses", ["program", "library"]), ("panic", ["program", "c-library"]),
                ("host", ["loadable"]), ("entries", ["loadable"]), ("pie", ["program", "library", "c-library"]),
                ("objects", ["program", "library", "c-library"]), ("linker-script", ["program", "library", "c-library"]),
                ("c-libraries", ["program", "library", "c-library"]),
            ]
            for (key, kinds) in only where image[key] != nil && !kinds.contains(read.kind) && !read.kind.isEmpty {
                error("`\(key)` is for \(kinds.map { "a `\($0)`" }.joined(separator: " or ")), not a `\(read.kind)`", offset)
            }
            package.images.append(read)
        }

        if let profiles = table(top["profile"], "[profile]") {
            checkKeys(profiles, ["debug", "release"], in: "[profile]")
            for key in profiles.keys {
                guard let profile = table(profiles[key], "a profile") else { continue }
                checkKeys(profile, ["optimize", "debug-info", "stack-factor"], in: "a profile")
                if let o = string(profile["optimize"], "`optimize`"), !["none", "size", "speed"].contains(o) {
                    error("`optimize` is \"none\", \"size\" or \"speed\"", profile["optimize"]!.offset)
                }
                if let o = profile["optimize"].flatMap({ string($0, "`optimize`") }) { package.optimize[key] = o }
                _ = boolean(profile["debug-info"], "`debug-info`")
                if let factor = positive(profile["stack-factor"], "`stack-factor`") { package.stackFactors[key] = UInt64(factor) }
            }
        }

        if let build = table(top["build"], "[build]") {
            checkKeys(build, ["nofp"], in: "[build]")
            package.noFloat = boolean(build["nofp"], "`nofp`") ?? false
        }

        checkUnlisted(listed, package.span)
        return package
    }

    /// Every `.vst` file below the root is listed, but for those of a nested package.
    func checkUnlisted(_ listed: Set<String>, _ at: SourceSpan) {
        guard let all = FileManager.default.enumerator(atPath: directory) else { return }
        var nested: [String] = []
        var files: [String] = []
        while let path = all.nextObject() as? String {
            if (path as NSString).lastPathComponent == "Vestra.toml" && path != "Vestra.toml" {
                nested.append((path as NSString).deletingLastPathComponent + "/")
            } else if path.hasSuffix(".vst") {
                files.append(path)
            }
        }
        for path in listed.sorted() where nested.contains(where: { path.hasPrefix($0) }) {
            diagnostics.error(.closedModule, "`\(path)` belongs to the package nested there, and is not listed here (§13.2)", at: at)
        }
        for path in files.sorted() where !listed.contains(path) && !nested.contains(where: { path.hasPrefix($0) }) {
            diagnostics.error(.closedModule, "`\(path)` is below the package's root and no module lists it (§13.2)", at: at)
        }
    }
}

extension PackageGraph {
    static func canonical(_ path: String) -> String { URL(fileURLWithPath: path).resolvingSymlinksInPath().standardizedFileURL.path }

    private static func readPackage(at directory: String, sources: SourceManager, diagnostics: DiagnosticEngine) -> Package? {
        let path = directory + "/Vestra.toml"
        guard let file = try? sources.loadFile(at: path) else {
            diagnostics.error(.ioError, "cannot read `\(path)`")
            return nil
        }
        do {
            let top = try TOML.parse(String(decoding: sources.file(for: file).bytes, as: UTF8.self))
            return ManifestReader(file: file, directory: directory, diagnostics: diagnostics).read(top)
        } catch let error as TOMLError {
            let at = SourceSpan(fileID: file, start: UInt32(error.offset), end: UInt32(error.offset + 1))
            diagnostics.error(.syntax, error.message, at: at)
            return nil
        } catch {
            return nil
        }
    }

    /// The files of each module of the toolchain's `std`, for a build of one
    /// file, which has no manifest to ask for it (§13.2).
    static func standardModules(sources: SourceManager, diagnostics: DiagnosticEngine) -> [String: [String]] {
        guard let folder = Toolchain.standardLibrary,
              let package = readPackage(at: folder, sources: sources, diagnostics: diagnostics) else { return [:] }
        return Dictionary(uniqueKeysWithValues: package.modules.map { module in
            (module.name, module.files.map { folder + "/" + $0 })
        })
    }

    /// The package in `directory` with its dependencies. `requested` is what the
    /// command line asks of that package.
    static func load(
        _ directory: String, features: Set<String>, options: [String: String],
        sources: SourceManager, diagnostics: DiagnosticEngine
    ) -> PackageGraph? {
        let start = canonical(directory)
        guard let root = readPackage(at: start, sources: sources, diagnostics: diagnostics) else { return nil }
        var packages = [root.config.name: root]
        var pending = [root.config.name]
        while let name = pending.popLast() {
            for dependency in packages[name]!.dependencies {
                let at: String
                if let folder = dependency.interface {
                    // Which files there are is for the target to say.
                    at = canonical(packages[name]!.config.root + "/" + folder)
                    if let had = packages[dependency.name] {
                        if had.interfaceFolder != at {
                            diagnostics.error(.typeMismatch, "two packages are named `\(dependency.name)` (§13.2)", at: dependency.span)
                        }
                        continue
                    }
                    var known = Package(config: PackageConfig(name: dependency.name, root: at), span: dependency.span)
                    known.interfaceFolder = at
                    packages[dependency.name] = known
                    continue
                }
                if dependency.toolchain && dependency.name != "core" {
                    guard let folder = dependency.name == "std" ? Toolchain.standardLibrary : Toolchain.imagePackage else {
                        diagnostics.error(.ioError, "the toolchain's `\(dependency.name)` is not found: set `VESTRA_STD` to the folder of `std`", at: dependency.span)
                        continue
                    }
                    at = canonical(folder)
                } else {
                    guard let path = dependency.path else { continue }
                    at = canonical(packages[name]!.config.root + "/" + path)
                }
                if let had = packages[dependency.name] {
                    if had.config.root != at || had.interfaceFolder != nil {
                        diagnostics.error(.typeMismatch, "two packages are named `\(dependency.name)` (§13.2)", at: dependency.span)
                    }
                    continue
                }
                guard let read = readPackage(at: at, sources: sources, diagnostics: diagnostics) else { continue }
                if read.config.name != dependency.name {
                    diagnostics.error(.typeMismatch, "the package there is named `\(read.config.name)`, not `\(dependency.name)` (§13.2)", at: dependency.span)
                }
                if packages[read.config.name] != nil {
                    diagnostics.error(.typeMismatch, "two packages are named `\(read.config.name)` (§13.2)", at: dependency.span)
                    continue
                }
                packages[read.config.name] = read
                pending.append(read.config.name)
            }
        }

        // No circle of packages.
        var finished: Set<String> = [], open: Set<String> = []
        func visit(_ name: String) {
            if finished.contains(name) { return }
            open.insert(name)
            for dependency in packages[name]?.dependencies ?? [] {
                if open.contains(dependency.name) {
                    diagnostics.error(.typeMismatch, "packages may not depend on each other in a circle (§13.2)", at: dependency.span)
                } else {
                    visit(dependency.name)
                }
            }
            open.remove(name)
            finished.insert(name)
        }
        for name in packages.keys.sorted() { visit(name) }

        // One build of each: features are joined, and options agree.
        for name in packages.keys.sorted() {
            var package = packages[name]!
            // Its interface says what it was built with.
            if package.interfaceFolder != nil { continue }
            var asked: [(features: [String], options: [(String, String)], byRoot: Bool, span: SourceSpan)] = []
            for user in packages.keys.sorted() {
                for dependency in packages[user]!.dependencies where dependency.name == name {
                    asked.append((dependency.features, dependency.options, user == root.config.name, dependency.span))
                }
            }
            if name == root.config.name { asked.append((features.sorted(), options.sorted { $0.key < $1.key }.map { ($0.key, $0.value) }, true, package.span)) }
            for request in asked {
                for feature in request.features {
                    if !package.config.declaredFeatures.contains(feature) {
                        diagnostics.error(.noMember, "package `\(name)` declares no feature `\(feature)` (§13.2)", at: request.span)
                    }
                    package.config.features.insert(feature)
                }
                for (key, value) in request.options {
                    guard let declared = package.config.declaredOptions.first(where: { $0.name == key }) else {
                        diagnostics.error(.noMember, "package `\(name)` declares no option `\(key)` (§13.2)", at: request.span)
                        continue
                    }
                    if !declared.values.contains(value) {
                        diagnostics.error(.typeMismatch, "`\(value)` is not a value of option `\(key)` (§13.2)", at: request.span)
                    }
                }
            }
            for option in package.config.declaredOptions {
                let wanted = asked.compactMap { request in
                    request.options.first { $0.0 == option.name }.map { (value: $0.1, byRoot: request.byRoot) }
                }
                if let settled = wanted.last(where: \.byRoot) {
                    package.config.options[option.name] = settled.value
                } else if root.dependencies.contains(where: { $0.name == name }) {
                    // The package being built lists it, and so decides: the default.
                    package.config.options[option.name] = option.values[0]
                } else {
                    if Set(wanted.map(\.value)).count > 1 {
                        diagnostics.error(.typeMismatch, "two packages ask for different values of the option `\(option.name)` of `\(name)` (§13.2)", at: package.span)
                    }
                    package.config.options[option.name] = wanted.first?.value ?? option.values[0]
                }
            }
            packages[name] = package
        }

        var targets = TargetConfig.known
        var pendingTargets = packages.keys.sorted().flatMap { packages[$0]!.targetDefinitions }
        var defined: Set<String> = []
        while let index = pendingTargets.firstIndex(where: { targets[$0.base] != nil }) {
            let definition = pendingTargets.remove(at: index)
            if targets[definition.name] != nil && !defined.contains(definition.name) || !defined.insert(definition.name).inserted {
                diagnostics.error(.typeMismatch, "the target `\(definition.name)` is defined twice (§13.2)", at: definition.span)
                continue
            }
            var config = targets[definition.base]!
            if let os = definition.os, config.isUEFI, os != "uefi" {
                diagnostics.error(.typeMismatch, "a target whose base is a `uefi` one keeps its `os` (§13.2)", at: definition.span)
            } else if let os = definition.os {
                config.osOverride = os
            }
            if let cpu = definition.cpu { config.cpu = cpu }
            if config.isUEFI && (definition.guardSize.map { $0 != 4096 } == true || definition.threadLocal == true) {
                diagnostics.error(.typeMismatch, "a target whose base is a `uefi` one keeps its guard size of 4096 and has no thread-local storage (§13.2)", at: definition.span)
            }
            if let size = definition.guardSize { config.guardSize = size }
            if let threadLocal = definition.threadLocal { config.threadLocal = threadLocal }
            // Its own or its base's.
            if let system = definition.system ?? config.system {
                config.system = nil
                if config.isUEFI {
                    diagnostics.error(.typeMismatch, "a target whose base is a `uefi` one names no `system` (§13.2)", at: definition.span)
                } else if !config.hasNoKnownSystem {
                    diagnostics.error(.typeMismatch, "a target with a `system` has a freestanding `base` and no `os` that the compiler knows (§13.3)", at: definition.span)
                } else if config.pointerBits != 64 {
                    // It loads 64-bit ELF.
                    diagnostics.error(.typeMismatch, "a target with a `system` is 64-bit (§13.3)", at: definition.span)
                } else {
                    config.system = system
                }
            }
            targets[definition.name] = config
        }
        // The system's package is no dependency: only its manifest is read.
        var systems: [String: (package: Package, image: Image)] = [:]
        var readSystems: [String: Package] = [:]
        for definition in packages.keys.sorted().flatMap({ packages[$0]!.targetDefinitions }) {
            guard let system = targets[definition.name]?.system, systems[definition.name] == nil else { continue }
            if readSystems[system.package] == nil {
                readSystems[system.package] = packages.values.first { $0.config.root == system.package }
                    ?? readPackage(at: system.package, sources: sources, diagnostics: diagnostics)
            }
            guard let package = readSystems[system.package] else { continue }
            guard let image = package.images.first(where: {
                $0.name == system.image && ($0.targets ?? package.targets).contains(definition.name)
            }) else {
                diagnostics.error(
                    .noMember, "the package `\(package.config.name)` has no image `\(system.image)` for `\(definition.name)` (§13.3)",
                    at: definition.span)
                continue
            }
            if image.kind != "program" || image.entry == nil {
                diagnostics.error(
                    .typeMismatch, "`\(system.image)` is the `system` of `\(definition.name)`, and so a `program` with an `entry` (§13.3)",
                    at: definition.span)
                continue
            }
            systems[definition.name] = (package, image)
        }
        for definition in pendingTargets {
            diagnostics.error(.noMember, "`\(definition.base)` is not a target that is known (§13.2)", at: definition.span)
        }
        // A definition is seen by its package and by those that depend on it.
        func sees(_ name: String, _ target: String, _ seen: inout Set<String>) -> Bool {
            guard seen.insert(name).inserted, let package = packages[name] else { return false }
            return package.targetDefinitions.contains { $0.name == target }
                || package.dependencies.contains { sees($0.name, target, &seen) }
        }
        for name in packages.keys.sorted() {
            for target in packages[name]!.targets {
                var seen: Set<String> = []
                if TargetConfig.known[target] == nil && !sees(name, target, &seen) {
                    diagnostics.error(.noMember, "`\(target)` is defined neither by `\(name)` nor by what it depends on (§13.2)", at: packages[name]!.span)
                }
            }
            for target in packages[name]!.targets where targets[target] == nil {
                diagnostics.error(.noMember, "`\(target)` is not a target that is known (§13.2)", at: packages[name]!.span)
            }
        }
        let images = packages[root.config.name]!.images
        func built(_ image: Image) -> [String] { image.targets ?? packages[root.config.name]!.targets }
        for (index, image) in images.enumerated() {
            if images[..<index].contains(where: { one in
                one.name == image.name && (built(one).isEmpty || built(image).isEmpty || built(one).contains { built(image).contains($0) })
            }) {
                diagnostics.error(.typeMismatch, "two images named `\(image.name)` share a target (§13.2)", at: image.span)
            }
            for target in image.targets ?? [] where targets[target] == nil {
                diagnostics.error(.noMember, "`\(target)` is not a target that is known (§13.2)", at: image.span)
            }
        }
        return PackageGraph(root: packages[root.config.name]!, packages: packages, targets: targets, systems: systems)
    }
}
