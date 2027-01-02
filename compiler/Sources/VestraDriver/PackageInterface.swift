import Foundation
import VestraCore
import VestraDiagnostics
import VestraSyntax

/// The interface file of one package for one target (SPEC §13.1): what a user's
/// compiler reads in place of its sources. A copied package is there with all
/// of its source, as every image that uses it compiles it.
struct PackageInterface {
    /// What an image and its user have to agree on, in the order it is written.
    struct Settings: Equatable {
        var compiler = ""
        var target = ""
        var stackFactor: UInt64 = 1
        var noFloat = false
    }

    var package = ""
    /// The image that is the package's home; empty for a copied package.
    var image = ""
    var settings = Settings()
    var profile = "debug"
    var features: Set<String> = []
    var options: [String: String] = [:]
    /// Each name that `cfg.os` may be compared with in its text.
    var systems: [String] = []
    /// The packages that its text names, which the user reads too.
    var dependencies: [String] = []
    /// The packages that come with its image, and the image that each is in.
    var homes: [String: String] = [:]
    /// The hash of every interface that its image was compiled against.
    var reads: [String: String] = [:]
    /// The hash of every copied package in its image, or in one loaded with that.
    var copies: [String: String] = [:]
    /// Every image that is loaded with it, its own too, and the package of each.
    var images: [String: String] = [:]
    /// The symbols that these show under a name of the source's own choice, and
    /// the package of each.
    var symbols: [String: String] = [:]
    /// The methods that its text leaves out (`InterfaceText.hidden`).
    var hidden: [String] = []
    /// The methods that a package in its image, or in one loaded with that, adds to
    /// a type of another: the type, the name and the package.
    var added: [String] = []
    /// Each conformance that uses one of these, in its image or in a copied package
    /// of one loaded with that: the package that declares it, the type, the
    /// protocol, and the method with its package.
    var witnesses: [String] = []
    /// Those of each copied package, with none for most.
    var copyWitnesses: [String: [String]] { Dictionary(uniqueKeysWithValues: copies.keys.map { ($0, Self.witnesses(witnesses, of: $0)) }) }
    static func witnesses(_ all: some Sequence<String>, of package: String) -> [String] { all.filter { $0.hasPrefix(package + " ") }.sorted() }
    /// The budget of what users evaluate of it (§8.3).
    var comptimeSteps: Int? = nil
    var files: [InterfaceText.File] = []
    var hash = ""
    /// Where the sources are, if they are at hand, and where its image is.
    var root: String? = nil
    var folder: String? = nil

    var isCopy: Bool { image.isEmpty }

    static func fileName(_ package: String, _ target: String) -> String { "\(package).\(target).vsti" }

    /// What a user is compiled against, but for the text itself.
    private var configuration: [(String, String)] {
        [("compiler", settings.compiler), ("target", settings.target), ("stack-factor", "\(settings.stackFactor)"),
         ("nofp", "\(settings.noFloat)"), ("profile", profile)]
            + features.sorted().map { ("feature", $0) }
            + options.sorted { $0.key < $1.key }.map { ("option", "\($0.key)=\($0.value)") }
    }

    /// Takes the hash over `digested`, which stands for the files.
    mutating func seal(_ digested: [UInt8]) {
        let said = ([("package", package), ("kind", isCopy ? "copy" : "interface")] + configuration).map { "\($0.0) \($0.1)\n" }.joined()
            + hidden.map { "hides \($0)\n" }.joined() + added.map { "adds \($0)\n" }.joined() + witnesses.map { "witness \($0)\n" }.joined()
        hash = SHA256.hash(Array(said.utf8) + [0] + digested)
    }

    /// The identity of this compiler: no two builds of it read each other's files.
    static let compiler: String = {
        let path = Bundle.main.executableURL?.resolvingSymlinksInPath().path ?? CommandLine.arguments[0]
        return (FileManager.default.contents(atPath: path)).map { SHA256.hash([UInt8]($0)) } ?? "unknown"
    }()

    private static let first = "vestra interface 1"

    func written() -> [UInt8] {
        var out = Array("\(Self.first)\n".utf8)
        func line(_ key: String, _ value: String) { out += Array("\(key) \(value)\n".utf8) }
        line("package", package)
        if !isCopy { line("image", image) }
        line("hash", hash)
        for (key, value) in configuration { line(key, value) }
        for one in systems { line("system", one) }
        for one in dependencies { line("dependency", one) }
        for (package, image) in homes.sorted(by: { $0.key < $1.key }) { line("home", "\(package) \(image)") }
        for (package, hash) in reads.sorted(by: { $0.key < $1.key }) { line("reads", "\(package) \(hash)") }
        for (package, hash) in copies.sorted(by: { $0.key < $1.key }) { line("copy", "\(package) \(hash)") }
        for (image, package) in images.sorted(by: { $0.key < $1.key }) { line("with", "\(package) \(image)") }
        for (symbol, package) in symbols.sorted(by: { $0.key < $1.key }) { line("symbol", "\(package) \(symbol)") }
        for one in hidden { line("hides", one) }
        for one in added { line("adds", one) }
        for one in witnesses { line("witness", one) }
        if let comptimeSteps { line("comptime-steps", "\(comptimeSteps)") }
        for file in files {
            line("file", "\(file.text.utf8.count) \(file.module) \(file.path)")
            out += Array(file.text.utf8) + [0x0A]
        }
        return out
    }

    /// `nil` if it is not one of these, or is cut short.
    init?(_ bytes: [UInt8]) {
        self.init()
        var at = 0
        func line() -> String? {
            guard let end = bytes[at...].firstIndex(of: 0x0A) else { return nil }
            defer { at = end + 1 }
            return String(decoding: bytes[at..<end], as: UTF8.self)
        }
        guard line() == Self.first else { return nil }
        while at < bytes.count {
            guard let text = line(), let space = text.firstIndex(of: " ") else { return nil }
            let value = String(text[text.index(after: space)...])
            func two(_ separator: Character) -> (String, String)? {
                guard let middle = value.firstIndex(of: separator) else { return nil }
                return (String(value[..<middle]), String(value[value.index(after: middle)...]))
            }
            switch text[..<space] {
            case "package": package = value
            case "image": image = value
            case "hash": hash = value
            case "compiler": settings.compiler = value
            case "target": settings.target = value
            case "stack-factor":
                guard let factor = UInt64(value), factor > 0 else { return nil }
                settings.stackFactor = factor
            case "nofp": settings.noFloat = value == "true"
            case "profile": profile = value
            case "feature": features.insert(value)
            case "option":
                guard let (key, chosen) = two("=") else { return nil }
                options[key] = chosen
            case "system": systems.append(value)
            case "dependency": dependencies.append(value)
            case "home":
                guard let (package, image) = two(" ") else { return nil }
                homes[package] = image
            case "reads":
                guard let (package, hash) = two(" ") else { return nil }
                reads[package] = hash
            case "copy":
                guard let (package, hash) = two(" ") else { return nil }
                copies[package] = hash
            case "with":
                guard let (package, image) = two(" ") else { return nil }
                images[image] = package
            case "symbol":
                guard let (package, symbol) = two(" ") else { return nil }
                symbols[symbol] = package
            case "hides": hidden.append(value)
            case "adds": added.append(value)
            case "witness": witnesses.append(value)
            case "comptime-steps":
                guard let steps = Int(value), steps > 0 else { return nil }
                comptimeSteps = steps
            case "file":
                let parts = value.split(separator: " ", maxSplits: 2).map(String.init)
                guard parts.count == 3, let count = Int(parts[0]), count >= 0, count < bytes.count - at else { return nil }
                files.append(.init(path: parts[2], module: parts[1], text: String(decoding: bytes[at..<(at + count)], as: UTF8.self)))
                at += count + 1
            default: return nil
            }
        }
        if package.isEmpty || hash.isEmpty || files.isEmpty { return nil }
    }

    init() {}

    /// What the checker is told of the package.
    var config: PackageConfig {
        var made = PackageConfig(name: package, root: root ?? folder ?? "")
        made.features = features
        made.options = options
        made.profile = profile
        made.dependencies = Set(dependencies)
        made.comptimeSteps = comptimeSteps
        return made
    }
}
