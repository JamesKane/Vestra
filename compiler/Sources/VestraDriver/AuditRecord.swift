import Foundation
import VestraCore
import VestraDiagnostics
import VestraSyntax

/// What the stack of a function takes (§9.1), as far as its own image tells. Its
/// depth through functions of other images is added once those are known.
struct StackEntry: Equatable {
    var symbol = ""
    var frame = 0
    /// Whether an image offers it to others under this name.
    var isShown = false
    /// Not if something below it is not known here: a call through a value, a
    /// foreign function or recursion.
    var isKnown = true
    /// The depth within the image.
    var depth = 0
    /// For each function of another image that is called, the most that is on the
    /// stack by then.
    var through: [String: Int] = [:]
    /// What is said instead of a function that suspends.
    var said: [String] = []
}

/// The stack of every image that a program is loaded with.
final class StackTable {
    private(set) var images: [(name: String, entries: [StackEntry])] = []
    private var shown: [String: StackEntry] = [:]
    /// The depth of each that is shown, once it was asked for.
    private var known: [String: Int?] = [:]

    func add(_ name: String, _ entries: [StackEntry]) {
        images.append((name, entries))
        for one in entries where one.isShown { shown[one.symbol] = one }
        known = [:]
    }

    /// `nil` where it is not known.
    private func depth(_ one: StackEntry, _ above: Set<String>) -> Int? {
        guard one.isKnown else { return nil }
        var deepest = one.depth
        for (symbol, bytes) in one.through {
            guard !above.contains(symbol), let found = shown[symbol] else { return nil }
            let below = known[symbol] ?? depth(found, above.union([symbol]))
            known[symbol] = .some(below)
            guard let below else { return nil }
            deepest = max(deepest, bytes + below)
        }
        return deepest
    }

    func text() -> String {
        var out: [String] = []
        for (name, entries) in images {
            out.append(images.count == 1 ? "== stack ==" : "== stack of `\(name)` ==")
            out.append("(Depths leave out failed checks and the helpers the compiler calls.)")
            for one in entries {
                if !one.said.isEmpty { out += one.said; continue }
                let readable = one.symbol.hasPrefix("_V") ? String(one.symbol.dropFirst(2)) : one.symbol
                out.append("\(readable): frame \(one.frame), depth \(depth(one, []).map(String.init) ?? "unknown")")
            }
        }
        return out.joined(separator: "\n") + "\n"
    }
}

/// What `audit` is told of a library whose sources are not at hand (SPEC §13.1).
/// The build writes it beside the library, and no compilation reads it: an
/// interface says nothing of what is inside an opaque body.
struct AuditRecord {
    var image = ""
    var target = ""
    /// The hash of the library's file. Another build may have the same interface.
    var library = ""
    /// The lines of each report, by the package they are about.
    var lines: [(report: AuditReport, package: String, text: String)] = []
    var problems: [(package: String, text: String)] = []
    /// Each package, with the hash of its files.
    var packages: [String: String] = [:]
    var stack: [StackEntry] = []

    static func fileName(_ image: String, _ target: String) -> String { "\(image).\(target).vsta" }
    private static let first = "vestra audit 1"

    init() {}

    /// Takes what there is to say of each package with its source.
    mutating func read(_ packages: [(name: String, asts: [SourceFileAST])], of sources: SourceManager, _ audit: ([SourceFileAST]) -> Audit) {
        for (name, asts) in packages.sorted(by: { $0.name < $1.name }) {
            self.packages[name] = Self.hash(asts, sources)
            let audit = audit(asts)
            for report in AuditReport.unnamed {
                var found: [String] = []
                lines += audit.lines(of: report, &found).map { (report, name, $0) }
                problems += found.map { (name, $0) }
            }
        }
    }

    /// Of what the files of a package say, wherever they are.
    static func hash(_ asts: [SourceFileAST], _ sources: SourceManager) -> String {
        SHA256.hash(Array(asts.map { SHA256.hash(Array(sources.file(for: $0.fileID).bytes)) }.sorted().joined(separator: "\n").utf8))
    }

    /// Each entry is one line, and parts of some are between tabs.
    private static func escaped(_ text: String) -> String {
        var out = String.UnicodeScalarView()
        for one in text.unicodeScalars {
            switch one {
            case "\\": out.append(contentsOf: "\\\\".unicodeScalars)
            case "\n": out.append(contentsOf: "\\n".unicodeScalars)
            case "\t": out.append(contentsOf: "\\t".unicodeScalars)
            default: out.append(one)
            }
        }
        return String(out)
    }
    private static func unescaped(_ text: String) -> String {
        var out = String.UnicodeScalarView(), isEscaped = false
        for one in text.unicodeScalars {
            if isEscaped {
                out.append(one == "n" ? "\n" : one == "t" ? "\t" : one)
                isEscaped = false
            } else if one == "\\" {
                isEscaped = true
            } else {
                out.append(one)
            }
        }
        return String(out)
    }

    func written() -> [UInt8] {
        var out = [Self.first, "image \(image)", "target \(target)", "library \(library)"]
        out += packages.sorted { $0.key < $1.key }.map { "package \($0.key) \($0.value)" }
        out += lines.map { "line \($0.report.rawValue) \($0.package) \(Self.escaped($0.text))" }
        out += problems.map { "problem \($0.package) \(Self.escaped($0.text))" }
        for one in stack {
            out.append((["frame", Self.escaped(one.symbol), "\(one.frame)", one.isShown ? "shown" : "own", one.isKnown ? "\(one.depth)" : "unknown"]
                + one.through.sorted { $0.key < $1.key }.map { "\($0.value) \(Self.escaped($0.key))" }).joined(separator: "\t"))
            out += one.said.map { "said \(Self.escaped($0))" }
        }
        out.append("end")
        return Array((out.joined(separator: "\n") + "\n").utf8)
    }

    /// `nil` if it is not one of these, or is cut short.
    init?(_ bytes: [UInt8]) {
        var all = bytes.split(separator: 0x0A, omittingEmptySubsequences: false).map { String(decoding: $0, as: UTF8.self) }
        guard all.popLast() == "", all.popLast() == "end", all.first == Self.first else { return nil }
        for line in all.dropFirst() {
            if line.hasPrefix("frame\t") {
                let parts = line.components(separatedBy: "\t")
                guard parts.count >= 5, let frame = Int(parts[2]), ["shown", "own"].contains(parts[3]) else { return nil }
                var one = StackEntry(symbol: Self.unescaped(parts[1]), frame: frame, isShown: parts[3] == "shown")
                one.isKnown = parts[4] != "unknown"
                if one.isKnown {
                    guard let depth = Int(parts[4]) else { return nil }
                    one.depth = depth
                }
                for part in parts.dropFirst(5) {
                    guard let space = part.firstIndex(of: " "), let bytes = Int(part[..<space]) else { return nil }
                    one.through[Self.unescaped(String(part[part.index(after: space)...]))] = bytes
                }
                stack.append(one)
                continue
            }
            guard let space = line.firstIndex(of: " ") else { return nil }
            let value = String(line[line.index(after: space)...])
            func parts(_ count: Int) -> [String]? {
                let found = value.split(separator: " ", maxSplits: count - 1, omittingEmptySubsequences: false).map(String.init)
                return found.count == count ? found : nil
            }
            switch line[..<space] {
            case "image": image = value
            case "target": target = value
            case "library": library = value
            case "package":
                guard let found = parts(2) else { return nil }
                packages[found[0]] = found[1]
            case "line":
                guard let found = parts(3), let report = AuditReport(rawValue: found[0]) else { return nil }
                lines.append((report, found[1], Self.unescaped(found[2])))
            case "problem":
                guard let found = parts(2) else { return nil }
                problems.append((found[0], Self.unescaped(found[1])))
            case "said":
                guard !stack.isEmpty else { return nil }
                stack[stack.count - 1].said.append(Self.unescaped(value))
            default: return nil
            }
        }
        if image.isEmpty || library.isEmpty { return nil }
    }
}

/// What `audit` knows of the images of a program beside the packages that are
/// there with their sources: the system's image, and the record of each library.
struct OtherImages {
    var found: [AuditRecord] = []
    /// What is not known, without which an audit is not complete.
    var problems: [String] = []
}

extension Images {
    /// `known` are the packages that are audited from their sources.
    func others(known hashes: [String: String]) -> OtherImages? {
        let known = Set(hashes.keys)
        var made = OtherImages()
        if graph.root.images.contains(where: { graph.isLoaded($0, target) }) {
            guard let part = systemPart() else { return nil }
            var packages: [String: [SourceFileAST]] = [:]
            for file in part.files {
                // Each is called `package/file`.
                guard let ast = part.typed.asts[file], let package = part.names[file]?.split(separator: "/").first.map(String.init),
                      package != StartCheck.package else { continue }
                packages[package, default: []].append(ast)
            }
            var one = AuditRecord()
            one.image = part.image.name
            one.read(packages.map { ($0.key, $0.value) }, of: sources) { Audit(asts: $0, sources: sources, typed: part.typed, targetOnly: true, names: part.names) }
            made.found.append(one)
        }
        guard let (found, problems) = records(known: known) else { return nil }
        made.found += found
        made.problems = problems
        // A package is listed once, which says all only if it is the same.
        var seen = hashes
        for one in made.found {
            for (package, hash) in one.packages.sorted(by: { $0.key < $1.key }) {
                if let other = seen[package], other != hash {
                    made.problems.append("the package `\(package)` in the image `\(one.image)` is another than that in the rest of the program, and is not listed (§13.1)")
                }
                seen[package] = seen[package] ?? hash
            }
        }
        return made
    }

    /// The record of each library that is not built here, and of which there is none.
    func records(known: Set<String>) -> (found: [AuditRecord], problems: [String])? {
        var made: (found: [AuditRecord], problems: [String]) = ([], [])
        let config = graph.targets[target]!, system = config.system?.image
        guard let outside = outside() else { return nil }
        let homes = outside.values.filter { !$0.isCopy }.sorted { $0.package < $1.package }
        var folders: [String: String] = [:]
        for one in homes where one.image != system { folders[one.image] = one.folder }
        // Those that come with them, but for what is built here.
        for one in homes {
            for (image, package) in one.images where image != system && folders[image] == nil && !known.contains(package) { folders[image] = one.folder }
        }
        for (image, folder) in folders.sorted(by: { $0.key < $1.key }) {
            let path = folder + "/" + AuditRecord.fileName(image, target)
            let library = folder + "/lib\(image).\(config.osName == "macos" ? "dylib" : "so")"
            guard let bytes = FileManager.default.contents(atPath: path) else {
                made.problems.append("the library `\(image)` is not audited: its record `\(path)` is missing (§13.1)")
                continue
            }
            guard let one = AuditRecord([UInt8](bytes)), one.image == image, one.target == target else {
                made.problems.append("the library `\(image)` is not audited: `\(path)` is not a record of it that this compiler can read (§13.1)")
                continue
            }
            guard let code = FileManager.default.contents(atPath: library) else {
                made.problems.append("the library `\(image)` is not audited: `\(library)` is missing, and its record is of one build of it (§13.1)")
                continue
            }
            if SHA256.hash([UInt8](code)) != one.library {
                made.problems.append("the library `\(image)` is not audited: its record `\(path)` is of another build than `\(library)` (§13.1)")
                continue
            }
            made.found.append(one)
        }
        return made
    }
}
