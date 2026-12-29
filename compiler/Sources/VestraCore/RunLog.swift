import Foundation

/// An opt-in record of what one run of the compiler refused, so that messages can
/// be improved from what is met. With `VESTRAC_LOG=<file>` each run appends one
/// line of JSON to that file. Nothing is sent anywhere. No source text is kept:
/// quoted names are taken out of messages, and a source file is known only by a
/// hash of its path.
public final class RunLog: @unchecked Sendable {
    public struct Entry: Codable, Hashable, Sendable {
        public let severity: String
        public let code: String
        public let message: String
        public let file: String?
        public let line: Int?

        public init(severity: String, code: String, message: String, file: String?, line: Int?) {
            self.severity = severity
            self.code = code
            self.message = message
            self.file = file
            self.line = line
        }
    }

    public struct Record: Codable, Sendable {
        public let time: String
        public let compiler: String
        public let command: String
        public let status: Int32
        /// Every source file that was read, so that an error's going can be told.
        public let files: [String]
        public let diagnostics: [Entry]

        public init(time: String, compiler: String, command: String, status: Int32, files: [String], diagnostics: [Entry]) {
            self.time = time
            self.compiler = compiler
            self.command = command
            self.status = status
            self.files = files
            self.diagnostics = diagnostics
        }
    }

    public static let shared = RunLog()

    private let lock = NSLock()
    private var files: Set<String> = []
    private var entries: [Entry] = []
    private var seen: Set<Entry> = []

    public init() {}

    /// The file asked for, or `nil` when no log is kept.
    public static var path: String? {
        ProcessInfo.processInfo.environment["VESTRAC_LOG"].flatMap { $0.isEmpty ? nil : $0 }
    }

    public func read(_ file: String) {
        guard Self.path != nil else { return }
        lock.withLock { _ = files.insert(Self.hash(file)) }
    }

    public func found(severity: String, code: String, message: String, file: String?, line: Int?) {
        guard Self.path != nil else { return }
        let entry = Entry(severity: severity, code: code, message: Self.template(message),
                          file: file.map(Self.hash), line: line)
        lock.withLock {
            // One engine may be written out more than once.
            if seen.insert(entry).inserted { entries.append(entry) }
        }
    }

    /// The first line of a message with what it quotes replaced, so that one
    /// mistake made with other names is the same message.
    public static func template(_ message: String) -> String {
        var out = String(message.split(separator: "\n").first ?? "")
        for (pattern, with) in [("`[^`]*`", "`…`"), ("'[^']*/[^']*'", "'…'"), ("(?<![\\w.])/[^\\s:]+", "…")] {
            out = out.replacingOccurrences(of: pattern, with: with, options: .regularExpression)
        }
        return out
    }

    /// FNV-1a of the absolute path.
    public static func hash(_ file: String) -> String {
        var value: UInt32 = 0x811c_9dc5
        for byte in URL(fileURLWithPath: file).standardizedFileURL.path.utf8 {
            value = (value ^ UInt32(byte)) &* 0x0100_0193
        }
        return String(value, radix: 16)
    }

    /// Appends this run's line, if a log is kept. A log that cannot be written
    /// never fails the run.
    public func finish(compiler: String, command: String, status: Int32) {
        guard let path = Self.path else { return }
        let record = lock.withLock {
            Record(time: ISO8601DateFormatter().string(from: Date()), compiler: compiler, command: command,
                   status: status, files: files.sorted(), diagnostics: entries)
        }
        let encoder = JSONEncoder()
        encoder.outputFormatting = [.sortedKeys, .withoutEscapingSlashes]
        guard var line = try? encoder.encode(record) else { return }
        line.append(0x0A)
        // One `write` to a file opened to append, so that runs at once do not mix.
        let descriptor = open(path, O_WRONLY | O_APPEND | O_CREAT, 0o600)
        guard descriptor >= 0 else { return }
        defer { close(descriptor) }
        line.withUnsafeBytes { _ = write(descriptor, $0.baseAddress, $0.count) }
    }
}
