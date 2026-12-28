import Foundation
import VestraCore
import VestraDiagnostics
import VestraFormat
import VestraSyntax

/// Language Server Protocol (3.17) server for Vestra (`.vst`).
///
/// Provides:
/// - `textDocument/formatting`
/// - `textDocument/rangeFormatting`
/// - `textDocument/publishDiagnostics` (live lex/parse syntax diagnostics)
public final class LSPServer {
    public static let serverName = "vestra-lsp"
    public static let serverVersion = "0.1.0"

    private struct OpenDocument {
        var uri: String
        var version: Int?
        var text: String
    }

    private let transport: LSPTransport
    private var documents: [String: OpenDocument] = [:]
    private var positionEncoding: PositionEncoding = .utf16
    private var isInitialized: Bool = false
    private var isShuttingDown: Bool = false
    private var shouldExit: Bool = false
    private var exitCode: Int32 = 0

    public init(transport: LSPTransport) {
        self.transport = transport
    }

    /// Runs the JSON-RPC message loop until `exit` or EOF, returning the process exit code.
    public func run() -> Int32 {
        while !shouldExit, let data = transport.readMessage() {
            handleRawMessage(data)
        }
        return exitCode
    }

    /// Processes a single raw JSON-RPC message payload.
    public func handleRawMessage(_ data: Data) {
        let json: JSONValue
        do {
            json = try JSONValue.decode(from: data)
        } catch {
            sendError(id: .null, code: -32700, message: "Parse error: \(error.localizedDescription)")
            return
        }

        guard let method = json["method"]?.stringValue else {
            // Responses or malformed messages without a method are ignored.
            return
        }

        let id = json["id"]
        let params = json["params"]

        // `exit` is always handled immediately.
        if method == "exit" {
            exitCode = isShuttingDown ? 0 : 1
            shouldExit = true
            return
        }

        // Before `initialize`: reject requests with ServerNotInitialized (-32002), ignore notifications.
        if !isInitialized && method != "initialize" {
            if let id {
                sendError(id: id, code: -32002, message: "Server not initialized")
            }
            return
        }

        // After `shutdown`: reject further requests with InvalidRequest (-32600).
        if isShuttingDown {
            if let id {
                sendError(id: id, code: -32600, message: "Server is shutting down")
            }
            return
        }

        switch method {
        case "initialize":
            handleInitialize(id: id, params: params)

        case "initialized":
            break

        case "shutdown":
            isShuttingDown = true
            if let id {
                sendResponse(id: id, result: .null)
            }

        case "textDocument/didOpen":
            handleDidOpen(params: params)

        case "textDocument/didChange":
            handleDidChange(params: params)

        case "textDocument/didSave":
            handleDidSave(params: params)

        case "textDocument/didClose":
            handleDidClose(params: params)

        case "textDocument/formatting":
            handleFormatting(id: id, params: params)

        case "textDocument/rangeFormatting":
            handleRangeFormatting(id: id, params: params)

        case "$/cancelRequest", "$/setTrace":
            break

        default:
            if let id {
                sendError(id: id, code: -32601, message: "Method not found: \(method)")
            }
        }
    }

    // MARK: - Lifecycle

    private func handleInitialize(id: JSONValue?, params: JSONValue?) {
        // Respect client's preferred position encoding if it lists `utf-8` first, otherwise default to `utf-16`.
        if let encodings = params?["capabilities"]?["general"]?["positionEncodings"]?.arrayValue {
            let names = encodings.compactMap(\.stringValue)
            if names.first == PositionEncoding.utf8.rawValue {
                positionEncoding = .utf8
            } else {
                positionEncoding = .utf16
            }
        } else {
            positionEncoding = .utf16
        }

        isInitialized = true

        guard let id else { return }
        let capabilities: JSONValue = .object([
            "positionEncoding": .string(positionEncoding.rawValue),
            "textDocumentSync": .object([
                "openClose": .bool(true),
                "change": .int(1), // Full document sync (incremental edits also supported defensively)
                "save": .object([
                    "includeText": .bool(true),
                ]),
            ]),
            "documentFormattingProvider": .bool(true),
            "documentRangeFormattingProvider": .bool(true),
        ])

        sendResponse(
            id: id,
            result: .object([
                "capabilities": capabilities,
                "serverInfo": .object([
                    "name": .string(Self.serverName),
                    "version": .string(Self.serverVersion),
                ]),
            ])
        )
    }

    // MARK: - Document Synchronization & Diagnostics

    private func handleDidOpen(params: JSONValue?) {
        guard let td = params?["textDocument"],
              let uri = td["uri"]?.stringValue,
              let text = td["text"]?.stringValue
        else { return }
        let version = td["version"]?.intValue
        documents[uri] = OpenDocument(uri: uri, version: version, text: text)
        publishDiagnostics(forURI: uri, version: version, text: text)
    }

    private func handleDidChange(params: JSONValue?) {
        guard let td = params?["textDocument"],
              let uri = td["uri"]?.stringValue,
              let changes = params?["contentChanges"]?.arrayValue
        else { return }
        let version = td["version"]?.intValue
        var current = documents[uri]?.text ?? ""
        for change in changes {
            guard let text = change["text"]?.stringValue else { continue }
            let range = LSPRange.from(change["range"])
            current = DocumentIndex.applyChange(
                to: current,
                range: range,
                newText: text,
                encoding: positionEncoding
            )
        }
        documents[uri] = OpenDocument(uri: uri, version: version, text: current)
        publishDiagnostics(forURI: uri, version: version, text: current)
    }

    private func handleDidSave(params: JSONValue?) {
        guard let uri = params?["textDocument"]?["uri"]?.stringValue else { return }
        if let text = params?["text"]?.stringValue {
            let version = documents[uri]?.version
            documents[uri] = OpenDocument(uri: uri, version: version, text: text)
            publishDiagnostics(forURI: uri, version: version, text: text)
        } else if let doc = documents[uri] {
            publishDiagnostics(forURI: uri, version: doc.version, text: doc.text)
        }
    }

    private func handleDidClose(params: JSONValue?) {
        guard let uri = params?["textDocument"]?["uri"]?.stringValue else { return }
        documents.removeValue(forKey: uri)
        sendNotification(
            method: "textDocument/publishDiagnostics",
            params: .object([
                "uri": .string(uri),
                "diagnostics": .array([]),
            ])
        )
    }

    private func publishDiagnostics(forURI uri: String, version: Int?, text: String) {
        let path = filePath(fromURI: uri) ?? uri
        let file = SourceFile(id: FileID(0), path: path, content: text)
        let diagnostics = DiagnosticEngine()

        // Empty/whitespace-only buffers are allowed while typing without noisy "expected module" errors.
        if !text.allSatisfy({ $0 == " " || $0 == "\t" || $0 == "\r" || $0 == "\n" }) {
            _ = Parser.parse(file: file, diagnostics: diagnostics)
        }

        let docIndex = DocumentIndex(text: text)
        let lspDiags: [JSONValue] = diagnostics.diagnostics.map { diag in
            let range: LSPRange
            if let span = diag.primarySpan {
                range = docIndex.range(for: span, encoding: positionEncoding)
            } else {
                let zero = LSPPosition(line: 0, character: 0)
                range = LSPRange(start: zero, end: zero)
            }

            let severity: Int
            switch diag.severity {
            case .error: severity = 1
            case .warning: severity = 2
            case .note: severity = 3
            }

            var obj: [String: JSONValue] = [
                "range": range.json,
                "severity": .int(severity),
                "code": .string(diag.tag.rawValue),
                "source": .string("vestra"),
                "message": .string(diag.message),
            ]

            if !diag.labels.isEmpty {
                let related: [JSONValue] = diag.labels.map { label in
                    .object([
                        "location": .object([
                            "uri": .string(uri),
                            "range": docIndex.range(for: label.span, encoding: positionEncoding).json,
                        ]),
                        "message": .string(label.message),
                    ])
                }
                obj["relatedInformation"] = .array(related)
            }
            return .object(obj)
        }

        var paramsObj: [String: JSONValue] = [
            "uri": .string(uri),
            "diagnostics": .array(lspDiags),
        ]
        if let version {
            paramsObj["version"] = .int(version)
        }
        sendNotification(method: "textDocument/publishDiagnostics", params: .object(paramsObj))
    }

    // MARK: - Formatting

    private func handleFormatting(id: JSONValue?, params: JSONValue?) {
        guard let id else { return }
        guard let uri = params?["textDocument"]?["uri"]?.stringValue,
              let text = documentText(forURI: uri)
        else {
            sendResponse(id: id, result: .array([]))
            return
        }

        let options = parseFormatOptions(from: params?["options"])
        let path = filePath(fromURI: uri) ?? uri

        switch VestraFormatter.format(text, path: path, options: options) {
        case .syntaxError:
            // Do not alter documents with syntax errors; diagnostics are already published.
            sendResponse(id: id, result: .array([]))

        case .formatted(let formatted):
            guard let edit = VestraFormatter.minimalEdit(from: text, to: formatted) else {
                sendResponse(id: id, result: .array([]))
                return
            }
            let docIndex = DocumentIndex(text: text)
            let lspEdit = toLSPTextEdit(edit, docIndex: docIndex)
            sendResponse(id: id, result: .array([lspEdit]))
        }
    }

    private func handleRangeFormatting(id: JSONValue?, params: JSONValue?) {
        guard let id else { return }
        guard let uri = params?["textDocument"]?["uri"]?.stringValue,
              let range = LSPRange.from(params?["range"]),
              let text = documentText(forURI: uri)
        else {
            sendResponse(id: id, result: .array([]))
            return
        }

        let options = parseFormatOptions(from: params?["options"])
        let path = filePath(fromURI: uri) ?? uri

        let startLine = max(0, range.start.line)
        // Per LSP convention, a selection ending at column 0 of line N > startLine covers up to line N - 1.
        let endLine: Int
        if range.end.character == 0 && range.end.line > startLine {
            endLine = range.end.line - 1
        } else {
            endLine = max(startLine, range.end.line)
        }

        guard let edit = VestraFormatter.formatRange(
            text,
            startLine: startLine,
            endLine: endLine,
            path: path,
            options: options
        ) else {
            sendResponse(id: id, result: .array([]))
            return
        }

        let docIndex = DocumentIndex(text: text)
        let lspEdit = toLSPTextEdit(edit, docIndex: docIndex)
        sendResponse(id: id, result: .array([lspEdit]))
    }

    private func documentText(forURI uri: String) -> String? {
        if let open = documents[uri] {
            return open.text
        }
        if let path = filePath(fromURI: uri) {
            return try? String(contentsOfFile: path, encoding: .utf8)
        }
        return nil
    }

    private func parseFormatOptions(from value: JSONValue?) -> FormatOptions {
        let tabSize = value?["tabSize"]?.intValue ?? 4
        let insertSpaces = value?["insertSpaces"]?.boolValue ?? true
        let trimTrailing = value?["trimTrailingWhitespace"]?.boolValue ?? true
        let insertFinal = value?["insertFinalNewline"]?.boolValue ?? true
        let trimFinal = value?["trimFinalNewlines"]?.boolValue ?? true
        return FormatOptions(
            indentWidth: max(1, tabSize),
            useTabs: !insertSpaces,
            insertFinalNewline: insertFinal,
            trimTrailingWhitespace: trimTrailing,
            trimFinalNewlines: trimFinal
        )
    }

    private func toLSPTextEdit(_ edit: FormattedLineEdit, docIndex: DocumentIndex) -> JSONValue {
        let start = docIndex.position(line: edit.startLine, byteColumn: edit.startByteColumn, encoding: positionEncoding)
        let end = docIndex.position(line: edit.endLine, byteColumn: edit.endByteColumn, encoding: positionEncoding)
        return .object([
            "range": LSPRange(start: start, end: end).json,
            "newText": .string(edit.newText),
        ])
    }

    // MARK: - JSON-RPC Framing

    private func sendResponse(id: JSONValue, result: JSONValue) {
        let msg: JSONValue = .object([
            "jsonrpc": .string("2.0"),
            "id": id,
            "result": result,
        ])
        sendJSON(msg)
    }

    private func sendError(id: JSONValue, code: Int, message: String) {
        let msg: JSONValue = .object([
            "jsonrpc": .string("2.0"),
            "id": id,
            "error": .object([
                "code": .int(code),
                "message": .string(message),
            ]),
        ])
        sendJSON(msg)
    }

    private func sendNotification(method: String, params: JSONValue) {
        let msg: JSONValue = .object([
            "jsonrpc": .string("2.0"),
            "method": .string(method),
            "params": params,
        ])
        sendJSON(msg)
    }

    private func sendJSON(_ value: JSONValue) {
        if let data = try? value.encode() {
            transport.writeMessage(data)
        }
    }
}
