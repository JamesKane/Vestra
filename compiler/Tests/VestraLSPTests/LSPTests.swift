import Foundation
import Testing
import VestraLSP

private final class MockTransport: LSPTransport {
    private var incoming: [Data]
    private var readIndex = 0
    var outgoing: [JSONValue] = []

    init(messages: [JSONValue]) {
        self.incoming = messages.compactMap { try? $0.encode() }
    }

    func readMessage() -> Data? {
        guard readIndex < incoming.count else { return nil }
        let msg = incoming[readIndex]
        readIndex += 1
        return msg
    }

    func writeMessage(_ body: Data) {
        if let decoded = try? JSONValue.decode(from: body) {
            outgoing.append(decoded)
        }
    }
}

private func applyLSPTextEdits(to original: String, edits: [JSONValue], encoding: PositionEncoding = .utf16) -> String {
    var result = original
    for edit in edits {
        let range = LSPRange.from(edit["range"])
        let newText = edit["newText"]?.stringValue ?? ""
        result = DocumentIndex.applyChange(to: result, range: range, newText: newText, encoding: encoding)
    }
    return result
}

@Test func lspLifecycleAndCapabilities() {
    let transport = MockTransport(messages: [
        .object([
            "jsonrpc": .string("2.0"),
            "id": .int(1),
            "method": .string("initialize"),
            "params": .object([
                "processId": .null,
                "rootUri": .null,
                "capabilities": .object([:]),
            ]),
        ]),
        .object([
            "jsonrpc": .string("2.0"),
            "method": .string("initialized"),
            "params": .object([:]),
        ]),
        .object([
            "jsonrpc": .string("2.0"),
            "id": .int(2),
            "method": .string("shutdown"),
        ]),
        .object([
            "jsonrpc": .string("2.0"),
            "method": .string("exit"),
        ]),
    ])

    let server = LSPServer(transport: transport)
    let code = server.run()
    #expect(code == 0)
    #expect(transport.outgoing.count == 2)

    let initResp = transport.outgoing[0]
    #expect(initResp["id"] == .int(1))
    let caps = initResp["result"]?["capabilities"]
    #expect(caps?["documentFormattingProvider"] == .bool(true))
    #expect(caps?["documentRangeFormattingProvider"] == .bool(true))
    #expect(caps?["positionEncoding"] == .string("utf-16"))

    let shutdownResp = transport.outgoing[1]
    #expect(shutdownResp["id"] == .int(2))
    #expect(shutdownResp["result"] == .null)
}

@Test func lspFormattingAndDiagnosticsWorkflow() {
    let uri = "file:///tmp/sample.vst"
    let messy = "module demo\nfunc add(_ a:Int,_ b:Int)->Int{\na+b\n}"

    let transport = MockTransport(messages: [
        .object([
            "jsonrpc": .string("2.0"),
            "id": .int(1),
            "method": .string("initialize"),
            "params": .object(["capabilities": .object([:])]),
        ]),
        .object([
            "jsonrpc": .string("2.0"),
            "method": .string("textDocument/didOpen"),
            "params": .object([
                "textDocument": .object([
                    "uri": .string(uri),
                    "languageId": .string("vestra"),
                    "version": .int(1),
                    "text": .string(messy),
                ]),
            ]),
        ]),
        .object([
            "jsonrpc": .string("2.0"),
            "id": .int(2),
            "method": .string("textDocument/formatting"),
            "params": .object([
                "textDocument": .object(["uri": .string(uri)]),
                "options": .object([
                    "tabSize": .int(4),
                    "insertSpaces": .bool(true),
                ]),
            ]),
        ]),
        // Introduce a syntax error via didChange
        .object([
            "jsonrpc": .string("2.0"),
            "method": .string("textDocument/didChange"),
            "params": .object([
                "textDocument": .object([
                    "uri": .string(uri),
                    "version": .int(2),
                ]),
                "contentChanges": .array([
                    .object(["text": .string("module demo\nfunc broken( {\n")]),
                ]),
            ]),
        ]),
        // Formatting on broken syntax returns empty edits rather than corrupting text
        .object([
            "jsonrpc": .string("2.0"),
            "id": .int(3),
            "method": .string("textDocument/formatting"),
            "params": .object([
                "textDocument": .object(["uri": .string(uri)]),
                "options": .object([
                    "tabSize": .int(4),
                    "insertSpaces": .bool(true),
                ]),
            ]),
        ]),
        // Closing document clears diagnostics
        .object([
            "jsonrpc": .string("2.0"),
            "method": .string("textDocument/didClose"),
            "params": .object([
                "textDocument": .object(["uri": .string(uri)]),
            ]),
        ]),
        .object(["jsonrpc": .string("2.0"), "id": .int(4), "method": .string("shutdown")]),
        .object(["jsonrpc": .string("2.0"), "method": .string("exit")]),
    ])

    let server = LSPServer(transport: transport)
    #expect(server.run() == 0)

    // Outgoing messages:
    // 0: initialize response
    // 1: publishDiagnostics (didOpen - empty)
    // 2: formatting response (id 2)
    // 3: publishDiagnostics (didChange - syntax error)
    // 4: formatting response (id 3 - empty due to syntax error)
    // 5: publishDiagnostics (didClose - cleared)
    // 6: shutdown response
    #expect(transport.outgoing.count == 7)

    let openDiags = transport.outgoing[1]
    #expect(openDiags["method"] == .string("textDocument/publishDiagnostics"))
    #expect(openDiags["params"]?["diagnostics"]?.arrayValue?.isEmpty == true)

    let fmtResp = transport.outgoing[2]
    #expect(fmtResp["id"] == .int(2))
    let edits = fmtResp["result"]?.arrayValue ?? []
    #expect(!edits.isEmpty)
    let applied = applyLSPTextEdits(to: messy, edits: edits)
    #expect(applied == "module demo\nfunc add(_ a: Int, _ b: Int) -> Int {\n    a + b\n}\n")

    let errDiags = transport.outgoing[3]
    #expect(errDiags["method"] == .string("textDocument/publishDiagnostics"))
    let diagList = errDiags["params"]?["diagnostics"]?.arrayValue ?? []
    #expect(!diagList.isEmpty)
    #expect(diagList[0]["code"] == .string("syntax"))
    #expect(diagList[0]["source"] == .string("vestra"))

    let brokenFmtResp = transport.outgoing[4]
    #expect(brokenFmtResp["id"] == .int(3))
    #expect(brokenFmtResp["result"] == .array([]))

    let closeDiags = transport.outgoing[5]
    #expect(closeDiags["method"] == .string("textDocument/publishDiagnostics"))
    #expect(closeDiags["params"]?["diagnostics"]?.arrayValue?.isEmpty == true)
}

@Test func lspRangeFormattingAndUTF16Positions() {
    let uri = "file:///tmp/unicode.vst"
    // Include multi-byte UTF-8 / surrogate-pair emoji inside a comment to verify UTF-16 column math.
    let doc = "module u\n// rocket 🚀\nfunc a(){\nlet x=1\n}\nfunc b(){\nlet y=2+3\n}\n"

    let transport = MockTransport(messages: [
        .object([
            "jsonrpc": .string("2.0"),
            "id": .int(1),
            "method": .string("initialize"),
            "params": .object(["capabilities": .object([:])]),
        ]),
        .object([
            "jsonrpc": .string("2.0"),
            "method": .string("textDocument/didOpen"),
            "params": .object([
                "textDocument": .object([
                    "uri": .string(uri),
                    "version": .int(1),
                    "text": .string(doc),
                ]),
            ]),
        ]),
        .object([
            "jsonrpc": .string("2.0"),
            "id": .int(2),
            "method": .string("textDocument/rangeFormatting"),
            "params": .object([
                "textDocument": .object(["uri": .string(uri)]),
                "range": .object([
                    "start": .object(["line": .int(5), "character": .int(0)]),
                    "end": .object(["line": .int(8), "character": .int(0)]),
                ]),
                "options": .object([
                    "tabSize": .int(4),
                    "insertSpaces": .bool(true),
                ]),
            ]),
        ]),
        .object(["jsonrpc": .string("2.0"), "id": .int(3), "method": .string("shutdown")]),
        .object(["jsonrpc": .string("2.0"), "method": .string("exit")]),
    ])

    let server = LSPServer(transport: transport)
    #expect(server.run() == 0)

    let rangeResp = transport.outgoing[2]
    #expect(rangeResp["id"] == .int(2))
    let edits = rangeResp["result"]?.arrayValue ?? []
    #expect(edits.count == 1)

    let applied = applyLSPTextEdits(to: doc, edits: edits, encoding: .utf16)
    // Only `func b` was formatted; `func a` remained untouched.
    #expect(applied == "module u\n// rocket 🚀\nfunc a(){\nlet x=1\n}\nfunc b() {\n    let y = 2 + 3\n}\n")
}

@Test func lspMinimalEditEdgeCases() {
    let cases: [(name: String, original: String, expected: String)] = [
        ("missing final newline", "module m\nfunc f() {}", "module m\nfunc f() {}\n"),
        ("extra blank lines", "module m\n\n\n\nfunc f() {}\n\n\n", "module m\n\nfunc f() {}\n"),
        ("crlf endings", "module m\r\nfunc f(){\r\nlet x=1\r\n}\r\n", "module m\nfunc f() {\n    let x = 1\n}\n"),
        ("whitespace only", "   \n\t\n  ", ""),
        ("middle edit only", "module m\nfunc a() {}\nfunc b(){let x=1}\nfunc c() {}\n", "module m\nfunc a() {}\nfunc b() { let x = 1 }\nfunc c() {}\n"),
    ]

    for tc in cases {
        let uri = "file:///tmp/edge.vst"
        let transport = MockTransport(messages: [
            .object(["jsonrpc": .string("2.0"), "id": .int(1), "method": .string("initialize"), "params": .object(["capabilities": .object([:])])]),
            .object(["jsonrpc": .string("2.0"), "method": .string("textDocument/didOpen"), "params": .object([
                "textDocument": .object(["uri": .string(uri), "version": .int(1), "text": .string(tc.original)])
            ])]),
            .object(["jsonrpc": .string("2.0"), "id": .int(2), "method": .string("textDocument/formatting"), "params": .object([
                "textDocument": .object(["uri": .string(uri)]),
                "options": .object(["tabSize": .int(4), "insertSpaces": .bool(true)]),
            ])]),
            .object(["jsonrpc": .string("2.0"), "id": .int(3), "method": .string("shutdown")]),
            .object(["jsonrpc": .string("2.0"), "method": .string("exit")]),
        ])
        let server = LSPServer(transport: transport)
        #expect(server.run() == 0, "Failed case: \(tc.name)")
        let edits = transport.outgoing[2]["result"]?.arrayValue ?? []
        let applied = applyLSPTextEdits(to: tc.original, edits: edits)
        #expect(applied == tc.expected, "Mismatch for case: \(tc.name)")
    }
}

@Test func lspStdioTransportFramingRoundTrip() throws {
    let pipe = Pipe()
    let outPipe = Pipe()
    let transport = StdioTransport(
        inputFD: pipe.fileHandleForReading.fileDescriptor,
        outputFD: outPipe.fileHandleForWriting.fileDescriptor
    )

    let initMsg = #"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#
    let shutdownMsg = #"{"jsonrpc":"2.0","id":2,"method":"shutdown"}"#
    let exitMsg = #"{"jsonrpc":"2.0","method":"exit"}"#

    func frame(_ s: String) -> Data {
        let body = Data(s.utf8)
        let header = Data("Content-Length: \(body.count)\r\n\r\n".utf8)
        return header + body
    }

    var input = Data()
    input.append(frame(initMsg))
    input.append(frame(shutdownMsg))
    input.append(frame(exitMsg))
    pipe.fileHandleForWriting.write(input)
    try pipe.fileHandleForWriting.close()

    let server = LSPServer(transport: transport)
    let exitCode = server.run()
    try outPipe.fileHandleForWriting.close()
    #expect(exitCode == 0)

    let outData = outPipe.fileHandleForReading.readDataToEndOfFile()
    let outStr = String(decoding: outData, as: UTF8.self)
    #expect(outStr.contains("Content-Length:"))
    #expect(outStr.contains("\"documentFormattingProvider\":true"))
    #expect(outStr.contains("\"result\":null"))
}
