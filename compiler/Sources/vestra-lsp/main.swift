import Foundation
import VestraLSP

let args = Array(CommandLine.arguments.dropFirst())
if args.contains("--version") || args.contains("-v") {
    print("\(LSPServer.serverName) \(LSPServer.serverVersion)")
    exit(0)
}
if args.contains("--help") || args.contains("-h") {
    print("""
    Usage: vestra-lsp [--version | --help]

    Language Server Protocol (LSP) server for Vestra (.vst) over stdio.
    Provides document formatting, range formatting, and live syntax diagnostics.
    """)
    exit(0)
}

// Run the LSP loop on a thread with a generous stack size so deeply nested syntax trees
// never overflow the default main thread stack.
let thread = Thread {
    let server = LSPServer(transport: StdioTransport())
    exit(server.run())
}
thread.stackSize = 64 << 20
thread.start()
dispatchMain()
