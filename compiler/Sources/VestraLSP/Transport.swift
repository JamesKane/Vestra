import Foundation

#if canImport(Darwin)
import Darwin
#elseif canImport(Glibc)
import Glibc
#endif

/// Abstraction over LSP JSON-RPC message framing (`Content-Length: N\r\n\r\n<payload>`).
public protocol LSPTransport: AnyObject {
    /// Reads the next complete JSON-RPC message body, or returns `nil` on EOF.
    func readMessage() -> Data?
    /// Writes a framed JSON-RPC message body and flushes immediately.
    func writeMessage(_ body: Data)
}

/// Framed JSON-RPC 2.0 transport over POSIX file descriptors (default: `stdin` / `stdout`).
public final class StdioTransport: LSPTransport {
    private let inputFD: Int32
    private let outputFD: Int32
    private var buffer: [UInt8] = []
    private var bufferOffset: Int = 0
    private var hitEOF: Bool = false

    public init(inputFD: Int32 = STDIN_FILENO, outputFD: Int32 = STDOUT_FILENO) {
        self.inputFD = inputFD
        self.outputFD = outputFD
    }

    public func readMessage() -> Data? {
        while true {
            // Read headers until blank line (`\r\n\r\n` or `\n\n`).
            var contentLength: Int? = nil
            var sawAnyHeader = false

            while true {
                guard let lineBytes = readHeaderLine() else {
                    return nil
                }
                if lineBytes.isEmpty {
                    if sawAnyHeader {
                        break
                    }
                    continue
                }
                sawAnyHeader = true
                let line = String(decoding: lineBytes, as: UTF8.self)
                if let colon = line.firstIndex(of: ":") {
                    let name = line[..<colon].trimmingCharacters(in: .whitespaces).lowercased()
                    let value = line[line.index(after: colon)...].trimmingCharacters(in: .whitespaces)
                    if name == "content-length", let n = Int(value), n >= 0 {
                        contentLength = n
                    }
                }
            }

            guard let length = contentLength else {
                continue
            }
            guard let body = readExactBytes(count: length) else {
                return nil
            }
            return Data(body)
        }
    }

    public func writeMessage(_ body: Data) {
        let header = "Content-Length: \(body.count)\r\n\r\n"
        var framed = [UInt8]()
        framed.reserveCapacity(header.utf8.count + body.count)
        framed.append(contentsOf: header.utf8)
        framed.append(contentsOf: body)
        writeAll(framed)
    }

    private func fillBuffer() -> Bool {
        if hitEOF { return false }
        if bufferOffset > 0 {
            if bufferOffset == buffer.count {
                buffer.removeAll(keepingCapacity: true)
            } else {
                buffer.removeFirst(bufferOffset)
            }
            bufferOffset = 0
        }
        var chunk = [UInt8](repeating: 0, count: 8192)
        while true {
            let n = read(inputFD, &chunk, chunk.count)
            if n > 0 {
                buffer.append(contentsOf: chunk[0..<n])
                return true
            } else if n == 0 {
                hitEOF = true
                return false
            } else if errno == EINTR {
                continue
            } else {
                hitEOF = true
                return false
            }
        }
    }

    private func readHeaderLine() -> [UInt8]? {
        var line: [UInt8] = []
        while true {
            if bufferOffset >= buffer.count {
                if !fillBuffer() {
                    return line.isEmpty ? nil : line
                }
            }
            let b = buffer[bufferOffset]
            bufferOffset += 1
            if b == 0x0A { // '\n'
                if line.last == 0x0D { // strip '\r'
                    line.removeLast()
                }
                return line
            }
            line.append(b)
        }
    }

    private func readExactBytes(count: Int) -> [UInt8]? {
        var out: [UInt8] = []
        out.reserveCapacity(count)
        while out.count < count {
            let available = buffer.count - bufferOffset
            if available <= 0 {
                if !fillBuffer() {
                    return nil
                }
                continue
            }
            let take = min(count - out.count, available)
            out.append(contentsOf: buffer[bufferOffset..<(bufferOffset + take)])
            bufferOffset += take
        }
        return out
    }

    private func writeAll(_ bytes: [UInt8]) {
        bytes.withUnsafeBytes { raw in
            guard let base = raw.baseAddress else { return }
            var written = 0
            while written < bytes.count {
                let n = write(outputFD, base.advanced(by: written), bytes.count - written)
                if n > 0 {
                    written += n
                } else if n < 0 && errno == EINTR {
                    continue
                } else {
                    return
                }
            }
        }
    }
}
