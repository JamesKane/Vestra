import CLLVM
import Foundation
import VestraMIR

// The stack each suspending function needs (docs/10-fibers.md §5): its frame,
// which LLVM reports once the object is written, plus the largest need among
// what it calls.

/// The frame sizes that writing an object reports.
public final class FrameSizes {
    public private(set) var sizes: [String: Int] = [:]

    public init() {}

    /// "12 stack bytes in function 'name'", which may follow a source location.
    public static func parse(_ message: String) -> (function: String, size: Int)? {
        let marker = " stack bytes in function '"
        guard let found = message.range(of: marker), message.hasSuffix("'") else { return nil }
        let before = message[..<found.lowerBound]
        let digits = before.reversed().prefix { $0.isNumber }.reversed()
        guard let size = Int(String(digits)) else { return nil }
        return (String(message[found.upperBound...].dropLast()), size)
    }

    private static let enabled: Void = {
        // Kept for the life of the process, as LLVM may hold to them.
        let first = strdup("vestrac"), second = strdup("-pass-remarks-analysis=prologepilog")
        var list: [UnsafePointer<CChar>?] = [UnsafePointer(first), UnsafePointer(second)]
        LLVMParseCommandLineOptions(Int32(list.count), &list, "")
    }()

    /// Records what is reported in `context` from now on.
    func listen(to context: LLVMContextRef) {
        _ = Self.enabled
        LLVMContextSetDiagnosticHandler(context, { info, opaque in
            let text = LLVMGetDiagInfoDescription(info)!
            let message = String(cString: text)
            LLVMDisposeMessage(text)
            let sizes = Unmanaged<FrameSizes>.fromOpaque(opaque!).takeUnretainedValue()
            if LLVMGetDiagInfoSeverity(info) == LLVMDSRemark {
                if let found = FrameSizes.parse(message) { sizes.sizes[found.function] = found.size }
            } else if LLVMGetDiagInfoSeverity(info) != LLVMDSNote {
                fputs("llvm: \(message)\n", stderr)
            }
        }, Unmanaged.passUnretained(self).toOpaque())
    }
}

public struct StackNeeds {
    public enum Failure: Error {
        /// The functions of a cycle, the first repeated at the end.
        case recursion([InstanceID])
        /// A frame that LLVM did not report, which is a bug in the compiler.
        case noFrame(String)
    }

    private let summaries: [InstanceID: FiberSummary]
    private let frames: [String: Int]
    private let savedSize: Int
    private var known: [InstanceID: Int] = [:]
    private var path: [InstanceID] = []

    public init(summaries: [InstanceID: FiberSummary], frames: [String: Int], savedSize: Int) {
        self.summaries = summaries
        self.frames = frames
        self.savedSize = savedSize
    }

    /// The need of every suspending function; recursion is an error (§12.7).
    public mutating func solve() throws -> [InstanceID: Int] {
        for id in summaries.keys.sorted() { _ = try need(id) }
        return known
    }

    private mutating func need(_ id: InstanceID) throws -> Int {
        if let found = known[id] { return found }
        if let start = path.firstIndex(of: id) { throw Failure.recursion(Array(path[start...]) + [id]) }
        guard let summary = summaries[id] else { return 0 }
        guard var frame = frames[summary.symbol] else { throw Failure.noFrame(summary.symbol) }
        // What realigning the stack takes is not in what LLVM reports.
        if summary.alignment > 16 { frame += summary.alignment - 16 }
        path.append(id)
        var most = 0
        if summary.usesWorker { most = FiberRuntime.onWorkerSize }
        if summary.pauses { most = max(most, savedSize) }
        for callee in summary.calls { most = max(most, try need(callee)) }
        path.removeLast()
        known[id] = frame + most
        return frame + most
    }
}
