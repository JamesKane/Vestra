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

/// A constant that the link defines.
public struct NeedSymbol: Hashable, Sendable {
    public let instance: InstanceID
    /// 0 for what a function needs by itself, and `n + 1` for what it adds to
    /// the need of its source `n`.
    public let term: Int
    public var name: String { "__vestra_need.\(instance).\(term)" }
}

/// The need of one function: a constant, or a constant plus the need of one of
/// its sources, whichever is largest (§12.7).
public struct Need: Sendable {
    public var own: Int
    public var sources: [Int: Int] = [:]

    /// A term that no call of the source gives: below any need.
    public static let none = -(1 << 40)

    public subscript(term: Int) -> Int { term == 0 ? own : sources[term - 1] ?? Need.none }

    mutating func include(_ source: Int, _ value: Int) { sources[source] = max(sources[source] ?? value, value) }
}

public struct StackNeeds {
    public enum Failure: Error {
        /// The functions of a cycle, the first repeated at the end.
        case recursion([InstanceID])
        /// A function that LLVM did not report the frame of, or that was not
        /// written, which is a bug in the compiler.
        case noFrame(String)
    }

    private let summaries: [InstanceID: FiberSummary]
    private let frames: [String: Int]
    private let savedSize: Int
    private var known: [InstanceID: Need] = [:]
    private var path: [InstanceID] = []

    public init(summaries: [InstanceID: FiberSummary], frames: [String: Int], savedSize: Int) {
        self.summaries = summaries
        self.frames = frames
        self.savedSize = savedSize
    }

    /// The need of every suspending function; recursion is an error (§12.7).
    public mutating func solve() throws -> [InstanceID: Need] {
        for id in summaries.keys.sorted() { _ = try need(id) }
        return known
    }

    /// The largest of the terms, as a constant and what it adds to the sources.
    private mutating func largest(_ terms: [NeedTerm]) throws -> Need {
        var out = Need(own: Need.none)
        for term in terms {
            switch term {
            case .source(let index):
                out.include(index, 0)
            case .of(let callee, let arguments):
                let called = try need(callee)
                out.own = max(out.own, called.own)
                for (index, added) in called.sources.sorted(by: { $0.key < $1.key }) {
                    guard index < arguments.count else { throw Failure.noFrame("\(callee)") }
                    let given = try largest(arguments[index])
                    out.own = max(out.own, given.own + added)
                    for (source, value) in given.sources { out.include(source, value + added) }
                }
            }
        }
        return out
    }

    private mutating func need(_ id: InstanceID) throws -> Need {
        if let found = known[id] { return found }
        if let start = path.firstIndex(of: id) { throw Failure.recursion(Array(path[start...]) + [id]) }
        guard let summary = summaries[id] else { throw Failure.noFrame("\(id)") }
        guard var frame = frames[summary.symbol] else { throw Failure.noFrame(summary.symbol) }
        // What realigning the stack takes is not in what LLVM reports.
        if summary.alignment > 16 { frame += summary.alignment - 16 }
        path.append(id)
        var most = Need(own: 0)
        if summary.usesWorker { most.own = FiberRuntime.onWorkerSize }
        if summary.pauses { most.own = max(most.own, savedSize) }
        for call in summary.calls {
            let found = try largest(call)
            most.own = max(most.own, found.own)
            for (source, value) in found.sources { most.include(source, value) }
        }
        path.removeLast()
        most.own += frame
        for source in most.sources.keys { most.sources[source]! += frame }
        known[id] = most
        return most
    }
}
