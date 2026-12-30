import CLLVM
import Foundation
import VestraMIR

// The stack each suspending function needs (docs/10-fibers.md §5): its frame,
// which LLVM reports once the object is written, plus the largest need among
// what it calls.

/// What LLVM reports while an object is written: the sizes of frames, where
/// they are asked for, and its errors.
public final class FrameSizes {
    public private(set) var sizes: [String: Int] = [:]
    /// LLVM goes on past these, so whoever writes a file has to look.
    private(set) var errors: [String] = []

    public init() {}

    func addToEach(_ bytes: Int) { sizes = sizes.mapValues { $0 + bytes } }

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
        // `x86` would otherwise push the arguments of some calls, which is
        // stack that the report of a frame does not count.
        let third = strdup("-no-x86-call-frame-opt")
        var list: [UnsafePointer<CChar>?] = [UnsafePointer(first), UnsafePointer(second), UnsafePointer(third)]
        LLVMParseCommandLineOptions(Int32(list.count), &list, "")
    }()

    /// Records what is reported in `context` from now on.
    func listen(to context: LLVMContextRef, measuring: Bool) {
        if measuring { _ = Self.enabled }
        LLVMContextSetDiagnosticHandler(context, { info, opaque in
            let text = LLVMGetDiagInfoDescription(info)!
            let message = String(cString: text)
            LLVMDisposeMessage(text)
            let sizes = Unmanaged<FrameSizes>.fromOpaque(opaque!).takeUnretainedValue()
            if LLVMGetDiagInfoSeverity(info) == LLVMDSRemark {
                if let found = FrameSizes.parse(message) { sizes.sizes[found.function] = found.size }
            } else if LLVMGetDiagInfoSeverity(info) == LLVMDSError {
                sizes.errors.append(message)
            } else if LLVMGetDiagInfoSeverity(info) != LLVMDSNote {
                FileHandle.standardError.write(Data("llvm: \(message)\n".utf8))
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

/// One function of the chain that makes a need what it is.
public enum NeedStep: Sendable, Equatable {
    case function(InstanceID)
    /// A declared budget, in bytes as they count here.
    case budget(Int)
}

/// The need of one function: a constant, or a constant plus the need of one of
/// its sources, whichever is largest (§12.7).
public struct Need: Sendable {
    public var own: Int
    public var sources: [Int: Int] = [:]
    /// What is below the function where each constant is largest.
    public var chain: [NeedStep] = []
    public var sourceChains: [Int: [NeedStep]] = [:]

    /// A term that no call of the source gives: below any need.
    public static let none = -(1 << 40)

    public subscript(term: Int) -> Int { term == 0 ? own : sources[term - 1] ?? Need.none }

    mutating func include(_ value: Int, _ chain: [NeedStep]) {
        if value > own { (own, self.chain) = (value, chain) }
    }

    mutating func include(source: Int, _ value: Int, _ chain: [NeedStep]) {
        if value > sources[source] ?? Need.none { (sources[source], sourceChains[source]) = (value, chain) }
    }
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
    /// What every budget is multiplied by (§12.7).
    private let factor: Int
    private var known: [InstanceID: Need] = [:]
    private var path: [InstanceID] = []

    public init(summaries: [InstanceID: FiberSummary], frames: [String: Int], savedSize: Int, factor: Int = 1) {
        self.summaries = summaries
        self.frames = frames
        self.savedSize = savedSize
        self.factor = factor
    }

    /// The need of every suspending function; recursion is an error (§12.7).
    public mutating func solve() throws -> [InstanceID: Need] {
        for id in summaries.keys.sorted() { _ = try need(id) }
        return known
    }

    /// A budget as it counts in this build, never more than a need can be.
    public func scaled(_ bytes: UInt64) -> Int {
        let (made, overflow) = Int(clamping: bytes).multipliedReportingOverflow(by: factor)
        return overflow || made > 1 << 40 ? 1 << 40 : made
    }

    /// The largest of the terms, as a constant and what it adds to the sources.
    private mutating func largest(_ terms: [NeedTerm]) throws -> Need {
        var out = Need(own: Need.none)
        for term in terms {
            switch term {
            case .source(let index):
                out.include(source: index, 0, [])
            case .of(let callee, let arguments):
                let called = try need(callee)
                out.include(called.own, [.function(callee)] + called.chain)
                for (index, added) in called.sources.sorted(by: { $0.key < $1.key }) {
                    guard index < arguments.count else { throw Failure.noFrame("\(callee)") }
                    let given = try largest(arguments[index])
                    let through = [.function(callee)] + (called.sourceChains[index] ?? [])
                    out.include(given.own + added, through + given.chain)
                    for (source, value) in given.sources.sorted(by: { $0.key < $1.key }) {
                        out.include(source: source, value + added, through + (given.sourceChains[source] ?? []))
                    }
                }
            case .budget(let bytes, let arguments):
                let size = scaled(bytes)
                var passed = Need(own: 0)
                for argument in arguments {
                    let given = try largest(argument)
                    passed.include(given.own, given.chain)
                    for (source, value) in given.sources.sorted(by: { $0.key < $1.key }) {
                        passed.include(source: source, value, given.sourceChains[source] ?? [])
                    }
                }
                let through = [NeedStep.budget(size)]
                out.include(size + passed.own, through + passed.chain)
                for (source, value) in passed.sources.sorted(by: { $0.key < $1.key }) {
                    out.include(source: source, size + value, through + (passed.sourceChains[source] ?? []))
                }
            }
        }
        return out
    }

    /// The frame of a function as it was generated.
    public func generatedFrame(_ id: InstanceID) throws -> Int {
        guard let summary = summaries[id] else { throw Failure.noFrame("\(id)") }
        guard let frame = frames[summary.symbol] else { throw Failure.noFrame(summary.symbol) }
        // What is live across a suspension is all there.
        guard frame >= summary.pinned, !summary.keepsAll || frame >= summary.floor else {
            throw Failure.noFrame(summary.symbol)
        }
        return frame
    }

    /// The frame of a function, as it counts: no less than what §12.7 counts
    /// even if the code that was generated holds less.
    public func frame(_ id: InstanceID) throws -> Int {
        max(try generatedFrame(id), summaries[id]!.floor)
    }

    private mutating func need(_ id: InstanceID) throws -> Need {
        if let found = known[id] { return found }
        if let start = path.firstIndex(of: id) { throw Failure.recursion(Array(path[start...]) + [id]) }
        let frame = try frame(id)
        let summary = summaries[id]!
        path.append(id)
        var most = Need(own: 0)
        if summary.usesWorker { most.own = FiberRuntime.onWorkerSize }
        if summary.pauses { most.own = max(most.own, savedSize) }
        for call in summary.calls {
            let found = try largest(call)
            most.include(found.own, found.chain)
            for (source, value) in found.sources.sorted(by: { $0.key < $1.key }) {
                most.include(source: source, value, found.sourceChains[source] ?? [])
            }
        }
        path.removeLast()
        most.own += frame
        for source in most.sources.keys { most.sources[source]! += frame }
        known[id] = most
        return most
    }
}
