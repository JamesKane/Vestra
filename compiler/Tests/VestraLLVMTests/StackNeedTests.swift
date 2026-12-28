import Testing
import VestraLLVM
import VestraMIR

/// How much stack a suspending function needs (docs/10-fibers.md §5).
@Suite("Fiber stack needs")
struct StackNeedTests {
    @Test("The frame remark that LLVM prints")
    func remark() throws {
        let plain = try #require(FrameSizes.parse("96 stack bytes in function '_Vm.body'"))
        #expect(plain.function == "_Vm.body" && plain.size == 96)
        let placed = try #require(FrameSizes.parse("m.vst:3:0: 4128 stack bytes in function '_Vm.f[Int]'"))
        #expect(placed.function == "_Vm.f[Int]" && placed.size == 4128)
        #expect(FrameSizes.parse("5 instructions in function") == nil)
    }

    private func summary(_ symbol: String, calls: [InstanceID] = [], worker: Bool = false, pauses: Bool = false) -> FiberSummary {
        var made = FiberSummary()
        made.symbol = symbol
        made.calls = calls
        made.usesWorker = worker
        made.pauses = pauses
        return made
    }

    @Test("A frame, plus the largest of what it calls")
    func sums() throws {
        var aligned = summary("c", pauses: true)
        aligned.alignment = 64
        var needs = StackNeeds(
            summaries: [
                0: summary("a", calls: [1, 2], worker: true),
                1: summary("b", worker: true), 2: aligned,
            ],
            frames: ["a": 100, "b": 20, "c": 30], savedSize: 160)
        let found = try needs.solve()
        #expect(found[1] == 20 + 16)
        #expect(found[2] == 30 + 48 + 160)
        #expect(found[0] == 100 + 238)
    }

    @Test("Recursion, and a frame that was not reported")
    func failures() {
        var recursive = StackNeeds(
            summaries: [0: summary("a", calls: [1]), 1: summary("b", calls: [0])],
            frames: ["a": 1, "b": 1], savedSize: 160)
        #expect(throws: StackNeeds.Failure.self) { try recursive.solve() }
        var missing = StackNeeds(summaries: [0: summary("a")], frames: [:], savedSize: 160)
        #expect(throws: StackNeeds.Failure.self) { try missing.solve() }
    }
}
