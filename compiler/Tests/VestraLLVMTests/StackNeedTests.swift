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
        made.calls = calls.map { [.of($0, [])] }
        made.usesWorker = worker
        made.pauses = pauses
        return made
    }

    @Test("A frame, plus the largest of what it calls")
    func sums() throws {
        var needs = StackNeeds(
            summaries: [
                0: summary("a", calls: [1, 2], worker: true),
                1: summary("b", worker: true), 2: summary("c", pauses: true),
            ],
            frames: ["a": 100, "b": 20, "c": 30], savedSize: 160)
        let found = try needs.solve()
        #expect(found[1]?.own == 20 + 16)
        #expect(found[2]?.own == 30 + 160)
        #expect(found[0]?.own == 100 + 190)
    }

    @Test("What is counted stands where the generated frame is smaller")
    func floor() throws {
        var counted = summary("a")
        counted.floor = 64
        var needs = StackNeeds(summaries: [0: counted], frames: ["a": 16], savedSize: 0)
        #expect(try needs.solve()[0]?.own == 64)
        // Where every local has a slot of its own, it cannot be smaller.
        counted.keepsAll = true
        var unoptimized = StackNeeds(summaries: [0: counted], frames: ["a": 16], savedSize: 0)
        #expect(throws: StackNeeds.Failure.self) { try unoptimized.solve() }
    }

    @Test("A constant, or a constant plus the need of a source")
    func sourceTerms() throws {
        // `apply` calls what it is given, `keep` does not, `pass` passes its own
        // second source on, and `main` gives each a closure.
        var apply = summary("apply")
        apply.calls = [[.source(0)]]
        var pass = summary("pass")
        pass.calls = [[.of(0, [[.source(1)]])]]
        var main = summary("main")
        main.calls = [[.of(1, [[], [.of(3, [])]])]]
        var needs = StackNeeds(
            summaries: [0: apply, 1: pass, 2: main, 3: summary("closure")],
            frames: ["apply": 40, "pass": 48, "main": 16, "closure": 100], savedSize: 160)
        let found = try needs.solve()
        #expect(found[0]?[0] == 40)
        #expect(found[0]?[1] == 40)
        #expect(found[1]?[1] == Need.none)
        #expect(found[1]?[2] == 88)
        #expect(found[2]?.own == 16 + 100 + 88)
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
