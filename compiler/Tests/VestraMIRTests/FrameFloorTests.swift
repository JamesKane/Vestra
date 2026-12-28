import Testing
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
@testable import VestraMIR

/// What §12.7 counts of a frame, on hand-made MIR.
@Suite("Frame floor")
struct FrameFloorTests {
    private let span: SourceSpan
    private let unit: TypeID
    private let number: TypeID

    init() {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let file = sources.addFile(path: "v.vst", content: "module v")
        let ast = Parser.parse(file: sources.file(for: file), diagnostics: diagnostics)
        let program = TypeChecker(diagnostics: diagnostics, target: .macOSArm64).check(libFiles: [], sourceFiles: [ast])
        span = SourceSpan(fileID: file, start: 0, end: 0)
        unit = program.types.unitType
        number = program.types.intType
    }

    /// `_0` is the result, `_1` the fiber's record, `_2` to `_5` are of `kind`.
    /// Callee 1 suspends.
    private func counted(_ kind: MIRLocal.Kind, _ blocks: [([Statement], Terminator)]) -> [LocalID] {
        var f = MIRFunction(symbolName: "f", convention: .vestra, result: unit, span: span)
        f.locals = [MIRLocal(type: .value(unit), kind: .result, span: span),
                    MIRLocal(type: .value(number), kind: .parameter(0), span: span)]
        f.locals += (2...5).map { _ in MIRLocal(type: .value(number), kind: kind, span: span) }
        f.parameters = [MIRParameter(local: 1, byPointer: false)]
        f.suspendLocal = 1
        f.blocks = blocks.map { statements, terminator in
            var block = MIRBlock(span: span)
            block.statements = statements.map { ($0, span) }
            block.terminator = terminator
            return block
        }
        var callee = MIRFunction(symbolName: "g", convention: .vestra, result: unit, span: span)
        callee.locals = f.locals
        callee.suspendLocal = 1
        var program = MIRProgram()
        program.functions = [f, callee]
        return FrameFloor.locals(of: f, program: program, keeps: { _ in false })
    }

    private func set(_ local: LocalID) -> Statement { .assign(.local(local), .use(.constant(.int(1, number)))) }
    private func pause(_ arguments: Operand...) -> Statement {
        .call(Call(callee: 1, arguments: arguments), destination: nil)
    }
    private func read(_ local: LocalID, into: LocalID = 5) -> Statement {
        .assign(.local(into), .use(.copy(.local(local))))
    }

    @Test("A moved argument is not counted, a copied one is")
    func arguments() {
        #expect(counted(.temporary, [([set(2), set(3), pause(.move(.local(2)), .copy(.local(3)))], .returnNormally)]) == [3])
        #expect(counted(.binding("x"), [([set(2), set(3), pause(.move(.local(2)), .copy(.local(3)))], .returnNormally)]) == [3])
    }

    @Test("A temporary counts until it is destroyed; a dead variable does not")
    func liveness() {
        let body: [Statement] = [set(2), set(3), read(3), .scopeEnd([3, 5]), pause()]
        #expect(counted(.temporary, [(body, .returnNormally)]) == [2])
        #expect(counted(.binding("x"), [(body, .returnNormally)]) == [])
    }

    @Test("A variable that is used, dropped or whose address is taken counts")
    func uses() {
        #expect(counted(.binding("x"), [([set(2), pause(), read(2)], .returnNormally)]) == [2])
        #expect(counted(.binding("x"), [([set(2), pause(), .drop(.local(2))], .returnNormally)]) == [2])
        #expect(counted(.binding("x"), [([set(2), .assign(.local(3), .addressOf(.local(2))), pause()], .returnNormally)]) == [2])
        #expect(counted(.binding("x"), [([set(2), pause(), set(2), read(2)], .returnNormally)]) == [])
    }

    @Test("What a later round of a loop reads counts")
    func loop() {
        #expect(counted(.binding("x"), [
            ([set(2)], .goto(1)),
            ([read(2), pause()], .branch(.constant(.bool(true)), then: 1, else: 2)),
            ([], .returnNormally),
        ]) == [2])
    }

    @Test("Moved on one branch, it may still be held")
    func branch() {
        #expect(counted(.temporary, [
            ([set(2), set(3)], .branch(.constant(.bool(true)), then: 1, else: 2)),
            ([.assign(.local(4), .use(.move(.local(2)))), .scopeEnd([4]), .assign(.local(4), .use(.move(.local(3)))), .scopeEnd([4])], .goto(3)),
            ([.assign(.local(4), .use(.move(.local(3)))), .scopeEnd([4])], .goto(3)),
            ([pause()], .returnNormally),
        ]) == [2])
    }

    @Test("What is held across either of two suspensions counts once each")
    func sum() {
        #expect(counted(.temporary, [
            ([set(2), pause(), .scopeEnd([2]), set(3), pause(), .scopeEnd([3])], .returnNormally)
        ]) == [2, 3])
    }
}
