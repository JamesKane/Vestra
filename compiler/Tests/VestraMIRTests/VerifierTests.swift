import Testing
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax
@testable import VestraMIR

/// Each rule of docs/09-backend.md §9.9 against hand-made MIR that breaks it.
@Suite("MIR verifier")
struct VerifierTests {
    private struct Module {
        let program: TypedProgram
        let properties: TypeProperties
        /// A struct with a `deinit`, a `linear` one and `Unit`.
        let owned: TypeID
        let linear: TypeID
        let span: SourceSpan

        var unit: TypeID { program.types.unitType }
    }

    private func module() throws -> Module {
        let sources = SourceManager()
        let diagnostics = DiagnosticEngine()
        let file = sources.addFile(path: "v.vst", content: """
        module v
        struct Owned { let n: Int; deinit {} }
        linear struct Once { let n: Int }
        """)
        let ast = Parser.parse(file: sources.file(for: file), diagnostics: diagnostics)
        let program = TypeChecker(diagnostics: diagnostics, target: .macOSArm64).check(libFiles: [], sourceFiles: [ast])
        #expect(!diagnostics.hasErrors)
        func type(_ name: String) throws -> TypeID {
            let index = try #require(program.symbols.symbols.firstIndex {
                if case .struct(let s) = $0 { return s.name == name }
                return false
            })
            return program.types.intern(.nominal(SymbolID(UInt32(index)), []))
        }
        return Module(
            program: program, properties: TypeProperties(program: program),
            owned: try type("Owned"), linear: try type("Once"), span: SourceSpan(fileID: file, start: 0, end: 0))
    }

    /// The rules broken by a function of one block: `_0` is the result, `_1`
    /// holds nothing yet.
    private func rules(
        _ m: Module, local: TypeID, _ statements: [Statement], _ terminator: Terminator = .returnNormally,
        noPanic: Bool = false
    ) -> Set<Int> {
        var f = MIRFunction(symbolName: "f", convention: .vestra, result: m.unit, span: m.span)
        f.locals = [
            MIRLocal(type: .value(m.unit), kind: .result, span: m.span),
            MIRLocal(type: .value(local), kind: .temporary, span: m.span),
        ]
        var block = MIRBlock(span: m.span)
        block.statements = statements.map { ($0, m.span) }
        block.terminator = terminator
        f.blocks = [block]
        f.isNoPanic = noPanic
        var program = MIRProgram()
        program.functions = [f]
        return Set(MIRVerifier(properties: m.properties).verify(program).map(\.rule))
    }

    private func make(_ m: Module, _ type: TypeID) -> Statement {
        .assign(.local(1), .aggregate(type, case: nil, [.constant(.int(1, m.program.types.intType))]))
    }

    @Test("Nothing is read once its storage has ended")
    func ended() throws {
        let m = try module()
        let number = m.program.types.intType
        let set = Statement.assign(.local(1), .use(.constant(.int(1, number))))
        let read = Statement.assign(.local(1), .use(.copy(.local(1))))
        #expect(rules(m, local: number, [set, .scopeEnd([1]), read]).contains(10))
        #expect(!rules(m, local: number, [set, .scopeEnd([1]), set, read]).contains(10))
    }

    @Test("a value made and dropped breaks nothing")
    func sound() throws {
        let m = try module()
        #expect(rules(m, local: m.owned, [make(m, m.owned), .drop(.local(1))]) == [])
    }

    @Test("types are concrete, targets exist, places are of their locals")
    func shape() throws {
        let m = try module()
        #expect(rules(m, local: m.program.types.intLiteralType, []) == [1])
        #expect(rules(m, local: m.owned, [], .goto(7)) == [3])
        #expect(rules(m, local: m.owned, [.drop(MIRPlace(.local(1), [.field(4)]))]) == [2])
    }

    @Test("nothing is read, overwritten or leaked")
    func initialization() throws {
        let m = try module()
        // Read before it is written.
        #expect(rules(m, local: m.owned, [.assign(.local(1), .use(.copy(.local(1))))]).contains(4))
        // Written over a live value.
        #expect(rules(m, local: m.owned, [make(m, m.owned), make(m, m.owned), .drop(.local(1))]) == [5])
        // Left alive at the return.
        #expect(rules(m, local: m.owned, [make(m, m.owned)]) == [6])
        #expect(rules(m, local: m.linear, [make(m, m.linear)]) == [6])
    }

    @Test("a `linear` value is not dropped")
    func linear() throws {
        let m = try module()
        #expect(rules(m, local: m.linear, [make(m, m.linear), .drop(.local(1))]) == [7])
    }

    @Test("`@nopanic` code has no check and no panic")
    func noPanic() throws {
        let m = try module()
        #expect(rules(m, local: m.owned, [], .panic, noPanic: true) == [8])
    }
}
