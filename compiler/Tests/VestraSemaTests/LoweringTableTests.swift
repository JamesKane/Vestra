import Testing
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax

@Suite("What the checker records for code generation")
struct LoweringTableTests {
    private func check(_ source: String) -> (TypedProgram, SourceFileAST, FileID) {
        let sm = SourceManager()
        let diags = DiagnosticEngine()
        let fid = sm.addFile(path: "t.vst", content: source)
        let ast = Parser.parse(file: sm.file(for: fid), diagnostics: diags)
        let typed = TypeChecker(diagnostics: diags).check(libFiles: [], sourceFiles: [ast])
        #expect(!diags.hasErrors, "\(diags.diagnostics)")
        return (typed, ast, fid)
    }

    private func named(_ symbol: SymbolID, _ program: TypedProgram) -> String { program.symbols.name(of: symbol) }

    @Test("calls: the callee, the arguments of each parameter and the substitution")
    func calls() {
        let (program, _, file) = check("""
        module m
        struct P {
            let x: Int
            func get(plus n: Int = 1) -> Int { self.x + n }
            static func zero() -> P { P(x: 0) }
        }
        enum E { case one(Int), none }
        func pick[T: Copyable](_ a: T, _ b: T) -> T { a }
        func f(g: (Int) -> Int) -> Int {
            let p = P.zero()
            let e: E = .one(3)
            let q = E.one(4)
            let n = p.get()
            g(pick(n, 2))
        }
        """)
        let calls = Array((program.lowering.calls[file] ?? [:]).values)
        func call(_ matches: (CallInfo.Callee) -> Bool) -> [CallInfo] { calls.filter { matches($0.callee) } }

        let get = call { if case .method(let s) = $0 { return named(s, program) == "get" }; return false }
        #expect(get.map(\.parameters) == [[.defaulted]])
        let zero = call { if case .method(let s) = $0 { return named(s, program) == "zero" }; return false }
        #expect(zero.count == 1)
        let cases = call { if case .enumCase(_, let index) = $0 { return index == 0 }; return false }
        #expect(cases.map(\.parameters) == [[.written(0)], [.written(0)]])
        #expect(call { if case .construction = $0 { return true }; return false }.count == 1)
        #expect(call { if case .value = $0 { return true }; return false }.count == 1)
        let pick = call { if case .function(let s) = $0 { return named(s, program) == "pick" }; return false }
        #expect(pick.first?.parameters == [.written(0), .written(1)])
        #expect(pick.first.map { Array($0.substitution.values) } == [.type(program.types.intType)])
    }

    @Test("names and members resolve")
    func namesAndMembers() {
        let (program, _, file) = check("""
        module m
        struct P { let a: Int
            let b: Int }
        const K: Int = 3
        func f[const N: Int](p: P) -> Int { p.b + K + N }
        """)
        let names = Array((program.lowering.names[file] ?? [:]).values)
        #expect(names.contains(.local(.parameter(0))))
        #expect(names.contains { if case .constParameter(let s) = $0 { return named(s, program) == "N" }; return false })
        #expect(names.contains { if case .symbol(let s) = $0 { return named(s, program) == "K" }; return false })
        let members = Array((program.lowering.members[file] ?? [:]).values)
        #expect(members.contains { if case .field(let owner, 1) = $0 { return named(owner, program) == "P" }; return false })
    }

    @Test("coercions name their steps, innermost first")
    func coercions() {
        let (program, _, file) = check("""
        module m
        protocol Named { func name() -> Int }
        struct A { func name() -> Int { 1 } }
        extension A: Named {}
        func take(_ d: dyn Named) {}
        func view(_ s: Span[UInt8]) {}
        func f(s: MutSpan[UInt8]) {
            let a: Int?? = 1
            var w: Int? = nil
            w = 5
            take(A())
            view(s)
            let n: UInt8 = 2
        }
        """)
        let steps = (program.lowering.conversions[file] ?? [:]).values.map(\.steps)
        #expect(steps.contains([.wrapOptional, .wrapOptional]))
        #expect(steps.contains([.formDyn]))
        #expect(steps.contains([.viewMutSpanAsSpan]))
        // A literal still of no type of its own has one by its conversion.
        for (id, type) in program.exprTypes[file] ?? [:] where type == program.types.intLiteralType {
            #expect(program.lowering.conversions[file]?[id] != nil)
        }
    }

    @Test("pattern bindings, their modes and the cases they name")
    func patterns() {
        let (program, _, file) = check("""
        module m
        enum E { case one(Int), two(Int), none }
        struct C { const K: Int = 3 }
        func f(e: sink E, n: Int) {
            var v = E.one(1)
            match inout v { case .one(inout a): a += 1
                case _: () }
            match e { case .two(let b): ()
                case E.none: ()
                case _: () }
            match n { case C.K: ()
                case _: () }
        }
        """)
        let bindings = Array((program.lowering.patternBindings[file] ?? [:]).values)
        #expect(bindings.contains { $0.inInoutPattern && $0.isMutable })
        #expect(bindings.contains { !$0.inInoutPattern && !$0.isMutable && $0.type == program.types.intType })
        let references = Array((program.lowering.patternReferences[file] ?? [:]).values)
        #expect(references.contains { if case .enumCase(_, 2) = $0 { return true }; return false })
        #expect(references.contains { if case .constant = $0 { return true }; return false })
    }

    @Test("captures are listed in the order the body first names them (§5.5)")
    func captures() {
        let (program, _, file) = check("""
        module m
        func run[F: linear () -> Int](_ f: sink F) -> Int { f() }
        func look(_ f: () -> Int) -> Int { f() }
        func f() -> Int {
            var z = 1
            let a = 2
            return run({
                z += a
                return look({ a + z })
            })
        }
        """)
        let captured = (program.lowering.closureCaptures[file] ?? [:]).values
            .map { $0.map { "\($0.name)\($0.isMutated ? "!" : "")" } }
            .sorted { $0.joined() < $1.joined() }
        #expect(captured == [["a", "z"], ["z!", "a"]])
    }
}
