import Testing
import VestraComptime
import VestraCore
import VestraDiagnostics
import VestraSema
import VestraSyntax

@Suite("Layout against the specification")
struct LayoutTests {
    private func check(_ source: String, target: TargetConfig = .macOSArm64) -> (TypedProgram, DiagnosticEngine) {
        let sm = SourceManager()
        let diags = DiagnosticEngine()
        let fid = sm.addFile(path: "l.vst", content: source)
        let ast = Parser.parse(file: sm.file(for: fid), diagnostics: diags)
        let typed = TypeChecker(diagnostics: diags, target: target).check(libFiles: [], sourceFiles: [ast])
        _ = ComptimeEvaluator(program: typed, diagnostics: diags).runAll()
        return (typed, diags)
    }

    /// The size and alignment, which the checker's own question must answer alike.
    private func measure(_ type: TypeID, _ program: TypedProgram) -> [Int] {
        guard let full = TargetLayout(program: program).layout(of: type),
              let brief = program.rules.layout(of: type) else { return [] }
        #expect(full.size == brief.size && full.alignment == brief.align)
        return [full.size, full.alignment]
    }

    @Test("function values are one, two or three words (§7.4, §12.7)")
    func functionValues() throws {
        for (target, word) in [(TargetConfig.x86_64Linux, 8), (TargetConfig.wasm32, 4)] {
            let (program, _) = check("module m\n", target: target)
            let types = program.types
            let suspend = try #require(program.symbols.builtinCapabilities["Suspend"])
            let row = [CapEntry(cap: types.intern(.nominal(suspend, [])), isInout: false)]
            let pointer = types.function(traits: .pointer, returnType: types.unitType)
            let borrowed = types.function(isNonescaping: true, returnType: types.unitType)
            let suspending = types.function(isNonescaping: true, capabilities: row, returnType: types.unitType)
            let budgeted = types.function(traits: .pointer, capabilities: row, returnType: types.unitType)
            #expect(measure(pointer, program) == [word, word])
            #expect(measure(borrowed, program) == [word * 2, word])
            #expect(measure(suspending, program) == [word * 3, word])
            #expect(measure(budgeted, program) == [word, word])
            // §9: an optional function pointer is one word; a view has no promise.
            #expect(measure(types.optional(pointer), program) == [word, word])
            let interrupt = types.function(traits: [.pointer, .interrupt], returnType: types.unitType)
            #expect(measure(types.optional(interrupt), program) == [word, word])
            #expect(measure(types.optional(borrowed), program) == [word * 3, word])
            let ptr = types.intern(.nominal(program.symbols.ptrSym, [.type(types.uint8Type)]))
            #expect(measure(types.optional(ptr), program) == [word, word])
            #expect(measure(types.optional(types.optional(ptr)), program) == [word * 2, word])
            #expect(measure(types.intern(.nominal(program.symbols.fiberSym, [])), program) == [word, word])
            #expect(measure(types.strType, program) == [word * 2, word])
            #expect(measure(types.strConstType, program) == [word * 2, word])
        }
    }

    @Test("error sets are tagged unions, and `Result[T, Never]` is `T` (§9)")
    func errorSetsAndResults() throws {
        let (program, diags) = check("""
        module m
        struct Small { let code: UInt8 }
        struct Wide { let at: UInt64 }
        """)
        #expect(!diags.hasErrors)
        let types = program.types
        var found: [String: TypeID] = [:]
        for (index, symbol) in program.symbols.symbols.enumerated() {
            if case .struct(let s) = symbol, ["Small", "Wide"].contains(s.name) {
                found[s.name] = types.intern(.nominal(SymbolID(UInt32(index)), []))
            }
        }
        let small = try #require(found["Small"]), wide = try #require(found["Wide"])
        let set = try #require(types.errorSet([small, wide]))
        #expect(measure(set, program) == [16, 8])
        func result(_ value: TypeID, _ error: TypeID) -> TypeID {
            types.intern(.nominal(program.symbols.resultSym, [.type(value), .type(error)]))
        }
        #expect(measure(result(types.uint32Type, types.neverType), program) == [4, 4])
        #expect(measure(result(types.unitType, types.neverType), program) == [0, 1])
        #expect(measure(result(types.uint8Type, set), program) == [24, 8])
    }

    @Test("a closure holds its captures at their own size (§7.4)")
    func closureCaptures() throws {
        let (program, diags) = check("""
        module m
        func run[F: () -> UInt64](_ f: sink F) -> UInt64 { f() }
        func g() -> UInt64 {
            let a: UInt8 = 1
            let b: UInt64 = 2
            let c: UInt8 = 3
            run({ a.to[UInt64]() + b + c.to[UInt64]() })
        }
        func h() -> UInt64 { run({ 1 }) }
        """)
        #expect(!diags.hasErrors, "\(diags.diagnostics)")
        let sizes = program.types.closures.indices
            .map { measure(program.types.intern(.closure($0)), program) }
        #expect(sizes.contains([16, 8]))
        #expect(sizes.contains([0, 1]))
    }

    @Test("`Type.of` in a type and in `comptime` agree (§6.3, §10)")
    func oneEngine() {
        let (_, diags) = check("""
        module m
        enum E { case a(x: UInt8, y: UInt64, z: UInt8), b }
        static bytes: [Type.of(E).size]UInt8 = [0; Type.of(E).size]
        comptime { assert(Type.of(E).size == 32, "payloads in the order written") }
        """)
        #expect(!diags.hasErrors, "\(diags.diagnostics)")
    }

    @Test("a case field's offset is from the start of the whole value (§10)")
    func caseFieldOffsets() throws {
        let (program, diags) = check("""
        module m
        enum E { case a, b(UInt64, UInt8) }
        """)
        #expect(!diags.hasErrors)
        let index = try #require(program.symbols.symbols.firstIndex { symbol in
            if case .enum(let e) = symbol { return e.name == "E" }
            return false
        })
        let type = program.types.intern(.nominal(SymbolID(UInt32(index)), []))
        let layout = TargetLayout(program: program)
        #expect(layout.caseFieldsInValue(enumType: type, caseIndex: 1).map(\.offset) == [8, 16])
    }
}
