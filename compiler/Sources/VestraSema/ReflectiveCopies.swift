import VestraCore
import VestraSyntax

// A reflective default is checked once for each type of field, and each check
// writes over the last. What code generation reads of each is kept here
// (docs/09-backend.md §9.8).

public struct ReflectiveDefaultKey: Hashable, Sendable {
    public let protocolSym: SymbolID
    public let target: SymbolID
    public let name: String

    public init(protocolSym: SymbolID, target: SymbolID, name: String) {
        self.protocolSym = protocolSym
        self.target = target
        self.name = name
    }
}

/// Something written in a body, as one copy of it has it: `file` is the number
/// under which the tables of that copy are.
public struct Written: Hashable, Sendable {
    public let span: SourceSpan
    public let file: FileID

    public init(_ span: SourceSpan, in file: FileID) {
        self.span = span
        self.file = file
    }
}

/// The tables of one file as they were after one check of a default.
struct ReflectiveCopy {
    let source: FileID
    let file: FileID
    let exprTypes: [ExprID: TypeID]?
    let constantNames: [ExprID: Int64]?
    let constantOrderings: Set<ExprID>?
    let staticNames: Set<ExprID>?
    let iteratorLoops: [ExprID: TypeID]?
    let declaredTypes: [StmtID: TypeID]?
    let catchTypes: [PatternID: TypeID]?
    let standardCallees: [ExprID: [FuncSymbol?]]?
    let calleeFuncSymbols: [ExprID: SymbolID]
    let coercions: [ExprID: TypeID]?
    let tables: LoweringTables
}

extension TypeChecker {
    /// Drops what is noted only of some expressions, so that what the last check
    /// of `body` noted does not stand for this one.
    func forgetOptionalNotes(within body: SourceSpan) {
        func inside(_ expr: ExprID) -> Bool {
            let span = currentAST.arena[expr].span
            return span.fileID == body.fileID && body.start <= span.start && span.end <= body.end
        }
        tables.conversions[currentFile] = tables.conversions[currentFile]?.filter { !inside($0.key) }
        tables.instantiations[currentFile] = tables.instantiations[currentFile]?.filter { !inside($0.key) }
        standardCallees[currentFile] = standardCallees[currentFile]?.filter { !inside($0.key) }
        constantNames[currentFile] = constantNames[currentFile]?.filter { !inside($0.key) }
        coercions[currentFile] = coercions[currentFile]?.filter { !inside($0.key) }
    }

    /// Keeps the current file's tables, and gives the number they are kept under.
    func keepReflectiveCopy() -> FileID {
        let source = currentFile, file = FileID(0x8000_0000 + UInt32(copies.count))
        var kept = LoweringTables()
        kept.names[file] = tables.names[source]
        kept.members[file] = tables.members[source]
        kept.calls[file] = tables.calls[source]
        kept.instantiations[file] = tables.instantiations[source]
        kept.conversions[file] = tables.conversions[source]
        kept.patternBindings[file] = tables.patternBindings[source]
        kept.patternReferences[file] = tables.patternReferences[source]
        kept.closureCaptures[file] = tables.closureCaptures[source]
        kept.capturedRows[file] = tables.capturedRows[source]
        kept.fieldChoices[file] = tables.fieldChoices[source]
        kept.cfgChoices[file] = tables.cfgChoices[source]
        kept.namedTypes[file] = tables.namedTypes[source]
        kept.shuffles[file] = tables.shuffles[source]
        copies.append(ReflectiveCopy(
            source: source, file: file, exprTypes: exprTypes[source], constantNames: constantNames[source],
            constantOrderings: constantOrderings[source], staticNames: staticNames[source],
            iteratorLoops: iteratorLoops[source], declaredTypes: declaredTypes[source], catchTypes: catchTypes[source],
            standardCallees: standardCallees[source], calleeFuncSymbols: calleeFuncSymbol,
            coercions: coercions[source], tables: kept))
        return file
    }

    /// Puts a kept copy where the passes after checking look it up.
    func install(_ copy: ReflectiveCopy) {
        let file = copy.file
        exprTypes[file] = copy.exprTypes
        constantNames[file] = copy.constantNames
        constantOrderings[file] = copy.constantOrderings
        staticNames[file] = copy.staticNames
        iteratorLoops[file] = copy.iteratorLoops
        declaredTypes[file] = copy.declaredTypes
        catchTypes[file] = copy.catchTypes
        standardCallees[file] = copy.standardCallees
        allCalleeFuncSymbols[file] = copy.calleeFuncSymbols
        coercions[file] = copy.coercions
        tables.names[file] = copy.tables.names[file]
        tables.members[file] = copy.tables.members[file]
        tables.calls[file] = copy.tables.calls[file]
        tables.instantiations[file] = copy.tables.instantiations[file]
        tables.conversions[file] = copy.tables.conversions[file]
        tables.patternBindings[file] = copy.tables.patternBindings[file]
        tables.patternReferences[file] = copy.tables.patternReferences[file]
        tables.closureCaptures[file] = copy.tables.closureCaptures[file]
        tables.capturedRows[file] = copy.tables.capturedRows[file]
        tables.fieldChoices[file] = copy.tables.fieldChoices[file]
        tables.cfgChoices[file] = copy.tables.cfgChoices[file]
        tables.namedTypes[file] = copy.tables.namedTypes[file]
        tables.shuffles[file] = copy.tables.shuffles[file]
    }
}
