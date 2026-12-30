// What a type holds is asked of every expression, and finding it walks the
// type's parts at every depth. The answers are kept here.

/// Answers about types, each as a walk from that type alone found it. Cutting a
/// walk short where it meets itself makes what it finds on the way depend on
/// where it started, so only those are kept.
struct TypeFacts {
    /// The shapes of the `struct`s and `enum`s that the answers were found from.
    var shapes = 0
    var holdsFloat: [TypeID: Bool] = [:]
    var keptWithin: [TypeID: Int] = [:]
    /// Those whose function types' rows have nothing to report (§12.7).
    var soundRows: Set<TypeID> = []
}

extension TypeChecker {
    /// Whether an answer may be kept, after forgetting what no longer holds.
    /// While declarations are resolved, a type's parts are still being filled in.
    func canKeepFacts() -> Bool {
        if isResolvingDeclarations { return false }
        if facts.shapes != symbols.shapeVersion {
            facts = TypeFacts()
            facts.shapes = symbols.shapeVersion
        }
        return true
    }
}
