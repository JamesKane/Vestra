/// What each code means, what to do about it, and where one file can show it,
/// a program that gets it and the same program put right. `vestrac explain`
/// prints this, `docs/diagnostics.md` is made from it, and the tests run the
/// programs.
public struct Explanation: Sendable {
    public let raised: String
    public let fix: String
    /// Without its `module` line.
    public let wrong: String?
    public let right: String?

    init(_ raised: String, fix: String, wrong: String? = nil, right: String? = nil) {
        self.raised = raised
        self.fix = fix
        self.wrong = wrong
        self.right = right
    }
}

extension DiagnosticTag {
    /// A `switch` with no `default`, so that a new code is explained before it builds.
    public var explanation: Explanation {
        switch self {
        case .syntax:
            return Explanation(
                "The source is not Vestra's grammar.",
                fix: "Read the message: it names what was expected, or how Vestra spells what was written. Fix the first one first.",
                wrong: "func f() { let mut x = 1; x = 2 }",
                right: "func f() { var x = 1; x = 2 }")
        case .ioError:
            return Explanation(
                "A file could not be read, or no file was given.",
                fix: "Check the path and the command line.")
        case .closedModule:
            return Explanation(
                "A package's files and its `[modules]` table disagree (§13.2).",
                fix: "List every `.vst` file of the package under the module that its `module` line declares.")
        case .notVisible:
            return Explanation(
                "A name is used where its `private`, `internal` or `package` does not reach. `private` means the file.",
                fix: "Use what the owner offers, or move the use into its file.")
        case .noMember:
            return Explanation(
                "A name, type or member that was looked for is not there.",
                fix: "Check the spelling and the `import`. A line that starts with `.` continues the line above.",
                wrong: "struct S { let x: Int }\nfunc f(_ s: S) -> Int { s.y }",
                right: "struct S { let x: Int }\nfunc f(_ s: S) -> Int { s.x }")
        case .typeMismatch:
            return Explanation(
                "What was written does not have the type or the form that its place needs. This code covers many rules.",
                fix: "The message carries the fix. Numbers are not converted implicitly: write `x.to[T]()`.",
                wrong: "func f(_ x: UInt32) -> Int { x }",
                right: "func f(_ x: UInt32) -> Int { x.to[Int]() }")
        case .invalidCast:
            return Explanation(
                "`as` reinterprets bits, and these types cannot be read as each other.",
                fix: "To convert a value use `.to[T]()` or `.toWrapping[T]()`. `as` needs two `Trivial` types of one size.",
                wrong: "func f(_ x: Int) -> UInt32 { x as UInt32 }",
                right: "func f(_ x: Int) -> UInt32 { x.to[UInt32]() }")
        case .invalidOrdering:
            return Explanation(
                "An atomic operation was given a memory order that it cannot have.",
                fix: "A load takes `.relaxed`, `.acquire` or `.seqCst`; a store `.relaxed`, `.release` or `.seqCst`.",
                wrong: "static FLAG: Atomic[UInt32] = Atomic(0)\nfunc f() -> UInt32 { FLAG.load(order: .release) }",
                right: "static FLAG: Atomic[UInt32] = Atomic(0)\nfunc f() -> UInt32 { FLAG.load(order: .acquire) }")
        case .duplicateConformance:
            return Explanation(
                "A type would conform to one protocol twice (§7.3).",
                fix: "Keep one of them. Some built-in types conform already.",
                wrong: "struct P { let x: Int }\nderive(Eq) for P\nderive(Eq) for P",
                right: "struct P { let x: Int }\nderive(Eq) for P")
        case .useBeforeInit:
            return Explanation(
                "A part of a value is set before the value is there (§5.7).",
                fix: "Assign the whole value first.",
                wrong: "struct P { var x: Int; var y: Int }\nfunc f() -> Int {\n    var p: P\n    p.x = 1\n    p.y = 2\n    return p.x\n}",
                right: "struct P { var x: Int; var y: Int }\nfunc f() -> Int {\n    var p: P\n    p = P(x: 1, y: 2)\n    return p.x\n}")
        case .duplicateMember:
            return Explanation(
                "One name is declared twice where it must be one thing. There is no overloading.",
                fix: "Rename one.",
                wrong: "func f() { let a = 1; let a = 2; _ = a }",
                right: "func f() { let a = 1; let b = 2; _ = a + b }")
        case .unusedCapability:
            return Explanation(
                "A warning: a function asks for a capability that it never uses (§8.1).",
                fix: "Take it out of `using`, so that callers need not hold it.",
                wrong: "capability struct Log { var lines: Int }\nfunc f() using Log {}",
                right: "capability struct Log { var lines: Int }\nfunc f() using Log -> Int { Log.lines }")
        case .useAfterMove:
            return Explanation(
                "A value is used after it was moved away, or may have been (§5.7).",
                fix: "Use it before the move, `copy` it if its type allows, or give the place a new value.",
                wrong: "unique struct T { let x: Int }\nfunc take(_ t: sink T) {}\nfunc f() -> Int { let t = T(x: 1); take(t); return t.x }",
                right: "unique struct T { let x: Int }\nfunc take(_ t: sink T) {}\nfunc f() -> Int { let t = T(x: 1); let x = t.x; take(t); return x }")
        case .copyOfMoveOnly:
            return Explanation(
                "A `unique` or `linear` value cannot be copied (§5.2).",
                fix: "Move it, or borrow it.",
                wrong: "unique struct T { let x: Int }\nfunc f(_ t: T) { let u = copy t; _ = u.x }",
                right: "unique struct T { let x: Int }\nfunc f(_ t: T) { _ = t.x }")
        case .movedWhileBorrowed:
            return Explanation(
                "A value is moved while something still views it (§5.4).",
                fix: "Finish with the view before the move.",
                wrong: "unique struct B { let bytes: [4]UInt8 }\nfunc take(_ b: sink B) {}\nfunc f() -> Int {\n    let b = B(bytes: [0; 4])\n    let view = b.bytes.span()\n    take(b)\n    return view.count\n}",
                right: "unique struct B { let bytes: [4]UInt8 }\nfunc take(_ b: sink B) {}\nfunc f() -> Int {\n    let b = B(bytes: [0; 4])\n    let view = b.bytes.span()\n    let n = view.count\n    take(b)\n    return n\n}")
        case .linearNotConsumed:
            return Explanation(
                "A `linear` value must be used up exactly once on every path, and on some path it is not (§5.5).",
                fix: "Pass it on to a `sink` parameter or call its `sink` method, on each path. `defer` does it for all of them but one that ends in a call that does not return: consume it before that call, or pass it on.",
                wrong: "linear struct T { let x: Int }\nfunc end(_ t: sink T) { let T(x: _) = t }\nfunc f(_ early: Bool) {\n    let t = T(x: 1)\n    if early { return }\n    end(t)\n}",
                right: "linear struct T { let x: Int }\nfunc end(_ t: sink T) { let T(x: _) = t }\nfunc f(_ early: Bool) {\n    let t = T(x: 1)\n    if early { end(t); return }\n    end(t)\n}")
        case .exclusivity:
            return Explanation(
                "While one thing may change a value, nothing else may read or change it (§5.4).",
                fix: "Take what the other needs into a local first, or end the first use.",
                wrong: "struct K { var n: Int }\nfunc take(_ k: inout K) -> Int { k.n += 1; return k.n }\nfunc add(_ k: inout K, _ v: Int) { k.n += v }\nfunc f(_ k: inout K) { add(&k, take(&k)) }",
                right: "struct K { var n: Int }\nfunc take(_ k: inout K) -> Int { k.n += 1; return k.n }\nfunc add(_ k: inout K, _ v: Int) { k.n += v }\nfunc f(_ k: inout K) { let n = take(&k); add(&k, n) }")
        case .forbiddenCapability:
            return Explanation(
                "A capability is used where `forbid` or `@without` rules it out, or an unsafe `with` lacks its `// Safety:` comment (§8).",
                fix: "Move the work to a module that may, or write above the `with` what has to be true for it.",
                wrong: "func f() {\n    with RawMemory {}\n}",
                right: "func f() {\n    // Safety: nothing is done with it.\n    with RawMemory {}\n}")
        case .interruptRow:
            return Explanation(
                "An `@interrupt` handler has a shape or a use that hardware entry cannot have (§12.3).",
                fix: "Make it a free function with no parameters or one `inout` frame, and name it only with `addr`.",
                wrong: "@interrupt func onIrq() {}\nfunc f() { onIrq() }",
                right: "@interrupt func onIrq() {}\nfunc f() { _ = addr(onIrq) }")
        case .comptimeAssert:
            return Explanation(
                "A check that is made at compile time fails, or cannot be made (§10, §11).",
                fix: "Read the message: it names the value that is wrong.",
                wrong: "comptime { assert(1 + 1 == 3, \"sums\") }",
                right: "comptime { assert(1 + 1 == 2, \"sums\") }")
        case .noPanicViolation:
            return Explanation(
                "`@nopanic` code does something that can trap (§9.1).",
                fix: "Use the form that returns an Optional or wraps: `get`, `&+`, `slice`, `addingChecked`.",
                wrong: "@nopanic func f(_ a: Int) -> Int { a + 1 }",
                right: "@nopanic func f(_ a: Int) -> Int { a &+ 1 }")
        case .moveOutOfCapture:
            return Explanation(
                "A closure would move away what it captured (§5.7, §7.4).",
                fix: "Pass the value as an argument of the closure, or capture only what is read.",
                wrong: "unique struct T { let x: Int }\nfunc take(_ t: sink T) {}\nfunc f(_ t: sink T) { let g = { take(t) }; g() }",
                right: "unique struct T { let x: Int }\nfunc take(_ t: sink T) {}\nfunc f(_ t: sink T) { take(t) }")
        case .moveOutOfBorrow:
            return Explanation(
                "A value that was only lent would be moved (§5.6, §5.7).",
                fix: "Declare the parameter `sink` to own it, or leave it where it is.",
                wrong: "unique struct T { let x: Int }\nfunc take(_ t: sink T) {}\nfunc f(_ t: T) { take(t) }",
                right: "unique struct T { let x: Int }\nfunc take(_ t: sink T) {}\nfunc f(_ t: sink T) { take(t) }")
        case .slotNotEmpty:
            return Explanation(
                "An assignment would destroy a `linear` value that may be in the slot (§5.5).",
                fix: "Use `put`, which traps if it is full, or `replace`, and consume what comes out.",
                wrong: "linear struct T { let x: Int }\nfunc f(_ slot: inout T?) { slot = nil }",
                right: "linear struct T { let x: Int }\nfunc f(_ slot: inout T?, _ t: sink T) { slot.put(t) }")
        case .viewEscapes:
            return Explanation(
                "A view would outlive what it views, or a signature does not say what its result views (§5.4).",
                fix: "Return an index or a value in place of the view, or name the source with `@bounded(by:)`.",
                wrong: "func f() -> Span[UInt8] { let a: [4]UInt8 = [0; 4]; return a.span() }",
                right: "func f() -> Int { let a: [4]UInt8 = [0; 4]; return a.span().count }")
        case .unimplemented:
            return Explanation(
                "Vestra has this and `vestrac` does not build it yet.",
                fix: "Write it another way, and report it.")
        case .rowBound:
            return Explanation(
                "A capability or function does not meet a bound that the other side of a call requires (§8).",
                fix: "Give what the message names, or ask for less in the signature.")
        case .brandEscapes:
            return Explanation(
                "A value tied to a scope, such as a child of `withScope`, would leave it (§12.6).",
                fix: "Join it inside the scope and return its result.")
        case .missingCapability:
            return Explanation(
                "A call needs a capability that is not in scope here (§8.1).",
                fix: "Add it to this function's `using`, or bring one into scope with `with`.",
                wrong: "capability struct Db { private let seal: UInt8 }\nfunc find() using Db -> Int { 1 }\nfunc go() -> Int { find() }",
                right: "capability struct Db { private let seal: UInt8 }\nfunc find() using Db -> Int { 1 }\nfunc go() using Db -> Int { find() }")
        case .unreachable:
            return Explanation(
                "An arm or `catch` can never be taken (§6.2).",
                fix: "Delete it, or put the narrower case first.",
                wrong: "enum E { case a; case b }\nfunc f(_ e: E) -> Int {\n    match e {\n        case .a: 1\n        case .b: 2\n        case .a: 3\n    }\n}",
                right: "enum E { case a; case b }\nfunc f(_ e: E) -> Int {\n    match e {\n        case .a: 1\n        case .b: 2\n    }\n}")
        case .needsDisjoint:
            return Explanation(
                "A result that can be written through does not say what it can alias (§5.4).",
                fix: "Take the source `inout`, or mark the function `@disjoint` if no two results overlap.")
        case .unusedResult:
            return Explanation(
                "A `Result` is dropped, so its error would be lost.",
                fix: "Write `try`, `match` it, or discard it with `_ =`.",
                wrong: "enum E { case bad }\nfunc g() -> Result[Int, E] { .ok(1) }\nfunc f() { g() }",
                right: "enum E { case bad }\nfunc g() -> Result[Int, E] { .ok(1) }\nfunc f() { _ = g() }")
        case .deferredToCodegen:
            return Explanation(
                "A warning from `check`: something is decided only when code is generated.",
                fix: "Run `vestrac build` to have it checked.")
        case .threadboundSuspend:
            return Explanation(
                "A `@threadbound` value is held where the fiber may move to another thread (§12.7).",
                fix: "End its life before the call that suspends.")
        case .asmInSuspending:
            return Explanation(
                "An `asm` block is in a function that may suspend (§12.7).",
                fix: "Put the block in an ordinary function and call that.")
        case .suspendingRecursion:
            return Explanation(
                "Suspending functions recurse, so their frames have no bound (§12.7).",
                fix: "Use a loop, or make the recursive part a function that does not suspend.")
        case .stackBudget:
            return Explanation(
                "More stack is needed than the budget written for it (§12.7).",
                fix: "Raise the budget, or make the frames smaller. `vestrac audit --stack` shows them.")
        case .misalignedBorrow:
            return Explanation(
                "A field of a packed struct would be borrowed, and may be misaligned (§6.3).",
                fix: "Copy it to a local, change that, and assign it back.",
                wrong: "@repr(packed) struct W { var tag: UInt8; var n: UInt32 }\nfunc bump(_ n: inout UInt32) { n = n &+ 1 }\nfunc f(_ w: inout W) { bump(&w.n) }",
                right: "@repr(packed) struct W { var tag: UInt8; var n: UInt32 }\nfunc bump(_ n: inout UInt32) { n = n &+ 1 }\nfunc f(_ w: inout W) { var n = w.n; bump(&n); w.n = n }")
        case .rowCapture:
            return Explanation(
                "A closure captures a capability in a way that it may not (§8).",
                fix: "Give the closure the capability where it runs, or pass the closure where it cannot escape.")
        case .notShareable:
            return Explanation(
                "What more than one thread reaches is not `Shareable`, or what moves to one is not `Sendable` (§4.3).",
                fix: "Use an `Atomic`, or a lock type that declares `Shareable` and says why.",
                wrong: "static TOTAL: RawCell[Int] = RawCell(0)",
                right: "static TOTAL: Atomic[Int] = Atomic(0)")
        case .nonExhaustive:
            return Explanation(
                "A `match` or `catch` leaves a case out (§6.2).",
                fix: "Add the case, or `default`.",
                wrong: "enum E { case a; case b }\nfunc f(_ e: E) -> Int {\n    match e {\n        case .a: 1\n    }\n}",
                right: "enum E { case a; case b }\nfunc f(_ e: E) -> Int {\n    match e {\n        case .a: 1\n        case .b: 2\n    }\n}")
        }
    }

    /// `vestrac explain <code>`.
    public var explanationText: String {
        let e = explanation
        var out = "\(rawValue)\n\n\(e.raised)\n\nFix: \(e.fix)\n"
        for (title, program) in [("Gets this code:", e.wrong), ("Put right:", e.right)] {
            guard let program else { continue }
            out += "\n\(title)\n\n" + program.split(separator: "\n", omittingEmptySubsequences: false).map { "    \($0)" }.joined(separator: "\n") + "\n"
        }
        return out
    }

    /// `docs/diagnostics.md`, whole.
    public static var explanationsPage: String {
        var out = """
        # Diagnostic codes

        Made from `compiler/Sources/VestraDiagnostics/Explanations.swift`; edit that, then run
        `vestrac explain --markdown > docs/diagnostics.md`. `vestrac explain <code>` prints one.
        Section numbers are those of [SPEC.md](../SPEC.md). Each program below lacks only its `module` line.

        """
        for tag in allCases.sorted(by: { $0.rawValue < $1.rawValue }) {
            let e = tag.explanation
            out += "\n## `\(tag.rawValue)`\n\n\(e.raised)\n\n**Fix:** \(e.fix)\n"
            for (title, program) in [("Gets this code", e.wrong), ("Put right", e.right)] {
                if let program { out += "\n\(title):\n\n```vestra\n\(program)\n```\n" }
            }
        }
        return out
    }
}
