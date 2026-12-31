# Passes, verification and debug information

## Passes

A function pass owns one body and says which analyses still hold.

```vestra
public enum Analysis: UInt32 { case dominators = 0, loops = 1, liveness = 2, aliases = 3 }

public struct Preserved {
    private var bits: UInt32
    public static func all() -> Preserved { Preserved(bits: 0xFFFF_FFFF) }
    public static func none() -> Preserved { Preserved(bits: 0) }
    public inout func abandon(_ a: Analysis) {
        let one: UInt32 = 1
        self.bits &= ~one.shiftedWrapping(left: a.rawValue.to[Int]())
    }
}

public protocol FunctionPass {
    inout func run(_ body: inout Body) -> Preserved
}
```

A module pass takes the whole `Module` `inout`; the inliner is one, visiting the call graph bottom-up, one strongly connected component at a time.

Analyses (dominators, loops, liveness, aliases) are computed when asked for, kept by function, and dropped when a pass does not preserve them. They are owned by the pass manager and lent to the pass, with no shared cache.

A pass walks operands through one function, so that a new instruction is added in one place:

```vestra
/// Calls `f` on each value the instruction reads.
public func visitOperands(_ i: Instruction, _ pool: Span[ValueId], _ f: nonescaping (ValueId) -> Unit) {
    match i {
    case .stackSlot: {}
    case .stackAllocate(let a, _): f(a)
    case .load(_, let p, _): f(p)
    case .store(let v, let p, _): {
        f(v)
        f(p)
    }
    case .address(let b, let i, _, _): {
        f(b)
        if let x = i { f(x) }
    }
    case .atomicRmw(_, let p, let v, _): {
        f(p)
        f(v)
    }
    case .compareExchange(let p, let e, let n, _, _, _): {
        f(p)
        f(e)
        f(n)
    }
    case .fence: {}
    case .intBinary(_, let a, let b) | .floatBinary(_, let a, let b)
       | .intCompare(_, let a, let b) | .floatCompare(_, let a, let b): {
        f(a)
        f(b)
    }
    case .cast(_, let a, _) | .freeze(let a): f(a)
    case .select(let c, let a, let b): {
        f(c)
        f(a)
        f(b)
    }
    case .extractLane(let v, let l): {
        f(v)
        f(l)
    }
    case .insertLane(let v, let x, let l): {
        f(v)
        f(x)
        f(l)
    }
    case .shuffle(let a, let b, _): {
        f(a)
        f(b)
    }
    case .call(let callee, let r): {
        match callee {
        case .indirect(let p, _): f(p)
        case .direct: {}
        }
        each(pool, r, f)
    }
    case .intrinsic(_, let r) | .assembly(_, let r): each(pool, r, f)
    }
}

func each(_ pool: Span[ValueId], _ r: Range32, _ f: nonescaping (ValueId) -> Unit) {
    let start = r.start.to[Int]()
    for k in 0..<r.count.to[Int]() { f(pool[start + k]) }
}
```

Terminators have a like function. A pass that counts uses must count both.

## Renumbering

Removed instructions and blocks are compacted between phases. Every id changes, so every table must be rewritten and every analysis dropped. The function that does it takes the body apart by a pattern that names **every field** (SPEC §6.2), so that a table added later does not compile until it is handled:

```vestra
// ---- renumbering

public struct IdRemap {}

/// Every field is named, so a new table that is not remapped does not compile.
func remap(_ body: inout Body, _ map: read IdRemap) {
    match inout body {
    case Body(instructions: inout instructions, blocks: inout blocks, blockOrder: inout order,
              values: inout values, operands: inout operands, cases: inout cases,
              targets: inout targets, words: _): {}
    }
}
```

The arms are empty here; each would rewrite its table.

## The verifier

It runs after a frontend, after renumbering, and in debug builds of the compiler after every pass. It changes nothing and reports all that it finds.

```vestra
// ---- verifier

public enum Site {
    case block(BlockId)
    case instruction(InstId)
    case terminator(BlockId)
}

public enum Rule {
    case dangling, typeMismatch, edgeArity, useNotDominated, notInLayout, badTailCall, badSuspendingCode
}

public struct VerifyError {
    public let function: FuncId
    public let site: Site
    public let rule: Rule
}
```

Its rules:

- Every id names something that exists and is in the layout. Every block has one terminator.
- Each branch passes as many arguments as the block has parameters, with the same types.
- A definition dominates each use of it. The entry block has no predecessor.
- Operand and result types fit the instruction, and a call fits its signature.
- A `tailCall` matches its caller's convention and results.
- A suspending function obeys the rules of [codegen.md](codegen.md), and no assembly is in it.
- A `naked` function holds assembly only.

## Optimization

A debug build runs no pass. The first set, for stage 2 of the roadmap:

1. **Promotion** of stack slots to values.
2. **Scalar replacement** of slots. A slot is split by the offsets and widths of its accesses, since there are no field types. An address that escapes, or an offset that is not constant, keeps the slot whole.
3. **Dead code** elimination and **control flow** simplification.

Later, as measurements ask: inlining, value numbering, dead store elimination, loop-invariant code motion, unrolling and combining of instructions. Whether two addresses may overlap is decided from their bases and offsets first. What a frontend knows beyond that (Vestra's exclusivity, C's effective types) reaches Vellum as side tables, which a pass must keep right or drop.

## Debug information

It is carried from the first lowering, in side tables, never in the instructions. There are no debug instructions.

- A **location** (file, line, column, scope) for each instruction and terminator. A missing one is legal.
- A **scope** tree. A scope made by inlining records the call site.
- A **variable**, with its source type, and the value, stack slot or constant that holds it over each range.
- **Source types** are separate from IR types and describe what was written.

A pass that removes a value rewrites what depended on it, or marks the variable unavailable. A moved instruction keeps its location. A merged one keeps it only if both agreed. The output is DWARF.

`vestrac` emits no debug information today, though MIR carries source spans.
