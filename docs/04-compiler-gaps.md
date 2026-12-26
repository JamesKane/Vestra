# 4. Compiler assessment and plan (snapshot 2026-12-05 04:41)

Measured on a copy of `compiler/` (`vestrac 0.5.0-phase5`), whose sources and
tests match commit `bced754`. Nothing in `compiler/` was edited. Roadmap phases refer to [03-roadmap.md](03-roadmap.md).

## 4.1 Verdict

The Phase 5 exit criterion in the roadmap, passing the conformance suite, is met.
That criterion is too weak: it should also require a set of programs the checker
was not developed against.

| Goal | Far enough? |
|---|---|
| Show that the specification's safety rules work | **No.** Basic cases hold; error paths, nested scopes and borrows across blocks do not |
| Compile and run programs | **No.** There is no code generation, and the intermediate form cannot yet feed it |

## 4.2 Measurements

| Set | Result |
|---|---|
| Conformance suite (66) | 65 as predicted; `X2` control rejected, also as predicted |
| The compiler's own unit tests (52) | All pass when `conformance/` is beside the package |
| New programs the compiler had not seen: mistakes (78) | 55 rejected, **23 accepted** |
| New programs the compiler had not seen: legal (34) | 30 accepted, **4 rejected** |

A search of the sources found no checks keyed to the names of test programs. The
difference between the two sets is coverage: the suite mostly exercises each rule
in straight-line code.

A rejection of a new program was counted without requiring a particular
diagnostic. Four further programs were discarded because they were wrong
themselves, and one was set aside as a question for the specification (4.9).

## 4.3 Step 1: control flow in the VIL

4 accepted mistakes.

| Defect | Cause |
|---|---|
| A linear value is stranded by a failing `try` | `try` adds no error edge (`VILBuilder`, `case .try`) |
| Nothing in a `catch` body is checked for moves or linearity | The `catch` block has no predecessor, so dataflow never reaches it (`case .do`) |

```vestra
func work(_ loan: sink model.Loan[4]) throws(Bad) {
    try may()            // accepted: the error path leaks `loan`
    _ = loan.retire()
}
```

Work: give every throwing call two successors; the error successor runs scope
exits up to the enclosing `catch` or leaves the function. Audit the other places
a path can leave (`break`, `continue`, `?.`, `!`, `??`) the same way.

Done when: each exit kind in SPEC §5.5 has a rejected and an accepted test.

## 4.4 Step 2: one flow-sensitive loan analysis

10 accepted mistakes and 2 rejected legal programs.

| Defect | Cause (`VILPasses`) | Programs |
|---|---|---|
| A view of an inner-block local is used after the block | Pass 4 checks nothing at `scopeExit` | 3 mistakes |
| Writable views conflict only within one basic block; reading the source of a live `MutSpan` is allowed | Pass 3 resets borrows per block; only moves and assignments are checked against views | 4 mistakes |
| A `match` binding or a `for x in view` loop does not hold what it borrows | No loan is recorded | 2 mistakes |
| `keep(a.mutSpan()) -> dyn P` outlives its temporary | `resultMayHoldDyn` is discarded | 1 mistake |
| Reassigning a view keeps its old sources | `viewSources` is one union over the whole function | 2 legal programs |

```vestra
var s = outer.span()
if c {
    var inner: [4]UInt8 = [0; 4]
    s = inner.span()     // accepted
}
use(s[0])

var s = a.span()
s = b.span()
a[0] = 1                 // rejected, but legal
```

Work: replace passes 3 and 4 with one forward dataflow whose state maps each view
local to its sources at that point (replaced on assignment, unioned at joins).
Combine it with the existing backward liveness to get the live loans at every
instruction, then check every access (read, write, move, borrow, scope exit)
against them. The `split`/`chunks` exemption becomes a property of
the loans. SPEC §5.4 also needs a check on signatures: a result that can write needs
a source that can write, or `@disjoint`. `experiments/calculus/core.py` is a small
working version of all of this.

Done when: the cases above pass, plus the same mistakes written across `if`,
loops, `match` and `catch`.

## 4.5 Step 3: individual rules

9 accepted mistakes and 2 rejected legal programs. Causes marked "not traced"
were observed but not located.

| Defect | Spec | Cause | Programs |
|---|---|---|---|
| Writing through a `MutSpan` field of a `read` parameter or `let` is allowed | §5.3 rule 3 | Not traced | 2 mistakes |
| `split` works on a `let` or `read` `MutSpan`, though it takes its receiver `inout` | §5.3 rule 5 | Not traced | 2 mistakes |
| An escaping closure may capture a view | §5.4 | Not traced | 2 mistakes |
| A `@sendable` closure may call an `inout` method on a capture | §7.3 | Not traced | 1 mistake |
| `Slot[CellCounter]` is `Sendable` | §5.8 | `isSendable` follows only held fields, not type arguments | 1 mistake |
| A union field is readable with no `RawMemory`, even under `forbid` | §6.3 | Not traced | 1 mistake |
| `chunks(n)` cannot be iterated | §5.3 rule 5 | It is typed as returning a `Span`; there is no `MutChunks` | 2 legal programs |


## 4.6 Step 4: measure again

- Add the repaired cases to `conformance/` as probes.
- Make the Phase 5 gate require both the suite and a fresh unseen set.
- Then write a **new** unseen set. Once a program is in the suite it stops
  measuring anything but regressions.
- Vary the shape of each mistake: straight line, branch, loop, `catch`, nested
  block, closure, generic.

## 4.7 Step 5: make the VIL carry values (before phase 6)

The VIL records ownership events, not computation. Operands are placeholders such
as `.constant("binop")`, `"unwrap"` and `"field.…"`. For
`if a < b { a + b * 2 } else { 7 }` the dump has no comparison, no operands and
no `7`, and returns a temporary that nothing assigns.

Work: give every value-producing instruction typed operands and a destination,
and make branch conditions and switch scrutinees operands. Steps 1 and 2 already
rewrite much of this lowering, so decide the instruction form before starting
them.

## 4.8 Phases 6 and 7

`VestraLLVM` holds only target setup and emission support, and the driver has no
build command. In order:

1. Value-complete VIL (4.7).
2. Monomorphization over type, constant and row arguments, running generic
   `comptime` assertions per instantiation.
3. A narrow end-to-end path: integers, structs, enums, `match`, trapping
   arithmetic, bounds checks, one executable that runs.
4. Parameter-mode ABI (SPEC §13), `deinit` and drop flags, `throws`.
5. `dyn P`, closures, capabilities as hidden parameters.
6. Phase 7: atomics, volatile, linkage attributes, inline `asm`, freestanding
   targets, `vestra audit`.

## 4.9 What the specification still owes the compiler

Fixing the compiler will not settle these; each needs specification text first.

| Item | Blocks |
|---|---|
| Closure representation, storage and size | Step 5 of 4.8 |
| Memory model (acquire, release, data race) | Atomics |
| Stack overflow behaviour; `MIN % -1` | Codegen |
| Imports, the package manifest, literal and constant-argument inference | Front-end behaviour the compiler currently chooses |
| May a bare `read` `MutSpan` parameter be written? The §7.1 example `copyBytes(_, to dst: MutSpan[UInt8])` takes its destination that way; §5.1 says `read` is immutable. The compiler allows the write | Settle before changing the compiler |
| A function type hides what a closure captured, so a token can travel inside one | Soundness; the compiler accepts it, as the text does |
| `[addr(x)] as [1]UInt` in a `static` | Soundness; accepted, as the text allows |
| A view stored through a call result is not clearly "received as a parameter" | The compiler rejects it; the text should say so |
