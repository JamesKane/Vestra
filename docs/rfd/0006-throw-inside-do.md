# RFD 6: a `do` catches `throw` as well as `try`

State: **accepted** 2026-12-29, and built. Written 2026-12-29, against `vestrac` at
`c3a0cbd`.

## The problem

`throw` always returns from the function, also from inside the body of a `do`
(§9). Only `try` reaches the `catch`. Swift, whose words these are, sends both
there.

```vestra
func bind(_ held: inout Int, _ free: Int?) throws(E) {
    do {
        for i in 0..<3 {
            held += 1
            _ = try step(i)
            if i == 1 { _ = free ?? throw E(c: 1) }
        }
    } catch let e {
        held = 0          // the roll back
        throw e
    }
}
```

After a failed call `held` is 2, not 0: the `throw` went past the roll back.
Nothing is said, because the function declares `E`.

Where the function does not declare the error, the program is refused:

```
error: `throw` returns error `Status` in a function that does not declare
`throws(...)`; a `catch` takes what a `try` raises, not a `throw` (§9)
```

## Evidence

- `Athanor-pilot/spikes/02-interrupt-controllers/line_table.vst:205`. A `do`
  binds interrupt vectors and its `catch` rolls them back. The line
  `?? throw irq.BudgetError.limit` inside it leaves the function with the
  vectors bound. The author did not notice.
- The second blind pilot (2026-12-29, BUG-1) reported the refusal as a compiler
  bug, and wrote a helper function to get round it.

In 1,049 `.vst` files in this repository and the trees beside it there are 382
`throw`s, and that first one is the only one written inside the body of a `do`.

## Proposal

A `throw` in the body of a `do`, and not inside a closure written there, goes to
the clauses of the innermost such `do`, as a `try` does.

- The error set `E` of a `do` is the union of the sets of every `try` and
  `throw` in its body that no inner `do` or closure handles.
- The clauses are exhaustive over `E`, as now. Vestra passes nothing unmatched
  on to the function, unlike Swift. To leave the function from inside a `do`,
  rethrow from a clause.
- A `throw` in a `catch` clause goes outward, to an enclosing `do` or to the
  caller. So does one outside any `do`, as now.
- `throw .case` in the body of a `do` has no type to take: the function's
  `throws` is no longer where it goes, and `E` is made from what is thrown.
  It is written `throw T.case`.
- A closure is as it was: what it throws is its own.
- `defer` and `comptime` blocks may hold a `throw` that a `do` inside them
  catches, as they may a `try` (§5.7, §10).

`SPEC.md`: the bullet on `do` and `catch` in §9, and the sentences on `defer`
(§5.7) and on leaving a `comptime` block (§10). The grammar is unchanged.

## Soundness

No new way out of a scope is made. A `throw` to a clause drops what a `try` to
the same clause drops: what an unfinished expression holds, then what the scopes
hold up to the `do`. A `linear` value among them is refused, `defer`s run, and
the clause knows what every path to it agrees on. That is the rule the core
calculus has for `try` (`docs/05-core-calculus.md` §15). Its random search makes
`throw`s and `do`s, and should be changed to send the one to the other and run
again before this is called checked.

## Cost

The type checker, the lowering of `throw` in both intermediate forms, and the
`comptime` evaluator. The paths exist for `try`. Tests, and the search above.

## Against

- A program that means `throw` to leave the function from inside a `do` changes
  its meaning without a word, if a clause takes the error. None found does.
- `throw` in a `do` is then a jump to the clauses, which some will read as
  control flow by exception.
- `throw .case` needs its type written in one place where it did not.

## Alternatives

- **Refuse** a `throw` in the body of a `do`. It removes the silent case and adds
  nothing. But it leaves the rule unlike Swift's, and the roll back above has no
  short spelling.
- **Warn** when such a `throw` passes a clause that would take it. Legal code
  stays legal, and the meaning stays surprising.
- Leave it, with the message of `c3a0cbd`. That helps the refused case only.

## Decision

Accepted as written by the owner, 2026-12-29. It is in `SPEC.md`.
