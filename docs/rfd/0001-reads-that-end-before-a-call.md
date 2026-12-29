# RFD 1: a copy taken for an argument does not conflict with `inout`

State: **accepted** 2026-12-29, not yet built. Written 2026-12-29.

## The problem

```vestra
struct Kernel {
    var current: Int
    inout func wake(_ thread: Int) { ... }
    inout func tick() { self.wake(self.current) }   // refused
}
```

`error[exclusivity]: one argument of this call views `self` while another reads
it`. The fix is always the same:

```vestra
    inout func tick() { let current = self.current; self.wake(current) }
```

§5.6 asks for this: an argument's access begins when it is evaluated and ends
when the call returns, so `g(&t, t.count)` is an error. The receiver is evaluated
first, so every method that changes a value and takes something read from it
needs a local.

## Evidence

This is the most consistent cost the kernel pilots met. All kept their state in
a few large values.

| Pilot | What it reported |
|---|---|
| 1 | 13 exclusivity errors in the first kernel check, "all mechanical" |
| 2 | "about 45 sites" |
| 3 | about 45 errors, "the largest single source of rework" |

A fourth kernel, written without a guide or sight of this RFD
(`VectraOS-gem`, 2026-12-29), asked for nearly this rule under the name of
two-phase evaluation, giving `f(&m, core: 0, nowNs: m.clockNs)` and
`self.refundFrame(self.mems[mi].ownerDomain)` as cases.

Not all of those are this shape. Some held a binding from `if let h =
self.table[s]` across an `inout` call, which this proposal does not change. The
share of each has not been counted.

## Proposal

Add one exception to §5.6:

> A read of a place that has ended before the call begins, and whose result holds
> no view of that place, does not conflict with an `inout` access of the call.

It covers `self.wake(self.current)`, `g(&t, t.count)`, `h(x, &x)` and
`self.wake(self.next(after: 1))` where `next` is not `inout`. It applies to a
value that is copied implicitly (§5.2: `Trivial`, at most 64 bytes) and holds no
view.

These stay errors:

```vestra
self.load(self.table.span())     // a view of `self` lasts through the call
f(&x, eat(x))                    // a move, not a read
self.wake(self.takeNext())       // `takeNext` is `inout`: two writers
self.send(self.big)              // over 64 bytes: nothing is copied silently
```

## What the callee sees

The value as it was when the argument was evaluated. §5.6 already fixes the
order as left to right, so this is what the local gives today.

Where the compiler passes a `read` argument by address to save the copy, it must
copy it in this case. The language rule and the calling convention have to agree,
and this is where a mistake would be a miscompilation.

## Against

- §5.6 states one rule with no exception, and it is easy to teach.
- In `g(&t, t.count)` a reader may wonder whether `count` is read before or after
  `g` changes `t`.
- Generic code does not know that `T` copies implicitly, so the same call may be
  accepted when written with `Int` and refused in the generic form.

## Alternatives

- **Leave it, and improve the message** to show the line with the local. No
  risk, and every site still costs an edit.
- **Apply it to the receiver only.** It fixes methods and not `g(&t, t.count)`,
  and is harder to explain than the proposal.

## Before deciding

Count the pilots' exclusivity sites by shape. If less than half are this one,
the gain is smaller than the table suggests.

## Decision

Accepted as written by the owner, 2026-12-29. The count this RFD asked for first was not made. It is in `SPEC.md`.

A copy is excused from exclusive access and not from a move: `two(k.a, k)`, where
the second parameter takes `k`, stays an error. The owner accepted that on
2026-12-29.
