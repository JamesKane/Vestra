# A core calculus for views and linear values

Started 2026-12-26. This covers SPEC.md §5.3-§5.5, the part of §5.7 they need, and
`nonescaping` closures (§7.4). It is a small language with exact rules, written as a program
(`experiments/calculus/`), so the rules can be tested and not only read.
**Proved in Lean: calls, signatures, structs, optionals, stores through
views, branches, loops, early exits, `nonescaping` closures and errors** ([proofs/](../proofs/README.md)); the rest is tested. The changes it proposed were made in SPEC.md the same day
(§8, §9). "Rule 6" below is the rule of that name as it stood before.

## 1. Result

1. **The former §5.3 rule 6, "writable views take turns", was unsound.** Four small
   safe programs broke it (§4). Tightening its wording fixes three. The fourth
   passes an arena and a view made from it to one function, which cannot know the
   two are related, so no rule about the views in one function can catch it.
2. **One rule about signatures replaced it.** A function whose result can write
   must have something it is allowed to write through, or be `@disjoint`:

   > A result that can write needs a source that can write: an `inout` parameter,
   > or a `sink` parameter that holds a writable view. Otherwise the function must
   > be `@disjoint`.

   With it, rule 6 and the distinction between *anchors* and ordinary sources
   (§5.4) are no longer needed. Ordinary conflicts between places do the work.
3. **It costs nothing so far.** Among all functions in SPEC.md and `conformance/`,
   it rejected only `whole` in A34 and A36 and the unmarked `alloc` in A35, which
   existed to test rule 6. `whole` is legal as an `inout` method.
4. **A27 contradicted the spec.** It expected two pieces from `halves(&view)` to be
   rejected when used together, which rule 6 named as legal. The model accepts the
   line and finds it safe. A27 now tests a different mistake.
5. **The closure rules of §7.4 have three gaps**, H5-H7 (§9). SPEC.md did not say that a
   function value cannot be copied, nor that one stored in a struct cannot be used
   through `read`, nor what a closure body may assume about a captured slot. One
   correction closed each. The rest of §7.4 held up.

## 2. The language

```
T ::= Int | S | T? | Span[T] | MutSpan[T]          one-element views
    | Arena | Cell[T]                              storage handed out by a library
p ::= x | p.f | p[0]                               a place; [0] goes through a view
e ::= n | nil | p | copy p | Span.of(p) | MutSpan.of(&p) | S(e, ...)
    | p.take() | e! | f(a, ...)          a ::= p | &p | e        read, inout, sink
s ::= var x = e | p = e | p.put(e) | _ = e | var (x, ...) = p
    | if p == nil {s} else {s} | if ? {s} else {s} | while ? {s} | return e
```

Structs may be `linear` or `unique` and may hold views. Functions carry modes,
`@bounded` and `@disjoint`. `?` is a choice the checker knows nothing about.
Every expression makes a temporary, which stands for the spec's "value held by
an unfinished expression".

## 3. The rules

**State.** For each variable `x`:

| | |
|---|---|
| `B(x)` | its bound: a set of sources, each with an access, `r` or `w` |
| `spoiled(x)` | whether its views may still be used |
| `maybe(x)`, `moved(x)` | the paths moved out on some path, and on every path |
| `nil(x)` | the paths known to be `nil` |

A source is a place `p`, or `own(x)`: whatever parameter `x` already viewed when
the function was called. One bound serves the whole variable, as in §5.4.

**Access** is the one central judgement. `inout`, moving, assigning and going out
of scope are all writes.

```
access(p, k):   x = root of p
  x is not spoiled, and nothing at or around p has been moved out
  for every y, and every source (q, m) in B(y) where q overlaps p:
      if k = w or m = w, then y becomes spoiled
  if k = w, forget what is known to be nil at places that overlap p
```

`q` overlaps `p` when one is a prefix of the other. Spoiling a view that is never
used again harms nothing, so this forward rule says the same as "a *live* view
holds its sources", without computing liveness.

**Making a view.** `Span.of(p)` and `MutSpan.of(&p)` access `p` and have the bound

```
{(p, k)}  ∪  B(x) if p goes through a view or holds one
```

without `(p, k)` if the way to `p` goes through a `Span` first, since a `Span` is
copied and not borrowed. No write may go through a `Span` or a `read` parameter.

**Copy, move, take, unwrap, destructure, field.** The bound of the original.
**Building a value.** The union of the parts, all unspoiled once the last is made.

**Calls.** Evaluate and access the arguments left to right. Then none may be
spoiled: this is where `f(&x, x)` and `f(v, &x)` fail. The result's bound is the
union of these, over the parameters `@bounded` lists, or over all of them:

| Parameter | Gives |
|---|---|
| `read` `Int`; `sink` without views | nothing |
| `read` `Span` | `B` of the argument |
| `sink` with views | `B` of the argument |
| anything else | `(p, r)` or `(p, w)`, and `B` if it holds views |
| listed as `through:` | `B` only |

**Signatures.** The rule of §1.2, with "can write" meaning "holds a `MutSpan`".

**Return.** After every local has gone out of scope, the result is not spoiled,
and each of its sources is one the signature gives. So a view of a local fails
by itself. `inout` parameters are whole and unspoiled.

**Stores.** `p = e` with a view in `e`:

- The destinations are the root of `p` and, if `p` goes through a view, every
  source of that view.
- A destination the caller sees (a parameter that is `read` or `inout`, or any
  `own(x)`) accepts only sources already in **its own** `B`.
- A local destination adds the new sources to its `B`. Assigning a whole local
  replaces `B` and clears `spoiled`.
- No destination may be a source of what is stored in it.
- An `own(x)` accepts its own sources only if the type of `x` holds one view and nothing else
  nonescaping, and what that view reaches holds no `MutSpan` of views. Otherwise it accepts
  nothing but static data (H8, §10).

**Linear values.** When a variable goes out of scope, or is assigned over, every
linear part is in `moved`, or is an optional in `nil`.

**Joins** take the union of `B`, `spoiled` and `maybe`, and the intersection of
`moved` and `nil`. Loops repeat until nothing changes.

## 4. What was wrong with rule 6

`whole` is an ordinary method, `@bounded(by: self) func whole() -> MutSpan[Int]`,
that mints a view from a `read` receiver, as A34 and A36 did.

**H1, across a call.** `f` sees two unrelated parameters. Found by hand, then in
several forms by the search:

```vestra
func f(_ k: Arena, _ b: sink MutSpan[Int]) {
    var c = b
    var m = whole(k)
    use(&c)                    // c and m reach the same storage
    use(&m)
}
f(arena, alloc(arena))         // the most ordinary call there is
```

**H2, gathered into one value.** Rule 6 lets fields of one value be used together
"because safe code can never construct overlapping writable views inside one
value". It can: `P(x: whole(k), y: whole(k))`.

**H3, known `nil`.** `a` and `c` view one slot. `a[0].take()` makes `a[0]` known
`nil`; `c[0].put(loan)` fills it; `a[0] = nil` then loses the loan. §5.7 speaks of
writes that "may overlap", but judges overlap by path.

**H4, an old view through a new one.** `slot` holds a view older than `b`, and `v`
is a newer view of `slot`. Writing `v[0][0]` uses the old view, but rule 6 compares
`b` with `v`, which is younger.

H2-H4 can be closed by counting every access to a holder as a use of what it
holds, comparing the parts of a value as it is built, and ending known `nil` across
related views. H1 remains. `whole` relied on rule 6 in its `// Safety:` comment, so
the trouble started there: rule 6 invited a proof that does not hold.

## 5. How it is tested

`core.py` holds the checker and an interpreter. The interpreter knows nothing of
bounds. It gives each borrow a tag, kills the tags that an access excludes, and
stops the program if it:

- uses a view after a conflicting access, or storage that is gone,
- reads something uninitialized or moved,
- touches a parameter's storage behind its back during a call, or
- loses a linear value.

`touch(...)` stands for any callee: it uses everything it was given, twice. For the
repaired rules the interpreter is **strict**: only views derived from one another
may alternate. For rule 6 it is lenient, and allows taking turns.

| Run | Result |
|---|---|
| 34 hand-written programs: 29 with a known answer, mostly from `conformance/`, and 5 for H1-H4 | all as predicted |
| Search, the former rules | 6 went wrong among 881 accepted programs |
| Search, rule 6 tightened | 6 went wrong among 6,761, every one a form of H1 |
| Search, repaired rules without anchors | 0 went wrong among 466,470 (9.1 million statements) |
| Five rules broken on purpose | each found, within 2 to 3,113 programs |

The last row matters most: it says what the silence of the row above is worth. The
first generator missed H1 and one broken rule, and was improved until it found
both. 98% of the sampled programs run to their end and do not stop at a trap. `put`,
`split` and cells are the least exercised.

```sh
cd experiments/calculus
python3 run.py cases
python3 run.py fuzz 15000        # former rules, tightened, repaired
python3 run.py mutants 15000     # rules broken on purpose
python3 run.py long 120000 1000000   # repaired; the second number is the first seed
```

`compare.py` gives the same random programs to a compiler, printed as Vestra, and reports where it and the model disagree:

```
python3 compare.py path/to/vestrac 6000      # seeds; about 9,000 programs
```

The seeds take turns between plain programs, closures, errors, arrays, and programs that mix errors, temporaries and closures.
In the last kind some variables that a function is lent are replaced by temporaries, so that a view of one is used too late.
Programs that cannot be printed faithfully are skipped and counted, most of them about arrays. On 2026-12-27, with the
compiler at `8b162ae` and 10,000 seeds from 50000:

| | Both accept | Both reject | Only the compiler rejects | Only the compiler accepts | Skipped |
|---|---|---|---|---|---|
| Plain | 4,515 | 231 | 0 | 0 | 861 |
| Closures | 4,620 | 217 | 0 | 0 | 842 |
| Errors | 2,702 | 211 | 27 | 0 | 590 |
| Arrays | 3,814 | 250 | 2 | 0 | 1,568 |
| Mixed | 3,994 | 99 | 20 | 0 | 1,343 |

The 49 that only the compiler rejects are of three kinds, of which the shortest was read:

- 30: a literal as the error of a `Result` with an error set, `Result[Int, Int | V].err(1)`. This looks like an error in the compiler.
- 17: a `try` while an unfinished call holds an `Optional` of a `linear` type that is known to be `nil`. §5.5 makes no exception for
  that. The compiler is right and the model too loose.
- 2: a span changed in a loop over it. §7.5 forbids it. The compiler is right and the model too loose.

Earlier runs on the same day led to 17 errors in the compiler that rejected correct programs or, once, accepted a harmless wrong
one. They did not find the only one that was unsafe: a `catch` that used an error viewing a temporary. A review of the text did, and
the mixed programs were added because of it. With the compiler at `f63d459`, which had that error, they find it.

One seed in an earlier range (5640) is still accepted by the compiler only: a `put` into a slot whose old view is no longer valid.
`put` uses the old value (§5.5, settled later that day), so the model is right. Nothing reads storage that is gone.

The model changed too: a `catch` that does not name its error is no longer a use of it. A search of 40,631 accepted programs with
that change found none that went wrong. (`run.py errors 40000 7000000`, and 12,000 seeds of the mixed programs.)

## 6. Where the text needed interpreting

The first two are now in §5.4. The others went with rule 6.

- A store through `v` must also count `v` itself as a destination. "A store into that
  view's sources" does not say so.
- With several destinations, "that destination's own current bound" must be checked
  for each one alone, not against their union.
- Rule 6 read literally forbids reading a `MutSpan` while a `Span` made from it is
  alive. The table in §5.4 permits it, and it is harmless.
- `x.mutSpan()` twice: rule 6 says the first is suspended, §5.4 says the second is
  an error while the first is live. The model follows §5.4.

## 7. What it does not cover

- **What raw code owes.** A `Span` minted from a `read` receiver over storage that is
  also handed out for writing has the same problem as H1, and no signature shows it.
  A nonescaping type that writes through a private pointer is not seen as
  "can write" either. Both stay with the author, under obligation 4 of §12.1, which
  now says so.
- Escaping closures, captured rows, brands and suspending closures (§7.4), `dyn P`, generics, capabilities in rows, fibers,
  `defer`, arrays with indices, `match inout`, `@repr(union)`, nonescaping types
  that hold no view.
- **A full proof.** Calls, signatures, structs, optionals, stores through views, branches, loops,
  early exits, `nonescaping` closures and errors are proved in Lean. A callee that rearranges the
  views behind its parameter is proved for slots directly behind it ([proofs/](../proofs/README.md), step 10). The statement to prove for the rest is: *if every function is accepted, `main`
  never gets stuck.* The invariant is that every unspoiled view's tag is alive, and
  that each tag's storage lies under a place in its bound.

## 8. Changes made to SPEC.md

Made on 2026-12-26. Each is a correction or a removal, as the freeze allows.

1. §5.4 has the signature rule of §1.2.
2. §5.3 rule 6 no longer lets views take turns. Distinct fields stay independent.
3. §5.4 no longer has anchors. A `@disjoint` result has ordinary sources, and its body
   follows the general rule. The promise is wider: nothing else that is live, of any
   kind, reaches that storage.
4. §12.1, obligation 4: exclusivity in the caller does not excuse a minted view.
5. §5.4: the first two clarifications of §6.
6. `conformance/`: A27 and A34-A36 are revised, and A48-A51 stand for H1-H4.

7. §5.4: a closure cannot be marked `@disjoint`, so where its result can write and its
   parameters cannot, it may return only what a `@disjoint` call gave it. This went in
   before the model had closures. The model now confirms it, and needs no rule of its
   own for it: every other writable view would come from a capture, which a closure may
   not return a view of.

## 9. Closures

### What was added

```
T ::= ... | nonescaping (T, ...) -> U              also `linear`, or `@shareable`
a ::= ... | { x, ... => s }                        a literal, only as an argument
e ::= ... | p(a, ...)                              a call of a function value
```

**A literal** has its body checked alone, over a copy of the state in which it is
written. What the body does to each variable around it is recorded. Then, at the literal:

- Each captured place is accessed once, `r` or `w`, whichever is the stronger the body
  needs. Overlapping captures count as one.
- The closure value's bound is the union of the captures' `(p, k)`, their own bounds, and
  the bounds of what was moved in. So `apply(&n, { n = 1 })` fails by the ordinary rule
  for calls.
- Only a `linear` closure moves anything in. Inside it, what moved in is a local.
- A capture is a destination the caller sees, so a store into it accepts only sources
  already in its own bound. A result may come only from the closure's own parameters.
- A `@shareable` closure has no `w` capture.

**Using a function value** (calling, passing or capturing it) is a `w` access to its
place, or `r` if it is `@shareable`. Calling a `linear` one moves it.

### What was wrong

All three were accepted by the rules as written, and the interpreter then got stuck.

**H5, a copied function value.** §7.4 makes `f({ f({}) })` an error, because the inner call
could change what the outer one is using. A copy avoids it:

```vestra
func again(_ f: nonescaping (nonescaping () -> Unit) -> Unit) {
    let g = copy f
    f({ g({ }) })              // two places, one closure: it runs inside itself
}
```

§5.2 lists the move-only types, and function values were not among them.

**H6, a function value in a struct.** `struct Job { let run: nonescaping ... }` may be passed
`read` twice, as in `both(job, job)`. Each callee parameter is its own place, so
`a.run({ b.run({ }) })` looks like two closures. §7.4 called the use an `inout` access, but
did not say that an `inout` access is impossible through a `read` path here.

**H7, a captured slot.** `s` is `nil` where the closure is written, so its body may assign
`nil` over it. If the body then fills `s`, the second run loses the first run's value:

```vestra
var s: Loan? = nil
twice({ s = nil; s.put(makeLoan()) })
```

§5.7 ended known `nil` when a closure borrows the slot `inout`, but that spoke of the
code around the closure, not of its body.

### Changes made to SPEC.md

Made on 2026-12-26. Each is a correction, as the freeze allows.

1. §5.2: `nonescaping` function values are move-only, unless `@shareable`.
2. §7.4: a function value held in a field, element or payload may be used only where that
   place can be borrowed `inout`, so not through a `read` parameter or a `Span`. A
   parameter or local that is itself a function value may be used however it is declared.
3. §5.7: in the body of a closure that is not `linear`, no captured place is known to be
   `nil` at the start, since the body may have run before.
4. `conformance/`: one program for each, A52-A54.

### How it was tested

| Run | Result |
|---|---|
| 19 more hand-written programs with a known answer, and 3 for H5-H7 | all as predicted |
| Search, repaired except for H5 | found after 237 accepted programs |
| Search, repaired except for H6 | found after 2,260 |
| Search, repaired except for H7 | found after 1,930 |
| Three closure rules broken on purpose | each found, within 1,839 programs |
| Search, repaired | 0 went wrong among 84,770 (1.5 million statements) |
| The five older broken rules, without closures | each found: four within 5,414 programs, the fifth after 33,219 |
| Search without closures, repaired | 0 went wrong among 53,551 (1.0 million statements) |

One version of the generator gave all the closure rows. Earlier versions gave clean results
that meant less than they seemed to: one never found H6 in 56,706 programs, and the
next lost H7. Two changes mattered most:

- `touch`, which stands for any callee, now passes closures that use everything else the
  callee was given.
- Programs pass one place twice more often, store function values in structs, and
  write to captured slots.

```sh
JOBS=8 python3 run.py closures 12000      # JOBS limits the processes; default, all cores
```

## 10. H8, found while joining the proofs

The proof of calls has no stores through views, and the proof of stores has no calls. Putting
the two together showed what neither could:

```vestra
func f(_ p: sink X) { p.m[0] = copy p.r }     // X holds r: Span[Int], m: MutSpan[Span[Int]]

var slot = Span.of(j)
f(X(r: Span.of(i), m: MutSpan.of(&slot)))     // slot now views i, and the caller thinks j
i = 1
use(slot)                                     // its borrow has ended
```

§5.4 let a store use the destination's own bound. In the body, all that `p` came with is one
source, `own(p)`, so `p.r` counted as derived from what `p.m` views. The searches of §5 and §9
missed it, because no struct had both a view and a slot that the view fits.

The correction in §5.4, made on 2026-12-26, is the last line of "Stores" in §3 here. An array of
views counts as several views, and so do the elements behind a `MutSpan[MutSpan[Str]]`, since
each may lead to another slot. `conformance/` has A55.

| Run | Result |
|---|---|
| Aimed search (`planted.py`), before the correction | 979 went wrong among 40,728 |
| Aimed search, after | 0 among 40,358 (0.9 million statements) |
| General search and one over fewer types, before | 3 went wrong among 104,261 |
| The same, after | 0 among 104,253 |
| Closures, after | 0 among 2,335 |

## 11. H9, a `@disjoint` result that reaches a `MutSpan`

Found the same day, in the same work. §5.4 said that the sources of a `@disjoint` result
"are all held `read`". That was too little when the result reaches a
`MutSpan` that came with an argument:

```vestra
@disjoint func peek(_ w: read MutSpan[Int]) -> Span[MutSpan[Int]] { return Span.of(w) }

var w = MutSpan.of(&x)
let p = peek(w)
use(x)                // was allowed: `p` holds `x` only `read`
use(p[0][0])          // but reading `x` ended `w`, which `p` goes through
```

Anchors hid this. They had left SPEC.md (§8), but `core.py` still kept them unless told otherwise, and with
them a `@disjoint` function returns nothing but what another one gave
it. The large search of §5 ran without anchors and did not find it either, because no program
in it returned such a view.

**The correction**, made in §5.4 on 2026-12-26, leaves the special case out, and `core.py` no longer has
anchors in its repaired rules. `conformance/` has A56. A `@disjoint` result holds its sources as the arguments did: the
place of a `read` argument `read`, and what the argument views as the argument held it. Several
allocations from one arena may still be used together. It also makes an arena's results
hold the buffer under the arena for writing, as they should: by the former words, code
could read the buffer while an allocation in it was being written.

| Aimed search | Result |
|---|---|
| Before the correction | 3,434 went wrong among 25,287 |
| After (`disjoint_as_held` in `core.py`) | 0 among 25,287 |

## 12. Branches and loops

Proved on 2026-12-26 with the rules as they stood; no hole was found. The comparison with the proof
showed a fault in `core.py`: it refused some correct loops ("no-fixpoint"), so the searches
above never ran such programs. After the correction, with new seeds:

| Search | Accepted | Went wrong |
|---|---|---|
| General | 22,675 | 0 |
| Aimed at H8 | 5,438 | 0 |
| Aimed at H9 | 6,246 | 0 |
| With closures | 3,783 | 0 |

Each deliberately broken rule was found again. One of them, "any view may be stored where the caller
sees it", was missed by the general search among 8,145 programs, and found by `planted.py` after 33.

## 13. Early exits

Proved on 2026-12-26 with the rules as they stood; no hole was found. `core.py` had no `break` or
`continue`, and the generator never wrote a `return` inside a branch or a loop, so **no search above
covers early exits**. Both have them now. With new seeds:

| Search | Accepted | Went wrong |
|---|---|---|
| General | 23,479 | 0 |
| Aimed at H8 | 4,101 | 0 |
| Aimed at H9 | 3,733 | 0 |
| With closures | 3,806 | 0 |

If the checker forgets what is known at a `break`, the search finds it after 53 programs, and for a
`continue` after 19. Both are in `run.py mutants`.

## 14. Closures, proved

Proved on 2026-12-26 with the rules as they stood; no hole was found. The proof does not take the closure
rules of §9 as given. It writes a closure out as a struct of its captures and a function, and the function value
as a view of that struct (or, for a `linear` one, the struct itself). The corrections for H5, H6 and H7 then
follow from the rules for views and calls. [proofs/README.md](../proofs/README.md), step 7, says what is covered and
what is stricter than SPEC.md.

Lean and `core.py` agree on 39,935 functions in 20,000 random programs with closures, 14,740 of them
refused.

## 15. Errors

Added on 2026-12-26: `throws(E)` with sets of errors, `Result`, `try`, `try?`, `try!`, `throw`, `do`/`catch`
and `match sink` on a `Result`. No hole was found, and no rule changed.

In `core.py` they are rules and steps of their own. At each `try` the checker follows the error path:
what an unfinished expression holds is dropped, then what the scopes hold up to the `do` or the end of the
function, and a linear value among it is refused. What a `catch` knows is what all those paths agree on. The error
has the sources that the signature gives the call. `run.py cases` has 24 programs with a known answer
(X1 to X24).

The search accepted 33,513 random programs with errors (906,364 statements), and none went wrong.

| Rule broken on purpose | Found after |
|---|---|
| A linear value in an unfinished expression is lost at a `try` | 533 programs |
| A thrown view may come from anywhere | 31 |
| A `catch` knows only what the last `try` did | 908 |
| Linear values may be dropped | 12 |

The first of these was missed at first: the generator hardly ever wrote a `try` after another value in one call. It does now.

On 2026-12-29 a `throw` inside a `do` began to go to its `catch`, as a failed `try` does
([RFD 6](rfd/0006-throw-inside-do.md)); before, it left the function. X16 changed with it and X25 to X27 were
added. The search, which now writes such throws, accepted 16,793 programs (610,424 statements) of 30,000, and
none went wrong. Each rule of the table, broken on purpose, was still found.

In Lean the same constructs are written out with what was already proved ([proofs/README.md](../proofs/README.md),
step 8). The two agree on 45,060 functions in 15,000 random programs.

```sh
JOBS=8 python3 run.py errors 15000
```

## 16. Temporaries

Added on 2026-12-26, after the comparison with the text ([06-model-coverage.md](06-model-coverage.md), M8 and M10). An
argument may now be a temporary, lent `read` or `inout`, as in `f(MutSpan.of(&x))`. It ends with its statement, in the
checker and in the interpreter; one made for a `match` lasts as long as the `match`. A closure written in a call and lent is
such a temporary too. Until then the interpreter never ended one, so no search could find a view of it.

With the former rules the interpreter gets stuck on both M8 and M10. `run.py temps` aims at functions that hand back a view of
what they were lent.

| Run | Result |
|---|---|
| Aimed at temporaries | 0 went wrong among 77,926 accepted (1.6 million statements) |
| General | 0 among 55,792 |
| Closures | 0 among 18,914 |
| Errors | 0 among 8,962 |
| Broken: a temporary `MutSpan` is never a source (M8) | found after 192 programs |
| Broken: a lent closure is not a source (M10) | after 22 |
| Broken: a kept closure does not hold its captures (M9) | after 342 |

One older broken rule, "any view may be stored where the caller sees it", is found late: after 8,424 and 12,186 programs from two
starting points. The generator before this change took 10,812, and missed it in 37,522. The search is weak there;
`planted.py` aims at a part of it.

**What the rule costs.** A closure written in the call is a source of a returned view, by the default rule of §5.4. So this is refused:

```vestra
func pick(_ xs: Span[Int], _ f: nonescaping () -> Unit) -> Span[Int] { f(); return xs }

let t = pick(s, { n += 1 })
use(t)                            // the closure is gone, and `t` might have come from it
```

With `@bounded(by: xs)` it is accepted, and so is using the result within the statement.

```sh
JOBS=8 python3 run.py temps 100000
```

## 17. Two rules about declarations

Also on 2026-12-26 (M2 and M5): the storage of a `sink` parameter is not assigned or lent `inout`, and `@disjoint` needs a result that
can hold a view. Neither was a hole. The example of H1 in §4 assumed the first was allowed, and now has a `var`.

## 18. Arrays

Added on 2026-12-26 to `core.py`; Lean has them for each length of a span by itself ([proofs/README.md](../proofs/README.md), step 11). An array has three elements. An index is a constant or known only when the program runs. New are
array literals, `span()` and `mutSpan()`, `split`, `chunks` and `next`, `for x in a`, `for inout x in a` and `for x in sink a`. At run
time a span views a range of cells, and an index picked by chance stands for `a[i]`.

- Elements of an array at different constants are independent (§5.3 rule 4); any other two indexes overlap, and so do all elements
  reached through a span.
- An element at a constant index can be known to be `nil`, one at a dynamic index never.
- Pieces hold what the split span held, and the span if it has a name. A chunk holds what its sequence did, but not the sequence.
- A loop holds its array until it ends. One that consumes a linear array cannot be left.
- A closure that uses `a[i]` captures all of `a`.

All 31 hand-written programs do as expected. `run.py arrays` found 0 that went wrong among 37,359 accepted programs (776,000
statements). Each rule was broken in turn:

| Broken rule | Found after |
|---|---|
| A dynamic index is taken for another element | 46 programs |
| A dynamic index may be known `nil` | 811 |
| An array of slots counts as one (H8 for arrays) | 190 |
| Pieces do not hold the span | 3 |
| A chunk does not hold what the sequence does | 3 |
| A loop does not hold its array | 1 |
| A loop over a linear array may be left | 162 |

After the exception for pieces of a temporary span (M15) the search ran again from other seeds: 0 of 28,001 went wrong, and each broken rule was found
within 1,400 programs.

The first generator missed the third of these and never called `next`; it now has setups aimed at both. Pieces of
arrays of `MutSpan`s are the least exercised.

Not modelled: a one-element span and a span of an array are two types here and one in the language; bounds checks matter only as traps; there
are no sub-spans except by `split`. Views of a loop's element may be kept past its round, which is more than §7.5 promises.

```sh
JOBS=8 python3 run.py arrays 40000
python3 run.py array-mutants 6000
```
