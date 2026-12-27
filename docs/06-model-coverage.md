# What the models say of each rule

Written 2026-12-26, for whoever reviews the core calculus. It goes through SPEC.md §5.3, §5.4, §5.5, §5.7 and the
`nonescaping` part of §7.4, and says for each rule where `core.py` ([experiments/calculus/](../experiments/calculus/core.py))
and the Lean checker ([proofs/](../proofs/README.md)) have it, and where they differ from the text. The proofs
show that what the Lean checker accepts does not get stuck. They cannot show that it checks what SPEC.md says; that is
what this table is for.

**The author of the models wrote this table.** A second AI model (Fable) then reviewed SPEC.md and the models by
itself, without seeing the table. M8 to M12 come from that review, and it found M2, M3 and M5 too. It did not find M1.
What it could run was run again before it went in here. No person has reviewed either.

How to read it:

| Mark | Meaning |
|---|---|
| yes | the rule is there, and says what the text says |
| follows | not a rule of its own; it comes out of others |
| stricter | refuses something the text allows |
| **looser** | accepts something the text refuses |
| part | some of it, as the note says |
| – | not there |

"Lean" is the joined checker (`Stores.lean`, `Joined.lean`). Names such as A26, C8 and X5 are programs in
[cases.py](../experiments/calculus/cases.py). M1 to M21 are the mismatches in §1.

## 1. Mismatches

None is a program that the models accept today and that goes wrong. M10 and M18 were: `core.py` accepted them, and its interpreter could not notice. M1 to M6 were checked by running them on
`core.py`, and M1, M2, M5 and the moved-in half of M3 on Lean as well. The rest of what is said of Lean, and M7's loop and stores, is from reading. M8 was from reading alone at first; `core.py` can now express it, and gets stuck with the former rule. M1, M8 and M9 were corrected in SPEC.md the same day, with A57 to A59 in
`conformance/`; they are described here as they stood. M11 and M13 to M17 were corrected there too, and M2, M5 and M10 in the models. On 2026-12-27 M18 and M19 were found, and the rest were
settled, M3 and M7 by corrections in SPEC.md. None is open.

**M1. The text does not say what a borrow through a `Span` holds.** §5.4's table gives `Span.of(a)` "the place `a`, and,
if `a` is `nonescaping`, `a`'s own bound". Take `a` to be `s[0]`:

```vestra
var x = 1
let s = Span.of(x)
let t = Span.of(s[0])     // by the table: bounded by `s[0]`, an Int, and by nothing else
x = 2                     // disturbs `s`, but not the place `s[0]`
use(t)                    // must be refused
```

Both models give `t` the bound of `s` as well, and refuse this. §5.3 rule 6 says that a view made from a `MutSpan` "holds `v` in
turn", which covers that case; nothing covers a `Span`. Read by the letter, the table is **too loose**. It is also too
strict in one way: `s` may be assigned while `t` lives, as a `Span` is copied, and both models allow that. *Corrected* in that row: if `a` is reached
through a view, that view's bound too; and if the first view on the way is a `Span`, not the place.

**M2. A `sink` parameter can be changed in the models.** §5.7: it "may be moved from but never assigned", and a field is
"reassigned if the root is a `var`". `core.py` refused to assign it whole, but let a field of it be assigned, and let it be borrowed
`inout`. Lean allowed all three. This is about mutability; no view goes wrong by it, and Lean's theorem does not need the rule.
*Corrected in both models* on 2026-12-26: `core.py` refuses all three, and so does Lean (`assigns`). One exception is left in Lean,
which writes the capture of a function value as a writable borrow and cannot tell it from `MutSpan.of(&f)`. The example of H1
broke this rule itself, and now moves its parameter into a `var` first. They have no `let` either: every local is a `var`.

**M3. Known `nil` in a `linear` closure.** §5.7 said that no captured place is known to be `nil` "in the body of a closure that is
not `linear`", so in a `linear` one it is. Both models forget it for a place captured by borrow. For one that is moved in,
`core.py` keeps it and Lean forgets it. *Corrected in SPEC.md* on 2026-12-27, to what `core.py` does: a captured place that is borrowed is a view of that place, and what is
known of a place is not known of a view of it. This refuses a few harmless programs, which can use `put`. Lean stays stricter, and safe.

**M4. How deep the rule against planting looks (H8).** §5.4 asks that what the parameter's view reaches "holds no `MutSpan` of
`nonescaping` elements". By §5.8 a `Span` does not *hold* what it views, so `MutSpan[Span[MutSpan[Str]]]` passes. `core.py`
looks through the `Span` too, and refuses. Nothing can be written through that inner `MutSpan` (§5.3 rule 3), so the text looks
right and the model too strict. *Settled* on 2026-12-27: `core.py` now follows the text. A search aimed at such types accepted 26,300 programs, 3,409 of them with
a function that stores where its caller sees it, and none went wrong. The same search at the types that the rule is for, with the rule off, found 377 bad ones among 5,606. Lean is still stricter (step 10).

**M5. The conditions on declaring `@disjoint`.** The text asks that every source come from a `read` argument, and that
the result type can hold a view. `core.py` checked the first and not the second. Lean's joined checker checked neither, and its
theorem holds without them. *Corrected in both models* on 2026-12-26 (`disjointOk` in Lean), which also want something listed. Its raw code only ever hands out new storage, so Lean does not test the
author's promise.

**M6. A closure that is not `linear` for a `linear` parameter.** §7.4 allows it, and consumes the value. Neither
model does; both want the same type. The generated closure is given the expected type, so only passing on a *value* is affected.
*Settled where the value is used in the block that converts it:* the compiler can wrap it in a `linear` closure that owns it and calls it once, which the rules accept as they are (one example, step 14 of the proofs). A converted value that leaves that block is not covered.

**M7. Where the text is silent.** Code after a `return`: `core.py` refuses it, Lean does not look at it. A loop whose facts do
not settle: both stop after 20 rounds and refuse. When a store goes through a view, `core.py` skips a source whose type cannot hold a view;
§5.4 said "each of its sources", which would refuse more. *Corrected in SPEC.md* on 2026-12-27. The first two are now in §5.7 as well: code that nothing reaches is an error, as in `core.py`, and a loop has no limit on rounds. The limit in the models only refuses more.

**M8. A view of a temporary `MutSpan`.** §5.4: a `MutSpan` argument passes on its place "when it is a named place or the result may
hold a `dyn P`". A temporary one is then no source, so the rule that a temporary source ends with the statement does not
apply. But a body may return a view of that place, as A56's `peek` does:

```vestra
func peek(_ w: read MutSpan[UInt8]) -> Span[MutSpan[UInt8]] { Span.of(w) }

let p = peek(MutSpan.of(&x))      // by the letter bounded by `x` alone
let v = p[0][0]                   // the temporary that `p` views is gone
```

**The text is too loose.** *Corrected:* its place counts also where the result may hold a view of a
`nonescaping` value, as it already did for `dyn P`. Then `first(a.mutSpan())` stays as it is. The place always counting would be simpler and
refuse more. At the time neither model could lend a temporary. `core.py` now can (docs/05 §16), and so can Lean
(step 12), where it is proved that a temporary `MutSpan` need not count otherwise. Other temporaries always do.

**M9. What a function value is bounded by.** §5.4's table has no row for a closure. §7.4 says that its borrows last "exactly as
long as the call", and that the callee "cannot store or return" it, but no rule forbids that:

```vestra
struct K { var f: nonescaping () -> Unit }
func wrap(_ f: sink nonescaping () -> Unit) -> K { K(f: f) }

var k = wrap({ n = 1 })
let r = Span.of(n)                // by the letter `n` is free again
k.f()                             // changes `n` under `r`
use(r)
```

Both models accept `wrap`, bound the value by its captures, and refuse this caller. **The text is too loose or
contradicts itself.** *Corrected:* the table has a row for a closure, each place it captures by borrow, with the access it needs, and the own
bound of what it captures; and the borrows last as long as the function value does.

**M10. A view of a temporary closure.** `func keep(_ g: @shareable nonescaping () -> Unit) -> Span[...] { Span.of(g) }`, then `r = keep({ ... })` and
`r[0]()` in a later statement. §5.4 ends the temporary with its statement. `core.py` accepted it, and its interpreter never ended the
temporary, so no search could show it. *Corrected in `core.py`* the same day (docs/05 §16): it now gets stuck with the former rule, and is refused. In Lean closures are named, and it cannot be written.

**M11. Known `nil` behind a view.** §5.7 tracks "a local, a parameter, or a field path of one". Both models also track `m[0]` for an
`inout MutSpan[Loan?]`, so `if m[0] == nil { m[0] = nil }` is accepted. **Looser** than the text, and proved safe.
*Corrected in SPEC.md* on 2026-12-26: §5.7 now includes places reached through a `MutSpan`. What it says of other indexes was from reading
only at first; `core.py` now has arrays and does the same. A50 assigned `a[0] = nil` without knowing it to be `nil`, one line before its marked error; it now uses `take()`.

**M12. Raw storage in Lean never ends.** So storing a raw view where the caller sees it is accepted; the text
and `core.py` refuse it. **Looser.** (A `@disjoint` function without any source was accepted too, until M5 was corrected.) Lean refuses an allocation used after its arena is reset, but its machine would run
that, so the theorem says nothing about that rule, nor about unattached views.
*Settled* on 2026-12-27 for allocations that are written out with a `Span` of their arena (step 12): all of these are then refused, and get stuck if run. A bare raw view in Lean is as before.

**M13. Writing through a view held in a `sink` parameter.** For `_ w: sink MutSpan[Int]`, may the function write `w[0] = 1`? §5.3
rule 3 lists what makes a `MutSpan` read-only: a `read` parameter, a `let`, and so on. It does not name `sink`, and §5.7 speaks only of
assigning the parameter itself. Both models allow it. A20 moves such a parameter into a `var` before it writes,
which suggests that it was thought to be read-only. Found on 2026-12-26, while M2 was corrected. *Corrected in SPEC.md* the same day: §5.3
rule 3 now says that it is allowed.

**M14. Known `nil` goes along with a move.** After `var s: Loan? = nil` and `var u = s`, both models know `u` to be `nil`, and accept `u = nil`.
§5.7 lists how a place comes to be known, and a move is not in the list. **Looser** than the text, and proved safe. Found on
2026-12-26, while M11 was corrected. *Corrected in SPEC.md* the same day: §5.7 now says so.

**M15. Pieces of a temporary span.** §5.3 rule 5 lets `split` and `chunks` be called on a temporary such as `a.mutSpan()`. If the elements
are `nonescaping`, §5.4 makes that temporary a source, so the pieces end with the statement. `core.py` followed §5.4. Pieces view the array and
never the span itself; with that exception made in a copy of `core.py`, 0 of 2,790 accepted programs went wrong.
*Corrected in SPEC.md and `core.py`*: the temporary is no source of the pieces. The full array search then found 0 of 28,001 that went wrong.

**M16. Whether a loop holds its array.** §7.5 says that a `for` loop borrows each element. It does not say that the array stays borrowed between two
rounds. `core.py` holds it until the loop ends. *Corrected in SPEC.md*, which now says so.

**M17. What a closure captures of `a[i]`.** §7.4 speaks of the captured place. If `i` is worked out in the body, no element is known outside.
`core.py` captures the whole array. *Corrected in SPEC.md*, which now says so. M15 to M17 were found on 2026-12-26, while arrays were added.

**M18. A closure that outlives the block that wrote it.** §7.4 says that the captures of a `nonescaping` closure "stay in the frame that wrote the
closure". That frame was no source of the function value, only the captured places were, so this was accepted:

```vestra
func reader(_ w: read MutSpan[UInt8]) -> Job { wrap({ let seen = w[0] }) }

var job = reader(w)               // by the letter bounded by `w`, which lives on
job.run()                         // reads its captures in the frame of `reader`, which is gone
```

**The text was too loose**, and `core.py` with it. No search could notice, as closures owned their captures in its interpreter. Lean has them in the frame, and refused it. Found on
2026-12-27 by a review (Fable) of a first correction, which had only closed the case of a temporary `w` and gave the program above as a good one. *Corrected in both*
(A60, A61): the block that wrote a closure is a source of it. With that rule off, `core.py` accepts both bad programs, and both get stuck. The search over temporaries then finds a bad program too, after some 2,000; the one over closures found none in 2,845. The sentence that M8 corrected
now also names thrown errors, and abstract types not known to be `Escapable`.

**M19. What a `defer` may use.** §5.5 said that its block means "exactly what writing that block at each such exit would mean", and also that it runs
after the locals declared below it are destroyed. A block written at the exit can use a view of such a local. The one that runs later would use it after it is gone. **The text contradicts
itself.** Found on 2026-12-27 by the same review, by reading. *Corrected in SPEC.md*: the block is taken to stand after those locals are destroyed. No further rule is needed: written out like that in Lean (step 12), the bad program
is refused by the rules that were there, and gets stuck. `core.py` has no `defer`.

**M20. A result that had nothing to do with a closure was bounded by it.** §5.4 made every argument a source of a `nonescaping` result. With M10 and M18 a function such as
`find(s, { ... }) -> Span[Int]` then gave a view that died with the closure, at the end of the statement. `@bounded(by: s)` helped, but not for a call through a function type. Found on 2026-12-27 by a review (Fable).
*Corrected in both* (A63): a function value is a source by default only if the result may hold one, or a view of something `nonescaping`. In Lean every function and function type lists its sources, and
`sound` holds for any list, so this is only another default. `run.py sources` tries all 1,152 short programs of one form: 228 are accepted, 64 of which the former rule refuses, and none goes wrong. With each of four rules broken, among them a caller that forgets a closure which the result does hold, 52 to 76 go wrong. Of 2,000 random programs 1,181 were accepted, 244 of them new, and none went wrong.

**M21. Reading through a `MutSpan` while a `@disjoint` result made from it lives.** §5.4 refuses it. `core.py` and Lean accept it, since their raw code only hands out new storage, and then it is harmless.
The text also allows a result that lies in the storage under the `MutSpan`. An example in Lean (step 12) has a view made through the `MutSpan` stand for one: with a read through the `MutSpan` in between, its next use
gets stuck. *Settled* on 2026-12-27: the text is right and stays. The models are looser here, so no search or comparison tests this rule. Found by a review (Fable).

**What the machines do not notice.** An error that `try?` drops is not checked for a linear value by `core.py`'s interpreter, so no
search tests that line of the checker. In Lean, a `main` that returns a linear value is accepted and does not get stuck.
`core.py` cannot form a view into the payload of an optional. Lean can (step 13), so §5.6's rule on that is proved for an `Optional`, but not compared. For an enum with several payloads it rests on how the enum is written out.

## 2. §5.3, the Law of Exclusivity

| Rule | `core.py` | Lean | Note |
|---|---|---|---|
| 1, 2. Many `read` or one `inout` | yes | yes | `access` spoils what conflicts; use of a spoiled view is refused. No liveness is computed |
| 3. Through a `read` path a `MutSpan` only reads | yes | yes | `type_at`, `Ty.at_` |
| 4. Fields are independent, judged by path | yes | yes | Lean has pairs of pairs |
| 4. Array elements, constant and dynamic indices | yes | yes | In Lean `a[i]` is checked as each element in turn |
| 4. `@repr(union)` | – | – | |
| 5. `split` | yes | yes | M15. In Lean once for each length |
| 5. `chunks` | yes | yes | M15. The same; not in a loop |
| 6. A writable view holds its source exclusively | yes | yes | |
| 6. A view made from a `MutSpan` holds it in turn | yes | yes | |
| 6. The same, from a `Span` | yes | yes | M1, A57 |
| 6. Pieces of one value are independent and keep its whole bound | yes | yes | A27 |
| 7. Contents of `RawCell` and `Atomic` | part | – | `RawCell` only, through three built-ins |
| Views of arrays (`span()`, `mutSpan()`) | yes | yes | |
| `Span.of`, `MutSpan.of` | yes | yes | |
| The place may not be a temporary | follows | follows | Only a place can be written there |

## 3. §5.4, views

**What a view is bounded by**

| Rule | `core.py` | Lean | Note |
|---|---|---|---|
| Borrow of a place | yes | yes | M1 |
| Reading a `MutSpan` as a `Span` | yes | yes | Written as `Span.of(w[0])` |
| Static data: empty | – | – | |
| A closure: its captures, and the block that wrote it | yes | yes | M9, M18, A59 to A61 |
| Copy, move, field, pattern | yes | yes | One bound for a whole variable |
| `nil`: empty | yes | yes | |
| Built from parts: all their sources | yes | yes | |
| Built from no view: unattached | – | – | No `nonescaping` type without a view |
| Raw mint, tied to its discharge | part | part | Allocations from an arena: M12 |
| `dyn P` | – | – | |

**A call's result**

| Rule | `core.py` | Lean | Note |
|---|---|---|---|
| `read` and `inout` arguments are sources | yes | yes | In Lean, a view made just before the call |
| Except a `read` `Primitive` | yes | part | `Int`. In Lean the signature must leave it out |
| Except pointers, `StrConst`, `fn` | – | – | |
| Capabilities in the row, receivers | – | – | A receiver is an ordinary parameter |
| Declared type, for type parameters | – | – | No generics |
| `Span` argument: its own bound | yes | yes | |
| The same passed `inout`: its place as well | yes | yes | |
| `MutSpan` argument: its bound, and its place if named or viewed | yes | yes | M8, A58 |
| `sink`: own bound if `nonescaping`, else nothing | yes | yes | |
| A temporary lives to the end of the statement | yes | part | M10. A `MutSpan` (step 12) |
| An `inout` place is held exclusively; own sources as before | yes | yes | |
| `by:` | yes | yes | Lean always has a list |
| `through:`, and its conditions | yes | part | Lean has it only for an `inout` parameter that `moves`, so not A25 (`read self`). Without `dyn`, `@threadbound` and generics |
| The list is not empty; no exempt argument in it | yes | part | In Lean a result that is a view and has an empty list is refused if it is made from anything |
| Protocol requirements and implementations | – | – | |
| A function used as a value | – | – | Only closure literals become function values |
| A result that can write needs a source that can | yes | yes | H1. In Lean the theorem does not need it |
| The same for a closure | follows | follows | C12 |

**`@disjoint`**

| Rule | `core.py` | Lean | Note |
|---|---|---|---|
| Sources held as the arguments held them | looser | looser | H9, A33, A35. Both let the caller read *through* the `MutSpan` that the argument views. The text rightly does not: M21 |
| Nothing special in the body | yes | yes | |
| Sources only from `read`; result can hold a view | yes | yes | M5, M12. In Lean the theorem does not need it |
| Requirements, locks | – | – | |

**The body, and stores**

| Rule | `core.py` | Lean | Note |
|---|---|---|---|
| A returned view has only the signature's sources | yes | yes | A18, A47 |
| An unattached view needs at least one source | part | part | For an arena's allocation: M12 |
| A closure may not return a view of a capture | yes | yes | C11 |
| A store is into the view and each of its sources | yes | yes | M7 |
| Sources outlive the destination | yes | yes | |
| Paths that join: the sources of both | yes | yes | |
| No place holds a view of itself | yes | yes | Judged by the whole variable |
| Into what the caller sees, only from that place's own bound | yes | stricter | Each destination alone. Lean: nothing, or by step 10 |
| Not one part of an argument behind another (H8) | yes | stricter | M4 |
| The same through a capture | yes | stricter | |
| `static`, heap, pointers, escaping closures | – | – | |
| `put` as a store | yes | yes | |
| `replace` as a store | – | follows | `take`, then `put` |

**The rest**

| Rule | `core.py` | Lean | Note |
|---|---|---|---|
| What holds a view is `nonescaping` | yes | yes | |
| No `deinit` on such a type | – | – | No `deinit` at all |
| A linear view holds its sources until consumed | yes | yes | A26 |
| No move, consume or assignment under a live view | yes | yes | E06 |
| The source is free again after the last use | yes | yes | |

## 4. §5.5, linear types

| Rule | `core.py` | Lean | Note |
|---|---|---|---|
| Consumed on every path, all exits | yes | yes | Drops are written out in Lean |
| The error path of each `try` | yes | follows | X2 to X6 |
| What holds a linear value is linear | yes | yes | |
| 1. Transfer: return, `sink`, capture, call | yes | yes | |
| 2. Destructure | yes | yes | In Lean, `consume` ends the linear value itself |
| 2. Only where every field is visible | – | – | |
| 3. Known `nil` | yes | yes | |
| No implicit drop, `sink` parameters included | yes | yes | |
| A temporary is not passed `read` or `inout` | yes | follows | A linear one; others may be lent |
| No assignment over a live one | yes | yes | A16 |
| `_`, `default`, `..`, patterns without a payload | – | – | |
| `if let` and `while let` | – | yes | Over a place (step 13). Over an owned value: `take` and `!` |
| `try?` needs a `Discardable` error; so does a `catch` without a pattern | yes | follows | X7, X9. The interpreter does not notice for `try?` |
| None held by an unfinished expression at a `try` | yes | follows | X5 |
| Arrays and `sink` loops | yes | yes | A table of slots all known `nil` may also be dropped |
| Structs: by destructuring | yes | yes | |
| `take`, `put` that traps | yes | yes | |
| `replace` | – | follows | |
| Generics | – | – | |
| Only a `linear` closure captures one by move | yes | yes | C6 |
| No `deinit` on a linear type; order of destruction | – | – | |
| `defer` | – | follows | Its block is written out after the drops of what is declared below it. Examples in step 12, M19 |

## 5. §5.7, initialization

| Rule | `core.py` | Lean | Note |
|---|---|---|---|
| Used only if set on every path | yes | yes | |
| Moving empties the place | yes | yes | |
| `let` and `sink` are never assigned | yes | yes | M2. There is no `let`. In Lean the theorem does not need it |
| Assigning a moved `var` sets it again | yes | yes | |
| A loop leaves what it found | yes | yes | M7 |
| Assigning over a live value destroys it | yes | yes | Without a `deinit` |
| Scope exit destroys what is left | yes | yes | Without a `deinit` or hidden flag |
| A field moved out by itself | yes | – | Lean moves whole variables, and takes pairs apart |
| Not out of a borrow, a capture or a view | yes | yes | |
| Not out of a `static`, an element or a type with `deinit` | – | – | |
| Ending a value without its `deinit` | – | – | |
| `inout` parameters are whole at every exit | yes | follows | Nothing is moved out through a view. Error paths included |
| Known `nil`: when it starts | yes | yes | Set to `nil`, after `take`, in `if x == nil`, after `if x != nil { return }` |
| Known `nil`: on every path | yes | yes | |
| Known `nil`: goes along with a move | yes | yes | M14 |
| Known `nil`: when it ends | yes | yes | Aliases need no rule since H1 was closed |
| Known `nil`: array elements | yes | yes | |
| Known `nil`: behind a `MutSpan` | yes | yes | M11. Other indexes: `core.py` only |
| Known `nil`: in a closure | yes | stricter | M3 |

## 6. §7.4, `nonescaping` closures

| Rule | `core.py` | Lean | Note |
|---|---|---|---|
| Only a literal passed directly is one | yes | – | Lean has the captures written out, and may keep them in a local |
| Captures by borrow, `read` or `inout` by use | yes | – | Lean does not find the captures; it checks those given |
| The borrows last as long as the call | yes | yes | C1, C2. Longer if the value is kept: M9 |
| Nothing is moved out of a capture unless `linear` | yes | follows | |
| May capture and receive views | yes | yes | |
| Using one is an `inout` access | yes | follows | C3, C4 |
| Not through a `read` place, if in a field | yes | follows | H6 |
| Cannot be copied | yes | follows | H5 |
| `@shareable`: `read` access, may be copied, changes nothing | yes | follows | C5 |
| Capability rows | – | – | |
| `linear`: called exactly once | yes | yes | C8, C9 |
| `linear`: moves in what it moves out, borrows the rest | yes | yes | C14 |
| `linear`: moved captures consumed on every path | yes | yes | C7 |
| `linear`: not called through `read` or `inout` | follows | follows | In `core.py`, an emptied `inout` slot cannot be filled again |
| An ordinary one for a `linear` parameter | – | follows | M6 |
| A named function as a value | – | – | |
| Brands | – | – | |
| Two or three words, `@stack` | – | – | Not a safety rule here |

## 7. Why some rules are in neither model

| Rule | Reason |
|---|---|
| Generics, protocols, abstract types | A body is checked against its bounds. Where a type is not known, the text takes it to have more sources and more duties than the type that is filled in. For a store through a parameter (§5.4, H8) it does not say what an unknown type holds; by reading, either answer is safe |
| `dyn P` | It is a view of the value behind it, and is copied like a `Span`. A type that may hold one counts as a view of something `nonescaping` in M8's rule, and `through` refuses it |
| `@repr(union)` | All fields are one place, their types are `Trivial`, and no view of one can be made |
| Static data, pointers, `fn`, `StrConst` | They hold no view, or one of storage that never ends |
| `deinit`, order of destruction, hidden flags | A type with a `deinit` holds no view, so a `deinit` can use nothing that a view rule protects. It runs at an assignment too. **Not tested** |
| `defer` | Its block, written at each exit after the later locals are gone (M19). A few examples in Lean; no search |
| `_`, `default`, `..`, visibility | What may be written, not what is safe once written. For a linear value the text refuses them |
| Capabilities in the row | Sources like any other argument, by §5.4. The models have no rows |
| Brands, locks, `@stack` | Other sections' rules |
| Moving out one field, in Lean | `core.py` has it. In Lean the struct is taken apart |
| A named `MutSpan` that shrinks in a loop | The text and `core.py` refuse it, as the new span would view the old. Only `chunks` does this |

These are arguments, and nobody has proved them. `deinit` is the one that could most easily hide a mistake.

## 8. What to check first

1. **The corrections of M1, M3, M7 to M9, M11 and M13 to M20**, in §5.3, §5.4, §5.5, §5.7, §7.4 and §7.5. A second AI model (Fable) read them on 2026-12-27, and several were changed after that. No person has read them.
2. **What "stuck" means.** The theorem is only as good as the machine. `Vestra/Stores.lean` (`touch`, `walk`, `step`) and
   `Run` in `core.py` say which programs go wrong.
3. **Arrays.** Every real buffer is one. `core.py` has them (docs/05 §18). Lean has arrays, spans, `split` and `next`, for each length
   by itself, but no span whose length changes in a loop.
4. **Raw code.** Lean has one raw statement and `core.py` a few built-ins. What §12.1 asks of authors is tested nowhere.
5. **The "follows" rows**, where a missing rule is easiest to overlook.
