# Proofs of the core calculus

Lean 4 proofs of the rules in [docs/05-core-calculus.md](../docs/05-core-calculus.md).
They use only what comes with Lean (4.37.1, pinned in `lean-toolchain`).

```sh
lake build                       # checks the proofs, and prints the axioms they rest on
python3 compare.py 100000        # compares the Lean checkers with
python3 compare_calls.py 30000   # experiments/calculus/core.py
python3 compare_stores.py 60000
python3 compare_joined.py 30000
python3 compare_joined.py --moves 20000
python3 compare_closures.py 20000
python3 compare_errors.py 15000
python3 compare_arrays.py 15000
python3 compare_ended.py 10000
```

## Step 1, straight-line code: proved

`Vestra/Straight.lean`, theorem `sound`: **an accepted program runs to its end without
getting stuck, and leaves no linear value.** Getting stuck means using a view whose borrow
has ended, writing through a `Span`, using something moved or never set, or losing a
linear value.

Covered: integers, linear values, `Span` and `MutSpan` of any variable (itself a view or
not), borrowing again through a view, reading and changing in place, move, copy, drop.

Calls are step 2, structs, optionals and stores step 3, branches and loops step 5, early exits step 6,
closures step 7, errors step 8.

The invariant has two parts:

1. An unspoiled view has a live borrow of storage that its bound names, at least as
   strongly as the view can use it.
2. If two unspoiled views exclude each other, one was made from the other, and its bound
   holds the other's place.

## Step 2, calls and signatures: proved

`Vestra/Calls.lean` (rules and machine), `Vestra/CallsProof.lean` (theorem `sound`),
`Vestra/CallsExamples.lean`. **If every function is accepted by itself, a function that
takes no arguments never gets stuck, however deep its calls go.** A caller uses only the
callee's signature. Functions may call each other and themselves.

Covered: all of step 1, `sink` parameters, `read` and `inout` parameters, `@bounded(by:)`,
`@disjoint`, and two kinds of trusted raw function: one mints a view of what a parameter
views, the other hands out storage that nothing else reaches.

The invariant gains two parts:

1. A view reaches a variable of its own frame, or what a parameter named in its bound came
   with, or storage made since the call.
2. A call ends no borrow of its caller, except those that its arguments exclude.

What the proof showed about the signature rule of §5.4:

- **The sources of a `@disjoint` function must not be able to write.** The proof needs
  this. Without it, `loose` in the examples gets stuck.
- **"A result that can write needs a source that can write, or `@disjoint`" is not needed
  once raw code keeps its obligations.** `core_sound` is proved without it. Its use is to
  catch raw code that does not keep them: `whole`, the cause of H1, is refused from its
  signature. It cannot catch a false `@disjoint`; `lie` in the examples passes it and
  gets stuck.

Simplified: a `read` or `inout` parameter is a view that the caller makes just before the
call, and it may not itself lend a view. `through:` is left out, and so is an arena's
`reset`. That nothing touches a parameter's storage behind its back during a call, which
`core.py` tests, is not stated.

## Step 3, stores through views, structs and optionals: proved

`Vestra/Stores.lean` (rules and machine), `Vestra/StoresProof.lean` to
`Vestra/StoresSound.lean` (theorems `sound` and `nothing_left`),
`Vestra/StoresExamples.lean`. **An accepted program never gets stuck**, and a variable that
the checker lets go of holds nothing linear. `!` on `nil` and `put` into a full slot are
defined stops, not getting stuck.

Covered: pairs (a struct with more fields is a pair of pairs), optionals, known `nil`,
places such as `v.a[0].b`, views inside values and behind views, borrow, copy, `take`,
`put`, assignment to a variable or to any place, building and taking apart.

This is one function without calls. Step 4 adds them.

The invariant is about ways and not variables: where each path from a variable leads. Its
main parts:

1. Two ways that reach overlapping storage, one of them to write, belong either to
   variables of which one was made from the other, or to one variable where one way leads
   on from the other.
2. No way comes back to storage it has passed. This is what "no place may hold a view of
   itself" is for.
3. If a view was made from a place at or above its own, that place's way passes the view's
   storage, and may write there if the view may. So a store through the view gives the new
   value only to variables that the checker marks (§5.4).
4. No view that may write covers a place known to be `nil`.

The rules needed no correction. The invariant was tested first, after each statement of
random programs (200,000 statements for the final form), and it failed for each of three
rules broken on purpose.

Simplified: only a whole variable is moved out, or a pair taken apart; a field is not
moved out by itself. `@shareable` types are left out.

## Step 4, steps 2 and 3 joined: proved

`Vestra/Joined.lean` (rules and machine), `Vestra/JoinedSim.lean`, `Vestra/JoinedLeave.lean`
and `Vestra/JoinedProof.lean` (theorem `sound`), `Vestra/JoinedExamples.lean`. **If every
function is accepted by itself, a function that takes no arguments never gets stuck**, with
everything step 3 covers in every function, and calls between them as in step 2.

Step 3 is used as it stands. Its variables now carry the number of their frame, so one
environment describes all frames at once. The proof shows that what a function's checker
accepts, seeing only signatures, the checker of step 3 accepts there. Three more facts are needed:

1. A bound that a function's checker holds allows for every source that is really there, once
   "whatever parameter `i` came with" is replaced by what the caller passed.
2. A call changes nothing that the caller knows of its own variables.
3. A result borrowed through a parameter may forget that parameter when the frame ends.

What it showed about the rules. **Two were wrong**, and both are in
docs/05-core-calculus.md:

- **H8** (§10 there): a callee could store one part of an argument behind another part.
  Corrected in §5.4.
- **H9** (§11 there): a `@disjoint` result held everything `read`, even what it reaches
  through a `MutSpan`. Corrected in §5.4 as well.

Stricter than SPEC.md:

- A callee stores nothing that has a source where the caller sees it (`keeps`). §5.4 lets a
  parameter that holds one view rearrange what is behind it, as in sorting a
  `MutSpan[Str]`, or a cursor passed `inout` that advances itself. Step 10 adds most of that.
- Borrowing through a `Span` that a `read` or `inout` parameter holds also names the parameter.

As in step 2, a `read` or `inout` parameter is a view made just before the call, and
`through:` and an arena's `reset` are left out. Raw code is one statement, which hands out new
storage. Running out of call depth counts as a defined stop.

## Step 5, branches and loops: proved

In the same files, with `Vestra/JoinedFlow.lean`. The theorem `sound` now also covers `if` and
`while` with a condition of which the checker knows nothing, and `if x.p == nil`, nested in any
way. The machine takes its choices from a list, and the theorem holds **for every list**.

Where two ways meet, a bound holds the sources of both, a view is spent if it is on either, and a
place is known to be nil if it is on both. A loop is checked again with what its last round
left, until nothing changes.

The proof is short, for the environment that describes a run is that of the way taken. Meeting
the other way only makes the function's checker forget something, and what it still says stays
right (`Sim.forget`). One new fact was needed of step 3: what is found to be nil may be noted as
nil, since looking at it ends every view that could write there (`inv_nil`). No rule of SPEC.md
turned out to be wrong.

Different from SPEC.md:

- Drops are written out. Both ways must end with the same variables, and what one way has used
  up, the other drops at its end. SPEC.md drops such a variable at the end of its scope.
- A loop must settle within 20 rounds of checking, or it is refused. `core.py` does the same.
- A loop that goes on longer than the machine's limit counts as a defined stop, as with calls.

## Step 6, early exits: proved

In the same files again. There is one new pair of statements: a scope, and `exit k`, which leaves
the `k`-th scope around it. `continue` leaves a scope around the body of a loop, `break` one
around the loop, and `return` one around the body of the function, after it has put the result in
its variable (`while_` in `Vestra/Joined.lean`, and the examples).

The checker gives what is known at **each way out** of a statement, and joins them where they
meet. So the rule that `x` is known to be nil after `if x != nil { return }` needs nothing of its own: only
the other way goes on. The proof says that a statement ends in one of the ways its checker
foresaw, with what it knew there (`Posts`). Steps 1 to 5 needed no change, and no rule
of SPEC.md turned out to be wrong.

Code that cannot be reached is not looked at; `core.py` refuses it, and SPEC.md does not say.
Drops are written out before each exit. `defer` is not in the language here; §5.5 defines it as writing its
block at each exit, which the proof covers. Labels are not compared with `core.py`, which has none.

## Step 7, closures: proved

In the same files. A closure is written out as SPEC.md §7.4 lays it out in memory. What it captures is an
ordinary struct in the frame of the function that writes it, next to the code: views of what it uses, and,
for a `linear` one, the values it moves in. The function value is a `MutSpan` of that struct,
a `Span` if it is `@shareable`, and the struct itself if it is `linear`. The body is a function, checked by
itself, whose first parameter is the captures. Two statements are new: `hide` turns the struct (or view) into a
value of type "some closure of signature `k`", and `callv` calls one.

So the closure rules are not assumed; they follow from the rules for views and calls:

- **H5**, no copy of an ordinary function value: a `MutSpan` is not copied.
- **H6**, no call through a `read` place: a `MutSpan` is not used to write through a `Span`.
- **H7**, nothing is known to be `nil` in a capture: a function knows nothing of its parameters.

The proof gained one idea. A checker sees only "some closure", and the run has the real struct, so the two no
longer agree on types. `Conc` relates them. What hiding may lose is only on the safe side: a hidden type
counts as holding views, and as linear if it is `linear`. Reading the code out of the captures then always
gives a function that fits the signature (`code_ok`). No rule of SPEC.md turned out to be wrong.

Covered: closures with parameters and results, called any number of times, passed down, kept in structs,
captured by other closures, `@shareable` and `linear` ones.

Stricter than SPEC.md:

- A closure's body stores nothing that has a source into a capture, by the first of the limits in step 4.
- Nothing is assigned to a place whose type holds a closure, nor `put` there, and there is no `nil` of such a type.

Left out: escaping closures, and closures as generic bounds. That the captures are found correctly from the
body is the compiler's work, and is not proved: here they are written out.

## Step 8, `throws`, `try` and `catch`: proved

SPEC.md §9 calls `throws(E)` sugar for returning a `Result[T, E]`, and the proof takes it at its word. A
`Result` is written as a struct of two optionals, one of them `nil` (`ok_`, `err_`), and a set of errors in the same
way. A `match` on it tests which part is there (`match_`). `try` is such a `match`, whose error path drops
what is held and leaves by an early exit, to the end of the function or of the `do` (`try_`, `do_`). All of these are
definitions in `Vestra/Joined.lean`, so the theorem covers them. The only new statement is `panic`, which
`try!` needs, and which `match_` uses for the two cases that cannot be, neither part there and both.

So these rules of §5.5 are not assumed, but follow: a linear value must be consumed on the error path of each
`try`; none may be held by an unfinished expression; a linear error must be bound. That a thrown view keeps its
sources follows from the signature rule. No rule of SPEC.md turned out to be wrong.

- That `match_` never reaches its `panic` is tested, not proved. The theorem allows a program to stop there.
- Lean accepts a little more than SPEC.md: where a `Result` is built in place, it knows which part is `nil`.
- An error or result does not hold a closure, by the last of the limits in step 7.
- Error sets were compared with at most two members. `mapError`, `defer`, error-set parameters and patterns inside
  an error are left out.

## Step 9, rearranging the views behind a view: proved for one function without calls

`Vestra/StoresFine.lean` (theorem `Fine.soundF`). Step 3 takes `let t = copy p[0]` to be made from all that
`p` holds, and so also from the slot that `p` views. Then `p[0] = t` is refused, as a slot may not hold a view of itself. The
finer rule (`checkF`) says that `t` holds what the slots are known to hold, of those that `p` may lead to and
that could hold a value of that type. It is used where the way to the slot is through `MutSpan`s alone. **A
program that the finer checker accepts never gets stuck.** So two slots behind one `MutSpan` may be swapped, as in a sort,
and a cursor may be moved on, and afterwards nothing new is known to be in the slots. The machine, the invariant
and the proofs of steps 3 to 8 are unchanged.

- It is about straight-line code. Step 10 carries it to functions that are given `p` as a parameter.
- `take` has the rule of step 3. A finer one like that for `copy` is tested, weakly, and not proved: what is taken
  may be able to write, and the invariant does not say that two variables cannot each be made from the other.
- On 20,000 random programs of this shape the finer rule accepts 1,778 that the rule of step 3 refuses, and refuses
  2,630 that run without getting stuck. On those and 20,000 general ones it refuses none that the rule of step 3 accepts.

## Step 10, the same behind a parameter: proved

`Vestra/Joined.lean` again, with `Vestra/StoresKept.lean` (theorem `sound`, as before). A parameter may be marked
`moves`. The function may then copy a view out of the slots behind it, and store there what it found in them.
So it can swap two slots, move a cursor on, or lend the slots to another such function. **If every function is accepted,
`main` never gets stuck**, together with all of steps 2 to 8.

Inside the function such a parameter has two sources, not one: its slots, and what they hold. A copy out
of the slots is made from the second alone. At the call (`mix`), every variable that the argument may lead
to is taken to hold what all of those slots hold. The machine is unchanged; how a function's account relates to the
run is new. No hole was found.

What is stricter than SPEC.md:

- The slots are those directly behind the parameter. In an `inout MutSpan[Span[Int]]` they are one `MutSpan` further, and
  are not covered.
- What the slots hold may be copied and holds no `MutSpan` and no function value, at any depth.
- Where an argument may lead to one of several variables, each is taken to hold afterwards what any of them held. SPEC.md
  does not do this, and `Vestra/JoinedExamples.lean` has a correct program that is refused for it.
- One call is not given both slots of its own caller's variables and slots of its caller's parameter.
- A slot is not passed if it holds a view of a variable that the arguments also lead to and that holds views itself.
- The parameters of closures cannot be marked. `take` has the rule of step 3.

The conditions at the call are what the proof uses. We broke each of the five in turn, and found no program that was then
accepted and got stuck: the older rules refused the bad ones already. So they may be stricter than needed. The
condition inside the function, that what one parameter's slots hold is not stored behind another (H8), is needed.

## Step 11, arrays and spans of them: proved

`Vestra/Arrays.lean`. `[n]T` is written out as a struct of its first element and the rest, so an element at a constant
index is a place like any other. `a[i]` is a choice between the elements: the statement runs at one of them, and is checked as an `if`
with a branch for each. `Joined.sound` then holds of arrays together with all of steps 2 to 10. It needed one new statement, `forget`,
which does nothing when it runs and gives up what is known to be `nil`. Without it `a[i] = nil` would pass where every element
is known to be `nil`, which is harmless, but not what §5.7 says.

Proved of the rules themselves:

- `elem_apart`: elements at different constants do not overlap, nor does anything in them (§5.3 rule 4).
- `oneOf_each`: a statement at a run-time index is accepted only if it is at each element, and what is known after it allows for each.

- `split_apart`: no element of one piece of a span overlaps one of the other (§5.3 rule 5).

**A span** of `n` elements is a struct of `n` views, one of each, so the machine is unchanged. `split` borrows each of them again and makes
two structs of them. Of a temporary span it moves them out, and so the pieces hold the array alone; `next` moves them out of the sequence. The text
takes all elements reached through a span to overlap, where Lean would let `&s[0]` and `&s[1]` live side by side. A second
statement, `claim`, is checked as an access and does nothing when it runs, so that one element is taken for all (`claim_spoils`).

The price is that a program is written out once for each length that its spans may have, and a function that takes a span once for each
length of it. That this writing out is right is tested, not proved. An index is chosen anew at each use. Not here: a span that has another
length in each round of a loop, which SPEC.md allows only for `chunks`.

## Step 12, storage that ends: proved

`Vestra/StoresLapse.lean`, `Vestra/Ended.lean`. **A temporary `MutSpan`** that was lent to a call may end while the result lives, if the result type can
hold no view of something `nonescaping` (`lapse_ok`; §5.4, M8). An example shows that this condition is needed. Lean also refuses a result that may hold a function value.

**The captures of a closure** are a struct in the frame that wrote it. That a function cannot return such a closure (M18) follows from the older rules, and an example shows it.

**Raw storage** still never ends in the machine. An allocation is now written out as a pair, a `Span` of its arena and the view, and to use it is to read the
arena first. A conflicting access to the arena removes the tag of that `Span` (`touch_ends`), and the next use is then stuck. So `sound` covers any program written this way: none that is accepted uses an allocation that is gone.
That the usual mistakes are refused is shown by examples only: a use after a `reset`, an allocation returned from a function that owns the arena, and one stored where a caller sees it. Reading through a `MutSpan` while such a result lives is accepted here and refused by SPEC.md, which is right to (M21): an example shows what happens if the result lies in the storage under it. Nothing forces a program to use the pair, and a bare raw view is still taken to live for ever. That real raw code behaves like the pair is its author's promise.

**`defer`** is its block, written after the drops of what is declared below it. With that order the older rules refuse a view of a later local that is used in the block (M19), and a returned view
that the block would disturb. With the block first, the same program would be fine, so SPEC.md has to state the order. These are examples; no program with a `defer` was compared.

## Step 13, views of what is in an optional: proved

`Vestra/Payload.lean`, and `bind` in `Vestra/Stores.lean`. `if let`, `if inout` and `match inout` over a place borrow the payload (§5.6). To the checker that is
a borrow of the whole optional place, so whatever could remove the payload conflicts with it. `core.py` cannot form such a view, so this step rests on the proof
and the examples, without a comparison. An enum is written as a struct of optionals, so Lean lets the other case be set while a payload is viewed. A real enum has no place for it, and
assigns the whole.

## Step 14, `through`, and what is written out in terms of the rest: proved

`Vestra/Through.lean`. A result listed by `@bounded(through: p)` is made from what `p`'s slots held, and the caller may change or drop those slots while it lives.
This is for an `inout` parameter that `moves` (step 10), so what the slots hold can be copied and has no `MutSpan`, as §5.4 asks. A function that returns a view of
the slots themselves is refused, and its caller would get stuck.

No proof was needed for these, only examples: `for`, `for inout` and `for ... in sink` over an array; `replace`, which is a `take` and a `put`; and an ordinary
closure for a `linear` parameter, which a `linear` closure owns and calls once (M6). That is one example, and the value stays in the block that converts it.

## Do these prove the rules we test?

`compare_ended.py` compares temporaries and allocations with `core.py`. On 10,000 programs, 7,776 accepted and 2,224 refused, of which 1,685 get stuck, there was no
difference. Each of three rules broken on purpose shows: the correction of M8 (35 of 800 programs), a `@disjoint` function that lists nothing (691) and a
temporary that always counts as a source (44).

`compare_arrays.py` compares the statement at which each checker first refuses a program with arrays, spans, `split`, `chunks` and `next`. The
two work differently: `core.py` by which paths overlap, Lean by a branch for each element and a version for each length. On 20,000 programs,
6,685 accepted (2,110 with a run-time index, 2,921 with spans, 773 that part them) and 13,238 refused, of which 9,887 get stuck, there was no difference, and no accepted program got
stuck. The other 77 are set aside by a rule in the script (`outside`): `core.py` refuses a statement where, for every length, Lean's version of the program has stopped, has an
index that is out of range in it, or uses a span of no elements there. The last is a real difference. A span of no elements is a struct of no views in Lean, so it cannot have ended, while `core.py` and SPEC.md refuse it.
With a rule broken on purpose, 1,500 programs show 67 differences (no `claim`), 21 (in `core.py`, pieces do not hold the span), 1 (a chunk
does not hold what its sequence does) and 34 (`a[i]` overlaps only itself). Without `forget` they show none; that it is needed is shown only by an example in `Vestra/Arrays.lean`. An earlier run differed on 5 in 10,000: a variable that was moved out is assigned again on
one way through an `if` only, which Lean wants dropped by hand (step 5). Such programs are no longer generated. All arrays are in `main`; that a span is given to a function is in
the examples only.

`compare_joined.py --moves` lets functions rearrange, and declare `through`. Of 10,000 programs, 20,060 functions were accepted; 8,448 of them rearrange, 2,997 have `through`, and 400 call one that has. No accepted program got stuck. Lean refused 1,242 functions that `core.py` accepts, all for the reasons listed in step 10. `core.py` refused one that Lean accepts: the slot lent for `through` was itself reached through a `MutSpan`, and `core.py` keeps the way to that slot busy too, which is stricter than it has to be. With either half of the rule for `through` broken in Lean, the proof fails.

It sets `core.py` to the full rule of SPEC.md. Lean is stricter,
so the two do not agree everywhere, and what counts is the other direction. Before `through` was added, on 20,000
programs, 60,009 functions, Lean refused 2,662 that `core.py` accepts, and accepted none that `core.py` refuses. It accepted
12,134 functions that may rearrange and 2,076 that call one. None of the 4,827 programs accepted as a whole got stuck.

That last number is weak evidence. With the rule on what may be stored broken on purpose in Lean, in two ways, 10,000 programs
showed 3 and 44 functions that only `core.py` refuses, and no program that got stuck. So the search notices a loose
rule by the verdicts, and hardly by running. A first version noticed even less, as it took back nearly every
statement that `core.py` refuses. That such a program does get stuck is shown by `across` in `Vestra/JoinedExamples.lean`.

`compare_errors.py` compares written-out errors with `core.py`, which has `Result`, `try`, `throw`, `do`/`catch` and
`match` as rules of their own. On 15,000 programs, 45,060 functions, 13,540 of them refused and 12,186 accepted that
throw, `try` or `match`, there was no difference in the verdict. None of the 5,380 programs accepted as a whole got stuck,
also not with the `panic` of `match_` replaced by something that gets stuck. Three error rules broken on purpose in
`core.py` each show up in 1,500 programs. Its Results come from calls, never built in place, and no error comes from a
closure. Where one way moves an optional linear value that the other knows to be `nil`, `core.py` refuses and
Lean need not; such programs are written so that both refuse.

On 2026-12-29, with a `throw` in a `do` going to its `catch`, 15,000 programs (45,117 functions) gave 60
differences. No accepted program got stuck. The difference is not new with that rule: before it, the same generator
gave 13 in 4,000 programs, and after it 14. The smallest ones looked at are of the kind described below, where an
error that is never used views something that has ended.

`compare_closures.py` writes each closure in both forms: a literal for `core.py`, and its struct and
function for Lean. `core.py` must accept a function exactly when Lean accepts it and the bodies of its
closures. Only that verdict is compared. On 20,000 programs, 39,935 functions, 14,740 of them refused and
13,141 accepted with closures, there was no difference, and none of the 8,551 programs accepted as a whole got
stuck on the Lean machine. Each of five closure rules broken on purpose in `core.py` (exclusive calls, known
`nil`, `@shareable` may not write, a closure holds what it captures, `linear` is called once) shows up in 1,500
programs. Its closures have no parameters or results, are not kept in structs, and store no views; H5 and
H6 are therefore checked only by the examples in `Vestra/JoinedExamples.lean`.

`compare_joined.py` compares, for each function of a random program, the statement at which
each checker first refuses it, and runs the accepted programs on the Lean machine, four times each
with other choices. On 40,000 programs, 120,106 functions, 16,311 of them refused, 36,224
accepted with branches or loops and 13,111 with early exits, there was one difference, and none of
the 26,184 programs accepted as a whole got stuck. In the one, a function claims to make a
`MutSpan[MutSpan[Int]]` from an `inout Int`, and its caller stores a view through that. Lean refuses, as it
takes the parameter for a view. `core.py` knows that an `Int` holds no views, as §5.4 says. For a function
with an early `return` only the verdict is compared, not the statement. It sets `core.py` to the first of the stricter
rules above, and does not generate programs for the second. It found three faults in `core.py`, all too strict: a linear value
could not be returned, a struct built from a part known to be `nil` forgot it, and some correct
loops were refused, because the list of which view is older kept views that were gone.

Two rules of the text were added to the joined checker on 2026-12-26 (M2 and M5 of [docs/06](../docs/06-model-coverage.md)): a `sink`
parameter is never assigned, and what `@disjoint` may be written on. The proof did not change, and `sound` needs neither;
with the rule for results that can write, they are `Fn.declared`. The generator now writes a wrong `@disjoint` now and then. On
6,000 new programs, 18,122 functions, the checkers differ on 0, and with the `@disjoint` rule taken out of Lean on 589. Without the
`sink` rule they differ on 32 of 9,045.

On 2026-12-26 `compare_errors.py` showed its first difference, in 600 programs from seed 3,000,000 (the one with seed 3,000,120). Lean refuses it because of how
it is written out: every path to a join must have the same variables, so a variable that one path moves is dropped early on the other, and that ends an
error which views it. `core.py` needs no such drop, and is right to accept.

`compare_stores.py` found no difference on 130,000 programs, about two thirds of them refused. It
also runs the accepted ones on the Lean machine, and none got stuck. An early run found two
faults: the Lean rules lacked assignment to a variable that was moved out (added), and
`core.py` forgot, when a value was moved, which parts of it were known to be `nil`. That
made `core.py` stricter than §5.7, never looser, and it was corrected.

`compare_calls.py` compares, for each function of a random program, the statement at which
each checker first refuses it. They agree on 89,875 functions in 30,000 programs, 39,876 of
them refused. One difference was found and `core.py` was corrected: after a `@disjoint`
call it held a writable source as writable, where §5.4 said `read`. That rule turned
out to be wrong for views of views (H9), which step 2 does not have. The step 2 proof and
comparison keep it; step 4 has the corrected one.

`compare.py` does the same for step 1. It gives random programs to the Lean checker and to the Python one, and compares
the statement at which each first refuses. They agree on 100,000 programs, 40,085 of them
refused. The first version differed on 9 in 40,000: it made a view borrowed through a
`Span` depend on the `Span` itself, which the calculus does not. The rule and the proof
were corrected. `drop` has no counterpart in Python and is not compared, and only the
checkers are compared, not the two machines.

## What it does not show

- `deinit`, generics, `dyn P`, enums as such, moving out one field by itself, and stores into slots more than one view behind a parameter (step 10).
- Escaping closures, and that a compiler finds the captures of a closure correctly.
- All the stores of views through a parameter that §5.4 allows (see step 10 for what is left out).
- That the model says what SPEC.md says. A person has to judge that.
- That real `RawMemory` code keeps its promises. Step 2 says what two kinds of it owe
  (`Fn.core`), and that this is enough.
