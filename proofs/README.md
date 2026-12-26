# Proofs of the core calculus

Lean 4 proofs of the rules in [docs/05-core-calculus.md](../docs/05-core-calculus.md).
They use only what comes with Lean (4.37.1, pinned in `lean-toolchain`).

```sh
lake build                       # checks the proofs, and prints the axioms they rest on
python3 compare.py 100000        # compares the Lean checkers with
python3 compare_calls.py 30000   # experiments/calculus/core.py
```

## Step 1, straight-line code: proved

`Vestra/Straight.lean`, theorem `sound`: **an accepted program runs to its end without
getting stuck, and leaves no linear value.** Getting stuck means using a view whose borrow
has ended, writing through a `Span`, using something moved or never set, or losing a
linear value.

Covered: integers, linear values, `Span` and `MutSpan` of any variable (itself a view or
not), borrowing again through a view, reading and changing in place, move, copy, drop.

Calls are step 2. Nothing yet covers branches, loops, structs and fields, optionals and
known `nil`, assignment through a view, or closures.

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

## Do these prove the rules we test?

`compare_calls.py` compares, for each function of a random program, the statement at which
each checker first refuses it. They agree on 89,875 functions in 30,000 programs, 39,876 of
them refused. One difference was found and `core.py` was corrected: after a `@disjoint`
call it held a writable source as writable, where §5.4 says `read`. The proof covers §5.4.

`compare.py` does the same for step 1. It gives random programs to the Lean checker and to the Python one, and compares
the statement at which each first refuses. They agree on 100,000 programs, 40,085 of them
refused. The first version differed on 9 in 40,000: it made a view borrowed through a
`Span` depend on the `Span` itself, which the calculus does not. The rule and the proof
were corrected. `drop` has no counterpart in Python and is not compared, and only the
checkers are compared, not the two machines.

## What it does not show

- That the model says what SPEC.md says. A person has to judge that.
- That real `RawMemory` code keeps its promises. Step 2 says what two kinds of it owe
  (`Fn.core`), and that this is enough.
