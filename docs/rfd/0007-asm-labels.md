# RFD 7: an `asm` block defines numeric labels only

State: **accepted** 2026-12-29, and built. Written 2026-12-29, against `vestrac` at
`c3a0cbd`.

## The problem

The template of an `asm` block is written out wherever its function is: once for
each place the function is inlined, once for each time a loop is unrolled, and
once for each type a generic function is used with. A named label in it is then
defined twice, and the assembler refuses:

```
error[build]: <inline asm>:2:1: symbol '.Ldone' is already defined
```

`check` passes and `build` fails, and only where the optimiser chose to copy.

## Evidence

- The second blind pilot (2026-12-29, BUG-4): a panic handler with a halt loop,
  inlined into every place that traps, gave the error more than 200 times. It
  put the loop in an `@inline(.never)` function.
- `PRIMER.md` §13 told authors to name their labels, because `1:` and `jmp 1b`
  are read as binary numbers in the Intel syntax of `x86_64`.
- Of the labels in `asm` blocks in this repository and the trees beside it, 15
  are numeric and 3 are named. All 3 named ones are in that pilot's kernel.

Since `c3a0cbd` a block with a named label is marked so that inlining and
unrolling do not copy it. A generic function still fails: each type has a copy of
its own.

## What LLVM and Rust do

LLVM has a suffix that differs in each copy, `${:uid}`, which GCC writes `%=`.
Vestra's templates have neither: `$` is taken as written.

Rust, over the same back end, asks for numeric labels, which may be defined any
number of times and are reached as `2b` (the last one before) and `2f` (the next
one after). It warns at named labels, and on `x86_64` at labels made of the
digits 0 and 1 only.

Numeric labels work in Vestra today. `2:` with `jmp 2b` builds in a release
`x86_64` image and each copy jumps to its own; `1:` with `b.gt 1b` runs on
`aarch64`. `jmp 1b` on `x86_64` is refused by the assembler.

## Proposal

Follow Rust, with errors rather than warnings.

- In the template of an `asm` block, a label that is defined is a number. Any
  other is a compile error that says to write `2:` and `2b` or `2f`.
- On `x86_64` a label made of 0s and 1s only is an error that says why.
- Named labels stay allowed in module-level `asm` and in the body of an `@naked`
  function, which are written out once and are how a symbol is defined in
  assembly. A `@naked` generic function is written out once for each type, and
  is held to the rule.
- A branch to another function is made through a symbol operand, as now.

`SPEC.md` §12.3 gains the three rules. `PRIMER.md` §13 is corrected.

## Cost

A scan of each template in the checker, on every target that takes the branch.
The marking that `c3a0cbd` added can then be removed, and with it its side effect:
such a function may be left a call although it says `@inline(.always)`.

## Against

- Numeric labels say less than names do, in a long template.
- The 3 named labels in the pilot's kernel have to be renumbered.
- The compiler must find label definitions in assembly text, which it otherwise
  does not read. A label made by an assembler macro or by a `const:` operand is
  not seen, and fails at `build` as now.

## Alternatives

- **Translate `%=`** to `${:uid}`. Names stay, and copies differ. It is one more
  thing to know, a forgotten `%=` still fails only at `build`, and the checker
  would have to insist on it anyway.
- **Keep the marking** of `c3a0cbd` and add an error for generic functions. It is
  less to change, and leaves a rule nobody can see deciding what is inlined.

## Decision

Accepted as written by the owner, 2026-12-29. It is in `SPEC.md`.
