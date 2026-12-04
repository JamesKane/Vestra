# Vestra 2 conformance cases

The 18 hazards (E01–E18), 11 valid-code controls (W1–W11) and 11 bypasses
(A1–A11), written in Vestra 2 against [SPEC.md](../SPEC.md).

**Nothing here has been compiled.** No Vestra 2 compiler or parser exists. The
verdicts are readings of the specification: the author's and two blind reviews.
The second review read the state committed as `2d21097`. The rule changes made
in answer to it, the view-bound rules, the grammar fixes and A15–A19 have had no
independent check.

## Sources

| Part | Donor | Read at |
|---|---|---|
| E01–E18 | `VectraOS-C23/spikes/S-01/probes/typed`, and `Vectra-OS/experiments/enforce/rust` where the C++ shape means something else in Vestra (E02) or has no equivalent (E17) | C23 `dfa63c4`, Vectra-OS `0b58274` |
| W1–W11 | `spikes/S-01/probes/stress` | `dfa63c4` |
| A1–A11 | `spikes/S-01/probes/ways` | `dfa63c4` |

The S-01 record was taken at `680c265`; `git diff` shows no change to the probes
between that commit and `dfa63c4`.

## Layout and running

`model/` is the trusted side, `cases/`, `controls/` and `ways/` are the ports,
and `extra/` tests Vestra 2 mechanisms the donors do not. `expect.tsv` gives each
program's port status, predicted verdict, diagnostic tag and spec section.

    python3 run.py lint                 # the files themselves
    python3 run.py selftest             # the runner's judging
    VESTRAC=path python3 run.py check   # score a compiler

The compiler command line and the `[diagnostic]` tags are this suite's own
contract. The specification defines neither.

Port status: **as-written** (same program), **reshaped** (same mistake, different
code), **blocked** (rests on something the spec does not define),
**inexpressible** (no such construct; the nearest attempt is given), **added**,
**extra**.

## Result of the reading

| Set | Finding |
|---|---|
| E01–E18 | Each bad variant is rejected by a stated rule (E06 by rules added after the second review). E13 shows only that two token types differ. The model flaws defeat several intents |
| W1–W11 | All are legal (W9 on the author's reading of the new view rules) |
| A1–A11 | Each program as written is rejected (A8 assumes a manifest). The model flaw in `discover` gets round the purpose of A7, A10 and A11 |
| A12–A19 | Written to show holes, all now closed on the author's reading |
| X2 | The control is rejected: a type holding a `RawCell` cannot even be moved to another core. Rust accepts this because moving and sharing are separate properties there |

## Holes in the specification

### Closed on 2026-12-04

| Hole | Fix in `SPEC.md` | Independently reviewed? |
|---|---|---|
| `as` forged private types through an array or wrapper (A12) | §4.2 | Yes, at `2d21097` |
| A loan could be dropped inside a tuple or `RawCell` (A13, A14) | §5.8, §12.4 | Yes, at `2d21097` |
| `derive` on a foreign type was unconstrained | §10 | Yes, at `2d21097` |
| A token struct copied silently | §5.2 `unique struct` | Yes, at `2d21097` |
| No rules for moved variables, partial moves, known-`nil`, `[N]T?`, reflection, `assert`, `with` binding | §5.7, §8.2, §10, §14 | Yes, at `2d21097`; the defects found are the rows below |
| A closure could hand out its capture twice (A15); an `inout` parameter could be left moved | §5.7, §5.8, §7.4 | No |
| Known-`nil` survived a write through another path (A16) | §5.7 | No |
| A refutable `if let ... = sink` dropped a linear value (A17); so could a bare case pattern, a patternless `catch`, or a `try` mid-expression | §5.5, §5.6 | No |
| No sentence forbade consuming a source while its view lived (E06) | §5.4 | No |
| §8.2 claimed nothing reachable from an interrupt handler could require a capability | §8.2, claim narrowed | No |
| A view of a local could be returned, a wrapper could outlive its source, and a view could be planted through `inout` (A18, A19) | §5.4 rewritten around view bounds; §13 passes more `read` arguments by pointer | No |
| §14 lacked `const-expr`, `()`, `-> Self`, type arguments in expressions and member separators; the newline rule, `asm` operands and brand lists were broken or ambiguous | §3, §12.3, §14 | No |

### Costs of the view rules

They are conservative. A result is bounded by every struct or view argument,
whether or not it derives from it. A callee cannot store one argument's view into
another, so a generic container reached through `inout` can take values only if
its element is `Escapable`: a growable list of borrowed strings cannot be filled
by a method. A view returned by a call that takes a temporary struct argument,
as in `let v = find(in: t, key: Key(3))`, cannot be used after that statement.

### Missing definitions

1. `import` and name qualification; the package manifest (A8).
2. Dereferencing a pointer, other than the volatile intrinsics.
3. Type mismatch and unknown member as errors; const-generic identity; type and
   const argument inference; a named function used as a function value; whether
   an unknown attribute is an error (A5).
4. Whether a function may end in a `with` block that returns (the model's `rd`).
5. Which closure parameters are "escaping"; what `for x in e` without `sink`
   binds; whether postfix `!`, `??` and `?.` move or borrow a move-only value;
   who owns a payload when a guard fails on `match sink`; uses of a `const` of a
   `unique` type.

### Defects in the text

6. §11 says "integer lanes never trap" and then lists a trap.
7. §8.4 bans "any linkage attribute"; §12.3 exempts `@inline`.
8. §7.1's `copyBytes` example writes through a `read` `MutSpan`.
9. §5.4 says a `nonescaping` type may not be `linear`, but a tuple or struct
   holding one of each is both.
10. `RawCell.ptr()` and `addr` need no capability, so `Mmio` alone can write a
    cell, against §12.4 and §15.
11. §4.2's equal-alignment rule rejects `[8]UInt8 as Record` (W10).

## Flaws in the model

Inherited from the donors, and caught by no language rule: `discover` accepts any
address and `Nvme.ring` writes there; `reissue` mints a `GpuOff` for anyone;
`BufferClean.fill` lets a cleaned buffer be dirtied; `Dpu.power` can be called
again while a lease is live; a `Loan` is not tied to its `Lease`, which can end
with the loan outstanding; `Lock.release` works while a `LockGuard` is live, or
with nothing acquired.
