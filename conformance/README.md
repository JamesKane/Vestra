# Vestra 2 conformance cases

The 18 hazards (E01–E18), 11 valid-code controls (W1–W11) and 11 bypasses
(A1–A11), written in Vestra 2 against [SPEC.md](../SPEC.md).

**Nothing here has been compiled.** No Vestra 2 compiler or parser exists. The
verdicts are readings of the specification: the author's, then one blind review
of an earlier state: before A6 was rewritten, A12–A14 were added, the four
fixes below were applied to `SPEC.md`, and the model switched to `unique struct`.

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
| E01–E18 | 17 bad variants are rejected by a stated rule. E14 is blocked. E13 shows only that two token types differ. Several intents can still be defeated by the model flaws below |
| W1–W11 | 8 are legal under the text. W1, W2 and W4 rest on unstated rules |
| A1–A11 | Each program as written is rejected on this reading (A6 unreviewed; A8 assumes a manifest). A model flaw, `discover`, still gets round the purpose of A7, A10 and A11 |
| A12, A13 | Written to show two holes, both now closed: the text rejects both |
| A14 | Shows the hole still open: the text appears to accept the mistake |
| X2 | The control is rejected: a type holding a `RawCell` cannot even be moved to another core. Rust accepts this because moving and sharing are separate properties there |

## Holes in the specification

### Closed on 2026-12-04

| # | Hole | Fix applied to `SPEC.md` | Fix reviewed independently? |
|---|---|---|---|
| 1 | `as` forged private types through an array or wrapper (A12) | §4.2: visibility at every depth; no type parameters or brands | No |
| 2 | A loan could be dropped inside a tuple (A13) | §5.4, §5.5: tuples are transitively `linear` and `nonescaping` | No |
| 3 | `derive` on a foreign type was unconstrained | §10: every field visible and conforming; no `Clone` for `unique` or `linear` | No |
| 4 | A token struct copied silently unless it had an empty `deinit` | §5.2: `unique struct` | No |

### Still open: soundness

**`RawCell[T]` and `dyn P` can hide a linear or non-escaping value.** Neither is
in the §5.4 or §5.5 lists, so `_ = RawCell(loan)` appears to drop a loan (A14).
*Proposed fix:* a `RawCell[T]` is `linear` or `nonescaping` when `T` is, and
only a `Discardable`, escapable value may be erased into `dyn P`.

### Rules the controls need

5. Assigning to a moved `var` or field (W1, W2). Also, §7.4 borrows a captured place `inout` when the body assigns to it or passes `&`, and says nothing of calling an `inout` method on it (A6, W9-style loops).
6. The state of a partly moved struct (most cases move fields out of `Grants`).
7. Proof of emptiness through branches; the failing path of `if let p = sink x`;
   wrapping `T` into `T?` (W4, X3).
8. `[N]T?` is ambiguous (W4).
9. §4.2's equal-alignment rule rejects `[8]UInt8 as Record` (W10). A by-value
   reinterpretation needs equal size only.

### Missing definitions

10. `Type.kind` cases, walking `.fields`, and whether private fields are listed (E14). Whatever is defined, access through `Type.fields` needs the visibility rule `derive` now has, or a reflective generic could rebuild a private type.
11. `import` and name qualification; the package manifest (A8).
12. `assert`, and that a failed one is a compile error (E11, E15).
13. Dereferencing a pointer, other than the volatile intrinsics.
14. Type mismatch and unknown member as errors; const-generic identity; a named
    function used as a function value; whether an unknown attribute is an error (A5); whether `with Cap = value` borrows or moves the value (X1).
15. Whether a function may end in a `with` block that returns (the model's `rd`).

### Defects in the text

16. §14 has no `const-expr` production, and cannot derive `()`, which §12.5 uses.
    `asm` operands named `in:` or `inout:` collide with keywords.
17. §3's newline rule 1 is garbled.
18. §11 says "integer lanes never trap" and then lists a trap.
19. §8.4 bans "any linkage attribute"; §12.3 exempts `@inline`.
20. §7.1's `copyBytes` example writes through a `read` `MutSpan`.
21. §5.5's "exactly three ways" to consume omits the `sink` loop and scrutinee forms.

## Flaws in the model, inherited from the donors

`discover` accepts any address and `Nvme.ring` writes there; `reissue` mints a
`GpuOff` for anyone; `BufferClean.fill` lets a cleaned buffer be dirtied. These
are errors in the trusted code that no language rule catches.
