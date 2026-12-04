# Vestra 2 conformance cases

The 18 hazards (E01–E18), 11 valid-code controls (W1–W11) and 11 bypasses
(A1–A11), written in Vestra 2 against [SPEC.md](../SPEC.md).

The predicted verdicts are readings of the specification: the author's and three
blind reviews. The second review read the state committed as `2d21097` and the
third `643a501`. The changes made in answer to the third, A20–A27, X4, and the
later rules (static initialization, raw pointers, volatile ordering and `asm`,
`@bounded`, `split`, `Mmio`, linear views, capabilities in statics) have had no
independent check. A partial compiler now exists; see below.

## Compiler runs

`vestrac 0.2.0-phase2` (parse and type check only) in `compiler/`, from a
snapshot taken 2026-12-04 15:14 while it was being developed. 60 programs:

| Programs | Result |
|---|---|
| 18: E01, E04, E05, E09, E10, E12, E13, E17, E18, A1, A3, A7–A12, X1 | Mistake rejected with the predicted diagnostic |
| 13: W1–W11, X3, X4 | Accepted, as predicted. This means little while move and borrow checks are missing |
| 26: the other E and A cases | Mistake accepted. The compiler reports no moves, linearity, exclusivity, views or compile-time assertions yet |
| E14 | Wrong reason. **Compiler deviation:** `addr` of a plain `static` demands `RawMemory` and gives `MutPtr`, against §12.3 |
| A26 | Control rejected: the compiler does not yet accept `linear nonescaping` (§14) |
| X2 | Control rejected, as predicted |

An earlier snapshot (14:47) rejected E15's control for lacking array-literal and
const-argument inference, which the specification still does not define. A22
expects the diagnostic `move-out-of-borrow`, which the compiler does not have.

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
| W1–W11 | All are legal |
| A1–A11 | Each program as written is rejected (A8 assumes a manifest). The model flaw in `discover` gets round the purpose of A7, A10 and A11 |
| A12–A19 | Written to show holes; closed, confirmed by the third review |
| A20–A23 | Written to show holes the third review found; closed on the author's reading |
| A24–A27, X4 | Written for the five decisions below; closed or legal on the author's reading |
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
| A closure could hand out its capture twice (A15); an `inout` parameter could be left moved | §5.7, §5.8, §7.4 | Yes, at `643a501` |
| Known-`nil` survived a write through another path (A16) | §5.7 | Yes, at `643a501` |
| A refutable `if let ... = sink` dropped a linear value (A17); so could a bare case pattern, a patternless `catch`, or a `try` mid-expression | §5.5, §5.6 | Yes, at `643a501` |
| No sentence forbade consuming a source while its view lived (E06) | §5.4 | Yes, at `643a501` |
| §8.2 claimed nothing reachable from an interrupt handler could require a capability | §8.2, claim narrowed | Yes, at `643a501` |
| A view of a local could be returned, a wrapper could outlive its source, and a view could be planted through `inout` (A18, A19) | §5.4 rewritten around view bounds; §13 passes more `read` arguments by pointer | Yes, at `643a501`; defects found are below |
| §14 lacked `const-expr`, `()`, `-> Self`, type arguments in expressions and member separators; the newline rule, `asm` operands and brand lists were broken or ambiguous | §3, §12.3, §14 | Yes, at `643a501`; defects found are below |

### Found by the third review and fixed, not re-reviewed

| Hole | Fix |
|---|---|
| A view could be planted through a `sink` or local `MutSpan` (A20), `put`, or a closure | §5.4: one store rule keyed on the destination |
| The `read` exemption applied to instantiated generics, so a view of a local number escaped (A21) | §5.4, §13: judged on the declared type |
| A guard could consume a payload a later arm received again (A22) | §6.2 |
| Associated types escaped the linear default (A23) | §5.5 |
| `Sendable` and brands did not spread through holders; union fields counted as independent; `Copyable` admitted move-only built-ins; the store rule rejected the spec's own closure example; reading a `MutSpan` as a `Span` had no bound | §5.8, §7.4, §5.3, §5.4 |
| Comments with quotes and statement match arms could not be parsed | §14 |

### Decided and written, not reviewed

| Question | Decision |
|---|---|
| The view rules reject ordinary code | `@bounded(by:)` and `@bounded(through:)` (§5.4). Builders and containers of views, several live arena allocations and field-by-field bounds are still rejected |
| `split` and `chunks` pieces | Compiler-known; no other function yields simultaneous mutable pieces (§5.3) |
| `Mmio` alone breaks memory safety | An `Mmio` discharge carries the `RawMemory` obligations (§12.1, §15) |
| Linear together with `nonescaping` | Allowed, without `deinit` (§5.4) |
| A capability wrapped into a `static` | No struct capability at any depth; protocol capability values may be stored (§8.3) |

### Grammar and text, listed but not changed

`.some` and `.default` use keywords as names; `A -> B?` and `dyn P?` are ambiguous; `?.` does not
continue a line, nor does a trailing `->`; `where` cannot express `T: P`;
`attribute*` is doubled before `extension`; `let x: T` without a value cannot be
written.

Possible holes, unconfirmed: reading a union through a pattern or reflection;
per-field bounds through `inout`; `MIN % -1`,
`.sum()` overflow and `toWrapping` of NaN; `catch` exhaustiveness; `deinit`
under `@nopanic`; `[val; N]` of a `unique` constant; conformance methods whose
parameter modes differ from the requirement; whether a `MutSpan` reached through
an enum payload, array element or `Span` is downgraded to read-only.

### Costs of the view rules

They are conservative. A result is bounded by every struct or view argument,
whether or not it derives from it. A callee cannot store one argument's view into
another, so a generic container reached through `inout` can take values only if
its element is `Escapable`: a growable list of borrowed strings cannot be filled
by a method. A view returned by a call that takes a temporary struct argument,
as in `let v = find(t, key: Key(3))`, cannot be used after that statement.

### Missing definitions

1. `import` and name qualification; the package manifest (A8).
2. *(Written 2026-12-04, unreviewed: raw views and pointer operations, §12.1.)*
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
9. *(Closed: a type may be both, §5.4.)*
10. *(Closed: `Mmio` carries the obligations, §12.1.)*
11. §4.2's equal-alignment rule rejects `[8]UInt8 as Record` (W10).

## Flaws in the model

From the third review: `wire.isPlain` accepts a record of numbers even when it is
a `unique` capability, so one can be sent; a `LockGuard` is not tied to its lock
and several can be issued; `RwReg` handles copy out of a borrowed `Rcsu` and
outlive it.

Inherited from the donors, and caught by no language rule: `discover` accepts any
address and `Nvme.ring` writes there; `reissue` mints a `GpuOff` for anyone;
`BufferClean.fill` lets a cleaned buffer be dirtied; `Dpu.power` can be called
again while a lease is live; a `Loan` is not tied to its `Lease`, which can end
with the loan outstanding; `Lock.release` works while a `LockGuard` is live, or
with nothing acquired.
