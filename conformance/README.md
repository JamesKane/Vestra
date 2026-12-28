# Vestra conformance cases

The 18 hazards (E01–E18), 11 valid-code controls (W1–W11) and 11 bypasses
(A1–A11), written in Vestra against [SPEC.md](../SPEC.md).

The predicted verdicts are readings of the specification: the author's and four
blind reviews. The second read the state committed as `2d21097`, the third
`643a501` and the fourth `05d8a2f`. The changes made in answer to the fourth,
A28–A32 and X5 have had no independent check. A partial compiler now exists; see
below.

## The effects programs

`effects/` was written on 2026-12-26 to test SPEC.md §7.4, §8.2, §9, §12.6 and
§12.7 by using them. **Nothing in it has been compiled**; every verdict is the
author's reading. The 2026-12-05 compiler cannot parse `lib/fx.vst`, so
`run.py check` reports all 38 programs as failures, which says nothing about them.

- `lib/fx.vst` is a small ZIO-style runtime: `retry`, `zipPar`, `race`, scoped
  fibers, `suspendUntil`, `uninterruptible` and a scheduler with one worker.
- F1-F8 use it and should be accepted.
- R1-R32 should each be rejected. Most stand for a hole or contradiction found by
  the reviews of that day. Their new diagnostic tags are this suite's own.

What writing it found:

| Finding | Outcome |
|---|---|
| `zipPar` and `fork` cannot report an empty stack pool as an error: they own `linear` closures, which must be called on every path | Settled, §12.6: `reserve[N]()` can fail, and its `Stacks[N]` is handed to `zipPar`, `race` or `fork` (F8, R27, R28) |
| `uninterruptible({ restore => ... })` could not be typed: `restore` would be a generic closure, and a suspending closure type that takes a suspending closure | Corrected, §12.6: a second function, `interruptible` |
| The recommended cleanup could not close a `linear` connection, since the body was not `linear` | Corrected, §12.6 |
| The cases of `Result` had no names, so a program could not inspect one | Corrected, §9: `ok`, `err` |
| "The call that lent `f`" was ambiguous when a closure is passed on | Corrected, §12.7 |
| Nothing said that code after `while true` is unreachable | Corrected, §7.1 |
| A type with a slot for a waiting `Resumer` is itself `linear`, so a mailbox must be closed by hand | A cost of transitive linearity; kept |
| No function can turn a pointer into a view for its caller, so each access repeats `MutSpan.raw(p, count: 1)` and an index | A cost of §5.4; kept |
| Whether `[f(); N]` calls `f` once or `N` times was not stated | Corrected, §11: once |
| Whether pointers may be compared with `==` was not stated | Corrected, §12.1: yes, without exposing the address |
| `fx` had two bugs an external review found: results aligned to more than 16 bytes were misplaced, and `run` looped forever on a block size of zero | Fixed: a `comptime` assertion, and a check on entry |
| A stack too small for its closure is found only at run time, since needs are not known to `comptime` | A cost of §12.7; `vestra audit --stack` reports needs before the program runs |
| When both sides of `zipPar` fail, the first in order may hold only the `Cancelled` caused by the other | Library matter: `fx` reports the side that failed first |

Not covered: more than one worker (`fork` forms a closure over raw pointers, which
would then need an `@asserted` wrapper to be `Sendable`), blocking threads, and a runtime `Scope` of
cleanup actions.

## Compiler runs

`vestrac 0.5.0-phase5` in `compiler/`, from a snapshot taken 2026-12-05 04:41.
All 66 programs of that date behave as predicted: 65 pass, and X2 has its control
rejected, which is also the prediction.

The 15 added on 2026-12-23 (A33–A44, X6–X8) test rules that build predates. Run
with it, A37 passes and the other 14 do not. A38–A40 are accepted mistakes; the
rest are stopped by missing syntax (`linear` and `using (...)`), by the missing
`RawCell.ptr()` (§12.4), by an initializer treating plain numbers as borrowed
(§5.4), or by `T: Trivial` not allowing `copy` (§5.5). So `run.py check` now exits 1.

On 2026-12-26 SPEC.md dropped function types that store a closure (§7.2, §7.4).
A30, A38, A40–A44 and X8 were rewritten for that and mean the same mistakes. With
the same build, 66 of the 81 programs behave as predicted. A30, which used to
pass, no longer does, because the build cannot parse an `fn` type; A38 and A40
now stop at missing syntax instead of being accepted.

Later that day A37, A39 and X7 moved to `capability struct` (§8.1), the arena in
A33-A36 and X6 to the pointer-based one of §12.5, and A45-A47 were added. A37
stopped passing, because the build cannot parse `capability struct`.

Then the core calculus (`docs/05-core-calculus.md`) replaced §5.3 rule 6. A27 used to
expect a rejection of a line the rule named as legal, so it now tests using a view
while its pieces are live. A34 and A35 now fail at the declaration (`needs-disjoint`),
and A48-A51 stand for the four holes. A52-A54 stand for the three it found in the
closure rules. Outside `effects/`, 64 of 91 programs now behave as predicted; the build
cannot compile the controls of A52-A54, so it says nothing about them. A27 is the new failure: the build still
refuses to use the two pieces together. A55 and A56 stand for H8 and H9, found later, and A57-A61 and A63 for M1, M8, M9, M18 and M20 of `docs/06-model-coverage.md`; the build has not been run on them.

This does not show that the rules are enforced. On new programs the compiler had
not seen, it accepted 23 of 78 mistakes and rejected 4 of 34 legal programs. See
[the assessment and plan](../docs/04-compiler-gaps.md).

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
and `extra/` tests Vestra mechanisms the donors do not. `expect.tsv` gives each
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
| A24–A27, X4 | Written for the five decisions below |
| A28–A32, X5 | Written for the fourth review's findings; closed or legal on the author's reading |
| A33–A44, X6–X8 | Written for the rules added on 2026-12-23; the author's reading only |
| A45–A61, A63 | Written for later corrections; the author's reading only. The core calculus models what is behind A48–A61 and A63 |
| X9–X17, A62, A64–A73 | Written for the exceptions to the feature freeze and the corrections that came from the kernel spikes and the compiler (SPEC.md §16); the author's reading only. The compiler session reports that its build agrees |
| X18, A74–A77 | Written for libraries with a C interface (SPEC.md §12.3, §13); the author's reading only. The compiler session reports that its build agrees |
| X19, X20, A78–A82 | Written for five questions from the compiler (SPEC.md §7.2, §11, §12.3); the author's reading only. The compiler session reports that its build agrees |
| X21, A83 | Written for views of a capability (SPEC.md §8.2); the author's reading only. The compiler session reports that its build agrees |
| A84, A85 | Written for a finding of the review of SPEC.md §12.3; the author's reading only. The build has not been run on them |
| X22, A86–A94 | Written for the answers to an audit of the checker; the author's reading only. The compiler session reports that its build agrees, after the diagnostic of A90 was corrected here |
| X23, A95, A96 | Written for the rule about repeated names (SPEC.md §4.3); the author's reading only. The compiler session reports that its build agrees |
| X24–X26, A97–A103 | Written for the answers to questions from code generation (SPEC.md §6.2, §7.2, §7.3, §7.5); the author's reading only. A build from before those rules (`f63d459`) agrees on X26 and A102 only |
| X27, A104–A109 | Written for the corrections to those answers (SPEC.md §4.2, §5.4, §5.6, §6.2, §7.2, §7.3); the author's reading only. The build at `906bfe9`, from before them, agrees on A105 and A108 only. A104 is a use after free that it accepts. The compiler session reports that a later build agrees on all of them |
| A110, A111 | Written for `put` and for what an escaping closure captures (SPEC.md §5.5, §7.4); the author's reading only. The build at `a57d860`, from before those rules, agrees on neither |
| X28, A112–A114 | Written for the two kinds of `derive` and the walk over fields (SPEC.md §10); the author's reading only. The same build agrees on A114 only |
| X29, A115–A117 | Written for the corrections after a second review (SPEC.md §5.6, §7.3, §10); the author's reading only. The build at `e65b64f` agrees on the three that are rejected, and says of X29 that it is not implemented |
| X30, A118–A120 | Written for the declarations of `Eq`, `Ord`, `Hash` and `Clone` (SPEC.md §7.3, §10); the author's reading only. The build at `21cffbf`, from before those declarations, agrees on A118 only |
| A121, A122 | Written for what `eq`, `compare` and `clone` promise (SPEC.md §7.3); the author's reading only. The build at `c6f36f6` agrees on both, and on every program above |
| X31, A123–A129 | Written for the corrections after a third review (SPEC.md §5.4, §5.6, §6.2, §7.3, §8.2); the author's reading only. The build at `72fdb02`, from before those corrections, agrees on none of them. That a build-wide `nofp` allows generic `==` (§12.3) has no program, since it needs a manifest |
| A130 | Written for the initializer of a `@repr(union)` struct (SPEC.md §6.3); the author's reading only. The build at `44c3983`, from before that rule, demands every field |
| A131 | Written for which fiber operations are `@nofp` (SPEC.md §12.7); the author's reading only. The build at `808a86a` accepts the mistake |
| A132 | Written for a generic function that gives back its argument (SPEC.md §5.4); the author's reading only. The build at `3fae131`, from before the checker's fix, accepts both forms |
| X32, A133 | Written for the standard protocols at compile time (SPEC.md §10); the author's reading only. The build at `82c30fb` agrees on neither: it ignores a written `eq` there |
| X33, A134–A138 | Written for the corrections after a fourth review (SPEC.md §4.3, §5.4, §7.3, §7.4, §8.2, §12.7); the author's reading only. The build at `dbd2df6`, from before those corrections, agrees on X33 only |
| X34, A139 | Written for what may leave a `comptime` block (SPEC.md §10); the author's reading only. The build at `000d185` agrees on neither: it accepts the mistake, and cannot yet evaluate a `try` that is caught in the block |
| X35, A140–A142 | Written for the values of enum cases (SPEC.md §6.2) and for reductions and `select` on lanes (§11); the author's reading only. The build at `ec75b3f`, from before those rules, agrees on X35 only |
| X2 | The control is accepted, as in Rust: a type holding a `RawCell` may be moved to another core, but not shared (§7.3). It was rejected when the build above was run |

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
| The view rules reject ordinary code | `@bounded(by:)` and `@bounded(through:)` (§5.4). Builders and containers of views and field-by-field bounds are still rejected. Several live arena allocations were too, until `@disjoint` (below) |
| `split` and `chunks` pieces | Compiler-known; no other function yields simultaneous mutable pieces of one view (§5.3) |
| `Mmio` alone breaks memory safety | An `Mmio` discharge carries the `RawMemory` obligations (§12.1, §15) |
| Linear together with `nonescaping` | Allowed, without `deinit` (§5.4) |
| A capability wrapped into a `static` | No struct capability at any depth; protocol capability values may be stored (§8.3) |

### Added on 2026-12-23, not reviewed

| Question | Decision | Probes |
|---|---|---|
| An allocator could have only one usable mutable result at a time | `@disjoint` results, checked in the body (§5.4); an arena (§12.5) | A33–A36, X6 |
| How a row argument is determined or written; whether a smaller row fits a larger one | §8.2 | A37, A39, A40, X7 |
| A closure using a capability its type omits was already an error, but had no probe | §7.4, unchanged | A38 |
| A closure could not own a linear value | `linear` function types (§7.4) | A41–A44, X8 |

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

### Found by the fourth review and fixed, not re-reviewed

| Problem | Fix |
|---|---|
| `nil` could not be returned under `through:` or from a function with no source (X5) | §5.4: empty cases have an empty bound |
| `through:` an `inout` receiver was ambiguous about what stayed locked | §5.4 |
| Nothing said two writable views of one source conflict (A27) | §5.3 rule 6, since replaced (below) |
| Generic `sink` arguments fell under two rules (A23) | §5.4 |
| A view could point at a by-value or temporary `MutSpan` | §5.4, §13 |
| A function value forgot what bounded its result (A30) | §5.4 |
| An `@interrupt` function could be called (A29) | §12.3 |
| Derived reflection could read a union (A32) | §6.3, §10 |
| A closure changing a capture was `Sendable` (A28) | §7.3 |
| Pointer-backed generics hid a token or a non-`Sendable` type (A31) | §5.8, §7.3 |

Not fixed: a function type hides what a closure captured, so a token or brand can
travel inside one; a non-generic struct holding only integers as addresses is
still `Sendable`; there is no memory model; closure storage and stack overflow
are unspecified; `MIN % -1`; a closure cannot record a view it is handed, and no
method can accept a new view into an existing value; `@nopanic` ignores
`deinit`.

Since then (2026-12-26), SPEC.md has gained text for closures, whose types no longer hide
their captures (§7.4), the memory model (§12.2), stack overflow and `@nopanic` with
`deinit` (§9.1), and `MIN % -1` (§4.1). None of it is reviewed, and no case here
tests it yet.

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

6. *(Closed: §11 states which lane operations trap.)*
7. *(Closed: §8.4 exempts `@inline` too.)*
8. *(Closed: `copyBytes` takes its `MutSpan` `inout`.)*
9. *(Closed: a type may be both, §5.4.)*
10. *(Closed: `Mmio` carries the obligations, §12.1.)*
11. *(Closed 2026-12-26: `as` needs equal size and a fixed layout, not equal alignment; A45.)*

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
