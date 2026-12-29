# 11. Backlog from the VectraOS spikes (2026-12-28)

This orders the work that answers `../VectraOS-workspace/VectraOS-Vestra/FINDINGS.md`. The paths to spikes and probes below are relative to that folder.

**Checked at `1bc30fe`, with a release build.** All five spike packages pass `check --all-targets` and run in debug and release. All seven bugs reproduce as reported, and the negative probes are rejected. The checks behind the findings also showed three gaps that the findings do not list (N1 to N3).

**Order:** by what a multi-module OS program cannot do today, then by how small the fix is.

## P0: compiler bugs (no freeze question)

None of these adds a feature. Each makes the compiler do what SPEC already says.

| # | Item | Source | Done when | Status |
|---|---|---|---|---|
| 1 | **A build-and-run test for every compiler-known member**, and for its `@nopanic` flag. `check` accepts a call that `build` refuses in #3, #4, N1 and N2, and the run tests never call `from(raw:)`, `withElement`, `withMutElement` or `T.bitWidth`. Do it first: it may find more. | root cause | A list of members, each with a run test; a new member without one fails the run | **Done** (`BuiltinMemberTests.swift` + `RunTests/members.vst`; also fixed missing `@nopanic` on `RawCell.ptr`, lane ops/reductions/shuffle, `Type.of(Result[T, E1\|E2])` in comptime, and runtime `cfg.pointerBits`) |
| 2 | **`Span.loadAs` is `@nopanic`.** It returns `T?` and never traps. One flag in `VestraSema/TypeChecker+Members.swift`. | Bug 5 | `bug5_loadas_nopanic.vst` passes | **Done** (`TypeChecker+Brackets.swift`, `RunTests/loadas.vst`) |
| 3 | **A capability named through its module** (`using mod.Cap`): mutation through `inout` in Sema, and any use in code generation. Today a capability works across modules only through wrapper functions. | Bugs 4, 6 | Both probes build and run, for `read` and `inout`, protocol and `capability struct` | **Done** (`TypeChecker+Calls.swift`, `TypeChecker+Helpers.swift`, `VestraMIR/Expressions.swift`, `SpikeBacklogTests.swift`) |
| 4 | **`withElement` and `withMutElement` in code generation.** `withMutElement` is the only safe, non-trapping write to an index of a `MutSpan`. | Bug 7 | `bug7_with_element.vst` runs; also with a move-only element and a throwing closure | **Done** (`VestraMIR/Functions.swift`, `TypeChecker+Expressions.swift`, `RunTests/withelement.vst`) |
| 5 | **`E.from(raw:)`**, at run time and in `comptime`. §4.2 sends users to it, so today they write a `match` by hand. | Bug 3 | Both probes pass, for exhaustive and non-exhaustive enums and signed and 128-bit raw types | **Done** (`VestraMIR/Expressions.swift`, `ComptimeEvaluator.swift`, `DeclarationChecks.swift`, `RunTests/fromraw.vst`) |
| 6 | **A qualified constant as a `const` generic argument** in a type: `lock.RANK_LEAF`, and `T.Z` of a type, which fails even in its own module. | Bug 2, wider | `probe2d_const_name.vst` passes, and `W[T.Z]`, `W[mod.T.Z]` | **Done** (`TypeChecker+TypeExprs.swift`, `TypeChecker+Declarations.swift`, `RunTests/constargs.vst`, `SpikeBacklogTests.swift`). Reopened and fixed the same day: it still failed when the using module or declaration came first, so every `const` is now declared before any declaration is resolved and evaluated when first asked for |
| 7 | **A method `where` clause sees the type's `const` parameters.** It fails when the method has a `const` parameter of its own; `where R > 0` alone works. | Bug 1 | `bug1_struct_const_where.vst` passes; the same in an extension and an enum | **Done** (`TypeChecker+Brackets.swift`, `TypeChecker+Calls.swift`, `TypeChecker+Members.swift`, `RunTests/constwhere.vst`) |
| 8 | **`T.bitWidth` at run time.** `let w = UInt8.bitWidth` checks and does not build. A module `const` of it works, and so does `T.min`. | N1 (new) | Runs for every integer type | **Done** (`VestraMIR/Expressions.swift`, `RunTests/bitwidth.vst`) |
| 9 | **`r.mapError({ e => e })`** checks and fails with ``code generation does not yet handle the capability `C` here``. A closure that wraps the error works. | N2 (new) | Builds and runs | **Done** (`TypeChecker+Calls.swift`, `ElementAccess.swift`, `RunTests/maperror.vst`) |
| 10 | **`t.str` without a call** checks and fails with `does not yet handle this name`. Decide whether it is a function value or an error. | N3 (new) | `check` and `build` agree | **Done** (rejected in Sema: methods and built-in operations must be called; `SpikeBacklogTests.swift`) |

With each fix, its probe moves into `compiler/RunTests/` or `conformance/`. The negative probes (rank inversion, forged `Rights`, leaked reservation, forgotten reply, drop under a lock) are worth keeping too: they are good rejection tests written by a user.

## P1: diagnostics, tools and documentation (no freeze question)

| # | Item | Notes | Status |
|---|---|---|---|
| 11 | `[exclusivity]` says "was read" where the use is an `inout` call | `probe1c_neg2.vst` | **Done** (`VIL.swift`, `VILBuilder.swift`, `LoanAnalysis.swift`) |
| 12 | Better message for a bare `{ ... }` used as a scope, and for `do` without `catch` | The message only, not a new block form | **Done** (`TypeChecker+Bodies.swift`, `Parser.swift`) |
| 13 | Recovery from a `match` arm with two statements and no braces | Reported as about 187 KB of errors. **Not reproduced:** two tries gave 1 and 5 errors. Needs the reporter's input | Open (needs repro) |
| 14 | `audit --target` marks or leaves out declarations that `@when` removes for that target | Reproduced | **Done** (`Audit.swift`, `Driver.swift`, `TypeChecker.swift`) |
| 15 | PRIMER: `match inout` needs `case .x(inout n)`, unlike `if inout` and `for inout` | §4 documents only the bare name | **Done** (`PRIMER.md` §4) |
| 16 | PRIMER: the two ways to write a guard over its owner (callback, or a pointer in a `linear nonescaping` struct), and what a kept `.pointer` obliges a library to do | The pointer form holds: writing, moving or returning past a live guard is rejected. A `MutPtr` in an escapable struct is accepted, by design: only using it needs `RawMemory` | **Done** (`PRIMER.md` §6) |
| 17 | Dead-code warnings at `VestraSyntax/AST.swift:929-945` | Housekeeping | **Done** (`VestraSyntax/AST.swift`) |

## P2: needs the owner's decision (feature freeze)

| # | Request | Evidence | Recommendation |
|---|---|---|---|
| D1 | `Span.slice`, `MutSpan.slice` returning `Optional`, and `Span.split(at:)` | Safe code cannot take a subslice. The ring spike wrote its own under `RawMemory`, which puts unsafe code in every parser and framer | **Make an exception.** It has the largest effect on how much code must be unsafe. **Approved and done 2026-12-28** |
| D2 | `swap(&a, &b)` or `replace(&place, with:)` for move-only and `linear` places | A state array must be `[N]State?` even when `State` has an empty case | **Make an exception** after D1, if the checker can state the rule simply. **Closed 2026-12-28 without a built-in:** `replace` can be written today as a generic function with `T: Escapable` (PRIMER §5). The owner accepts that and will reopen it if it becomes a large hassle |
| D3 | `&+=`, `&-=` | 8 uses of `x = x &+ 1` in the ring. Declined once under the freeze | Wait for the freeze to end. It is only spelling. **Accepted 2026-12-29 (RFD 2), and built** |
| D4 | No `[unused-capability]` warning for a capability that carries authority and no data | `using Unlocked` warns unless the body writes `_ = Unlocked.marker`, though PRIMER §8 recommends such tokens | **Correct it** for a `capability struct`, and say so in §8.1: the warning pushes users to write a dummy line. **Approved and done 2026-12-28**: no method, and every field `private let` |
| D5 | Raw-value enums conform to `Eq` without `derive` | Surprised a C and Swift reader | No. Conformances stay written |
| D6 | Hand-over-hand (non-LIFO) lock release | Guards force LIFO order | No language change. A library combinator, if a real lock needs it |

## What this does not cover

- The open items of [03-roadmap.md](03-roadmap.md) §3.0 stand, among them the independent review of the latest SPEC wording and the Linux run.
- **Dynamic linking has less to drive it.** VectraOS decided to be written in C23 (its open decision 46) and to drop in-process hot reload (47). SPEC §13.5 was written for that reload. Ask before building any of §13.
