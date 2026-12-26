# Enforcement Matrix: Sky1 Hazards (E01–E18), Controls (W1–W11), and Bypasses (A1–A11)

This document maps **Vestra 2** ([SPEC.md](SPEC.md)) onto the 18-hazard benchmark established in `Vectra-OS` (`docs/kernel/03-language.md`, `experiments/enforce`) and extended with controls and bypasses in `VectraOS-C23` (`spikes/S-01/spike.md`).

> **Status: by design, only partly measured. Four blind reviews have each found unsound rules; the latest fixes are unreviewed.** A checker without code generation (2026-12-05 snapshot) rejects all 18 hazards as ported, but still accepts other mistakes against the same rules; see [conformance/](conformance/README.md).  The other rows in the table below were scored by compiling each case: a row counts only if the control compiles, the bad variant does not, and the diagnostic is about the mistake. No complete Vestra 2 compiler exists yet, so its row states what the specification requires a conforming compiler to reject. The cases are now ported to source in [conformance/](conformance/README.md); they become a measurement when a compiler runs them. **Porting them showed that the specification does not yet deliver this table**: see §4.

## Summary Comparison (Compile-Time Rejection Without External Analyzers)

| Baseline | Caught at compile time (of 18) | Notes |
|---|---:|---|
| **VectraOS-C23** (C++23 types only) | 10 / 18 | Reaches 14/18 only by adding `clang --analyze`, `clang-tidy`, and custom AST checker; misses E03, E06, E07, E17 at build time; 4 bypasses (A8–A11) get through |
| **Embedded Swift 6.4** | 13 / 18 | Misses E07, E11, E15, E17, E18; E06 needs experimental `Lifetimes` (and blocks consuming the lease after) |
| **Rust 1.99** | 18 / 18* | *E07 relied on a `Drop` `const { panic!() }` trick that broke table-draining (W4) and was dropped from the kernel design (`17/18` in practice) |
| **Vestra 2** *(by design)* | **18 / 18** | Each mistake, as written in the ported case, is rejected on reading (confirmed by the third review for E06). Other routes defeat the purpose of some rows (§4). Measured only by an early checker: see status above |

---

## 1. The 18 Sky1 Hazards (E01–E18)

| # | Hazard | Vestra 2 Mechanism | Spec § |
|---|---|---|---|
| **E01** | Forge a capability | `private` fields suppress memberwise init outside the defining file; `as` rejects any type holding a non-visible field at any depth; modules are closed and extensions gain no access | §4.2, §6.1 |
| **E02** | Duplicate a stream | Move-only (`unique`, `deinit` or `linear`); `copy` is a compile error, and no outside `derive(Clone)` is possible | §5.2, §10 |
| **E03** | Use a capability after giving it away *(missed by C23)* | Affine `sink` move + flow-sensitive definite consumption (including struct fields and `Optional.take()`) | §5.2, §5.5 |
| **E04** | Read a GPU register before bring-up | Distinct typestate structs (`Gpu[Uninit]` vs `Gpu[Ready]`); `read` exists only on `Ready` | §6.1, §7.2 |
| **E05** | Skip a bring-up step | Consuming (`sink`) state-transition methods: `step1(sink Uninit) -> Powered`, `step2(sink Powered) -> Ready` | §5.1, §5.2 |
| **E06** | Keep a register view past its lease *(missed by C23; experimental in Swift)* | User-defined `nonescaping struct RegisterView` tied to `read Lease`; cannot escape `Lease`'s scope, and releases `Lease` cleanly once out of scope | §5.4 |
| **E07** | Drop a DMA loan unretired *(missed by C23, Swift, and Rust in practice)* | True `linear struct Loan`, transitive through structs/`Optional`/`[N]T`; no implicit drop anywhere; ended only by destructuring, which its `private` field confines to the defining file | §5.5, §6.2 |
| **E08** | Touch a buffer while lent *(analyzer-only in C23)* | Law of Exclusivity (`inout`/`sink` transfer into `Loan` ends caller access until `retire` returns buffer) | §5.3 |
| **E09** | Give display an unclean buffer | Distinct typestate (`Buffer[Dirty]` vs `Buffer[Clean]`); `clean(sink Dirty) -> Clean` | §5.1, §7.2 |
| **E10** | Write a read-only register | Separate `ReadOnlyReg[T]` / `ReadWriteReg[T]` library types (or `read` vs `inout` methods) | §5.1, §6.1 |
| **E11** | Out-of-range constant in a field *(missed by Swift)* | `comptime` range check (`comptime { assert(...) }` / `where` constraint on const generic) | §10 |
| **E12** | DPU3's stream to DPU4 | Distinct types (`struct Stream[const Id: Int]` or distinct wrapper structs) | §7.2 |
| **E13** | Sleep in interrupt context | `@interrupt` functions have an empty row and may discharge only `RawMemory`/`Mmio`/`Asm`, so nothing reachable from one can require a capability that a helper cannot mint, such as a `Sleep` with a private field and no public source. (The source case shows only distinct token types.) | §8.1, §8.2, §12.3 |
| **E14** | A pointer in a cross-domain message *(custom AST checker in C23)* | `comptime` field reflection over `Type.of(T)` rejecting `Ptr`/`MutPtr`/`Span` at any nesting depth | §10 |
| **E15** | Overlapping windows in the machine *(missed by Swift)* | `comptime { assert(...) }` pairwise overlap check over constant window table | §10 |
| **E16** | Share a core-local object *(analyzer-only in C23)* | No shared mutable state outside `Atomic[T]`; sending to another core takes `sink` (ends local binding) and requires `Sendable`, which a type holding a `RawCell` lacks unless its package asserts it | §4.3, §5.2, §7.3 |
| **E17** | A queue on the wrong discovered device *(missed by C23 & Swift)* | Rank-2 generative branding: `withDevice(raw, { [Brand] dev => ... })` yields `Device[Brand]` and `Queue[Brand]` with a fresh unnameable `Brand` that cannot leave the closure | §7.4 |
| **E18** | Raw MMIO, bypassing the model *(missed by C23 & Swift)* | Volatile ops require `Mmio` (and raw ptrs `RawMemory`); driver modules declare `forbid RawMemory, Mmio, Asm, Extern`, which bans discharging them, naming them in any row, and receiving them through a row parameter | §8.4, §12.1 |

---

## 2. Valid-Code Controls (W1–W11)

In `VectraOS-C23/spikes/S-01`, Clang's `-Wthread-safety` was not adopted because the recorded run flagged valid patterns W3, W8, and W11. (A later hand trial showed W3 and W8 pass once driver helpers are annotated; only W11 is refused by the analysis itself.) All 11 are legal on reading (blind reading at commit `643a501`):

- **W1** (consume on one branch, re-init, use): a moved `var` or field may be assigned again, and a use needs it initialised on every path (§5.7).
- **W2** (take and retire `linear` loan inside a runtime loop): Loop body starts and ends with the same linear state (§5.5).
- **W3** (return a `linear` loan from a function): Returning a `linear` value satisfies consumption in the callee and transfers the obligation to the caller (§5.5).
- **W4** (store `linear` loans in fixed `[N]Loan?`, then drain and retire each; `[3]T?` is an array of optionals, §14): slots are filled by proven-empty assignment or `put`; the table itself is linear and is consumed by `for slot in sink table { if let l = sink slot { retire(l) } }`, where the `else` path holds a proven-`nil` slot (§5.5) — the pattern that broke Rust's `Drop` trick, with no runtime check.
- **W5** (early `return` after retiring): Every exit path has consumed the `linear` value (§5.5).
- **W6** (pass capability by `read`/`inout` through two calls): Non-consuming borrow modes keep caller ownership intact (§5.1).
- **W7** (consume on both branches): Both paths end consumed; join state is consumed (§5.2).
- **W8** (hold a `Lease` across a helper that reads registers): Helper takes `read Lease`, creates local `nonescaping RegisterView`, returns; `Lease` remains live and unborrowed afterward (§5.4).
- **W9 / W10** (copy payload bytes / decode into plain record): both need no unsafe capability. W9 loops over spans (§5.3). W10 is decoded byte by byte. Since 2026-12-26 `[8]UInt8 as Record` is also legal for a `@repr(C)` record (§4.2).
- **W11** (conditional acquire and conditional release on same condition): the port keeps the donor's plain `acquire()`/`release()`, which no rule restricts. The stronger linear-guard form (`extra/X3`) is also legal: `var guard: LockGuard? = nil`, then `if c { guard = acquire() }` (legal because `guard` is known `nil` on entering the branch, §5.7), then `if let g = guard.take() { release(g) }`, after which the slot is proven `nil` on both paths (§5.5). This is a different program from the donor's, so it is scored as an extra.

---

## 3. Bypass Resistance (A1–A11)

All 11 bypasses tested in `VectraOS-C23/spikes/S-01` (including the 4 that defeated C++23 + analyzers + AST checker):

| # | Bypass Attempt | How Vestra 2 Blocks It |
|---|---|---|
| **A1** | Forge capability with `bit_cast` / `as` | `as` requires every field of every struct held anywhere in the source or target to be visible at the call site (§4.2) |
| **A2** | Duplicate stream with `memcpy` | Raw `memcpy` requires `RawMemory` (forbidden in driver modules) and takes raw `Ptr` (§12.1) |
| **A3** | Forge capability by casting byte buffer | Pointer-to-type casts require `RawMemory` (forbidden in driver modules) (§12.1) |
| **A4 / A5** | Silence checks with pragmas / attributes | No diagnostic-suppression pragmas or safety-bypass attributes exist |
| **A6** | Use moved-from capability through earlier ref | Impossible: no surface references, and Law of Exclusivity forbids overlapping `inout`/`read` with `sink` (§5.3) |
| **A7** | Raw MMIO hidden in a macro | No macro system and no preprocessor (§1) |
| **A8** | Define a second class under a name the model trusts, by reopening its namespace and specializing its template *(passed C23)* | Modules are closed to files outside the manifest list (§6.1); no specialization (§7.2); one conformance per type and protocol, `@sealed` types and protocols accept none from outside (§7.3); `@symbol`/`@weak` interposition is banned under `forbid Extern` (§8.4) |
| **A9** | `#define private public` *(passed C23)* | No preprocessor in Vestra 2 (§1) |
| **A10** | Call model's raw register accessor *(passed C23)* | Enforced `private`/`internal` visibility on fields and methods; extensions gain no access (§6.1) |
| **A11** | Raw MMIO in inline assembly *(passed C23)* | Inline `asm` and `@naked` require `Asm`, blocked by `forbid Asm` in driver modules (§8.4, §12.1) |

Not in the list, found by hand in S-01: the model's `Boot::grants()` was public, so a driver could mint a second set of grants. That is a model error no language rule catches; in Vestra 2 the fix is a `linear` or `private`-initialized grant set (§5.5, §6.1).

---

## 4. What the port found

Details and proposed fixes are in [conformance/README.md](conformance/README.md). The rows above overstate the current text in these places:

| Rows | Problem |
|---|---|
| E01, E03, E07, E08, E09, E10, E18, A7, A10, A11 | Flaws in the ported model, mostly inherited from the donors: public `reissue` and `discover`, `fill` on a cleaned buffer, repeated `power`, a loan not tied to its lease |
| E13 | The donor case shows only distinct token types. The interrupt rule (`extra/X1`) covers only capabilities a called function cannot mint |
| E16 | Passes in the C++ shape. In the Rust shape, one `Sendable` marker cannot say "may be moved but not shared", so the control is rejected (`extra/X2`) |

Closed since the port: `as` forging through an array or wrapper, loans dropped inside a tuple or `RawCell`, `derive` on a foreign type, token structs that copied silently, and the missing rules for moved variables and reflection (reviewed at commit `2d21097`). Closed after that review and **not re-reviewed**: capability duplication through a closure (`ways/A15`), two ways to drop a linear value (`ways/A16`, `A17`), and the missing rule behind E06. Also closed and not re-reviewed: unsound view bounds (`ways/A18`, `A19`), which E06 and W9 rest on. The third review (at `643a501`) confirmed those, and found further holes (`ways/A20`–`A23`) that are now closed but not re-reviewed. It also found that the view rules reject ordinary code such as iterators and tokenizers (SPEC.md §16).
