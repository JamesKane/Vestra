# Vestra

**Vestra** is a systems programming language, designed first for operating systems: value semantics, affine and linear ownership, non-escaping views and compile-time capability rows, with no garbage collector, no hidden runtime, no surface references and no lifetime annotations.

This repository holds its specification, conformance cases, proofs of a core calculus and an early compiler.

## Status

As of 2026-12-27. **Vestra programs cannot be compiled or run yet.**

| Part | State |
|---|---|
| Specification | A draft under a feature freeze since 2026-12-26, until it has been reviewed again and the effects programs have been checked against it. Corrections continue, and many of the latest rules have had no independent review (SPEC.md §16). |
| Compiler | `vestrac` checks programs and does not generate code. It predates much of the current specification. |
| Conformance | With that compiler, 63 of the 104 programs outside `conformance/effects/` behave as predicted. The 38 effects programs have never been compiled: it cannot parse the library they use. |
| Proofs | Lean proofs that programs accepted by a model of the view, ownership and closure rules do not get stuck. They cover a core calculus, not the whole language, and do not show that the model matches the text. |

Passing conformance cases would not show that the rules are enforced. When last measured on programs it had not seen (2026-12-05), the compiler accepted 23 of 78 mistakes and rejected 4 of 34 legal programs ([docs/04-compiler-gaps.md](docs/04-compiler-gaps.md)).

## The compiler

`vestrac` is written in Swift 6 and links against LLVM's C API. It has been built on macOS with Swift 6.4 and LLVM 23; set `LLVM_PREFIX` if LLVM is not where Homebrew puts it.

```sh
cd compiler
swift build
swift run vestrac check --lib <library.vst> <program.vst>
```

It also has `dump-ast` and `dump-vil`. One of its unit tests, which parses every conformance file, currently fails on syntax added to the specification after the compiler was written.

To score it against the conformance cases, from the repository root:

```sh
VESTRAC="$(cd compiler && swift build --show-bin-path)/vestrac" python3 conformance/run.py check
```

## Background

The specification draws on lessons from:

- **Earlier Vestra prototypes** (`Vestra-Transpiler`, `Vestra-POC`, `VestraOS`) — two bare-metal/capability-kernel spikes and a full spec-gap audit.
- **VectraOS (Embedded Swift)** — subset traps, last-use lifetime shortening, missing `comptime`, linear types, and module-level `unsafe` bans.
- **Vectra-OS (Rust)** — lifetime/borrow-checker friction, effect zoo, `#[cfg]` rot, and the `Drop` leak-prevention failure on table slots.
- **Vectra-OS and VectraOS-C23 (C++23 dialect)** — the 18 Sky1 hazards (`E01–E18`, from Vectra-OS `experiments/enforce`), and the 11 valid-code controls (`W1–W11`) and 11 bypasses (`A1–A11`) added by the C23 spike S-01.

## Documents

- [PRIMER.md](PRIMER.md) — A plain-English introduction for programmers coming from C, C++, Go, Swift or Rust. Start here; SPEC.md is authoritative.
- [SPEC.md](SPEC.md) — The complete Vestra language specification (core language, grammar, systems primitives, and the soundness guarantees it is designed to give).
- [ENFORCEMENT.md](ENFORCEMENT.md) — The rule in Vestra that answers each of the 18 Sky1 hazards, 11 controls, and 11 bypasses. By design; only partly measured against an early compiler.
- [conformance/](conformance/README.md) — Those cases and later ones in Vestra source, with a runner, and the specification holes they found (several definitions are still missing).
- [SWIFT-GAPS.md](SWIFT-GAPS.md) — Which of Embedded Swift's gaps for systems work the specification covers.
- [docs/](docs/README.md) — Compiler design, roadmap and assessment, the core calculus, and which rules the models cover.
- [proofs/](proofs/README.md) — The Lean proofs, and the scripts that compare them with the executable model.
- [experiments/](experiments/) — The executable model of the core calculus (`calculus/`) and a split-stack fiber prototype (`fibers/`).

## Key Changes from the Prototypes

1. **Cut concurrency runtime from the language:** No `async`, `await`, `spawn`, `select`, `on`, `Future`, `Channel`, or `parallel` in the grammar. Concurrency is built in libraries over `Atomic[T]`, affine moves, and non-escaping closures.
2. **Cut declaration macros and AST quasiquoting:** No `quote { ... }`, no AST builder API, no `Type.structOf`. Compile-time work is pure `comptime` evaluation, read-only `Type` reflection, and `derive`.
3. **Strict language/library separation:** `Box`, `Buffer`/`Vec`, `Arc`, `String`, `HashMap`, `Sysreg`, `Cpu`/`Cache`/`Tlb`, `PerCpu`, `MmioView`, `Context`, and math globals are all moved out of the compiler into libraries or generated HALs.
4. **Closed the prototypes' friction points and spec holes recorded in `SPEC_GAPS.md` and the two `FINDINGS.md` files** (what is still undecided is listed in SPEC.md §16):
   - Parameter modes on function types (`(inout Table) -> Unit`)
   - Transitive `read` over `MutSpan` fields; non-copyable `MutSpan`
   - User-defined `nonescaping struct` (for `RegisterView` tied to a `Lease`, E06)
   - Rank-2 `nonescaping [Brand](Device[Brand]) -> Unit` closures (for runtime-discovered device branding, E17)
   - Module/package-level `forbid Cap` capability bans (for granular `#![forbid(unsafe_code)]`, E18)
   - Enforced member visibility (`private`/`internal`/`package`/`public`) and visibility-gated `as` casts (E01, A1, A10)
   - Raw-value enums (`enum Status: UInt32`), associated `const`s on structs, `[val; N]` repeat literals, `T.min`/`T.max`, and unambiguous `addr(decl)` separate from `&x` (`inout`).
   - Closed modules, file-scoped `private`, sealed conformances, and a `forbid` that covers rows as well as discharges (A8, E18)
   - One consumer rule for `linear` values: transfer, destructure, or proven-empty; no implicit drop; consuming `for x in sink table` (W4)
   - One definition of `Trivial`, a 64-byte cap on implicit copies, and an `as` that cannot produce an invalid value
   - Arithmetic that traps in every profile, derived `Sendable` and `Shareable` markers, borrowing captures for `nonescaping` closures, and a checked `@nopanic`
   - `unique struct` for move-only types, `capability struct` for capabilities, and an `as` and `derive` that cannot reach private fields
   - Left-to-right evaluation order, `p.address`, `StrConst` for static strings, `RawCell[T]` for interior storage, and a defined capability model (§8)
5. **Effect-oriented programs in the style of ZIO** (added 2026-12-26, unreviewed): error sets in `throws`, closures with their own type, associated and captured rows, compiler-known suspension on small exact-size stacks, and scheduling and interruption as library code (SPEC.md §12.6–§12.7)
