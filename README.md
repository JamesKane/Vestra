# Vestra 2

**Vestra 2** is a revised specification for the Vestra systems programming language, incorporating empirical lessons from:

- **Vestra 1** (`Vestra-Transpiler`, `Vestra-POC`, `VestraOS`) — two bare-metal/capability-kernel spikes and a full spec-gap audit.
- **VectraOS (Embedded Swift)** — subset traps, last-use lifetime shortening, missing `comptime`, linear types, and module-level `unsafe` bans.
- **Vectra-OS (Rust)** — lifetime/borrow-checker friction, effect zoo, `#[cfg]` rot, and the `Drop` leak-prevention failure on table slots.
- **Vectra-OS and VectraOS-C23 (C++23 dialect)** — the 18 Sky1 hazards (`E01–E18`, from Vectra-OS `experiments/enforce`), and the 11 valid-code controls (`W1–W11`) and 11 bypasses (`A1–A11`) added by the C23 spike S-01.

## Documents

- [SPEC.md](SPEC.md) — The complete Vestra 2 language specification (core language, grammar, systems primitives, and the soundness guarantees it is designed to give).
- [ENFORCEMENT.md](ENFORCEMENT.md) — The rule in Vestra 2 that answers each of the 18 Sky1 hazards, 11 controls, and 11 bypasses. By design; only partly measured against an early compiler.
- [conformance/](conformance/README.md) — Those cases ported to Vestra 2 source, with a runner, and the specification holes the port found (several definitions are still missing, and the latest rules are unreviewed).
- [SWIFT-GAPS.md](SWIFT-GAPS.md) — Which of Embedded Swift's gaps for systems work the specification covers.

## Key Changes from Vestra 1

1. **Cut concurrency runtime from the language:** No `async`, `await`, `spawn`, `select`, `on`, `Future`, `Channel`, or `parallel` in the grammar. Concurrency is built in libraries over `Atomic[T]`, affine moves, and non-escaping closures.
2. **Cut declaration macros and AST quasiquoting:** No `quote { ... }`, no AST builder API, no `Type.structOf`. Compile-time work is pure `comptime` evaluation, read-only `Type` reflection, and `derive`.
3. **Strict language/library separation:** `Box`, `Buffer`/`Vec`, `Arc`, `String`, `HashMap`, `Sysreg`, `Cpu`/`Cache`/`Tlb`, `PerCpu`, `MmioView`, `Context`, and math globals are all moved out of the compiler into libraries or generated HALs.
4. **Closed the Vestra 1 friction points and spec holes recorded in `SPEC_GAPS.md` and the two `FINDINGS.md` files** (what is still undecided is listed in SPEC.md §16):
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
   - Arithmetic that traps in every profile, a derived `Sendable` marker, borrowing captures for `nonescaping` closures, and a checked `@nopanic`
   - `unique struct` for move-only capabilities, and an `as` and `derive` that cannot reach private fields
   - Left-to-right evaluation order, `p.address`, `StrConst` for static strings, `RawCell[T]` for interior storage, and a defined capability model (§8)
5. **Effect-oriented programs in the style of ZIO** (added 2026-12-26, unreviewed): error sets in `throws`, closures with their own type, associated and captured rows, compiler-known suspension on small exact-size stacks, and scheduling and interruption as library code (SPEC.md §12.6–§12.7)
