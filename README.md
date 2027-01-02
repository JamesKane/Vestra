# Vestra

**Vestra** is a systems programming language, designed first for operating systems: value semantics, affine and linear ownership, non-escaping views and compile-time capability rows, with no garbage collector, no hidden runtime, no surface references and no lifetime annotations.

This repository holds its specification, conformance cases, proofs of a core calculus, and the `vestrac` compiler.

## Status

As of 2027-01-02. **Vestra programs compile and run natively** on macOS and Linux (`aarch64` and `x86_64`), on bare metal (`aarch64` and `riscv64`) and as UEFI applications (`aarch64` and `x86_64`). The bare-metal and UEFI programs have been booted under QEMU, not on hardware.

| Part | State |
|---|---|
| Specification | Draft under a feature freeze since 2026-12-26 (SPEC.md §16). Exceptions go through [RFDs](docs/rfd/README.md): eleven have been accepted so far. Corrections continue, and several recent sections still await independent review ([docs/03-roadmap.md](docs/03-roadmap.md) §3.0). |
| Compiler | `vestrac` has reached the exit criteria of all eight planned phases: parsing, type/capability/effect checking, `comptime` evaluation and reflection, VIL ownership/loan/`@nopanic` passes, MIR lowering and verification, LLVM 23 code generation, fibers on exact-size stacks, SIMD, freestanding builds, and `audit`. What it does not support yet is listed in [docs/03-roadmap.md](docs/03-roadmap.md) §3.0. |
| Dynamic linking | C libraries, libraries with a Vestra interface, the image of a system that a loader places anywhere, and plugins opened while a program runs (SPEC.md §13 to §13.4) are built. Replacing a library in running programs (§13.5) is not. See [docs/17-vectraos-libraries.md](docs/17-vectraos-libraries.md). |
| Conformance | All **276** conformance programs in `conformance/` (including `conformance/effects/`) pass `conformance/run.py check`. |
| Run & unit tests | On macOS, all 10 Swift test targets pass `swift test`, and all **505** end-to-end checks in `compiler/RunTests/run.py` pass, across debug, release, `x86_64`, freestanding, UEFI, C libraries, and programs made of several images. Linux was last tested in full on 2026-12-31. |
| Standard library | Small: `std.sync`, `std.text`, `std.fmt`, `std.math`, `std.mem`, `std.endian`, `std.process`, `std.fs`, `std.io`, `std.time`, `std.alloc`, `std.heap`, `std.vec`, `std.sort` and `std.map` ([docs/13-standard-library.md](docs/13-standard-library.md)), and the package `image` for opening plugins. |
| View checking | Adversarial reviews on 2026-12-29 found programs it accepted that read dead storage. Those found are fixed, and [`experiments/viewsearch/`](experiments/viewsearch/search.py) searches for more, so far only over `Span[Int]`. |
| Proofs | Lean proofs that programs accepted by a model of the view, ownership, and closure rules do not get stuck. They cover a core calculus, not the whole language, and do not show that the model matches the spec text. |

**Still open:** replacing libraries while programs run (§13.5), the remaining compiler gaps, reproducible builds across machines, independent review of the latest SPEC wording, and runs on real `aarch64` Linux and bare-metal hardware. See [docs/03-roadmap.md](docs/03-roadmap.md) §3.0 for the full list. After that, [Vellum](docs/16-vellum-roadmap.md) is planned to replace clang and LLVM.

## The compiler

`vestrac` is written in Swift 6 and links against LLVM's C API. It has been built and tested on macOS with Swift 6.4 and LLVM 23, and on Linux; set `LLVM_PREFIX` if LLVM is not where Homebrew puts it.

```sh
cd compiler
swift build
swift run vestrac check <program.vst>
swift run vestrac build -o prog <program.vst>
swift run vestrac run <program.vst> [-- <arg>...]
swift run vestrac audit <program.vst>
swift run vestrac explain <code>      # what a diagnostic means, and how to fix it
swift run vestrac fmt <program.vst>
```

It also supports package manifests (`--package <dir>`), `--target <name>`, `--release`, `dump-ast`, `dump-vil`, `fmt` (`--check`, `--stdout`, `--stdin`, `--indent <N>`, `--tabs`), `--emit-mir`, `--emit-llvm`, and `--emit-object`.

### Language Server (`vestra-lsp`) & Zed Formatting

`compiler/` also builds a standalone `vestra-lsp` executable (without linking LLVM) providing `textDocument/formatting`, `textDocument/rangeFormatting`, and live syntax diagnostics (`textDocument/publishDiagnostics`):

```sh
cd compiler
swift build -c release --product vestra-lsp
```

To format `.vst` files in Zed using `vestra-lsp`, point your Zed Vestra language server configuration (in `~/.config/zed/settings.json` or a Vestra Zed extension) at the built `vestra-lsp` binary:

```json
{
  "lsp": {
    "vestra-lsp": {
      "binary": {
        "path": "/path/to/Vestra2/compiler/.build/release/vestra-lsp"
      }
    }
  },
  "languages": {
    "Vestra": {
      "language_servers": ["vestra-lsp"],
      "formatter": "language_server",
      "format_on_save": "on",
      "tab_size": 4,
      "hard_tabs": false
    }
  }
}
```

To run the unit, conformance, and end-to-end test suites from the repository root:

```sh
(cd compiler && swift test)
VESTRAC="$(cd compiler && swift build --show-bin-path)/vestrac" python3 conformance/run.py check
VESTRAC="$(cd compiler && swift build --show-bin-path)/vestrac" python3 compiler/RunTests/run.py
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
- [ENFORCEMENT.md](ENFORCEMENT.md) — The rule in Vestra that answers each of the 18 Sky1 hazards, 11 controls, and 11 bypasses (all enforced in `conformance/`).
- [conformance/](conformance/README.md) — Conformance cases in Vestra source and their runner.
- [SWIFT-GAPS.md](SWIFT-GAPS.md) — Which of Embedded Swift's gaps for systems work the specification covers.
- [docs/](docs/README.md) — Compiler design, backend & fiber architecture, roadmap, dynamic linking, standard library, spike backlog, benchmark/profiling notes ([docs/12-benchmarks.md](docs/12-benchmarks.md)), and core calculus coverage.
- [proofs/](proofs/README.md) — The Lean proofs, and the scripts that compare them with the executable model.
- [experiments/](experiments/) — The executable model of the core calculus (`calculus/`), a split-stack fiber prototype (`fibers/`), and a search for unsound view programs (`viewsearch/`).

## Key Changes from the Prototypes

1. **Cut concurrency runtime from the language:** No `async`, `await`, `spawn`, `select`, `on`, `Future`, `Channel`, or `parallel` in the grammar. Concurrency is built in libraries over `Atomic[T]`, affine moves, and non-escaping closures.
2. **Cut declaration macros and AST quasiquoting:** No `quote { ... }`, no AST builder API, no `Type.structOf`. Compile-time work is pure `comptime` evaluation, read-only `Type` reflection, and `derive`.
3. **Strict language/library separation:** `Box`, `Buffer`/`Vec`, `Arc`, `String`, `HashMap`, `Sysreg`, `Cpu`/`Cache`/`Tlb`, `PerCpu`, `MmioView`, `Context`, and math globals are all moved out of the compiler into libraries or generated HALs.
4. **Closed the prototypes' friction points and spec holes recorded in `SPEC_GAPS.md` and the two `FINDINGS.md` files** (what is still undecided is listed in SPEC.md §16):
   - Parameter modes on function types (`fn(inout Table) -> Unit`)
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
5. **Effect-oriented programs in the style of ZIO** (added 2026-12-26): error sets in `throws`, closures with their own type, associated and captured rows, compiler-known suspension on small exact-size stacks, and scheduling and interruption as library code (SPEC.md §12.6–§12.7)
