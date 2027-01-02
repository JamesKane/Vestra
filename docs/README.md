# Vestra Compiler Design (`vestrac`)

This directory contains the architecture, high-level component design, and implementation roadmap for the **Vestra** compiler (`vestrac`), a custom front-end written in **Swift 6** targeting an **LLVM** backend.

## Documents

| Document | Contents |
|---|---|
| [01-architecture.md](01-architecture.md) | System goals, end-to-end compilation pipeline, intermediate representations (AST → Typed HIR → VIL → LLVM IR), SwiftPM package layout, LLVM C API integration, and diagnostic/conformance architecture. |
| [02-components.md](02-components.md) | Detailed design of each subsystem: driver & manifest, lexer/parser, name resolution, type & protocol checker, capability & `forbid` system, target layout & `comptime` interpreter, VIL ownership/linearity/exclusivity/view passes, and LLVM IR codegen. |
| [03-roadmap.md](03-roadmap.md) | Phased implementation plan from SwiftPM/LLVM scaffolding through full `conformance/run.py` compliance, native host execution, bare-metal targets, and `vestra audit` tooling, plus risk register and spec coordination notes. |
| [04-compiler-gaps.md](04-compiler-gaps.md) | What the checker enforces and misses as of 2026-12-05, and the plan to close the gaps before code generation. |
| [05-core-calculus.md](05-core-calculus.md) | A small tested model of the view, exclusivity and linearity rules (SPEC §5.3-§5.5) and `nonescaping` closures (§7.4): four holes in the former §5.3 rule 6 and the simpler rule that replaced it, and three gaps in the closure rules. Most of it is proved in Lean (a callee that rearranges the views behind its parameter only in part), in [proofs/](../proofs/README.md). |
| [06-model-coverage.md](06-model-coverage.md) | For reviewers: each rule of SPEC §5.3-§5.5, §5.7 and `nonescaping` closures (§7.4), whether `core.py` and the Lean checker have it, and where they differ from the text. |
| [07-dynamic-linking.md](07-dynamic-linking.md) | A design draft for dynamic libraries (SPEC §16): C and Vestra interfaces, loading, hot reload, and the four decisions made on 2026-12-27. |
| [08-package-manifest.md](08-package-manifest.md) | A design draft for the package manifest `Vestra.toml` (SPEC §13), with examples and the four decisions made on 2026-12-27. |
| [09-backend.md](09-backend.md) | The design of code generation (Phases 6 and 7): the executable IR (MIR), destruction, traps, the Tier V ABI, what Sema must export, and the steps with their exit criteria. |
| [10-fibers.md](10-fibers.md) | Fibers in code generation: the stack layout, the context switch, calls from suspending functions, stack needs and budgets, and the run tests. |
| [11-spike-backlog.md](11-spike-backlog.md) | The prioritized backlog from the VectraOS spikes of 2026-12-28: compiler bugs, diagnostics, and the requests that need the owner's decision. |
| [12-benchmarks.md](12-benchmarks.md) | Pointers to the ported `bddicken/languages` benchmarks, baseline results vs C on Apple Silicon, and codegen/profiling leads. |
| [15-math-and-text.md](15-math-and-text.md) | Integer helpers (`std.math`) and additions to `std.text` and `std.fmt`, with the compiler work they needed. |
| [16-vellum-roadmap.md](16-vellum-roadmap.md) | A draft roadmap for replacing clang and LLVM with Vestra and the Vellum backend: scope (C, not C++), stages and open decisions. |
| [17-vectraos-libraries.md](17-vectraos-libraries.md) | A draft for the owner: how VectraOS's loader and SPEC §13 fit together, what SPEC.md has to change first, and the order of building shared libraries. |
| [vellum/](vellum/README.md) | A draft design of the Vellum backend, written in Vestra: the IR, passes, code generation, assembly and linking. |

## Reference Specifications

- Language specification: [SPEC.md](../SPEC.md)
- Enforcement matrix (Sky1 hazards E01–E18, controls W1–W11, bypasses A1–A11): [ENFORCEMENT.md](../ENFORCEMENT.md)
- Conformance suite & CLI contract: [conformance/README.md](../conformance/README.md), [conformance/run.py](../conformance/run.py), [conformance/expect.tsv](../conformance/expect.tsv)

## Target Toolchain Baseline

- **Host implementation language:** Swift 6.4+ (strict concurrency checking enabled, value-oriented arena data structures, SwiftPM build).
- **Backend:** LLVM 23 (via `llvm-c` C API wrapped in a thin `CLLVM` SwiftPM system library target; supports AArch64, X86, RISC-V, ARM, and WebAssembly targets out of the box).
- **Primary targets:** macOS/Linux host (`arm64`, `x86_64`) for compiler testing, tooling, and applications; freestanding bare-metal (`aarch64-none-elf`, `riscv64-none-elf`, `x86_64-none-elf`) for kernel and driver workloads.
