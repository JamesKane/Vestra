# Vellum

Vellum is the backend that, with Vestra, is to replace clang and LLVM. It is written in Vestra and lives in this repository. **These documents are a draft of 2026-12-31. Nothing is built.** The stages and the open decisions are in [the roadmap](../16-vellum-roadmap.md). "SPEC §n" is a section of [SPEC.md](../../SPEC.md).

| Document | Contents |
|---|---|
| [ir.md](ir.md) | The intermediate representation: types, values, instructions, functions, modules |
| [passes.md](passes.md) | Passes and analyses, the verifier, optimization, debug information |
| [codegen.md](codegen.md) | Legalization to machine code, registers, ABIs, fibers, targets |
| [objects.md](objects.md) | Inline assembly, the assembler, object files, the archiver and the linker |

## Frontends

```text
Vestra source ──► MIR ──┐
                        ├──► Vellum IR ──► passes ──► machine code ──► object ──► image
C source ───────────────┘
```

A frontend computes every layout, classifies aggregates for the ABI, makes destruction and error edges explicit, and hands over scalar operations on memory. Vellum knows no source language. The test for a new feature is whether it can be stated without naming one.

The ABI classifiers (`aapcs64`, `sysv64`, `win64`, `riscv64`) are one module that both frontends use, so that Vestra and C agree on every call between them.

## Principles

- **Values in arrays, named by small ids.** No structure points at another.
- **No shared mutable state.** A pass owns what it changes (`inout`) and reads the rest (`read`). There is no interner to lock and no cache to share.
- **Exhaustive `match`, no `default`,** over instructions, so that a new one does not compile until every pass has said what it does with it.
- **Deterministic output.** The same input gives the same bytes. No iteration order of a hash map reaches the output, and nothing records a time or an absolute path.
- **Wrong input is a diagnostic,** and what is not built is reported as such. Neither ever becomes wrong code.

## What was left out, and why

| Left out | Why |
|---|---|
| Exceptions and unwinding | Neither Vestra nor C has them |
| Coroutine splitting | Vestra has fibers, and C has no coroutines |
| COMDAT and other C++ linkage | C++ is out of scope |
| Struct and array types in the IR | Both frontends compute layout, as MIR does today |
| Field reordering, niche packing | A frontend's choice |
| Poison and no-wrap flags | Vestra emits none. Added for C only if stage 6 measurements ask for them |
| Scalable vectors | No target in scope uses them |
| Loop vectorization | Deferred until release quality shows a need |
| Parallel compilation | `std` has no threads. Functions are kept independent, so it can be added |

## Checked against the compiler

The declarations in these documents, apart from fragments marked as notation, type-checked with `vestrac check` on 2026-12-31. They have not been built into a program.
