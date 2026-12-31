# 16. Vellum roadmap: replacing clang and LLVM

**Draft of 2026-12-31, not yet approved.** It revises `vellum-roadmap.md` of the original Vestra project (`Vestra-Lang/compiler/design/`). The IR design it builds on is `vellum-design.md` there; `vellum.md` is an earlier revision. "SPEC §n" is a section of [SPEC.md](../SPEC.md). Nothing here changes the specification, and nothing here is built.

## 16.1 Goal and scope

Vestra and Vellum replace the clang and LLVM stack in full. Vellum follows once Vestra has been dogfooded.

**In:** a compiler for C (not C++), a preprocessor, the optimizer and code generator, an assembler, an archiver, a linker, and the runtime helpers.

**Out:** C++, for now and possibly for good. Also out until asked for: a debugger, `clang-format` and `clang-tidy`, `wasm32`, 32-bit Arm, PowerPC and Windows applications.

## 16.2 What has changed since the old roadmap

| The old roadmap | Now |
|---|---|
| Vestra is the only real frontend | C is a second frontend. Vellum IR is where the two meet |
| Vellum is written in Rust | Proposed: written in Vestra, as the second large dogfood |
| The proof is Vellum compiling the Vestra compiler to a fixpoint | That needs a compiler written in Vestra, which does not exist. It is stage 0 below |
| The assembler and linker are details or missing | Each is a stage |
| Coroutines are lowered before Vellum | There are none. Vestra has fibers (SPEC §12.7), which put requirements on the backend (§16.5) |
| No PE/COFF target | UEFI is built and links with `lld-link` |
| Debug information is threaded from the start | Still right for Vellum. `vestrac` emits none today |

## 16.3 What has to be replaced

| Used today | By | Replaced in |
|---|---|---|
| LLVM through `llvm-c` (`VestraLLVM`) | `vestrac` | stages 1, 2 and 6 |
| LLVM's assembler, for `asm`, module `asm` and the fiber switch | `vestrac` | stage 3 |
| `clang` | VectraOS | stage 5 |
| `ld.lld`, `lld-link` | `vestrac`, VectraOS | stage 4 |
| `llvm-ar`, `llvm-readelf` | VectraOS | stage 3 |
| compiler-rt | VectraOS | stage 5 |
| AddressSanitizer, UBSan, libFuzzer | VectraOS host tests | open (§16.7) |
| `cc`, `zig cc` | linking hosted programs | stage 4, in part (§16.7) |

**VectraOS is the C test.** On 2026-12-31 its tracked files hold about 83,000 lines of C and headers and two assembly files of about 600 lines. It builds for `aarch64` and `x86_64`, freestanding ELF and UEFI. It uses inline `__asm__`, `_Atomic`, `_Thread_local`, `[[gnu::...]]` and `__attribute__` (among them `constructor`, `cleanup`, `section`, `packed`), a few `__builtin_` functions, assembler macros and a linker script.

**VectraOS may stop being C.** A Vestra implementation is in progress, and VectraOS may move to it officially, on a stack of Vestra and Vellum only. That implementation is a compact replica of milestones 1 to 3 on `aarch64`, about 6,700 lines, with no C or assembly files. It is not yet a decision. If VectraOS moves:

- It becomes the main dogfood for Vestra, with the port of `vestrac`, and the main test for Vellum's freestanding targets (stages 1 to 4).
- Stage 5 stays in scope, since Vellum replaces clang, but no first-party code depends on it. It needs another test corpus, and stage 6 need not wait for it: LLVM can leave `vestrac` first.
- The sanitizer question (§16.7) goes away for VectraOS, as far as its host tests and fuzzing move to Vestra too.
- `x86_64`, UEFI and the linker script matter as much as VectraOS in Vestra comes to need them.

## 16.4 Stages

Each stage keeps what came before working. No stage is dated or sized: the old estimates were for a different scope and are not carried over.

### Stage 0: the Vestra compiler in Vestra

Port `vestrac`, still on LLVM through `@extern("C")`.

**Done when:** the Vestra compiler builds itself, the second and third generations are byte for byte the same, and the conformance suite and run tests pass with it.

What the port finds missing in the language or `std` goes to the owner, since features are frozen.

### Stage 1: Vellum on `aarch64`, debug builds

The IR, its verifier and textual form, lowering from MIR, instruction selection, a simple register allocator, the ABIs. Vellum **writes assembly text** and an external assembler makes the object, so that `asm` blocks and the fiber switch work from the start. No optimizer.

**Done when:** every run test that applies to `aarch64` passes under both backends, on macOS and freestanding.

### Stage 2: self-hosting on Vellum, and `x86_64`

The second architecture. Fibers (§16.5). Line tables, then variables. A first set of optimizations: promotion of stack slots to values, SROA over byte offsets (MIR values are byte arrays, docs/09 §9.6), dead code, simplification of the control flow graph.

**Done when:** the compiler built by Vellum reaches the stage 0 fixpoint, and the run tests and `conformance/effects` pass on both architectures.

### Stage 3: assembler and object files

Assemblers for `aarch64` and `x86_64` with the syntax SPEC §12.3 promises: the target assembler's register names, numeric labels, Intel syntax and `.att_syntax`, `sym` and `const` operands, module-level `asm`. Also the directives and macros that VectraOS uses. ELF, Mach-O and COFF writers, an archiver and a symbol reader.

**Done when:** for every instruction in the tests and in VectraOS, the bytes match those of LLVM's assembler, or the difference is another correct encoding. No external assembler is run.

### Stage 4: linker

ELF first, with linker scripts and `pie` relative relocations (SPEC §13.2), then PE/COFF for UEFI. It solves the stack need constants of docs/10 §5.4 itself, which today takes a second object.

**Done when:** every freestanding and UEFI image of both projects links and boots under QEMU without `lld`.

### Stage 5: C

A preprocessor and a C23 frontend, written in Vestra, lowering to Vellum IR and not through MIR. GNU inline assembly, `_BitInt`, atomics, thread-locals, variadic definitions, bitfields, variable-length arrays, `setjmp`, and the GNU attributes and builtins in use. Freestanding headers and the runtime helpers.

The supported dialect is **C23 plus the extensions that VectraOS and the chosen C libraries use**, listed in a document and grown from there. An extension that is not on the list is an error, never ignored.

**Done when:** VectraOS builds with no LLVM tool, its tests pass, and its images boot. Differential tests against clang run on generated programs.

The frontend does not depend on stages 3 and 4 and can be started beside them.

### Stage 6: quality, the other targets, and removal

Register allocation and optimizations until release builds are acceptable. `riscv64`. Then LLVM is removed.

**Done when:** every target built today (`aarch64`, `x86_64` and `riscv64`, hosted and freestanding, as far as each is built now) passes without LLVM, and release performance on [the benchmarks](12-benchmarks.md) and on VectraOS is within a limit the owner sets before the stage starts.

## 16.5 Changes the IR design needs

**Add:**

- **Fibers.** What docs/10 gets from LLVM by workaround becomes a stated rule: a frame size reported for each function; no inlining, outlining, tail call or frame realignment in a suspending function; storage that no pass may split or share; ordinary calls made on the worker stack; thread-local addresses never kept across a suspension; need constants resolved at link.
- **Assembly, objects and linking.** Chapters for stages 3 and 4.
- **An 80-bit float type,** for C's `long double` on `x86_64`. VectraOS does not use it today, so it can wait for a C library that does.
- **Target controls:** processor and feature tables of our own (`cpu` in the manifest is now "a processor LLVM names", docs/08), no floating-point registers (`@nofp`, `-mgeneral-regs-only`), no red zone, stack probes.
- **Floating-point contraction** as a setting: never in Vestra (SPEC §11), as C allows in C.

**Remove or defer:**

- Exception handling (§11 of the design) and coroutine splitting (§14).
- COMDAT and the parts of §13 that only C++ needs. Weak symbols, aliases, sections and constructors stay.
- Loop vectorization, until release quality in stage 6 shows that it is needed.
- Native struct layout (§7.1). Both frontends compute layout and hand it over.

**Keep,** though Vestra alone would not need it: arbitrary-width integers (`_BitInt`), computed goto, variadic definitions.

The design's arenas and integer ids are expected to suit Vestra, which has no references. Stage 1 is where that is found out.

## 16.6 Risks

| Risk | What limits it |
|---|---|
| Register allocation and instruction selection are specialist work | A simple allocator first; LLVM as the reference until stage 6 |
| A wrong encoding or relocation shows up as a fault far away | Byte comparison with LLVM's tools for as long as they are there |
| C has no clear end once "what clang accepts" is the measure | The listed dialect of stage 5 |
| Dogfooding stalls on missing language features under the freeze | Found in stage 0, before Vellum depends on them |
| Two backends drift while both are maintained | Every run test runs under both from stage 1 |
| A compiler written in its own language needs a seed | Decided before the Swift compiler is retired (§16.7) |

## 16.7 For the owner to decide

1. **What "dogfooded" requires.** Proposed: the stage 0 fixpoint.
2. **The bootstrap seed** once the Swift compiler is retired: keep it in step, or keep a built compiler as the seed.
3. **Sanitizers and fuzzing.** VectraOS host tests use them. Replacing them is real work that no stage covers; the choice is to build them, or to keep clang for host tests only.
4. **macOS.** Whether hosted macOS programs must link without Apple's linker, and use Apple's SDK headers, which expect clang.
5. **Where Vellum lives:** this repository or its own, since C users need it without Vestra.
6. **Whether VectraOS moves to Vestra** (§16.3), which sets how urgent stage 5 is.
