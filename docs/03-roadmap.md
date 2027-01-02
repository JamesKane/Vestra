# 3. Implementation Roadmap

This roadmap sequences `vestrac` into **8 incremental phases**. A core goal is to reach a **fully green front-end conformance suite** (`VESTRAC=... python3 conformance/run.py check`) by the end of **Phase 5** before investing heavily in backend optimizations, while establishing the LLVM C API bridge in **Phase 0** so backend risks are retired on day one.

---

## 3.0 Status and handoff (2027-01-02)

**All eight phases have reached their exit criteria.** The phase descriptions below are the original plan, kept as a record. All 280 conformance programs, all 529 run tests and `swift test` pass on macOS; on `x86_64` and `aarch64` Linux all conformance programs, the run tests that apply there and `swift test` passed when they last ran in full, on 2026-12-31. VestraBSD checks and builds for its three architectures once the second definitions of `memcpy`, `memmove`, `memset` and `memcmp` in its `modules/vb_ko_rt/src/rt.vst` are removed, which has not been done in its repository. What is built, and how, is in [09-backend.md](09-backend.md) (its §9.12 is the list to trust) and [10-fibers.md](10-fibers.md).

**Latest milestone:** dynamic linking, but for replacing a library while programs run (§13.5). What a check of it against SPEC §3 to §14 left is in the table below. Vellum ([16](16-vellum-roadmap.md)) does not start until the language is feature complete.

### What is left in the compiler

| Item | State |
|---|---|
| **Stack need in debug builds** | A budget written for release needs a `stack-factor` in debug, as SPEC §12.7 intends. In release, F1 to F8 of `conformance/effects` build and run without one. R5's accepted variant needs exactly the 256 bytes that it declares, so a small change in frames could break it. |
| **Linux** | `x86_64` and `aarch64` programs link, through `zig cc` against glibc, and were first run on 2026-12-31: the bundle that `compiler/RunTests/linux_bundle.py` builds passed in Debian trixie under Apple's `container`, 346 programs on `aarch64` and 340 on `x86_64`, the latter translated by Rosetta, and the same 340 passed on an `x86_64` machine under Fedora 45. There `vestrac` also built with Swift 6.3.1 and LLVM 23.1.8, unchanged, and passed all 259 conformance programs, all 212 run tests and `swift test`. On `aarch64` Linux (Ubuntu 24.04 under `container`, from `compiler/RunTests/linux.Containerfile`) it passed all 259 conformance programs, all 210 run tests that do not need `zig`, and `swift test`. **Not done:** real `aarch64` hardware, and another C library. |
| **Other targets** | `x86_64` freestanding has not been booted. `riscv64-linux`, Windows, `arm` and `wasm32` are not built. |
| **C libraries** (§13) | Built 2026-12-31, for macOS and Linux, and tested on `aarch64` and `x86_64`. **Not met:** a symbol is not looked for only in the libraries that the manifest names, since the C and maths libraries are linked too, and ELF looks through everything loaded. **To decide:** whether a `c-library` exports the `public` functions of its dependencies; now it does not. |
| **`pie` images and `uefi` targets** (§13.2, [RFD 8](rfd/0008-pie-and-uefi.md)) | Built 2026-12-29 and booted under QEMU; not run on hardware. |
| **`@interrupt` entered by the hardware** | On `riscv64` only; refused elsewhere, as §12.3 allows. |
| **`const` parameters of other types** (§7.2) | Only integer and `StrConst` parameters can be used as values. One of type `Bool`, enum, struct, tuple or array is declared and then refused where it is read or passed on, and an `asm` `const:` takes no expression over one. |
| **Function values** (§7.3, §10) | No `static` or `const` holds one. A static method of a generic type, a named function as a fiber's body, and a `using Suspend` function bound without a written type are refused. |
| **Not yet supported**, reported as such | `Self.make` inside a walk of the fields, and a closure other than that of `Self.make` in a reflective default that runs with the program (§10); Ranges as values; `?.` on a built-in property; `clone` of an array of values that are not copied; a `some` parameter in a requirement; an index of 128 bits; a run-once closure that uses the value holding a part it moved; a closure that is `Copyable` (§7.4); `&Rng`, a bare capability, as `inout dyn`; a custom target with an unknown `os`; one `dyn` view made from another inside a tuple, Optional or generic type, or into several protocols. |
| **Compile time** (§10) | No `mutSpan` or other views, function values, calls through `dyn`, `Iterator` loops, or `as` between arrays. `derive` of a protocol with no reflective default asks the fields to conform. |
| **Internal errors** | A default argument on a protocol requirement, called through a bound, stops in LLVM emission. `Type.of` of a `fn` or `dyn` type written directly is an error type. |
| **Accepted and should not be** | `vestra check` passes `g(nil, 3)` for a `(T?, T)`, which the build then refuses; 128-bit constant arithmetic that overflows (it traps at run time); an `asm` that writes a register it does not declare, or pins a value of another width; a `where` predicate that names no parameter; some discards in an inactive `comptime if` branch.; `vestra check` passes a read off `Type.of` that the build refuses, such as a field that is not there; `Op.n(1)` as a result, for a case without a view of an `enum` declared `nonescaping`, where `.n(1)` is refused as §5.4 has it; a `where` on a type that is made only while something runs at compile time. |
| **Refused and should not be** | `[3, nil]` for a `[N]T?` whose `T` follows from it. A `linear` closure forgets that an `Optional` it captured was `nil`. A 128-bit raw value that is not written as a number. A type argument larger than 100,000 types. `Type.of(Self)` in an associated `const` of a generic type. In a default with parameters of its own, a `comptime` expression that depends on `Self` only by what is inferred, as `let t: Tag[Self] = comptime tag()`. |
| **Dynamic linking** (§13.1, §13.3–§13.5) | Specified. All five stages of [17](17-vectraos-libraries.md) §6 are built (2027-01-02): the image of a system, libraries with a Vestra interface, the check that a program starts with the libraries it was built with, thread-locals and audits across images, and images that a program opens while it runs. Each was reviewed independently. Replacing a library while programs run (§13.5) is not built. C libraries (§13) are built. |

### Before a release candidate

- **Reproducible builds.** The same source, compiler and target must give the same bytes. They did not until 2026-12-28: `static`s were made in the order of a dictionary, which differs from run to run. That is fixed, and `swift test` builds one program three times. Checked by hand then: `program` images and their `.o`, `.s`, `.bc` and printed IR from two directories on macOS, and objects for `aarch64` and `riscv64` freestanding, and `x86_64` and `aarch64` Linux and macOS. **Not checked:** two host machines, linked Linux programs, a compiler rebuilt from the same sources, and the images of §13, which were not built then. Nothing yet stops a later pass from iterating a dictionary where the order reaches the output. On macOS the signature of a program holds its file name, so compare outputs of the same name.

### What is open in the specification

- **Listed in SPEC §16:** which built-in names are reserved, and the operands of `asm`, are the newest there.
- **Not reviewed independently:** the corrections after the fourth review (`5d49c9d`), the standard protocols at compile time and the audit list (`a963fbe`), what may leave a `comptime` block (`5986e7f`), and the rules of 2026-12-28 on enums and lanes (§6.2, §11). Each of the last three reviews found a hole in memory safety, so these deserve one too. §12.7 was reviewed as a whole once, before fibers could run.
- **Feature freeze** since 2026-12-26: only corrections and removals, unless the owner agrees (SPEC §16).

### Where to start

Ask the owner which of the rows above to take next, and whether §13.5 is to be built.

### How to check the compiler

- `VESTRAC=<path> python3 conformance/run.py check` compares it with the programs in `conformance/`, and `python3 conformance/run.py lint` checks the programs themselves.
- `VESTRAC=<path> python3 RunTests/run.py`, in `compiler/`, builds and runs programs.
- `python3 compare.py <vestrac> [seeds] [first seed]`, in `experiments/calculus/`, compares it with the model on random programs. **Exit status 1 is the serious one:** the compiler accepted what the model rejects. It last ran over 4,000 seeds from 60000, at `aab6bab`: none of those, and 5 programs that only the compiler rejects, where the model is looser than the text.
- A program in `conformance/` that passes shows that the compiler agrees with the author's reading. `conformance/README.md` says which were written before a compiler could check them.

---

## 3.1 Phase Overview

```mermaid
flowchart LR
    P0["Phase 0\nScaffolding &\nCLLVM Bridge"] --> P1["Phase 1\nLexer, Parser &\nDiagnostics"]
    P1 --> P2["Phase 2\nName Resolution &\nCore Types"]
    P2 --> P3["Phase 3\nCapabilities, Protocols\n& Branding"]
    P3 --> P4["Phase 4\nLayout, comptime\n& Reflection"]
    P4 --> P5["Phase 5\nVIL & Safety Passes\n(Conformance Green)"]
    P5 --> P6["Phase 6\nMonomorphizer &\nLLVM Codegen"]
    P6 --> P7["Phase 7\nSystems, SIMD,\nBare-Metal & Audit"]
```

---

## 3.2 Detailed Phases & Exit Criteria

All phases are done; §3.0 lists what they left.

### Phase 0: Project Scaffolding & LLVM C API Bridge
**Goal:** Establish the SwiftPM multi-target workspace, diagnostics infrastructure, and a verified `CLLVM` link against Homebrew LLVM 23.

- Create `compiler/Package.swift` with targets: `VestraCore`, `VestraDiagnostics`, `VestraSyntax`, `VestraSema`, `VestraComptime`, `VestraVIL`, `CLLVM`, `VestraLLVM`, `VestraDriver`, `vestrac`.
- Wire `CLLVM/module.modulemap` and `shim.h` to `/opt/homebrew/opt/llvm/include/llvm-c` (with `pkg-config` / `llvm-config` fallback for Linux CI).
- Implement `SourceManager`, `SourceSpan`, `StringInterner`, `DiagnosticEngine`, and typed `DiagnosticTag` rendering.
- Implement `vestrac` CLI skeleton supporting `check --lib <path> <file>` so `conformance/run.py` can invoke it immediately.
- **Exit criterion:** `swift test` passes a smoke test that constructs an LLVM module (`i32 @main() { ret i32 0 }`), verifies it via `LLVMVerifyModule`, and emits an arm64 `.o` file.

### Phase 1: Lexer & Parser (`VestraSyntax`)
**Goal:** Parse the entire Vestra grammar ([SPEC.md](../SPEC.md) §3, §14) cleanly with zero ambiguity and accurate spans.

- Implement UTF-8 lexer: all 53 keywords, contextual keywords (`read`, `type`, `asm`), nested `/* */` comments, `// Safety:` trivia capture, all numeric/string/byte literals, and `hasLeadingNewline` tracking.
- Implement recursive-descent + Pratt parser:
  - §3 newline continuation rules (1–4)
  - Context-free `e[...]` bracket application
  - `[N]T?` vs `([N]T)?` type precedence
  - Block-head `{` disambiguation (`if`, `while`, `for`, `match`)
  - All declaration forms (`struct`, `enum`, `protocol`, `extension`, `func`, `const`, `static`, `derive`, `comptime {}`, `forbid`, `import`, `module`)
  - All pattern forms (literals, negative ints, bindings, struct destructuring with `..`, enum cases, tuples, or-patterns, guards)
- Add `vestrac dump-ast` for snapshot testing.
- **Exit criterion:** `vestrac dump-ast` parses **100% of files** in `conformance/model/`, `cases/`, `controls/`, `ways/`, and `extra/` (both `@ok` and `@bad` variants) with zero syntax errors.

### Phase 2: Module Loader, Name Resolution & Core Type Checker (`VestraSema`)
**Goal:** Resolve symbols across closed modules, enforce member visibility, and type-check non-generic functions, structs, enums, and control flow.

- Implement closed-module file-set tracking (`Vestra.toml` + `--lib` mode) → **enables A8 (`[closed-module]`)**.
- Two-pass unordered module declaration collection and `import` qualification.
- Enforce `private` (file-scoped), `internal`, `package`, `public` visibility on fields, methods, synthesized memberwise initializers, and struct destructuring patterns → **enables E01, E04, E05, E09, E10, A9, A10 (`[not-visible]`, `[no-member]`, `[type-mismatch]`)**.
- Bidirectional type checking:
  - Typed integer/float literals adopting expected context type (§4.1)
  - `T` → `T?` implicit wrapping (§9)
  - Exhaustive `match` checking (§6.2)
  - `throws(E)`, `try`/`try?`/`try!`, `do-catch` (§9)
- Implement `holdsByValue` (§5.8) and derived marker protocols (`Primitive`, `Trivial`, `Copyable`, `Discardable`, `Escapable`, `Sendable`) including `@asserted extension T: Sendable` (§7.3).
- Implement 6-rule `as` bit-reinterpretation check (§4.2) → **enables A1, A12 (`[invalid-cast]`)**.
- **Exit criterion:** Conformance cases E01, E04, E05, E09, E10, A1, A8, A9, A10, A12 pass under `conformance/run.py check`.

### Phase 3: Capabilities, `forbid`, Generics, Protocols & Generative Branding (`VestraSema`)
**Goal:** Complete the static type, protocol, and capability systems.

- Implement `using` capability rows, lexical `with` scoping (markers, struct caps, protocol caps), `forbid Cap` transitive checks, `@interrupt` row restrictions, and `// Safety:` comment verification → **enables E13, E18, A3, A7, A11, X1 (`[forbidden-capability]`, `[interrupt-row]`)**.
- Implement generic type parameters `[T: P]`, const generics `[const N: Int]`, and row polymorphism `[using C]` → **enables E12 (`[type-mismatch]`)**.
- Implement protocols (`[T: P]`, `some P`, `dyn P`), associated types, `@sealed`, `@retroactive`, and single-conformance coherence (§7.3).
- Implement closure capture classification (escaping by value vs. `nonescaping` by borrow) and rank-2 `[Brand]` skolemization + escape checking (§7.4) → **enables E17 (`[type-mismatch]`)**.
- Implement multi-configuration `@when` and `comptime if` type-checking (§10).
- **Exit criterion:** Conformance cases E12, E13, E17, E18, A3, A7, A11, X1 pass under `conformance/run.py check`.

### Phase 4: Target Layout Engine, `comptime` Interpreter & Reflection/Derive (`VestraComptime`)
**Goal:** Compute target-accurate layouts and execute pure `comptime` code, assertions, reflection, and `derive`.

- Implement `TargetLayout` engine supporting default field reordering, `@repr(C)`, `@repr(packed)`, `@repr(align(N))`, `@repr(union)`, `@bits(N)`, and `Ptr[T]?` 1-word niche (§6.3, §9).
- Implement sandboxed `comptime` interpreter:
  - Target-width trapping integer arithmetic, software IEEE-754 floats, arrays, structs, loops, `comptime func` calls.
  - Configurable step budget (default 1,000,000 steps).
  - `comptime { assert(...) }` diagnostics (`[comptime-assert]`) → **enables E11, E15**.
- Implement `Type.of(T)` reflection (12-case `.kind`, `.fields`, `.cases`, `.element`, `.count`, `.size`, `.alignment`) → **enables E14 (`[comptime-assert]`)**.
- Implement `derive(P) for T` with field-visibility checks, `Clone` ban on `unique`/`linear`, and reflective `self[f]` / `Self.make` expansion (§10).
- **Exit criterion:** Conformance cases E11, E14, E15 pass; layout unit tests match C ABI sizes/offsets for `aarch64` and `x86_64`.

### Phase 5: VIL & Ownership / Linearity / Exclusivity / View Safety Passes (`VestraVIL`)
**Goal:** Enforce every flow-sensitive memory and resource safety guarantee in [SPEC.md](../SPEC.md) §5 and §9.1.

- Lower `TypedAST` to CFG-based `VILFunction` (with `vestrac dump-vil` for snapshot tests).
- **Pass 1:** Definite initialization, partial moves, `var` re-initialization, loop-head invariants, and `Optional` known-`nil` tracking (§5.7) → **enables E02, E03, E08, E16, W1, W2, W7, A2 (`[use-after-move]`, `[copy-of-move-only]`)**.
- **Pass 2:** Linear resource consumption across all exit paths (`return`, `break`, `continue`, `throw`, `try`), consuming `for x in sink table`, and `Optional[Linear]` slot rules (§5.5) → **enables E07, W3, W4, W5, A4, A5, A13, A14, X3 (`[linear-not-consumed]`)**.
- **Pass 3:** Transitive Law of Exclusivity, left-to-right call argument borrow lifetimes, `MutSpan` read-downgrade, `MutSpan.split`/`chunks`, and `nonescaping` closure borrows (§5.3, §5.6) → **enables W6, W9, W10, W11, A6 (`[exclusivity]`)**.
- **Pass 4:** `nonescaping` view bound inference, backward liveness last-use release, and escape checks (§5.4) → **enables E06, W8 (`[moved-while-borrowed]`)**.
- **Pass 5:** `@nopanic` verification (§9.1) and deterministic reverse-order `deinit` lowering with conditional drop flags.
- **Milestone / Exit criterion:** `VESTRAC=.build/debug/vestrac python3 conformance/run.py check` passes all E01–E18, W1–W11, A1–A14, and X1–X3 (subject to any remaining spec adjustments noted in §3.3).

### Phase 6: Monomorphization & Core LLVM IR Backend (`VestraLLVM`)
**Goal:** Compile real Vestra programs to native executables on macOS (`arm64`) and Linux (`x86_64`/`aarch64`).

- Implement monomorphizer over concrete `(TypeArgs, ConstArgs, CapabilityRow)` tuples, executing generic `comptime { assert(...) }` on every instantiation (§10).
- Implement Tier V and Tier C ABI lowering (§13): zero-sized capability erasure, hidden capability parameters, `Result[T, E]` returns, `read`/`inout`/`sink` parameter passing, `Ptr[T]?` niche.
- Implement VIL → LLVM IR codegen via `CLLVM`:
  - Trapping arithmetic (`llvm.{s,u}{add,sub,mul}.with.overflow`), div-by-zero & shift-range checks, wrapping `&+`/`&-`/`&*`
  - Bounds-checked array/span indexing
  - Control flow, `match` lowering, closures (capture structs + function pointers), `dyn P` witness tables
  - `deinit` calls, `@panic_handler` linkage (exactly one in every program, its own or the one the manifest's `panic` chooses; zero or two is a link error)
  - `@extern("C")` FFI calls and exports
- Wire LLVM 23 pass pipeline (`O0`–`O3`, `Oz`) and object emission (`.o`, `.ll`, `.bc`, `.s`) + system linker invocation.
- **Milestone / Exit criterion:** End-to-end compile-and-execute test suite runs native Vestra binaries covering structs, enums, generics, closures, `throws(E)`, `linear` resource cleanup, `deinit` order, `dyn P`, and C FFI interop.

### Phase 7: Systems Primitives, SIMD, Bare-Metal & Audit Tooling
**Goal:** Deliver full OS/kernel readiness and developer tooling.

- **SIMD `[N]T` (§11):** Lower numeric vector operations (`&+`, `&-`, `&*`, float ops, comparisons, `select`, `.sum`/`.min`/`.max`, `shuffle`) to LLVM vector IR.
- **Atomics & Volatile (§12.2):** Lower `Atomic[T]` ops with compile-time lock-free validation and ordering checks; lower `volatileLoad`/`volatileStore` to exact-width volatile LLVM instructions.
- **Bare-Metal & Linkage (§12.3):** `@noinit static`, `addr(decl)`, `@section`, `@symbol`, `@weak`, `@visibility`, `@naked`, `@interrupt`, and inline `asm` with target register validation.
- **Audit CLI (`vestrac audit`):** Implement `--unsafe`, `--capabilities`, `--asm`, and `--linkage` reporters.
- **Milestone / Exit criterion:** Cross-compile a freestanding `aarch64-none-elf` kernel/driver fixture (using MMIO, `@interrupt`, `@panic_handler`, `@noinit static`, and `forbid RawMemory, Mmio, Asm, Extern` driver modules) and boot-test it in QEMU; verify zero-overhead disassembly for typestate/capability wrappers.

---

## 3.3 Spec Coordination & Risk Register

The items that were waiting for the specification are settled: the package manifest (§13.2), pointer operations (§12.1), alignment under `as` (§4.2), and `Sendable` against `Shareable` (§7.3). These risks remain:

| Risk | Affected Compiler Component | Mitigation / Isolation Strategy |
|---|---|---|
| **LLVM C API version drift** | `CLLVM` / `VestraLLVM` | All `LLVM*` C calls live strictly inside `VestraLLVM`; no LLVM types leak into `VestraVIL` or `VestraSema`. |
| **Swift ARC overhead in compiler passes** | `VestraSyntax` / `VestraSema` / `VestraVIL` | Arena-backed `ContiguousArray` storage with `UInt32` IDs avoids class retain/release traffic from Phase 1 onward. |

---

## 3.4 Verification & Testing Strategy

1. **Unit & Snapshot Tests (`swift test`):**
   - `VestraSyntaxTests`: lexer edge cases (nested comments, newline rules, contextual keywords), parser AST snapshots.
   - `VestraSemaTests`: visibility matrix, bidirectional literals, `as` 6-rule cases, coherence, rank-2 branding, `forbid` rules.
   - `VestraComptimeTests`: target-width overflow, step budget exhaustion, `Type.of(T)` reflection walks, `derive` expansion.
   - `VestraVILTests`: VIL CFG snapshots + targeted tests for partial moves, drop flags, known-`nil`, linear exits, exclusivity, `nonescaping` last-use release, and `@nopanic`.
   - `VestraLLVMTests`: LLVM IR (`FileCheck`-style) assertions for Tier V ABI zero-cost erasure, trapping arithmetic, SIMD, atomics, volatile MMIO, and linkage attributes.
2. **Conformance Gate:** `VESTRAC=... python3 conformance/run.py check` runs in CI on every commit from Phase 2 onward, tracking progress across all cases in `expect.tsv`.
3. **Execution & Bare-Metal Tests:** Host arm64 compile-and-run tests in Phase 6; `aarch64-none-elf` / `riscv64-none-elf` cross-compilation and QEMU boot tests in Phase 7.

---

## 3.5 Spikes

Ideas to try. S1–S6 come from a review of the Blood language (2026-12-27). None is committed work, and none needs a change to [SPEC.md](../SPEC.md). They are not tied to a phase.

| Spike | What to try | What it should answer |
|---|---|---|
| **S1. Error lines in conformance** | Record the expected error line of each rejected case, and have `conformance/run.py` check it with the tag. | Is any case rejected for the wrong reason? On 2026-12-27, on `compiler-effects`, 105 of 137 rejections were on a `@bad` line. |
| **S2. Fuzz `vestrac` against the model** | Print the random programs of `experiments/calculus/` as Vestra, and run them through the model and `vestrac`. | Does the compiler accept a program that gets the interpreter stuck, or disagree with the model elsewhere? Only what the model covers is tested. **Done in part (2026-12-27):** `experiments/calculus/compare.py`, for plain programs, closures, errors, arrays, and errors mixed with temporaries. Some programs cannot be printed yet and are skipped, most of them about arrays. |
| **S3. One table of diagnostics** | Generate a page of codes, causes and fixes from `DiagnosticTag`, with a test that it is current. Try machine-readable diagnostics with file and line. | Can the table have one home, and can `run.py` use the machine-readable form? |
| **S4. Library naming guide** | A short non-normative page: what `as`, `to` and `into` promise, how absence differs from failure, one word for one meaning. | Do the names already in the specification fit one set of rules? To be done before the standard library is written. |
| **S5. Defaults and their costs** | A page listing what the standard library picks when the program does not say. First case: maps hash with a random seed unless a fixed hash is asked for. | Which defaults put safety first, and what does each cost? |
| **S6. Property tests and model checking** | A library that shrinks failing inputs, prints a replay token and explores the states of a model, with fakes bound by `with`. A `test` declaration is not part of it (SPEC §16). | Is this possible as ordinary library code? Code generation, which it needs, now exists. |
| **S7. Unattended compiler fixing** | After S2: a loop in which the fuzzer finds and shrinks a disagreement, an agent fixes the compiler, and the fix is kept only if conformance, the unit tests and freshly generated programs pass. The loop may not edit the specification, the model or the expected results; a disagreement that points at one of those goes to a person. | Does the compiler improve on unseen programs without a person steering each fix, or only on the programs it is scored against? |
