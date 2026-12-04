# 1. Compiler Architecture

## 1.1 Design Goals & Invariants

The Vestra 2 compiler (`vestrac`) is designed around the language's organizing rule (*"Everything that matters is in the signature. Nothing that matters is hidden."*) and its dual mission of **bare-metal systems** and **high-performance applications** with no dialect split:

1. **Soundness-first front-end:** Every compile-time safety guarantee in [SPEC.md](../SPEC.md) §15 — affine moves, linear consumption, transitive Law of Exclusivity, `nonescaping` view bounds, visibility-gated `as` casts, `forbid Cap` isolation, `@nopanic`, and rank-2 generative branding — is verified in dedicated, auditable front-end and mid-end passes before any code is lowered to LLVM IR.
2. **Zero-cost abstraction preservation:** Marker capabilities (`RawMemory`, `Mmio`, `Asm`, `Extern`), zero-sized struct capabilities, phantom `[Brand]` parameters, and typestate wrappers must erase completely during lowering so the generated LLVM IR matches hand-written C/assembly.
3. **Host-independent `comptime`:** Compile-time evaluation computes with the **target's** pointer width, integer widths, layout rules, and IEEE-754 float semantics, bounded by a deterministic step budget.
4. **Fast, predictable builds in Swift:** Compiler IRs use typed integer handles (`NodeID`, `TypeID`, `SymbolID`, `BlockID`) backed by flat `ContiguousArray` arenas rather than deep ARC-managed reference graphs. This keeps memory locality high, eliminates retain/release churn, and makes structural hashing and pass isolation trivial.
5. **First-class auditability & conformance:** The same front-end pipeline powers `vestrac check` (the conformance suite contract), `vestrac build`, and `vestrac audit` (`--unsafe`, `--capabilities`, `--asm`, `--linkage`).

---

## 1.2 End-to-End Compilation Pipeline

```mermaid
flowchart TD
    SRC["Source Files (.vst) + Manifest (Vestra.toml)"] --> DRV["Driver & Module Loader"]
    DRV --> LEX["Lexer (UTF-8, Nested Comments, Newline Rules)"]
    LEX --> PARSE["Parser (Recursive Descent + Pratt) -> AST"]
    PARSE --> RES["Name Resolution & Closed-Module Visibility"]
    RES --> SEMA["Type Checker, Protocol Coherence & Rank-2 Branding"]
    SEMA --> CAP["Capability Row, with & forbid Checker"]
    CAP --> CT["Target Layout Engine & comptime Interpreter / Derive"]
    CT --> VILGEN["VIL Lowering (AST + Types -> CFG-based VIL)"]
    VILGEN --> VILPASS["VIL Safety Passes:\n1. Init / Partial Move / Known-nil\n2. Linear Consumption\n3. Transitive Exclusivity\n4. nonescaping View Bounds\n5. @nopanic & Reverse deinit"]
    VILPASS --> AUDIT["Audit / Check Exit Point\n(vestrac check & vestrac audit)"]
    VILPASS --> MONO["Monomorphization & Per-Instantiation comptime Asserts"]
    MONO --> LLVMGEN["LLVM IR Lowering (Tier V / Tier C ABI)"]
    LLVMGEN --> LLVMOPT["LLVM Pass Pipeline (O0..O3 / Oz)"]
    LLVMOPT --> EMIT["TargetMachine Emission (.o / .ll / .bc / .s)"]
    EMIT --> LINK["Linker (ld / lld) -> Binary / Kernel ELF"]
```

### Stage Responsibilities at a Glance

| Stage | Input | Output | Key Invariants Enforced |
|---|---|---|---|
| **Driver & Loader** | CLI args, manifest, `--lib` files | Module graph, `TargetConfig`, `CfgEnv` | Closed module file membership (§6.1, A8); `forbid` declarations. |
| **Lexer & Parser** | UTF-8 source buffer | Immutable `AST` + trivia (`// Safety:` comments) | Newline continuation (§3), contextual keywords, `[N]T?` precedence (§14). |
| **Name Resolution** | Module ASTs | Resolved `SymbolTable` & `ResolutionMap` | Unordered module decls, `private`/`internal`/`package`/`public`, `e[...]` disambiguation. |
| **Type & Protocol Checker** | Resolved AST | `TypedAST` + interned `TypeTable` | Bidirectional literal typing, marker derivation (§5.8, §7.3), `as` 6-rule check (§4.2), `@sealed`/`@retroactive` coherence, `[Brand]` skolemization (§7.4), multi-cfg `@when` checking (§10). |
| **Capability Checker** | `TypedAST` | Verified capability rows & `with` bindings | `using` satisfaction, row polymorphism, `forbid Cap` transitive ban (§8.4), `@interrupt` restrictions (§8.2), `// Safety:` comment presence (§12.1). |
| **Layout & `comptime`** | `TypedAST` + `TargetDataLayout` | Constant values, `Type` reflection metadata, expanded `derive`s | `@repr`/`@bits` layout, `comptime { assert(...) }`, step budget, software IEEE-754, `derive` visibility (§10). |
| **VIL Lowering & Safety Passes** | `TypedAST` | Verified `VILModule` (CFG) | Definite init, partial moves, known-`nil` (§5.7), linear consumption (§5.5), transitive exclusivity (§5.3, §5.6), `nonescaping` bounds & clean release (§5.4), `@nopanic` (§9.1), reverse `deinit` drop flags. |
| **Monomorphization** | Verified `VILModule` | Concrete `VILModule` | Full specialization of generics, const generics, and row parameters; re-runs generic `comptime { assert(...) }` per instantiation (§10). |
| **LLVM Backend** | Concrete `VILModule` | `LLVMModuleRef` → `.o` / `.ll` / `.bc` | Tier V & Tier C ABIs (§13), trapping arithmetic, bounds checks, SIMD, atomics, volatile MMIO, inline `asm`, linkage attributes (§12.3). |

---

## 1.3 Key Architectural Decisions

### Decision 1: Dedicated Mid-Level IR — VIL (Vestra Intermediate Language)

Lowering directly from a typed AST to LLVM IR is untenable for Vestra 2 because five core language guarantees are **control-flow-sensitive** over **places** (locals, fields, constant-indexed array elements):

1. **Initialization, partial moves, and known-`nil` (§5.7):** Moving a field out of a `var` struct, reassigning it on one branch, or proving an `Optional[Linear]` is `nil` across `if`/`while`/`match` joins requires a real Control-Flow Graph (CFG) with explicit basic blocks and edges (including `try` error edges and `break`/`continue`/`return` edges).
2. **Linear resource consumption (§5.5):** Checking that every `linear` value is transferred, destructured, or proven `nil` on every non-panicking exit path — with no implicit drop — is a clean forward dataflow problem on a CFG, and error-prone on an AST.
3. **Transitive Law of Exclusivity (§5.3, §5.6):** Left-to-right argument evaluation where each argument's borrow lasts until the call returns, plus `MutSpan` read-downgrading and `nonescaping` closure borrows, maps cleanly onto explicit `begin_borrow` / `end_borrow` instructions in a CFG.
4. **Non-escapable view bounds and clean release (§5.4):** Determining the exact last-use point of a `nonescaping` view so that its source binding (e.g., a `Lease`) becomes unborrowed and consumable (`retire(lease)`) requires backward liveness analysis on the CFG.
5. **Deterministic reverse-order `deinit` with drop flags (§5.5, §5.7):** Synthesizing hidden boolean drop flags when a value with `deinit` is moved on only one branch of an `if` is trivial on a CFG before LLVM lowering.

**VIL** (inspired by Swift SIL and Rust MIR, but dramatically smaller because Vestra has no ARC, no unwinding, no inheritance, and no surface references) solves all five in one representation.

### Decision 2: Arena-Allocated Value Types in Swift

Swift's ARC can become a bottleneck in compilers that model AST nodes and types as `final class` trees. Instead, `vestrac` uses:

- **Typed 32-bit indices:** `struct ExprID: Hashable { let rawValue: UInt32 }`, `TypeID`, `SymbolID`, `VILValueID`, `BlockID`.
- **Flat arenas:** `ContiguousArray<ExprNode>`, `ContiguousArray<TypeData>`, etc., stored in module/compilation contexts.
- **Side tables for pass outputs:** Rather than mutating AST nodes across passes, each pass produces a dense side table indexed by `ExprID`/`DeclID` (e.g., `exprTypes: [TypeID]`, `resolutions: [SymbolID]`). This keeps the AST immutable after parsing and makes multi-configuration `@when` type-checking clean.
- **String interning:** A `StringInterner` maps every identifier and string literal to a `SymNameID` (`UInt32`) for O(1) equality and hashing.

### Decision 3: Direct LLVM C API Integration (`CLLVM`)

We interface with LLVM 23 via its stable C API (`llvm-c/Core.h`, `Target.h`, `TargetMachine.h`, `Transforms/PassBuilder.h`, `Analysis.h`, `BitWriter.h`) exposed to Swift through a system library target (`CLLVM`):

- **Why `llvm-c` over emitting textual `.ll`?**
  - **Exact target layout:** We query `LLVMTargetDataRef` (`LLVMABISizeOfType`, `LLVMABIAlignmentOfType`, `LLVMOffsetOfElement`) so `Type.of(T).size`, `.alignment`, `@repr(C)`, and `as` bit-cast validation are guaranteed to agree with the backend.
  - **In-process optimization & object emission:** No shelling out to `opt`/`llc`; `LLVMRunPasses` and `LLVMTargetMachineEmitToFile` emit `.o` directly, while `LLVMPrintModuleToFile` still provides `--emit=llvm-ir` for debugging and snapshot tests.
  - **Stability:** The LLVM C API avoids C++ ABI fragility across Swift/Clang versions while covering everything Vestra needs (including opaque pointers, `LLVMBuildAtomicRMW`, `LLVMBuildAtomicCmpXchg`, `LLVMGetInlineAsm`, volatile loads/stores, overflow intrinsics, and debug info via `DIBuilder`).

### Decision 4: Generic Checking Before Monomorphization, Assertions At Monomorphization

- Generic bodies are **type-checked and VIL-verified once** against their declared bounds (`T` defaults to linear + `nonescaping` unless `Discardable`/`Escapable` is written, §5.5). This catches generic bugs early and independently of callers, matching Vestra's "everything in the signature" rule.
- **Monomorphization** runs *after* VIL safety passes, cloning verified VIL functions for each concrete `(type args, const args, capability row)` tuple.
- During monomorphization, any `comptime { assert(...) }` inside a generic body or over a `const` generic is evaluated for **every** instantiation (§10), even if the function is later dead-code-eliminated by LLVM.

### Decision 5: Multi-Configuration `@when` Checking

Per [SPEC.md](../SPEC.md) §10, every `@when(predicate)` and `comptime if` branch is parsed, name-resolved, and type-checked against **its own configuration**, while only the active branch is lowered to VIL/LLVM.

- The name resolver and type checker maintain a `CfgPredicate` stack representing the active branch assumptions.
- Symbol lookup filters declarations by compatibility with the current branch's `CfgPredicate`.
- Inline `asm` template register validation and layout-dependent `comptime` assertions are deferred for inactive branches, exactly as specified in §10.

---

## 1.4 SwiftPM Package & Module Layout

```text
compiler/
├── Package.swift
├── Sources/
│   ├── CLLVM/                      # System library target wrapping llvm-c headers + pkg-config
│   │   ├── module.modulemap
│   │   └── shim.h
│   ├── VestraCore/                 # SourceManager, SourceSpan, StringInterner, Arena, TargetConfig, CfgEnv
│   ├── VestraDiagnostics/          # Diagnostic, DiagnosticTag, DiagnosticEngine, terminal/JSON renderers
│   ├── VestraSyntax/               # Token, Lexer, AST nodes, Parser, Trivia (// Safety: comments)
│   ├── VestraSema/                 # SymbolTable, NameResolver, TypeTable, TypeChecker, ProtocolCoherence,
│   │                               # BrandChecker, CapabilityChecker, LayoutEngine
│   ├── VestraComptime/             # ComptimeValue, Bytecode/Tree Evaluator, SoftFloat, TypeReflection, DeriveExpander
│   ├── VestraVIL/                  # VIL IR types, AST->VIL lowering, Init/Move/KnownNil, Linearity,
│   │                               # Exclusivity, Nonescaping, NoPanic, DropFlag/Deinit, Monomorphizer
│   ├── VestraLLVM/                 # Safe Swift wrapper over CLLVM, ABILowering, VIL->LLVM IR,
│   │                               # TargetMachine, PassPipeline, ObjectEmitter
│   ├── VestraDriver/               # Manifest parser (Vestra.toml), ModuleGraph, CLI pipeline orchestration,
│   │                               # Audit collectors (--unsafe, --capabilities, --asm, --linkage)
│   └── vestrac/                    # Executable entry point (`vestrac check|build|audit|dump-ast|dump-vil|dump-ir`)
└── Tests/
    ├── VestraSyntaxTests/
    ├── VestraSemaTests/
    ├── VestraComptimeTests/
    ├── VestraVILTests/
    ├── VestraLLVMTests/
    └── VestraIntegrationTests/     # Invokes conformance/run.py + end-to-end compile-and-run tests
```

### Module Dependency DAG

```mermaid
flowchart LR
    Core[VestraCore]
    Diag[VestraDiagnostics]
    Syn[VestraSyntax]
    Sema[VestraSema]
    CT[VestraComptime]
    VIL[VestraVIL]
    CLLVM[CLLVM]
    LLVM[VestraLLVM]
    Drv[VestraDriver]
    CLI[vestrac]

    Diag --> Core
    Syn --> Core
    Syn --> Diag
    Sema --> Syn
    CT --> Sema
    VIL --> Sema
    VIL --> CT
    LLVM --> VIL
    LLVM --> CLLVM
    Drv --> VIL
    Drv --> LLVM
    CLI --> Drv
```

Keeping `VestraSema`, `VestraComptime`, and `VestraVIL` completely free of `CLLVM` dependencies ensures fast incremental Swift builds and allows running all front-end unit tests without linking LLVM (only `VestraLLVM` and `VestraDriver` link `libLLVM`). Layout queries in `VestraSema` depend on a `TargetLayout` value type in `VestraCore` (pointer width, ABI alignments, endianness) that is verified against LLVM's `DataLayout` in `VestraLLVM`.

---

## 1.5 Conformance Suite & Diagnostic Contract

The conformance runner ([conformance/run.py](../conformance/run.py)) invokes:

```bash
$VESTRAC check --lib model/model.vst --lib model/wire.vst path/to/driver.vst
```

and judges rejections by matching stable bracketed diagnostic tags (`[<tag>]`) from [conformance/expect.tsv](../conformance/expect.tsv):

- `[not-visible]`, `[use-after-move]`, `[no-member]`, `[moved-while-borrowed]`, `[linear-not-consumed]`, `[type-mismatch]`, `[comptime-assert]`, `[forbidden-capability]`, `[invalid-cast]`, `[copy-of-move-only]`, `[exclusivity]`, `[closed-module]`, `[interrupt-row]`.

`VestraDiagnostics` treats these tags as a **first-class typed enum** (`DiagnosticTag`) attached to every `Diagnostic`, rendered consistently as:

```text
error[use-after-move]: use of moved value `g`
  --> driver.vst:10:15
   |
 8 |     model.give(g)
   |                - value moved here (passed to `sink` parameter)
10 |     model.give(g)
   |                ^ used here after move
```

This satisfies both human ergonomics and exact machine-checkable conformance scoring.
