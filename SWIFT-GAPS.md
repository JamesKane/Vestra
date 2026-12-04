# Embedded Swift's gaps, and what Vestra 2 says about them

The findings compared against are in `../rust-to-swift-idioms/` (Embedded Swift
6.4.0, surveyed 2026-11-27): its twelve proposals, its `Volatile` feedback, its
bug list and its porting guide. Compared 2026-12-04. **Every verdict here is a
reading of [SPEC.md](SPEC.md).** Claims about Swift are that project's; it marks
several compiler bugs as taken from `VectraOS` notes and not re-run, and its
early-destruction reports as not reproduced.

## The proposals

| # | Swift gap | Vestra 2 |
|---|---|---|
| 01 | Inline assembly | **Partial.** `asm` with operands, pinned registers, clobbers and a defined memory effect (§12.3). No symbol or constant operands, options or register classes; the template is a literal, so one generic system-register reader cannot be written |
| 02 | Module-level assembly | **Missing.** `@naked` is not a substitute: no code alignment, fix-up section entries or 16-bit trampoline |
| 03 | Guaranteed static initialization | **Specified** (§4.3), unreviewed. Sections, alignment and repeat literals exist |
| 04 | Layout assertions, offsets, packed layout | **Mostly specified** (§6.3, §10). No `packed(N)`, and no rule for borrowing a packed field |
| 05 | C variadic functions | **Missing**, both defining and calling |
| 06 | UEFI calling convention | **Missing.** Only `@extern("C")`; no C function-pointer type |
| 07 | Per-function CPU features | **Missing.** `@when` selects for the whole build |
| 08 | C data symbols, weak definitions | **Probably expressible** (`@symbol`, `@weak`, `@extern`); not spelled out for data |
| 09 | Thread-local variables | **Missing** |
| 10 | One definition per global | **Specified** within one program (§4.3), unreviewed. No dynamic-linking model |
| 11 | Large C arrays | **Does not arise:** there is no C header import, and so no check of a layout against C headers |
| 12 | Atomics on existing memory | **Specified** (§12.1), unreviewed |
| S1 | Volatile and interior mutability | **Specified:** access width and compiler ordering (§12.2), barriers as `asm` in a library (§12.3), `RawCell` (§12.4). No hardware fence between cores |

## Other findings

| Finding | Vestra 2 |
|---|---|
| No per-module ban on unsafe code | **Specified** (`forbid`, §8.4). Forbidding only one of `RawMemory` and `Mmio` gives no memory safety (§12.1) |
| Lifetimes may end early | **Specified:** destruction at scope exit, never at last use (§5.5) |
| Silent large copies (nested array element, `for` over an inline array) | **Specified:** `read` never copies; implicit copies are at most 64 bytes (§5.2) |
| Context tokens | **Specified** as capabilities (§8), with the interrupt limit in §8.2 |
| A lock that owns its data | **Expressible** with `RawCell` and a `linear nonescaping` guard, which must be released explicitly |
| Loading structs from bytes | **Partial.** `as` needs equal alignment; there is no unaligned load |
| Iterator chains in a kernel | **Partly:** `@bounded(through:)` allows independent borrowed items (§5.4); not containers of views |
| `From` with `?`; macros | **Absent by design** |
| Floating-point ban for kernels; embedding a binary file; runtime symbols a bare-metal build must supply | **Missing** |
| `UInt128` | Named for atomics (§12.2) but not a listed type (§4.1) |

## Proposed additions not yet drafted

Symbol and constant operands, options and module-level assembly; unaligned loads,
`packed(N)` and the packed-field rule; a decision on calling conventions, CPU
features, thread-locals and variadics; and the smaller omissions in the last two
rows.
