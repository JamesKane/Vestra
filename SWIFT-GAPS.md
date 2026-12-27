# Embedded Swift's gaps, and what Vestra says about them

The findings compared against are in `../rust-to-swift-idioms/` (Embedded Swift
6.4.0, surveyed 2026-11-27): its twelve proposals, its `Volatile` feedback, its
bug list and its porting guide. Compared 2026-12-04. **Every verdict here is a
reading of [SPEC.md](SPEC.md).** Most of the rows changed on
2026-12-26 rest on text that has not been reviewed or compiled. Claims about Swift are that project's; it marks
several compiler bugs as taken from `VectraOS` notes and not re-run, and its
early-destruction reports as not reproduced.

## The proposals

| # | Swift gap | Vestra |
|---|---|---|
| 01 | Inline assembly | **Specified** (§12.3): operands, pinned registers, clobbers, `const` and `sym` operands, options. No register classes beyond pinning |
| 02 | Module-level assembly | **Specified** (§12.3): `asm { ... }` as a declaration |
| 03 | Guaranteed static initialization | **Specified** (§4.3). Sections, alignment, repeat literals and field addresses exist |
| 04 | Layout assertions, offsets, packed layout | **Specified** (§6.3, §10), with `packed(N)`, bit order, and which packed fields cannot be borrowed |
| 05 | C variadic functions | **Calling specified** (§12.3); defining one is **missing** |
| 06 | UEFI calling convention | **Specified** (§12.3): `@extern("efiapi")`, also on `fn` pointer types |
| 07 | Per-function CPU features | **Specified** (§12.3): `@cpu` |
| 08 | C data symbols, weak definitions | **Specified** (§4.3): `@extern("C") static`, optionally `@weak`. Before 2026-12-26 this row said "probably expressible", which was wrong |
| 09 | Thread-local variables | **Specified** (§4.3): `@thread_local static`, reached only through a callback that cannot suspend |
| 10 | One definition per global | **Specified** within one program (§4.3). Dynamic libraries: specified with a C interface (§13) and a Vestra one (§13.1); loading the latter at run time is designed only (§16) |
| 11 | Large C arrays | **Does not arise:** there is no C header import, and so no check of a layout against C headers |
| 12 | Atomics on existing memory | **Specified** (§12.1) |
| S1 | Volatile and interior mutability | **Specified:** access width and compiler ordering (§12.2), barriers as `asm` in a library (§12.3), `RawCell` (§12.4), and `atomicFence` between cores (§12.2, unreviewed) |

## Other findings

| Finding | Vestra |
|---|---|
| No per-module ban on unsafe code | **Specified** (`forbid`, §8.4). Forbidding only one of `RawMemory` and `Mmio` gives no memory safety (§12.1) |
| Lifetimes may end early | **Specified:** destruction at scope exit, never at last use (§5.5) |
| Silent large copies (nested array element, `for` over an inline array) | **Specified:** `read` never copies; implicit copies are at most 64 bytes (§5.2) |
| Context tokens | **Specified** as capabilities (§8), with the interrupt limit in §8.2 |
| A lock that owns its data | **Expressible** with `RawCell` and a `linear nonescaping` guard, which must be released explicitly |
| Loading structs from bytes | **Specified:** `loadAs` on a byte span, with no alignment rule and no capability (§4.2) |
| Iterator chains in a kernel | **Partly:** `@bounded(through:)` allows independent borrowed items (§5.4); not containers of views |
| `From` with `?`; macros | **Absent by design** |
| Floating-point ban for kernels; embedding a binary file; runtime symbols a bare-metal build must supply | **Specified:** `@nofp` and a build setting (§12.3); `embedBytes` (§10); the list in §13 |
| `UInt128` | **Specified** (§4.1). Double-word atomics use `[2]UInt` (§12.2) |

## Still missing

Defining C variadic functions, a check of a layout against C headers, loading
a library with a Vestra interface at run time, and register classes for `asm`.
