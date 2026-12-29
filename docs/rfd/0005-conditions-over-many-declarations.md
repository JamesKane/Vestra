# RFD 5: one `@when` over many declarations

State: **accepted** 2026-12-29, not yet built. Written 2026-12-29.

## The problem

`@when` gates one declaration (§10). Code for one architecture repeats the same
condition down the whole file.

```vestra
@when(cfg.arch == .x86_64) const X64_P: UInt64 = 1 << 0
@when(cfg.arch == .x86_64) const X64_W: UInt64 = 1 << 1
@when(cfg.arch == .x86_64) @noinit @repr(align(16)) static X64_GDT: [8]UInt64
```

A declaration added without it is compiled for the other architecture too. The
compiler reports that only if something in it does not check there.

## Evidence

A VectraOS kernel being written in Vestra keeps one file for each architecture,
in one module (`kernel/image` of `VectraOS-gem`, read on 2026-12-29):

| File | Declarations | Under `@when` | Condition |
|---|---:|---:|---|
| `arch_amd64.vst` | 46 | 46 | `cfg.arch == .x86_64` |
| `arch_arm64.vst` | 44 | 44 | `cfg.arch == .aarch64` |

The imports of the two files are not gated. Its boot code has `@when` too, on
some declarations and not all.

## Proposal

### A. A condition on a file

`@when` before the `module` line applies to every declaration and import of that
file.

```vestra
@when(cfg.arch == .x86_64)
module kernel_img
```

It means what writing the condition on each of them means, so the checking of
inactive branches (§10) does not change. A `@when` inside the file is combined
with it, as nested guards are.

### B. A block

```vestra
@when(cfg.arch == .x86_64) {
    const X64_P: UInt64 = 1 << 0
    const X64_W: UInt64 = 1 << 1
}
```

A block gates what is in it, and is not a scope: its declarations belong to the
module. It serves a file that has a section for each architecture.

**Recommendation:** A, which is what the evidence asks for. Add B when a file
with sections turns up.

## Cost

The parser already carries a condition beside a declaration, for `comptime`
blocks and module-level `asm`. A file condition puts the same one on each
declaration it reads. The formatter and editor grammars need the new position.

## Against

- With A, a reader in the middle of a long file cannot see that it is gated. The
  condition is at the top only.
- With B, the same is true of a long block, and it adds a level of indentation
  to all of the code.

## Alternatives

- **Name files by architecture in the manifest**, so `Vestra.toml` says which
  targets compile `arch_amd64.vst`. No syntax. The condition is then away from
  the code it governs.
- **A struct**, which gathers related `static`s under one `@when`. It works
  today, and only for data. `addr` cannot name a field of it.
- Leave it.

## Open

A file's `forbid` header covers its whole module (§8.4). In a gated file, does it
still cover the module on other targets? Saying yes keeps `forbid` independent
of the target, and is the recommendation.

## Decision

Accepted as written by the owner, 2026-12-29. Form A only; form B waits for a file with sections. It is in `SPEC.md`.
