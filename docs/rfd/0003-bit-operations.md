# RFD 3: bit counts, byte swap and saturating lanes

State: **accepted** 2026-12-29, not yet built. Written 2026-12-29.

## The problem

There is no way to ask for the processor's bit-count or byte-swap instructions
short of `asm`, which needs an unsafe capability and one version for each target.

```vestra
x.countOnes        // no member
x.byteSwapped      // no member
```

Scalars have `addingSaturating` and `subtractingSaturating`; `[N]T` does not.

## Evidence

- The bwa port wrote `popcount64` by hand in its FM-index, the hottest part of
  the search, and relied on LLVM to recognise it. It did on `aarch64`; nothing
  says it will elsewhere.
- Its striped Smith-Waterman emulated unsigned saturating subtraction as
  `max(a, b) &- b`: two instructions where `uqsub.16b` is one.
- No kernel pilot reported it. Their tables were small. A kernel with a real
  frame allocator or ready queue would want a count of trailing zeros.

## Proposal

On every integer type, all `@nopanic` and usable in `comptime`:

| Member | Result |
|---|---|
| `x.countOnes` | `Int` |
| `x.leadingZeros`, `x.trailingZeros` | `Int`; `T.bitWidth` for zero |
| `x.byteSwapped` | `T`; not on 8-bit types |

On `[N]T` of integers: `addingSaturating` and `subtractingSaturating`, lane by
lane.

Each is one LLVM intrinsic. None needs a C library call on the targets the
compiler knows, for widths up to 64 bits. **To check:** what the 128-bit forms
need without an operating system (§13, runtime symbols).

## Against

- Members are built into the compiler, and each needs its `comptime` form and
  its tests.
- LLVM already finds some idioms.

## Alternatives

- Functions in `std.bits` written with shifts. Portable, and no guarantee of the
  instruction.
- Functions in `std.bits` over `asm`. They need an unsafe capability inside, one
  body for each target, and cannot run in `comptime`.

## Open

Rotations (`rotatedLeft`) belong to the same family and nobody has asked for
them.

## Decision

Accepted as written by the owner, 2026-12-29. It is in `SPEC.md`.
