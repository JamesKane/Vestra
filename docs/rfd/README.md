# Requests for discussion

A proposed change to the language. Each one says what was met,
how often, what would change in `SPEC.md`, and what speaks against it. The
language is under a feature freeze, so none is built until the owner accepts it.

| RFD | Subject | State | Evidence | Suggested order |
|---|---|---|---|---|
| [1](0001-reads-that-end-before-a-call.md) | A copy taken for an argument does not conflict with `inout` | accepted, built | three kernel pilots | 1 |
| [2](0002-compound-wrapping-assignment.md) | `&+=`, `&-=`, `&*=` | accepted, built | three pilots, the ring spike, both ports | 2 |
| [3](0003-bit-operations.md) | Bit counts, byte swap, saturating lanes | accepted, built | the bwa port | 3 |
| [4](0004-str-from-bytes.md) | A `Str` from bytes | accepted, built | one pilot's finding, and the workarounds in all three | 4 |
| [5](0005-conditions-over-many-declarations.md) | One `@when` over a file | accepted, built | every declaration of two 900-line files | 3 |
| [6](0006-throw-inside-do.md) | A `do` catches `throw` as well as `try` | accepted, built | one silent bug in a spike, one blind pilot | 1 |
| [7](0007-asm-labels.md) | An `asm` block defines numeric labels only | accepted, built | one blind pilot | 2 |
| [8](0008-pie-and-uefi.md) | Position-independent images, and UEFI applications | accepted and built | one blind pilot | 1 |
| [9](0009-program-arguments.md) | A program reads its arguments | accepted, built | one blind pilot, one benchmark | 2 |
| [10](0010-calls-that-do-not-return.md) | A call that does not return ends a path, and strands no `linear` value | accepted, built | one kernel, and a prototype run over two | 1 |
| [11](0011-a-system-that-is-loaded-anywhere.md) | `pie` for the image of a system, and four gaps in §13 | accepted, built | VectraOS's loader, compared with §13 | before §13.3 |

## Looked at, and no RFD written

| Item | Why not |
|---|---|
| Shared libraries, static libraries | Specified already (§13). Shared ones are built ([17](../17-vectraos-libraries.md)), static ones are not |
| `min`, `max`, `abs`, sort, formatting | Ordinary functions: they go in `std` |
| A safe public function that does unsafe things | Seen in two pilots and worth a tool, but `audit` can be extended without a language change |
| `Copyable` implying `Discardable` | Met once |
| `.0` on a tuple, two bindings in one `if let`, `guard` | Small, and the message says what to write |
| `replace` for a move-only place | Decided 2026-12-28: a generic function does it |

## Where the evidence is

The pilots' `FINDINGS.md` and `RETROSPECTIVE.md` are in
`../VectraOS-workspace/VectraOS-Vestra` and its archives. The bwa port is
`~/Projects/vestra-bwa`. Counts of source lines were taken on 2026-12-29 and are
approximate. Each "today" in RFDs 1 to 5 was compiled with `vestrac` at
`8737770`, in 6 and 7 at `c3a0cbd`, in 8 at `4c9c467`, in 9 at `c9fc909`, and
in 10 at `e18bb9a`.
