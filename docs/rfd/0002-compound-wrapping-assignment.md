# RFD 2: `&+=`, `&-=`, `&*=`

State: **accepted** 2026-12-29, not yet built. Declined once before (backlog D3). Written
2026-12-29.

## The problem

`+`, `-` and `*` trap on overflow, so counters, hashes, ring indices and inner
loops use `&+`. Every other operator has a compound form (`+=`, `&=`, `<<=`);
these three do not.

```vestra
self.counts[k] = self.counts[k] &+ 1
```

The place is written twice, and a long one is where a slip hides.

## Evidence

Lines of the shape `x = x &+ y`, with `&-` and `&*` counted too:

| Code | Sites | Lines of Vestra |
|---|---:|---:|
| Kernel written without the guide (`VectraOS-gem`) | 216 | 10,100 |
| bwa port | 65 | 3,500 |
| Kernel pilot 3 | 30 | 6,600 |
| Primes solutions | 16 | 490 |
| Kernel pilot 2 | 14 | 8,700 |
| Ring spike (2026-12-28) | 8 | — |
| Kernel pilot 1 | 2 | 5,500 |

The bwa retrospective and pilot 3 both list it. Pilot 3 wrote `&+=` although its
guide says it does not exist. Since `670efd4` the compiler answers with what to
write.

## Proposal

Add the three operators. `p &+= e` means `p = p &+ e`, with the parts of `p`
evaluated once, as §5.6 already says for `op=`.

## Cost

Three tokens, three cases where compound assignment is parsed and lowered,
the grammar in §14, the formatter and the editor grammars. It adds no new
behaviour.

## Against

- It was declined once, and nothing about it has changed but the number of times
  it has been met.
- It is only spelling.

## Alternatives

- Leave it.
- A wrapping integer type (`Wrapping[UInt]`), so that `+=` wraps. It hides at the
  use what the written operator shows, and is far more to add.

## Decision

Accepted as written by the owner, 2026-12-29. It is in `SPEC.md`.
