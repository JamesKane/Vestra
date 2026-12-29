# RFD 4: a `Str` from bytes

State: **accepted** 2026-12-29, not yet built. Written 2026-12-29.

## The problem

§4.4 makes `Str` "the UTF-8 view over any bytes", and there is no way to make one
except from a literal.

```vestra
func name(_ b: Span[UInt8]) -> Str { b }          // wrong type
func name(_ b: Span[UInt8]) -> Str { Str(b) }     // cannot be constructed
```

A name read from a manifest, an ELF file or a message can never be a `Str`. So
an interface that must take such names takes `Span[UInt8]`, and its callers with
literals write `"logd".bytes()`.

## Evidence

Pilot 3 reports it as a gap, after six spellings. Its answer was to pass
`Span[UInt8]` everywhere a name is taken. The other pilots did not report it,
though literals turned into bytes appear about 19 and 90 times in the first two,
and 11 in the third. `std.text` is written over `Span[UInt8]`.

## Proposal

```vestra
Str.from(utf8: bytes) -> Str?      // nil unless the bytes are valid UTF-8
```

`@nopanic`, usable in `comptime`, linear in the length. The result is bounded by
`bytes`, as a `Span` made from it would be (§5.4). It follows the shape of
`E.from(raw:)`.

No unchecked form. A module that may use `RawMemory` could be given one later,
if a measurement asks for it.

## Against

- The check is a UTF-8 validator that the compiler or a runtime symbol must
  carry, including where there is no operating system.
- Code that only compares and prints names loses nothing by staying with bytes.

## Alternatives

- A validator in `std.text` cannot do it alone: nothing outside the compiler can
  make the `Str`. It could if `std` were given an unsafe constructor, which is a
  change of the same size.
- Say in §4.4 that names from outside are `Span[UInt8]`, and close the question.

## Decision

Accepted as written by the owner, 2026-12-29. It is in `SPEC.md`.
