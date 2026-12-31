# Integer helpers and more text in `std`

**Status:** built on 2026-12-30: compiler items 1 and 2 below, `std.math`, and the
additions to `std.text` and `std.fmt`. It needed no language or `SPEC.md` change.
The run tests are `arithmetic`, `reading` and `freemath` in
`compiler/RunTests/std/`. Both questions at the end were answered as recommended.

## Why

A survey of VectraOS and VestraBSD found the same small things written by hand in
both. Counts are from text searches and are approximate.

| Pattern | Seen |
|---|---|
| `if a < b { a } else { b }` and the like | about 230 lines |
| Rounding up or down to a boundary | named functions in both, about 50 more lines with constant masks |
| `(n + d - 1) / d` | about 27 lines |
| Rotates, power-of-two tests | about 7 hand rotates, about 8 tests |
| "name plus length equals this text" | about 9 methods |
| Signed and hexadecimal parsing | 4 copies |
| Zero-padded numbers | several |

Some copies are wrong or differ where it matters:

- VestraBSD rounds `(len &+ 4095) & ~4095`. A very large `len` wraps to 0, and
  two of the three sites read do not check for it. `dma.vst:38` has the same
  `&+` before dividing.
- VectraOS `alignUpU64` wraps on overflow where its other two round-ups trap.
- VectraOS `parseInt64` and `parseIntToken` wrap on a large number.
- `ShortName.from` and `copyField24`/`48` cut text short without saying so, so
  two long names can compare equal.

So the rule for everything below: **where there is no right answer, the result is
`nil`.** Nothing wraps, cuts or traps on the caller's behalf. A caller who knows
better writes `!` or `??`.

## Compiler work first

Found while trying the signatures (2026-12-30, `main` at `941ec0b`).

1. **Compile time lacks most integer methods.** In a `comptime func` these give
   "unsupported call in `comptime` evaluation": `addingChecked`,
   `subtractingChecked`, `multiplyingChecked`, the three `...Saturating`,
   `dividingChecked`, `remainderChecked`, `shiftedWrapping`, `toChecked` and
   `toSaturating`. `to`, `byteSwapped`, the bit counts, `&-` and the shifts work.
   Without these, no helper here can be used in a `const` or a `static`.
   **Built.**
2. **A second declaration of an extension method is accepted.** A module that
   declares `extension UInt64 { func alignedDown... }`, when another module of
   the build already declares it, gets no error, and its own is the one called.
   `SPEC.md` §7.1 says an extension cannot redeclare a member. Without this, a
   program with its own `alignedUp` would silently replace the library's where
   it can see it. The same went for the methods an integer has of its own, such
   as `dividingChecked`, where the program's was accepted and never called.
   **Built:** both are errors.
3. **A `static` member added by `extension` to a built-in type is not found**,
   even in the same file (`UInt64.two()`: "has no static member"). On a `struct`
   it works. This design does not use one. **Separate fix.**

Testing item 1 found a miscompile that was there before: a `UInt128` constant
with a value near its maximum lost its high 64 bits at run time, and an `Int128`
literal of 2^63 or more became negative. **Fixed** for constants. Such a literal
is now refused as "integers of more than 64 bits", until a constant operand can
carry 128.

Not done: the lane operations of `[N]T` (`&+` included) do not evaluate at compile
time, although `SPEC.md` §11 says the saturating ones may. Nothing here uses them.

Also seen: an extension method is visible to a module that does not import the
module declaring it. `SPEC.md` does not say which it should be. This design
assumes nothing either way, but it means these method names are taken for any
program that builds `std.math`.

## Constraints that shaped it

- There is no protocol for arithmetic, so a generic `alignUp[T]` cannot be
  written over the built-in bounds: `T: Primitive` has no `+` or `&`.
- A protocol of our own would allow it at run time, but a generic `comptime func`
  cannot call a protocol's requirement, so it could not initialize a `static`.
- A module declares a function name once, whatever its types.
- A method name may repeat on different types.

- A generic `<` calls the type's `compare`, and a generic function cannot be
  `@nopanic` for the types whose `compare` is and not for the others.

So all of `std.math` is **methods, written once for each width**, `min` and `max`
too. They were first proposed as generic functions over `Ord`, which code marked
`@nopanic` could not have called.

## `std.math`

```vestra
module std.math
forbid RawMemory, Mmio, Asm, Extern
```

On `Int`, `UInt`, `UInt64` and `UInt32`, all `@nopanic public comptime`:

```vestra
func min(_ other: Self) -> Self
func max(_ other: Self) -> Self
func isPowerOfTwo() -> Bool                        // false for 0 and for any negative
func alignedDown(to align: Self) -> Self?          // nil unless `align` is a power of two
func alignedUp(to align: Self) -> Self?            // and nil where the result does not fit
func dividedRoundingUp(by divisor: Self) -> Self?  // nil for a zero divisor
```

On `Int32`, `UInt16` and `UInt8`, `min` and `max` only (added 2026-12-31, for
VectraOS).

On `UInt`, `UInt64` and `UInt32` only:

```vestra
func rotated(left n: Int) -> Self                  // `n` modulo the width, either sign
```

- On `Int`, `dividedRoundingUp` is also `nil` for a negative number or a divisor
  below zero. Nothing found needs it, and rounding "up" below zero is a choice.
- There is no rotate right: `rotated(left: -n)` is one.
- Other widths are added when something writes one twice. VectraOS has a
  `UInt8` rotate; one is not two.

```vestra
let bytes = len.alignedUp(to: PAGE_SIZE) ?? 0
let pages = byteLen.dividedRoundingUp(by: 4096)!
const SIZE: UInt = MAX.alignedUp(to: 64)!
static table: [SIZE]UInt8 = [0; SIZE]
```

An array length cannot itself call a method or a `static` function: the compiler
leaves it unworked and reports a mismatch. Name a `const` first, as above. That
limit was there before.

## `std.text`

```vestra
extension[const N: Int] FixedText[N] where N > 0 {
    public comptime static func of(_ bytes: Span[UInt8]) -> FixedText[N]?  // nil if it does not fit
    public func equals(_ bytes: Span[UInt8]) -> Bool
}
extension[const N: Int] FixedText[N]: Eq where N > 0 { ... }

@nopanic public func signed(_ text: Span[UInt8]) -> Int?        // optional `-`, then digits
@nopanic public func hexadecimal(_ text: Span[UInt8]) -> UInt?  // either case, no `0x`
```

- `Eq` is written by hand and compares the used bytes only. A derived one would
  also compare what `clear` left behind.
- A narrower result is `text.signed(b)?.toChecked[Int32]()`, so there is no
  parser for each width. They sit beside the existing `text.decimal`.
- All three refuse an empty text, spaces, `+` and anything left over.
- There is no `appendText`: `append("x".bytes())` already works.

## `std.fmt`

The existing three gain trailing parameters with defaults, so no caller changes:

```vestra
public func decimal[const N: Int](_ out: inout text.FixedText[N], _ value: UInt, width: Int = 0, pad: UInt8 = b'0') -> Bool
public func hex[const N: Int](_ out: inout text.FixedText[N], _ value: UInt, width: Int = 0, pad: UInt8 = b'0', prefix: Bool = true) -> Bool
```

`width` counts the digits, not the `0x`. A number wider than `width` is written
whole. As now, what does not fit in the text is not written at all. `signed`
is left alone, since a padded negative number has two possible layouts and no
caller has asked for either.

## Not here

- **Containers** (list, ring, bit set). They are the larger duplication and get
  their own design.
- **CRC32 and CRC32C.** Small, and independent of this.
- **Changing VectraOS or VestraBSD.** Adoption is theirs.

## Order of work

1. Compiler: items 1 and 2 (`RunTests/std/comptimeints.vst`, conformance A143 and
   A144).
2. `std.math`, then the `std.text` and `std.fmt` additions. **Done.**

Tests go in `compiler/RunTests/std/`: each edge (zero, the largest value, an
alignment that is not a power of two, `Int.min`), each in a `const` as well, and
the whole of `std` checked for `aarch64-freestanding` and under `nofp`.

## Questions

1. **Methods or functions?** Methods, as above, repeat each body four times. The
   alternative is free functions for `UInt64` alone, with everything else
   converting. I recommend methods.
2. **Is `alignedUp` returning an optional too heavy?** It puts `??` or `!` on
   every use. A second, trapping set would double the names. I recommend the
   optional alone.
