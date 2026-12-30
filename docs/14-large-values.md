# 14. Building large values where they go

Status: **stages 1 and 2 built, 3 and 4a not.** Measured 2026-12-30 at `3034155`.

## 14.1 The problem

A value larger than two words is returned through a hidden pointer (§9.7), but
the compiler builds it elsewhere first and copies it there. LLVM does not remove
the copies: debug and release frames are the same.

For a `struct Table` of 32 KiB (`vestrac audit --stack`, release, arm64):

| Written | Frame | Copies of `Table` on the stack |
|---|---|---|
| `Table(head: 1, cells: [1; 4096])` returned | 64 KiB | 2: the field, then the result |
| `Table.make(2)` returned | 32 KiB | 1 |
| `var t = ...; t.head = n; t` returned | 96 KiB | 3 |
| `Table?` from `Table.make(9)` | 96 KiB | 3: value, optional, result |
| `s[0] = Table.make(4)` | 32 KiB | 1 |
| `let t = Table.make(3)` | 32 KiB | 1, which is `t` itself: nothing to remove |

In the pilot kernel (`kernel/entry`, `aarch64-freestanding`, feature `m11`) the
largest frames are `NetStack.make` 3.3 MB, `PushStaging.make` 1.1 MB and
`Kernel.makeEmpty` 617 KB. All are constructors: an aggregate of large arrays,
returned. It also writes `cSpan[0] = core.Compositor.make(...)` over static
storage, which puts 128 KiB on the stack first.

## 14.2 The one condition

All of this rests on: **while a value is being built at a destination, nothing
else can read or write that destination.** Call such a destination *fresh*.

Today it does not matter, because a callee writes its result pointer once, at
the end. After stage 1 it does.

In today's lowering every destination that is not a temporary is a new binding
or local 0. An assignment goes through a temporary, so statics, `inout` places
and captures are never destinations. `if`, `match`, `??`, `do`, `with` and
`try?` pass a destination down, and each path writes it once. (Not traced to the
end: `lowerWithElement`, `lowerThreadAccess`, `lowerSelect`, `lowerMapError`,
`emitForeign`.) No destination was found that is not fresh.

So freshness comes **from how lowering chooses destinations**, and the verifier
is a backstop, not the proof:

- The destination of a call is the base of nothing the call takes by pointer: an argument (`read` and
  `inout` ones are passed as an address temporary, so the rule follows
  `_n = addressOf(place)`), the callee value or its code, anything consumed, or
  a closure environment made from a place.

Whether the destination is initialized does not matter to this: what nothing
reaches cannot be read while it is written.

It cannot see raw pointers, statics, or a pointer kept from an earlier round of
a loop.

§9.7 then says that a result pointer aliases nothing the callee can reach.

## 14.3 Stages

Each is an optimization with no change in meaning, and each can be built alone.

**1. The result slot is the caller's.** In a function that returns through a
pointer, MIR local 0 is that pointer instead of an `alloca`, so returning copies
nothing. Arguments, thunks and the calling convention are unchanged. A throwing
function builds its `Result` there.

**2. Aggregates are built into the destination.** For a struct, tuple, array,
`[x; n]`, optional or enum payload going to a fresh destination, each part is
lowered straight into its own place inside it, in the order it is evaluated
today. The first element of `[x; n]` is built in place and the rest copied from
it. An enum's tag is written last, with care where a niche puts it in the
payload.

MIR is left as it is, since its initialization analysis cannot express a value
built part by part. Code generation instead gives a temporary the storage it is
going to (`VestraLLVM/InPlace.swift`), so what makes it writes there. That is
done where all of these hold:

- the temporary is written once and read once, by the assignment that stores it
  whole, and is named nowhere else;
- the target is local 0 or a local written once, and neither it, nor what it
  goes into in turn, is named between those two points, on any path;
- the type is larger than two words, needs no destruction and is not `linear`;
- the place is aligned for it: not a `@bits` field, a union, or an
  under-aligned field of a `@repr(packed)` struct;
- the function does not suspend, since a suspending one places its own slots.

An assignment of one temporary to another is stored whole too, so the chains
that wrapping makes (`.ok`, an optional) go straight through. The other elements
of `[x; n]` are copied from the first. An enum's tag is written after the
payload, which it does not overlap.

**3. A returned local is the result.** A local `t` is built in the result slot
when all of these hold:

- it is an owned value local, not a parameter or an address binding, of exactly
  the result type, with no optional or `.ok` wrapping;
- every normal return gives `t`, the trailing expression of the body included;
- **no exit writes the result slot while `t` is live.** A `throw`, or a `try`
  that propagates, writes the error there *before* the locals are destroyed, so
  a `deinit` of `t` would read overwritten storage. The first version should
  leave throwing functions out;
- no `defer` names `t`, since what runs after the result is formed must not
  change it.

In a throwing function, stages 1 and 2 remove nothing unless the `.ok` payload
is itself built inside local 0.

**4a. An aggregate assigned to a place.** In `self.cells = [0; 4096]`, evaluate
the operands, find the place as now, then build into it, with no temporary. No
code of the program runs while it is written, so there is no change in meaning.
It applies to aggregates and `[x; n]` of types that need no destruction. An
operand that is a place overlapping the target (`p = Pair(a: p.b, b: p.a)`) is
copied out first.

Measured after stages 1 and 2, on the `Table` of §14.1: a returned literal 16
bytes, `Table.make` 48, `Table?` 32. In the pilot, `PushStaging.make` 64 bytes,
`Kernel.makeEmpty` 640, and `NetStack.make` 1.1 MB, which is the local that it
builds and then returns (stage 3).

## 14.4 Assigning a call's result into a place

`s[0] = Table.make()` is different: the callee runs while the place is being
written. The place may hold a value and may be visible to others, and §5.6 finds
it **at the store**, after the value. Writing it in place is unobservable only if
all of these hold:

- the right side is exactly one call, not an `if`, `match`, `??` or `try`;
- the type needs no destruction;
- the call does not throw, since the old value must survive a throw;
- the call does not suspend, or other fibers run with the place half written;
- no argument, capability or closure environment can reach the place, and its
  root is neither a `static` nor thread-local;
- an index is a constant or a local the call does not take `inout`;
- finding the place cannot trap, **or** a changed order of effects and trap is
  accepted: an index out of range would panic before the callee ran, not after.

A `@panic_handler` can see a half written place, and so can unsafe code with
another pointer to the storage.

The last condition is a change of meaning for any span, which is the pilot's
case, and needs an RFD.

**Recommendation: do not do this automatically.** Build stages 1 to 4a, measure
the pilot again, and then decide. Stage 4a already gives an explicit way out: an
`inout self` initializer that assigns its fields builds nothing on the stack.
If more is wanted, propose a form in an RFD where the reader can see that the
place is written during the call.

## 14.5 What this does not promise

The language guarantees no frame size, and these stages add no guarantee.
`vestrac audit --stack` reports what was built. A promise a kernel could rely on
would be a language change.

## 14.6 Testing

- Run tests whose output shows a destination was not written early: `x = f(x)`,
  `p = Pair(a: p.b, b: p.a)`, a throw from a late field over an existing value, a
  `return` from inside an initializer, `defer` beside a returned local, a
  suspending function returning a large value (§12.7), a `throw` after a local
  that stage 3 would have placed.
- A test that reads frame sizes from `audit --stack` for the rows of §14.1.
- The verifier rule of §14.2 on every test program, a call in a loop included.

## 14.7 Open questions

1. The lowerings not yet traced in §14.2.
2. `FrameStorage` and `FrameFloor` count only value locals, so with local 0 a
   pointer a suspending function's need falls and its result lives in the
   caller's frame. Is that always a slot that lasts across the suspension? The
   caller makes a passing `alloca` when it has no destination
   (`CodeGen.swift:1491`).
3. Does anything read padding after a whole-value copy, so that field-by-field
   construction could be seen (`as`, volatile and atomic access)?
4. Can another local's `deinit` hold a view of a returned `t` (stage 3)?
