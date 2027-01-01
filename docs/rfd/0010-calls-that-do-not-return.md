# RFD 10: a call that does not return ends a path, and strands nothing

State: **accepted** 2027-01-01, and built. Written 2027-01-01, against `vestrac` at
`e18bb9a`.

## The problem

§5.5 asks that a `linear` value be consumed "on every non-panicking control-flow
path before its scope ends", and lists the exits that count: `return`, `break`,
`continue`, `throw` and the error path of a `try`. A call of a `-> Never`
function is not in the list. The text can be read either way: the path does not
panic, and it does not reach the end of the scope.

Some of these functions stop the machine, and then nothing is lost. Others end
one thread while the system runs on, and what the thread held is never given
back.

The compiler follows neither reading. It takes such a call for one that returns:

```vestra
public linear struct Pin { let n: Int; public sink func release() { let Pin(n: _) = self } }
func stop() -> Never { while true {} }

func a(_ b: Bool) { let p = make(); if b { stop() }; p.release() }               // accepted
func b(_ b: Bool) { if b { let p = make(); stop() } }                            // refused: not consumed
func c(_ b: Bool) { let p = make(); if b { p.release(); stop() }; p.release() }  // refused: use after move
```

- `a` strands `p`, and nothing is said.
- `b` strands `p` just as `a` does, and is refused, since `p` belongs to the
  block that ends after the call.
- `c` is the careful program, and it is refused. §7.1 says that control cannot
  pass an expression of type `Never`, so this is a defect of the compiler. With
  `panic("x")` in place of `stop()` it is accepted.

So the leak is accepted, and the way to avoid it is not.

## Evidence

- **VectraOS** met `a` while designing its kernel (LLD M01-2 §2.3, finding B3: "`linear`
  does not cover paths that do not return"). Its kernel keeps no stack behind a
  block or a switch, so a `Pin` left there is lost. It works around this with a
  script, `tools/verify_kcore.sh`, that lists which functions may be declared
  `-> Never`, with counts in debug builds, and by returning "block" and "exit"
  as values to the entry code.
- **VestraBSD** has not asked for it. Its `threadExit`, `procExit` and
  `procThrExit` end one thread, and it has `linear` tokens, loans and holds that
  must not be lost there.

**What the rule would refuse.** A prototype of it was run over existing code:

| Code | Refused |
|---|---|
| VectraOSinVectra, `7f6cf6c`, 75 packages, all targets | 1 |
| VestraBSD, `5d64536`, the kernel and its modules for three architectures, and its host tests | 0 |
| The 273 conformance programs | 0 |
| The files of `std` and the run tests that name `-> Never` | 0 |

The one is `Unpublished.initialize` in `kernel/prim/src/objects.vst:307`. It calls
`broken(...)`, a function that reports to the model checker and then panics,
while it holds a `sink B` of abstract type.

The prototype looks at named bindings and parameters only. It does not look at
temporaries of an unfinished expression, and it does not repair `c`, so it does
not show how much code avoids that form.

## Proposal

1. **A call of type `Never` ends its path.** Nothing after it is reached, so what
   was moved or assigned before it has no effect on the code that follows the
   branch. `c` is accepted. This is §7.1 as written, carried into §5.7.
2. **It is an exit for §5.5.** At the call, after its arguments have been moved
   into it, no `linear` value that the function owns may be live: no local, no
   `sink` parameter, no capture that a `linear` closure owns, and nothing held by
   an unfinished expression. `a` and `b` are refused, at the call.

In detail:

- "Call" means any call whose type is `Never`, also through a function value, a
  requirement, or a type parameter that is `Never` there, and an `asm` block
  with `noreturn`.
- **`panic` is exempt**, as now, and so is a trap.
- **A loop without an end is not an exit.** `while true { ... }` keeps what it
  holds and may go on using it, as the loop of a server does.
- A value passed to a `sink` parameter of the function is the callee's to
  consume. So `func exitWith(_ p: sink Pin) -> Never` is how a thread hands over
  what it holds.
- An `Optional` known to be `nil` is consumed, as elsewhere. A value of abstract
  type that is not known `Discardable` counts as `linear`, as elsewhere.

The message names the value and the call, and says to consume it first or to pass
it on.

`SPEC.md`: the first bullet of §5.5, where the call joins the list of exits; the
bullet there on values held by an unfinished expression; and a sentence in §5.7
on what a call of type `Never` does to the state after a branch. The grammar is
unchanged.

**The two parts go together.** The first alone would also accept `b`, which is
refused today, and so make the leak easier to write.

## What it does not promise

- **Only the function that makes the call is checked.** A caller further up may
  hold a `linear` value, or lend one, and its signature does not say that what it
  calls might not come back:

  ```vestra
  func maybeExit(_ b: Bool) { if b { threadExit() } }
  func f(_ b: Bool) { let p = make(); maybeExit(b); p.release() }   // accepted
  ```

  A closure given to `withLock` that ends the thread leaves the lock held for the
  same reason. So VectraOS could drop its script only for the functions of its
  kernel that are `-> Never` all the way up; the debug counts stay useful.
- **No `deinit` runs** at such a call, as now. An ordinary value with a `deinit`
  that is live there is not destroyed, and nothing is said.

## Soundness

The second part only refuses programs. The first accepts new ones, but adds no
way to reach a statement: it removes an edge that control never takes, as is done
for `panic`. It rests on a `-> Never` function not returning. That is checked for
a body written in Vestra (§7.1), and is the author's promise for `@extern` and
for `asm` with `noreturn`, as now.

§5.3 to §5.5 take corrections only until the core calculus is reviewed (§16). The
rule makes, stores and widens no view. The calculus should have a call that does
not return, and its search be run again, before this is called checked.

## Cost

Small. The flow analysis ends the block at such a call, as it does at `panic`,
and the check of §5.5 runs there on the state before it. Conformance programs for
`a`, `b`, `c`, an unfinished expression, `asm`, and a `sink` parameter handed on.
The reference to the exits in `vestrac explain linear-not-consumed`.

One function in VectraOS changes: its report to the model checker and its
`panic` become two statements.

## Against

- A function that wraps `panic` is not `panic`: it cannot be called with a
  `linear` value live. In generic code there may be no way to consume the value,
  and the wrapper has to be taken apart, as in the one case found.
- Code before a halt must give back what no one will use again.
- It catches the leak in one function and not through a caller, which may be
  taken for more than it is.

## Alternatives

- **An attribute for what stops the whole system**, such as `@terminal func
  halt() -> Never`, that exempts a call as `panic` is exempt. It answers the
  first two points above. It would be a promise that the compiler cannot check,
  part of the signature and of function types as `@nopanic` is, and one more
  thing to know. One case in two kernels does not pay for that. It can be added
  later and would break nothing.
- **The first part, and a sentence in §5.5 that such a path is exempt.** The text
  becomes clear and `c` is repaired. The leak is then accepted everywhere,
  also in `b`, which is refused now.
- **A warning** in place of the error. Nothing breaks, but `linear` is a promise
  everywhere else, and a path that needs to be let through could not say so.
- **An effect**, so that a function says in its signature that it may not return.
  It is the only one that catches `maybeExit`. Every function between an exit and
  its thread's entry would carry it, which is a large change for what was met.

## Recommendation

Accept both parts, without the attribute. Reopen the attribute if a third project
meets the wrapper again.

## Decision

Accepted as written by the owner, 2027-01-01: both parts, without the attribute.
It is in `SPEC.md` §5.5 and §5.7.

Three things were settled while building it. No `defer` runs at such a call, so a
value that only a `defer` consumes is live there, and is refused. A `try` of a
`-> Never` function that throws counts as the call: only its error comes back.
And no such call may stand in a consuming loop over `linear` elements, as no
`try` may.

The core calculus does not have it yet.
