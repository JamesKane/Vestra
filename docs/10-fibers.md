# Fibers in code generation (step 6 of docs/09-backend.md §9.11)

Targets: `aarch64-macos`, `aarch64-freestanding`, `riscv64-freestanding`. "§" is SPEC.md; §12.7 is the authority.

## 0. Starting point

- Step 5 of docs/09 (function values, closures, `dyn`, capabilities, adapters) is done. It rejects every row holding `Suspend` (`requireNoSuspend`).
- Sema and VIL check suspending recursion, `@threadbound` across suspension, `asm` in suspending bodies, and a lower bound on budgets (already multiplied by `stack-factor`).
- `Fiber`, its operations and `stackSize` are builtins; lowering rejects them.
- `@thread_local` is not lowered at all.

## 1. Compiler and library

**Compiler:** `Suspend` as one hidden word; non-suspending code on the worker stack; the reserve; computing needs; budget and recursion errors; the third word; the six operations; probes; no `@threadbound` value or cached thread address across a suspension.

**Library** (`fx.vst`): scheduling, waking, interruption, stack allocation, pools, guard regions of worker stacks, signal and interrupt stacks, shadow stacks, `Sendable` and ordering obligations on `resume`. The compiler allocates no stack and emits no run-time size check.

## 2. Fiber stack and record

The library gives `p`, 16-aligned, of `stackSize(of: f)` bytes. The stack grows down:

```
p + size  ┌ record (48 bytes, 16-aligned): fiberSP, callerSP, base = p, entry, env
          │ moved captures (Fiber.start only)
          │ initial saved context
          │ frames: need(entry thunk, including f)
p         └ reserve
```

`Fiber` and the `Suspend` word are both the record's address. `stackAddress()` loads `base`.

```
stackSize = max(need(f) + entryThunkFrame, initialContext) + reserve + record
          + sizeof(captures) (start only) + alignment slack
```

Slack covers captures aligned above 16. The initial context is below the frames' space only until the first resume pops it, so the two share it.

**Reserve: 512 bytes** on all three targets. It is one constant across profiles and `nofp`, since it is part of the ABI between images (§13.2), and like the guard size it is fixed by the target, not by a test of the operating system's name. Registers a switch saves are part of the *need*, not the reserve. Whatever uses the stack below `sp` (the x86_64 red zone, later) must fit in the reserve for calls that stay on the fiber stack.

## 3. Context switch

The routines are module-level assembly in the object (hidden, per target), emitted only when fibers are used. No undefined symbol is added (§13). The layout is fixed and the cost is a constant.

| | aarch64 (both) | riscv64 lp64d |
|---|---|---|
| Saved | x19–x28, x29, x30, d8–d15 | ra, s0–s11, fs0–fs11 |
| Area | 160 bytes | 208 bytes |
| Under `[build] nofp` | 96 | 112 |

`sp` stays 16-aligned. Darwin's x18 is never touched. FPCR/fcsr are not switched. No unwind tables (`nounwind`); the initial context has x29/s0 = 0 and a zero return address so backtraces end. A switching return is `ret` on aarch64 and `jr ra` on riscv64.

aarch64 shapes:

```
__vestra_resume(x0 = rec) -> rec | 0
    save; str sp → rec.callerSP; ldr sp ← rec.fiberSP; restore; ret       // x0 unchanged
__vestra_pause(x0 = rec)
    save; str sp → rec.fiberSP; ldr sp ← rec.callerSP; restore; ret       // returns rec from resume
__vestra_fiber_entry                  // first resume "returns" here; x19 = rec, x20 = thunk
    blr x20 (env, rec)
    ldr sp ← rec.callerSP; restore; mov x0, #0; ret                       // resume gives nil
__vestra_on_worker(x0 = pack, x1 = thunk, x2 = rec)
    stp x29,x30,[sp,#-16]!; mov x29,sp
    ldr x9 ← rec.callerSP; mov sp,x9; blr x1
    mov sp,x29; ldp x29,x30,[sp],#16; ret
```

`callerSP` is the worker-stack top while the fiber runs. It is rewritten on every `resume` and read from the record on every use, so migration and nesting work. A resume made from a fiber is itself a non-suspending call, so it first moves to the outer fiber's `callerSP`; the inner fiber then uses the same worker stack below it, as §12.7 says.

`Fiber.start` moves `F` below the record, builds the initial context and runs nothing. `startBorrowed` stores only `{code, env}`. The **entry thunk** is a per-instance suspending function: call the body, destroy what is left of the captures, return. A `linear` `Fiber` is consumed by `resume` and rebuilt from the returned pointer.

**`@nofp`** (§12.3). Without `[build] nofp`, `pause` and `resume` are not `@nofp` on any target (calling either from a `@nofp` function is an error); `start`, `startBorrowed`, `stackSize` and `stackAddress` may be used there, and `start`'s move of the closure then uses no vector register. Under build-wide `nofp` all six are `@nofp` and the switch saves only integer registers.

## 4. Call lowering in suspending functions

A MIR instance is *suspending* when its instantiated row holds `Suspend`. It takes the record pointer as its last parameter (docs/09 §9.7 order).

- **Suspending callee:** an ordinary `call`.
- **Everything else** (functions, `@extern`, drop glue and `deinit`, `resume`, `start`, `name.access(f)`, the panic shim) goes through the worker. Per call signature, a `noinline` **thunk** `void(ptr pack)`: the caller stores arguments and the result slot into a `pack` alloca and calls `on_worker(pack, thunk, rec)`; the thunk makes the real call with the normal ABI. This handles stack arguments, `sret`, aggregates, floats, variadics and indirect calls without ABI-specific assembly.

**v1 rule: no ordinary code runs on a fiber stack.** The reserve is then pure margin. It also keeps a trap, a `resume` or an unbounded helper from running there. A later optimization may inline MIR leaf functions with no call, no check and bounded locals, charged against the reserve; LLVM must never decide this, and the thunk boundary stops it.

Attributes on suspending functions: `noinline` (one frame per instance); `"disable-tail-calls"`; `"no-builtins"`; `nooutline`; no stack probe.

**Compiler-inserted calls.** Copies and fills of constant size up to a threshold (256 bytes) use `llvm.memcpy.inline` / `memset.inline`; larger or dynamic ones go through a thunk. `nofp`, 128-bit and similar helper calls are explicit thunked calls, or `[unimplemented]`.

**Thread-locals.** A compiler may keep the thread pointer or a TLV address in a callee-saved register across `pause`, which after migration reads the old thread's variable. So no suspending function's IR holds a thread-local address: `name.access(f)` is one ordinary (thunked) call, whose body takes the address and calls `f`. A run test migrates a fiber and reads a `@thread_local`.

`Fiber.pause()` calls `__vestra_pause(rec)` directly, since it must save the fiber stack.

**Checked mechanically**, in every build, by the compiler itself (`VestraLLVM/Gates.swift`); a failure is an internal error and nothing is written:
- the assembly, made from a copy of the module, is read: a suspending function calls only suspending functions, `__vestra_on_worker` and `__vestra_pause`, calls through a register no more often than it calls a suspending function value, and never realigns `sp`;
- suspending IR holds no address of thread-local storage, and nothing ends the lifetime of the pinned block (§13); its assembly holds no thread-local relocation or register;
- every suspending frame is at least the size of its pinned block;
- in every function, no load or store at a constant offset goes past its stack slot.

## 5. Frame sizes, needs, budgets, recursion

### 5.1 Frame sizes

The `prologepilog` analysis remark, enabled once (`LLVMParseCommandLineOptions` with `-pass-remarks-analysis=prologepilog`) and read through `LLVMContextSetDiagnosticHandler`: "`N stack bytes in function 'f'`". It includes callee saves and works on Mach-O and ELF. A unit test pins the parse. A missing remark for a suspending function is an internal error. It **omits realignment**, so a suspending function never realigns: a local aligned above 16 gets a slot `maxAlign - 16` bytes larger, aligned to 16, and its address is rounded up in it. Lane operations there use vectors of at most 16 bytes, so that no spill asks for more. An x86_64 port must add the return address.

### 5.2 Locals that must count

§12.7 counts, at full size, a variable live across a suspending call or a pause as written, and a temporary from its creation until it is taken over or destroyed, even if an optimizer could remove them. The frame counted for a function is therefore the larger of the generated frame and its *floor* (`VestraMIR/FrameFloor.swift`), the sum of the sizes of the locals that count at any of its suspensions. It is computed from the MIR after drop elaboration, in every profile:

- MIR marks where the storage of the locals of a scope or statement ends (`scopeEnd`, on every way out). Nothing reads one afterwards before writing it whole (verifier rule 10).
- A local is *held* from any write of it until it is moved whole, dropped, dissolved, forgotten or ended; parameters are held on entry. At a suspension, what the call moves whole is taken away.
- A temporary that is then held counts. A binding, parameter or result counts if it is also live afterwards, is read by the call without being moved, or has its address taken anywhere.
- Flags, addresses and the fiber's record do not count, nor does anything in an adapter or method the compiler makes. A temporary that is only copied from, such as a `Trivial` value put into an aggregate, is held until its statement ends.

`audit --stack` says "frame X, counted Y (§12.7)" where the floor is the larger. A build that runs no pipeline keeps every local in a slot of its own, with no lifetime markers and no IR pass. An optimized build keeps what is live across a suspension in one block that no pass may split, promote or colour (§13); the rest is not counted, and may be removed or share room. Which is which is decided from MIR, not by the optimizer. Stack safety does not rest on either: the frame is read from the code that was generated. Suspending functions are `noinline` and are listed in `llvm.compiler.used`, so that none is dropped before its frame is read.

### 5.3 Summaries

```
need(f) = frame(f) + max over call sites of cost(site)
cost: suspending callee g     need(g), arguments substituted
      on_worker               16
      pause                   the saved area
      through param i         need of param i
      through dyn / fn        budget × factor + max(needs of closures passed)
```

A site's cost is the maximum of what it can do; `on_worker` and `pause` costs are constants of the target.

The result has the form `max(K0, Kᵢ + Pᵢ)`, where `Pᵢ` is the need of the i-th suspending `nonescaping` parameter that `f` calls or passes on. A function value held in an aggregate counts the largest. A small MIR dataflow gives each function-valued local its sources: closure instances and own parameters. Several sources take the maximum. Passing own parameter `j` into `g`'s parameter `i` contributes to `f`'s `Kⱼ`.

### 5.4 Solving at link time

The image is monomorphized into one object, so "link time" is after `emitObject` in `vestrac`:

1. Emit the main object. Every need constant is a load from an external hidden `i64` named `__vestra_need.<instance>.<term>`.
2. Solve bottom-up over strongly connected components of the *contributes-to* graph (direct calls, and closure → parameter flow). `Fiber.start` and `startBorrowed` bodies are roots, so they add no edge to the starter.
3. Report errors. Otherwise emit a second, data-only object defining the constants and link both. For `--emit-object`, merge with `ld -r` / `ld.lld -r`.

No function is compiled twice, and the loads cannot change frame sizes.

**Recursion:** any cycle is an error with its chain. Sema's check stays for early reporting; this one sees real instances.

**Budgets:** lowering puts `(instance, bytes, span)` obligations in `MIRProgram` for witnesses, conversions to `fn` or `dyn` types and closures formed under `@stack`. Every `K` of the instance, *or of the adapter in the slot*, must be ≤ `bytes × factor`. The argmax edge of each `K` is kept for the "chain responsible" diagnostic, and the largest live locals are named. The same data serves `vestrac audit --stack`. A budget includes the cost of switching.

## 6. The third word

A `nonescaping` value whose row holds `Suspend` is `{code, env, need: Int}`; `TargetLayout` and `Type.of` must agree. It is computed **at formation, at run time**, because a closure may capture and call another such value:

```
word = max(load K0, load K1 + captured1.word, …)
```

With no captured suspending values this is one load. Forwarding copies the word. Adapters:

- suspending closure to another row or error set: `load K_adapter + inner.word`;
- ordinary function or closure as suspending: `load K_adapter` (§12.7: the adapter's own);
- `fn` with `@stack(max: N)` as `nonescaping`: `load K_adapter + N × factor`.

`stackSize(of: f)` adds the §2 overhead to `f.word`, or to `load need(F)` for a concrete closure value.

## 7. Guard pages, probes, traps, threadbound

- Ordinary functions keep `probe-stack=inline-asm`. They run on worker or thread stacks, and `resume`'s save keeps the region below `callerSP` contiguous. The probe interval comes from the target's guard size (§13.3), fixed by the target.
- Fiber stacks have no guard. A wrong size is the caller breaking its obligation. Tests use canaries below `p`; no run-time check is emitted.
- A failed `check` or `panic` in a suspending function calls `__vestra_panic` through a thunk. The handler runs on the worker stack. Nothing unwinds.
- `@threadbound` needs no code. It is checked on VIL, with generic cases at instantiation. Code generation owes only the thread-local rule of §4. A later IR pass must not cache thread-dependent values across `pause` or a suspending call.

## 8. What goes into MIR

- `MIRFunction.suspendLocal: LocalID?`.
- `Rvalue.makeFunction(instance, env, need: NeedExpr?)`, where `NeedExpr` is a max of `(constant(instance, term), plus: local?)`.
- An indirect callee form (`code`, `env`, `need`, or `fn`/`dyn` with a budget).
- Fiber operations: start, startBorrowed, resume, pause, stackAddress, stackSize.
- `MIRProgram.budgets` and per-function call-site summaries with spans.

Worker-stack routing is *not* in MIR: codegen derives it from caller and callee. New verifier rules: the suspend local exists iff the function suspends; suspending callees, `pause` and `stackAddress` appear only there; no `asm` there; every suspending function value has a need.

## 9. Run tests

`compiler/RunTests/fiber_*.vst` for the host, with stacks in static buffers and output by `putchar`. `boot/` gets a ping-pong fiber on both QEMU machines. Each passes when exit status and output match exactly. From step 3 on, every fiber run test paints its stack and asserts high water ≤ `stackSize - reserve`.

| Test | Exit criterion |
|---|---|
| switch | start runs nothing; pause/resume interleave in order; `nil` at end; captures destroyed once, inside the fiber |
| registers | more than 12 integer and 8 float values survive many pauses, in the fiber and in the resumer |
| nested | a fiber resumes a fiber; both finish |
| worker | a callee using 100 KB runs from a fiber of exactly `stackSize`; canary below `p` intact |
| abi | more than 8 arguments, floats, `sret`, variadic `printf`, `deinit` |
| trap | exit by abort with the right line, from a fiber |
| migrate (host) | resumed on another pthread, a `@thread_local` reads that thread's value |
| aligned | a 64-aligned local in a suspending function stays within `stackSize - reserve` |
| needs | closures with different frames give different `stackSize`; each runs in exactly that; a closure forwarding a closure works |
| calls only | the checks of §4 pass on all three targets |
| errors | over budget through a generic instance and through an adapter fails at link with the chain; factor 4 accepts it in debug; instantiation recursion is reported |
| effects | F1–F8, given `main` drivers, run; R1–R32 are each rejected with their tag (R5 reports the right lines) |

`effects` and `errors` are separate exits.

## 10. Order of work

1. (Done) Step 5: closures, `dyn`, capabilities, adapters.
2. a. Switch routines and `on_worker`, tried with a hand-built record, `nofp` variant included. b. `Suspend` rows, `Fiber.start/resume/pause`, thunks, panic routing, `@thread_local`, the §4 checks. A fixed large buffer serves until step 3 (`stackSize` is not shipped before then).
3. Remark capture, the solver for direct calls, the data object, `stackSize`, `startBorrowed`; the high-water assertion.
4. Third word, parameter terms, adapters.
5. Budgets and recursion errors; `audit --stack`.
6. Freestanding boot tests (from step 2 on for aarch64 and riscv64); then effects programs.

## 11. The fourth review's corrections (SPEC.md at 5d49c9d, approved 2026-12-27)

SPEC.md §12.7 is the authority. Where it differs from the sections above:

1. Only a parameter, or a local initialized from one, may hold a suspending `nonescaping` function value (§7.4). Not a field, element, payload or call result. This replaces "a value held in an aggregate counts the largest" (§5.3); the checker's part.
2. `resume` never stays on a fiber's stack, not even within the reserve, and records where the worker's stack stands below any red zone: it is thunked like any ordinary call, and the routine stores `sp` below what it saves.
3. Storage of an ordinary call inlined into a suspending function must not stay allocated across a suspending call. No ordinary call is inlined into one: each is in a `noinline` thunk.
4. The red zone counts in the need and in the reserve. Suspending functions are `noredzone`, and the runtime routines use none. An x86_64 port must count one, or keep it off.
5. A thread-local address is found anew at each `access`: it is taken inside the function `access` lowers to.
6. `stackSize(of: f)` is a minimum for the bytes from `p` upward, `p` aligned to 16, with the record, the reserve, the adapters that `start` or `startBorrowed` form and alignment above 16. `start` and `stackSize` take the need of the same entry.
7. `@nofp` code expands its copies and comparisons and calls no `memcpy` or the like, except under a build-wide `nofp` (§12.3). That covers what the compiler generates and `@nofp` code reaches.
8. On a processor that always pushes onto the current stack, the reserve has room for that frame. No such target is supported yet.

## 12. Open points

- macOS signal handlers installed by system libraries without `SA_ONSTACK` can overflow a fiber stack; §12.7 accepts that this is undetected, so tests do not rely on signals.
- `@interrupt` on a fiber: aarch64 and riscv64 enter on the current `sp`; a kernel arranges `SP_EL1` or an `mscratch` trampoline (§12.7 obligation 4). The compiler adds nothing.
- Dynamic linking (need of opaque and replaceable callees, record fields for reserve and factor) is out of scope. The budget path already matches what those need.

## 13. Optimizing suspending frames (built 2026-12-28)

Only where an LLVM pipeline runs (`--release`, `-O1` and above, `optimize`). Frames were large mostly because of statement temporaries and a pack for every worker call; variables live across a pause are a small part.

1. **Classes, from MIR** (`VestraMIR/FrameStorage.swift`). Class A is what is live after a `pause` or a suspending call, without its destination. A local whose address is held (`&`, a view, a `dyn`, a closure's capture, an argument by pointer) is taken to live as long as the function, since MIR has no scope ends: it is class A if it may have been accessed before a suspension or by it. The rest is class B. This can count more than §12.7's liveness. It can also hold less than §12.7 counts, as for a temporary that lasts to the end of its statement but is not read after the pause; the floor of §5.2 makes up for that in the need. A build without a pipeline, where every local has a slot, fails as an internal error if a frame is below its floor.
2. **Markers.** A class B local whose address is not held, and that is written whole before it is read, has `llvm.lifetime.start` and `end` around the statements that need it. A `@bits` or union aggregate is not a whole write.
3. **The pinned block.** Class A is one alloca with offsets the compiler fixes (one aligned above 16 has its own). Its address goes to empty inline assembly, so it escapes: it is never split or promoted, and without markers it is never coloured.
4. **Packs.** A function has one pack for all its thunks, and a panic thunk has none. A class B scalar or address whose address is not held goes by value: the thunk has a slot of its own for it, and writes the result back through the pack.
5. **Passes.** Suspending functions are `optnone` while `default<O2>` runs. Then the attribute is removed, `sroa,early-cse,instcombine,simplifycfg,gvn,dse,adce` run on each by itself, and code generation optimizes it. No inliner, interprocedural pass, loop idiom or vectorizer runs on them. `noinline`, `no-builtins`, `disable-tail-calls`, `nooutline` and `noredzone` stay.
6. **Copies.** SROA rewrites `llvm.memcpy.inline` as `llvm.memcpy`, which may become a call. Afterwards each copy or fill of constant length in a suspending function is put back to the inline intrinsic. The assembly check of §4 is what found this.

**Limits.** Aggregates passed by pointer (most temporaries of a call that takes a struct or array) still have a slot each for the whole function; the scope ends in MIR would let them share, but code generation does not use them yet. Backend tail duplication of a block with a call through a value would make the §4 count of such calls fail the build (it has not happened).
