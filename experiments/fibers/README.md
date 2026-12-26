# Split-stack fibers: a cost prototype

**Question.** The first draft of SPEC.md §12.6 gave each fiber a guarded stack. Could a fiber be
much smaller if only *suspending* functions ran on its stack, and every other
call ran on the worker's? The capability row (`using Suspend`) already tells the
two apart.

**Answer.** Yes, on this machine and for this small call chain. Run `make run`.
SPEC.md §12.7 now specifies the split-stack design on the strength of this.

## Results

Apple M4 Max, 16 KB pages, Apple clang 21, `-O2`, 2026-12-26. Three runs on a
machine that was also doing other work (load about 9 on 16 cores).

| | State machine (hand-written) | Split stack | Guarded stack |
|---|---:|---:|---:|
| Memory per sleeping fiber | 16 B | 360 B | 16,432 B |
| Create and first run | 2–3 ns | 40 ns | 1,730–1,840 ns |
| Resume, format a row, suspend (100,000 fibers, random order) | 118–122 ns | 256–280 ns | 436–478 ns |
| The same with 1,000,000 fibers | 170 ns (one run) | 326–334 ns | not run |

| Operation | Cost |
|---|---:|
| Switch, one way | 6.2 ns |
| Call a trivial function: same stack / worker's stack | 0.8–1.0 / 1.3–1.4 ns |
| Call a formatting function: same stack / worker's stack | 104–105 / 103–106 ns |

The formatting work is about 105 ns of every "resume" figure. The same chain on
one ordinary stack reaches 2,576 bytes deep; split, it reaches 352.

## What it showed

1. **The exact size can be computed.** `size.py` adds up the frame sizes clang
   reports. It got 352 bytes, and painting the stack found 352 used.
2. **Running other code on the worker's stack is cheap:** about 0.5 ns a call.
3. **`ret` is wrong for the switch.** It always mispredicts. `br x30` took the
   switch from 10.7 to 6.2 ns.
4. **The compiler's own helper calls are a real hazard.** `helper_probe.c` zeroes
   a 2 KB local, and clang calls `bzero` and stack-protector functions that the
   source never names. They would run on the fiber's stack uncounted. `size.py`
   fails the build on any call it does not know.

## What it does not show

- The chain is four small functions, split by hand with a macro. Real suspending
  functions with large locals will need more. Big locals are the thing to watch.
- One worker, no work stealing, no interruption, no I/O.
- `call_on` passes one pointer. Arguments passed on the stack need copying, results
  returned through memory or several registers need handling, and debuggers and
  profilers need unwind information that crosses the switch. None of it is tried.
- `size.py` is told the call chain. A compiler must derive it, and must handle
  `dyn` budgets and recursion.
- The state machine is flattened by hand and is a lower bound. A generated one
  for nested calls would be larger.
- Guarded stacks touch one 16 KB page here. With 4 KB pages they would be
  smaller, though still at least a page each.
- Signals and interrupts must not run on a fiber's stack. Nothing here tests it.
- A target enforcing branch-target identification needs a landing pad for `br`.
