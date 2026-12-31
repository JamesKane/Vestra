# Code generation

```text
IR ──► legalize ──► select ──► leave SSA ──► allocate registers ──► frame ──► encode
```

```vestra
// ---- machine code

public enum Register {
    case virtual(UInt32)
    case physical(UInt16)
}

public enum MachineOperand {
    case register(Register, isDef: Bool)
    case immediate(Int64)
    case memory(base: Register, index: Register?, scale: UInt8, offset: Int32)
    case block(BlockId)
    case symbol(SymbolId, addend: Int32)
}

public struct MachineInst {
    public let opcode: UInt16
    public let operands: Range32
}

public struct FrameReport {
    public let function: FuncId
    public let bytes: UInt64
}

public protocol Target {
    func legalize(_ body: inout Body)
    func select(_ body: read Body, _ out: inout List[MachineInst])
    func allocateRegisters(_ code: inout List[MachineInst]) -> UInt64
    func writeAssembly(_ code: Span[MachineInst], _ out: inout List[UInt8])
}
```

## Legalization

Only types the target holds reach selection. Narrow integers are widened, with extension where the operation needs it. Wide ones are split into words, with carries, and division by a wide value calls a runtime helper. Vectors wider than the registers are split, or made scalar where there are none or `noFloatingPoint` is set. A volatile or atomic access that the target cannot make in one instruction is an error.

## Selection

A selector is a `match` over the instruction, with no `default`, one per target. It folds an operand into its user when the operand has one use and nothing between them may write what it reads.

At first the selectors are written by hand. If rules outgrow that, a tool that **generates Vestra source** from a rule file replaces them (SPEC §1 allows generators, and has no macros). The generated `match` keeps the same coverage check.

## Leaving SSA

Edges from a block with several successors to one with several predecessors are split. The arguments of each edge are one parallel copy, ordered so that no source is overwritten early, with a scratch register or an exchange for a cycle.

## Registers and frames

Linear scan over live intervals first; a better allocator in stage 6. Fixed registers come from the ABI and from assembly constraints. The allocator reports the frame it made. Every function that may run on a thread's stack touches its frame in steps no larger than the guard size (SPEC §9.1), unless it is `naked`.

## ABI

Placing arguments and results follows the signature's convention and attributes. Aggregates are already classified. What remains is assignment to registers and stack, extension, copies for `byValue`, variadic calls and definitions, callee-saved registers and interrupt entry.

## Fibers

`vestrac` now gets these from LLVM by the workarounds of [docs/10](../10-fibers.md). Vellum states them as rules. In a function with `suspending` set:

1. **Its frame size is reported** in a `FrameReport`, including saved registers, the pushed return address and any red zone.
2. No ordinary function is inlined into it, and no suspending one unless the stack need cannot grow (SPEC §12.7).
3. No tail call, no outlining, no realignment of the stack pointer.
4. A call to a function that is not suspending runs on the worker's stack, **including one that code generation adds**.
5. No thread-local address, or the thread pointer, is kept across a suspension.
6. Storage that is live across a suspension is not split, shared or removed where the count of SPEC §12.7 includes it. The floor computed from MIR still applies.

The stack need constants are symbols that the linker resolves, after it has solved the call graph ([objects.md](objects.md)). The second data object of docs/10 §5.4 is then not needed.

A backend that holds these by construction does not need to read its own assembly back to check them. The verifier checks the IR, and a test checks the output.

## Targets

| Target | Stage |
|---|---|
| `aarch64`, macOS and freestanding | 1 |
| `x86_64` | 2 |
| `riscv64` | 6 |

Vellum keeps its own tables of processors and features. `cpu` in a manifest (docs/08) and `@cpu` name entries in them; today they name LLVM's. A target also states its guard size, red zone, thread-local model, code model and which runtime helpers it has.

`noFloatingPoint` (`@nofp`, C's `-mgeneral-regs-only`) means no floating-point or vector register anywhere, copies included. `contractFloats` allows fused multiply-add where C does; it is never set for Vestra (SPEC §11).

## Runtime helpers

The memory routines, wide division and conversion, `fmod`, `fma` without hardware and `__chkstk` are written in Vestra, or in assembly where Vestra cannot say it. They replace those that `RuntimeHelpers.swift` now writes as LLVM IR. No other call is inserted to a symbol that the program does not name (SPEC §13).
