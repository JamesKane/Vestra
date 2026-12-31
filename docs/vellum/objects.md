# Assembly, objects and linking

## Inline assembly in the IR

```vestra
// ---- inline assembly

public enum AsmDialect { case intel, att }

public enum Constraint {
    case register
    case fixed(UInt16)
    case memory
    case immediate
}

public struct AsmOperand {
    public let constraint: Constraint
    public let isInput: Bool
    public let isOutput: Bool
    public let earlyClobber: Bool
}

public unique struct AsmBlock {
    public var template: List[UInt8]
    public var dialect: AsmDialect
    public var operands: List[AsmOperand]
    public var clobberedRegisters: List[UInt16]
    public var clobbersMemory: Bool
    public var clobbersFlags: Bool
    public var isVolatile: Bool
    public var noReturn: Bool
}
```

The instruction's arguments are the input operands in order, and its results the outputs. Each frontend translates its own syntax: Vestra's named operands and pinned registers (SPEC §12.3), and GNU constraint strings for C. `volatile` assembly is not removed and keeps its order among volatile operations. Unless it says otherwise, assembly may read and write any memory whose address can be known outside it.

`asm goto` is not included until something in use needs it.

## The assembler

Stage 1 writes assembly text and leaves the object to an external assembler, so that assembly blocks and the fiber switch work at once. Stage 3 replaces it with one for each architecture that offers:

- the syntax of SPEC §12.3: the target assembler's register names, numeric labels, Intel syntax and `.att_syntax`, `sym` and `const` operands, module-level blocks;
- the directives and macros that the supported C code uses, listed as they are added;
- an error for anything else, never a skipped line.

The compiler's own output goes through the same encoder, without passing through text. An encoding is checked against LLVM's assembler for as long as it is a dependency.

## Symbols

Linkage is `exported`, `weak` or `local`, with ELF visibility, a section, and `retain` to keep what nothing references. Aliases name a definition of the same module. Constructors and destructors are lists ordered by priority. Indirect functions and COMDAT groups are left out until something needs them.

## Object files

| Format | For |
|---|---|
| ELF | Linux and freestanding |
| Mach-O | macOS |
| COFF | UEFI |

Each writer emits sections, symbols, relocations and DWARF. Position-independent code and the thread-local models are chosen by the target.

## Archiver and reader

Static libraries with a symbol index, and enough reading of symbols and sections for builds and tests to do without `llvm-ar` and `llvm-readelf`.

## Linker

- **ELF:** static images, linker scripts, and `pie` images whose relocations are only relative (SPEC §13.2), with the checks that `PIEImage.swift` makes today.
- **PE/COFF:** UEFI applications.
- **Mach-O:** open (roadmap §16.5).

It drops unreferenced sections, keeps retained ones, and reports an undefined or twice-defined symbol by name. Before laying out the image it solves the **stack needs** of docs/10 §5: it takes each function's frame and suspending calls from the objects, rejects recursion, checks budgets with the chain that breaks them, and defines the constants.

Dynamic libraries (SPEC §13.1, §13.3–§13.5) are not designed here. They wait, as they do in the compiler.
