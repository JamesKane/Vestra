import VestraCore

// The routines that switch stacks, as module-level assembly (docs/10-fibers.md
// §3). The record at the top of a fiber's stack is
// `{fiberSP, callerSP, base, entry, env}`, and is also the `Fiber` and the word
// that `Suspend` is.

public struct FiberRuntime: Sendable {
    public enum Arch: Sendable { case aarch64, riscv64, x86_64 }

    public let arch: Arch
    /// A Mach-O symbol, which carries a `_`.
    public let isMachO: Bool
    /// COFF, as UEFI has it. On `x86_64` the routines keep the System V
    /// convention, which they are called by, and call Vestra code by the
    /// Microsoft one.
    public let isCOFF: Bool
    /// Under `[build] nofp` a switch saves integer registers only.
    public let noFloat: Bool

    /// Bytes below the need that every fiber stack has (§12.7). It is part of
    /// the ABI between images, so it is one constant in every build.
    public static let reserve = 512
    public static let recordSize = 48
    public static let callerSPOffset = 8
    public static let baseOffset = 16
    public static let entryOffset = 24
    public static let environmentOffset = 32
    /// What `__vestra_on_worker` leaves on the fiber's stack.
    public static let onWorkerSize = 16

    public init?(target: TargetConfig, noFloat: Bool) {
        switch target.archName {
        case "aarch64": arch = .aarch64
        case "riscv64": arch = .riscv64
        case "x86_64": arch = .x86_64
        default: return nil
        }
        // The assembly is for Mach-O, ELF and the COFF of UEFI.
        guard target.hasNoKnownSystem || ["macos", "linux", "freestanding"].contains(target.osName) else { return nil }
        isMachO = target.triple.contains("apple")
        isCOFF = target.isUEFI
        self.noFloat = noFloat
    }

    /// The bytes a switch keeps on the stack it leaves.
    public var savedSize: Int {
        switch arch {
        case .aarch64: return noFloat ? 96 : 160
        case .riscv64: return noFloat ? 112 : 208
        // Six registers and, on top, where a `ret` goes: no vector register is
        // kept across a call.
        case .x86_64: return 56
        }
    }

    /// The registers a switch keeps, and where in the saved area.
    private var saved: [(register: String, offset: Int)] {
        var names: [String]
        switch arch {
        case .aarch64:
            names = (19...30).map { "x\($0)" }
            if !noFloat { names += (8...15).map { "d\($0)" } }
        case .riscv64:
            names = ["ra"] + (0...11).map { "s\($0)" }
            if !noFloat { names += (0...11).map { "fs\($0)" } }
        case .x86_64:
            // In the order they are popped.
            names = ["r15", "r14", "r13", "r12", "rbx", "rbp", "ret"]
        }
        return names.enumerated().map { ($0.element, $0.offset * 8) }
    }

    /// Where a register of the saved area is, from the stack pointer.
    public func offset(of register: String) -> Int { saved.first { $0.register == register }!.offset }

    /// The routines are called as System V has it, also where the target's C
    /// convention is another.
    public var callsAsSystemV: Bool { isCOFF && arch == .x86_64 }

    public var symbolPrefix: String { isMachO ? "_" : "" }

    /// What a first `resume` is to "return" to.
    public static let entryName = "__vestra_fiber_entry"
    public static let resumeName = "__vestra_resume"
    public static let pauseName = "__vestra_pause"
    public static let onWorkerName = "__vestra_on_worker"

    public var assembly: String {
        var out = ".text\n.p2align \(arch == .x86_64 ? 4 : 2)\n"
        func begin(_ name: String) {
            let symbol = symbolPrefix + name
            out += ".globl \(symbol)\n"
            if isMachO {
                out += ".private_extern \(symbol)\n"
            } else if isCOFF {
                out += ".def \(symbol)\n.scl 2\n.type 32\n.endef\n"
            } else {
                out += ".hidden \(symbol)\n.type \(symbol), %function\n"
            }
            out += "\(symbol):\n"
        }
        func end(_ name: String) {
            let symbol = symbolPrefix + name
            if !isMachO && !isCOFF { out += ".size \(symbol), . - \(symbol)\n" }
        }
        func line(_ text: String) { out += "    " + text + "\n" }
        func registers(_ store: Bool) {
            for (name, offset) in saved {
                switch arch {
                case .aarch64: line("\(store ? "str" : "ldr") \(name), [sp, #\(offset)]")
                case .x86_64: break  // Pushed and popped.
                case .riscv64:
                    let op = name.hasPrefix("f") ? (store ? "fsd" : "fld") : (store ? "sd" : "ld")
                    line("\(op) \(name), \(offset)(sp)")
                }
            }
        }
        func save() {
            line(arch == .aarch64 ? "sub sp, sp, #\(savedSize)" : "addi sp, sp, -\(savedSize)")
            registers(true)
        }
        func restore() {
            registers(false)
            line(arch == .aarch64 ? "add sp, sp, #\(savedSize)" : "addi sp, sp, \(savedSize)")
        }
        /// `x86_64`: the call has pushed where to go back to.
        func push() { for (name, _) in saved.reversed() where name != "ret" { line("pushq %\(name)") } }
        func pop() { for (name, _) in saved where name != "ret" { line("popq %\(name)") } }
        switch arch {
        case .x86_64:
            // Whatever a module-level `asm` before this left.
            out += ".att_syntax\n"
            begin(Self.resumeName)
            push()
            line("movq %rsp, \(Self.callerSPOffset)(%rdi)")
            line("movq (%rdi), %rsp")
            pop()
            line("retq")
            end(Self.resumeName)
            // `resume` gives what `pause` was given.
            begin(Self.pauseName)
            push()
            line("movq %rsp, (%rdi)")
            line("movq \(Self.callerSPOffset)(%rdi), %rsp")
            pop()
            line("movq %rdi, %rax")
            line("retq")
            end(Self.pauseName)
            // rbx is the record, r12 the body and r13 its environment.
            begin(Self.entryName)
            if isCOFF {
                // With the 32 bytes the callee may write over its return.
                line("movq %r13, %rcx")
                line("movq %rbx, %rdx")
                line("subq $32, %rsp")
            } else {
                line("movq %r13, %rdi")
                line("movq %rbx, %rsi")
            }
            line("callq *%r12")
            line("movq \(Self.callerSPOffset)(%rbx), %rsp")
            pop()
            line("xorl %eax, %eax")
            line("retq")
            end(Self.entryName)
            begin(Self.onWorkerName)
            line("pushq %rbp")
            line("movq %rsp, %rbp")
            line("movq \(Self.callerSPOffset)(%rdx), %rsp")
            line("andq $-16, %rsp")
            if isCOFF {
                line("movq %rdi, %rcx")
                line("subq $32, %rsp")
            }
            line("callq *%rsi")
            line("movq %rbp, %rsp")
            line("popq %rbp")
            line("retq")
            end(Self.onWorkerName)
        case .aarch64:
            // `x0` passes through: `resume` gives what `pause` was given.
            begin(Self.resumeName)
            save()
            line("mov x9, sp")
            line("str x9, [x0, #\(Self.callerSPOffset)]")
            line("ldr x9, [x0]")
            line("mov sp, x9")
            restore()
            line("ret")
            end(Self.resumeName)
            begin(Self.pauseName)
            save()
            line("mov x9, sp")
            line("str x9, [x0]")
            line("ldr x9, [x0, #\(Self.callerSPOffset)]")
            line("mov sp, x9")
            restore()
            line("ret")
            end(Self.pauseName)
            // x19 is the record, x20 the body and x21 its environment.
            begin(Self.entryName)
            line("mov x0, x21")
            line("mov x1, x19")
            line("blr x20")
            line("ldr x9, [x19, #\(Self.callerSPOffset)]")
            line("mov sp, x9")
            restore()
            line("mov x0, #0")
            line("ret")
            end(Self.entryName)
            begin(Self.onWorkerName)
            line("stp x29, x30, [sp, #-16]!")
            line("mov x29, sp")
            line("ldr x9, [x2, #\(Self.callerSPOffset)]")
            line("mov sp, x9")
            line("blr x1")
            line("mov sp, x29")
            line("ldp x29, x30, [sp], #16")
            line("ret")
            end(Self.onWorkerName)
        case .riscv64:
            begin(Self.resumeName)
            save()
            line("sd sp, \(Self.callerSPOffset)(a0)")
            line("ld sp, 0(a0)")
            restore()
            line("jr ra")
            end(Self.resumeName)
            begin(Self.pauseName)
            save()
            line("sd sp, 0(a0)")
            line("ld sp, \(Self.callerSPOffset)(a0)")
            restore()
            line("jr ra")
            end(Self.pauseName)
            // s1 is the record, s2 the body and s3 its environment.
            begin(Self.entryName)
            line("mv a0, s3")
            line("mv a1, s1")
            line("jalr s2")
            line("ld sp, \(Self.callerSPOffset)(s1)")
            restore()
            line("li a0, 0")
            line("jr ra")
            end(Self.entryName)
            begin(Self.onWorkerName)
            line("addi sp, sp, -16")
            line("sd ra, 8(sp)")
            line("sd s0, 0(sp)")
            line("mv s0, sp")
            line("ld sp, \(Self.callerSPOffset)(a2)")
            line("jalr a1")
            line("mv sp, s0")
            line("ld ra, 8(sp)")
            line("ld s0, 0(sp)")
            line("addi sp, sp, 16")
            line("ret")
            end(Self.onWorkerName)
        }
        return out
    }

    /// The registers a new fiber starts with: the record, the body and its
    /// environment, and where to "return" to. The frame pointer and the rest
    /// are zero, so a backtrace ends.
    public var initialRegisters: (record: String, body: String, environment: String, link: String) {
        switch arch {
        case .aarch64: return ("x19", "x20", "x21", "x30")
        case .riscv64: return ("s1", "s2", "s3", "ra")
        case .x86_64: return ("rbx", "r12", "r13", "ret")
        }
    }
}
