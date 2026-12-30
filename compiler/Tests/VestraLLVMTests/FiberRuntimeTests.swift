import Foundation
import Testing
import VestraCore
import VestraLLVM

/// The switch routines, driven from C with a record built by hand
/// (docs/10-fibers.md §3).
@Suite("Fiber switch routines")
struct FiberRuntimeTests {
    private static let llvm: String = {
        if let env = ProcessInfo.processInfo.environment["LLVM_BIN"], !env.isEmpty { return env }
        for candidate in ["/opt/homebrew/opt/llvm/bin", "/usr/local/opt/llvm/bin", "/usr/bin"] {
            if FileManager.default.isExecutableFile(atPath: candidate + "/clang") { return candidate }
        }
        return "/usr/bin"
    }()

    /// `probe(arg, f, seed, &result, floats)` sets every register that a callee
    /// saves, calls `f(arg)` and counts those that came back changed.
    private static let probe = """
            .text
            .p2align 2
            .globl _probe
        _probe:
            stp x29, x30, [sp, #-192]!
            mov x29, sp
            stp x19, x20, [sp, #16]
            stp x21, x22, [sp, #32]
            stp x23, x24, [sp, #48]
            stp x25, x26, [sp, #64]
            stp x27, x28, [sp, #80]
            stp d8, d9, [sp, #96]
            stp d10, d11, [sp, #112]
            stp d12, d13, [sp, #128]
            stp d14, d15, [sp, #144]
            stp x2, x3, [sp, #160]
            str x4, [sp, #176]
            add x19, x2, #1
            add x20, x2, #2
            add x21, x2, #3
            add x22, x2, #4
            add x23, x2, #5
            add x24, x2, #6
            add x25, x2, #7
            add x26, x2, #8
            add x27, x2, #9
            add x28, x2, #10
            cbz x4, 1f
            add x9, x2, #11
            fmov d8, x9
            add x9, x2, #12
            fmov d9, x9
            add x9, x2, #13
            fmov d10, x9
            add x9, x2, #14
            fmov d11, x9
            add x9, x2, #15
            fmov d12, x9
            add x9, x2, #16
            fmov d13, x9
            add x9, x2, #17
            fmov d14, x9
            add x9, x2, #18
            fmov d15, x9
        1:  blr x1
            ldp x2, x3, [sp, #160]
            str x0, [x3]
            mov x0, #0
            add x9, x2, #1
            cmp x19, x9
            cinc x0, x0, ne
            add x9, x2, #2
            cmp x20, x9
            cinc x0, x0, ne
            add x9, x2, #3
            cmp x21, x9
            cinc x0, x0, ne
            add x9, x2, #4
            cmp x22, x9
            cinc x0, x0, ne
            add x9, x2, #5
            cmp x23, x9
            cinc x0, x0, ne
            add x9, x2, #6
            cmp x24, x9
            cinc x0, x0, ne
            add x9, x2, #7
            cmp x25, x9
            cinc x0, x0, ne
            add x9, x2, #8
            cmp x26, x9
            cinc x0, x0, ne
            add x9, x2, #9
            cmp x27, x9
            cinc x0, x0, ne
            add x9, x2, #10
            cmp x28, x9
            cinc x0, x0, ne
            ldr x4, [sp, #176]
            cbz x4, 2f
            add x9, x2, #11
            fmov x10, d8
            cmp x10, x9
            cinc x0, x0, ne
            add x9, x2, #12
            fmov x10, d9
            cmp x10, x9
            cinc x0, x0, ne
            add x9, x2, #13
            fmov x10, d10
            cmp x10, x9
            cinc x0, x0, ne
            add x9, x2, #14
            fmov x10, d11
            cmp x10, x9
            cinc x0, x0, ne
            add x9, x2, #15
            fmov x10, d12
            cmp x10, x9
            cinc x0, x0, ne
            add x9, x2, #16
            fmov x10, d13
            cmp x10, x9
            cinc x0, x0, ne
            add x9, x2, #17
            fmov x10, d14
            cmp x10, x9
            cinc x0, x0, ne
            add x9, x2, #18
            fmov x10, d15
            cmp x10, x9
            cinc x0, x0, ne
        2:
            ldp x19, x20, [sp, #16]
            ldp x21, x22, [sp, #32]
            ldp x23, x24, [sp, #48]
            ldp x25, x26, [sp, #64]
            ldp x27, x28, [sp, #80]
            ldp d8, d9, [sp, #96]
            ldp d10, d11, [sp, #112]
            ldp d12, d13, [sp, #128]
            ldp d14, d15, [sp, #144]
            ldp x29, x30, [sp], #192
            ret

        """

    private func driver(_ runtime: FiberRuntime, floats: Bool) -> String {
        """
        #include <stdint.h>
        #include <stdio.h>
        #include <string.h>
        void *__vestra_resume(void *);
        void __vestra_pause(void *);
        void __vestra_fiber_entry(void);
        void __vestra_on_worker(void *, void (*)(void *), void *);
        long probe(void *, void *, long, void **, long);
        static _Alignas(16) char stack[65536];
        static uintptr_t low = (uintptr_t)stack, high = (uintptr_t)stack + sizeof stack;
        static int failures;
        static void check(int ok, const char *what) { if (!ok) { printf("failed: %s\\n", what); failures++; } }
        static int on_fiber(void) { char here; return (uintptr_t)&here >= low && (uintptr_t)&here < high; }
        static void thunk(void *pack) { check(!on_fiber(), "the thunk is on the worker"); *(int *)pack += 1; }
        static void body(void *env, void *rec) {
            int *count = env;
            check(on_fiber(), "the body is on the fiber");
            long a = *count + 10, b = a * 3, c = b * 5;
            for (int i = 0; i < 3; i++) {
                __vestra_on_worker(count, thunk, rec);
                void *unused;
                check(probe(rec, (void *)__vestra_pause, 1000 + i, &unused, \(floats ? 1 : 0)) == 0,
                      "the fiber's registers survive a pause");
                check(on_fiber(), "resumed on the fiber");
            }
            check(a == 10 && b == 30 && c == 150, "locals survive");
        }
        int main(void) {
            int count = 0;
            char *record = stack + sizeof stack - 48;
            char *context = record - \(runtime.savedSize);
            memset(context, 0, \(runtime.savedSize));
            *(void **)(context + \(runtime.offset(of: runtime.initialRegisters.record))) = record;
            *(void **)(context + \(runtime.offset(of: runtime.initialRegisters.body))) = (void *)body;
            *(void **)(context + \(runtime.offset(of: runtime.initialRegisters.environment))) = &count;
            *(void **)(context + \(runtime.offset(of: runtime.initialRegisters.link))) = (void *)__vestra_fiber_entry;
            *(void **)record = context;
            void *fiber = record;
            int resumes = 0;
            while (fiber) {
                void *next;
                check(probe(fiber, (void *)__vestra_resume, 2000 + resumes, &next, \(floats ? 1 : 0)) == 0,
                      "the resumer's registers survive the fiber");
                fiber = next;
                resumes++;
                check(!fiber || fiber == record, "resume gives the record");
            }
            check(resumes == 4 && count == 3, "three pauses");
            printf("%d\\n", failures);
            return failures != 0;
        }
        """
    }

    private func run(_ path: String, _ arguments: [String]) throws -> (Int32, String) {
        let process = Process()
        process.executableURL = URL(fileURLWithPath: path)
        process.arguments = arguments
        let pipe = Pipe()
        process.standardOutput = pipe
        process.standardError = pipe
        try process.run()
        let data = pipe.fileHandleForReading.readDataToEndOfFile()
        process.waitUntilExit()
        return (process.terminationStatus, String(decoding: data, as: UTF8.self))
    }

    private func scratch() throws -> URL {
        let made = FileManager.default.temporaryDirectory.appendingPathComponent("fiber-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: made, withIntermediateDirectories: true)
        return made
    }

    #if arch(arm64) && os(macOS)
    @Test(arguments: [false, true])
    func switchesOnTheHost(noFloat: Bool) throws {
        let runtime = try #require(FiberRuntime(target: .macOSArm64, noFloat: noFloat))
        let folder = try scratch()
        defer { try? FileManager.default.removeItem(at: folder) }
        let assembly = folder.appendingPathComponent("r.s"), source = folder.appendingPathComponent("d.c")
        let binary = folder.appendingPathComponent("d")
        try runtime.assembly.write(to: assembly, atomically: true, encoding: .utf8)
        try driver(runtime, floats: !noFloat).write(to: source, atomically: true, encoding: .utf8)
        let probe = folder.appendingPathComponent("p.s")
        try Self.probe.write(to: probe, atomically: true, encoding: .utf8)
        let built = try run("/usr/bin/cc", ["-O1", assembly.path, probe.path, source.path, "-o", binary.path])
        #expect(built.0 == 0, "\(built.1)")
        let ran = try run(binary.path, [])
        #expect(ran.0 == 0, "\(ran.1)")
        #expect(ran.1 == "0\n")
    }
    #endif

    @Test(arguments: [false, true])
    func assemblesForEveryTarget(noFloat: Bool) throws {
        let clang = Self.llvm + "/clang"
        guard FileManager.default.fileExists(atPath: clang) else { return }
        for (target, flags) in [
            (TargetConfig.macOSArm64, ["--target=arm64-apple-macosx14.0.0"]),
            (.x86_64Linux, ["--target=x86_64-unknown-linux-gnu"]),
            (.aarch64Linux, ["--target=aarch64-unknown-linux-gnu"]),
            (.aarch64BareMetal, ["--target=aarch64-unknown-none-elf"]),
            (.riscv64BareMetal, ["--target=riscv64-unknown-none-elf", "-march=rv64gc", "-mabi=lp64d"]),
        ] {
            let runtime = try #require(FiberRuntime(target: target, noFloat: noFloat))
            let folder = try scratch()
            defer { try? FileManager.default.removeItem(at: folder) }
            let assembly = folder.appendingPathComponent("r.s")
            try runtime.assembly.write(to: assembly, atomically: true, encoding: .utf8)
            let built = try run(clang, flags + ["-c", assembly.path, "-o", folder.appendingPathComponent("r.o").path])
            #expect(built.0 == 0, "\(built.1)")
        }
    }
}
