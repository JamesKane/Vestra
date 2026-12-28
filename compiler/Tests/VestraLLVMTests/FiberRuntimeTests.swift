import Foundation
import Testing
import VestraCore
import VestraLLVM

/// The switch routines, driven from C with a record built by hand
/// (docs/10-fibers.md §3).
@Suite("Fiber switch routines")
struct FiberRuntimeTests {
    private static let llvm = ProcessInfo.processInfo.environment["LLVM_BIN"] ?? "/opt/homebrew/opt/llvm/bin"

    private func driver(_ runtime: FiberRuntime) -> String {
        """
        #include <stdint.h>
        #include <stdio.h>
        #include <string.h>
        void *__vestra_resume(void *);
        void __vestra_pause(void *);
        void __vestra_fiber_entry(void);
        void __vestra_on_worker(void *, void (*)(void *), void *);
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
                __vestra_pause(rec);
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
                fiber = __vestra_resume(fiber);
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
        try driver(runtime).write(to: source, atomically: true, encoding: .utf8)
        let built = try run("/usr/bin/cc", ["-O1", assembly.path, source.path, "-o", binary.path])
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
