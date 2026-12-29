import Foundation
import Testing
@testable import VestraDriver

/// What the second blind kernel pilot hit (2026-12-29) and needs more than one
/// target to show. The rest is `RunTests/pilotbugs.vst`.
@Suite("Second blind pilot")
struct PilotBugTests {
    /// The arm of a `comptime if` that a target leaves out names what it has not,
    /// and a label in a template survives the inlining of its function.
    @Test(arguments: ["aarch64-freestanding", "x86_64-freestanding"])
    func builds(_ target: String) throws {
        let dir = FileManager.default.temporaryDirectory.appendingPathComponent("vestra-pilot-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: dir, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: dir) }
        let files = [
            "Vestra.toml": """
            [package]
            name = "k"
            targets = ["aarch64-freestanding", "x86_64-freestanding"]
            [modules]
            "k" = ["main.vst"]
            "k.arm" = ["arm.vst"]
            "k.x86" = ["x86.vst"]
            [[image]]
            name = "k"
            kind = "program"
            entry = "_start"
            """,
            "arm.vst": """
            @when(cfg.arch == .aarch64)
            module k.arm

            public func park() -> Never {
                // Safety: it waits for ever.
                with Asm {
                    asm(options: [noreturn]) {
                        \"\"\"
                        .Lpark:
                        wfe
                        b .Lpark
                        \"\"\"
                    }
                }
            }
            """,
            "x86.vst": """
            @when(cfg.arch == .x86_64)
            module k.x86

            public func park() -> Never {
                // Safety: it waits for ever.
                with Asm {
                    asm(options: [noreturn]) {
                        \"\"\"
                        .Lpark:
                        hlt
                        jmp .Lpark
                        \"\"\"
                    }
                }
            }
            """,
            "main.vst": """
            module k
            @when(cfg.arch == .aarch64) import k.arm
            @when(cfg.arch == .x86_64) import k.x86

            func halt() -> Never {
                comptime if cfg.arch == .aarch64 { arm.park() } else { x86.park() }
            }

            @panic_handler @nopanic func onPanic(_ file: StrConst, _ line: UInt32) -> Never {
                // Safety: it stops here.
                with Asm {
                    comptime if cfg.arch == .aarch64 {
                        asm(options: [noreturn]) {
                            \"\"\"
                            .Lstop:
                            b .Lstop
                            \"\"\"
                        }
                    } else {
                        asm(options: [noreturn]) {
                            \"\"\"
                            .Lstop:
                            jmp .Lstop
                            \"\"\"
                        }
                    }
                }
            }

            // Several places that trap, so that the handler is called from each.
            @inline(.never) func sum(_ a: Int, _ b: Int) -> Int { a + b }
            @inline(.never) func product(_ a: Int, _ b: Int) -> Int { a * b }

            // The input is not known, so every check stays.
            @symbol("_start") @extern("C") public func start(_ x: Int) -> Never {
                if sum(x, 2) == product(x, 4) { halt() }
                halt()
            }
            """,
        ]
        for (name, text) in files {
            try text.write(to: dir.appendingPathComponent(name), atomically: true, encoding: .utf8)
        }
        for profile in [[], ["--release"]] {
            #expect(Driver.run(arguments: ["build", "--package", dir.path, "--target", target, "-o", dir.appendingPathComponent("image").path] + profile) == 0, "\(profile)")
        }
    }
}
