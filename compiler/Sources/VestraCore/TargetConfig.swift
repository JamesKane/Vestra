/// Target architecture & ABI parameters shared across Sema, Comptime, and LLVM lowering.
public struct TargetConfig: Hashable, Sendable {
    public enum Endianness: String, Sendable {
        case little
        case big
    }

    public let triple: String
    public let pointerBits: Int
    public let endianness: Endianness

    public init(triple: String, pointerBits: Int, endianness: Endianness = .little) {
        self.triple = triple
        self.pointerBits = pointerBits
        self.endianness = endianness
    }

    public var pointerBytes: Int { pointerBits / 8 }

    public static let macOSArm64 = TargetConfig(
        triple: "arm64-apple-macosx14.0.0",
        pointerBits: 64,
        endianness: .little
    )

    public static let aarch64BareMetal = TargetConfig(
        triple: "aarch64-unknown-none-elf",
        pointerBits: 64,
        endianness: .little
    )

    public static let riscv64BareMetal = TargetConfig(
        triple: "riscv64-unknown-none-elf",
        pointerBits: 64,
        endianness: .little
    )

    public static let x86_64Linux = TargetConfig(
        triple: "x86_64-unknown-linux-gnu",
        pointerBits: 64,
        endianness: .little
    )

    public static let aarch64Linux = TargetConfig(
        triple: "aarch64-unknown-linux-gnu",
        pointerBits: 64,
        endianness: .little
    )

    public static let wasm32 = TargetConfig(
        triple: "wasm32-unknown-unknown",
        pointerBits: 32,
        endianness: .little
    )
}

extension TargetConfig {
    /// `cfg.arch`, `cfg.os` and `cfg.endian`, as the names of their cases.
    public var archName: String {
        for (prefix, name) in [("arm64", "aarch64"), ("aarch64", "aarch64"), ("x86_64", "x86_64"), ("riscv64", "riscv64"), ("wasm32", "wasm32")]
        where triple.hasPrefix(prefix) { return name }
        return "arm"
    }

    public var osName: String {
        if triple.contains("macosx") || triple.contains("darwin") { return "macos" }
        if triple.contains("linux") { return "linux" }
        if triple.contains("windows") { return "windows" }
        return "freestanding"
    }
}

/// What a build is given besides its sources. A package manifest is to state these.
public struct BuildInputs: Sendable {
    public var profile = "debug"
    public var features: Set<String> = []
    public var options: [String: String] = [:]
    /// What `embedBytes` paths are relative to.
    public var packageRoot: String? = nil

    public init() {}
}
