/// Target architecture & ABI parameters shared across Sema, Comptime, and LLVM lowering.
public struct TargetConfig: Hashable, Sendable {
    public enum Endianness: String, Sendable {
        case little
        case big
    }

    public let triple: String
    public let pointerBits: Int
    public let endianness: Endianness
    /// What `cfg.os` is where a manifest names a system of its own (§13.2).
    public var osOverride: String? = nil
    /// The baseline processor, where a manifest names one (§13.2).
    public var cpu: String? = nil
    /// The guard size, where a manifest gives one (§9.1).
    public var guardSize: Int? = nil
    /// Whether the system gives a thread its thread-local block (§13.2).
    public var threadLocal = true
    /// The image that every program for the target is loaded with (§13.3).
    public var system: SystemImage? = nil

    public struct SystemImage: Hashable, Sendable {
        /// The folder of its package, and its name in the manifest there.
        public var package: String
        public var image: String

        public init(package: String, image: String) {
            self.package = package
            self.image = image
        }
    }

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

    /// The name of the host target in `TargetConfig.known`.
    public static var hostName: String {
        #if os(macOS)
        #if arch(x86_64)
        return "x86_64-macos"
        #else
        return "aarch64-macos"
        #endif
        #elseif os(Linux)
        #if arch(arm64)
        return "aarch64-linux"
        #elseif arch(riscv64)
        return "riscv64-linux"
        #else
        return "x86_64-linux"
        #endif
        #elseif os(Windows)
        #if arch(arm64)
        return "aarch64-windows"
        #else
        return "x86_64-windows"
        #endif
        #else
        return "aarch64-macos"
        #endif
    }

    /// The target configuration of the host machine.
    public static var host: TargetConfig {
        known[hostName] ?? .macOSArm64
    }
}

extension TargetConfig {
    /// The targets the compiler knows by name (§13.2).
    public static let known: [String: TargetConfig] = {
        var all: [String: TargetConfig] = [:]
        for (arch, apple) in [("aarch64", "arm64"), ("x86_64", "x86_64")] {
            all["\(arch)-macos"] = TargetConfig(triple: "\(apple)-apple-macosx14.0.0", pointerBits: 64)
        }
        for arch in ["aarch64", "x86_64", "riscv64"] {
            all["\(arch)-linux"] = TargetConfig(triple: "\(arch)-unknown-linux-gnu", pointerBits: 64)
            all["\(arch)-freestanding"] = TargetConfig(triple: "\(arch)-unknown-none-elf", pointerBits: 64)
        }
        for arch in ["aarch64", "x86_64"] {
            all["\(arch)-windows"] = TargetConfig(triple: "\(arch)-pc-windows-msvc", pointerBits: 64)
        }
        for arch in ["aarch64", "x86_64"] {
            all["\(arch)-uefi"] = TargetConfig(triple: "\(arch)-unknown-uefi", pointerBits: 64)
        }
        all["arm-freestanding"] = TargetConfig(triple: "arm-unknown-none-eabi", pointerBits: 32)
        all["wasm32-freestanding"] = .wasm32
        return all
    }()

    /// `cfg.arch`, `cfg.os` and `cfg.endian`, as the names of their cases.
    public var archName: String {
        for (prefix, name) in [("arm64", "aarch64"), ("aarch64", "aarch64"), ("x86_64", "x86_64"), ("riscv64", "riscv64"), ("wasm32", "wasm32")]
        where triple.hasPrefix(prefix) { return name }
        return "arm"
    }

    /// No operating system was started before the program: freestanding, and
    /// UEFI, which is treated as it is but where §13.2 says.
    public var isBare: Bool { triple.contains("-none-") || isUEFI }
    /// The systems whose way to start, end and load a program is known (§13.2).
    public static let knownSystems: Set<String> = ["macos", "linux", "windows"]
    /// Bare, and not said to be one of those.
    public var hasNoKnownSystem: Bool { isBare && !Self.knownSystems.contains(osName) }
    public var isUEFI: Bool { triple.contains("uefi") }

    public var osName: String {
        if let osOverride { return osOverride }
        if triple.contains("macosx") || triple.contains("darwin") { return "macos" }
        if triple.contains("linux") { return "linux" }
        if triple.contains("windows") { return "windows" }
        if triple.contains("uefi") { return "uefi" }
        return "freestanding"
    }
}

/// The configuration of the package a file belongs to (§13.2).
public struct PackageConfig: Sendable, Hashable {
    public var name: String
    public var root: String
    public var declaredFeatures: [String] = []
    /// Each option's values, the first being the default.
    public var declaredOptions: [(name: String, values: [String])] = []
    public var features: Set<String> = []
    public var options: [String: String] = [:]
    public var forbid: [String] = []
    public var comptimeSteps: Int? = nil
    /// The packages its modules may import.
    public var dependencies: Set<String> = []
    /// That of the build it comes from, if that is another (§13.1).
    public var profile: String? = nil

    public init(name: String, root: String) {
        self.name = name
        self.root = root
    }

    public static func == (a: PackageConfig, b: PackageConfig) -> Bool {
        a.name == b.name && a.features == b.features && a.options == b.options
    }

    public func hash(into hasher: inout Hasher) {
        hasher.combine(name)
        hasher.combine(features)
        hasher.combine(options)
    }
}

/// What a build is given besides its sources. A package manifest states these;
/// without one the command line does.
public struct BuildInputs: Sendable {
    public var profile = "debug"
    public var features: Set<String> = []
    public var options: [String: String] = [:]
    /// What `embedBytes` paths are relative to.
    public var packageRoot: String? = nil
    /// The package of each file, when there is a manifest.
    public var packages: [FileID: PackageConfig] = [:]
    /// Every name `cfg.os` may be compared with.
    public var systems: [String] = []
    /// `[build] nofp`: the whole build is `@nofp`.
    /// Whether the package `image` is the one of the toolchain (§13.4).
    public var opensImages = false
    public var noFloat = false

    public init() {}

    public func profile(in file: FileID) -> String { packages[file]?.profile ?? profile }
    public func features(in file: FileID) -> Set<String> { packages[file]?.features ?? features }
    public func option(_ key: String, in file: FileID) -> String? {
        if let package = packages[file] { return package.options[key] }
        return options[key]
    }
    public func root(of file: FileID) -> String? { packages[file]?.root ?? packageRoot }
}
