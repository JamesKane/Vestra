// swift-tools-version: 6.0
import Foundation
import PackageDescription

let llvmPrefix: String = {
    if let env = ProcessInfo.processInfo.environment["LLVM_PREFIX"], !env.isEmpty {
        return env
    }
    #if os(macOS)
    for candidate in ["/opt/homebrew/opt/llvm", "/usr/local/opt/llvm"] {
        if FileManager.default.fileExists(atPath: candidate + "/include/llvm-c/Core.h") {
            return candidate
        }
    }
    #else
    // Linux fallback: probe versioned LLVM installations (Fedora `/usr/lib64/llvm*`,
    // Debian/Ubuntu `/usr/lib/llvm-*`) and standard prefixes.
    func versionNumber(_ name: String) -> Int {
        Int(name.drop(while: { !$0.isNumber }).prefix(while: { $0.isNumber })) ?? 0
    }
    for (dir, prefix) in [("/usr/lib64", "llvm"), ("/usr/lib", "llvm-")] {
        if let entries = try? FileManager.default.contentsOfDirectory(atPath: dir) {
            let llvmDirs = entries
                .filter { $0.hasPrefix(prefix) }
                .sorted { (versionNumber($0), $0) > (versionNumber($1), $1) }
                .map { "\(dir)/\($0)" }
            for candidate in llvmDirs {
                if FileManager.default.fileExists(atPath: candidate + "/include/llvm-c/Core.h") {
                    return candidate
                }
            }
        }
    }
    for candidate in ["/usr/local", "/usr"] {
        if FileManager.default.fileExists(atPath: candidate + "/include/llvm-c/Core.h") {
            return candidate
        }
    }
    #endif
    return "/usr"
}()

let llvmInclude = llvmPrefix + "/include"
let llvmLib: String = {
    let lib64 = llvmPrefix + "/lib64"
    let lib = llvmPrefix + "/lib"
    #if !os(macOS)
    if FileManager.default.fileExists(atPath: lib64 + "/libLLVM.so")
        || (!FileManager.default.fileExists(atPath: lib + "/libLLVM.so")
            && FileManager.default.fileExists(atPath: lib64))
    {
        return lib64
    }
    #endif
    return lib
}()

let llvmCSettings: [CSetting] = [
    .unsafeFlags(["-I\(llvmInclude)"])
]

let llvmSwiftSettings: [SwiftSetting] = [
    .unsafeFlags(["-Xcc", "-I\(llvmInclude)"])
]

let llvmLinkerSettings: [LinkerSetting] = [
    .unsafeFlags(["-L\(llvmLib)", "-Xlinker", "-rpath", "-Xlinker", llvmLib]),
    .linkedLibrary("LLVM"),
]

let package = Package(
    name: "VestraCompiler",
    platforms: [
        .macOS(.v14)
    ],
    products: [
        .executable(name: "vestrac", targets: ["vestrac"]),
        .executable(name: "vestra-lsp", targets: ["vestra-lsp"]),
        .library(name: "VestraCore", targets: ["VestraCore"]),
        .library(name: "VestraDiagnostics", targets: ["VestraDiagnostics"]),
        .library(name: "VestraSyntax", targets: ["VestraSyntax"]),
        .library(name: "VestraFormat", targets: ["VestraFormat"]),
        .library(name: "VestraLSP", targets: ["VestraLSP"]),
        .library(name: "VestraSema", targets: ["VestraSema"]),
        .library(name: "VestraComptime", targets: ["VestraComptime"]),
        .library(name: "VestraVIL", targets: ["VestraVIL"]),
        .library(name: "VestraMIR", targets: ["VestraMIR"]),
        .library(name: "VestraLLVM", targets: ["VestraLLVM"]),
        .library(name: "VestraDriver", targets: ["VestraDriver"]),
    ],
    targets: [
        .systemLibrary(
            name: "CLLVM",
            path: "Sources/CLLVM"
        ),
        .target(
            name: "VestraCore"
        ),
        .target(
            name: "VestraDiagnostics",
            dependencies: ["VestraCore"]
        ),
        .target(
            name: "VestraSyntax",
            dependencies: ["VestraCore", "VestraDiagnostics"]
        ),
        .target(
            name: "VestraFormat",
            dependencies: ["VestraCore", "VestraDiagnostics", "VestraSyntax"]
        ),
        .target(
            name: "VestraLSP",
            dependencies: ["VestraCore", "VestraDiagnostics", "VestraSyntax", "VestraFormat"]
        ),
        .executableTarget(
            name: "vestra-lsp",
            dependencies: ["VestraLSP"]
        ),
        .target(
            name: "VestraSema",
            dependencies: ["VestraCore", "VestraDiagnostics", "VestraSyntax"]
        ),
        .target(
            name: "VestraComptime",
            dependencies: ["VestraCore", "VestraDiagnostics", "VestraSyntax", "VestraSema"]
        ),
        .target(
            name: "VestraVIL",
            dependencies: ["VestraCore", "VestraDiagnostics", "VestraSyntax", "VestraSema", "VestraComptime"]
        ),
        .target(
            name: "VestraMIR",
            dependencies: ["VestraCore", "VestraDiagnostics", "VestraSyntax", "VestraSema", "VestraComptime"]
        ),
        .target(
            name: "VestraLLVM",
            dependencies: ["CLLVM", "VestraCore", "VestraSyntax", "VestraSema", "VestraMIR"],
            cSettings: llvmCSettings,
            swiftSettings: llvmSwiftSettings,
            linkerSettings: llvmLinkerSettings
        ),
        .target(
            name: "VestraDriver",
            dependencies: [
                "VestraCore",
                "VestraDiagnostics",
                "VestraSyntax",
                "VestraFormat",
                "VestraSema",
                "VestraComptime",
                "VestraVIL",
                "VestraMIR",
                "VestraLLVM",
            ],
            swiftSettings: llvmSwiftSettings
        ),
        .executableTarget(
            name: "vestrac",
            dependencies: ["VestraCore", "VestraDiagnostics", "VestraDriver"],
            swiftSettings: llvmSwiftSettings
        ),
        .testTarget(
            name: "VestraCoreTests",
            dependencies: ["VestraCore", "VestraDiagnostics"]
        ),
        .testTarget(
            name: "VestraSyntaxTests",
            dependencies: ["VestraCore", "VestraDiagnostics", "VestraSyntax"]
        ),
        .testTarget(
            name: "VestraFormatTests",
            dependencies: ["VestraCore", "VestraDiagnostics", "VestraSyntax", "VestraFormat"]
        ),
        .testTarget(
            name: "VestraLSPTests",
            dependencies: ["VestraCore", "VestraDiagnostics", "VestraSyntax", "VestraFormat", "VestraLSP"]
        ),
        .testTarget(
            name: "VestraSemaTests",
            dependencies: ["VestraCore", "VestraDiagnostics", "VestraSyntax", "VestraSema"]
        ),
        .testTarget(
            name: "VestraComptimeTests",
            dependencies: ["VestraCore", "VestraDiagnostics", "VestraSyntax", "VestraSema", "VestraComptime"]
        ),
        .testTarget(
            name: "VestraMIRTests",
            dependencies: ["VestraCore", "VestraDiagnostics", "VestraSyntax", "VestraSema", "VestraMIR"]
        ),
        .testTarget(
            name: "VestraVILTests",
            dependencies: ["VestraCore", "VestraDiagnostics", "VestraSyntax", "VestraSema", "VestraComptime", "VestraVIL"]
        ),
        .testTarget(
            name: "VestraDriverTests",
            dependencies: [
                "VestraCore", "VestraDiagnostics", "VestraSyntax", "VestraSema", "VestraComptime", "VestraVIL",
                "VestraMIR", "VestraDriver",
            ],
            swiftSettings: llvmSwiftSettings
        ),
        .testTarget(
            name: "VestraLLVMTests",
            dependencies: ["VestraCore", "VestraLLVM", "VestraMIR"],
            swiftSettings: llvmSwiftSettings
        ),
    ]
)
