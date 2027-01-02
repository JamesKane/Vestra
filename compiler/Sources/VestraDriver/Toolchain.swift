import Foundation

/// The packages that come with the compiler (§13.2).
enum Toolchain {
    /// The folder of `std`: what `VESTRA_STD` names, or what was installed
    /// beside the compiler, or that of the source tree it was built from.
    static var standardLibrary: String? {
        func holds(_ folder: String) -> Bool { FileManager.default.fileExists(atPath: folder + "/Vestra.toml") }
        if let named = ProcessInfo.processInfo.environment["VESTRA_STD"], !named.isEmpty {
            // What was asked for is not passed over for another.
            return holds(named) ? named : nil
        }
        if let executable = Bundle.main.executableURL?.resolvingSymlinksInPath() {
            let installed = executable.deletingLastPathComponent().appendingPathComponent("../share/vestra/std").standardized.path
            if holds(installed) { return installed }
        }
        // compiler/Sources/VestraDriver/Toolchain.swift
        var tree = URL(fileURLWithPath: #filePath)
        for _ in 0..<4 { tree.deleteLastPathComponent() }
        let source = tree.appendingPathComponent("std").path
        return holds(source) ? source : nil
    }

    /// The package `image` (§13.4), which comes in the folder of `std`.
    static var imagePackage: String? {
        guard let folder = standardLibrary.map({ $0 + "/image" }), FileManager.default.fileExists(atPath: folder + "/Vestra.toml") else { return nil }
        return folder
    }
}
