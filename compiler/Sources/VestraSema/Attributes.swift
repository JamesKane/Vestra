import VestraCore
import VestraDiagnostics
import VestraSyntax

/// The attributes of SPEC.md, by whether the checker enforces them yet.
public enum Attributes {
    /// Enforced, or asking nothing of the checker.
    static let checked: Set<String> = [
        "asserted", "bits", "bounded", "discardable", "disjoint", "extern", "inline", "interrupt", "naked",
        "noinit", "nopanic", "panic_handler", "repr", "retroactive", "sealed", "section",
        "sendable", "symbol", "thread_local", "visibility", "weak", "when", "without",
    ]

    /// Each carries a rule that is not enforced yet, so a program that uses one is rejected.
    static let unchecked: Set<String> = [
        "cpu", "kernel_init", "no_auto_barrier", "nofp", "shareable", "stack",
        "threadbound",
    ]

    /// An unknown attribute is an error. The driver reports these after the other
    /// passes, so that one does not stop the rest of the program from being checked.
    public static func reportUnknown(in files: [SourceFileAST], to diagnostics: DiagnosticEngine) {
        for file in files {
            var seen: Set<SourceSpan> = []
            for attribute in file.allAttributes where seen.insert(attribute.span).inserted {
                if !checked.contains(attribute.name) && !unchecked.contains(attribute.name) {
                    diagnostics.error(.syntax, "unknown attribute `@\(attribute.name)`", at: attribute.span)
                }
            }
        }
    }
}
