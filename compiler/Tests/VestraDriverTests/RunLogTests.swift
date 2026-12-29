import Foundation
import Testing
import VestraCore
@testable import VestraDriver

@Suite("The opt-in run log")
struct RunLogTests {
    @Test("A message keeps its shape and loses its names and paths")
    func template() {
        #expect(RunLog.template("type `Span` has no member `slice`") == "type `…` has no member `…`")
        #expect(RunLog.template("could not read file '/Users/x/a.vst': gone") == "could not read file '…': gone")
        #expect(RunLog.template("first /Users/x/a.ld:3\nasm \"secret\"") == "first …:3")
        #expect(RunLog.template("`a.b` is used twice, once `inout` (§8.1)") == "`…` is used twice, once `…` (§8.1)")
    }

    private func line(_ files: [String], _ found: [(String, String?)]) -> String {
        let record = RunLog.Record(
            time: "t", compiler: "v", command: "check", status: found.isEmpty ? 0 : 1, files: files,
            diagnostics: found.map { .init(severity: "error", code: "syntax", message: $0.0, file: $0.1, line: 1) })
        return String(decoding: try! JSONEncoder().encode(record), as: UTF8.self)
    }

    @Test("A streak is broken by a run that read the file without the message, and by no other")
    func streaks() {
        let log = [
            line(["a"], [("m", "a"), ("m", "a")]),
            line(["b"], []),          // another file: says nothing about `a`
            line(["a"], [("m", "a")]),
            line(["a"], []),          // cleared
            line(["a"], [("m", "a")]),
            "not json",
        ].joined(separator: "\n")
        let summary = LogReport.summary(of: log)
        #expect(summary.hasPrefix("5 runs, 3 with an error\n"), "\(summary)")
        #expect(summary.contains("    3         2      4  [syntax] m\n"), "\(summary)")
    }
}
