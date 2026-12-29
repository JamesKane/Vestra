import Foundation
import VestraCore

/// `vestrac log <file>`: what a `VESTRAC_LOG` file holds, the messages met in
/// the most runs first.
public enum LogReport {
    private struct Tally {
        var runs = 0
        var total = 0
        var longest = 0
    }

    private struct Message: Hashable {
        let code: String
        let text: String
    }

    private struct Place: Hashable {
        let message: Message
        let file: String?
    }

    public static func summary(of contents: String) -> String {
        let records = contents.split(separator: "\n").compactMap {
            try? JSONDecoder().decode(RunLog.Record.self, from: Data($0.utf8))
        }
        var tallies: [Message: Tally] = [:]
        // How many runs in a row each message has stayed in each file.
        var streaks: [Place: Int] = [:]
        var refused = 0
        for record in records {
            let errors = record.diagnostics.filter { $0.severity == "error" }
            if !errors.isEmpty { refused += 1 }
            var here: Set<Place> = []
            var met: Set<Message> = []
            for error in errors {
                let message = Message(code: error.code, text: error.message)
                tallies[message, default: Tally()].total += 1
                met.insert(message)
                here.insert(Place(message: message, file: error.file))
            }
            for message in met { tallies[message]?.runs += 1 }
            // A run that read the file and did not say it again ends the streak.
            let read = Set(record.files)
            for place in streaks.keys where !here.contains(place) && place.file.map(read.contains) != false {
                streaks[place] = 0
            }
            for place in here {
                streaks[place, default: 0] += 1
                let longest = max(tallies[place.message]?.longest ?? 0, streaks[place] ?? 0)
                tallies[place.message]?.longest = longest
            }
        }
        var out = "\(records.count) runs, \(refused) with an error\n"
        if tallies.isEmpty { return out }
        out += "\n runs  in a row  total  message\n"
        let order = tallies.sorted {
            ($0.value.runs, $0.value.longest, $0.value.total, $1.key.text) > ($1.value.runs, $1.value.longest, $1.value.total, $0.key.text)
        }
        for (message, tally) in order {
            out += pad(tally.runs, 5) + pad(tally.longest, 10) + pad(tally.total, 7) + "  [\(message.code)] \(message.text)\n"
        }
        return out
    }

    private static func pad(_ number: Int, _ width: Int) -> String {
        let text = String(number)
        return String(repeating: " ", count: max(0, width - text.count)) + text
    }
}
