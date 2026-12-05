import Foundation
import VestraDriver

let exitCode = Driver.run(arguments: Array(CommandLine.arguments.dropFirst()))
exit(exitCode)
