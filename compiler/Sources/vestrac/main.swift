import Foundation
import VestraDriver

// The checker recurses over the syntax tree: a long `else if` chain or sum needs
// far more than the main thread's stack.
let thread = Thread {
    exit(Driver.run(arguments: Array(CommandLine.arguments.dropFirst())))
}
thread.stackSize = 512 << 20
thread.start()
dispatchMain()
