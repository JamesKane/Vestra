import Foundation

private final class WorkBox: @unchecked Sendable {
    var body: (() -> Void)?
    let done = DispatchSemaphore(value: 0)
}

/// The passes recurse over the syntax tree with large frames, so they run on a
/// thread with room for deeply nested programs, whatever thread asks.
public func onLargeStack<T>(size: Int = 256 << 20, _ body: () -> T) -> T {
    var result: T?
    let box = WorkBox()
    withoutActuallyEscaping({ result = body() }) { run in
        box.body = run
        let thread = Thread { [box] in
            box.body?()
            box.body = nil
            box.done.signal()
        }
        thread.stackSize = size
        thread.start()
        box.done.wait()
    }
    return result!
}
