/// The check that `vestra_start` makes before `main` (SPEC §13.1), in the
/// language itself: it is compiled into each program of several images. It
/// calls nothing outside this file, uses no thread-local, and writes only to
/// the two words of each image that its record points to, and to the one of the
/// package `image` (§13.4). The places in a
/// record are those of `ImageRecord`.
enum StartCheck {
    static let package = "_vestra"
    static let symbol = "__vestra_check"
    static let source = #"""
    module _vestra.start

    @nopanic func word(_ at: UInt) -> UInt {
        // Safety: every address here is in a record, which the compiler wrote, and is a multiple of 8.
        with RawMemory { Ptr[UInt].fromAddress(at).load() }
    }

    @nopanic func put(_ at: UInt, _ value: UInt) {
        // Safety: the two words that a record points to are variables, and no other code runs yet.
        with RawMemory { MutPtr[UInt].fromAddress(at).store(value) }
    }

    /// Whether two hashes are equal.
    @nopanic func same(_ a: UInt, _ b: UInt) -> Bool {
        word(a) == word(b) && word(a &+ 8) == word(b &+ 8) && word(a &+ 16) == word(b &+ 16) && word(a &+ 24) == word(b &+ 24)
    }

    @nopanic func isZero(_ a: UInt) -> Bool {
        (word(a) | word(a &+ 8) | word(a &+ 16) | word(a &+ 24)) == 0
    }

    /// Whether the first hash comes before the second. The order is the compiler's.
    @nopanic func isBefore(_ a: UInt, _ b: UInt) -> Bool {
        var at: UInt = 0
        while at != 32 {
            let x = word(a &+ at)
            let y = word(b &+ at)
            if x != y { return x < y }
            at = at &+ 8
        }
        false
    }

    /// The entry of that name in a list of a record, or 0.
    @nopanic func find(_ list: UInt, _ name: UInt) -> UInt {
        var at = word(list)
        var left = word(list &+ 8)
        while left != 0 {
            if same(at, name) { return at }
            at = at &+ 72
            left = left &- 1
        }
        0
    }

    /// Finds every image from `own`, each one once, and compares what has to be
    /// known before anything else in a record is read.
    @nopanic func collect(_ own: UInt) -> UInt {
        var last = own
        put(word(own &+ 104), 1)
        var image = own
        while image != 0 {
            var at = word(image &+ 112)
            var left = word(image &+ 120)
            while left != 0 {
                let other = word(at)
                if word(other) != word(own) || !same(other &+ 8, own &+ 8) { return word(at &+ 8) }
                if !same(other &+ 40, own &+ 40) || word(other &+ 72) != word(own &+ 72) { return word(at &+ 16) }
                let link = word(other &+ 104)
                if word(link) == 0 {
                    put(link, 1)
                    put(word(last &+ 104) &+ 8, other)
                    last = other
                }
                at = at &+ 24
                left = left &- 1
            }
            image = next(image)
        }
        0
    }

    @nopanic func next(_ image: UInt) -> UInt { word(word(image &+ 104) &+ 8) }

    /// Every interface that an image was compiled against is that of an image here.
    @nopanic func checkReads(_ own: UInt, _ reader: UInt) -> UInt {
        var at = word(reader &+ 144)
        var left = word(reader &+ 152)
        while left != 0 {
            var image = own
            var found: UInt = 0
            while image != 0 && found == 0 {
                found = find(image &+ 128, at)
                if found != 0 && isZero(found &+ 32) { found = 0 }
                image = next(image)
            }
            if found == 0 { return word(at &+ 72) }
            if !same(found &+ 32, at &+ 32) { return word(at &+ 64) }
            at = at &+ 80
            left = left &- 1
        }
        0
    }

    /// No package of `a` is in `b`, and a copied one is there in the same build.
    @nopanic func checkPackages(_ a: UInt, _ b: UInt) -> UInt {
        var at = word(a &+ 128)
        var left = word(a &+ 136)
        while left != 0 {
            if find(b &+ 128, at) != 0 || find(b &+ 160, at) != 0 { return word(at &+ 64) }
            at = at &+ 72
            left = left &- 1
        }
        at = word(a &+ 160)
        left = word(a &+ 168)
        while left != 0 {
            let home = find(b &+ 128, at)
            if home != 0 { return word(home &+ 64) }
            let twin = find(b &+ 160, at)
            if twin != 0 && !same(twin &+ 32, at &+ 32) { return word(at &+ 64) }
            at = at &+ 72
            left = left &- 1
        }
        0
    }

    /// The lists `a` and `b` have no entry in common, but for what is of copies of
    /// one build. Both are in order.
    @nopanic func checkApart(_ a: UInt, _ b: UInt) -> UInt {
        var x = word(a)
        var y = word(b)
        let endX = x &+ word(a &+ 8) &* 72
        let endY = y &+ word(b &+ 8) &* 72
        while x != endX && y != endY {
            if same(x, y) {
                if isZero(x &+ 32) || !same(x &+ 32, y &+ 32) { return word(x &+ 64) }
                x = x &+ 72
                y = y &+ 72
            } else if isBefore(x, y) { x = x &+ 72 } else { y = y &+ 72 }
        }
        0
    }

    /// The address of what is wrong, as a text that ends in zero, or 0.
    @nopanic @extern("C") func __vestra_check(_ own: UInt) -> UInt {
        var wrong = collect(own)
        if wrong != 0 { return wrong }
        var image = own
        while image != 0 {
            wrong = checkReads(own, image)
            if wrong != 0 { return wrong }
            image = next(image)
        }
        image = own
        while image != 0 {
            var other = next(image)
            while other != 0 {
                wrong = checkPackages(image, other)
                // The conformances, and the symbols that carry no package's name.
                if wrong == 0 { wrong = checkApart(image &+ 176, other &+ 176) }
                if wrong == 0 { wrong = checkApart(image &+ 192, other &+ 192) }
                if wrong != 0 { return wrong }
                other = next(other)
            }
            image = next(image)
        }
        // From here on the package `image` knows the program, if one of them has it.
        image = own
        while image != 0 {
            let kept = word(image &+ 208)
            if kept != 0 { put(kept, own) }
            image = next(image)
        }
        0
    }
    """#
}
