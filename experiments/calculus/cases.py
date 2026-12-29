"""Programs with a known answer: the view and linearity cases of conformance/, and the holes found here."""
from core import *

def v(x): return tuple(x.split("."))
def mv(p): return ("move", v(p))
def cp(p): return ("copy", v(p))
def br(m, p): return ("borrow", m, v(p))
def let(x, e): return ("let", x, e)
def rd(p): return ("read", v(p))
def io(p): return ("inout", v(p))
def sk(e): return ("sink", e)
def call(f, *a): return ("call", f, list(a))
def use(*a): return ("eval", call("touch", *a))
def make(s, *a): return ("make", s, list(a))
def main(*b): return Fn("main", [], INT, list(b))
I = ("int",)
S1 = make("S", I, I)
L1 = make("L", I)
OL = Opt(St("L"))
F0, FL, FS = Fun([], INT), Fun([], INT, "linear"), Fun([], INT, "shareable")
FI, FH, FR = Fun([("inout", INT)], INT), Fun([("read", F0)], INT), Fun([("read", R)], R)
FA = Fun([("read", ARENA)], W)
def fn(t, names, *b): return ("fn", t, names.split(), list(b))
def run(f, *a): return ("eval", ("callv", v(f), list(a)))
def do_(e): return ("eval", e)
def do(f, *a): return ("eval", call(f, *a))
def func(name, params, *b, ret=INT, **k): return Fn(name, params, ret, list(b), **k)
add = lambda p: ("assign", v(p), I)
once = func("once", [("f", "read", F0)], run("f"))
twice = func("twice", [("f", "read", F0)], run("f"), run("f"))
wrap = func("wrap", [("f", "sink", F0)], ("return", make("K", mv("f"))), ret=St("K"))
hold = func("hold", [("w", "read", W)], ("return", call("wrap", fn(F0, "", use(rd("w"))))), ret=St("K"))
job = func("job", [("f", "sink", FL)], run("f"))
arena, cell = let("k", ("new", ARENA)), let("k", ("new", Cell(OL)))
endcell = [let("rest", call("uncell", sk(mv("k")))), ("if", ("isnil", v("rest")), [], [use(sk(("unwrap", ("take", v("rest")))))])]

def tmp(e): return ("rtemp", e)
peek = Fn("peek", [("w", "read", W)], View("r", W), [("return", br("r", "w"))])
first = Fn("first", [("w", "read", W)], R, [("return", br("r", "w.*"))])
first2 = Fn("first2", [("w", "read", View("r", W))], INT, [use(rd("w"))])
part = Fn("part", [("s", "read", St("S"))], R, [("return", br("r", "s.a"))])
keep = Fn("keep", [("g", "read", FS)], View("r", FS), [("return", br("r", "g"))])
view_ = Fn("view", [("k", "read", St("S")), ("a", "inout", INT)], W, [("return", br("w", "a"))])
halves = Fn("halves", [("s", "inout", View("w", St("S")))], St("P"), [("return", call("split", io("s")))])
nxt = Fn("next", [("self", "inout", St("C"))], R, [let("h", cp("self.rest")), ("assign", v("self.rest"), cp("h")), ("return", mv("h"))], [("through", "self")])
again = Fn("again", [("k", "read", ARENA)], W, [("return", call("alloc", rd("k")))], [("by", "k")], True)
own_arena = Fn("own", [("k", "read", ARENA)], W, [let("mine", ("new", ARENA)), ("return", call("alloc", rd("mine")))], [("by", "k")], True)

# name, expected under REPAIRED, program
CONFORMANCE = [
    ("E06 bad: source moved under a view", False, [main(let("u", make("U", I)), let("r", br("r", "u")), use(sk(mv("u"))), use(rd("r")))]),
    ("E06 ok", True, [main(let("u", make("U", I)), let("r", br("r", "u")), use(rd("r")), use(sk(mv("u"))))]),
    ("E07 bad: linear lost on one path", False, [main(let("l", L1), ("if", None, [use(sk(mv("l")))], []))]),
    ("E07 ok", True, [main(let("l", L1), ("if", None, [use(sk(mv("l")))], [use(sk(mv("l")))]))]),
    ("A14 bad: linear in a cell", False, [main(cell, let("m", call("get_mut", io("k"))), ("put", v("m.*"), L1))]),
    ("A14 ok", True, [main(cell, let("m", call("get_mut", io("k"))), ("put", v("m.*"), L1), *endcell)]),
    ("A16 bad: overwriting a slot not known nil", False, [main(let("t", ("nil", St("L"))), ("put", v("t"), L1), ("assign", v("t"), ("nil", St("L"))))]),
    ("A16 ok", True, [main(let("t", ("nil", St("L"))), ("put", v("t"), L1), use(sk(("take", v("t")))), ("assign", v("t"), ("nil", St("L"))))]),
    ("A18 bad: view of a local", False, [view_, Fn("dangle", [("k", "read", St("S"))], W, [let("a", I), ("return", call("view", rd("k"), io("a")))]), main()]),
    ("A18 ok", True, [view_, main(let("k", S1), let("a", I), let("s", call("view", rd("k"), io("a"))), use(io("s")))]),
    ("A20 bad: plant a view through a sunk view", False, [Fn("plant", [("dst", "sink", View("w", R)), ("x", "read", R)], INT, [let("d", mv("dst")), ("assign", v("d.*"), cp("x"))]), main()]),
    ("A25 bad: through self, own storage", False, [Fn("peek", [("self", "read", St("H"))], R, [("return", br("r", "self.own"))], [("through", "self")]), main()]),
    ("A25 ok", True, [Fn("peek", [("self", "read", St("H"))], R, [("return", cp("self.rest"))], [("through", "self")]), main()]),
    ("A26 bad: source ended under a linear view", False, [main(let("a", I), let("g", make("G", br("w", "a"))), ("assign", v("a"), I), use(sk(mv("g"))))]),
    ("A26 ok", True, [main(let("a", I), let("g", make("G", br("w", "a"))), use(sk(mv("g"))), ("assign", v("a"), I))]),
    ("A27 bad: the view used while its pieces are live", False, [halves, main(let("s", S1), let("w", br("w", "s")), let("p", call("halves", io("w"))), ("destructure", ["a", "b"], v("p")), ("assign", v("w.*.b"), I), use(io("b")))]),
    ("A27 ok: two pieces from a function of your own", True, [halves, main(let("s", S1), let("w", br("w", "s")), let("p", call("halves", io("w"))), ("destructure", ["a", "b"], v("p")), use(io("a"), io("b")), use(io("a")))]),
    ("A33 bad: reset under an allocation", False, [main(arena, let("a", call("alloc", rd("k"))), use(io("k")), use(io("a")))]),
    ("A33 ok", True, [main(arena, let("a", call("alloc", rd("k"))), use(io("a")), use(io("k")))]),
    ("A34 bad: a writable view from a read arena", False, [main(arena, let("a", call("whole", rd("k"))), use(io("a")))]),
    ("A34 ok", True, [again, main(arena, let("a", call("again", rd("k"))), use(io("a")))]),
    ("A35 bad: an allocator without @disjoint", False, [Fn("again", [("k", "read", ARENA)], W, [("return", call("alloc", rd("k")))], [("by", "k")]), main()]),
    ("A35 ok: two allocations together", True, [main(arena, let("a", call("alloc", rd("k"))), let("b", call("alloc", rd("k"))), use(io("a"), io("b")), use(io("a")))]),
    ("A36 bad: an allocation beside a view of everything", False, [main(cell, let("a", call("get_mut", io("k"))), let("b", call("get_mut", io("k"))), use(io("a")), *endcell)]),
    ("A47 bad: allocation from a local arena", False, [own_arena, main()]),
    ("self-view: a field that views its neighbour", False, [main(let("d", I), let("c", make("C", br("r", "d"), I)), ("assign", v("c.rest"), br("r", "c.n")))]),
    ("swap of two slots, rejected although harmless", False, [Fn("swap", [("a", "inout", R), ("b", "inout", R)], INT, [let("t", cp("a")), ("assign", v("a"), cp("b")), ("assign", v("b"), mv("t"))]), main()]),
    ("two readers beside a paused writer", True, [main(let("n", I), let("w", br("w", "n")), let("r", br("r", "w.*")), use(rd("w"), rd("r")), use(io("w")))]),
    ("A55 ok: rearrange what is behind a MutSpan", True, [func("turn", [("s", "inout", View("w", R))], let("t", cp("s.*")), ("assign", v("s.*"), mv("t"))), main(let("i", I), let("a", br("r", "i")), let("m", br("w", "a")), do("turn", io("m")), use(rd("a")))]),
    ("A55 ok: a part of an argument takes what is behind another", True, [func("f", [("p", "inout", St("X"))], let("t", cp("p.m.*")), ("assign", v("p.r"), mv("t"))), main()]),
    ("M2 a field of a `sink` parameter is assigned", False, [func("f", [("x", "sink", St("S"))], add("x.a")), main()]),
    ("M2 a `sink` parameter is borrowed `inout`", False, [func("f", [("x", "sink", St("S"))], use(io("x"))), main()]),
    ("M2 ok: it is moved to a `var` first", True, [func("f", [("x", "sink", St("S"))], let("y", mv("x")), add("y.a"), use(io("y"))), main()]),
    ("M2 ok: written through, not assigned", True, [func("f", [("x", "sink", W)], add("x.*")), main()]),
    ("M5 `@disjoint`, and the result holds no view", False, [Fn("f", [("a", "read", ARENA)], St("S"), [("return", S1)], [("by", "a")], True), main()]),
    ("A57 bad: change what a Span views, under a view made through it", False, [main(let("x", I), let("s", br("r", "x")), let("t", br("r", "s.*")), add("x"), use(rd("t")))]),
    ("A57 ok: the Span itself is replaced", True, [main(let("x", I), let("y", I), let("s", br("r", "x")), let("t", br("r", "s.*")), ("assign", v("s"), br("r", "y")), use(rd("t")))]),
    ("A58 ok: a named MutSpan", True, [peek, main(let("x", I), let("w", br("w", "x")), let("p", call("peek", rd("w"))), use(rd("p")))]),
    ("A58 ok: what a temporary MutSpan views", True, [first, main(let("x", I), let("p", call("first", tmp(br("w", "x")))), use(rd("p")))]),
    ("A58 ok: used within the statement", True, [peek, first2, main(let("x", I), let("p", call("first2", tmp(call("peek", tmp(br("w", "x")))))), use(rd("p")))]),
    ("a view of a temporary struct", False, [part, main(let("p", call("part", tmp(S1))), use(rd("p")))]),
    ("a linear temporary is only lent", False, [main(use(tmp(L1)))]),
    ("X4 ok: a cursor narrowed with through", True, [nxt, main(let("d", I), let("c", make("C", br("r", "d"), I)), let("a", call("next", io("c"))), let("b", call("next", io("c"))), use(rd("a"), rd("b")), ("assign", v("d"), I))]),
]

# Closures, §7.4
find = Fn("find", [("s", "read", R), ("f", "read", F0)], R, [run("f"), ("return", cp("s"))])
CLOSURES = [
    ("A59 bad: a kept closure changes what is viewed", False, [wrap, main(let("n", I), let("k", call("wrap", fn(F0, "", add("n")))), let("r", br("r", "n")), do_(("callv", v("k.f"), [])), use(rd("r")))]),
    ("A59 ok", True, [wrap, main(let("n", I), let("k", call("wrap", fn(F0, "", add("n")))), do_(("callv", v("k.f"), [])), add("n"))]),
    ("A60 bad: return a closure that was written here", False, [wrap, hold, main(let("x", I), let("w", br("w", "x")), let("k", call("hold", rd("w"))), do_(("callv", v("k.f"), [])))]),
    ("A61 bad: keep one past the block that wrote it", False, [wrap, main(let("n", I), let("k", call("wrap", fn(F0, "", add("n")))), ("if", None, [("assign", v("k"), call("wrap", fn(F0, "", add("n"))))], []), do_(("callv", v("k.f"), [])))]),
    ("A63 ok: a result that cannot hold the closure", True, [find, main(let("n", I), let("m", I), let("r", call("find", tmp(br("r", "n")), fn(F0, "", add("m")))), add("m"), use(rd("r")))]),
    ("A63 bad: what it does view is changed", False, [find, main(let("n", I), let("m", I), let("r", call("find", tmp(br("r", "n")), fn(F0, "", add("m")))), add("n"), use(rd("r")))]),
    ("A61 ok: used within the block", True, [wrap, main(let("n", I), let("k", call("wrap", fn(F0, "", add("n")))), ("if", None, [("assign", v("k"), call("wrap", fn(F0, "", add("n")))), do_(("callv", v("k.f"), []))], []), add("n"))]),
    ("C1 ok: change a captured local, called twice", True, [twice, main(let("n", I), do("twice", fn(F0, "", add("n"))), add("n"))]),
    ("C2 bad: the captured place is also an argument", False, [func("apply", [("x", "inout", INT), ("f", "read", F0)], run("f"), add("x")), main(let("n", I), do("apply", io("n"), fn(F0, "", add("n"))))]),
    ("C3 bad: f({ f({}) })", False, [func("nest", [("f", "read", FH)], run("f", fn(F0, "", run("f", fn(F0, ""))))), main()]),
    ("C3 ok: f({})", True, [func("nest", [("f", "read", FH)], run("f", fn(F0, ""))), main(let("n", I), do("nest", fn(FH, "g", add("n"), run("g"))))]),
    ("C4 bad: both(f, f)", False, [func("both", [("a", "read", F0), ("b", "read", F0)], run("a"), run("b")), func("twin", [("f", "read", F0)], do("both", rd("f"), rd("f"))), main()]),
    ("C4 ok: both(f, f) for a @shareable one", True, [func("both", [("a", "read", FS), ("b", "read", FS)], run("a"), run("b")), func("twin", [("f", "read", FS)], do("both", rd("f"), rd("f"))), main(let("n", I), do("twin", fn(FS, "", use(rd("n")))))]),
    ("C5 bad: @shareable, and changes a capture", False, [func("s", [("f", "read", FS)], run("f")), main(let("n", I), do("s", fn(FS, "", add("n"))))]),
    ("C6 bad: an ordinary closure consumes a linear capture", False, [once, main(let("l", L1), do("once", fn(F0, "", use(sk(mv("l"))))))]),
    ("C6 ok: a linear one does", True, [job, main(let("l", L1), do("job", fn(FL, "", use(sk(mv("l"))))))]),
    ("C7 bad: consumed on one path only", False, [job, main(let("l", L1), do("job", fn(FL, "", ("if", None, [use(sk(mv("l")))], []))))]),
    ("C8 bad: a linear closure is dropped", False, [func("drop", [("f", "sink", FL)]), main()]),
    ("C9 bad: a linear closure is called twice", False, [func("two", [("f", "sink", FL)], run("f"), run("f")), main()]),
    ("C10 bad: change what a closure's result views", False, [func("give", [("f", "read", FR)], let("n", I), let("q", br("r", "n")), let("r", ("callv", v("f"), [rd("q")])), add("n"), use(rd("r"))), main()]),
    ("C10 bad: store a handed-in view in a capture", False, [main(let("n", I), let("r", br("r", "n")), use(("fn", FR, ["x"], [("assign", v("r"), cp("x")), ("return", cp("x"))])))]),
    ("C10 ok: hand it back", True, [main(use(("fn", FR, ["x"], [("return", cp("x"))])))]),
    ("C11 bad: return a view of a capture", False, [main(let("n", I), use(("fn", FR, ["x"], [("return", br("r", "n"))])))]),
    ("C12 ok: a closure passes on what @disjoint gave", True, [main(arena, use(("fn", FA, ["a"], [("return", call("alloc", rd("a")))])), use(io("k")))]),
    ("C13 bad: a capture disturbs another", False, [once, main(let("n", I), let("r", br("r", "n")), do("once", fn(F0, "", use(rd("r")), add("n"))))]),
    ("C14 ok: borrow one local and consume another", True, [job, main(let("n", I), let("l", L1), do("job", fn(FL, "", add("n"), use(sk(mv("l"))))), add("n"))]),
]

CLOSURE_HOLES = [
    ("H9 what a MutSpan views is read, and a @disjoint result reaches the MutSpan", [
        func("peek", [("w", "read", W)], ("return", br("r", "w")), ret=View("r", W), bounded=[("by", "w")], disjoint=True),
        main(let("x", I), let("w", br("w", "x")), let("p", call("peek", rd("w"))), use(rd("x")), use(rd("p")))]),
    ("M8 a view of a temporary MutSpan", [
        peek, main(let("x", I), let("p", call("peek", tmp(br("w", "x")))), use(rd("p")))]),
    ("M10 a view of a temporary closure", [
        keep, main(let("n", I), let("r", call("keep", fn(FS, "", use(rd("n"))))), do_(("callv", v("r.*"), [])))]),
    ("H5 a function value is copied, and called inside itself", [
        func("again", [("f", "read", FH)], let("g", cp("f")), run("f", fn(F0, "", run("g", fn(F0, ""))))),
        main(let("n", I), do("again", fn(FH, "h", let("w", br("w", "n")), run("h"), add("w.*"))))]),
    ("H6 a function value in a struct, reached twice through `read`", [
        func("reach", [("a", "read", St("J")), ("b", "read", St("J"))], run("a.g", fn(F0, "", run("b.g", fn(F0, ""))))),
        func("start", [("f", "sink", FH)], let("k", make("J", mv("f"))), do("reach", rd("k"), rd("k"))),
        main(let("n", I), do("start", fn(FH, "h", let("w", br("w", "n")), run("h"), add("w.*"))))]),
    ("H7 a captured slot known to be nil, filled on the first run", [
        twice, main(let("s", ("nil", St("L"))), do("twice", fn(F0, "", ("assign", v("s"), ("nil", St("L"))), ("put", v("s"), L1))), use(sk(("take", v("s")))), ("assign", v("s"), ("nil", St("L"))))]),
]

def tr(e): return ("try", e)
def thr(e): return ("throw", e)
def catch(t, x, *b): return (t, x, list(b))
VR, ML, LL = St("V"), St("M"), St("L")
end = lambda x: use(sk(mv(x)))
may = func("may", [], ("if", None, [thr(I)], []), throws=[INT])                             # throws(Int)
lend = func("lend", [("a", "read", St("S"))], ("if", None, [thr(make("V", br("r", "a.a")))], []), throws=[VR])
find = func("find", [("a", "inout", INT)], ("if", None, [thr(I)], []), ("return", br("w", "a")), ret=W, throws=[INT])
owed = func("owed", [], ("if", None, [thr(L1)], []), throws=[LL])
gives = func("gives", [], ("if", None, [thr(I)], []), ("return", L1), ret=LL, throws=[INT])
two = func("two", [], ("if", None, [thr(I)], [("if", None, [thr(L1)], [])]), throws=[INT, LL])
body_ = [let("l", L1)]

# name, expected, program. Errors: SPEC.md §9, and the error path of a `try` in §5.5.
ERRORS = [
    ("X1 try, with nothing linear held", True, [may, func("f", [], do_(tr(call("may"))), throws=[INT]), main(("do", [do_(tr(call("f")))], [catch(None, None)]))]),
    ("X2 a linear value held at a try", False, [may, func("f", [], *body_, do_(tr(call("may"))), end("l"), throws=[INT])]),
    ("X3 the same, inside a do that catches", True, [may, main(*body_, ("do", [do_(tr(call("may")))], [catch(None, "e")]), end("l"))]),
    ("X4 made inside that do", False, [may, main(("do", [*body_, do_(tr(call("may"))), end("l")], [catch(None, "e")]))]),
    ("X5 in an unfinished call", False, [gives, main(("do", [use(sk(L1), sk(tr(call("gives"))))], [catch(None, None)]))]),
    ("X6 the try comes first in the call", True, [gives, main(("do", [use(sk(tr(call("gives"))), sk(L1))], [catch(None, None)]))]),
    ("X7 a linear error is caught without a name", False, [owed, main(("do", [do_(tr(call("owed")))], [catch(None, None)]))]),
    ("X8 caught and consumed", True, [owed, main(("do", [do_(tr(call("owed")))], [catch(None, "e", end("e"))]))]),
    ("X9 try? on a linear error", False, [owed, main(do_(("try?", call("owed"))))]),
    ("X10 a slot filled before the try, taken to be nil after", False, [may, main(let("s", ("nil", LL)),
        ("do", [("put", v("s"), L1), do_(tr(call("may"))), use(sk(("unwrap", ("take", v("s")))))], [catch(None, None)]))]),
    ("X11 the error views the argument, which changes", False, [lend, main(let("n", S1),
        ("do", [do_(tr(call("lend", rd("n"))))], [catch(None, "e", add("n.a"), end("e"))]))]),
    ("X12 the same, read", True, [lend, main(let("n", S1), ("do", [do_(tr(call("lend", rd("n"))))], [catch(None, "e", use(rd("n")), end("e"))]))]),
    ("X13 the error views a local of the do", False, [lend, main(("do", [let("n", S1), do_(tr(call("lend", rd("n"))))], [catch(None, "e", end("e"))]))]),
    ("X14 a view of a local is thrown", False, [func("f", [], let("n", I), thr(make("V", br("r", "n"))), throws=[VR])]),
    ("X15 an error that cannot view anything holds nothing", True, [find, main(let("n", I), ("do", [let("w", tr(call("find", io("n")))), use(io("w"))], [catch(None, "e", add("n"))]), add("n"))]),
    ("X16 a throw in a do is caught there", True, [func("f", [], *body_, ("do", [do_(tr(call("may"))), thr(I)], [catch(None, None)]), end("l"), throws=[INT]), may]),
    ("X25 a linear value of the do, held at a throw", False, [func("f", [], ("do", [*body_, thr(I), end("l")], [catch(None, None)]), throws=[INT])]),
    ("X26 a linear error thrown to the clause and consumed", True, [main(("do", [thr(L1)], [catch(None, "e", end("e"))]))]),
    ("X27 a view of a local of the do is thrown to the clause", False, [main(("do", [let("n", I), thr(make("V", br("r", "n")))], [catch(None, "e", end("e"))]))]),
    ("X17 one error of two handled, the other passed on", True, [two, func("f", [], ("do", [do_(tr(call("two")))], [catch(INT, None), catch(None, "e", thr(mv("e")))]), throws=[LL]),
        main(("do", [do_(tr(call("f")))], [catch(LL, "e", end("e"))]))]),
    ("X18 a set of errors, not all handled", False, [two, main(("do", [do_(tr(call("two")))], [catch(INT, None)]))]),
    ("X19 a wider set does not fit a smaller one", False, [two, func("f", [], do_(tr(call("two"))), throws=[INT])]),
    ("X20 the Result is matched, and both cases consumed", True, [gives, main(let("r", call("gives")), ("match", mv("r"), "x", [end("x")], "e", []))]),
    ("X21 the Result holds a linear value, and is dropped", False, [gives, main(let("r", call("gives")))]),
    ("X22 a try in a loop, after a move", False, [may, main(*body_, ("do", [("while", [do_(tr(call("may"))), end("l"), ("assign", v("l"), L1)]), end("l")], [catch(None, None)]))]),
    ("X23 try in a closure leaves the closure", True, [may, func("g", [("f", "read", Fun([], Res(INT, INT)))], do_(tr(("callv", v("f"), []))), throws=[INT]),
        main(*body_, ("do", [do_(tr(call("g", fn(Fun([], Res(INT, INT)), "", do_(tr(call("may")))))))], [catch(None, None)]), end("l"))]),
    ("X24 a linear error that writes, thrown from a `read` parameter", False, [func("f", [("a", "read", INT)], ("if", None, [thr(make("M", br("w", "a")))], []), throws=[ML])]),
]

# Arrays: SPEC.md §5.3 rules 4 and 5, §5.5, §5.7, §7.5. `a.#0` is a[0], `a.#?` is a[i], and `s.*.@0` is s[0] of a span.
O, SI, MI = Opt(St("L")), Slice("r", INT), Slice("w", INT)
nil2 = make("D", ("nil", St("L")), ("nil", St("L")))
fill = func("fill", [("d", "inout", St("D"))], use(sk(("take", v("d.q")))), ("assign", v("d.q"), ("nil", St("L"))), ("put", v("d.q"), L1))
CONFORMANCE += [
    ("D1 ok: a struct whose linear slots are all nil", True, [main(let("d", nil2))]),
    ("D2 ok: filled, then taken", True, [main(let("d", nil2), ("put", v("d.p"), L1), use(sk(("take", v("d.p")))))]),
    ("D3 bad: one slot is filled", False, [main(let("d", nil2), ("put", v("d.p"), L1))]),
    ("D4 bad: one of two is taken", False, [main(let("d", nil2), ("put", v("d.p"), L1), ("put", v("d.q"), L1), use(sk(("take", v("d.p")))))]),
    ("D5 bad: a call may have filled it", False, [fill, main(let("d", nil2), do("fill", io("d")))]),
    ("D6 bad: filled on one path", False, [main(let("d", nil2), ("if", None, [("put", v("d.p"), L1)], []))]),
    ("D7 bad: itself linear", False, [main(let("d", make("E", ("nil", St("L")))))]),
    ("D8 ok: one slot moved out, the other nil", True, [main(let("d", make("D", ("nil", St("L")), ("nil", St("L")))), use(sk(mv("d.q"))))]),
]
ints, nils = ("array", [I, I, I]), ("array", [("nil", LL)] * 3)
span, mspan = (lambda p: ("span", "r", v(p))), (lambda p: ("span", "w", v(p)))
empty = lambda x: ("forsink", "z", v(x), [end("z")])
def go(*b): return [main(let("a", ints), *b)]
def slots(*b): return [main(let("a", nils), *b)]
sliced = lambda *b: go(let("s", mspan("a")), *b)
split_ = let("p", call("split_i", io("s")))
ARRAYS = [
    ("N1 two elements at different constants", True, go(let("x", br("w", "a.#0")), let("y", br("w", "a.#1")), use(io("x")), use(io("y")), use(io("x")))),
    ("N2 one of them at a dynamic index", False, go(let("x", br("w", "a.#0")), let("y", br("w", "a.#?")), use(io("y")), use(io("x")))),
    ("N3 an element is changed under a span of all", False, go(let("s", span("a")), add("a.#1"), use(rd("s")))),
    ("N4 the array is usable after its span", True, sliced(add("s.*.@?"), add("a.#1"))),
    ("N5 two elements of a span", False, sliced(let("x", br("w", "s.*.@0")), let("y", br("w", "s.*.@1")), use(io("x")))),
    ("N6 split, both pieces used", True, sliced(split_, add("p.l.*.@0"), add("p.r.*.@?"), add("p.l.*.@0"), add("s.*.@0"))),
    ("A27 the span is used while pieces live", False, sliced(split_, add("p.l.*.@0"), add("s.*.@1"), add("p.r.*.@0"))),
    ("N7 split of a temporary", True, go(let("p", call("split_i", ("itemp", mspan("a")))), add("p.l.*.@0"), add("p.r.*.@0"), add("a.#0"))),
    ("N7b the same, of an array of spans", True, [main(let("i", I), let("a", ("array", [br("r", "i")] * 3)), let("p", call("split_r", ("itemp", mspan("a")))), use(rd("p.l.*.@0")), use(rd("p.r.*.@0")))]),
    ("N7c the array is used while those pieces live", False, [main(let("i", I), let("a", ("array", [br("r", "i")] * 3)), let("p", call("split_r", ("itemp", mspan("a")))), use(rd("a.#0")), use(rd("p.l.*.@0")))]),
    ("N8 chunks live side by side", True, sliced(let("c", call("chunks_i", io("s"))), let("x", call("next_i", io("c"))), let("y", call("next_i", io("c"))), use(io("x")), use(io("y")), use(io("x")))),
    ("N9 the span is used while a chunk lives", False, sliced(let("c", call("chunks_i", io("s"))), let("x", call("next_i", io("c"))), add("s.*.@0"), use(io("x")))),
    ("A16 a slot filled at a dynamic index", False, slots(("put", v("a.#?"), L1), ("assign", v("a.#0"), ("nil", LL)), empty("a"))),
    ("N10 a slot filled at another constant", True, slots(("put", v("a.#0"), L1), ("assign", v("a.#1"), ("nil", LL)), empty("a"))),
    ("N11 a dynamic index is never known nil", False, slots(("if", ("isnil", v("a.#?")), [("assign", v("a.#?"), ("nil", LL))], []), empty("a"))),
    ("N12 a table that may be full is dropped", False, slots(("put", v("a.#0"), L1))),
    ("N13 a table of nil is dropped", True, slots()),
    ("N14 another index through a span", False, slots(let("s", mspan("a")), use(sk(("take", v("s.*.@0")))), ("put", v("s.*.@1"), L1), ("assign", v("s.*.@0"), ("nil", LL)), empty("a"))),
    ("N15 the loop over a linear table is left", False, slots(("forsink", "z", v("a"), [end("z"), ("if", None, [("break",)], [])]))),
    ("N16 the same by a try that the function passes on", False, [may, func("f", [], let("a", nils), ("forsink", "z", v("a"), [end("z"), do_(tr(call("may")))]), throws=[INT])]),
    ("N17 the same, caught in the loop", True, [may, main(let("a", nils), ("forsink", "z", v("a"), [end("z"), ("do", [do_(tr(call("may")))], [catch(None, None)])]))]),
    ("N18 an element is not consumed", False, slots(("forsink", "z", v("a"), [])))
    , ("N19 the array is changed in a loop over it", False, go(("for", "w", "x", v("a"), [add("x.*"), add("a.#0")]))),
    ("N20 the array is read in a loop that reads it", True, go(("for", "r", "x", v("a"), [use(rd("x")), use(rd("a.#?"))]))),
    ("N21 the array is changed after leaving", True, go(("for", "w", "x", v("a"), [add("a.#0"), ("break",)]))),
    ("A18 a span of a local array is returned", False, [func("f", [], let("a", ints), ("return", mspan("a")), ret=MI)]),
    ("N22 an element is moved out", False, slots(use(sk(mv("a.#0"))), empty("a"))),
    ("N23 one slot of an array planted in another", False, [func("f", [("p", "sink", Arr(View("w", R)))], ("assign", v("p.#0.*"), cp("p.#1.*"))), main()]),
    ("N24 the spans in a MutSpan are sorted", True, [func("f", [("s", "sink", Slice("w", R))], let("t", cp("s.*.@0")), ("assign", v("s.*.@0"), cp("s.*.@?")), ("assign", v("s.*.@?"), mv("t"))), main()]),
    ("N25 a view stored in an element, its source changed", False, [main(let("i", I), let("j", I), let("a", ("array", [br("r", "i")] * 3)), ("assign", v("a.#1"), br("r", "j")), add("j"), use(rd("a.#0")))]),
    ("N26 a closure that picks an element", False, [once, main(let("a", ints), let("x", br("w", "a.#0")), do("once", fn(F0, "", add("a.#?"))), use(io("x")))]),
]

# Accepted by the rules as written, and wrong. Each must be rejected by the repaired rules.
HOLES = [
    ("H1 a source passed beside a view minted from it", [
        Fn("f", [("k", "read", ARENA), ("b", "sink", W)], INT, [let("c", mv("b")), let("m", call("whole", rd("k"))), use(io("c")), use(io("m"))]),
        main(arena, let("b", call("alloc", rd("k"))), ("eval", call("f", rd("k"), sk(mv("b")))))]),
    ("H1b the same, with nothing but one kind of view", [
        Fn("f", [("k", "read", ARENA), ("b", "sink", W)], INT, [let("c", mv("b")), let("m", call("whole", rd("k"))), use(io("c")), use(io("m"))]),
        main(arena, ("eval", call("f", rd("k"), sk(call("whole", rd("k"))))))]),
    ("H2 two views that take turns, gathered into one value", [
        main(arena, let("n", I), let("m", I), let("p", make("P", call("whole", rd("k")), br("w", "n"))), let("b", call("whole", rd("k"))),
             ("assign", v("p.y"), mv("b")), use(io("p.x"), io("p.y")))]),
    ("H3 known nil through one view, filled through another", [
        main(cell, let("a", call("mint", rd("k"))), let("b", call("mint", rd("k"))), use(sk(("take", v("a.*")))), let("c", call("mint", rd("k"))),
             ("put", v("c.*"), L1), ("assign", v("a.*"), ("nil", St("L"))), *endcell)]),
    ("H4 an old view used through a newer view of its holder", [
        main(arena, let("n", I), let("slot", call("whole", rd("k"))), let("b", call("whole", rd("k"))), let("v", br("w", "slot")),
             ("assign", v("v.*.*"), I), use(io("b")))]),
    ("H8 one part of an argument stored behind another part", [
        func("f", [("p", "sink", St("X"))], ("assign", v("p.m.*"), cp("p.r"))),
        main(let("i", I), let("j", I), let("slot", br("r", "j")), do("f", sk(make("X", br("r", "i"), br("w", "slot")))), ("assign", v("i"), I), use(rd("slot")))]),
]

