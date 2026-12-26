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
def do(f, *a): return ("eval", call(f, *a))
def func(name, params, *b, ret=INT, **k): return Fn(name, params, ret, list(b), **k)
add = lambda p: ("assign", v(p), I)
once = func("once", [("f", "read", F0)], run("f"))
twice = func("twice", [("f", "read", F0)], run("f"), run("f"))
job = func("job", [("f", "sink", FL)], run("f"))
arena, cell = let("k", ("new", ARENA)), let("k", ("new", Cell(OL)))
endcell = [let("rest", call("uncell", sk(mv("k")))), ("if", ("isnil", v("rest")), [], [use(sk(("unwrap", ("take", v("rest")))))])]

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
    ("X4 ok: a cursor narrowed with through", True, [nxt, main(let("d", I), let("c", make("C", br("r", "d"), I)), let("a", call("next", io("c"))), let("b", call("next", io("c"))), use(rd("a"), rd("b")), ("assign", v("d"), I))]),
]

# Closures, §7.4
CLOSURES = [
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

# Accepted by the rules as written, and wrong. Each must be rejected by the repaired rules.
HOLES = [
    ("H1 a source passed beside a view minted from it", [
        Fn("f", [("k", "read", ARENA), ("b", "sink", W)], INT, [let("m", call("whole", rd("k"))), use(io("b")), use(io("m"))]),
        main(arena, let("b", call("alloc", rd("k"))), ("eval", call("f", rd("k"), sk(mv("b")))))]),
    ("H1b the same, with nothing but one kind of view", [
        Fn("f", [("k", "read", ARENA), ("b", "sink", W)], INT, [let("m", call("whole", rd("k"))), use(io("b")), use(io("m"))]),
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

