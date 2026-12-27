#!/usr/bin/env python3
"""Compare Vestra/Ended.lean with experiments/calculus/core.py: temporaries, and storage from an arena that is reset.

    python3 compare_ended.py [programs] [first seed]

In Lean a view of an allocation is a pair, of a `Span` of its arena and the view, and to use it is to read the arena first.
Both must refuse a program at the same statement, or both accept it, and an accepted one must not get stuck."""
import random, sys
import compare_arrays as A
from compare_arrays import *
from cases import peek, first, br, rd, io, tmp, call

A.FNS = [peek, first]
A.HEAD = A.HEAD.replace("namespace Vestra.Stores.Joined.Arrays", "namespace Vestra.Stores.Joined.Ended").replace("(prog [])", "(prog fns)").replace("[F]", "(fns ++ [F])") \
    .replace("/-- Where it is refused", "def fns := [take_, first, peek]\n/-- Where it is refused")
FN = {"alloc": 0, "first": 1, "peek": 2}
RW = View("r", W1)

def program(r):
    vs, lean, py, extra = [], [], [], [500]                   # the kind of each variable
    def new(k): vs.append(k); return len(vs) - 1
    def t(): extra[0] += 1; return extra[0]
    def var(*ks): c = [i for i, k in enumerate(vs) if k in ks]; return r.choice(c[-5:]) if c else None
    def add(q, s): lean.append("block [" + ", ".join(q) + "]"); py.append(s)
    def use(k, x):
        """`x` is an integer, an arena, a view of one, an allocation, or a view of a view."""
        a, n = "r" if k == "r" else "w", vs[x]; path = {"int": [], "arena": [], "W": ["*"], "R": ["*"], "P": ["*", "*"], "M": ["*"], "A": ["*"], "B": ["*"]}[n]
        s = ("eval", ("call", "touch", [("read" if a == "r" else "inout", (f"v{x}", *path))]))
        if n in "AB": return [f"b (.use .r {x} [.fst, .star])", f"b (.use .{a} {x} [.snd, .star])"], s
        return [f"b (.use .{a} {x} [{', '.join('.star' for _ in path)}])"], s
    def lent(f, x, arg, first_=(), last=()):
        """var x = f(arg), where arg is a read borrow of a place."""
        q = t(); return [*first_, f"b (.borrow {q} .r {arg})", f".call {x} {FN[f]} [{q}]", *last]
    for n in range(r.randrange(5, 17)):
        op = r.choice(["int", "arena", "reset", "drop"] + ["borrow", "over"] * 2 + ["alloc", "use"] * 6 + ["again", "named", "temp"] * 3)
        if n < 2: op = ["int", "arena"][n]
        if op in ("int", "arena"): add([f"b (.int {len(vs)})"], ("let", f"v{new(op)}", ("int",) if op == "int" else ("new", ARENA)))
        elif op == "borrow":
            y = var("int"); k = r.choice("wwr"); x = new(k.upper()); add([f"b (.borrow {x} .{k} {y} [])"], ("let", f"v{x}", ("borrow", k, (f"v{y}",))))
        elif op == "over":
            y = var("arena"); x = new("M"); add([f"b (.borrow {x} .w {y} [])"], ("let", f"v{x}", ("borrow", "w", (f"v{y}",))))
        elif op == "alloc":
            y = var("arena", "arena", "M"); far = vs[y] == "M"; x = new("A")
            add(lent("alloc", x, f"{y} {'[.star]' if far else '[]'}"), ("let", f"v{x}", ("call", "alloc", [("read", (f"v{y}",) + ("*",) * far)])))
        elif op == "again":
            y = var("A", "B")
            if y is None: continue
            k = "r" if vs[y] == "B" else r.choice("wwr"); x = new("A" if k == "w" else "B"); p, q = t(), t()
            add([f"b (.copy {p} {y} [.fst])", f"b (.borrow {q} .{k} {y} [.snd, .star])", f"b (.pair {x} {p} {q})"], ("let", f"v{x}", ("borrow", k, (f"v{y}", "*"))))
        elif op in ("named", "temp"):
            f = r.choice(["first", "peek"]); y = var("W" if op == "named" else "int")
            if y is None: continue
            x = new("R" if f == "first" else "P"); w = t()
            if op == "named": add(lent(f, x, f"{y} []"), ("let", f"v{x}", ("call", f, [("read", (f"v{y}",))])))
            else: add(lent(f, x, f"{w} []", [f"b (.borrow {w} .w {y} [])"], [f".lapse {x} {w}" if f == "first" else f"b (.drop {w})"]),
                      ("let", f"v{x}", ("call", f, [("rtemp", ("borrow", "w", (f"v{y}",)))])))
        elif op == "reset": add(*use("w", var("arena", "arena", "M")))
        elif op == "use":
            x = var("int", *"WRPABAB"); add(*use("r" if vs[x] in "RPB" else r.choice("rw"), x))
        elif op == "drop":
            x = var(*"WAM"); y = x is not None and new(vs[x])
            if x is not None: add([f"b (.move {y} {x})"], ("let", f"v{y}", ("move", (f"v{x}",))))
        if len(py) > 2 and r.random() < .55 and refused_at(py, True)[0]: lean.pop(); py.pop(); s = f"v{len(vs) - 1}"; vs[-1] = "gone" if vs and lean and not any(q[0] == "let" and q[1] == s for q in py) else vs[-1]
    return [lean], py

A.program = program
if __name__ == "__main__": sys.exit(A.main())
