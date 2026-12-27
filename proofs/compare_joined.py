#!/usr/bin/env python3
"""Compare Vestra/Joined.lean with experiments/calculus/core.py on random programs with calls,
structs, optionals, stores through views, branches, loops and early exits.

    python3 compare_joined.py [--moves] [programs] [first seed]

For each function, both must refuse it at the same statement, or both accept it; an `if` or a loop
counts as one statement. An accepted program is also run on the Lean machine, four times, with
other choices each time. A `read` or `inout` parameter is a view in Lean and a
place in Python; a lent argument is a view made just before the call in Lean, and part of the
call in Python. A pair is a struct with fields `f0` and `f1`.

Lean has drops written out. So the end of a branch or a round drops its own variables, as Python
does by itself, and a variable that only one way uses up is dropped on the other way too. Not
compared: Python lets it be, as "maybe moved", as long as nothing uses it later.

`return` puts the result in one variable, drops the rest and leaves the scope around the body;
`break` and `continue` drop what the round has of its own. A function with an early `return` is
compared as a whole, since Lean looks at the results where all the returns meet.

Left out: borrowing through a `Span` that a `read` or `inout` parameter holds. Lean refuses more
there, since the parameter is itself a view and is named as a source.

With --moves, a function that needs it may rearrange the views behind its parameters (`Param.moves`), and
Python uses the full rule of SPEC.md. Lean is stricter there, so the two are not expected to agree: what
counts is that no accepted program gets stuck, and what each side refuses alone is counted."""
import pathlib, random, re, subprocess, sys, tempfile
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "experiments" / "calculus"))
from core import *
from cases import L1

MOVES = "--moves" in sys.argv
if MOVES: sys.argv.remove("--moves")
RULES = Rules(own_stores=MOVES)                   # stores as in `keeps`
L = St("L")
def Pair(a, b):
    n = f"({show_t(a)},{show_t(b)})"; STRUCTS.setdefault(n, ({"f0": a, "f1": b}, "")); return St(n)
def pair(t): return t[0] == "st" and t[1][0] == "(" and list(STRUCTS[t[1]][0].values())
def lty(t):
    if t[0] == "view": return f"(.view .{t[1]} {lty(t[2])})"
    if t[0] == "opt": return f"(.opt {lty(t[1])})"
    if pair(t): return "(.pair {} {})".format(*map(lty, pair(t)))
    return {INT: ".int", ARENA: ".int", L: ".lin"}[t]
def size(t): return 1 + sum(map(size, pair(t) or t[1:2] if t[0] in ("opt", "st") and t != L else t[2:3]))
ALLOC = "(⟨[⟨.view .r .int, true, false⟩], .view .w .int, [0], [], true, .raw 1 .w, 1⟩, [.raw 1 .w])"

class Within(Checker):
    """Also checks the start of a branch, where a place is known to be nil."""
    def stmt(self, s):
        if s[0] != "know": return super().stmt(s)
        self.access(s[1], "r"); self.vars[s[1][0]].nil.add(s[1])
R1, W1 = View("r", INT), View("w", INT)

def still(t): return copyable(t) and not holds(t, lambda u: u[0] == "fun")
def needs_moves(fn, fns):
    """It is refused if nothing with a source may be stored where the caller sees it."""
    try: Checker(fns, Rules(own_stores=False)).check(fn); return False
    except Reject: return MOVES
def goes_to(lean, h): return re.search(rf"\.call \d+ {h['index']} ", str(lean)) is not None
def may_move(m, t):
    t = t if m == "inout" else t[2] if m == "sink" and t[:2] == ("view", "w") else INT
    return t != INT and nonescaping(t) and still(t)

def some_type(r, d=0):
    k = r.random()
    if d > 2 or k < .3: return r.choice([INT, INT, L])
    if k < .62: return View(r.choice("rww"), some_type(r, d + 1))
    if k < .8: return Opt(some_type(r, d + 1))
    return Pair(some_type(r, d + 1), some_type(r, d + 1))

def function(r, i, earlier, pool):
    tries = 60 if MOVES and i is not None and r.random() < .8 else 0       # look for one that rearranges
    while True:
        f = attempt(r, i, earlier, pool); tries -= 1
        if f and (f["moves"] and (f["good"] or r.random() < .02) or tries < 0): return f

def attempt(r, i, earlier, pool):
    main = i is None
    ps = []
    for j in range(0 if main else r.choice([1, 1, 2, 2, 3])):
        m, t = r.choice(["read", "inout", "inout", "sink", "sink"]), r.choice(pool)
        if m == "read" and t[:2] == ("view", "r"): m = "sink"       # its place is no source: no such thing in Lean
        ps.append((f"v{j}", m, t))
    vs = {j: (t, "lent" if m != "sink" else "var", m) for j, (_, m, t) in enumerate(ps)}
    lean, py, where = [], [], []; count = [len(ps)]; gone = set(); depth = [0]; loops = []
    early = r.choice([INT, INT] + pool) if r.random() < .5 else None; returned = [False]
    if early: R = count[0]; count[0] += 1; vs[R] = (early, "temp", "")
    def new(t, kind="var"): x = count[0]; count[0] += 1; vs[x] = (t, kind, ""); return x
    def emit(q): lean.append(q); where.append(len(py))
    def lp(p):
        y = int(p[0][1:]); steps = {"f0": ".fst", "f1": ".snd", "*": ".star"}
        return f"{y} [{', '.join(([".star"] if vs[y][1] == 'lent' else []) + [steps[a] for a in p[1:]])}]"
    def places(ok, write=False):
        out = []
        def go(p, t, w):
            if ok(t) and (w or not write or r.random() < .04): out.append((p, t))
            if len(p) > 5: return
            if t[0] == "view": go(p + ("*",), t[2], w and t[1] == "w")
            elif pair(t):
                for a, u in zip(("f0", "f1"), pair(t)): go(p + (a,), u, w)
        for y, (t, kind, m) in vs.items():
            if kind != "temp" and t != ARENA: go((f"v{y}",), t, m != "read")
            elif kind != "temp" and ok(t): out.append(((f"v{y}",), t))
        return out
    def pick(ok, write=False):
        c = places(ok, write)
        if not c: return None, None
        if r.random() < .5: c = [x for x in c if "*" in x[0]] or c
        return r.choice(c)
    def var(ok=lambda t: True): c = [y for y, (t, kind, _) in vs.items() if kind == "var" and t != ARENA and ok(t)]; return r.choice(c) if c else None
    def let(x, e, q): emit(q); py.append(("let", f"v{x}", e))
    def drop(y): gone.add(y); vs[y] = (vs[y][0], "temp", "") if r.random() < .95 else vs[y]
    def value(want):                                    # an argument, moved: (Lean variable, Python)
        y = var(lambda t: t == want)
        if y is None: return None
        x = new(want, "temp"); emit(f".base (.move {x} {y})"); drop(y); return x, ("move", (f"v{y}",))
    def behind_span(p):
        t, kind, _ = vs[int(p[0][1:])]
        return kind == "lent" and "*" in p and type_at(t, p[1:p.index("*")])[0][1] == "r"
    def lend(k, p, t): x = new(View(k, t), "temp"); emit(f".base (.borrow {x} .{k} {lp(p)})"); return x
    def own(first): return [y for y in vs if y >= first and vs[y][1] == "var" and y not in gone]
    def leave():
        """End a branch or a round early. False if that cannot be."""
        n, m, keep, was, c = len(lean), len(py), dict(vs), set(gone), count[0]
        how = r.choice((["return"] * 2 if early else []) + ["break", "break", "continue"] * bool(loops) or [None])
        if how == "return":
            for y in own(0):
                if vs[y][0] == L and r.random() < .95 and not (early == L and r.random() < .5): emit(f".base (.consume {y})"); py.append(("eval", ("call", "touch", [("sink", ("move", (f"v{y}",)))]))); drop(y); gone.add(y)
            y = None if early == INT else var(lambda t: t == early)
            if y is None and early == INT: emit(f".base (.int {R})"); py.append(("return", ("int",)))
            elif y is None: how = None
            else: emit(f".base (.move {R} {y})"); gone.add(y); py.append(("return", ("move", (f"v{y}",))))
            if how:
                for y in reversed(own(0)): emit(f".base (.drop {y})")
                emit(f".exit {2 * len(loops)}")
        elif how:
            first, was_ = loops[-1]
            if {y for y in gone if y < first} - was_: how = None
            else:
                mine = own(first)
                for y in sorted(was_ - gone): x = new(vs[y][0]); let(x, ("move", (f"v{y}",)), f".base (.move {x} {y})"); mine.append(x); gone.add(y)
                for y in reversed(mine): emit(f".base (.drop {y})")
                emit(".exit 1" if how == "break" else ".exit 0"); py.append((how,))
        if how and (r.random() < .04 or ok_so_far()): returned[0] |= how == "return"; return True
        del lean[n:], where[n:], py[m:]; vs.clear(); vs.update(keep); gone.clear(); gone.update(was); count[0] = c
        return False
    def aimed():
        """Rearrange what is behind a parameter; in `main`, change what a slot viewed, or use what it views."""
        spans = lambda t: t != INT and nonescaping(t) and still(t)
        inside = lambda: [(p, u) for p, u in places(spans) if "*" in p and int(p[0][1:]) < len(ps)]
        k = r.random()
        if not main and k < .4:
            c = inside()
            if c: p, t = r.choice(c); q = lp(p); x = new(t); let(x, ("copy", p), f".base (.copy {x} {q})")
        elif not main and k < .8:
            c = [(p, t, z) for p, t in inside() for z in [var(lambda u: u == t)] if z is not None and p != (f"v{z}",)]
            if c: p, t, z = r.choice(c); emit(f".base (.store {lp(p)} {z})"); py.append(("assign", p, ("move", (f"v{z}",)))); drop(z)
        elif k < .87:
            c = [(p, t) for p, t in places(lambda t: t == INT) if "*" in p and not behind_span(p)]
            if c: p, t = r.choice(c); q = lp(p); x = new(R1); let(x, ("borrow", "r", p), f".base (.borrow {x} .r {q})")
        elif main and k < .3:
            y = var(lambda t: t == INT)
            if y is not None: emit(f".base (.use .w {y} [])"); py.append(("eval", ("call", "touch", [("inout", (f"v{y}",))])))
        elif main and k < .6:
            c = [p for p, t in places(lambda t: t == INT) if "*" in p]
            if c: p = r.choice(c); emit(f".base (.use .r {lp(p)})"); py.append(("eval", ("call", "touch", [("read", p)])))
        elif main and k < .8: statement("call")
        else: statement(r.choice(["pair", "borrow", "int"]))
    def statement(op=None, f=None):
        if MOVES and op is None and r.random() < .7: return aimed()
        op = op or r.choice(["int", "lin", "nil", "arena"] + ["borrow"] * 5 + ["copy", "copy", "move", "pair", "pair", "unpack", "take", "unwrap"] + ["store"] * 4 + ["put"] * 2 + ["use"] * 4 + ["consume"] + ["call"] * 16 + (["if", "if", "ifnil", "ifnil", "while", "while"] if depth[0] < 2 else []))
        if op == "int": x = new(INT); let(x, ("int",), f".base (.int {x})")
        elif op == "arena": x = new(ARENA); let(x, ("new", ARENA), f".base (.int {x})")
        elif op == "lin": x = new(L); let(x, L1, f".base (.lin {x})")
        elif op == "nil":
            t = r.choice([u[1] for u in pool if u[0] == "opt"] or [INT]); x = new(Opt(t)); let(x, ("nil", t), f".base (.nil {x} {lty(t)})")
        elif op == "borrow":
            k = r.choice("rww"); want = [u[2] for u in pool if u[0] == "view"]
            p, t = pick((lambda t: t in want) if want and r.random() < .7 else lambda t: size(t) < 6 and t != ARENA, k == "w")
            if p and not behind_span(p): q = lp(p); x = new(View(k, t)); let(x, ("borrow", k, p), f".base (.borrow {x} .{k} {q})")
        elif op == "copy":
            p, t = pick(lambda t: t != ARENA and (copyable(t) or r.random() < .05))
            if p: q = lp(p); x = new(t); let(x, ("copy", p), f".base (.copy {x} {q})")
        elif op == "move":
            y = var()
            if y is not None: x = new(vs[y][0]); let(x, ("move", (f"v{y}",)), f".base (.move {x} {y})"); drop(y)
        elif op == "pair":
            want = [pair(u) for u in pool if pair(u)]
            if want and r.random() < .7: a, b = r.choice(want); y, z = var(lambda t: t == a), var(lambda t: t == b)
            else: y, z = var(lambda t: size(t) < 5), var(lambda t: size(t) < 5)
            if y is None or z is None: return
            t = Pair(vs[y][0], vs[z][0]); x = new(t)
            let(x, ("make", t[1], [("move", (f"v{y}",)), ("move", (f"v{z}",))]), f".base (.pair {x} {y} {z})"); drop(y); drop(z)
        elif op == "unpack":
            y = var(pair)
            if y is None: return
            a, b = map(new, pair(vs[y][0])); emit(f".base (.unpack {y} {a} {b})"); py.append(("destructure", [f"v{a}", f"v{b}"], (f"v{y}",))); drop(y)
        elif op == "take":
            p, t = pick(lambda t: t[0] == "opt", True)
            if p: q = lp(p); x = new(t); let(x, ("take", p), f".base (.take {x} {q})")
        elif op == "unwrap":
            y = var(lambda t: t[0] == "opt")
            if y is not None: x = new(vs[y][0][1]); let(x, ("unwrap", ("move", (f"v{y}",))), f".base (.unwrap {x} {y})"); drop(y)
        elif op in ("store", "put"):
            z = var(lambda t: op == "store" or places(lambda u: u == Opt(t)))
            if z is None: return
            p, t = pick(lambda t: t == (vs[z][0] if op == "store" else Opt(vs[z][0])), True)
            if not p or p == (f"v{z}",): return
            if len(p) == 1 and int(p[0][1:]) < len(ps) and vs[int(p[0][1:])][1] == "var": return      # a `sink` parameter is not assigned whole
            emit(f".base (.{op} {lp(p)} {z})"); py.append(({"store": "assign", "put": "put"}[op], p, ("move", (f"v{z}",)))); drop(z)
            if len(p) == 1: gone.discard(int(p[0][1:]))
        elif op == "use":
            k = r.choice("rw"); p, t = pick(lambda t: t == INT, k == "w")
            if p: emit(f".base (.use .{k} {lp(p)})"); py.append(("eval", ("call", "touch", [("read" if k == "r" else "inout", p)])))
        elif op == "consume":
            y = var(lambda t: t == L)
            if y is not None: emit(f".base (.consume {y})"); py.append(("eval", ("call", "touch", [("sink", ("move", (f"v{y}",)))]))); drop(y)
        elif op == "call":
            f = f or r.choice(earlier + earlier[1:]); n, keep, c, tmp, a_ = len(lean), dict(vs), count[0], [], []
            for m, t in f["params"]:
                if m == "sink": g = value(t); g and (tmp.append(g[0]), a_.append(("sink", g[1])))
                else:
                    p, _ = pick(lambda u: u == t, m == "inout"); g = p = p and not behind_span(p) and p
                    if p: tmp.append(lend("r" if m == "read" else "w", p, t)); a_.append((m, p))
                if not g: del lean[n:], where[n:]; vs.clear(); vs.update(keep); count[0] = c; return
            x = new(f["ret"]); emit(f".call {x} {f['index']} {tmp}"); py.append(("let", f"v{x}", ("call", f["name"], a_)))
        elif op in ("if", "ifnil", "while"):
            cond = None
            if op == "ifnil":
                p, _ = pick(lambda t: t[0] == "opt")
                if not p: return
                cond, asked = ("isnil", p), lp(p)
            before, was, n, m, ways = dict(vs), set(gone), len(lean), len(py), []
            for way in range(1 if op == "while" else 2):
                vs.clear(); vs.update(before); gone.clear(); gone.update(was); first = count[0]
                if cond and not way: py.append(("know", p))
                if op == "while": loops.append((first, set(was)))
                depth[0] += 1; several(r.randrange(0 if way else 1, 5)); depth[0] -= 1
                ended = not (way and ways[0][6]) and r.random() < .35 and leave()
                if op == "while": loops.pop()
                ways.append([first, count[0], dict(vs), set(gone), lean[n:], py[m + (cond is not None and not way):], ended])
                del lean[n:], where[n:], py[m:]
            old = lambda w: {y for y in w[3] if y in before}
            after = was if op == "while" else set().union(*(old(w) for w in ways if not w[6]))
            for w in ways:
                if w[6]: continue
                if old(w) - after: vs.clear(); vs.update(before); gone.clear(); gone.update(was); return     # used up in a round
                vs.clear(); vs.update(w[2]); mine = [y for y in range(w[0], w[1]) if y in vs and (y not in w[3]) and vs[y][1] == "var"]
                lean[n:], py[m:] = w[4], w[5]; where[n:] = [m] * len(w[4])
                for y in sorted(after - old(w)):                     # the other way used it up
                    if before[y][0] == L: emit(f".base (.consume {y})"); py.append(("eval", ("call", "touch", [("sink", ("move", (f"v{y}",)))])))
                    else: x = new(before[y][0]); let(x, ("move", (f"v{y}",)), f".base (.move {x} {y})"); mine.append(x)
                for y in reversed(mine): emit(f".base (.drop {y})")
                w[4], w[5] = lean[n:], py[m:]; del lean[n:], where[n:], py[m:]
            vs.clear(); vs.update(before); gone.clear(); gone.update(after)
            for y in after - was: vs[y] = (vs[y][0], "temp", "")
            for y in was - after: vs[y] = (vs[y][0], "var", "")
            b = [f"(block [{', '.join(w[4])}])" for w in ways]
            emit({"if": ".ite ", "ifnil": f".ifNil {asked} " if cond else "", "while": ".scope (.loop (.scope "}[op] + " ".join(b) + ("))" if op == "while" else ""))
            py.append(("while", ways[0][5]) if op == "while" else ("if", cond, ways[0][5], ways[1][5]))
    def ok_so_far():
        try: Within(FNS, RULES).check(Fn("f", ps, early or INT, py), True); return True
        except Reject: return False
    FNS = {f["name"]: f["fn"] for f in earlier[1:]}
    def several(n):
        for _ in range(n):
            for _ in range(3):                          # mostly statements that both should accept
                keep = dict(vs), count[0], len(lean), len(py), set(gone); statement()
                if len(py) == keep[3]: gone.clear(); gone.update(keep[4]); break
                if r.random() < .04 or ok_so_far(): break
                vs.clear(); vs.update(keep[0]); gone.clear(); gone.update(keep[4])
                count[0] = keep[1]; del lean[keep[2]:], where[keep[2]:], py[keep[3]:]
    if MOVES and main:                                  # something to call with
        for _ in range(r.randrange(2, 5)):
            x = new(INT); let(x, ("int",), f".base (.int {x})")
            if r.random() < .9: y = new(R1); let(y, ("borrow", "r", (f"v{x}",)), f".base (.borrow {y} .r {x} [])")
        for _ in range(r.randrange(1, 3)):
            a, b = var(lambda t: t == R1), var(lambda t: t == R1)
            if a is not None and b is not None and a != b:
                x = new(Pair(R1, R1)); let(x, ("make", Pair(R1, R1)[1], [("move", (f"v{a}",)), ("move", (f"v{b}",))]), f".base (.pair {x} {a} {b})"); drop(a); drop(b)
    several(r.randrange(4, 18) if main and not MOVES else r.randrange(1, 8))
    def undo(keep):
        vs.clear(); vs.update(keep[0]); gone.clear(); gone.update(keep[4])
        count[0] = keep[1]; del lean[keep[2]:], where[keep[2]:], py[keep[3]:]
    def mark(): return dict(vs), count[0], len(lean), len(py), set(gone)
    if MOVES and main and r.random() < .8:              # a call that rearranges, a write, and a read of a slot
        for _ in range(r.choice([1, 1, 2])):
            for _ in range(60):
                keep = mark(); movers = [h for h in earlier if h.get("moves") and h["good"]]
                if not movers: break
                h = r.choice(movers)
                for m, t in h["params"]:                # borrow what it needs
                    if m == "sink" and t[0] == "view":
                        p, _ = pick(lambda u: u == t[2], t[1] == "w")
                        if p and not behind_span(p): q = lp(p); x = new(t); let(x, ("borrow", t[1], p), f".base (.borrow {x} .{t[1]} {q})")
                statement("call", h)
                if any(h.get("moves") and goes_to(lean[keep[2]:], h) for h in earlier) and ok_so_far(): break
                undo(keep)
        for _ in range(r.choice([1, 1, 2])):
            y = var(lambda t: t == INT); keep = mark()
            if y is not None:
                emit(f".base (.use .w {y} [])"); py.append(("eval", ("call", "touch", [("inout", (f"v{y}",))])))
                if not ok_so_far(): undo(keep)
        c = [p for p, t in places(lambda t: t == INT) if "*" in p]; r.shuffle(c)
        for p in c:
            keep = mark(); emit(f".base (.use .r {lp(p)})"); py.append(("eval", ("call", "touch", [("read", p)])))
            if not ok_so_far():
                if r.random() < .4: break
                undo(keep)
    elif MOVES and r.random() < (.7 if main else .15):  # one statement that Python refuses, to see whether Lean does
        for _ in range(40):
            keep = dict(vs), count[0], len(lean), len(py), set(gone); aimed()
            if len(py) > keep[3] and not ok_so_far(): break
            vs.clear(); vs.update(keep[0]); gone.clear(); gone.update(keep[4])
            count[0] = keep[1]; del lean[keep[2]:], where[keep[2]:], py[keep[3]:]
    for y in [y for y, (t, kind, _) in vs.items() if kind == "var" and t == L and r.random() < .9]:
        emit(f".base (.consume {y})"); py.append(("eval", ("call", "touch", [("sink", ("move", (f"v{y}",)))]))); vs[y] = (L, "temp", "")
    if returned[0] and early != INT:
        y = var(lambda t: t == early)
        if y is None: return None
    else: y = None if main or returned[0] or r.random() < .2 else var(lambda t: t != INT and not linear(t) or r.random() < .2)
    if y is None or vs[y][0] == INT: y = new(INT); let(y, ("int",), f".base (.int {y})")
    ret = vs[y][0]
    if returned[0]:
        emit(f".base (.move {R} {y})"); gone.add(y)
        for z in reversed(own(0)): emit(f".base (.drop {z})")
    py.append(("return", ("move", (f"v{y}",))) if ret != INT else ("eval", ("call", "touch", [("read", (f"v{y}",))])))
    can = [j for j, (_, m, t) in enumerate(ps) if not (m == "read" and t == INT or m == "sink" and not nonescaping(t))]
    by, dis = None, False
    if nonescaping(ret) and can and r.random() < .3: by = r.sample(can, r.randrange(1, len(can) + 1))
    use = can if by is None else by
    thru = [j for j in use if MOVES and by is not None and ps[j][1] == "inout" and may_move("inout", ps[j][2]) and copyable(ret) and r.random() < .7]
    if nonescaping(ret) and use and all(ps[j][1] == "read" for j in use): dis = r.random() < .6
    elif i is not None and r.random() < .05: dis = True                 # a wrong one: M5 of docs/06
    fn = Fn("main" if main else f"f{i}", ps, ret, py, None if by is None else [("through" if j in thru else "by", f"v{j}") for j in by], dis)
    b = lambda x: "true" if x else "false"; mv = thru or needs_moves(fn, {**BUILTIN, **FNS}) or any(h.get("moves") and goes_to(lean, h) for h in earlier)
    params = ", ".join(f"⟨{lty(t if m == 'sink' else View('r' if m == 'read' else 'w', t))}, {b(m != 'sink')}, {b(mv and may_move(m, t))}⟩" for _, m, t in ps)
    text = f"⟨[{params}], {lty(ret)}, {[j for j in use if j not in thru] if nonescaping(ret) else []}, {thru if nonescaping(ret) else []}, {b(dis)}, {'.scope (block body)' if returned[0] else 'block body'}, {R if returned[0] else y}⟩"
    text = f"(let body : List Stmt := [{', '.join(lean)}]; ({text}, body))"
    return {"fn": fn, "lean": text, "where": where, "params": [(m, t) for _, m, t in ps], "ret": ret, "name": fn.name, "index": i, "early": returned[0], "good": not MOVES or not refused_at({**BUILTIN, **FNS}, fn)[0], "thru": thru, "moves": bool(mv) and any(may_move(m, t) for _, m, t in ps)}

def program(r):
    pool = [some_type(r) for _ in range(r.choice([1, 2, 2, 3]))] + r.choice([[], [R1], [W1], [W1, View("w", W1)], [View("w", R1), R1], [Opt(L), View("w", Opt(L))]])
    if MOVES: pool = (pool if r.random() < .2 else []) + r.choice([[Pair(R1, R1), R1], [View("w", Pair(R1, R1)), R1], [View("w", R1), R1], [Pair(INT, R1), R1]])
    pool += [t[2] for t in pool if t[0] == "view"]
    fs = [{"params": [("read", ARENA)], "ret": W1, "name": "alloc", "index": 0, "thru": []}]
    for i in range(1, r.randrange(2, 5)): fs.append(function(r, i, fs, pool + [INT]))
    return fs[1:] + [function(r, None, fs, pool)]

def refused_at(fns, f):
    """The statement Python first refuses, counted from 1; as many as there are for the end; 0 if none."""
    n = len(f.body)
    if bad_attribute(f): return -1, ""
    try: Checker(fns, RULES).check(f); return 0, ""
    except Reject as e:
        why = str(e)
        if "needs-disjoint" in why: return -2, why
    for i in range(1, n):
        try: Checker(fns, RULES).check(Fn(f.name, f.params, INT, f.body[:i]), True)
        except Reject as e: return i, str(e)
    return n, why

HEAD = """import Vestra
namespace Vestra.Stores.Joined
open Vestra (Mode)
def at_ (P : Prog) (own : Nat → Option Ty) (ns : List Nat) (c : Env) (i : Nat) : List Stmt → Nat
  | [] => 0
  | q :: p => if assigns own q then i else match check P ns c q with | some (some d :: _) => at_ P own ns d (i + 1) p | some _ => 0 | none => i
def one (P : Prog) (F : Fn × List Stmt) : String := s!"{F.1.ok P} {F.1.disjointOk} {F.1.writable} {at_ P F.1.sinks F.1.names F.1.start 1 F.2}"
def outcome (P : Prog) (f : Nat) (picks : List Bool) : String :=
  match run P 9 picks f with | .stuck => "stuck" | .trap => "trap" | .ok _ => "ok"
def all_ (l : List (Fn × List Stmt)) (picks : List (List Bool)) :=
  let P := prog (l.map (·.1))
  IO.println (" ; ".intercalate (l.map (one P)) ++ " # " ++ " ".intercalate (picks.map (outcome P (l.length - 1))))
"""

def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    start = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    progs = [program(random.Random(s)) for s in range(start, start + count)]
    def picks(p):
        r = random.Random(p[-1]["lean"])
        return [[r.random() < .55 for _ in range(12)] for _ in range(4)]
    out = []
    with tempfile.TemporaryDirectory() as tmp:
        for c in range(0, count, 200):
            f = pathlib.Path(tmp) / "Compare.lean"
            f.write_text(HEAD + "".join(f"#eval all_ [{', '.join([ALLOC] + [g['lean'] for g in p])}] {str(picks(p)).lower()}\n" for p in progs[c:c + 200]))
            p = subprocess.run(["lake", "env", "lean", str(f)], cwd=HERE, capture_output=True, text=True)
            if p.returncode: sys.exit(p.stdout[:3000] + p.stderr[:2000])
            out += [l[l.index(" ; ") + 3:] for l in p.stdout.splitlines() if "#" in l and ";" in l]
    assert len(out) == count, (len(out), count)
    alone = {}; moved = used = thr = thr_used = 0; functions = accepted = differ = stuck = whole = calls = flow = exits = trap = unsound = 0
    for p, line in zip(progs, out):
        line, ran = line.rsplit(" # ", 1); fns = {**BUILTIN, **{g["name"]: g["fn"] for g in p}}; every = True
        for g, got in zip(p, line.split(" ; ")):
            ok, dis, sig, at = got.split(); n = len(g["fn"].body)
            a = 0 if ok == "true" else -1 if dis == "false" else -2 if sig == "false" else g["where"][int(at) - 1] + 1 if int(at) else n
            b, why = refused_at(fns, g["fn"])
            functions += 1; accepted += a == 0; every &= a == 0
            calls += a == 0 and ".call" in g["lean"]; flow += a == 0 and "(block [" in g["lean"]
            exits += a == 0 and (".exit" in g["lean"])
            moved += a == 0 and g["moves"]; thr += a == 0 and bool(g["thru"]); thr_used += a == 0 and any(h["thru"] and goes_to(g["lean"], h) for h in p[:-1]); used += a == 0 and any(h["moves"] and goes_to(g["lean"], h) for h in p[:-1])
            if MOVES:
                if bool(a) != bool(b): k = ("only Lean refuses, " + ("a call of one that rearranges" if any(h["moves"] and goes_to(g["lean"], h) for h in p[:-1])
                    else "one that rearranges" if g["moves"] else "one that has no parameter it could rearrange in Lean" if needs_moves(g["fn"], fns) else "other") if a else "only Python refuses: " + why.split(":")[0]); alone.setdefault(k, []).append(g)
            elif (bool(a) != bool(b)) if g["early"] else a != b:
                differ += 1
                if differ <= 4: print(f"lean {a}, python {b} ({why}) of {n}: {g['lean']}\n{show([g['fn']])}")
        whole += every; stuck += not every and "stuck" in ran; trap += every and "trap" in ran
        if every and "stuck" in ran: unsound += 1; print("ACCEPTED AND STUCK\n" + show([g["fn"] for g in p]))
    print(f"{count} programs, {functions} functions: {accepted} accepted ({calls} with calls, {flow} with branches or loops, {exits} with early exits), {functions - accepted} refused; the checkers differ on {differ}")
    if MOVES:
        print(f"{moved} accepted functions rearrange the views behind a parameter, {used} call one that may; {thr} have `through`, {thr_used} call one that has")
        for k, gs in alone.items(): print(f"  {k}: {len(gs)}")
        if "-v" in sys.argv:
            for k, gs in alone.items():
                for g in gs[:3]: print(k, "\n", g["lean"], "\n" + show([g["fn"]]))
    print(f"{whole} whole programs accepted ({trap} of them trap), {unsound} of them stuck; {stuck} of the others get stuck")
    return bool(differ or unsound)

if __name__ == "__main__": sys.exit(main())
