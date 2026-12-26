#!/usr/bin/env python3
"""Compare Vestra/Joined.lean with experiments/calculus/core.py on random programs with calls,
structs, optionals and stores through views.

    python3 compare_joined.py [programs] [first seed]

For each function, both must refuse it at the same statement, or both accept it. An accepted
program is also run on the Lean machine. A `read` or `inout` parameter is a view in Lean and a
place in Python; a lent argument is a view made just before the call in Lean, and part of the
call in Python. A pair is a struct with fields `f0` and `f1`.

Left out: borrowing through a `Span` that a `read` or `inout` parameter holds. Lean refuses more
there, since the parameter is itself a view and is named as a source."""
import pathlib, random, subprocess, sys, tempfile
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "experiments" / "calculus"))
from core import *
from cases import L1

RULES = Rules(own_stores=False)                   # stores as in `keeps`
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
ALLOC = "⟨[⟨.view .r .int, true⟩], .view .w .int, [0], true, [.raw 1 .w], 1⟩"
R1, W1 = View("r", INT), View("w", INT)

def some_type(r, d=0):
    k = r.random()
    if d > 2 or k < .3: return r.choice([INT, INT, L])
    if k < .62: return View(r.choice("rww"), some_type(r, d + 1))
    if k < .8: return Opt(some_type(r, d + 1))
    return Pair(some_type(r, d + 1), some_type(r, d + 1))

def function(r, i, earlier, pool):
    main = i is None
    ps = []
    for j in range(0 if main else r.choice([1, 1, 2, 2, 3])):
        m, t = r.choice(["read", "inout", "inout", "sink", "sink"]), r.choice(pool)
        if m == "read" and t[:2] == ("view", "r"): m = "sink"       # its place is no source: no such thing in Lean
        ps.append((f"v{j}", m, t))
    vs = {j: (t, "lent" if m != "sink" else "var", m) for j, (_, m, t) in enumerate(ps)}
    lean, py, where = [], [], []; count = [len(ps)]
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
    def drop(y): vs[y] = (vs[y][0], "temp", "") if r.random() < .95 else vs[y]
    def value(want):                                    # an argument, moved: (Lean variable, Python)
        y = var(lambda t: t == want)
        if y is None: return None
        x = new(want, "temp"); emit(f".base (.move {x} {y})"); drop(y); return x, ("move", (f"v{y}",))
    def behind_span(p):
        t, kind, _ = vs[int(p[0][1:])]
        return kind == "lent" and "*" in p and type_at(t, p[1:p.index("*")])[0][1] == "r"
    def lend(k, p, t): x = new(View(k, t), "temp"); emit(f".base (.borrow {x} .{k} {lp(p)})"); return x
    def statement(op=None):
        op = op or r.choice(["int", "lin", "nil", "arena"] + ["borrow"] * 5 + ["copy", "copy", "move", "pair", "pair", "unpack", "take", "unwrap"] + ["store"] * 4 + ["put"] * 2 + ["use"] * 4 + ["consume"] + ["call"] * 16)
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
        elif op == "use":
            k = r.choice("rw"); p, t = pick(lambda t: t == INT, k == "w")
            if p: emit(f".base (.use .{k} {lp(p)})"); py.append(("eval", ("call", "touch", [("read" if k == "r" else "inout", p)])))
        elif op == "consume":
            y = var(lambda t: t == L)
            if y is not None: emit(f".base (.consume {y})"); py.append(("eval", ("call", "touch", [("sink", ("move", (f"v{y}",)))]))); drop(y)
        elif op == "call":
            f = r.choice(earlier + earlier[1:]); n, keep, c, tmp, a_ = len(lean), dict(vs), count[0], [], []
            for m, t in f["params"]:
                if m == "sink": g = value(t); g and (tmp.append(g[0]), a_.append(("sink", g[1])))
                else:
                    p, _ = pick(lambda u: u == t, m == "inout"); g = p = p and not behind_span(p) and p
                    if p: tmp.append(lend("r" if m == "read" else "w", p, t)); a_.append((m, p))
                if not g: del lean[n:], where[n:]; vs.clear(); vs.update(keep); count[0] = c; return
            x = new(f["ret"]); emit(f".call {x} {f['index']} {tmp}"); py.append(("let", f"v{x}", ("call", f["name"], a_)))
    def ok_so_far():
        try: Checker(FNS, RULES).check(Fn("f", ps, INT, py), True); return True
        except Reject: return False
    FNS = {f["name"]: f["fn"] for f in earlier[1:]}
    for _ in range(r.randrange(4, 18) if main else r.randrange(1, 8)):
        for _ in range(3):                              # mostly statements that both should accept
            keep = dict(vs), count[0], len(lean), len(py); statement()
            if len(py) == keep[3] or r.random() < .04 or ok_so_far(): break
            vs.clear(); vs.update(keep[0]); count[0] = keep[1]; del lean[keep[2]:], where[keep[2]:], py[keep[3]:]
    for y in [y for y, (t, kind, _) in vs.items() if kind == "var" and t == L and r.random() < .9]:
        emit(f".base (.consume {y})"); py.append(("eval", ("call", "touch", [("sink", ("move", (f"v{y}",)))]))); vs[y] = (L, "temp", "")
    y = None if main or r.random() < .2 else var(lambda t: t != INT and not linear(t) or r.random() < .2)
    if y is None or vs[y][0] == INT: y = new(INT); let(y, ("int",), f".base (.int {y})")
    ret = vs[y][0]
    py.append(("return", ("move", (f"v{y}",))) if ret != INT else ("eval", ("call", "touch", [("read", (f"v{y}",))])))
    can = [j for j, (_, m, t) in enumerate(ps) if not (m == "read" and t == INT or m == "sink" and not nonescaping(t))]
    by, dis = None, False
    if nonescaping(ret) and can and r.random() < .3: by = r.sample(can, r.randrange(1, len(can) + 1))
    use = can if by is None else by
    if nonescaping(ret) and use and all(ps[j][1] == "read" for j in use): dis = r.random() < .6
    fn = Fn("main" if main else f"f{i}", ps, ret, py, None if by is None else [("by", f"v{j}") for j in by], dis)
    b = lambda x: "true" if x else "false"
    params = ", ".join(f"⟨{lty(t if m == 'sink' else View('r' if m == 'read' else 'w', t))}, {b(m != 'sink')}⟩" for _, m, t in ps)
    text = f"⟨[{params}], {lty(ret)}, {use if nonescaping(ret) else []}, {b(dis)}, [{', '.join(lean)}], {y}⟩"
    return {"fn": fn, "lean": text, "where": where, "params": [(m, t) for _, m, t in ps], "ret": ret, "name": fn.name, "index": i}

def program(r):
    pool = [some_type(r) for _ in range(r.choice([1, 2, 2, 3]))] + r.choice([[], [R1], [W1], [W1, View("w", W1)], [View("w", R1), R1], [Opt(L), View("w", Opt(L))]])
    pool += [t[2] for t in pool if t[0] == "view"]
    fs = [{"params": [("read", ARENA)], "ret": W1, "name": "alloc", "index": 0}]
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
def at_ (P : Prog) (c : Env) (i : Nat) : List Stmt → Nat
  | [] => 0
  | q :: p => match check P c q with | some d => at_ P d (i + 1) p | none => i
def one (P : Prog) (F : Fn) : String := s!"{F.ok P} {F.writable} {at_ P F.start 1 F.body}"
def outcome (P : Prog) (f : Nat) : String := match run P 9 f with | .stuck => "stuck" | .trap => "trap" | .ok _ => "ok"
def all_ (l : List Fn) := IO.println (" ; ".intercalate (l.map (one (prog l))) ++ s!" # {outcome (prog l) (l.length - 1)}")
"""

def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    start = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    progs = [program(random.Random(s)) for s in range(start, start + count)]
    out = []
    with tempfile.TemporaryDirectory() as tmp:
        for c in range(0, count, 200):
            f = pathlib.Path(tmp) / "Compare.lean"
            f.write_text(HEAD + "".join(f"#eval all_ [{', '.join([ALLOC] + [g['lean'] for g in p])}]\n" for p in progs[c:c + 200]))
            p = subprocess.run(["lake", "env", "lean", str(f)], cwd=HERE, capture_output=True, text=True)
            if p.returncode: sys.exit(p.stdout[:3000] + p.stderr[:2000])
            out += [l[l.index(" ; ") + 3:] for l in p.stdout.splitlines() if "#" in l and ";" in l]
    assert len(out) == count, (len(out), count)
    functions = accepted = differ = stuck = whole = calls = trap = unsound = 0
    for p, line in zip(progs, out):
        line, ran = line.rsplit(" # ", 1); fns = {**BUILTIN, **{g["name"]: g["fn"] for g in p}}; every = True
        for g, got in zip(p, line.split(" ; ")):
            ok, sig, at = got.split(); n = len(g["fn"].body)
            a = 0 if ok == "true" else -2 if sig == "false" else g["where"][int(at) - 1] + 1 if int(at) else n
            b, why = refused_at(fns, g["fn"])
            functions += 1; accepted += a == 0; every &= a == 0
            calls += a == 0 and ".call" in g["lean"]
            if a != b:
                differ += 1
                if differ <= 4: print(f"lean {a}, python {b} ({why}) of {n}: {g['lean']}\n{show([g['fn']])}")
        whole += every; stuck += not every and ran == "stuck"; trap += every and ran == "trap"
        if every and ran == "stuck": unsound += 1; print("ACCEPTED AND STUCK\n" + show([g["fn"] for g in p]))
    print(f"{count} programs, {functions} functions: {accepted} accepted ({calls} with calls), {functions - accepted} refused; the checkers differ on {differ}")
    print(f"{whole} whole programs accepted ({trap} of them trap), {unsound} of them stuck; {stuck} of the others get stuck")
    return bool(differ or unsound)

if __name__ == "__main__": sys.exit(main())
