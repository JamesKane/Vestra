#!/usr/bin/env python3
"""Compare Vestra/Calls.lean with experiments/calculus/core.py on random programs with calls.

    python3 compare_calls.py [programs]

For each function, both must refuse it at the same statement, or both accept it.
A `read` or `inout` parameter is a view in Lean and a place in Python; a lent argument
is a view made just before the call in Lean, and part of the call in Python."""
import pathlib, random, subprocess, sys, tempfile
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "experiments" / "calculus"))
from core import *
from cases import L1

RULES = Rules(off={"anchor"})                     # SPEC.md §5.4 has no anchors any more
R1, W1, L = View("r", INT), View("w", INT), St("L")
ALLOC = "⟨[⟨.view .r, true⟩], .view .w, [0], true, .fresh .w⟩"

def lty(t): return {"int": ".int", "arena": ".int", "st": ".lin"}.get(t[0]) or f".view .{t[1]}"

def function(r, i, earlier):
    main = i is None
    ps = [] if main else [(f"v{j}", *r.choice([("read", INT), ("inout", INT), ("read", ARENA), ("sink", R1), ("sink", W1), ("sink", W1), ("sink", INT), ("sink", L)]))
                          for j in range(r.randrange(1, 4))]
    # a variable: (kind, type); a lent one is a place in Python and a view in Lean
    vs = [("lent" if m != "sink" else "var", t, m) for _, m, t in ps]
    lean, py, where = [], [], []
    def new(t): vs.append(("var", t, "")); return len(vs) - 1
    def emit(q): lean.append(q); where.append(len(py))
    def lend(k, y):                                # a new Lean view of what a place names; its Python path
        kind, t, _ = vs[y]
        x = new(View(k, t if kind == "lent" or t[0] != "view" else t[2])); vs[x] = ("temp", vs[x][1], "")
        if kind == "lent": emit(f".reborrow {x} .{k} {y}"); return x, (f"v{y}",)
        if t[0] == "view": emit(f".reborrow {x} .{k} {y}"); return x, (f"v{y}", "*")
        emit(f".borrow {x} .{k} {y}"); return x, (f"v{y}",)
    def pick(ok): c = [j for j, v in enumerate(vs) if v[0] != "temp" and ok(v)]; return r.choice(c) if c else None
    def give(want):                                # an expression of a type, moved: (Lean variable, Python)
        y = pick(lambda v: v[0] == "var" and v[1] == want)
        if y is None: return None
        x = new(want); vs[x] = ("temp", want, ""); emit(f".move {x} {y}"); return x, ("move", (f"v{y}",))
    def statement():
        op = r.choice(["int", "arena", "lin", "borrow", "borrow", "use", "use", "use", "move", "copy", "consume"] + ["call"] * 7)
        if op in ("int", "arena", "lin"):
            t = {"int": INT, "arena": ARENA, "lin": L}[op]; x = new(t); emit(f".{'lin' if op == 'lin' else 'int'} {x}")
            py.append(("let", f"v{x}", {"int": ("int",), "arena": ("new", ARENA), "lin": L1}[op]))
        elif op == "borrow":
            k = r.choice("rw"); y = pick(lambda v: v[1] in (INT, ARENA) or v[1][0] == "view")
            if y is None: return
            x, p = lend(k, y); vs[x] = ("var", vs[x][1], ""); py.append(("let", f"v{x}", ("borrow", k, p)))
        elif op == "use":
            k = r.choice("rw"); y = pick(lambda v: v[1] in (INT, ARENA) or v[1][0] == "view")
            if y is None: return
            kind, t, _ = vs[y]; through = kind == "lent" or t[0] == "view"
            emit(f".{'useVia' if through else 'use'} .{k} {y}")
            p = (f"v{y}",) if kind == "lent" or not through else (f"v{y}", "*")
            py.append(("eval", ("call", "touch", [("read" if k == "r" else "inout", p)])))
        elif op == "move":
            y = pick(lambda v: v[0] == "var")
            if y is None: return
            x = new(vs[y][1]); emit(f".move {x} {y}"); py.append(("let", f"v{x}", ("move", (f"v{y}",))))
        elif op == "copy":
            y = pick(lambda v: v[0] == "var" and v[1][:2] == ("view", "r"))
            if y is None: return
            x = new(vs[y][1]); emit(f".copy {x} {y}"); py.append(("let", f"v{x}", ("copy", (f"v{y}",))))
        elif op == "consume":
            y = pick(lambda v: v[0] == "var" and v[1] == L)
            if y is None: return
            emit(f".consume {y}"); py.append(("eval", ("call", "touch", [("sink", ("move", (f"v{y}",)))])))
        else:
            f = r.choice(earlier); n, tmp, args = len(lean), [], []
            size = len(vs)
            for m, t in f["params"]:
                if m == "sink":
                    g = give(t)
                    if g is None: del lean[n:], where[n:], vs[size:]; return
                    tmp.append(g[0]); args.append(("sink", g[1]))
                else:
                    y = pick(lambda v: v[1] == t or v[1][0] == "view" and v[1][2] == t)
                    if y is None: del lean[n:], where[n:], vs[size:]; return
                    x, p = lend("r" if m == "read" else "w", y); tmp.append(x); args.append((m, p))
            x = new(f["ret"]); emit(f".call {x} {f['index']} {tmp}"); py.append(("let", f"v{x}", ("call", f["name"], args)))
    for _ in range(r.randrange(2, 11) if main else r.randrange(0, 6)): statement()
    ret = INT if main else r.choice([INT, R1, W1, W1])
    y = pick(lambda v: v[0] == "var" and v[1] == ret) if ret != INT else None
    if y is None and ret != INT and r.random() < .7:         # or a view of a parameter
        z = pick(lambda v: v[0] == "lent" and v[1] == INT)
        if z is not None:
            y, p = lend(ret[1], z); vs[y] = ("var", ret, ""); py.append(("let", f"v{y}", ("borrow", ret[1], p)))
    if y is None: ret = INT; y = new(INT); emit(f".int {y}"); py.append(("let", f"v{y}", ("int",)))
    if ret != INT and r.random() < .05: ret = R1
    py.append(("return", ("move", (f"v{y}",))) if ret != INT else ("eval", ("call", "touch", [("read", (f"v{y}",))])))
    # `@bounded` may name only what can give a source
    can = [j for j, (_, m, t) in enumerate(ps) if not (m == "read" and t == INT or m == "sink" and t[0] != "view")]
    by, dis = None, False
    if ret != INT and can and r.random() < .4: by = r.sample(can, r.randrange(1, len(can) + 1))
    use = can if by is None else by
    if ret != INT and use and all(ps[j][1] == "read" for j in use): dis = r.random() < .6
    fn = Fn(f"f{i}" if not main else "main", ps, ret, py, None if by is None else [("by", f"v{j}") for j in by], dis)
    b = lambda x: "true" if x else "false"
    params = ", ".join(f"⟨{lty(t) if m == 'sink' else '.view .r' if m == 'read' else '.view .w'}, {b(m != 'sink')}⟩" for _, m, t in ps)
    text = f"⟨[{params}], {lty(ret)}, {use if ret != INT else []}, {b(dis)}, .code [{', '.join(lean)}] {y}⟩"
    return {"fn": fn, "lean": text, "where": where, "params": [(m, t) for _, m, t in ps], "ret": ret, "name": fn.name, "index": i}

def program(r):
    fs = [{"params": [("read", ARENA)], "ret": W1, "name": "alloc", "index": 0}]
    for i in range(1, r.randrange(2, 5)): fs.append(function(r, i, fs))
    return fs[1:] + [function(r, None, fs)]

def refused_at(fns, f):
    """The statement Python first refuses, counted from 1; one more than the last for the end; 0 if none."""
    n = len(f.body)
    if bad_attribute(f): return -1
    try: Checker(fns, RULES).check(f); return 0
    except Reject as e:
        if e.args and "needs-disjoint" in str(e): return -2
    for i in range(1, n):
        try: Checker(fns, RULES).check(Fn(f.name, f.params, INT, f.body[:i]), True)
        except Reject: return i
    return n

HEAD = """import Vestra
namespace Vestra.Calls
open Vestra (Mode Ty)
def at_ (P : Prog) (c : Env) (i : Nat) : List Stmt → Nat
  | [] => 0
  | q :: p => match check P c q with | some d => at_ P d (i + 1) p | none => i
def one (P : Prog) (F : Fn) : String := match F.body with
  | .code p _ => s!"{F.ok P} {F.writable && F.disjointOk} {at_ P F.start 1 p}"
  | _ => ""
def runsOk (P : Prog) (f : Nat) : Bool := match run P 9 f with | .stuck => false | _ => true
def all_ (l : List Fn) := IO.println (" ; ".intercalate (l.map (one (prog l))) ++ s!" # {runsOk (prog l) (l.length - 1)}")
"""

def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    progs = [program(random.Random(s)) for s in range(count)]
    out = []
    with tempfile.TemporaryDirectory() as tmp:
        for c in range(0, count, 200):
            f = pathlib.Path(tmp) / "Compare.lean"
            f.write_text(HEAD + "".join(f"#eval all_ [{', '.join([ALLOC] + [g['lean'] for g in p])}]\n" for p in progs[c:c + 200]))
            p = subprocess.run(["lake", "env", "lean", str(f)], cwd=HERE, capture_output=True, text=True)
            if p.returncode: sys.exit(p.stdout[:3000] + p.stderr[:2000])
            out += [l[l.index(" ; ") + 3:] for l in p.stdout.splitlines() if "#" in l and ";" in l]
    assert len(out) == count, (len(out), count)
    functions = accepted = differ = stuck = whole = calls = 0
    for p, line in zip(progs, out):
        line, ran = line.rsplit(" # ", 1); fns = {**BUILTIN, **{g["name"]: g["fn"] for g in p}}; every = True
        for g, got in zip(p, line.split(" ; ")):
            ok, sig, at = got.split(); n = len(g["fn"].body)
            a = 0 if ok == "true" else -2 if sig == "false" else g["where"][int(at) - 1] + 1 if int(at) else n
            b = refused_at(fns, g["fn"])
            functions += 1; accepted += a == 0; every &= a == 0
            calls += a == 0 and ".call" in g["lean"]
            if a != b:
                differ += 1
                if differ <= 4: print(f"lean {a}, python {b} of {n}: {g['lean']}\n{show([g['fn']])}")
        whole += every; stuck += not every and ran == "false"
        assert not (every and ran == "false")
    print(f"{count} programs, {functions} functions: {accepted} accepted ({calls} with calls), {functions - accepted} refused; the checkers differ on {differ}")
    print(f"{whole} whole programs accepted, none stuck; {stuck} of the others get stuck")
    return bool(differ)

if __name__ == "__main__": sys.exit(main())
