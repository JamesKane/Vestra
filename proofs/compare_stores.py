#!/usr/bin/env python3
"""Compare Vestra/Stores.lean with experiments/calculus/core.py on random programs.

    python3 compare_stores.py [programs]

Both must refuse a program at the same statement, or both accept it. An accepted program
is also run by the Lean machine, which must not get stuck."""
import pathlib, random, subprocess, sys, tempfile
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "experiments" / "calculus"))
from core import *
from cases import L1

L, W1, R1 = St("L"), View("w", INT), View("r", INT)
PAIRS = {}                                                    # a struct for each pair of types
def Pair(a, b):
    n = PAIRS.setdefault((a, b), f"P{len(PAIRS)}")
    STRUCTS[n] = ({"a": a, "b": b}, ""); return St(n)
def pair(t): return t[0] == "st" and t[1] != "L" and tuple(STRUCTS[t[1]][0].values())
def lty(t):
    if t == INT: return ".int"
    if t == L: return ".lin"
    if t[0] == "view": return f"(.view .{t[1]} {lty(t[2])})"
    if t[0] == "opt": return f"(.opt {lty(t[1])})"
    return "(.pair " + " ".join(map(lty, pair(t))) + ")"

STEP = {"a": ".fst", "b": ".snd", "*": ".star"}
def lp(p): return "[" + ", ".join(STEP[s] for s in p[1:]) + "]"

def program(r):
    vs, lean, py = [], [], []
    def new(t): vs.append(t); return len(vs) - 1
    def size(t): return 1 + sum(map(size, pair(t) or t[2:3] if t[0] == "view" else pair(t) or t[1:2] if t[0] == "opt" else pair(t) or []))
    def paths(ok):
        out = []
        def go(p, t):
            if ok(t): out.append((p, t))
            if len(p) > 5: return
            if t[0] == "view": go(p + ("*",), t[2])
            elif pair(t):
                for f, u in zip("ab", pair(t)): go(p + (f,), u)
        for i, t in enumerate(vs): go((f"v{i}",), t)
        return out
    def pick(ok=lambda t: True): c = paths(ok); return r.choice(c) if c else (None, None)
    def var(ok=lambda t: True): c = [i for i, t in enumerate(vs) if ok(t)]; return r.choice(c[-6:]) if c else None
    def let(x, e, q): lean.append(q); py.append(("let", f"v{x}", e))
    for _ in range(r.randrange(3, 16)):
        op = r.choice(["int", "lin", "nil"] + ["borrow", "store"] * 4 + ["pair", "put", "use"] * 2 + ["move", "copy", "unpack", "take", "take", "unwrap", "consume"])
        if not vs: op = r.choice(["int", "int", "lin", "nil"])
        if op == "int": let(new(INT), ("int",), f".int {len(vs) - 1}")
        elif op == "lin": let(new(L), L1, f".lin {len(vs) - 1}")
        elif op == "nil":
            t = r.choice([INT, L, W1, R1] + [u for u in vs if size(u) < 4][:3]); x = new(Opt(t)); let(x, ("nil", t), f".nil {x} {lty(t)}")
        elif op == "borrow":
            p, t = pick(lambda t: size(t) < 6); k = r.choice("rww")
            if p: x = new(View(k, t)); let(x, ("borrow", k, p), f".borrow {x} .{k} {p[0][1:]} {lp(p)}")
        elif op == "copy":
            p, t = pick(lambda t: copyable(t) or r.random() < .05)
            if p: x = new(t); let(x, ("copy", p), f".copy {x} {p[0][1:]} {lp(p)}")
        elif op == "move": y = var(); x = new(vs[y]); let(x, ("move", (f"v{y}",)), f".move {x} {y}")
        elif op == "pair":
            y, z = var(lambda t: size(t) < 5), var(lambda t: size(t) < 5)
            if y is None or z is None: continue
            t = Pair(vs[y], vs[z]); x = new(t); let(x, ("make", t[1], [("move", (f"v{y}",)), ("move", (f"v{z}",))]), f".pair {x} {y} {z}")
        elif op == "unpack":
            y = var(pair)
            if y is None: continue
            a, b = map(new, pair(vs[y])); lean.append(f".unpack {y} {a} {b}"); py.append(("destructure", [f"v{a}", f"v{b}"], (f"v{y}",)))
        elif op == "take":
            p, t = pick(lambda t: t[0] == "opt")
            if p: x = new(t); let(x, ("take", p), f".take {x} {p[0][1:]} {lp(p)}")
        elif op == "unwrap":
            y = var(lambda t: t[0] == "opt")
            if y is not None: x = new(vs[y][1]); let(x, ("unwrap", ("move", (f"v{y}",))), f".unwrap {x} {y}")
        elif op in ("store", "put"):
            z = var(lambda t: op == "store" or paths(lambda u: u == Opt(t)))
            if z is None: continue
            p, t = pick(lambda t: t == (vs[z] if op == "store" else Opt(vs[z])))
            if not p or p == (f"v{z}",): continue
            lean.append(f".{op} {p[0][1:]} {lp(p)} {z}"); py.append(({"store": "assign", "put": "put"}[op], p, ("move", (f"v{z}",))))
        elif op == "use":
            p, t = pick(lambda t: t == INT); k = r.choice("rw")
            if p: lean.append(f".use .{k} {p[0][1:]} {lp(p)}"); py.append(("eval", ("call", "touch", [("read" if k == "r" else "inout", p)])))
        elif op == "consume":
            y = var(lambda t: t == L)
            if y is not None: lean.append(f".consume {y}"); py.append(("eval", ("call", "touch", [("sink", ("move", (f"v{y}",)))])))
    return lean, py

RULES = Rules(off={"anchor"})
def refused_at(py):
    for i in range(1, len(py) + 1):
        try: Checker({}, RULES).check(Fn("main", [], INT, py[:i]), True)
        except Reject as e: return i, str(e)
    return 0, ""

HEAD = """import Vestra
namespace Vestra.Stores
open Vestra (Mode)
def go (c : Env) (s : Option St) (i : Nat) (at_ : Nat) (bad : String) : List Stmt → String
  | [] => s!"{at_} {bad}"
  | q :: p =>
    let c' := if at_ = 0 then check c q else none
    let at' := if at_ = 0 && c'.isNone then i else at_
    match s with
    | none => go (c'.getD c) none (i + 1) at' bad p
    | some s => match step s q with
      | .ok s' => go (c'.getD c) (some s') (i + 1) at' bad p
      | .trap => go (c'.getD c) none (i + 1) at' (if bad = "-" then "trap" else bad) p
      | .stuck => go (c'.getD c) none (i + 1) at' (if at' = 0 then "UNSOUND" else "stuck") p
def all_ (p : List Stmt) := IO.println ("# " ++ go .empty (some .empty) 1 0 "-" p)
"""

def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    start = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    progs = [program(random.Random(s)) for s in range(start, start + count)]
    out = []
    with tempfile.TemporaryDirectory() as tmp:
        for c in range(0, count, 250):
            f = pathlib.Path(tmp) / "Compare.lean"
            f.write_text(HEAD + "".join(f"#eval all_ [{', '.join(l)}]\n" for l, _ in progs[c:c + 250]))
            p = subprocess.run(["lake", "env", "lean", str(f)], cwd=HERE, capture_output=True, text=True)
            if p.returncode: sys.exit(p.stdout[:3000] + p.stderr[:2000])
            out += [l.split("# ")[1].split() for l in p.stdout.splitlines() if "# " in l]
    assert len(out) == count, (len(out), count)
    differ = accepted = stuck = unsound = trap = 0
    for (lean, py), (a, ran) in zip(progs, out):
        b, why = refused_at(py); a = int(a)
        accepted += a == 0; stuck += ran == "stuck"; unsound += ran == "UNSOUND"; trap += a == 0 and ran == "trap"
        if a != b or ran == "UNSOUND":
            differ += a != b
            if differ + unsound <= 5: print(f"lean {a} ({ran}), python {b} ({why}) of {len(py)}: {lean}\n{show([Fn('main', [], INT, py)])}")
    print(f"{count} programs: {accepted} accepted ({trap} of them trap), {count - accepted} refused ({stuck} of them get stuck); the checkers differ on {differ}; accepted and stuck: {unsound}")
    return bool(differ or unsound)

if __name__ == "__main__": sys.exit(main())
