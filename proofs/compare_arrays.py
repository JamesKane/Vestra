#!/usr/bin/env python3
"""Compare Vestra/Arrays.lean with experiments/calculus/core.py on random programs with arrays.

    python3 compare_arrays.py [programs] [first seed]

The two work out a run-time index differently: core.py by which paths overlap, Lean by a branch for each element.
Both must refuse a program at the same statement, or both accept it. An accepted program is also run by the
Lean machine, eight times with other choices, and must not get stuck."""
import pathlib, random, subprocess, sys, tempfile
HERE = pathlib.Path(__file__).resolve().parent
from compare_stores import *
from compare_stores import lty as lty_

def lty(t):
    if t[0] == "arr": return f"(arr 3 {lty(t[1])})"
    if t[0] == "view": return f"(.view .{t[1]} {lty(t[2])})"
    if t[0] == "opt": return f"(.opt {lty(t[1])})"
    return "(.pair " + " ".join(map(lty, pair(t))) + ")" if pair(t) else lty_(t)
def ip(p): return "[" + ", ".join(".inr (.any 3)" if s == "#?" else f".inr (.const 3 {s[1]})" if s[0] == "#" else ".inl " + STEP[s] for s in p[1:]) + "]"
def size(t): return 1 + sum(map(size, pair(t) or ([t[2]] if t[0] == "view" else [t[1]] if t[0] in ("opt", "arr") else [])))

def program(r):
    vs, lean, py, extra = [], [], [], [500]
    def new(t): vs.append(t); return len(vs) - 1
    def tmp(): extra[0] += 1; return extra[0]
    def paths(ok):
        out = []
        def go(p, t):
            if ok(t): out.append((p, t))
            if len(p) > 5: return
            if t[0] == "view": go(p + ("*",), t[2])
            elif t[0] == "arr":
                for i in ("#0", "#1", "#2", "#?", "#?"): go(p + (i,), t[1])
            elif pair(t):
                for f, u in zip("ab", pair(t)): go(p + (f,), u)
        for i, t in enumerate(vs): go((f"v{i}",), t)
        return out
    def pick(ok=lambda t: True):
        c = paths(ok); d = [x for x in c if any(s[0] == "#" for s in x[0][1:])]
        return r.choice(d if d and r.random() < .7 else c) if c else (None, None)
    def var(ok=lambda t: True): c = [i for i, t in enumerate(vs) if ok(t)]; return r.choice(c[-6:]) if c else None
    def base(q): return f".base ({q})"
    def let(x, e, *q): lean.append(q[0] if len(q) == 1 else f"block [{', '.join(q)}]"); py.append(("let", f"v{x}", e))
    def way(k, p, f): return f"{'reads' if k == 'r' else 'writes ' + p[0][1:]} {ip(p)} (fun p => {f} )"
    def small(branch=False):
        """A statement that makes no variable: (Lean, Python). In a branch it does not assign a whole variable: if that was
        moved out before, one way alone would have it, which Lean wants dropped by hand."""
        op = r.choice(["use", "nil", "nil", "put"])
        if op == "use":
            p, t = pick(lambda t: t == INT); k = r.choice("rw")
            if p: return way(k, p, f".use .{k} {p[0][1:]} p"), ("eval", ("call", "touch", [("read" if k == "r" else "inout", p)]))
        p, t = pick(lambda t: t[0] == "opt" and (op == "nil" or t[1] in (L, INT))); z = tmp()
        if not p or branch and len(p) == 1: return None
        if op == "nil": return f"block [{base(f'.nil {z} {lty(t[1])}')}, {way('w', p, f'.store {p[0][1:]} p {z}')}]", ("assign", p, ("nil", t[1]))
        return f"block [{base(('.lin ' if t[1] == L else '.int ') + str(z))}, {way('w', p, f'.put {p[0][1:]} p {z}')}]", ("put", p, L1 if t[1] == L else ("int",))
    for n in range(r.randrange(4, 15)):
        op = r.choice(["int", "lin", "array", "array", "nils"] + ["borrow", "store", "small"] * 4 + ["if"] * 3 + ["pair", "take", "copy"] * 2 + ["move", "unpack", "unwrap", "consume"])
        if n < 2: op = r.choice(["int", "nils", "nils", "ints"])
        if op == "int": let(new(INT), ("int",), base(f".int {len(vs) - 1}"))
        elif op == "lin": let(new(L), L1, base(f".lin {len(vs) - 1}"))
        elif op in ("nils", "ints"):
            t = L if r.random() < .6 else r.choice([INT, R1, W1]); a, b, c, d = (tmp() for _ in range(4)); u = INT if op == "ints" else Opt(t); x = new(Arr(u))
            one = (lambda z: base(f".int {z}")) if op == "ints" else (lambda z: base(f".nil {z} {lty(t)}"))
            let(x, ("array", [("int",) if op == "ints" else ("nil", t)] * 3), one(a), one(b), one(c), base(f".pair {d} {b} {c}"), base(f".pair {x} {a} {d}"))
        elif op == "array":
            y = var(lambda t: size(t) < 5); same = [i for i, t in enumerate(vs) if y is not None and t == vs[y]]
            if y is None or len(same) < 3: continue
            a, b, c = r.sample(same, 3); d = tmp(); x = new(Arr(vs[y]))
            let(x, ("array", [("move", (f"v{i}",)) for i in (a, b, c)]), base(f".pair {d} {b} {c}"), base(f".pair {x} {a} {d}"))
        elif op == "borrow":
            p, t = pick(lambda t: size(t) < 6); k = r.choice("rww")
            if p: x = new(View(k, t)); let(x, ("borrow", k, p), way(k, p, f".borrow {x} .{k} {p[0][1:]} p"))
        elif op == "copy":
            p, t = pick(lambda t: copyable(t) or r.random() < .05)
            if p: x = new(t); let(x, ("copy", p), way("r", p, f".copy {x} {p[0][1:]} p"))
        elif op == "move": y = var(); x = new(vs[y]); let(x, ("move", (f"v{y}",)), base(f".move {x} {y}"))
        elif op == "pair":
            y, z = var(lambda t: size(t) < 5), var(lambda t: size(t) < 5)
            if y is None or z is None: continue
            t = Pair(vs[y], vs[z]); x = new(t); let(x, ("make", t[1], [("move", (f"v{y}",)), ("move", (f"v{z}",))]), base(f".pair {x} {y} {z}"))
        elif op == "unpack":
            y = var(pair)
            if y is None: continue
            a, b = map(new, pair(vs[y])); lean.append(base(f".unpack {y} {a} {b}")); py.append(("destructure", [f"v{a}", f"v{b}"], (f"v{y}",)))
        elif op == "take":
            p, t = pick(lambda t: t[0] == "opt")
            if p: x = new(t); let(x, ("take", p), way("w", p, f".take {x} {p[0][1:]} p"))
        elif op == "unwrap":
            y = var(lambda t: t[0] == "opt")
            if y is not None: x = new(vs[y][1]); let(x, ("unwrap", ("move", (f"v{y}",))), base(f".unwrap {x} {y}"))
        elif op == "store":
            put = r.random() < .3; z = var(lambda t: not put or paths(lambda u: u == Opt(t)))
            if z is None: continue
            p, t = pick(lambda t: t == (Opt(vs[z]) if put else vs[z]))
            if not p or p == (f"v{z}",): continue
            lean.append(way("w", p, f".{'put' if put else 'store'} {p[0][1:]} p {z}")); py.append(("put" if put else "assign", p, ("move", (f"v{z}",))))
        elif op == "small":
            s = small()
            if s: lean.append(s[0]); py.append(s[1])
        elif op == "if":
            a, b = ([s for s in (small(True) for _ in range(r.randrange(0, 3))) if s] for _ in "ab"); p, t = pick(lambda t: t[0] == "opt")
            la, lb = (f"(block [{', '.join(s[0] for s in x)}])" for x in (a, b)); pa, pb = ([s[1] for s in x] for x in (a, b))
            if p and r.random() < .8:
                if len(p) > 1 and r.random() < .5: z = tmp(); pa.insert(0, ("assign", p, ("nil", t[1]))); la = f"(block [{base(f'.nil {z} {lty(t[1])}')}, {way('w', p, f'.store {p[0][1:]} p {z}')}, {la}])"
                lean.append(f"ifNilAt {p[0][1:]} {ip(p)} {la} {lb}"); py.append(("if", ("isnil", p), pa, pb))
            else: lean.append(f".ite {la} {lb}"); py.append(("if", None, pa, pb))
        elif op == "consume":
            y = var(lambda t: t == L)
            if y is not None: lean.append(base(f".consume {y}")); py.append(("eval", ("call", "touch", [("sink", ("move", (f"v{y}",)))])))
    if r.random() < .8:                                       # use up what is linear, as far as may be
        for i, t in list(enumerate(vs)):
            if t == L and refused_at(py + [("eval", ("call", "touch", [("sink", ("move", (f"v{i}",)))]))], True)[0] == 0: lean.append(base(f".consume {i}")); py.append(("eval", ("call", "touch", [("sink", ("move", (f"v{i}",)))])))
    return lean, py

RULES = Rules()
def refused_at(py, partial=False):
    """The statement that is refused, from 1; one more for the end of the function; 0 if none."""
    for i in range(len(py) if partial else 1, len(py) + 1):
        try: Checker({}, RULES).check(Fn("main", [], INT, py[:i]), True)
        except Reject as e: return i, str(e)
    if partial: return 0, ""
    try: Checker({}, RULES).check(Fn("main", [], INT, py)); return 0, ""
    except Reject as e: return len(py) + 1, str(e)

HEAD = """import Vestra
namespace Vestra.Stores.Joined.Arrays
open Vestra (Mode)
def at_ (ns : List Nat) (c : Env) (i : Nat) : List Stmt → Nat
  | [] => i
  | q :: p => match check (prog []) ns c q with | some (some d :: _) => at_ ns d (i + 1) p | _ => i
def all_ (p : List Stmt) (picks : List (List Bool)) :=
  let F := { main [] with body := block (p ++ [.base (.int 999)]), result := 999 }
  let r := picks.map fun x => gets_stuck [F] x
  IO.println s!"# {if accepted [F] then 0 else at_ F.names .empty 1 p} {r.any id}"
"""

def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    start = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    progs = [program(random.Random(s)) for s in range(start, start + count)]
    out = []
    with tempfile.TemporaryDirectory() as tmp:
        for c in range(0, count, 200):
            f = pathlib.Path(tmp) / "Compare.lean"; r = random.Random(c)
            f.write_text(HEAD + "".join(f"#eval all_ [{', '.join(l)}] {str([[r.random() < .5 for _ in range(30)] for _ in range(8)]).lower()}\n" for l, _ in progs[c:c + 200]))
            p = subprocess.run(["lake", "env", "lean", str(f)], cwd=HERE, capture_output=True, text=True)
            if p.returncode: sys.exit(p.stdout[:3000] + p.stderr[:2000])
            out += [l.split("# ")[1].split() for l in p.stdout.splitlines() if l.startswith("# ")]
    assert len(out) == count, (len(out), count)
    differ = accepted = stuck = unsound = dyn = 0
    for (lean, py), (a, ran) in zip(progs, out):
        b, why = refused_at(py); a = int(a); ran = ran == "true"
        accepted += a == 0; stuck += ran and a != 0; unsound += ran and a == 0; dyn += a == 0 and ".any 3" in str(lean)
        if a != b or ran and a == 0:
            differ += a != b
            if differ + unsound <= 4: print(f"lean {a} ({ran}), python {b} ({why}) of {len(py)}: {lean}\n{show([Fn('main', [], INT, py)])}")
    print(f"{count} programs: {accepted} accepted ({dyn} with a run-time index), {count - accepted} refused ({stuck} of them get stuck); the checkers differ on {differ}; accepted and stuck: {unsound}")
    return bool(differ or unsound)

if __name__ == "__main__": sys.exit(main())
