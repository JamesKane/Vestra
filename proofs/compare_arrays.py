#!/usr/bin/env python3
"""Compare Vestra/Arrays.lean with experiments/calculus/core.py on random programs with arrays.

    python3 compare_arrays.py [programs] [first seed]

The two work out a run-time index differently: core.py by which paths overlap, Lean by a branch for each element.
Lean has a span of n elements as n views, so a program is written out once for each way that its spans may be parted.
Both must refuse a program at the same statement, or both accept it: Lean accepts if it does for each way, and refuses where the first does.
An accepted program is also run by the Lean machine, some times with other choices, and must not get stuck."""
import pathlib, random, re, subprocess, sys, tempfile
HERE = pathlib.Path(__file__).resolve().parent
from compare_stores import *
from compare_stores import lty as lty_

def lty(t):
    if t[0] == "arr": return f"(arr 3 {lty(t[1])})"
    if t[0] == "view": return f"(.view .{t[1]} {lty(t[2])})"
    if t[0] == "opt": return f"(.opt {lty(t[1])})"
    return "(.pair " + " ".join(map(lty, pair(t))) + ")" if pair(t) else lty_(t)
STEP.update(l=".fst", r=".snd")
array_builtins()
KIND = {t: n for n, t in ELEMENTS.items()}
def is_span(t): return t[0] == "view" and t[2][0] == "seg"
def spans(t): return t[0] in ("seg", "chunks") or any(spans(u) for u in (pair(t) or ([t[2]] if t[0] == "view" else [t[1]] if t[0] in ("opt", "arr") else [])))

class Way:
    """One way to part the spans: how long each is, in this version of the program."""
    def __init__(self, picks): self.picks, self.asked, self.len, self.name = list(picks), [], {}, {}
    def pick(self, n):
        self.asked.append(n); k = len(self.asked) - 1
        return self.picks[k] if k < len(self.picks) else 0
    def long(self, p):
        n = self.len.get(p[0])
        return n["lr".index(next(s for s in p[1:] if s in ("l", "r")))] if type(n) is tuple and any(s in ("l", "r") for s in p[1:]) else n
def ways(lean):
    """The program in each version, as lists of statements."""
    todo, out = [()], []
    while todo:
        w = Way(todo.pop()); out.append([q(w) for q in lean]); k = len(w.picks)
        todo += [tuple(w.picks) + (0,) * (i - k) + (v,) for i in range(k, len(w.asked)) for v in range(1, w.asked[i])]
    return out
def ip(p, w):
    out, n = [], w.long(p)
    for a, b in zip(p[1:], p[2:] + ("",)):
        if a == "*" and b[:1] == "@": continue
        out.append(f".inr (.any 3)" if a == "#?" else f".inr (.some_ {n})" if a == "@?" else f".inr (.const 3 {a[1]})" if a[0] == "#" else f".inr (.at_ {n} {a[1]})" if a[0] == "@" else ".inl " + STEP[a])
    return "[" + ", ".join(out) + "]"
def size(t): return 1 + sum(map(size, pair(t) or ([t[2]] if t[0] == "view" else [t[1]] if t[0] in ("opt", "arr", "seg", "chunks") else [])))

def program(r):
    vs, lean, py, extra = [], [], [], [500]
    def new(t): vs.append(t); return len(vs) - 1
    def tmp(): extra[0] += 1; return extra[0]
    def paths(ok):
        out = []
        def go(p, t):
            if t[0] != "seg" and ok(t): out.append((p, t))
            if len(p) > 5: return
            if is_span(t):
                for i in ("@0", "@1", "@2", "@?", "@?"): go(p + ("*", i), t[2][1])
            elif t[0] == "view": go(p + ("*",), t[2])
            elif t[0] == "arr":
                for i in ("#0", "#1", "#2", "#?", "#?"): go(p + (i,), t[1])
            elif pair(t):
                for f, u in STRUCTS[t[1]][0].items(): go(p + (f,), u)
        for i, t in enumerate(vs): go((f"v{i}",), t)
        return out
    def pick(ok=lambda t: True):
        c = paths(ok); d = [x for x in c if any(s[0] in "#@" for s in x[0][1:])]; d = [x for x in d if any(s[0] == "@" for s in x[0][1:])] or d
        return r.choice(d if d and r.random() < .7 else c) if c else (None, None)
    def var(ok=lambda t: True): c = [i for i, t in enumerate(vs) if ok(t)]; return r.choice(c[-6:]) if c else None
    def base(q): return f".base ({q})"
    def add(q): lean.append(q if callable(q) else lambda w: q)
    def let(x, e, *q, like=None):
        def go(w):
            if like and like[0] in w.len: w.len[f"v{x}"] = w.long(like)
            q_ = [a(w) if callable(a) else a for a in q]; return q_[0] if len(q_) == 1 else f"block [{', '.join(q_)}]"
        lean.append(go); py.append(("let", f"v{x}", e))
    def way(k, p, f): return lambda w: f"{'reads' if k == 'r' else 'writes'} {p[0][1:]} {ip(p, w)} (fun p => {f} )"
    def both(a, f): return lambda w: f"block [{a}, {f(w)}]"
    def seq(xs): return lambda w: f"(block [{', '.join(x(w) for x in xs)}])"
    def block_(): extra[0] += 100; return extra[0] - 99
    flat = lambda t: not spans(t)
    def small(branch=False):
        """A statement that makes no variable: (Lean, Python). In a branch it does not assign a whole variable: if that was
        moved out before, one way alone would have it, which Lean wants dropped by hand."""
        op = r.choice(["use", "nil", "nil", "put"])
        if op == "use":
            p, t = pick(lambda t: t == INT); k = r.choice("rw")
            if p: return way(k, p, f".use .{k} {p[0][1:]} p"), ("eval", ("call", "touch", [("read" if k == "r" else "inout", p)]))
        p, t = pick(lambda t: t[0] == "opt" and (op == "nil" or t[1] in (L, INT))); z = tmp()
        if not p or branch and len(p) == 1: return None
        if op == "nil": return both(base(f'.nil {z} {lty(t[1])}'), way('w', p, f'.store {p[0][1:]} p {z}')), ("assign", p, ("nil", t[1]))
        return both(base(('.lin ' if t[1] == L else '.int ') + str(z)), way('w', p, f'.put {p[0][1:]} p {z}')), ("put", p, L1 if t[1] == L else ("int",))
    def unpack(y, a, b):
        def go(w):
            if f"v{y}" in w.len: w.len[f"v{a}"], w.len[f"v{b}"] = w.len[f"v{y}"]
            return base(f".unpack {y} {a} {b}")
        return go
    parted = 0
    for n in range(r.randrange(4, 15)):
        op = r.choice(["int", "lin", "array", "array", "nils"] + ["borrow", "store", "small"] * 4 + ["if"] * 3 + ["span"] * 5 + ["split"] * 4 + ["chunks"] + ["next"] * 2 + ["pair", "take", "copy"] * 2 + ["move", "unpack", "unwrap", "consume"])
        if n < 2: op = r.choice(["int", "nils", "nils", "ints"])
        if op == "int": let(new(INT), ("int",), base(f".int {len(vs) - 1}"))
        elif op == "lin": let(new(L), L1, base(f".lin {len(vs) - 1}"))
        elif op in ("nils", "ints"):
            t = L if r.random() < .6 else r.choice([INT, R1, W1]); a, b, c, d = (tmp() for _ in range(4)); u = INT if op == "ints" else Opt(t); x = new(Arr(u))
            one = (lambda z: base(f".int {z}")) if op == "ints" else (lambda z: base(f".nil {z} {lty(t)}"))
            let(x, ("array", [("int",) if op == "ints" else ("nil", t)] * 3), one(a), one(b), one(c), base(f".pair {d} {b} {c}"), base(f".pair {x} {a} {d}"))
        elif op == "array":
            y = var(lambda t: size(t) < 5 and flat(t)); same = [i for i, t in enumerate(vs) if y is not None and t == vs[y]]
            if y is None or len(same) < 3: continue
            a, b, c = r.sample(same, 3); d = tmp(); x = new(Arr(vs[y]))
            let(x, ("array", [("move", (f"v{i}",)) for i in (a, b, c)]), base(f".pair {d} {b} {c}"), base(f".pair {x} {a} {d}"))
        elif op == "borrow":
            p, t = pick(lambda t: size(t) < 6 and t[0] != "chunks" and (flat(t) or is_span(t))); k = r.choice("rww")
            if p: x = new(View(k, t)); let(x, ("borrow", k, p), way(k, p, f".borrow {x} .{k} {p[0][1:]} p"), like=p)
        elif op == "copy":
            p, t = pick(lambda t: copyable(t) or flat(t) and r.random() < .05)
            if p: x = new(t); let(x, ("copy", p), way("r", p, f".copy {x} {p[0][1:]} p"), like=p)
        elif op == "move":
            y = var(lambda t: t[0] != "chunks")
            if y is not None: x = new(vs[y]); let(x, ("move", (f"v{y}",)), base(f".move {x} {y}"), like=(f"v{y}",))
        elif op == "span":
            p, t = pick(lambda t: t[0] == "arr" or is_span(t)); k = r.choice("rwww"); u = block_()
            if not p: continue
            x = new(Slice(k, t[1] if t[0] == "arr" else t[2][1])); y = p[0][1:]
            def go(w, x=x, p=p, k=k, u=u, y=y, a=t[0] == "arr"):
                n = w.len[f"v{x}"] = 3 if a else w.long(p)
                return f"at_place .{k} {y} {ip(p, w)} (fun p => {'spanOf' if a else 'respan'} {x} {u} .{k} {y} {n} p)"
            let(x, ("span", k, p if t[0] == "arr" else p + ("*",)), go)
        elif op in ("split", "chunks"):
            p, t = pick(lambda t: is_span(t) and t[1] == "w" and t[2][1] in KIND or r.random() < .3 and t[0] == "arr" and t[1] in KIND); u = block_()
            if not p or parted > 1 and op == "split": continue
            a = t[0] == "arr"; e = t[1] if a else t[2][1]; x = new(Two(e) if op == "split" else Chunks(e)); y = p[0][1:]; parted += op == "split"
            def go(w, x=x, p=p, u=u, y=y, a=a, split=op == "split"):
                n = 3 if a else w.long(p); f = f"at_place .w {y} {ip(p, w)} (fun p => "
                if not split: w.len[f"v{x}"] = n; w.name[x] = x; return f + f"{'spanOf' if a else 'respan'} {x} {u} .w {y} {n} p)"
                i = w.pick(n + 1); w.len[f"v{x}"] = (i, n - i)
                if not a: return f + f"split {x} {u} {y} {n} {i} p)"
                return f"block [{f}spanOf {u} {u + 5} .w {y} 3 p), part {u + 1} {u + 2} {u + 30} {u} 3 {i}, {base(f'.pair {x} {u + 1} {u + 2}')}]"
            let(x, ("call", op + "_" + KIND[e], [("itemp", ("span", "w", p)) if a else ("inout", p)]), go)
        elif op == "next":
            c = var(lambda t: t[0] == "chunks"); u = block_()
            if c is None or parted > 1: continue
            parted += 1; x = new(Slice("w", vs[c][1]))
            def go(w, x=x, c=c, u=u):
                n = w.len[f"v{c}"]; i = min(n, 1 + w.pick(2)); y = w.name[c]
                w.len[f"v{x}"], w.len[f"v{c}"] = i, n - i
                if not n: return ".panic"
                w.name[c] = u; return f"part {x} {u} {u + 1} {y} {n} {i}"
            let(x, ("unwrap", ("call", "next_" + KIND[vs[c][1]], [("inout", (f"v{c}",))])), go)
        elif op == "pair":
            y, z = var(lambda t: size(t) < 5 and flat(t)), var(lambda t: size(t) < 5 and flat(t))
            if y is None or z is None: continue
            t = Pair(vs[y], vs[z]); x = new(t); let(x, ("make", t[1], [("move", (f"v{y}",)), ("move", (f"v{z}",))]), base(f".pair {x} {y} {z}"))
        elif op == "unpack":
            y = var(pair)
            if y is None: continue
            a, b = map(new, pair(vs[y])); add(unpack(y, a, b)); py.append(("destructure", [f"v{a}", f"v{b}"], (f"v{y}",)))
        elif op == "take":
            p, t = pick(lambda t: t[0] == "opt")
            if p: x = new(t); let(x, ("take", p), way("w", p, f".take {x} {p[0][1:]} p"))
        elif op == "unwrap":
            y = var(lambda t: t[0] == "opt")
            if y is not None: x = new(vs[y][1]); let(x, ("unwrap", ("move", (f"v{y}",))), base(f".unwrap {x} {y}"))
        elif op == "store":
            put = r.random() < .3; z = var(lambda t: flat(t) and (not put or paths(lambda u: u == Opt(t))))
            if z is None: continue
            p, t = pick(lambda t: t == (Opt(vs[z]) if put else vs[z]))
            if not p or p == (f"v{z}",): continue
            lean.append(way("w", p, f".{'put' if put else 'store'} {p[0][1:]} p {z}")); py.append(("put" if put else "assign", p, ("move", (f"v{z}",))))
        elif op == "small":
            s = small()
            if s: lean.append(s[0]); py.append(s[1])
        elif op == "if":
            a, b = ([s for s in (small(True) for _ in range(r.randrange(0, 3))) if s] for _ in "ab"); p, t = pick(lambda t: t[0] == "opt")
            la, lb = (seq([s[0] for s in x]) for x in (a, b)); pa, pb = ([s[1] for s in x] for x in (a, b))
            if p and r.random() < .8:
                if len(p) > 1 and r.random() < .5: z = tmp(); pa.insert(0, ("assign", p, ("nil", t[1]))); la = (lambda n, f, g: lambda w: f"(block [{n}, {f(w)}, {g(w)}])")(base(f'.nil {z} {lty(t[1])}'), way('w', p, f'.store {p[0][1:]} p {z}'), la)
                lean.append(lambda w, p=p, la=la, lb=lb: f"ifNilAt {p[0][1:]} {ip(p, w)} {la(w)} {lb(w)}"); py.append(("if", ("isnil", p), pa, pb))
            else: lean.append(lambda w, la=la, lb=lb: f".ite {la(w)} {lb(w)}"); py.append(("if", None, pa, pb))
        elif op == "consume":
            y = var(lambda t: t == L)
            if y is not None: add(base(f".consume {y}")); py.append(("eval", ("call", "touch", [("sink", ("move", (f"v{y}",)))])))
    if r.random() < .8:                                       # use up what is linear, as far as may be
        for i, t in list(enumerate(vs)):
            if t == L and refused_at(py + [("eval", ("call", "touch", [("sink", ("move", (f"v{i}",)))]))], True)[0] == 0: add(base(f".consume {i}")); py.append(("eval", ("call", "touch", [("sink", ("move", (f"v{i}",)))])))
    return ways(lean), py

RULES = Rules()
FNS = []                                                      # other functions, for core.py
def refused_at(py, partial=False):
    """The statement that is refused, from 1; one more for the end of the function; 0 if none."""
    for i in range(len(py) if partial else 1, len(py) + 1):
        try: Checker({f.name: f for f in FNS}, RULES).check(Fn("main", [], INT, py[:i]), True)
        except Reject as e: return i, str(e)
    if partial: return 0, ""
    try: Checker({f.name: f for f in FNS}, RULES).check(Fn("main", [], INT, py)); return 0, ""
    except Reject as e: return len(py) + 1, str(e)

def outside(q):
    """The statement has an index that is out of range in this version, so that some of it is not reached, or uses a span of no elements:
    in Lean that is a struct of no views, and nothing in it can have ended."""
    return re.search(r"\b(split|part)( \d+){3,4} 0 0\b|\brespan \d+ \d+ \.\w \d+ 0\b", q) is not None or ".some_ 0" in q or any(int(k) >= int(n) for n, k in re.findall(r"\.at_ (\d+) (\d+)", q)) or ".panic" in q

HEAD = """import Vestra
namespace Vestra.Stores.Joined.Arrays
open Vestra (Mode)
/-- Where it is refused, and where it always stops before that. -/
def at_ (ns : List Nat) (c : Env) (i : Nat) : List Stmt → Nat × Nat
  | [] => (i, 0)
  | q :: p => match check (prog []) ns c q with | some (some d :: _) => at_ ns d (i + 1) p | some _ => (0, i) | none => (i, 0)
def one (picks : List (List Bool)) (p : List Stmt) : String :=
  let F := { main [] with body := block (p ++ [.base (.int 999)]), result := 999 }
  let r := picks.map fun x => gets_stuck [F] x
  let a := if accepted [F] then (0, 0) else at_ F.names .empty 1 p
  s!"{a.1},{a.2},{r.any id}"
def all_ (ps : List (List Stmt)) (picks : List (List Bool)) := IO.println ("# " ++ " ".intercalate (ps.map (one picks)))
"""

def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    start = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    progs = [program(random.Random(s)) for s in range(start, start + count)]
    out = []
    with tempfile.TemporaryDirectory() as tmp:
        for c in range(0, count, 200):
            f = pathlib.Path(tmp) / "Compare.lean"; r = random.Random(c)
            f.write_text(HEAD + "".join(f"#eval all_ [{', '.join('[' + ', '.join(v) + ']' for v in l)}] {str([[r.random() < .5 for _ in range(30)] for _ in range(max(2, 8 // len(l)))]).lower()}\n" for l, _ in progs[c:c + 200]))
            p = subprocess.run(["lake", "env", "lean", str(f)], cwd=HERE, capture_output=True, text=True)
            if p.returncode: sys.exit(p.stdout[:3000] + p.stderr[:2000])
            out += [l.split("# ")[1].split() for l in p.stdout.splitlines() if l.startswith("# ")]
    assert len(out) == count, (len(out), count)
    differ = accepted = stuck = unsound = dyn = span_ = many = never = 0
    for (lean, py), got in zip(progs, out):
        b, why = refused_at(py); got = [(int(a), int(d), ran == "true") for a, d, ran in (g.split(",") for g in got)]
        a = min((g[0] for g in got if g[0]), default=0); bad = any(g[2] and not g[0] for g in got)
        if b and (not a or a > b) and all(   # refused later or never: this access is not reached
                0 < g[1] <= b or b <= len(py) and outside(l[b - 1]) for g, l in zip(got, lean)): never += 1; continue
        accepted += a == 0; stuck += a != 0 and any(g[2] for g in got); unsound += bad; text = str(lean)
        dyn += a == 0 and ".any 3" in text; span_ += a == 0 and "spanOf" in text; many += a == 0 and len(lean) > 1
        if a != b or bad:
            differ += a != b
            if differ + unsound <= 4: print(f"lean {got}, python {b} ({why}) of {len(py)}: {lean[0]}\n{show([Fn('main', [], INT, py)])}")
    print(f"{count} programs: {accepted} accepted ({dyn} with a run-time index, {span_} with spans, {many} that part them), {count - accepted - never} refused ({stuck} of them get stuck), {never} always stop there or reach no such place; the checkers differ on {differ}; accepted and stuck: {unsound}")
    return bool(differ or unsound)

if __name__ == "__main__": sys.exit(main())
