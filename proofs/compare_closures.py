#!/usr/bin/env python3
"""Compare the closures of Vestra/Joined.lean with those of experiments/calculus/core.py.

    python3 compare_closures.py [programs] [first seed]

In Python a closure is a literal, checked where it is written, and what it captures is found from
its body. In Lean it is written out: a struct of its code and of views of what it uses, and its body
is a function of its own. So Python accepts a function when Lean accepts it and the bodies of all
its closures. Only that verdict is compared. Every program is also run in Lean.

Covered: ordinary, `@shareable` and `linear` closures without parameters, which read, change, fill and
empty what they capture, or call a function value that they capture; passed on, called twice, by
turns, and beside a borrow of what they use. Not covered: closures in structs, with parameters or
results, and closures that store views."""
import pathlib, random, subprocess, sys, tempfile
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "experiments" / "calculus"))
from core import *
from cases import L1

L, O = St("L"), Opt(St("L"))
KIND = {"w": Fun([], INT), "r": Fun([], INT, "shareable"), "once": Fun([], INT, "linear")}
SIG = {"w": 0, "r": 1, "once": 2}
FT = {"w": ".view .w (.obj false 0)", "r": ".view .r (.obj false 1)", "once": ".obj true 2"}
def touch(*a): return ("eval", ("call", "touch", list(a)))
def callv(f): return ("eval", ("callv", (f,), []))

# The callees, in both forms. `n` is lent; `f` and `g` are function values.
def ask(k, x, f): return [f".base (.borrow {x} .{k} {f} [.star])", f".callv false {SIG[k]} {x + 1} {x} []"]
def lean_fn(params, body, result=99):
    return f"⟨[{', '.join(params)}], .int, [], [], false, block [{', '.join(body + [f'.base (.int {result})'])}], {result}⟩"
def P(k): return f"⟨{FT[k]}, false, false⟩"
def N(k): return f"⟨.view .{k} .int, true, false⟩"
CALLEES = [
    (Fn("twice", [("f", "read", KIND["w"])], INT, [callv("f"), callv("f")]), lean_fn([P("w")], ask("w", 5, 0) + ask("w", 7, 0))),
    (Fn("beside", [("n", "inout", INT), ("f", "read", KIND["w"])], INT, [callv("f"), touch(("inout", ("n",))), callv("f")]),
     lean_fn([N("w"), P("w")], ask("w", 5, 1) + [".base (.use .w 0 [.star])"] + ask("w", 7, 1))),
    (Fn("look", [("n", "read", INT), ("f", "read", KIND["w"])], INT, [callv("f"), touch(("read", ("n",)))]),
     lean_fn([N("r"), P("w")], ask("w", 5, 1) + [".base (.use .r 0 [.star])"])),
    (Fn("both", [("f", "read", KIND["w"]), ("g", "read", KIND["w"])], INT, [callv("f"), callv("g"), callv("f")]),
     lean_fn([P("w"), P("w")], ask("w", 5, 0) + ask("w", 7, 1) + ask("w", 9, 0))),
    (Fn("share", [("n", "read", INT), ("f", "read", KIND["r"]), ("g", "read", KIND["r"])], INT, [callv("f"), callv("g"), touch(("read", ("n",))), callv("f")]),
     lean_fn([N("r"), P("r"), P("r")], ask("r", 5, 1) + ask("r", 7, 2) + [".base (.use .r 0 [.star])"] + ask("r", 9, 1))),
    (Fn("later", [("n", "inout", INT), ("f", "sink", KIND["once"])], INT, [touch(("inout", ("n",))), callv("f")]),
     lean_fn([N("w"), P("once")], [".base (.use .w 0 [.star])", ".callv true 2 5 1 []"])),
]
STEP = {"*": ".star", "id": ".fst"}

class Gen:
    def __init__(self, r): self.r, self.fns, self.py = r, [c[1] for c in CALLEES], []

    def function(self, name, params, kinds):
        """`kinds` gives for each parameter: "int" (lent), or that of a function value."""
        r = self.r; self.lean, body = [], []
        self.n, self.vs = 100, {}                       # name -> (Lean variable, type, path to its place, still there)
        self.bodies = []
        for i, ((x, m, t), k) in enumerate(zip(params, kinds)): self.vs[x] = [i, t, [".star"] if k == "int" else [], True]
        def let(t, py, lean):
            x = f"v{self.n}"; i = self.new(); body.append(("let", x, py)); self.lean.append(lean(i)); self.vs[x] = [i, t, [], True]
        for _ in range(r.randrange(1, 4)): let(INT, ("int",), lambda i: f".base (.int {i})")
        if r.random() < .7: let(O, ("nil", L), lambda i: f".base (.nil {i} .lin)")
        if r.random() < .5: let(L, L1, lambda i: f".base (.lin {i})")
        for _ in range(r.randrange(1, 8)):
            k = r.random(); before = (len(body), len(self.lean), len(self.fns), len(self.bodies), {x: list(v) for x, v in self.vs.items()})
            if k < .22:
                ps = self.places(INT); p = r.choice(ps) if ps else None; m = r.choice("rw")
                if p: q = self.at(p); let(View(m, INT), ("borrow", m, p), lambda i: f".base (.borrow {i} .{m} {q})")
            elif k < .45: self.simple(body, self.lean, self.at, r.random() < .9)
            else: self.call(body)
            if not self.ok(name, params, body) and r.random() < .75:
                del body[before[0]:], self.lean[before[1]:], self.fns[before[2]:], self.bodies[before[3]:]; self.vs = before[4]
        for x, (i, t, p, there) in list(self.vs.items()):
            if there and t in (O, L) and r.random() < .93:
                body.append(touch(("sink", ("move", (x,)))))
                j = i
                if t == O: j = self.new(); self.lean.append(f".base (.unwrap {j} {i})")
                self.lean.append(f".base (.consume {j})")
        if r.random() < .5:
            for x, (i, t, p, there) in self.vs.items():     # a view that something above may have ended
                if t[0] == "view" and r.random() < .5: body.append(touch(("read", (x, "*")))); self.lean.append(f".base (.use .r {i} [.star])")
        f = Fn(name, params, INT, body)
        self.fns.append(lean_fn([P(k) if k != "int" else N("w") for k in kinds], self.lean)); self.py.append(f)
        return len(self.fns) - 1, list(self.bodies)

    def new(self): self.n += 1; return self.n - 1
    def ok(self, name, params, body):
        try: Checker({f.name: f for f in [c[0] for c in CALLEES] + self.py}).check(Fn(name, params, INT, body), True); return True
        except Reject: return False
    def places(self, t):
        out = []
        for x, (_, u, _, there) in self.vs.items():
            if u == t: out.append((x,))
            if u[0] == "view" and u[2] == t: out.append((x, "*"))
        return out
    def path(self, p): return [STEP[a] for a in p[1:]]
    def at(self, p):
        i, _, pre, _ = self.vs[p[0]]; return f"{i} [{', '.join(pre + self.path(p))}]"

    def simple(self, py, lean, at, right=True):
        """Work on some place. `at` says where that is in Lean. Returns what is captured for it."""
        r = self.r; what = r.choice(["read", "read", "change", "change", "fill", "empty", "clear"])
        t = INT if what in ("read", "change") else O; ps = self.places(t)
        if not ps: return []
        p = r.choice(ps); k = "r" if what == "read" else "w"; q = at(p, k) if at != self.at else at(p)
        if what in ("read", "change"): py.append(touch(("read" if k == "r" else "inout", p))); lean.append(f".base (.use .{k} {q})")
        elif what == "fill": x = self.new(); py.append(("put", p, L1)); lean += [f".base (.lin {x})", f".base (.put {q} {x})"]
        elif what == "empty":
            x, y = self.new(), self.new(); py.append(touch(("sink", ("take", p)))); lean += [f".base (.take {x} {q})", f".base (.unwrap {y} {x})", f".base (.consume {y})"]
        else: x = self.new(); py.append(("assign", p, ("nil", L))); lean += [f".base (.nil {x} .lin)", f".base (.store {q} {x})"]

    def closure(self, kind):
        """A literal: (Python argument, Lean variable of the function value)."""
        r = self.r; py, caps, plan = [], {}, []
        for _ in range(r.randrange(1, 4)):                  # first find the places, and then where they are in Lean
            def mark(p, k): caps[p] = max(caps.get(p, "r"), k); return ("\0", p)
            fs = [x for x, v in self.vs.items() if v[1][0] == "fun" and v[1][3] != "linear" and v[3]]
            if fs and r.random() < .4:
                x = r.choice(fs); share = self.vs[x][1][3] == "shareable"; caps[(x,)] = max(caps.get((x,), "r"), "r" if share else "w")
                py.append(callv(x)); plan.append(("callv", (x,), "r" if share else "w"))
            else:
                out = []; m = len(py); self.simple(py, out, lambda p, k: (mark(p, k), f"\0{'.'.join(p)}\0")[1]); plan += [("text", s) for s in out]
        moved = [x for x, v in self.vs.items() if v[1] in (L, O) and v[3] and kind == "once" and r.random() < .5 and (x,) not in caps]
        for x in moved: py.append(touch(("sink", ("move", (x,)))))
        for q in [p for p in caps if any(p[:len(a)] == a and a != p for a in caps)]:        # overlapping captures are one
            a = next(a for a in caps if q[:len(a)] == a and a != q); caps[a] = max(caps[a], caps[q]); del caps[q]
        order = sorted(caps); g = len(self.fns); self.fns.append(None); self.bodies.append(g)
        # outside: views of the captures, the struct, the function value
        types, parts = [], []
        for p in order:
            x = self.new(); self.lean.append(f".base (.borrow {x} .{caps[p]} {self.at(p)})"); parts.append(x)
            t = type_at(self.vs[p[0]][1], p[1:])[0]
            types.append(f"(.view .{caps[p]} {self.lty(t)})")
        for x in moved: parts.append(self.vs[x][0]); types.append(self.lty(self.vs[x][1])); self.vs[x][3] = False
        x = self.new(); self.lean.append(f".base (.int {x})"); parts.append(x); types.append(".int")
        ty, last = types[-1], parts[-1]
        for t, x in zip(types[-2::-1], parts[-2::-1]): y = self.new(); self.lean.append(f".base (.pair {y} {x} {last})"); ty, last = f"(.pair {t} {ty})", y
        c, e, v = self.new(), self.new(), self.new()
        self.lean += [f".base (.code {c} {g})", f".base (.pair {e} {c} {last})"]
        env = f"(.pair (.code {g}) {ty})"; f = e
        if kind != "once": f = self.new(); self.lean.append(f".base (.borrow {f} .{kind} {e} [])")
        self.lean.append(f".hide {SIG[kind]} {v} {f}")
        # inside
        body = []; where = {}
        if kind == "once":                                  # it owns them: take them apart
            rest = 1; body.append(".base (.unpack 0 2 1)")
            for i in range(len(types) - 1): body.append(f".base (.unpack {rest} {10 + 2 * i} {11 + 2 * i})"); rest = 11 + 2 * i
            for i, p in enumerate(order): where[p] = (10 + 2 * i, [".star"])
            own = [10 + 2 * (len(order) + i) for i in range(len(moved))]
        else:
            for i, p in enumerate(order): where[p] = (0, [".star", ".snd"] + [".snd"] * i + [".fst", ".star"])
        def inside(p):
            a = next(a for a in where if p[:len(a)] == a); i, pre = where[a]; return i, pre + [STEP[s] for s in p[len(a):]]
        def fill(s):
            out = s.split("\0")
            for i in range(1, len(out), 2): j, path = inside(tuple(out[i].split("."))); out[i] = f"{j} [{', '.join(path)}]"
            return "".join(out)
        for s in plan:
            if s[0] == "text": body.append(fill(s[1]))
            else:
                i, path = inside(s[1]); x, y = self.new(), self.new()
                body += [f".base (.borrow {x} .{s[2]} {i} [{', '.join(path + ['.star'])}])", f".callv false {SIG[s[2]]} {y} {x} []"]
        for x, i in zip(moved, own if moved else []):
            if self.vs[x][1] == O: y = self.new(); body.append(f".base (.unwrap {y} {i})"); i = y
            body.append(f".base (.consume {i})")
        param = env if kind == "once" else f"(.view .{kind} {env})"
        self.fns[g] = lean_fn([f"⟨{param}, {'false' if kind == 'once' else 'true'}, false⟩"], body, self.new())
        return ("fn", KIND[kind], [], py), v
    def lty(self, t):
        if t[0] == "fun": return f"({FT[{'': 'w', 'shareable': 'r', 'linear': 'once'}[t[3]]]})"
        if t[0] == "view": return f"(.view .{t[1]} {self.lty(t[2])})"
        return {INT: ".int", L: ".lin", O: "(.opt .lin)"}[t]

    def value(self, kind):
        """An argument for a function value: a literal, or one that is passed on."""
        fs = [x for x, v in self.vs.items() if v[1] == KIND[kind] and v[3]]
        if fs and self.r.random() < .4:
            x = self.r.choice(fs); y = self.new()
            if kind == "once": self.lean.append(f".base (.move {y} {self.vs[x][0]})"); self.vs[x][3] = False; return ("sink", ("move", (x,))), y
            self.lean.append(f".base (.borrow {y} .{kind} {self.vs[x][0]} [.star])"); return ("read", (x,)), y
        return self.closure(kind)

    def call(self, body):
        r = self.r; fs = [x for x, v in self.vs.items() if v[1][0] == "fun" and v[3]]
        if fs and r.random() < .3:
            x = r.choice(fs); t = self.vs[x][1]; y = self.new(); z = self.new(); body.append(callv(x))
            if t[3] == "linear": self.lean.append(f".callv true 2 {y} {self.vs[x][0]} []"); self.vs[x][3] = False
            else: k = "r" if t[3] else "w"; self.lean += [f".base (.borrow {z} .{k} {self.vs[x][0]} [.star])", f".callv false {SIG[k]} {y} {z} []"]
            return
        i = r.randrange(len(CALLEES)); f = CALLEES[i][0]
        if self.py and r.random() < .3: f = r.choice(self.py); i = f.index
        a, tmp = [], []
        for _, m, t in f.params:
            if t == INT:
                ps = self.places(INT)
                p = r.choice(ps); k = "r" if m == "read" else "w"; y = self.new(); self.lean.append(f".base (.borrow {y} .{k} {self.at(p)})")
                a.append((m, p)); tmp.append(y)
            else: g, y = self.value({"": "w", "shareable": "r", "linear": "once"}[t[3]]); a.append(g); tmp.append(y)
        y = self.new(); self.lean.append(f".call {y} {i} {tmp}"); body.append(("eval", ("call", f.name, a)))

def program(r):
    g = Gen(r); groups = []
    for i in range(r.randrange(0, 3)):
        kinds = [r.choice(["int", "w", "w", "r", "once"]) for _ in range(r.randrange(1, 3))]
        ps = [(f"p{j}", "inout" if k == "int" else "sink" if k == "once" else "read", INT if k == "int" else KIND[k]) for j, k in enumerate(kinds)]
        index, bodies = g.function(f"f{i}", ps, kinds); g.py[-1].index = index; groups.append([index] + bodies)
    index, bodies = g.function("main", [], []); groups.append([index] + bodies)
    return g, groups

HEAD = """import Vestra
namespace Vestra.Stores.Joined
open Vestra (Mode)
def sigs_ : List Sig := [{}, { how := some .r }, { how := none }]
def all_ (l : List Fn) :=
  let P := prog l sigs_
  IO.println (" ".intercalate (l.map fun F => toString (F.ok P)) ++ " # " ++
    match run P 14 [] (l.length - 1) with | .stuck => "stuck" | .trap => "trap" | .ok _ => "ok")
"""

def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    start = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    progs = [program(random.Random(s)) for s in range(start, start + count)]
    out = []
    with tempfile.TemporaryDirectory() as tmp:
        for c in range(0, count, 200):
            f = pathlib.Path(tmp) / "Compare.lean"
            f.write_text(HEAD + "".join(f"#eval all_ [{', '.join(g.fns)}]\n" for g, _ in progs[c:c + 200]))
            p = subprocess.run(["lake", "env", "lean", str(f)], cwd=HERE, capture_output=True, text=True)
            if p.returncode: sys.exit(p.stdout[:3000] + p.stderr[:2000])
            out += [l for l in p.stdout.splitlines() if " # " in l]
    assert len(out) == count, (len(out), count)
    functions = accepted = differ = closures = whole = trap = unsound = stuck = 0
    for (g, groups), line in zip(progs, out):
        oks, ran = line.split(" # "); oks = [o == "true" for o in oks.split()]; every = True
        assert all(oks[:len(CALLEES)]), "a callee is refused"
        fns = {f.name: f for f in [c[0] for c in CALLEES] + g.py}
        for f, group in zip(g.py, groups):
            a = all(oks[i] for i in group)
            try: Checker(fns).check(f); b, why = True, ""
            except Reject as e: b, why = False, str(e)
            functions += 1; accepted += a; every &= a; closures += a and len(group) > 1
            if a != b:
                differ += 1
                if differ <= 4: print(f"lean {[oks[i] for i in group]}, python {b} ({why})\n{show([f])}" + "\n".join(g.fns[i] for i in group) + "\n")
        whole += every; trap += every and ran == "trap"; stuck += not every and ran == "stuck"
        if every and ran == "stuck": unsound += 1; print("ACCEPTED AND STUCK\n" + show(g.py))
    print(f"{count} programs, {functions} functions: {accepted} accepted ({closures} with closures), {functions - accepted} refused; the checkers differ on {differ}")
    print(f"{whole} whole programs accepted ({trap} of them trap), {unsound} of them stuck; {stuck} of the others get stuck")
    return bool(differ or unsound)

if __name__ == "__main__": sys.exit(main())
