"""python3 run.py cases | fuzz [programs] | closures [programs] | long [programs] | mutants [programs]"""
import multiprocessing
import os
import random
import sys
from cases import *
from core import *

def verdict(prog, rules):
    try: check_program(prog, rules); return None
    except Reject as x: return x

def cases():
    bad = 0
    for name, want, prog in CONFORMANCE + CLOSURES:
        w, r = verdict(prog, AS_WRITTEN), verdict(prog, REPAIRED)
        stuck = [] if r else [execute(prog, REPAIRED, strict=s) for s in (False, True)]
        ok = (r is None) == want and not any(stuck)
        bad += not ok
        print(f"{'ok  ' if ok else 'FAIL'} {name:55} written: {w.tag if w else 'accept':20} repaired: {r or 'accept'} {[s for s in stuck if s] or ''}")
    for name, prog in HOLES:
        w, r, t = (verdict(prog, x) for x in (AS_WRITTEN, REPAIRED, PATCHED))
        s = None if w else execute(prog, AS_WRITTEN)
        ok = w is None and s and r
        bad += not ok
        print(f"{'ok  ' if ok else 'FAIL'} {name:55} written: {w or 'accept, then ' + str(s)}; rule 6 tightened: {t or 'accept'}; repaired: {r}")
    for name, prog in CLOSURE_HOLES:
        w, r = verdict(prog, CLOSURES_AS_WRITTEN), verdict(prog, REPAIRED)
        s = None if w else execute(prog, CLOSURES_AS_WRITTEN)
        ok = w is None and s and r
        bad += not ok
        print(f"{'ok  ' if ok else 'FAIL'} {name:55} written: {w or 'accept, then ' + str(s)}; repaired: {r}")
    return bad

# ---- random programs ---------------------------------------------------------------------
TYPES = [INT, INT, St("S"), St("S"), W, W, R, St("P"), St("Q"), St("C"), St("L"), Opt(St("L")), St("G"), St("U"),
         View("w", R), View("w", W), View("w", St("P")), View("w", St("S")), View("r", W), View("r", R), Opt(W), View("w", Opt(W)),
         View("w", Opt(St("L"))), Cell(Opt(St("L"))), ARENA]

FUNS = [F0, F0, FL, FL, FS, FI, FH, FR, FA, Fun([("inout", W)], W), Fun([("sink", St("L"))], INT, "linear"), Fun([("inout", R)], INT),
        Fun([("inout", INT)], W), Fun([("read", F0)], INT, "linear")]
LINEAR = [Opt(St("L")), St("L"), View("w", Opt(St("L")))]
CLOSURE_WORLDS = [[F0, INT, W], [F0, FH, INT], [F0, St("K"), INT], [FH, F0, St("J")], [FL, F0] + LINEAR, [FL, St("G"), W],
                  [FR, R, F0, INT], [FA, ARENA, W, F0], [FI, W, FS], [F0, F0] + LINEAR, [St("C"), F0, R, INT]]
CLOSURE_WORLDS += [[F0] + LINEAR, [F0, Opt(St("L"))], [FH, St("J")], [FH, F0, St("J"), W], [F0, St("K"), W]]        # function values in structs: seldom built otherwise

class Gen:
    def __init__(self, rng, rules, closures=False): self.rng, self.rules, self.n, self.prog, self.nest, self.closures, self.loops, self.ret, self.exits = rng, rules, 0, [], 0, closures, 0, INT, True
    def name(self): self.n += 1; return f"v{self.n}"

    def paths(self, want=None, steps=4):
        out = []
        def go(p, t):
            if want is None or t == want: out.append(p)
            if len(p) > steps: return
            if t[0] == "view": go(p + ("*",), t[2])
            if t[0] == "st":
                for f, ft in STRUCTS[t[1]][0].items(): go(p + (f,), ft)
        for x, t in self.env: go((x,), t)
        return out

    def expr(self, t, d=0):
        r, opts = self.rng, []
        ps = self.paths(t)
        if ps: opts += [("move", p) for p in r.sample(ps, min(2, len(ps)))] + ([("copy", r.choice(ps))] if copyable(t) else [])
        if t[0] == "view":
            qs = self.paths(t[2])
            if qs: opts += [("borrow", t[1], q) for q in r.sample(qs, min(3, len(qs)))]
        if t == INT: opts += [("int",)]
        if ps and t[0] == "fun" and copyable(t, self.rules.fun_copy) and not copyable(t): opts += [("copy", r.choice(ps))]
        if t[0] in ("arena", "cell"): opts += [("new", t)]
        if t[0] == "opt":
            opts += [("nil", t[1])] + [("take", p) for p in ps[:3]]
        if d < 3:
            if t[0] == "st":
                a = [self.expr(ft, d + 1) for ft in STRUCTS[t[1]][0].values()]
                if all(a): opts += [("make", t[1], a)] * 2
            fs = [f for f in list(BUILTIN.values()) + self.prog if f.ret == t and t != INT]
            for f in r.sample(fs, min(2, len(fs))):
                a = self.args(f.params, d + 1)
                if a: opts += [("call", f.name, a)] * 2
            if r.random() < .3:
                e = self.expr(Opt(t), d + 1) if self.paths(Opt(t)) else None
                if e and e[0] != "nil": opts.append(("unwrap", e))
        return r.choice(opts) if opts else None

    def args(self, params, d=0):
        out = []
        for x, m, t in params:
            if t[0] == "fun" and self.rng.random() < .65: a = self.closure(t)
            elif m == "sink": a = self.expr(t, d); a = a and ("sink", a)
            else: ps = self.paths(t); a = ps and (m, self.rng.choice(ps))
            if m == "read" and out and self.closures and self.rng.random() < .4:      # the same place twice
                same = [b for (_, n, u), b in zip(params, out) if n == m and u == t and b[0] == "read"]
                if same: a = same[0]
            if not a: return None
            out.append(a)
        return out

    def closure(self, t):
        """Grown in place inside a throwaway call, so that each step can be checked."""
        if self.nest > 1: return None
        self.nest += 1; around = self.loops, self.ret; self.loops, self.ret = 0, t[2]
        names, body, keep, outer = [self.name() for _ in t[1]], [], list(self.env), self.sink
        a = ("fn", t, names, body)
        outer.append(("eval", ("call", "touch", [a])))
        self.env = keep + [(x, u) for x, (_, u) in zip(names, t[1])]; self.sink = body
        if t[3] == "linear" and self.rng.random() < .5:
            own = [(x, u) for x, u in keep if linear(u) and u[0] not in ("fun", "cell")]
            if own:
                body.append(("eval", ("call", "touch", [("sink", ("move", (self.rng.choice(own)[0],)))])))
                if not self.ok(): body.pop()
        for _ in range(self.rng.randrange(1, 4)): self.step(body, 1)
        slots = [p for p in self.paths(steps=2) if p[0] not in names and self.type(p)[0] == "opt"]
        if slots and self.rng.random() < .5:                        # work on a captured slot: a second run finds it changed
            p = self.rng.choice(slots); u = self.type(p)
            for how in self.rng.sample(["nil", "put", "take"], self.rng.choice([1, 2, 2])):
                e = self.expr(u[1], 1) if how == "put" else None
                if how == "put" and not e: continue
                body.append(("assign", p, ("nil", u[1])) if how == "nil" else ("put", p, e) if how == "put" else ("eval", ("call", "touch", [("sink", ("take", p))])))
                if not self.ok(): body.pop()
        for x, (_, u) in zip(names, t[1]):                          # a closure is mostly there to be called
            if u[0] == "fun" and self.rng.random() < .6:
                a_ = self.args([("", m, w) for m, w in u[1]])
                if a_ is not None:
                    body.append(("eval", ("callv", (x,), a_)))
                    if not self.ok(): body.pop()
        if t[2] != INT:
            for _ in range(6):
                e = self.expr(t[2], 2)
                if not e: continue
                body.append(("return", e))
                if self.ok(): break
                body.pop()
        good = self.ok()
        outer.pop(); self.sink, self.env = outer, keep; self.nest -= 1; self.loops, self.ret = around
        return a if good else None

    def stmt(self, d):
        r = self.rng; k = r.random()
        fs = [p for p in self.paths(steps=2) if self.type(p)[0] == "fun"]
        if fs and r.random() < .3:
            p = r.choice(fs); a = self.args([("", m, t) for m, t in self.type(p)[1]])
            if a is None: return None, None
            ret = self.type(p)[2]
            return (("eval", ("callv", p, a)), None) if ret == INT else (("let", self.name(), ("callv", p, a)), ret)
        if self.prog and r.random() < self.calls:
            f = r.choice(self.prog); a = self.args(f.params)
            return a and ("eval", ("call", f.name, a)), None
        if k < .42:
            t = r.choice(self.types); e = self.expr(t); return e and ("let", self.name(), e), t
        if k < .66:
            ps = self.paths(steps=3); a = []
            views = [p for p in ps if len(p) == 1 or r.random() < .3]
            for _ in range(r.choice([1, 1, 2, 2, 3])):
                if views:
                    p = r.choice(views); m = r.choice(["read", "inout", "inout", "sink"])
                    a.append((m, p if m != "sink" else ("move", p)))
                    if self.closures and m == "read" and r.random() < .3: a.append(a[-1])      # the same place twice
            return a and ("eval", ("call", "touch", a)), None
        if k < .80:
            ps = self.paths()
            if not ps: return None, None
            p = r.choice(ps); t = self.type(p)
            if r.random() < .3:                                     # one part of a value put behind another
                deep = [q for q in ps if "*" in q and nonescaping(self.type(q))]
                if deep: p = r.choice(deep); t = self.type(p)
                same = [q for q in self.paths(t) if q[0] == p[0] and q != p]
                if same and copyable(t): return ("assign", p, ("copy", r.choice(same))), None
            e = self.expr(t); return e and ("assign", p, e), None
        if k < .84:
            ps = [p for p in self.paths() if self.type(p)[0] == "opt"]
            if not ps: return None, None
            p = r.choice(ps); e = self.expr(self.type(p)[1]); return e and ("put", p, e), None
        if k < .88:
            ps = [p for p in self.paths() if self.type(p)[0] == "st"]
            if not ps: return None, None
            p = r.choice(ps); fs = STRUCTS[self.type(p)[1]][0]
            xs = [self.name() for _ in fs]
            return ("destructure", xs, p), list(fs.values())
        if d < 2:
            ps = [p for p in self.paths() if self.type(p)[0] == "opt"]
            if k < .97:
                c = ("isnil", r.choice(ps)) if ps and r.random() < .4 else None
                a = self.block(d + 1, 4)
                if r.random() >= .6: return ("if", c, a, []), None
                return ("if", c, a, self.block(d + 1, 3, not leaves(a))), None
            self.loops += 1; a = self.block(d + 1, 5); self.loops -= 1
            return ("while", a), None
        return None, None
    def type(self, p): return type_at(dict(self.env)[p[0]], p[1:])[0]

    def ok(self, partial=True):
        try: Checker({f.name: f for f in self.prog}, self.rules).check(self.fn, partial); return True
        except Reject: return False

    def block(self, d, n, leave=True):
        """Generated with its own environment; checked only when placed in the function."""
        keep, body = list(self.env), []
        outer = self.sink; self.sink = body
        outer.append(("if", None, body, []))                       # a place to check it in
        for _ in range(self.rng.randrange(1, n + 1)): self.step(body, d)
        self.finish(body, keep)
        if leave and self.exits and self.rng.random() < .35: self.leave(body)
        outer.pop(); self.sink = outer; self.env = keep
        return body

    def leave(self, body):
        """End a branch or a round early."""
        n = len(body); how = self.rng.choice(["return"] + ["break", "break", "continue"] * (self.loops > 0))
        if how == "return":
            for x, t in self.env:                                   # what is linear may not be left behind
                if linear(t) and self.rng.random() < .9: self.consume(body, x, t)
        for _ in range(4 if how == "return" else 1):
            e = self.expr(self.ret) if how == "return" else None
            if how == "return" and not e: continue
            body.append((how, e) if e else (how,))
            if self.ok(): return
            body.pop()
        del body[n:]

    def step(self, body, d):
        for _ in range(4):
            keep, n = list(self.env), len(body)
            s, t = self.stmt(d)
            if not s: continue
            body.append(s)
            if s[0] == "let": self.env.append((s[1], t))
            if s[0] == "destructure": self.env += list(zip(s[1], t))
            if self.ok(): return
            del body[n:]; self.env = keep

    def probe(self, n):
        """Use what is still usable, one value at a time: this is where a bad alias shows."""
        for _ in range(n):
            ps = [(x,) for x, t in self.env if nonescaping(t)]
            if not ps: return
            ns = [(x,) for x, t in self.env if t == INT]
            if ns and self.rng.random() < .3:                       # change what one of them may view
                self.fn.body.append(("assign", self.rng.choice(ns), ("int",)))
                if not self.ok(): self.fn.body.pop()
            a = [(self.rng.choice(["read", "inout", "inout"]), self.rng.choice(ps))]
            if self.closures and self.rng.random() < .4: a = [("read", a[0][1])] * 2       # two borrows of one place
            self.fn.body.append(("eval", ("call", "touch", a)))
            if not self.ok(): self.fn.body.pop()

    def finish(self, body, keep):
        for x, t in self.env[len(keep):]:
            if linear(t): self.consume(body, x, t)

    def consume(self, body, x, t):
        n = len(body); e = ("call", "touch", [("sink", ("move", (x,)))])
        if t[0] == "cell": e = ("call", "uncell", [("sink", ("move", (x,)))]); y = self.name(); body += [("let", y, e), ("eval", ("call", "touch", [("sink", ("move", (y,)))]))]
        else: body.append(("eval", e))
        if not self.ok(): del body[n:]

    def function(self, name, params, ret, size, bounded=None, disjoint=False):
        self.env = [(x, t) for x, _, t in params]
        self.loops, self.ret = 0, ret
        self.fn = Fn(name, params, ret, [], bounded, disjoint); self.sink = self.fn.body
        if bad_attribute(self.fn): return None
        for _ in range(size): self.step(self.fn.body, 0)
        self.probe(4)
        if ret != INT:
            for _ in range(12):
                e = self.expr(ret)
                if e:
                    self.fn.body.append(("return", e))
                    if self.ok(False): return self.fn
                    self.fn.body.pop()
            return None
        borrowed = [(x, t) for x, m, t in params if m != "sink"]
        self.env = borrowed + [e for e in self.env if e not in borrowed]
        self.finish(self.fn.body, borrowed)
        return self.fn if self.ok(False) else None

    def program(self):
        """Each program draws on a few types only, so that its parts have something to do with each other."""
        r = self.rng
        self.types = r.choice(CLOSURE_WORLDS) + [INT] if self.closures else r.choice([r.sample(TYPES, r.choice([1, 2, 3, 6])) + [INT, W], [ARENA, W], [R, W, INT], [St("C"), INT, R], [St("G"), ARENA, W], [View("w", St("S")), St("S"), St("P"), St("P")], [Opt(St("L")), View("w", Opt(St("L"))), St("L"), W], [Opt(W), View("w", Opt(W)), W, INT], [R, View("w", R), INT], [St("X"), R, View("w", R), INT], [St("X"), St("X"), R, INT],
                               [W, St("P"), INT], [Cell(Opt(St("L"))), View("w", Opt(St("L"))), St("L")]])
        self.calls = r.choice([.3, .5, .7] if self.closures else [.1, .3, .5])
        funs = [t for t in self.types if t[0] == "fun"] + r.sample(FUNS, 1)
        holders = [t for t in self.types if t[0] == "st" and any(f[0] == "fun" for f in STRUCTS[t[1]][0].values())]
        for i in range(r.choice([2, 3, 4] if holders and self.closures else [1, 2, 2, 3] if self.closures else [0, 1, 1, 2, 3])):
            ps = [(f"{'abc'[j]}{i}", r.choice(["read", "inout", "sink"]), r.choice(self.types)) for j in range(r.choice([1, 2, 2, 3]))]
            if self.closures:
                if r.random() < .4 and len(ps) > 1:                     # two of one type: they may turn out to be one
                    ps[1] = (ps[1][0], ps[0][1], ps[0][2]); ps.append((f"d{i}", "read", INT))
                elif holders and r.random() < .5:                       # something to build a holder from
                    ps.append((f"d{i}", "sink", r.choice([f for h in holders for f in STRUCTS[h[1]][0].values()])))
                if ps[-1][0][0] != "d": j = r.randrange(len(ps)); ps[j] = (ps[j][0], "read", r.choice(funs))
                elif ps[-1][2] == INT: ps[-1] = (ps[-1][0], "read", r.choice(funs))
                ps = [(x, m if t[0] != "fun" else "sink" if t[3] == "linear" or x[0] == "d" and holders or r.random() < .3 else "read", t) for x, m, t in ps]
            ret = r.choice([INT, INT, INT, INT, W, W, R, St("P"), St("Q"), St("C"), Opt(W), View("w", R)])
            b = None
            if nonescaping(ret) and r.random() < .4: b = [(r.choice(["by", "through"]), r.choice(ps)[0])]
            f = self.function(f"f{i}", ps, ret, r.choice([1, 3, 5]), b, ret != INT and r.random() < .15)
            if f: self.prog.append(f)
        m = self.function("main", [], INT, r.choice([3, 6, 10, 16]))
        return self.prog + [m] if m else None

def leaves(b): return bool(b) and b[-1][0] in ("return", "break", "continue")
def size(b): return sum(1 + (size(s[2]) + size(s[3]) if s[0] == "if" else size(s[1]) if s[0] == "while" else 0) for s in b)

def literals(s, at=()):
    if isinstance(s, (tuple, list)):
        if s and s[0] == "fn": yield at, s; return
        for i, x in enumerate(s): yield from literals(x, at + (i,))
def swap(s, at, a):
    if not at: return a
    return type(s)(swap(x, at[1:], a) if i == at[0] else x for i, x in enumerate(s))

def shrink(prog, rules, strict):
    """Delete statements while the program is still accepted and still goes wrong."""
    def wrong(q):
        try: check_program(q, rules); return execute(q, rules, range(12), strict)
        except (Reject, KeyError): return None
    def smaller(b):
        for i, s in enumerate(b):
            yield b[:i] + b[i + 1:]
            if s[0] == "if":
                for x in smaller(s[2]): yield b[:i] + [("if", s[1], x, s[3])] + b[i + 1:]
                for x in smaller(s[3]): yield b[:i] + [("if", s[1], s[2], x)] + b[i + 1:]
                yield b[:i] + s[2] + b[i + 1:]
                yield b[:i] + s[3] + b[i + 1:]
            for q, a in literals(s):
                for x in smaller(a[3]): yield b[:i] + [swap(s, q, ("fn", a[1], a[2], x))] + b[i + 1:]
            if s[0] == "while":
                for x in smaller(s[1]): yield b[:i] + [("while", x)] + b[i + 1:]
                yield b[:i] + s[1] + b[i + 1:]
    again = True
    while again:
        again = False
        for i, f in enumerate(prog):
            for q in ([prog[:i] + prog[i + 1:]] if i < len(prog) - 1 else []) + [prog[:i] + [Fn(f.name, f.params, f.ret, b, f.bounded, f.disjoint)] + prog[i + 1:] for b in smaller(f.body)]:
                if wrong(q): prog = q; again = True; break
            if again: break
    return prog, wrong(prog)

def one(job):
    seed, rules, strict, closures = job
    prog = Gen(random.Random(seed), rules, closures).program()
    if not prog: return seed, 0, None
    return seed, sum(size(f.body) for f in prog), execute(prog, rules, range(4), strict) and prog

def fuzz(rules, count, strict, start=0, stop=1, closures=False):
    found, accepted, stmts = [], 0, 0
    with multiprocessing.Pool(int(os.environ.get("JOBS", 0)) or None) as pool:
        for seed, n, prog in pool.imap(one, ((s, rules, strict, closures) for s in range(start, start + count)), 20):
            accepted += n > 0; stmts += n
            if prog:
                found.append((seed, prog))
                if len(found) >= stop: break
        pool.terminate()
    return [(seed,) + shrink(prog, rules, strict) for seed, prog in found], accepted, stmts

MUTANTS = {"use of a disturbed view is allowed": "poison", "any view may be stored where the caller sees it": "store",
           "a place may hold a view of itself": "self",
           "linear values may be dropped": "linear", "any view may be returned": "return",
           "what is known at a break is forgotten": "break", "what is known at a continue is forgotten": "continue"}

CLOSURE_MUTANTS = {"using a function value is only a read": "exclusive", "a view may be stored in a capture": "capture",
                   "a closure may return a view of a capture": "returned"}

if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else "cases"
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    start = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    if what == "cases": sys.exit(1 if cases() else 0)
    if what == "fuzz":
        fail = 0
        for name, rules, strict in (("as written", AS_WRITTEN, False), ("rule 6 tightened", PATCHED, False), ("repaired", REPAIRED, True)):
            found, n, m = fuzz(rules, count, strict, start, 6)
            print(f"== {name}: {n} accepted programs, {m} statements, {len(found)} went wrong")
            for seed, prog, why in found: print(f"-- seed {seed}: {why[0]}\n{show(prog)}")
            fail |= bool(found) and rules is REPAIRED
        sys.exit(fail)
    if what == "closures":
        fail = 0
        gaps = [("as written", CLOSURES_AS_WRITTEN)] + [(f"only {f}", Rules(**{f: True})) for f in ("fun_copy", "fun_through_read", "nil_in_capture")]
        for name, rules in gaps + [("repaired", REPAIRED)]:
            found, n, m = fuzz(rules, count, True, start, 2, True)
            print(f"== closures, {name}: {n} accepted programs, {m} statements, {len(found)} went wrong")
            for seed, prog, why in found: print(f"-- seed {seed}: {why[0]}\n{show(prog)}")
            fail |= bool(found) and rules is REPAIRED
        sys.exit(fail)
    if what == "long":                                        # the repaired rules, many programs
        found, n, m = fuzz(REPAIRED, count, True, start, 3)
        print(f"repaired: {n} accepted programs, {m} statements, {len(found)} went wrong")
        for seed, prog, why in found: print(f"-- seed {seed}: {why[0]}\n{show(prog)}")
        sys.exit(bool(found))
    if what == "mutants":
        for name, off in CLOSURE_MUTANTS.items():
            found, n, m = fuzz(Rules(off={off}), count, True, start, 1, True)
            print(f"{'found' if found else 'MISSED'} after {n:5} programs: {name}")
        for name, off in MUTANTS.items():
            found, n, m = fuzz(Rules(off={off}), count, True, start)
            print(f"{'found' if found else 'MISSED'} after {n:5} programs: {name}")
