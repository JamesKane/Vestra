"""python3 run.py cases | fuzz [programs] | closures [programs] | errors [programs] | temps [programs] | arrays [programs] | sources [programs] | long [programs] | mutants [programs]"""
import multiprocessing
import os
import random
import signal
import sys
from cases import *
from core import *

def verdict(prog, rules):
    try: check_program(prog, rules); return None
    except Reject as x: return x

def cases():
    bad = 0
    for name, want, prog in CONFORMANCE + CLOSURES + ERRORS + ARRAYS:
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

V, M, L = St("V"), St("M"), St("L")
ERRORS_OF = [[INT], [L], [V], [M], [INT, L], [V, L], [V, INT], [M, INT]]
ERROR_WORLDS = [[INT, L], [L, Opt(L), View("w", Opt(L))], [R, V, INT], [W, M, INT], [ARENA, W, M], [V, R, View("w", R)], [W, L, Opt(L)], [St("C"), V, R], [St("P"), W, M], [St("X"), R, V]]
FALLIBLE = [Fun([], Res(INT, INT)), Fun([], Res(INT, L)), Fun([], Res(INT, L), "linear"), Fun([("read", R)], Res(INT, V)), Fun([("inout", INT)], Res(INT, M))]

TEMP_WORLDS = [[W, View("r", W)], [W, View("r", W), View("w", W), Opt(W)], [FS, View("r", FS)], [F0, St("K")], [F0, View("r", F0), St("K")], [St("S"), R, W],
               [St("P"), View("r", St("P")), W], [R, View("w", R), View("r", R)], [St("C"), R], [St("X"), R], [ARENA, W, View("r", W)]]

MO, VO = Slice("w", Opt(L)), View("w", Opt(L))
ARRAY_WORLDS = [[Arr(INT), Slice("w", INT), W], [Arr(INT), Slice("w", INT), Slice("r", INT), R], [Slice("w", INT), Two(INT), Arr(INT)], [Slice("w", INT), Chunks(INT), Arr(INT)],
                [Arr(Opt(L)), Opt(L), L], [Arr(Opt(L)), Opt(L), L, MO, VO], [MO, Two(Opt(L)), Arr(Opt(L)), L], [MO, Chunks(Opt(L)), Arr(Opt(L)), L], [Arr(L), L],
                [Arr(R), R, Slice("w", R)], [Arr(R), Slice("w", R), Two(R), R], [Arr(R), Slice("w", R), View("w", R), R], [Arr(View("w", R)), R, View("w", R)], [Arr(W), W, Slice("w", W)],
                [Arr(W), Slice("w", W), Chunks(W), W], [Arr(Arr(INT)), Slice("w", Arr(INT)), Slice("w", INT), W], [Arr(St("S")), Slice("w", St("S")), W], [Arr(INT), Slice("w", INT), F0], [Arr(Opt(L)), F0, L, Opt(L)]]

class Gen:
    temps = arrays = False
    def __init__(self, rng, rules, closures=False, errors=False): self.errors, self.throws, self.doing = errors, (), 0; self.rng, self.rules, self.n, self.prog, self.nest, self.closures, self.loops, self.ret, self.exits = rng, rules, 0, [], 0, closures, 0, INT, True
    def name(self): self.n += 1; return f"v{self.n}"

    def paths(self, want=None, steps=4):
        out = []
        def go(p, t):
            if t == want or want is None and t[0] != "seg": out.append(p)
            if len(p) > steps: return
            if t[0] == "arr": [go(p + (i,), t[1]) for i in ("#0", "#1", "#?")]
            if t[0] == "seg": [go(p + (i,), t[1]) for i in ("@0", "@1", "@?")]
            if t[0] == "view": go(p + ("*",), t[2])
            if t[0] == "st":
                for f, ft in STRUCTS[t[1]][0].items(): go(p + (f,), ft)
        for x, t in self.env: go((x,), t)
        return out

    def expr(self, t, d=0):
        r, opts = self.rng, []
        ps = self.paths(t)
        if ps: opts += [("move", p) for p in r.sample(ps, min(2, len(ps)))] + ([("copy", r.choice(ps))] if copyable(t) else [])
        if t[0] == "view" and t[2][0] == "seg":
            qs = self.paths(Arr(t[2][1])) + self.paths(t[2])
            if qs: opts += [("span", t[1], q) for q in r.sample(qs, min(3, len(qs)))]
        elif t[0] == "view":
            qs = self.paths(t[2])
            if qs: opts += [("borrow", t[1], q) for q in r.sample(qs, min(3, len(qs)))]
        if t == INT: opts += [("int",)]
        if ps and t[0] == "fun" and copyable(t, self.rules.fun_copy) and not copyable(t): opts += [("copy", r.choice(ps))]
        if t[0] in ("arena", "cell"): opts += [("new", t)]
        if t[0] == "arr" and d < 3:
            a = [("nil", t[1][1]) if t[1][0] == "opt" and r.random() < .7 else self.expr(t[1], d + 1) for _ in range(3)]
            if all(a): opts += [("array", a)] * 2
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
            if self.errors:
                fs = [f for f in self.prog if f.throws and t in (f.ret, Opt(f.ret), f.out)]
                for f in r.sample(fs, min(2, len(fs))):
                    a = self.args(f.params, d + 1); c = ("call", f.name, a)
                    if a is not None: opts += [c if f.out == t else ("try?", c) if f.ret != t else (r.choice(["try"] * 5 + ["try!"]), c)] * 2
                if t[0] == "res":
                    e = self.expr(t[1], d + 1); g = self.expr(r.choice(members(t[2])), d + 1)
                    opts += [("okay", t, e)] * bool(e) + [("fail", t, g)] * bool(g)
                qs = [p for p in self.paths(steps=0) if self.type(p)[0] == "res" and self.type(p)[1] == t]
                if qs: opts += [("try", ("move", r.choice(qs)))] * 2
            if r.random() < .3:
                e = self.expr(Opt(t), d + 1) if self.paths(Opt(t)) else None
                if e and e[0] != "nil": opts.append(("unwrap", e))
        return r.choice(opts) if opts else None

    def args(self, params, d=0):
        out = []
        for x, m, t in params:
            if t[0] == "fun" and self.rng.random() < .65: a = self.closure(t)
            elif m == "sink": a = self.expr(t, d); a = a and ("sink", a)
            elif t[0] not in ("fun", "res") and d < 3 and self.rng.random() < (.5 if self.temps else .12):      # a temporary, lent
                a = self.expr(t, d + 1); a = a and ("rtemp" if m == "read" else "itemp", a)
            else: ps = self.paths(t); a = ps and (m, self.rng.choice(ps))
            if m == "read" and out and self.closures and self.rng.random() < .4:      # the same place twice
                same = [b for (_, n, u), b in zip(params, out) if n == m and u == t and b[0] == "read"]
                if same: a = same[0]
            if not a: return None
            out.append(a)
        return out

    def closure(self, t):
        """Grown in place inside a throwaway call, so that each step can be checked."""
        if self.nest > (0 if self.errors else 1) or self.errors and self.rng.random() < .4: return None
        self.nest += 1; around = self.loops, self.ret, self.throws; doing, self.doing = self.doing, 0; f = Body("", [], t[2], []); self.loops, self.ret, self.throws = 0, f.ret, f.throws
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
        if f.throws and self.rng.random() < .6:
            b = self.block(1, 2)
            if b: body.append(("if", None, b, []))
            if b and not self.ok(): body.pop()
        if f.ret != INT:
            for _ in range(6):
                e = self.expr(f.ret, 2)
                if not e: continue
                body.append(("return", e))
                if self.ok(): break
                body.pop()
        good = self.ok()
        outer.pop(); self.sink, self.env = outer, keep; self.nest -= 1; self.loops, self.ret, self.throws = around; self.doing = doing
        return a if good else None

    def stmt(self, d):
        r = self.rng; k = r.random()
        fs = [p for p in self.paths(steps=2) if self.type(p)[0] == "fun"]
        if fs and r.random() < .3:
            p = r.choice(fs); a = self.args([("", m, t) for m, t in self.type(p)[1]])
            if a is None: return None, None
            ret = self.type(p)[2]
            if ret[0] == "res" and r.random() < .8: return ("eval", ("try", ("callv", p, a))), None
            return (("eval", ("callv", p, a)), None) if ret == INT else (("let", self.name(), ("callv", p, a)), ret)
        if self.prog and r.random() < self.calls:
            f = r.choice(self.prog); a = self.args(f.params)
            if f.throws and a is not None:
                e = ("call", f.name, a); j = r.random()
                if j < .25: return ("let", self.name(), e), f.out
                e = ("try" if j < .9 else "try?", e); return (("eval", e), None) if f.ret == INT else (("let", self.name(), e), f.ret if j < .9 else Opt(f.ret))
            return a and ("eval", ("call", f.name, a)), None
        if self.doing and self.throws and r.random() < .06:
            e = self.thrown()
            if e: return ("if", None, [("throw", e)], []), None
        if self.errors and d < 2 and r.random() < (.12 if d or self.nest else .3): return self.handler(d)
        if self.arrays and r.random() < .05:                        # a slot at some index, taken to be nil
            ps = [p for p in self.paths() if indexed(p) and self.type(p)[0] == "opt"]
            if ps: p = r.choice(ps); return ("if", ("isnil", p), [("assign", p, ("nil", self.type(p)[1]))], []), None
        if self.arrays and r.random() < .3:                         # pieces: `split`, `chunks` and `next`
            n = r.choice([n for n, t in ELEMENTS.items() if t in [u[1] for u in self.types if u[0] == "arr"]] or ["i"]); t = ELEMENTS[n]
            cs, ss, qs = self.paths(Chunks(t)), self.paths(Slice("w", t)), self.paths(Arr(t))
            if cs and r.random() < .7: return ("let", self.name(), ("unwrap", ("call", "next_" + n, [("inout", r.choice(cs))]))), Slice("w", t)
            if ss or qs:
                f = r.choice(["split_", "chunks_"]) + n; a = ("inout", r.choice(ss)) if ss and r.random() < .7 or not qs else ("itemp", ("span", "w", r.choice(qs)))
                return ("let", self.name(), ("call", f, [a])), BUILTIN[f].ret
        if self.arrays and d < 2 and r.random() < .12:
            sink = r.random() < .4; ps = [p for p in self.paths() + self.paths(steps=2) if self.type(p)[0] == "arr"] if sink else [q for t in {t[1] for t in self.types if t[0] == "arr"} for w in (Arr(t), Seg(t)) for q in self.paths(w)]
            if not ps: return None, None
            p = r.choice(ps); t = self.type(p)[1]; m = r.choice("rww"); x = self.name(); self.loops += 1
            head = (("forsink", x, p) if sink else ("for", m, x, p)); a = self.block(d + 1, 4, given=(x, t if sink else View(m, t)), at=lambda b: head + (b,))
            self.loops -= 1; return head + (a,), None
        if self.errors and k < .1:                                  # several values in one call, some of them from a `try`
            a = [self.expr(r.choice(self.types)) for _ in range(r.choice([2, 2, 3]))]
            return all(a) and ("eval", ("call", "touch", [("sink", e) for e in a])), None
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
    def handler(self, d):
        """A `do` with what catches its errors, or a `match` on a Result."""
        r = self.rng; rs = [(x, t) for x, t in self.env if t[0] == "res"]
        if rs and r.random() < .6:
            x, t = r.choice(rs); y, z = self.name(), self.name()
            s = ("match", ("move", (x,)))
            a = self.block(d + 1, 3, given=(y, t[1]), at=lambda b: ("match", s[1], y, b, z, []))
            b = self.block(d + 1, 3, not leaves(a), given=(z, t[2]), at=lambda b: ("match", s[1], y, [], z, b))
            return ("match", s[1], y, a, z, b), None
        # A `throw` in the body goes to the clauses, whatever the function declares.
        around, self.throws = self.throws, tuple(dict.fromkeys(list(self.throws) + [m for e in ERRORS_OF for m in e if m in self.types]))
        self.doing += 1
        a = self.block(d + 1, 5, False, at=lambda b: ("do", b, []))
        self.doing -= 1; self.throws = around
        left, cs = self.check_do(a), []
        if not left: return None, None
        while left:
            t = r.choice(sorted(left, key=str)) if r.random() < .4 or len(left) > 1 and r.random() < .7 else None
            u = t or Err(left); left -= {t} if t else set(left)
            x = self.name() if linear(u) or r.random() < .7 else None
            i = len(cs); cs.append((t, x, [])); rest = [(None, None, [])] if left else []
            b = self.block(d + 1, 3, given=(x, u) if x else None, at=lambda b: ("do", a, cs[:i] + [(t, x, b)] + rest))
            cs[i] = (t, x, b)
        return ("do", a, cs), None
    def check_do(self, a):
        """The errors that the body `a` lets out."""
        out = set()
        class Peek(Checker):
            watch = 0
            def fail(c, y, e, result=True):
                if c.handlers and c.watch == len(c.handlers): out.update(members(e))
                super().fail(y, e, result)
            def stmt(c, s):
                if s[0] == "do" and s[1] is a: c.watch = len(c.handlers) + 1
                super().stmt(s)
        self.sink.append(("do", a, []))
        try: Peek({f.name: f for f in self.prog}, self.rules).check(self.fn, True)
        except Reject: pass
        self.sink.pop(); return out
    def type(self, p): return type_at(dict(self.env)[p[0]], p[1:])[0]

    def ok(self, partial=True):
        try: Checker({f.name: f for f in self.prog}, self.rules).check(self.fn, partial); return True
        except Reject: return False

    def block(self, d, n, leave=True, given=None, at=None):
        """Generated with its own environment; checked only when placed in the function."""
        keep, body = list(self.env), []
        outer = self.sink; self.sink = body
        if given: self.env.append(given)
        outer.append(at(body) if at else ("if", None, body, []))                       # a place to check it in
        for _ in range(self.rng.randrange(1, n + 1)): self.step(body, d)
        self.finish(body, keep)
        if leave and self.exits and self.rng.random() < .35: self.leave(body)
        outer.pop(); self.sink = outer; self.env = keep
        return body

    def leave(self, body):
        """End a branch or a round early."""
        n = len(body); how = self.rng.choice(["return"] + ["break", "break", "continue"] * (self.loops > 0) + ["throw"] * 2 * bool(self.throws))
        if how in ("return", "throw"):
            for x, t in self.env:                                   # what is linear may not be left behind
                if linear(t) and self.rng.random() < .9: self.consume(body, x, t)
        for _ in range(4 if how in ("return", "throw") else 1):
            e = self.expr(self.ret) if how == "return" else self.thrown() if how == "throw" else None
            if how in ("return", "throw") and not e: continue
            body.append((how, e) if e else (how,))
            if self.ok(): return
            body.pop()
        del body[n:]

    def thrown(self):
        own = [("move", (x,)) for x, t in self.env if set(members(t)) <= set(self.throws) and t != INT]
        return self.rng.choice(own) if own and self.rng.random() < .5 else self.expr(self.rng.choice(self.throws))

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

    def function(self, name, params, ret, size, bounded=None, disjoint=False, throws=()):
        self.throws = throws
        self.env = [(x, t) for x, _, t in params]
        self.loops, self.ret = 0, ret
        self.fn = Fn(name, params, ret, [], bounded, disjoint, throws); self.sink = self.fn.body
        if bad_attribute(self.fn): return None
        for t in ([INT, INT] + [t for t in self.types if t[0] == "arr"]) * (self.arrays and name == "main"):
            e = self.expr(t); n = self.name()
            if e:
                self.fn.body.append(("let", n, e)); self.env.append((n, t))
                if not self.ok(): self.fn.body.pop(); self.env.pop()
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
        if self.errors: return self.errors_program()
        if self.temps: return self.temps_program()
        if self.arrays: return self.arrays_program()
        self.types = r.choice(CLOSURE_WORLDS) + [INT] if self.closures else r.choice([r.sample(TYPES, r.choice([1, 2, 3, 6])) + [INT, W], [ARENA, W], [R, W, INT], [St("C"), INT, R], [St("G"), ARENA, W], [View("w", St("S")), St("S"), St("P"), St("P")], [Opt(St("L")), View("w", Opt(St("L"))), St("L"), W], [Opt(W), View("w", Opt(W)), W, INT], [R, View("w", R), INT], [St("X"), R, View("w", R), INT], [St("X"), St("X"), R, INT],
                               [W, St("P"), INT], [Cell(Opt(St("L"))), View("w", Opt(St("L"))), St("L")],
                               [St("D"), St("D"), Opt(St("L")), St("L")], [St("D"), View("w", St("D")), View("w", Opt(St("L"))), Opt(St("L"))]])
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

    def errors_program(self):
        """Functions that fail, and callers that handle it or pass it on."""
        r = self.rng; self.types = r.choice(ERROR_WORLDS) + [INT]; self.calls = r.choice([.3, .5, .7])
        for i in range(r.choice([1, 2, 2, 3])):
            ps = [(f"{'abc'[j]}{i}", r.choice(["read", "inout", "sink"]), r.choice(self.types)) for j in range(r.choice([0, 1, 1, 2]))]
            if r.random() < .3: j = r.choice(FALLIBLE); ps.append((f"f{i}", "sink" if j[3] else "read", j))
            es = r.choice([e for e in ERRORS_OF if set(e) & set(self.types)] + ERRORS_OF[:1]) if r.random() < .85 else ()
            ret = r.choice([INT, INT, INT] + [t for t in self.types if t[0] not in ("arena", "cell")])
            whole = Res(ret, *es) if es else ret; b = None
            if ps and nonescaping(whole) and r.random() < .3: b = [(r.choice(["by", "by", "through"]), r.choice(ps)[0])]
            f = self.function(f"f{i}", ps, ret, r.choice([1, 2, 4, 6]), b, nonescaping(whole) and r.random() < .15, es)
            if f: self.prog.append(f)
        m = self.function("main", [], INT, r.choice([3, 6, 10]))
        return self.prog + [m] if m and any(f.throws for f in self.prog) else None

def temps_program(self):
    """Functions that hand back a view of what they were lent, and temporaries lent to them."""
    r = self.rng; self.types = r.choice(TEMP_WORLDS) + [INT]; self.calls = .3
    rets = [t for t in self.types if nonescaping(t) and t[0] != "fun"]
    for i in range(r.choice([1, 2, 2, 3])):
        ps = [(f"{'abc'[j]}{i}", r.choice(["read", "read", "inout", "sink"]), r.choice(self.types)) for j in range(r.choice([1, 1, 2]))]
        ps = [(x, r.choice(["read", "sink"]) if t[0] == "fun" else m, t) for x, m, t in ps]; ret = r.choice(rets + [INT])
        b = [("by", r.choice(ps)[0])] if nonescaping(ret) and r.random() < .3 else None
        f = self.function(f"f{i}", ps, ret, r.choice([0, 1, 2]), b, nonescaping(ret) and r.random() < .15)
        if f: self.prog.append(f)
    m = self.function("main", [], INT, r.choice([4, 7, 10])) if self.prog else None
    return self.prog + [m] if m else None
Gen.temps_program = temps_program

def sources_program(self):
    """Functions that take a closure and return a view, or a holder of the closure: which of them does the result live with? (M20)"""
    r = self.rng; V = r.choice([R, R, W]); ret = r.choice([V, V, V, St("K"), St("K"), View("r", W)]); m = r.choice(["sink", "read"])
    self.types = [V, V, F0, INT] + ([ret] if ret != V else []) + ([Fun([("read", V), ("sink", F0)], V)] if r.random() < .3 else []); self.calls = r.choice([.5, .7]); self.closures = True
    f = self.function("find", [("s", r.choice(["read", "sink"]), V if ret != View("r", W) else W), ("f", m, F0)], ret, r.choice([0, 1, 2]), None, False)
    if not f: return None
    self.prog.append(f)
    for i in range(r.choice([0, 1, 1])):
        g = self.function(f"g{i}", [(f"a{i}", "read", V), (f"b{i}", r.choice(["read", "sink"]), r.choice([F0] + [t for t in self.types if t[0] == "fun"]))], r.choice([V, V, INT]), r.choice([1, 2, 4]), None, False)
        if g: self.prog.append(g)
    k = self.function("main", [], INT, r.choice([8, 12, 16]))
    return self.prog + [k] if k else None
Gen.sources_program = sources_program

class TooSlow(Exception): pass
def source_job(job):
    """One program of `sources_program`, unless it takes more than 8 seconds: is it accepted, did the former rule refuse it, what went wrong?"""
    seed, rules = job
    def late(*_): raise TooSlow()
    signal.signal(signal.SIGALRM, late); signal.alarm(8)
    try:
        g = Gen(random.Random(seed), rules, False, False); g.temps = g.arrays = False; g.closures = True; prog = g.sources_program()
        if not prog: return None
        try: check_program(prog, Rules(closure_source=True, off=rules.off)); new = False
        except Reject: new = True
        return new, seed, execute(prog, rules, range(4), True) and show(prog)
    except TooSlow: return "late"
    finally: signal.alarm(0)

def slots_program(self, deep=False):
    """An array of slots that view different variables, a call, and then a change: H8 for arrays."""
    r = self.rng; WR = View("w", R); t = r.choice([Arr(WR), Arr(WR), Slice("w", WR), Slice("w", R)]); self.types = [t, R, WR, INT]; self.calls = .4
    if deep: t = r.choice([View("w", View("r", WR)), Slice("w", View("r", WR)), View("w", View("r", R))]); self.types = [t, t[2] if t[2][0] != "seg" else t[2][1], WR, R, INT]
    for i in range(r.choice([1, 1, 2])):
        f = self.function(f"f{i}", [(f"a{i}", r.choice(["inout", "sink"]), t)] + ([(f"b{i}", r.choice(["sink", "read"]), R)] if r.random() < .3 else []), INT, r.choice([1, 2, 4]))
        if f: self.prog.append(f)
    if not self.prog: return None
    self.fn = Fn("main", [], INT, []); b = self.sink = self.fn.body; self.env = []
    def let(x, u, e): b.append(("let", x, e)); self.env.append((x, u))
    for x in "ijk": let(x, INT, ("int",))
    for x, y in zip(("s", "t", "u"), "ijk"): let(x, R, ("borrow", "r", (y,)))
    if deep:
        e = self.types[1]
        for x, y in zip(("p", "q", "o"), "stu"): let(x, e, ("borrow", "r", (y,))) if e[2] == R else (let(x + "0", WR, ("borrow", "w", (y,))), let(x, e, ("borrow", "r", (x + "0",))))
        if t[2][0] == "seg": let("a", Arr(e), ("array", [("copy", (x,)) for x in "pqo"]))
        else: let("m", t, ("borrow", "w", ("p",)))
    elif t == Slice("w", R): let("a", Arr(R), ("array", [("move", (x,)) for x in "stu"]))
    else: let("a", Arr(WR), ("array", [("borrow", "w", (x,)) for x in "stu"]))
    if t[0] == "view" and t[2][0] == "seg": let("m", t, ("span", "w", ("a",)))
    for _ in range(8):
        f = r.choice(self.prog); a = self.args(f.params)
        if not a: continue
        b.append(("eval", ("call", f.name, a)))
        if self.ok(): break
        b.pop()
    else: return None
    for x in r.sample("ijk", r.choice([1, 1, 2])):
        b.append(("assign", (x,), ("int",)))
        if not self.ok(): b.pop()
    for x, u in r.sample(self.env, len(self.env)):
        if nonescaping(u):
            b.append(("eval", ("call", "touch", [("read", (x,))])))
            if not self.ok(): b.pop()
    return self.prog + [self.fn] if self.ok(False) else None

def pieces_program(self):
    """An array of views and a sequence of chunks of it, or two pieces: then random steps."""
    r = self.rng; k = r.choice("rrwo"); t = ELEMENTS[k]; SL = Slice("w", t)
    self.types = [t, SL, Two(t), Chunks(t), INT] + ([View("w", t)] if r.random() < .5 else []); self.calls = .2
    if r.random() < .5:
        f = self.function("f0", [("a0", r.choice(["inout", "sink"]), r.choice([SL, SL, Chunks(t), Two(t)]))] + ([("b0", "sink", t)] if r.random() < .3 else []), r.choice([INT, SL, t]), r.choice([1, 2, 3]))
        if f: self.prog.append(f)
    self.fn = Fn("main", [], INT, []); b = self.sink = self.fn.body; self.env = []
    def let(u, e): x = self.name(); b.append(("let", x, e)); self.env.append((x, u)); return x
    ns = [let(INT, ("int",)) for _ in range(4)]
    el = {"o": lambda x: ("nil", L)}.get(k, lambda x: ("borrow", k, (x,)))
    a = let(Arr(t), ("array", [el(x) for x in ns[:3]])); s = let(SL, ("span", "w", (a,)))
    c = let(*r.choice([(Chunks(t), ("call", "chunks_" + k, [("inout", (s,))]))] * 2 + [(Two(t), ("call", "split_" + k, [("inout", (s,))]))]))
    if dict(self.env)[c][0] == "chunks":
        for _ in range(r.choice([1, 2, 2])): let(SL, ("unwrap", ("call", "next_" + k, [("inout", (c,))])))
    if not self.ok(): return None
    for _ in range(r.randrange(2, 8)): self.step(b, 0)
    self.probe(5); self.finish(b, [])
    return self.prog + [self.fn] if self.ok(False) else None

def arrays_program(self):
    """An array to begin with, spans and pieces of it, and functions that are given those."""
    how = self.rng.random()
    if how < .4: return slots_program(self, how < .07) if how < .15 else pieces_program(self)
    r = self.rng; self.types = r.choice(ARRAY_WORLDS) + [INT]; self.calls = .25; self.closures = F0 in self.types
    rets = [t for t in self.types if t[0] == "view" or t[0] == "st"]
    for i in range(r.choice([0, 0, 1, 1, 2])):
        ps = [(f"{'abc'[j]}{i}", r.choice(["read", "inout", "sink"]), r.choice(self.types)) for j in range(r.choice([1, 1, 2]))]
        ps = [(x, "read" if t[0] == "fun" else m, t) for x, m, t in ps]; ret = r.choice(rets + [INT, INT])
        f = self.function(f"f{i}", ps, ret, r.choice([1, 2, 4]), None, False)
        if f: self.prog.append(f)
    m = self.function("main", [], INT, r.choice([5, 8, 12]))
    return self.prog + [m] if m else None
Gen.arrays_program = arrays_program

def leaves(b): return bool(b) and b[-1][0] in ("return", "break", "continue", "throw")
def bodies(s):
    """The blocks in a statement, each with what puts another in its place."""
    if s[0] == "if": return [(s[2], lambda x: s[:2] + (x, s[3])), (s[3], lambda x: s[:3] + (x,))]
    if s[0] in ("for", "forsink"): return [(s[-1], lambda x: s[:-1] + (x,))]
    if s[0] == "while": return [(s[1], lambda x: ("while", x))]
    if s[0] == "match": return [(s[3], lambda x: s[:3] + (x,) + s[4:]), (s[5], lambda x: s[:5] + (x,))]
    if s[0] == "do": return [(s[1], lambda x: ("do", x, s[2]))] + [(c[2], lambda x, i=i, c=c: ("do", s[1], s[2][:i] + [(c[0], c[1], x)] + s[2][i + 1:])) for i, c in enumerate(s[2])]
    return []
def size(b): return sum(1 + sum(size(x) for x, _ in bodies(s)) for s in b)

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
            for c, put in bodies(s):
                for x in smaller(c): yield b[:i] + [put(x)] + b[i + 1:]
                yield b[:i] + c + b[i + 1:]
            for q, a in literals(s):
                for x in smaller(a[3]): yield b[:i] + [swap(s, q, ("fn", a[1], a[2], x))] + b[i + 1:]
    again = True
    while again:
        again = False
        for i, f in enumerate(prog):
            for q in ([prog[:i] + prog[i + 1:]] if i < len(prog) - 1 else []) + [prog[:i] + [Fn(f.name, f.params, f.ret, b, f.bounded, f.disjoint, f.throws)] + prog[i + 1:] for b in smaller(f.body)]:
                if wrong(q): prog = q; again = True; break
            if again: break
    return prog, wrong(prog)

def one(job):
    seed, rules, strict, closures, errors = job
    g = Gen(random.Random(seed), rules, closures == True, errors); g.temps, g.arrays = closures == "temps", closures == "arrays"; g.closures = bool(closures)
    prog = g.program()
    if not prog: return seed, 0, None
    return seed, sum(size(f.body) for f in prog), execute(prog, rules, range(4), strict) and prog

def fuzz(rules, count, strict, start=0, stop=1, closures=False, errors=False):
    found, accepted, stmts = [], 0, 0
    with multiprocessing.Pool(int(os.environ.get("JOBS", 0)) or None) as pool:
        for seed, n, prog in pool.imap(one, ((s, rules, strict, closures, errors) for s in range(start, start + count)), 20):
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

ERROR_MUTANTS = {"a linear value in an unfinished expression is lost at a `try`": "unfinished", "a thrown view may come from anywhere": "thrown",
                 "a `catch` knows only what the last `try` did": "catch", "linear values may be dropped": "linear"}

TEMP_MUTANTS = {"a temporary `MutSpan` is never a source (M8)": Rules(temp_view=False), "a lent closure literal is not a source (M10)": Rules(closure_temp=False),
                "a kept closure does not hold its captures (M9)": Rules(off={"captures"}),
                "a closure may outlive the block that wrote it (M18)": Rules(off={"frame"})}

ARRAY_MUTANTS = {"a dynamic index is taken for another element (rule 4)": "index", "a dynamic index may be known nil": "nil_index", "an array of slots counts as one": "several",
                 "pieces do not hold the span they are of (rule 5)": "pieces", "a chunk does not hold what the sequence does": "next", "a loop does not hold its array": "loop", "a loop that consumes a linear array may be left": "leave",
                 "use of a disturbed view is allowed": "poison", "linear values may be dropped": "linear"}

CLOSURE_MUTANTS = {"using a function value is only a read": "exclusive", "a view may be stored in a capture": "capture",
                   "a closure may return a view of a capture": "returned"}

def source_shapes():
    """Every short program of one form: a call that is given a view and a closure, a step that may disturb what they came from, and a use of the result."""
    H = View("r", F0); K = St("K")
    bodies = {"the view": (R, [("return", cp("s"))]), "a holder": (K, [("return", ("make", "K", [mv("f")]))]), "a view of the closure": (H, [("return", br("r", "f"))])}
    add = lambda x: ("assign", v(x), ("int",)); look = lambda x: ("eval", call("touch", rd(x)))
    for kind, (ret, body) in bodies.items():
        for mode in ("read", "sink"):
            for by in (None, [("by", "s")], [("by", "f")], [("by", "s"), ("by", "f")]):
                find = Fn("find", [("s", "read", R), ("f", mode, F0)], ret, body, by)
                for inside in ([add("m")], [look("m")], [look("t")], []):
                    for clash in ([], [add("m")], [look("m")], [add("x")], [look("x")], [add("y")]):
                        for block in (False, True):
                            uses = {"the view": [look("r")], "a holder": [do_(("callv", v("r.f"), []))], "a view of the closure": [look("r")]}[kind]
                            made = call("find", rd("s"), ("fn", F0, [], inside)); start = [let("x", I), let("y", I), let("m", I), let("s", br("r", "x")), let("t", br("r", "y"))]
                            rest = [let("r", made)] + clash + uses
                            if block: rest = [let("r", call("find", rd("s"), ("fn", F0, [], []))), ("if", None, [("assign", v("r"), made)] + clash, [])] + uses
                            yield [find, main(*start, *rest)]

def shapes(rules):
    """How many of them are accepted, how many of those the former rule refuses, and those that go wrong."""
    ok = new = 0; bad = []; total = 0
    for prog in source_shapes():
        total += 1
        try: check_program(prog, rules)
        except Reject: continue
        ok += 1; new += verdict(prog, Rules(closure_source=True, off=rules.off)) is not None
        why = execute(prog, rules, range(4), True)
        if why: bad.append((prog, why))
    return total, ok, new, bad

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
    if what == "errors":
        found, n, m = fuzz(REPAIRED, count, True, start, 3, errors=True)
        print(f"== errors: {n} accepted programs, {m} statements, {len(found)} went wrong")
        for seed, prog, why in found: print(f"-- seed {seed}: {why[0]}\n{show(prog)}")
        sys.exit(bool(found))
    if what == "temps":
        found, n, m = fuzz(REPAIRED, count, True, start, 3, "temps")
        print(f"== temporaries: {n} accepted programs, {m} statements, {len(found)} went wrong")
        for seed, prog, why in found: print(f"-- seed {seed}: {why[0]}\n{show(prog)}")
        sys.exit(bool(found))
    if what == "sources":                                               # M20: every short program of one form, with rules broken too; then random ones
        fail = 0
        for name, rules in (("repaired", REPAIRED), ("a caller forgets a closure that the result may hold", Rules(off={"forgets"})), ("a closure may outlive the block that wrote it (M18)", Rules(off={"frame"})),
                            ("a lent closure literal is not a source (M10)", Rules(closure_temp=False)), ("a kept closure does not hold its captures (M9)", Rules(off={"captures"}))):
            n, ok, new, bad = shapes(rules); fail |= bool(bad) == (rules is REPAIRED)
            print(f"== {name}: {ok} of {n} accepted, {new} of them refused by the former rule, {len(bad)} went wrong")
        with multiprocessing.Pool(int(os.environ.get("JOBS", 0)) or None) as pool: got = pool.map(source_job, ((s, REPAIRED) for s in range(start, start + count)), 10)
        some = [x for x in got if x and x != "late"]; bad = [x for x in some if x[2]]
        print(f"== random: {count} tried, {got.count('late')} too slow, {len(some)} accepted, {sum(x[0] for x in some)} of them refused by the former rule, {len(bad)} went wrong")
        for x in bad: print(x[1], x[2])
        sys.exit(fail or bool(bad))
    if what == "arrays":
        found, n, m = fuzz(REPAIRED, count, True, start, 3, "arrays")
        print(f"== arrays: {n} accepted programs, {m} statements, {len(found)} went wrong")
        for seed, prog, why in found: print(f"-- seed {seed}: {why[0]}\n{show(prog)}")
        sys.exit(bool(found))
    if what == "array-mutants":
        for name, off in ARRAY_MUTANTS.items():
            found, n, m = fuzz(Rules(off={off}), count, True, start, 1, "arrays")
            print(f"{'found' if found else 'MISSED'} after {n:5} programs: {name}", flush=True)
            if "-v" in sys.argv and found: print(found[0][2], show(found[0][1]))
    if what == "long":                                        # the repaired rules, many programs
        found, n, m = fuzz(REPAIRED, count, True, start, 3)
        print(f"repaired: {n} accepted programs, {m} statements, {len(found)} went wrong")
        for seed, prog, why in found: print(f"-- seed {seed}: {why[0]}\n{show(prog)}")
        sys.exit(bool(found))
    if what == "mutants":
        for name, rules in TEMP_MUTANTS.items():
            found, n, m = fuzz(rules, count, True, start, 1, "temps")
            print(f"{'found' if found else 'MISSED'} after {n:5} programs: {name}")
            if "-v" in sys.argv and found: print(found[0][2], show(found[0][1]))
        for name, off in ERROR_MUTANTS.items():
            found, n, m = fuzz(Rules(off={off}), count, True, start, 1, errors=True)
            print(f"{'found' if found else 'MISSED'} after {n:5} programs: {name}")
        for name, off in CLOSURE_MUTANTS.items():
            found, n, m = fuzz(Rules(off={off}), count, True, start, 1, True)
            print(f"{'found' if found else 'MISSED'} after {n:5} programs: {name}")
        for name, off in MUTANTS.items():
            found, n, m = fuzz(Rules(off={off}), count, True, start)
            print(f"{'found' if found else 'MISSED'} after {n:5} programs: {name}")
