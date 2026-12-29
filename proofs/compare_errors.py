#!/usr/bin/env python3
"""Compare errors in Vestra/Joined.lean with those in experiments/calculus/core.py.

    python3 compare_errors.py [programs] [first seed]

In Python `throws`, `try`, `throw`, `do`/`catch` and `match` are rules and steps of their own. In Lean
they are written out, as `match_` and its neighbours in Vestra/Joined.lean are: a Result is a struct of two
optionals, and so is a set of two errors; a `try` tests which one is there, and its error path drops
what the function holds and leaves. This program does the writing out.

A function is accepted by both or refused by both; only that is compared. Every program is run four
times on the Lean machine with other choices, and once more each with the `panic` for "neither or both
are there" replaced by a
way to get stuck, so that it would show if it were ever reached.

Covered: errors and sets of two, that hold nothing, a linear value, or a view; `try` anywhere in a call, and
also where the error is caught; `try?`, `try!`; named and unnamed `catch`; the Result matched. Not
covered: Results that are built in place (Lean would know which part is nil, and so accept more), and errors
from closures. Where one way moves an optional linear value and the other knows it to be nil, `core.py`
refuses and Lean need not; such a program is written so that Lean refuses it too."""
import pathlib, random, subprocess, sys, tempfile
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "experiments" / "calculus"))
from core import *
from cases import L1

RULES = Rules(own_stores=False)
L = St("L"); R, W, OL = View("r", INT), View("w", INT), Opt(St("L"))
def touch(*a): return ("eval", ("call", "touch", list(a)))
def lty(t):
    if t[0] == "view": return f"(.view .{t[1]} {lty(t[2])})"
    if t[0] == "opt": return f"(.opt {lty(t[1])})"
    if t[0] == "res": return f"(.pair (.opt {lty(t[1])}) (.opt {lty(t[2])}))"
    if t[0] == "set": a, b = t[1]; return f"(.pair (.opt {lty(a)}) (.opt {lty(b)}))"
    return {INT: ".int", L: ".lin"}[t]
NEVER = "PANIC"

class Write:
    """Writes a function out in the language of Vestra/Joined.lean."""
    def __init__(self, fns, f):
        self.fns, self.f, self.n = fns, f, len(f.params) + 1
        self.R = len(f.params); self.out, self.depth, self.pending, self.handlers = [], 0, [], []
        self.vs = {x: (i, t, m != "sink") for i, (x, m, t) in enumerate(f.params)}       # name -> variable, type, lent
        self.own = [x for x, m, _ in f.params if m == "sink"]; self.moved = set()
    def function(self):
        self.run(self.f.body)
        if not self.dead: self.go(self.int(), INT, "ok")
        f = self.f; use = [i for i, (x, m, t) in enumerate(f.params) if not (m == "read" and t == INT or m == "sink" and not nonescaping(t))]
        b = lambda v: str(v).lower()
        ps = ", ".join(f"⟨{lty(t if m == 'sink' else View('r' if m == 'read' else 'w', t))}, {b(m != 'sink')}, false⟩" for _, m, t in f.params)
        return f"⟨[{ps}], {lty(f.out)}, {use if nonescaping(f.out) else []}, [], false, .scope (block [{', '.join(self.out)}]), {self.R}⟩"
    def new(self): self.n += 1; return self.n - 1
    def b(self, q): self.out.append(f".base (.{q})")
    def int(self): x = self.new(); self.b(f"int {x}"); return x
    def at(self, p): i, t, lent = self.vs[p[0]]; return f"{i} [{', '.join(['.star'] * lent + ['.star' for s in p[1:]])}]"
    def drops(self, xs):
        for x in xs: self.b(f"drop {x}")
    def unused(self, x):
        """Drop what another way has used up. If that is an optional linear value known to be nil here, Lean would
        allow it and Python does not, so it is unwrapped, which neither allows."""
        i, t, _ = self.vs[x]
        if t != OL: return [f".base (.drop {i})"]
        y = self.new(); return [f".base (.unwrap {y} {i})", f".base (.drop {y})"]
    def live(self, frm=0): return [self.vs[x][0] for x in reversed(self.own[frm:]) if x not in self.moved]
    def some(self, x, i, ts):
        """`x` as the i-th of two."""
        a = [self.new(), self.new()]; y = self.new()
        for j in range(2):
            self.b(f"nil {a[j]} {lty(ts[j])}")
            if i == j: self.b(f"put {a[j]} [] {x}")
        self.b(f"pair {y} {a[0]} {a[1]}"); return y
    def widen(self, x, t, e): return x if t == e else self.some(x, e[1].index(t), e[1])
    def go(self, x, t, how):
        """Leave the function with the value `x`."""
        f = self.f
        if f.throws: x = self.some(x, 0, f.out[1:]) if how == "ok" else self.some(self.widen(x, t, f.out[2]), 1, f.out[1:])
        self.b(f"move {self.R} {x}"); self.drops(self.live()); self.out.append(f".exit {self.depth}"); self.dead = True
    def part(self, code):
        """The code that `code` writes, by itself, and whether it goes on."""
        keep, self.out = self.out, []; was = self.dead; code(); r, d = self.out, self.dead; self.out, self.dead = keep, was
        return r, d
    def cases(self, a, b, left, right):
        """One of two optionals is there: `left(x)` or `right(x)`, with the value."""
        def one(there, other, way):
            def code(): x = self.new(); self.b(f"unwrap {x} {there}"); self.b(f"drop {other}"); way(x)
            return code
        m = set(self.moved); self.moved = set(m); r, d2 = self.part(one(b, a, right)); m2 = self.moved
        self.moved = set(m); l, d1 = self.part(one(a, b, left)); m1 = self.moved
        self.meet([(l, d1, m1), (r, d2, m2)], lambda ls: self.out.append(f".ifNil {a} [] (block [{', '.join(ls[1])}]) (.ifNil {b} [] (block [{', '.join(ls[0])}]) {NEVER})"))
    def meet(self, ways, put):
        """Where ways meet, what one has used up the others drop."""
        gone = set().union(*(m for _, d, m in ways if not d)); ls = []
        for l, d, m in ways: ls.append(l if d else l + [q for x in reversed(self.own) if x in gone - m for q in self.unused(x)])
        put(ls); self.moved = gone & set(self.own); self.dead = all(d for _, d, _ in ways)
    def scoped(self, body, *given):
        """A block with variables of its own."""
        def code():
            n = len(self.own)
            for x, i, t in given: self.vs[x] = (i, t, False); self.own.append(x)
            self.run(body)
            if not self.dead: self.drops(self.live(n))
            for x in self.own[n:]: self.moved.discard(x)
            del self.own[n:]
        return code
    def way(self, code):
        m = set(self.moved); l, d = self.part(code); r = (l, d, self.moved); self.moved = m; return r
    def run(self, body):
        self.dead = False
        for s in body: self.stmt(s)

    def expr(self, e):
        """(variable, type)"""
        k = e[0]; x = None
        if k == "int": return self.int(), INT
        if e == L1: x = self.new(); self.b(f"lin {x}"); return x, L
        if k == "nil": x = self.new(); self.b(f"nil {x} {lty(e[1])}"); return x, Opt(e[1])
        if k == "move": i, t, _ = self.vs[e[1][0]]; x = self.new(); self.b(f"move {x} {i}"); self.moved.add(e[1][0]); return x, t
        if k == "borrow":
            x = self.new(); self.b(f"borrow {x} .{e[1]} {self.at(e[2])}"); return x, View(e[1], type_at(self.vs[e[2][0]][1], e[2][1:])[0])
        if k == "take": x = self.new(); self.b(f"take {x} {self.at(e[1])}"); return x, OL
        if k == "call":
            f = self.fns[e[1]]; a = self.args(e[2]); x = self.new(); self.out.append(f".call {x} {f.index} {a}"); return x, f.out
        y, t = self.expr(e[1]); a, b = self.new(), self.new(); self.b(f"unpack {y} {a} {b}")
        if k == "try?": self.b(f"drop {b}"); return a, Opt(t[1])
        def bad():
            if k == "try!": self.out.append(".panic"); self.dead = True; return
            x = self.new(); self.b(f"unwrap {x} {b}"); self.b(f"drop {a}"); self.error(x, t[2])
        m = set(self.moved); l, _ = self.part(bad); self.moved = m
        self.out.append(f".ifNil {a} [] (block [{', '.join(l)}]) (.ifNil {b} [] .skip {NEVER})")
        x = self.new(); self.b(f"unwrap {x} {a}"); self.b(f"drop {b}"); return x, t[1]
    def error(self, x, t):
        self.drops(reversed(self.pending))
        if not self.handlers: return self.go(x, t, "err")
        h = self.handlers[-1]; h["members"] |= set(members(t)); h["gone"] |= self.moved & set(self.own[:h["own"]])
        if h["type"]:
            self.b(f"move {h['var']} {self.widen(x, t, h['type'])}"); self.drops(self.live(h["own"]))
            self.out += [q for x in reversed(self.own[:h["own"]]) if x in h["all"] - self.moved for q in self.unused(x)]
        self.out.append(f".exit {self.depth - h['depth']}"); self.dead = True
    def args(self, args):
        n, xs = len(self.pending), []
        for m, a in args:
            if m == "sink": x, _ = self.expr(a)
            else: x = self.new(); self.b(f"borrow {x} .{'r' if m == 'read' else 'w'} {self.at(a)}")
            xs.append(x); self.pending.append(x)
        del self.pending[n:]; return xs
    def stmt(self, s):
        k = s[0]
        if k == "let": x, t = self.expr(s[2]); self.vs[s[1]] = (x, t, False); self.own.append(s[1])
        elif k == "eval" and s[1][:2] == ("call", "touch"):
            args = s[1][2]
            if len(args) == 1 and args[0][0] != "sink": self.b(f"use .{'r' if args[0][0] == 'read' else 'w'} {self.at(args[0][1])}"); return
            ts = []; n = len(self.pending)
            for _, a in args: x, t = self.expr(a); self.pending.append(x); ts.append((x, t))
            del self.pending[n:]; ys = []
            for x, t in ts: y = self.new(); self.b(f"move {y} {x}"); ys.append((y, t))              # all are used, together
            for y, t in ys:
                if t == L: self.b(f"consume {y}")
                elif t == OL: z = self.new(); self.out.append(f".ifNil {y} [] (.base (.drop {y})) (block [.base (.unwrap {z} {y}), .base (.consume {z})])")
                elif t[0] == "set" and linear(t):
                    c, d = self.new(), self.new(); self.b(f"unpack {y} {c} {d}")
                    end = lambda t: lambda x: self.b(f"consume {x}" if t == L else f"drop {x}")
                    self.cases(c, d, end(t[1][0]), end(t[1][1]))
                else: self.b(f"drop {y}")
        elif k == "eval": x, t = self.expr(s[1]); self.b(f"drop {x}")
        elif k == "put": x, _ = self.expr(s[2]); self.b(f"put {self.at(s[1])} {x}")
        elif k == "return": x, t = self.expr(s[1]); self.go(x, t, "ok")
        elif k == "throw": x, t = self.expr(s[1]); self.error(x, t)        # to the `do` around, as from a `try`
        elif k == "if": self.meet([self.way(self.scoped(b)) for b in s[2:4]], lambda ls: self.out.append(".ite " + " ".join(f"(block [{', '.join(l)}])" for l in ls)))
        elif k == "while": l, _, _ = self.way(self.scoped(s[1])); self.out.append(f".loop (block [{', '.join(l)}])")
        elif k == "match":
            y, t = self.expr(s[1]); a, b = self.new(), self.new(); self.b(f"unpack {y} {a} {b}")
            self.cases(a, b, lambda x: self.scoped(s[3], (s[2], x, t[1]))(), lambda x: self.scoped(s[5], (s[4], x, t[2]))())
        elif k == "do":
            var = self.new(); h = {"own": len(self.own), "depth": self.depth + 1 + 1, "members": set(), "gone": set(), "all": set(), "type": None, "var": var}
            for _ in range(2):                                      # once to see what is thrown, once to write it
                self.handlers.append(h); self.depth += 2; body = self.way(self.scoped(s[1])); self.depth -= 2; self.handlers.pop()
                h["type"], h["all"] = Err(h["members"]), set(h["gone"])
            self.depth += 1
            keep = self.moved; self.moved = keep | h["all"]
            catch = self.way(lambda: self.catch(s[2], var, h["type"])); self.depth -= 1; self.moved = keep
            def put(ls): self.out.append(f".scope (block [.scope (block [{', '.join(ls[0] + ([] if body[1] else ['.exit 1']))}]), {', '.join(ls[1])}])")
            self.meet([body, catch], put)
    def catch(self, cs, x, t):
        (want, name, b), rest = cs[0], cs[1:]
        if t[0] != "set" or want is None:
            y = self.new(); self.b(f"move {y} {x}"); x = y
            if name: self.scoped(b, (name, x, t))()
            else: self.b(f"drop {x}"); self.scoped(b)()
            return
        a = [self.new(), self.new()]; self.b(f"unpack {x} {a[0]} {a[1]}"); i = t[1].index(want)
        ways = [None, None]; ways[i] = lambda y: self.catch([(None, name, b)], y, want); ways[1 - i] = lambda y: self.catch(rest, y, t[1][1 - i])
        self.cases(*a, *ways)

class Gen:
    def __init__(self, r): self.r, self.prog, self.n, self.doing = r, [], 0, 0; self.errors = r.choice([[INT], [L], [R], [W], [INT, L], [L, R], [INT, R], [L, W]])
    def name(self): self.n += 1; return f"v{self.n}"
    def ok(self, partial=True):
        try: Checker({f.name: f for f in self.prog}, RULES).check(self.fn, partial); return True
        except Reject as e: self.tag = e.tag; return False
    def places(self, t): return [p for x, u in self.env for p, v in [((x,), u)] + ([((x, "*"), u[2])] if u[0] == "view" else []) if v == t]
    def expr(self, t, d=0):
        r, o = self.r, []
        own = [x for x, u in self.env if u == t and x not in self.lent]
        if own: o += [("move", (r.choice(own),))] * 2
        if t[0] == "view": ps = self.places(t[2]); o += [("borrow", t[1], r.choice(ps))] * 2 if ps else []
        if t == INT: o += [("int",)]
        if t == L: o += [L1]
        if t[0] == "opt": o += [("nil", t[1])]; ps = self.places(t); o += [("take", r.choice(ps))] * (t == OL) if ps else []
        if d < 2:
            for f in self.prog:
                a = self.args(f, d + 1)
                if a is None: continue
                c = ("call", f.name, a)
                if f.out == t: o += [c] * 2
                elif f.ret == t: o += [("try", c)] * 3 + [("try!", c)]
                elif f.throws and Opt(f.ret) == t: o += [("try?", c)] * 2
            qs = [x for x, u in self.env if u[0] == "res" and u[1] == t]
            if qs: o += [("try", ("move", (r.choice(qs),)))] * 3
        return r.choice(o) if o else None
    def args(self, f, d=0):
        out = []
        for _, m, t in f.params:
            a = self.expr(t, d) if m == "sink" else (lambda ps: ps and self.r.choice(ps))(self.places(t))
            if not a: return None
            out.append((m, a))
        return out
    def step(self, body, d):
        for _ in range(5):
            n, keep = len(body), list(self.env); s = self.stmt(d)
            if not s: continue
            body.append(s)
            if self.ok() or self.r.random() < .03 and self.tag not in ILL: return
            del body[n:]; self.env = keep
    def stmt(self, d):
        r = self.r; k = r.random()
        if self.doing and d < 2 and r.random() < .1:                      # a `throw` that the `do` takes
            e = self.expr(r.choice(self.errors))
            if e: return ("if", None, [("throw", e)], [])
        if k < .3:
            t = r.choice([INT, L, L, R, W, OL]); e = self.expr(t)
            if e: x = self.name(); self.env.append((x, t)); return ("let", x, e)
        elif k < .42:
            f = r.choice(self.prog) if self.prog else None; a = f and self.args(f)
            if a is not None and f: x = self.name(); self.env.append((x, f.out)); return ("let", x, ("call", f.name, a))
        elif k < .55:
            f = r.choice(self.prog) if self.prog else None; a = f and self.args(f)
            if f and a is not None and f.throws and not linear(f.ret): return ("eval", ("try", ("call", f.name, a)))
        elif k < .68: ps = self.places(INT); return touch((r.choice(["read", "inout"]), r.choice(ps))) if ps else None
        elif k < .78: a = [self.expr(r.choice([INT, L, L, R, W])) for _ in range(r.choice([1, 2, 2, 3]))]; return touch(*(("sink", e) for e in a)) if all(a) else None
        elif k < .82: ps = self.places(OL); e = self.expr(L); return ("put", r.choice(ps), e) if ps and e else None
        elif d < 2:
            rs = [(x, t) for x, t in self.env if t[0] == "res"]
            if rs and k < .88:
                x, t = r.choice(rs); y, z = self.name(), self.name(); m = ("move", (x,))
                a = self.block(d + 1, lambda b: ("match", m, y, b, z, []), (y, t[1]))
                return ("match", m, y, a, z, self.block(d + 1, lambda b: ("match", m, y, a, z, b), (z, t[2]), not leaves(a)))
            if k < .95 and self.prog: return self.handler(d)
            if k < .98: a = self.block(d + 1, lambda b: ("if", None, b, [])); return ("if", None, a, self.block(d + 1, lambda b: ("if", None, a, b), leave=not leaves(a)))
            before = {x for x, _ in self.env}; a = self.block(d + 1, lambda b: ("while", b), leave=False)
            return None if any(x in before for x in moves(a)) else ("while", a)
    def handler(self, d):
        r = self.r; self.doing += 1; a = self.block(d + 1, lambda b: ("do", b, []), leave=False); self.doing -= 1; out = set()
        class Peek(Checker):
            watch = 0
            def fail(c, y, e, result=True):
                if c.handlers and c.watch == len(c.handlers): out.update(members(e))
                super().fail(y, e, result)
            def stmt(c, s):
                if s[0] == "do" and s[1] is a: c.watch = len(c.handlers) + 1
                super().stmt(s)
        self.sink.append(("do", a, []))
        try: Peek({f.name: f for f in self.prog}, RULES).check(self.fn, True)
        except Reject: pass
        self.sink.pop(); left, cs = set(out), []
        if not left: return None
        while left:
            t = r.choice(sorted(left, key=str)) if r.random() < .7 and len(left) > 1 else None
            u = t or Err(left); left = left - {t} if t else set(); x = self.name() if linear(u) and r.random() < .95 or r.random() < .7 else None
            done = list(cs); cs.append((t, x, self.block(d + 1, lambda b: ("do", a, done + [(t, x, b)]), (x, u) if x else None)))
        if all(leaves(c[2]) for c in cs) and leaves(a): return None
        return ("do", a, cs)
    def block(self, d, at, given=None, leave=True):
        r, keep, body, outer = self.r, list(self.env), [], self.sink; self.sink = body; outer.append(at(body))
        if given: self.env.append(given)
        for _ in range(r.randrange(0, 4)): self.step(body, d)
        self.finish(body, self.env[len(keep):])
        if leave and r.random() < .3:
            if r.random() < .8: self.finish(body, keep)
            caught = self.errors if self.doing else []
            t = r.choice(list(self.fn.throws) + caught + [self.fn.ret]); e = self.expr(t)
            if e: body.append((("throw" if t in list(self.fn.throws) + caught and (t != self.fn.ret or r.random() < .5) else "return"), e)); self.ok() or body.pop()
        outer.pop(); self.sink = outer; self.env = keep; return body
    def finish(self, body, xs):
        for x, t in xs:
            if linear(t) and x not in self.lent and self.r.random() < .97:
                y, z = self.name(), self.name(); end = lambda x, t: [touch(("sink", ("move", (x,))))] if linear(t) else []
                body.append(("match", ("move", (x,)), y, end(y, t[1]), z, end(z, t[2])) if t[0] == "res" else end(x, t)[0])
                if not self.ok(): body.pop()
    def function(self, i, main):
        r = self.r
        while True:
            ps = [] if main else [(f"p{i}{j}", *r.choice([("read", INT), ("inout", INT), ("inout", INT), ("sink", L), ("sink", W), ("sink", R), ("inout", OL)])) for j in range(r.choice([0, 1, 1, 2]))]
            es = [] if main else r.choice([self.errors, self.errors, self.errors[:1], []]); ret = INT if main else r.choice([INT, INT, L, W, R])
            self.env = [(x, t) for x, _, t in ps]; self.fn = Fn("main" if main else f"f{i}", ps, ret, [], throws=es); self.fn.index = i; self.lent = {x for x, m, _ in ps if m != "sink"}; self.sink = self.fn.body
            for _ in range(r.randrange(3, 9) if main else r.randrange(1, 6)): self.step(self.fn.body, 0)
            if es and r.random() < .6:
                b = self.block(1, lambda b: ("if", None, b, []), leave=False); e = self.expr(r.choice(es))
                self.finish(b, [v for v in self.env if v[0] not in self.lent])
                if e: self.fn.body.append(("if", None, b + [("throw", e)], [])); self.ok() or self.fn.body.pop()
            self.finish(self.fn.body, [v for v in self.env if v[0] not in self.lent])
            if ret != INT:
                e = self.expr(ret)
                if not e: continue
                self.fn.body.append(("return", e))
            if self.ok(False) or self.tag not in ILL:
                try: Write({f.name: f for f in self.prog + [self.fn]}, self.fn).function(); return self.fn
                except (IndexError, TypeError, ValueError, KeyError): pass          # refused, and ill-typed after that

def leaves(b): return bool(b) and b[-1][0] in ("return", "throw")
ILL = ("type", "scope", "unreachable", "no-return", "unused-result")         # not a program of the other language at all
def program(r):
    g = Gen(r)
    for i in range(r.randrange(1, 4)): g.prog.append(g.function(i, False))
    return g.prog + [g.function(len(g.prog), True)]

HEAD = """import Vestra
namespace Vestra.Stores.Joined
open Vestra (Mode)
def outcome (P : Prog) (f : Nat) (picks : List Bool) : String :=
  match run P 9 picks f with | .stuck => "stuck" | .trap => "trap" | .ok _ => "ok"
def all_ (l m : List Fn) (picks : List (List Bool)) :=
  IO.println (" ".intercalate (l.map fun F => toString (F.ok (prog l))) ++ " # " ++ " ".intercalate (picks.map (outcome (prog l) (l.length - 1)))
    ++ " # " ++ " ".intercalate (picks.map (outcome (prog m) (l.length - 1))))
"""

def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    start = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    progs, texts, out = [], [], []
    for s in range(start, start + count):
        r = random.Random(s); p = program(r); fns = {f.name: f for f in p}
        fs = [Write(fns, f).function() for f in p]; t = ", ".join(fs); progs.append((p, fs))
        picks = str([[r.random() < .5 for _ in range(12)] for _ in range(4)]).lower()
        texts.append(f"#eval all_ [{t.replace(NEVER, '.panic')}] [{t.replace(NEVER, '(.exit 99)')}] {picks}\n")
    with tempfile.TemporaryDirectory() as tmp:
        for c in range(0, count, 200):
            f = pathlib.Path(tmp) / "Compare.lean"; f.write_text(HEAD + "".join(texts[c:c + 200]))
            p = subprocess.run(["lake", "env", "lean", str(f)], cwd=HERE, capture_output=True, text=True)
            if p.returncode: sys.exit(p.stdout[:3000] + p.stderr[:2000])
            out += [l for l in p.stdout.splitlines() if " # " in l]
    assert len(out) == count, (len(out), count)
    functions = accepted = differ = whole = stuck = never = errors = trap = 0
    for (p, fs), line in zip(progs, out):
        oks, ran, again = line.split(" # "); every = True; fns = {f.name: f for f in p}
        for f, text, a in zip(p, fs, oks.split()):
            a = a == "true"
            try: Checker(fns, RULES).check(f); b, why = True, ""
            except Reject as e: b, why = False, str(e)
            functions += 1; accepted += a; every &= a; errors += a and any(w in str(f.body) for w in ("'try", "'throw'", "'match'"))
            if a != b:
                differ += 1
                if differ <= 3: print(f"lean {a}, python {b} ({why})\n{show([f])}{text}\n")
        whole += every; stuck += not every and "stuck" in ran; trap += every and "trap" in ran
        if every and "stuck" in ran + again: never += 1; print("ACCEPTED AND STUCK", ran, "#", again, "\n" + show(p))
    print(f"{count} programs, {functions} functions: {accepted} accepted ({errors} that throw, try or match), {functions - accepted} refused; the checkers differ on {differ}")
    print(f"{whole} whole programs accepted ({trap} of them trap), {never} of them stuck; {stuck} of the others get stuck")
    return bool(differ or never)

if __name__ == "__main__": sys.exit(main())
