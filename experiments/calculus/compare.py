"""Compares a compiler with the model: python3 compare.py <vestrac> [seeds] [first seed]

Random programs are printed as Vestra and given to both: in turn plain ones, ones about closures,
errors and arrays, and ones that mix errors, temporaries and closures. For each seed there is one that
the model accepts and some that were changed at random, which it often rejects: a statement is deleted,
repeated or moved, or a temporary is lent where a variable was. Exit status: 1 if the compiler accepts
a program that the model rejects, 2 if it only rejects some that the model accepts, else 0.

A program is skipped if it needs what Printer cannot write faithfully, such as a view of a loop's
element as a value, or a temporary lent `inout`; the output counts the reasons. A difference is a
question, not a verdict: the model, this printer or the text may be what is wrong."""
import collections
import copy
import multiprocessing
import os
import random
import re
import subprocess
import sys
import tempfile
from run import *

L, D, X = St("L"), St("D"), St("X")
WORLDS = [[INT, W, R], [W, R, St("P"), INT], [St("C"), INT, R], [View("w", St("S")), St("S"), St("P"), INT], [Opt(L), View("w", Opt(L)), L, INT],
          [Opt(W), View("w", Opt(W)), W, INT], [R, View("w", R), INT], [X, R, View("w", R), INT], [D, Opt(L), L, INT], [St("G"), W, INT],
          [St("U"), INT, W], [St("H"), R, INT], [St("Q"), W, R, INT], [ARENA, W, INT]]
MIXED = [[St("S"), R, V], [St("S"), W, M], [ARENA, W, M], [St("C"), V, R], [St("S"), St("C"), V, R], [St("S"), R, V, F0], [ARENA, W, M, F0]]
KINDS = ("plain", "closures", "errors", "arrays", "mixed")
WORDS = {"let", "assign", "put", "eval", "destructure", "if", "while", "return", "break", "continue", "for", "forsink", "throw", "do", "match"}

class Worlds(random.Random):
    """Where the generator picks the types of a plain program, pick from WORLDS."""
    def choice(self, xs):
        x = super().choice(xs)
        kind = isinstance(x, list) and len(x) > 1 and isinstance(x[0], tuple) and x[0] and x[0][0]
        return super().choice(WORLDS) if kind in ("int", "st", "view", "opt", "cell", "arena", "arr") else x

class Mixed(random.Random):
    """The same for a program about errors that may view what a function was lent."""
    def choice(self, xs): return super().choice(MIXED if xs is ERROR_WORLDS else xs)

def trivial(t):
    """Vestra copies it without a word."""
    return t == INT or t[0] == "view" and t[1] == "r" or t[0] in ("opt", "arr") and t[1][0] != "view" and trivial(t[1]) or t == St("S") \
        or t[0] == "res" and all(trivial(u) for u in (t[1],) + members(t[2]))

class Skip(Exception): pass

class Printer:
    """Prints a program, and follows the types of its variables to do so."""
    paired = None
    def __init__(self, prog):
        self.fns, self.touched, self.helpers, self.n, self.halves = {**BUILTIN, **{f.name: f for f in prog}}, {}, set(), 0, False
        for f in prog:                                      # names that a loop gives to elements: x[0] is x
            self.loopvars = getattr(self, "loopvars", set()) | set(self.loops(f.body))
    def loops(self, x):
        if isinstance(x, (list, tuple)):
            if isinstance(x, tuple) and x and x[0] == "for": yield x[2]
            for y in x: yield from self.loops(y)
    # types
    def t(self, t):
        if t[0] == "fun": return {"": "", "linear": "", "shareable": "@shareable "}[t[3]] + "nonescaping " + ("linear " if t[3] == "linear" else "") + "(" + ", ".join(("" if m == "read" else m + " ") + self.t(u) for m, u in t[1]) + ")" + self.result(t[2])
        if t[0] == "arr": return "[3]" + self.t(t[1])
        if t[0] == "seg": return self.t(t[1])
        if t[0] == "chunks": return f"MutChunks[{self.t(t[1])}]"
        if t[0] == "view": return ("MutSpan[" if t[1] == "w" else "Span[") + self.t(t[2]) + "]"
        if t[0] == "opt": return f"({self.t(t[1])})?" if t[1][0] in ("arr", "fun") else self.t(t[1]) + "?"
        if t[0] == "res": return f"Result[{self.t(t[1])}, {self.t(t[2])}]"
        if t[0] == "set": return " | ".join(map(self.t, t[1]))
        if t[0] == "st":
            return "Two" + str(sorted(n for n in STRUCTS if n.startswith("Two ")).index(t[1])) if t[1].startswith("Two ") else t[1]
        if t[0] == "cell": return "Cell"
        return {"int": "Int", "arena": "Arena"}[t[0]]
    def result(self, t): return (f" throws({self.t(t[2])}) -> {self.t(t[1])}" if t[0] == "res" else f" -> {self.t(t)}")
    def at(self, p):
        if p[0] not in self.env: raise Skip("name")
        try: return type_at(self.env[p[0]], p[1:])[0]
        except Reject: raise Skip("type")
    def typed(self, e):
        k = e[0]
        if k == "int": return INT
        if k in ("nil",): return Opt(e[1])
        if k in ("move", "copy"): return self.at(e[1])
        if k == "borrow": return View(e[1], self.at(e[2]))
        if k == "span": return Slice(e[1], self.at(e[2])[1])
        if k == "array": return Arr(self.typed(e[1][0]))
        if k == "make": return St(e[1])
        if k == "new": return e[1]
        if k == "take": return self.at(e[1])
        if k == "unwrap": return self.typed(e[1])[1]
        if k in ("okay", "fail"): return e[1]
        if k in ("try", "try!"): return self.typed(e[1])[1]
        if k == "try?": return Opt(self.typed(e[1])[1])
        if k == "callv": return self.at(e[1])[2]
        return INT if e[1] == "touch" else self.fns[e[1]].out
    # expressions
    def p(self, p):
        self.at(p); steps = p[1:]
        if p[0] in self.loopvars:
            if steps[:1] != ("*",): raise Skip("a view of a loop's element")
            steps = steps[1:]
        out = p[0]
        for i, s in enumerate(steps):
            if s == "*": out += "" if steps[i + 1:] and steps[i + 1][0] == "@" or not steps[i + 1:] and self.at(p)[0] == "seg" else "[0]"
            elif s[0] in "#@": out += "[somewhere()]" if s[1:] == "?" else f"[{s[1:]}]"
            else: out += "." + s
        return out
    def arg(self, a, want=None, d=1):
        k = a[0]
        if k == "inout": return "&" + self.p(a[1])
        if k == "read": return self.p(a[1])
        if k == "rtemp" and a[1][0] == "move": raise Skip("a move into a temporary")     # reads like a borrow
        if k in ("sink", "rtemp"): return self.e(a[1], d)
        if k == "itemp": raise Skip("itemp")
        _, t, names, body = a; keep = dict(self.env)
        for x, (m, u) in zip(names, t[1]): self.env[x] = u
        ps = ", ".join(x if m == "read" else f"{x}: {m} {self.t(u)}" for x, (m, u) in zip(names, t[1]))
        self.thrown.append(set()); out = "{ " + (ps + " =>" if names else "") + "\n" + self.body(body, d + 1, t[2]) + "    " * d + "}"; self.thrown.pop()
        self.env = keep; return out
    def e(self, e, d=1):
        k = e[0]
        if k == "int": return "1"
        if k == "nil": return "nil"
        if k == "new":
            return "Arena(n: 1)" if e[1] == ARENA else "newCell()"
        if k == "move": return self.p(e[1])
        if k == "copy": return "copy " + self.p(e[1])
        if k == "borrow": return ("MutSpan.of(&" if e[1] == "w" else "Span.of(") + self.p(e[2]) + ")"
        if k == "span" and e[2][-1] == "*" and self.at(e[2])[0] == "seg":
            if e[1] == "w" or self.at(e[2][:-1])[1] == "w": raise Skip("a span of a span")
            return "copy " + self.p(e[2][:-1])
        if k == "span": return self.p(e[2]) + (".mutSpan()" if e[1] == "w" else ".span()")
        if k == "array": return "[" + ", ".join(self.e(x, d) for x in e[1]) + "]"
        if k == "make": return self.t(St(e[1])) + "(" + ", ".join(f"{f}: {self.e(a, d)}" for f, a in zip(STRUCTS[e[1]][0], e[2])) + ")"
        if k == "take": return self.p(e[1]) + ".take()"
        if k == "unwrap": return self.e(e[1], d) + "!"
        if k in ("okay", "fail"): return f"{self.t(e[1])}.{'ok' if k == 'okay' else 'err'}({self.e(e[2], d)})"
        if k == "try": self.thrown[-1] |= set(members(self.typed(e[1])[2]))
        if k in ("try", "try?", "try!"): return f"({k} {self.e(e[1], d)})"
        if k == "callv":
            f = self.p(e[1]); return (f"({f})" if "." in f or "[" in f else f) + "(" + ", ".join(self.arg(a, None, d) for a in e[2]) + ")"
        name, args = e[1], e[2]
        if name in ("whole", "mint", "split"): raise Skip(name)
        if name[:6] in ("split_", "chunks") or name[:5] == "next_":
            # Vestra's split gives a tuple, so only a `let` can build the model's pair from it.
            if name[:6] == "split_" and e is not self.paired: raise Skip("a split not bound by `let`")
            a = args[0]
            if name[:6] == "split_" and not self.halves: raise Skip("a pair from `split` used at once")
            if a[0] != "inout" and a[1][0] == "move": raise Skip("a move into a temporary")
            it = self.p(a[1]) if a[0] == "inout" else self.e(a[1], d)
            return it + {"s": ".split(at: 1)", "c": ".chunks(1)", "n": ".next()"}[name[0]]
        if name == "touch":                                 # any callee at all: generic, except in function values
            sig = []
            for a in args:
                m, t = {"rtemp": "read"}.get(a[0], a[0]), None
                if a[0] == "fn": m, t = "sink" if a[1][3] == "linear" else "read", a[1]
                else: t = self.at(a[1]) if a[0] in ("read", "inout") else self.typed(a[1])
                if t[0] == "set" and m != "sink": raise Skip("an error set lent")
                sig.append((m, f"Result[Int, {self.t(t)}]" if t[0] == "set" else self.t(t) if t[0] == "fun" or a[1][0] == "nil" else ""))
            name = self.touched.setdefault(tuple(sig), f"touch{len(self.touched)}")
            return f"{name}(" + ", ".join(f".err({self.arg(a, None, d)})" if t[:6] == "Result" else self.arg(a, None, d) for a, (_, t) in zip(args, sig)) + ")"
        elif name == "alloc": self.helpers.add("alloc")
        return f"{name}(" + ", ".join(self.arg(a, None, d) for a in args) + ")"
    # statements
    def fresh(self): self.n += 1; return f"t{self.n}"
    def again(self, x, t, i):
        """A pattern's name cannot be assigned to: bind it once more. Gives the pattern's name and the line."""
        self.env[x] = t; y = self.fresh(); return y, f"{i}var {x} = {y}\n"
    def body(self, b, d, ret=None):
        """`ret`: the result, if this is the body of a function, which must not end without one."""
        out = "".join(self.s(s, d) for s in b)
        if ret is not None and ends(b):
            if (ret[1] if ret[0] == "res" else ret) != INT: raise Skip("no result")
            out += "    " * d + "return 1\n"
        return out
    def scope(self, b, d):
        keep = dict(self.env); out = self.body(b, d); self.env = keep; return out
    def s(self, s, d=1):
        i, k = "    " * d, s[0]
        if k == "let":
            self.paired = s[2]
            t = self.typed(s[2]); lent = s[2][0] == "span" and s[2][1] == "r" and s[2][2][-1] == "*" and t != self.at(s[2][2][:-1])
            self.halves = s[2][0] == "call" and s[2][1].startswith("split_")      # its pair is given to `Two`
            e = self.p(s[2][2][:-1]) if lent else self.e(s[2], d); self.env[s[1]] = t; self.halves = False
            if lent: return f"{i}var {s[1]}: {self.t(t)} = {e}\n"         # a `MutSpan` is read as a `Span`
            if s[2][0] == "call" and s[2][1].startswith("split_"):
                l, r = self.fresh(), self.fresh(); return f"{i}let ({l}, {r}) = {e}\n{i}var {s[1]} = {self.t(t)}(l: {l}, r: {r})\n"
            return f"{i}var {s[1]}" + (f": {self.t(t)}" if holds(t, lambda u: u[0] in ("opt", "arr", "res")) else "") + f" = {e}\n"
        if k == "eval":
            e = self.e(s[1], d); return f"{i}{e}\n" if s[1][:2] == ("call", "touch") else f"{i}_ = {e}\n"
        if k == "assign": return f"{i}{self.p(s[1])} = {self.e(s[2], d)}\n"
        if k == "put": return f"{i}{self.p(s[1])}.put({self.e(s[2], d)})\n"
        if k == "destructure":
            t = self.at(s[2]); e = self.p(s[2])
            if t[0] != "st" or t[1] not in STRUCTS: raise Skip("type")
            fs = list(STRUCTS[t[1]][0].items()); pairs = [self.again(x, u, i) for x, (_, u) in zip(s[1], fs)]
            pat = "(" + ", ".join(f"{f}: {y}" for (y, _), (f, _) in zip(pairs, fs)) + ")"
            return f"{i}let {self.t(t)}{pat} = {e}\n" + "".join(l for _, l in pairs)
        if k in ("break", "continue"): return f"{i}{k}\n"
        if k == "throw": self.thrown[-1] |= set(members(self.typed(s[1])))
        if k in ("return", "throw"): return f"{i}{k} {self.e(s[1], d)}\n"
        if k == "do":
            self.thrown.append(set()); out = f"{i}do {{\n" + self.scope(s[1], d + 1) + i + "}"; left = self.thrown.pop()
            for t, x, b in s[2]:
                keep = dict(self.env); y, line = "_", ""
                if x and not t and not left: raise Skip("nothing left to catch")
                if x: y, line = self.again(x, t or Err(left), i + "    "); y = "let " + y
                left -= {t} if t else left
                out += " catch" + (f" {self.t(t)}({y})" if t else f" {y}" if x else "") + " {\n" + line + self.body(b, d + 1) + i + "}"; self.env = keep
            self.thrown[-1] |= left; return out + "\n"
        if k == "match":
            t = self.typed(s[1])
            if t[0] != "res": raise Skip("type")
            out = f"{i}match {'sink ' if s[1][0] == 'move' else ''}{self.e(s[1], d)} {{\n"
            for name, x, b, u in (("ok", s[2], s[3], t[1]), ("err", s[4], s[5], t[2])):
                keep = dict(self.env); y, line = self.again(x, u, i + "        ")
                out += f"{i}    case .{name}(let {y}): {{\n{line}" + self.body(b, d + 2) + f"{i}    }}\n"; self.env = keep
            return out + i + "}\n"
        if k in ("for", "forsink"):
            x, p, b = s[-3], s[-2], s[-1]; u = self.at(p); keep = dict(self.env)
            if u[0] not in ("arr", "seg"): raise Skip("type")
            q = self.p(p[:-1]) if p[-1] == "*" and u[0] == "seg" else self.p(p)
            if k == "for": self.env[x] = View(s[1], u[1]); head, line = ("inout " if s[1] == "w" else "") + f"{x} in {q}", ""
            else: y, line = self.again(x, u[1], i + "    "); head = f"{y} in sink {q}"
            out = f"{i}for {head} {{\n{line}" + self.body(b, d + 1) + i + "}\n"; self.env = keep; return out
        if k == "while": return f"{i}while maybe() {{\n" + self.scope(s[1], d + 1) + i + "}\n"
        c = f"{self.p(s[1][1])} == nil" if s[1] else "maybe()"
        return f"{i}if {c} {{\n" + self.scope(s[2], d + 1) + (f"{i}}} else {{\n" + self.scope(s[3], d + 1) if s[3] else "") + i + "}\n"
    def text(self, prog):
        body = ""
        for f in prog:
            self.env = {x: t for x, _, t in f.params}; self.thrown = [set()]
            if f.bounded: body += "@bounded(" + ", ".join(f"{b}: {x}" for b, x in f.bounded) + ")\n"
            if f.disjoint and any(m != "read" for _, m, _ in f.params): raise Skip("`@disjoint` with a source that is not `read`")
            if f.disjoint: body += "@disjoint\n"
            ps = ", ".join(f"_ {x}: {'' if m == 'read' else m + ' '}{self.t(t)}" for x, m, t in f.params)
            body += f"func {f.name}({ps}){self.result(f.out)} {{\n" + self.body(f.body, 1, f.out) + "}\n"
        head = 'module probe.driver\nforbid RawMemory, Mmio, Asm, Extern\n\nfunc maybe() -> Bool { panic("") }\nfunc somewhere() -> Int { panic("") }\nunique struct Arena {\n    var n: Int\n}\n'
        head += 'linear struct Cell {\n    var v: L?\n}\nfunc newCell() -> Cell { panic("") }\nfunc uncell(_ c: sink Cell) -> L? { panic("") }\nfunc get_mut(_ c: inout Cell) -> MutSpan[L?] { panic("") }\n'
        if "alloc" in self.helpers: head += '@bounded(by: a)\n@disjoint\nfunc alloc(_ a: Arena) -> MutSpan[Int] { panic("") }\n'
        for n, (fields, flag) in STRUCTS.items():
            head += (flag + " " if flag else "") + ("nonescaping " if nonescaping(St(n)) else "") + f"struct {self.t(St(n))} {{\n" + "".join(f"    var {f}: {self.t(t)}\n" for f, t in fields.items()) + "}\n"
        for sig, name in self.touched.items():
            ts = [f"T{j}" for j, (_, t) in enumerate(sig) if not t]
            ps = ", ".join(f"_ p{j}: {'' if m == 'read' else m + ' '}{t or f'T{j}'}" for j, (m, t) in enumerate(sig))
            head += f'func {name}{"[" + ", ".join(ts) + "]" if ts else ""}({ps}) {{ panic("") }}\n'
        return head, body

def ends(b):
    """Control can reach the end of the block."""
    if not b: return True
    s = b[-1]; k = s[0]
    if k in ("return", "throw", "break", "continue"): return False
    if k == "if": return not s[3] or ends(s[2]) or ends(s[3])
    if k == "do": return ends(s[1]) or any(ends(c[2]) for c in s[2])
    if k == "match": return ends(s[3]) or ends(s[5])
    return True

# --- changing a program

def blocks(x):
    """Every list of statements in it."""
    if isinstance(x, list) and x and all(isinstance(s, tuple) and s and s[0] in WORDS for s in x): yield x
    if isinstance(x, (list, tuple)):
        for y in x: yield from blocks(y)
def changed(prog, r):
    p = copy.deepcopy(prog); bs = [b for f in p for b in blocks(f.body)]
    if not bs: return p
    b = r.choice(bs); i = r.randrange(len(b)); k = r.random()
    if k < .4:
        if b[i][0] == "let" and r.random() < .8: i = next((j for j, s in enumerate(b) if s[0] != "let"), i)
        del b[i]
    elif k < .7:
        again = [s for s in b if s[0] in ("assign", "put", "eval")]     # others would only repeat a name
        if again: b.insert(r.randrange(len(b) + 1), copy.deepcopy(r.choice(again)))
    else: j = r.randrange(len(b)); b[i], b[j] = b[j], b[i]
    return p

class Lent(Printer):
    """Finds the variables that are lent, and a value to lend instead of each."""
    def arg(self, a, want=None, d=1):
        if a[0] == "read":
            t, x = self.at(a[1]), None
            if t == INT: x = ("int",)
            if t == ARENA: x = ("new", ARENA)
            if t == St("S"): x = ("make", "S", [("int",), ("int",)])
            if t == St("C"): x = ("make", "C", [("copy", a[1] + ("rest",)), ("int",)])
            if x: self.found.append((id(a), ("rtemp", x)))
        return super().arg(a, want, d)
def lent(prog, r):
    """Lend a temporary where a variable was lent: a view of it must not be used later."""
    prog = copy.deepcopy(prog); c = Lent(prog); c.found = []; c.text(prog)
    if not c.found: return prog
    old, new = r.choice(c.found)
    def go(x):
        if id(x) == old: return new
        if isinstance(x, list): return [go(y) for y in x]
        return tuple(go(y) for y in x) if isinstance(x, tuple) else x
    for f in prog: f.body = go(f.body)
    return prog

class Copies(Printer):
    """The model moves an `Int` or a `Span` where Vestra copies it: rewrites those moves as copies."""
    def e(self, e, d=1):
        if e[0] == "move" and trivial(self.at(e[1])): self.found.append(id(e))
        return super().e(e, d)
    def s(self, s, d=1):
        if s[0] == "destructure" and trivial(self.at(s[2])): self.apart.add(id(s))
        return super().s(s, d)
def as_vestra(prog):
    prog = copy.deepcopy(prog); c = Copies(prog); c.found, c.apart = [], set(); c.text(prog); found = set(c.found)
    def apart(x):                                           # taking a value apart copies it too: take a copy apart
        if id(x) not in c.apart: return [go(x)]
        whole = "whole" + x[1][0]; return [("let", whole, ("copy", x[2])), ("destructure", x[1], (whole,))]
    def go(x):
        if id(x) in found: return ("copy", x[1])
        if isinstance(x, list): x[:] = [z for y in x for z in apart(y)]; return x
        return tuple(go(y) for y in x) if isinstance(x, tuple) else x
    for f in prog: f.body = go(f.body)
    return prog

# --- comparing

def compile_(cc, text):
    with tempfile.NamedTemporaryFile("w", suffix=".vst") as f:
        f.write(text); f.flush()
        p = subprocess.run([cc, "check", f.name], capture_output=True, text=True, timeout=120)
    found = re.search(r"error\[([\w-]+)\]: ([^\n]*)", p.stdout + p.stderr)
    return p.returncode == 0, found.groups() if found else ("", f"exit status {p.returncode}")

def one(job):
    cc, seed = job; out = []
    kind = KINDS[seed % len(KINDS)]; r = random.Random(seed)
    closures = kind == "closures" or kind == "mixed" and r.random() < .5
    rng = {"plain": Worlds, "mixed": Mixed}.get(kind, random.Random)(seed)
    g = Gen(rng, REPAIRED, closures, kind in ("errors", "mixed")); g.temps, g.arrays, g.closures = kind == "mixed", kind == "arrays", closures
    prog = g.program()
    if not prog: return out
    for how in (None, lent, lent, lent, changed) if kind == "mixed" else (None, changed, changed):
        try:
            p = how(prog, r) if how else prog
            p = as_vestra(p); head, body = Printer(p).text(p)
        except Skip as x: out.append((seed, kind, None, str(x), None, None, None)); continue
        w = verdict(p, REPAIRED)
        if w and w.tag in ("type", "scope"): continue       # not a program at all
        if w and w.tag == "no-fixpoint": out.append((seed, kind, None, "the model gave up on a loop", None, None, None)); continue
        ok, why = compile_(cc, head + "\n" + body)
        out.append((seed, kind, str(w) if w else "", w.tag if w else "", ok, why, body))
    return out

def main():
    if len(sys.argv) < 2: print(__doc__); return 2
    cc = os.path.abspath(sys.argv[1]); count = int(sys.argv[2]) if len(sys.argv) > 2 else 2000; start = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    tally, groups, skipped = collections.Counter(), collections.defaultdict(list), collections.Counter(); reasons = collections.Counter()
    with multiprocessing.get_context("fork").Pool() as pool:
        for results in pool.imap(one, ((cc, s) for s in range(start, start + count)), 10):
            for seed, kind, w, tag, ok, why, body in results:
                if w is None: skipped[kind] += 1; reasons[tag] += 1; continue
                tally[kind, not tag, ok] += 1
                if (not tag) != ok: groups[bool(ok), tag or f"{why[0]}: " + re.sub("`[^`]*`", "_", why[1])].append((len(body), seed, kind, w or f"{why[0]}: {why[1]}", body))
    print(f"{'':10}{'both accept':>13}{'both reject':>13}{'only compiler rejects':>23}{'only compiler accepts':>23}{'skipped':>9}")
    for k in KINDS: print(f"{k:10}{tally[k, True, True]:13}{tally[k, False, False]:13}{tally[k, True, False]:23}{tally[k, False, True]:23}{skipped[k]:9}")
    print("skipped for:", ", ".join(f"{why} {n}" for why, n in reasons.most_common()))
    for (ok, tag), xs in sorted(groups.items(), key=lambda g: (not g[0][0], -len(g[1]))):
        n, seed, kind, why, body = min(xs)
        print(f"\n== {'ONLY THE COMPILER ACCEPTS' if ok else 'only the compiler rejects'} [{tag.split(':')[0]}]: {len(xs)}, the shortest from seed {seed} ({kind})\n{'model' if ok else 'compiler'}: {why}\n{body}")
    return 1 if any(ok for ok, _ in groups) else 2 if groups else 0

if __name__ == "__main__": sys.exit(main())
