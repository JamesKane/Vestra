"""Compares a compiler with the model: python3 compare.py <vestrac> [seeds] [first seed]

Random programs are printed as Vestra and given to both. For each seed there is one that the model
accepts and two that were changed at random, which it often rejects. Exit status: 1 if the compiler
accepts a program that the model rejects, 2 if it only rejects some that the model accepts, else 0.

Covered: structs, views, optional slots, linear and unique values, calls, branches and loops.
Not covered: closures, errors, arrays, arenas and cells. A difference is a question, not a verdict:
the model, this printer or the text may be what is wrong."""
import collections
import copy
import multiprocessing
import os
import random
import re
import subprocess
import sys
import tempfile
import core
from run import *

L, D, X = St("L"), St("D"), St("X")
WORLDS = [[INT, W, R], [W, R, St("P"), INT], [St("C"), INT, R], [View("w", St("S")), St("S"), St("P"), INT], [Opt(L), View("w", Opt(L)), L, INT],
          [Opt(W), View("w", Opt(W)), W, INT], [R, View("w", R), INT], [X, R, View("w", R), INT], [D, Opt(L), L, INT], [St("G"), W, INT],
          [St("U"), INT, W], [St("H"), R, INT], [St("Q"), W, R, INT]]
PRINTED = ("S", "L", "U", "P", "Q", "C", "G", "H", "X", "D", "E")
SKIPPED = {"arena", "cell", "fun", "chunks", "arr", "seg", "try", "try?", "try!", "fn", "itemp", "callv", "split", "mint", "whole", "uncell",
           "match", "destructure", "unwrap", "do", "throw", "res"}

class Worlds(random.Random):
    """Where the generator picks the types of a program, pick from WORLDS."""
    def choice(self, xs):
        x = super().choice(xs)
        kind = isinstance(x, list) and len(x) > 1 and isinstance(x[0], tuple) and x[0] and x[0][0]
        return super().choice(WORLDS) if kind in ("int", "st", "view", "opt", "cell", "arena", "arr") else x

def atoms(x):
    if isinstance(x, (list, tuple)):
        for y in x: yield from atoms(y)
    else: yield x
def printable(prog): return not any(a in SKIPPED or isinstance(a, str) and "?" in a and a != "try?" for f in prog for a in atoms([f.params, f.ret, f.body])) and not any(f.throws for f in prog)

# --- printing: what core.show leaves out, since it is meant for people

class Printer:
    def __init__(self, prog):
        self.rets, self.touched = {f.name: f.ret for f in prog}, set()
        self.old_e, self.old_s = core.show_e, core.show_s
    def expr(self, e):
        if e[0] == "call" and e[1] == "touch":              # any callee at all: one that is generic in everything
            modes = "".join({"read": "r", "rtemp": "r", "sink": "s", "inout": "i"}[a[0]] for a in e[2])
            self.touched.add(modes); return f"touch_{modes}" + self.old_e(("call", "", e[2]))
        return self.old_e(e)
    def stmt(self, s, d=1):
        i = "    " * d
        if s[0] == "let" and s[2][0] == "nil": return f"{i}var {s[1]}: {show_t(s[2][1])}? = nil\n"
        if s[0] == "return" and self.unit: return ("" if s[1] == ("int",) else f"{i}_ = {self.expr(s[1])}\n") + f"{i}return\n"
        if s[0] == "eval" and s[1][0] == "call" and self.rets.get(s[1][1], INT) != INT: return f"{i}_ = {self.expr(s[1])}\n"
        return self.old_s(s, d)
    def text(self, prog):
        core.show_e, core.show_s, body = self.expr, self.stmt, ""
        try:
            for f in prog: self.unit = f.ret == INT; body += core.show([f])
        finally: core.show_e, core.show_s = self.old_e, self.old_s
        head = 'module probe.driver\nforbid RawMemory, Mmio, Asm, Extern\n\nfunc maybe() -> Bool { panic("") }\n'
        for n in PRINTED:
            fields, flag = STRUCTS[n]
            words = (flag + " " if flag else "") + ("nonescaping " if nonescaping(St(n)) else "")
            head += f"{words}struct {n} {{\n" + "".join(f"    var {f}: {show_t(t)}\n" for f, t in fields.items()) + "}\n"
        for modes in sorted(self.touched):
            ts = "ABCDEFGHIJKLMNOP"[:len(modes)]
            ps = ", ".join(f"_ p{j}: {dict(r='', s='sink ', i='inout ')[m]}{t}" for j, (m, t) in enumerate(zip(modes, ts)))
            head += f'func touch_{modes}[{", ".join(ts)}]({ps}) {{ panic("") }}\n'
        return head, body

# --- changing a program

def blocks(b):
    yield b
    for s in b:
        if s[0] in ("if", "while"):
            for x in s[1:]:
                if isinstance(x, list): yield from blocks(x)
def changed(prog, r):
    p = copy.deepcopy(prog); bs = [b for f in p for b in blocks(f.body) if b]
    if not bs: return p
    b = r.choice(bs); i = r.randrange(len(b)); k = r.random()
    if k < .4: del b[i]
    elif k < .7:
        again = [s for s in b if s[0] != "let"]             # a repeated `let` would only repeat a name
        if again: b.insert(r.randrange(len(b) + 1), copy.deepcopy(r.choice(again)))
    else: j = r.randrange(len(b)); b[i], b[j] = b[j], b[i]
    return p

def moves(x, at=()):
    if isinstance(x, tuple) and len(x) == 2 and x[0] == "move" and isinstance(x[1], tuple): yield at
    elif isinstance(x, (list, tuple)):
        for i, y in enumerate(x): yield from moves(y, at + (i,))
def get(x, at):
    for i in at: x = x[i]
    return x
def put(x, at, v):
    if not at: return v
    y = list(x); y[at[0]] = put(y[at[0]], at[1:], v); return type(x)(y)
def as_vestra(prog):
    """The model moves an `Int` or a `Span` where Vestra copies it."""
    prog = copy.deepcopy(prog)
    for f in prog:
        for at in list(moves(f.body)):
            old = f.body; f.body = put(old, at, ("copy", get(old, at)[1])); w = verdict(prog, REPAIRED)
            if w and "copy" in w.tag: f.body = old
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
    g = Gen(Worlds(seed), REPAIRED, False, False); g.temps = g.arrays = False; prog = g.program()
    if not prog or not printable(prog): return out
    r = random.Random(seed)
    for p in [prog] + [changed(prog, r) for _ in range(2)]:
        w = verdict(p, REPAIRED)
        if w and w.tag in ("type", "scope"): continue       # not a program at all
        head, body = Printer(p).text(p); ok, why = compile_(cc, head + "\n" + body)
        if ok and w:
            w = verdict(as_vestra(p), REPAIRED)
            if w and w.tag in ("type", "scope"): continue
        out.append((seed, str(w) if w else "", w.tag if w else "", ok, why, body))
    return out

def main():
    if len(sys.argv) < 2: print(__doc__); return 2
    cc = os.path.abspath(sys.argv[1]); count = int(sys.argv[2]) if len(sys.argv) > 2 else 2000; start = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    tally, groups = collections.Counter(), collections.defaultdict(list)
    with multiprocessing.get_context("fork").Pool() as pool:
        for results in pool.imap(one, ((cc, s) for s in range(start, start + count)), 10):
            for seed, w, tag, ok, why, body in results:
                tally[not tag, ok] += 1
                if (not tag) != ok: groups[bool(ok), tag or why[0]].append((len(body), seed, w or f"{why[0]}: {why[1]}", body))
    print(f"both accept {tally[True, True]}, both reject {tally[False, False]}, only the compiler rejects {tally[True, False]}, only the compiler accepts {tally[False, True]}")
    for (ok, tag), xs in sorted(groups.items(), key=lambda g: (not g[0][0], -len(g[1]))):
        n, seed, why, body = min(xs)
        print(f"\n== {'ONLY THE COMPILER ACCEPTS' if ok else 'only the compiler rejects'} [{tag}]: {len(xs)}, the shortest from seed {seed}\n{'model' if ok else 'compiler'}: {why}\n{body}")
    return 1 if tally[False, True] else 2 if tally[True, False] else 0

if __name__ == "__main__": sys.exit(main())
