#!/usr/bin/env python3
"""Compare the Lean checker with experiments/calculus/core.py on random straight-line programs.

    python3 compare.py [programs]

Both must refuse a program at the same statement, or both accept it. `drop` has no
counterpart in core.py, and `use` is given only to integers and linear values,
because core.py's touch() goes on through a view."""
import pathlib, random, subprocess, sys, tempfile
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "experiments" / "calculus"))
from core import *
from cases import L1, OL

def program(r):
    types, lean, py = [], [], []
    def new(t): types.append(t); return len(types) - 1
    for _ in range(r.randrange(3, 14)):
        views = [i for i, t in enumerate(types) if t[0] == "view"]
        op = r.choice(["int", "lin"] if not types else ["int", "lin"] + ["borrow", "use", "move", "consume"] * 2 + ["reborrow", "via", "via", "copy"] * 3)
        y = r.randrange(len(types)) if types else 0; k = r.choice("rw")
        if op in ("reborrow", "via", "copy"):
            if not views: continue
            y = r.choice(views)
        n = f"v{y}"; how = "read" if k == "r" else "inout"
        if op == "int": x = new(INT); lean.append(f".int {x}"); py.append(("let", f"v{x}", ("int",)))
        elif op == "lin": x = new(St("L")); lean.append(f".lin {x}"); py.append(("let", f"v{x}", L1))
        elif op == "borrow": x = new(View(k, types[y])); lean.append(f".borrow {x} .{k} {y}"); py.append(("let", f"v{x}", ("borrow", k, (n,))))
        elif op == "reborrow": x = new(View(k, types[y][2])); lean.append(f".reborrow {x} .{k} {y}"); py.append(("let", f"v{x}", ("borrow", k, (n, "*"))))
        elif op == "use":
            if types[y][0] == "view": continue
            lean.append(f".use .{k} {y}"); py.append(("eval", ("call", "touch", [(how, (n,))])))
        elif op == "via":
            if types[y][2][0] == "view": continue
            lean.append(f".useVia .{k} {y}"); py.append(("eval", ("call", "touch", [(how, (n, "*"))])))
        elif op == "move": x = new(types[y]); lean.append(f".move {x} {y}"); py.append(("let", f"v{x}", ("move", (n,))))
        elif op == "copy":
            if types[y][1] != "r": continue
            x = new(types[y]); lean.append(f".copy {x} {y}"); py.append(("let", f"v{x}", ("copy", (n,))))
        elif op == "consume":
            if types[y] != St("L"): continue
            lean.append(f".consume {y}"); py.append(("eval", ("call", "touch", [("sink", ("move", (n,)))])))
    return lean, py

def refused_at(py):
    for i in range(1, len(py) + 1):
        try: Checker({}, REPAIRED).check(Fn("main", [], INT, py[:i]), True)
        except Reject: return i
    return 0

count = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
progs = [program(random.Random(s)) for s in range(count)]
text = """import Vestra
open Vestra
def refusedAt (c : Env) (i : Nat) : List Stmt → Nat
  | [] => 0
  | q :: p => match check c q with | some d => refusedAt d (i + 1) p | none => i
def runsFor (s : St) (i : Nat) : List Stmt → Nat
  | [] => 0
  | q :: p => match step s q with | some t => runsFor t (i + 1) p | none => i
def show_ (p : List Stmt) := IO.println s!"{refusedAt .empty 1 p} {runsFor .empty 1 p}"
def main : IO Unit := do
""" + "".join(f"  show_ [{', '.join(l)}]\n" for l, _ in progs)
chunks = [progs[i:i + 250] for i in range(0, len(progs), 250)]
head = text[:text.index("def main")]
out = []
with tempfile.TemporaryDirectory() as tmp:
    for c in chunks:
        f = pathlib.Path(tmp) / "Compare.lean"
        f.write_text(head + "".join(f"#eval show_ [{', '.join(l)}]\n" for l, _ in c))
        p = subprocess.run(["lake", "env", "lean", str(f)], cwd=HERE, capture_output=True, text=True)
        if p.returncode: sys.exit(p.stdout[:2000] + p.stderr[:2000])
        out += [tuple(map(int, l.split()[-2:])) for l in p.stdout.splitlines() if l.strip()]
assert len(out) == len(progs), (len(out), len(progs))
differ = accepted = stuck = 0
for (lean, py), (a, ran) in zip(progs, out):
    b = refused_at(py); accepted += not a; stuck += bool(a and ran)
    if a != b:
        differ += 1
        if differ <= 5: print(f"lean {a}, python {b}: {lean}")
print(f"{len(progs)} programs: {accepted} accepted, {len(progs) - accepted} refused, {stuck} of those also get stuck; the checkers differ on {differ}")
sys.exit(bool(differ))
