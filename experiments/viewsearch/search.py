#!/usr/bin/env python3
"""Search for programs the view checker accepts that read dead or changed
storage (§5.4, §5.6).

    python3 -I experiments/viewsearch/search.py <vestrac> [--keep DIR]

Two families. `store` puts a view of a short-lived local where it outlives the
local. `change` changes an array while a view of it is still read. Every program
returns 0 only if the value read is the one that must be there, so an accepted
program that returns anything else is a hole. Each store path also has a control
that stores back what was there and must be accepted: one that is refused means a
template is wrong, or a legal program is.
"""
import itertools, os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

PRELUDE = """module t
nonescaping struct W { var s: Span[Int] }
nonescaping struct M { var m: MutSpan[Span[Int]] }
nonescaping struct OM { var m: MutSpan[Span[Int]]? }
func clobber() -> Int { var z: [96]Int = [77; 96]; var t = 0; for x in z { t += x }; t }
func id[T](_ x: sink T) -> T { x }
func set(_ x: inout Int, _ v: Int) { x = v }
"""

# How the view to be stored is got from the array `gone`: statements, expression.
SOURCES = {
    "span": ("", "gone.span()"),
    "of": ("", "Span.of(gone)"),
    "slice": ("", "gone.span().slice(from: 0, to: 2)!"),
    "call": ("", "id(gone.span())"),
    "field": ("let w = W(s: gone.span())\n", "w.s"),
    "optional": ("let o: Span[Int]? = gone.span()\n", "o!"),
    "element": ("let e = [gone.span()]\n", "e[0]"),
    "tuple": ("let (p, q) = (gone.span(), 1)\n", "p"),
    "mutspan": ("let ms = gone.mutSpan()\n", "Span.of(ms[0]).slice(from: 0, to: 1)!"),
    "local": ("var v0 = gone.span()\n", "v0"),
}

# How `$V` is stored into the parameter `p`, of type [1]Span[Int].
PATHS = {
    "direct": "p[0] = $V",
    "temp_mutspan": "p.mutSpan()[0] = $V",
    "of_temp": "MutSpan.of(&p[0])[0] = $V",
    "named_mutspan": "var m = p.mutSpan()\nm[0] = $V",
    "slice": "var m = p.mutSpan()\nvar n = m.slice(from: 0, to: 1)\nn![0] = $V",
    "slice_temp": "p.mutSpan().slice(from: 0, to: 1)![0] = $V",
    "split": "var m = p.mutSpan()\nvar (l, r) = m.split(at: 1)\nl[0] = $V",
    "struct": "var w = M(m: p.mutSpan())\nw.m[0] = $V",
    "struct_temp": "M(m: p.mutSpan()).m[0] = $V",
    "opt": "var o: MutSpan[Span[Int]]? = p.mutSpan()\no![0] = $V",
    "opt_struct": "var w = OM(m: p.mutSpan())\nw.m![0] = $V",
    "if_inout": "var o: MutSpan[Span[Int]]? = p.mutSpan()\nif inout x = o { x[0] = $V }",
    "match_inout": "var o: MutSpan[Span[Int]]? = p.mutSpan()\nmatch inout o {\ncase inout x?: x[0] = $V\ncase nil: ()\n}",
    "while_inout": "var o: MutSpan[Span[Int]]? = p.mutSpan()\nwhile inout x = o { x[0] = $V\nbreak }",
    "for": "for inout c in p { c = $V }",
    "for_temp": "for inout c in p.mutSpan() { c = $V }",
    "for_of": "for inout c in MutSpan.of(&p[0]) { c = $V }",
    "for_struct": "for inout c in M(m: p.mutSpan()).m { c = $V }",
    "for_opt": "var o: MutSpan[Span[Int]]? = p.mutSpan()\nfor inout c in o! { c = $V }",
    "for_nested": "var h = [p.mutSpan()]\nfor inout m in h { for inout c in m { c = $V } }",
    "held": "var h = [p.mutSpan()]\nh[0][0] = $V",
    "held_opt": "var h: [1]MutSpan[Span[Int]]? = [nil]\nvar hm = h.mutSpan()\nhm[0] = MutSpan.of(&p[0])\nvar d = h[0].take()!\nd[0] = $V",
}

# The same into a parameter of another shape: its type, how the caller makes it,
# how it is read, and the write.
SHAPES = {
    "one": ("Span[Int]", "var a: Span[Int] = keep.span()", "a[0]", ["p = $V", "var h = [p]\nh[0] = $V\np = h[0]"]),
    "optional": ("Span[Int]?", "var a: Span[Int]? = keep.span()", "a![0]",
                 ["p = $V", "if inout x = p { x = $V }", "match inout p {\ncase inout x?: x = $V\ncase nil: ()\n}",
                  "_ = p.replace($V)", "p.put($V)", "while inout x = p { x = $V\nbreak }"]),
    "field": ("W", "var a = W(s: keep.span())", "a.s[0]", ["p.s = $V", "p = W(s: $V)"]),
    "array": ("[2]Span[Int]", "var a = [keep.span(), keep.span()]", "a[1][0]", ["for inout c in p { c = $V }", "p[1] = $V", "p.mutSpan()[1] = $V"]),
}

# How a view of `a: [4]Int` is read across a change. `$C` is the change.
VIEWS = {
    "let": "let s = a.span()\n$C\ns[0]",
    "of": "let s = Span.of(a)\n$C\ns[0]",
    "slice": "let s = a.span().slice(from: 0, to: 2)!\n$C\ns[0]",
    "struct": "let w = W(s: a.span())\n$C\nw.s[0]",
    "optional": "let o: Span[Int]? = a.span()\n$C\no![0]",
    "if_let": "let o: Span[Int]? = a.span()\nif let v = o { $C\nreturn v[0] }\n0",
    "match": "let o: Span[Int]? = a.span()\nmatch o {\ncase v?: {\n$C\nreturn v[0]\n}\ncase nil: ()\n}\n0",
    "for": "var t = 1\nfor x in a.span() { $C\nif x != 1 && x != 2 && x != 3 && x != 4 { t = x } }\nt",
    "for_slice": "var t = 1\nfor x in a.span().slice(from: 0, to: 4)! { $C\nif x > 4 { t = x } }\nt",
    "for_array": "var h = [a.span()]\nvar t = 0\nfor v in h { $C\nt = v[0] }\nt",
    "generic": "let s = id(a.span())\n$C\ns[0]",
    "tuple": "let (p, q) = (a.span(), 1)\n$C\np[0]",
}

CHANGES = {
    "element": "a[0] = 9",
    "whole": "a = [9, 9, 9, 9]",
    "temp_mutspan": "a.mutSpan()[0] = 9",
    "of_temp": "MutSpan.of(&a)[0] = 9",
    "named": "var m = a.mutSpan()\nm[0] = 9",
    "slice_temp": "a.mutSpan().slice(from: 0, to: 1)![0] = 9",
    "for": "for inout c in a { c = 9 }",
    "for_temp": "for inout c in a.mutSpan() { c = 9 }",
    "opt": "var om: MutSpan[Int]? = a.mutSpan()\nom![0] = 9",
    "if_inout": "var om: MutSpan[Int]? = a.mutSpan()\nif inout x = om { x[0] = 9 }",
    "generic": "set(&a[0], 9)",
    "generic_temp": "set(&a.mutSpan()[0], 9)",
    "op": "a.mutSpan()[0] += 8",
}


OWN = {"one": "p", "optional": "p!", "field": "p.s", "array": "p[0]"}


def programs():
    for (path, write), (source, (before, value)) in itertools.product(PATHS.items(), SOURCES.items()):
        body = before + write.replace("$V", value)
        yield f"store-{path}-{source}", "hole", PRELUDE + f"""func plant(_ p: inout [1]Span[Int]) {{
var gone = [41, 42, 43, 44]
{body}
}}
func main() -> Int32 {{
var keep = [1, 2, 3, 4]
var a = [keep.span()]
plant(&a)
let n = clobber()
if a[0][0] == 1 {{ 0 }} else {{ 9 }}
}}
"""
    for path, write in PATHS.items():
        yield f"store-{path}-control", "control", PRELUDE + f"""func plant(_ p: inout [1]Span[Int]) {{
let own = p[0]
{write.replace("$V", "own")}
}}
func main() -> Int32 {{
var keep = [1, 2, 3, 4]
var a = [keep.span()]
plant(&a)
if a[0][0] == 1 {{ 0 }} else {{ 9 }}
}}
"""
    for shape, (type_, make, read, writes) in SHAPES.items():
        for i, write in enumerate(writes):
            for source, (before, value) in SOURCES.items():
                body = before + write.replace("$V", value)
                yield f"shape-{shape}{i}-{source}", "hole", PRELUDE + f"""func plant(_ p: inout {type_}) {{
var gone = [41, 42, 43, 44]
{body}
}}
func main() -> Int32 {{
var keep = [1, 2, 3, 4]
{make}
plant(&a)
let n = clobber()
if {read} == 1 {{ 0 }} else {{ 9 }}
}}
"""
            yield f"shape-{shape}{i}-control", "control", PRELUDE + f"""func plant(_ p: inout {type_}) {{
let own = {OWN[shape]}
{write.replace("$V", "own")}
}}
func main() -> Int32 {{
var keep = [1, 2, 3, 4]
{make}
plant(&a)
if {read} == 1 {{ 0 }} else {{ 9 }}
}}
"""
    for (view, frame), (change, code) in itertools.product(VIEWS.items(), CHANGES.items()):
        yield f"change-{view}-{change}", "hole", PRELUDE + f"""func f() -> Int {{
var a = [1, 2, 3, 4]
{frame.replace("$C", code)}
}}
func main() -> Int32 {{ if f() == 1 {{ 0 }} else {{ 9 }} }}
"""


def run(compiler, where, program):
    name, kind, text = program
    source = os.path.join(where, name + ".vst")
    binary = os.path.join(where, name)
    with open(source, "w") as out:
        out.write(text)
    env = {k: v for k, v in os.environ.items() if k != "VESTRAC_LOG"}
    env["VESTRAC_MESSAGE_FORMAT"] = "short"
    built = subprocess.run([compiler, "build", "-O0", "-o", binary, source], capture_output=True, text=True, env=env)
    if built.returncode != 0:
        first = next((line for line in built.stderr.splitlines() if "error" in line), built.stderr[:200])
        return name, kind, "refused", first.split(": ", 1)[-1]
    try:
        status = subprocess.run([binary], capture_output=True, timeout=10).returncode
    except subprocess.TimeoutExpired:
        status = "timeout"
    return name, kind, "ran", status


def main():
    compiler = os.path.abspath(sys.argv[1])
    where = sys.argv[sys.argv.index("--keep") + 1] if "--keep" in sys.argv else tempfile.mkdtemp()
    os.makedirs(where, exist_ok=True)
    prelude = run(compiler, where, ("prelude", "control", PRELUDE + "func main() -> Int32 { 0 }\n"))
    if prelude[2:] != ("ran", 0):
        sys.exit(f"the prelude alone does not build and run: {prelude[3]}")
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        results = list(pool.map(lambda p: run(compiler, where, p), programs()))
    holes = [r for r in results if r[2] == "ran" and r[3] != 0]
    refused_controls = [r for r in results if r[1] == "control" and r[2] == "refused"]
    accepted = sum(r[2] == "ran" for r in results)
    print(f"{len(results)} programs, {accepted} accepted, {len(holes)} holes, {len(refused_controls)} controls refused")
    for name, _, _, status in holes:
        print(f"HOLE    {name} (exit {status})")
    for name, _, _, message in refused_controls:
        print(f"CONTROL {name}: {message[:140]}")
    print(f"programs in {where}")
    sys.exit(1 if holes else 0)


if __name__ == "__main__":
    main()
