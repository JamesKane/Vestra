#!/usr/bin/env python3
"""Run the Vestra conformance cases.

    run.py lint                 check the files themselves; needs no compiler
    run.py selftest             check this runner's judging
    VESTRAC=path run.py check   score a compiler

A line ending `// @bad` or `// @ok` belongs to one variant only. The control
drops the @bad lines; the bad variant drops the @ok lines.

The compiler is called as
    $VESTRAC check --lib model/model.vst --lib model/wire.vst FILE
(programs in effects/ get `--lib effects/lib/fx.vst` instead)
and a rejection counts only if its output contains `[<diagnostic>]` from
expect.tsv. This command line and those tags are this suite's contract; the
specification defines neither.
"""
import csv, os, pathlib, re, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parent


def rows():
    with open(ROOT / "expect.tsv", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def variant(text, drop):
    return "".join(l for l in text.splitlines(True) if not l.rstrip().endswith("// " + drop))


def balance(text):
    code = re.sub(r'"(\\.|[^"\\])*"', '""', text)
    code = re.sub(r"//[^\n]*", "", code)
    stack, pair = [], {")": "(", "]": "[", "}": "{"}
    for ch in code:
        if ch in "([{":
            stack.append(ch)
        elif ch in pair:
            if not stack or stack.pop() != pair[ch]:
                return False
    return not stack


def lint():
    problems = []
    listed = {r["file"] for r in rows()}
    found = {str(p.relative_to(ROOT)) for d in ("cases", "controls", "ways", "extra", "effects")
             for p in (ROOT / d).glob("*.vst")}
    for f in sorted(listed ^ found):
        problems.append(f"{f}: listed in expect.tsv and on disk disagree")
    for r in rows():
        if r["file"] not in found:
            continue
        text = (ROOT / r["file"]).read_text()
        if r["kind"] == "reject" and variant(text, "@bad") == variant(text, "@ok"):
            problems.append(f"{r['id']}: the two variants are identical")
        if r["kind"] == "accept" and ("// @bad" in text or "// @ok" in text):
            problems.append(f"{r['id']}: a control must have no markers")
        for name, drop in (("control", "@bad"), ("bad", "@ok")):
            v = variant(text, drop)
            if not balance(v):
                problems.append(f"{r['id']}: {name} variant has unbalanced brackets")
            if len(re.findall(r"^module ", v, re.M)) != 1:
                problems.append(f"{r['id']}: {name} variant needs exactly one module line")
    for p in sorted([*(ROOT / "model").glob("*.vst"), *(ROOT / "effects" / "lib").glob("*.vst")]):
        if not balance(p.read_text()):
            problems.append(f"{p.name}: unbalanced brackets")
    return problems


def judge(kind, diagnostic, text, compile_):
    """compile_(source) -> (succeeded, output). Returns a verdict word."""
    ok, _ = compile_(variant(text, "@bad"))
    if not ok:
        return "false-positive" if kind == "accept" else "invalid-control"
    if kind == "accept":
        return "pass"
    ok, out = compile_(variant(text, "@ok"))
    if ok:
        return "accepted-mistake"
    return "pass" if f"[{diagnostic}]" in out else "wrong-reason"


def selftest():
    def stub(src):
        if "BROKEN" in src:
            return False, "[no-member]"
        if "MISTAKE" in src:
            return False, "[use-after-move]"
        if "OTHER" in src:
            return False, "[syntax]"
        return True, ""
    table = [
        ("reject", "x\nMISTAKE // @bad\n", "pass"),
        ("reject", "BROKEN\nMISTAKE // @bad\n", "invalid-control"),
        ("reject", "a // @ok\nb // @bad\n", "accepted-mistake"),
        ("reject", "x\nOTHER // @bad\n", "wrong-reason"),
        ("accept", "x\n", "pass"),
        ("accept", "OTHER\n", "false-positive"),
    ]
    failed = [(k, t, want, judge(k, "use-after-move", t, stub))
              for k, t, want in table if judge(k, "use-after-move", t, stub) != want]
    for f in failed:
        print("selftest failed:", f)
    print(f"selftest: {len(table) - len(failed)} of {len(table)}")
    return 1 if failed else 0


def check():
    cc = os.environ.get("VESTRAC")
    if not cc:
        print("VESTRAC is not set: there is no compiler, so nothing is measured.")
        return 2
    model = [a for p in ("model.vst", "wire.vst") for a in ("--lib", str(ROOT / "model" / p))]
    effects = ["--lib", str(ROOT / "effects" / "lib" / "fx.vst")]
    unexpected = 0
    with tempfile.TemporaryDirectory() as tmp:
        def compile_(src, libs):
            path = pathlib.Path(tmp) / "driver.vst"
            path.write_text(src)
            p = subprocess.run([cc, "check", *libs, str(path)], capture_output=True, text=True, timeout=120)
            return p.returncode == 0, p.stdout + p.stderr
        for r in rows():
            libs = effects if r["file"].startswith("effects/") else model
            # A case that imports the standard library is given its files.
            for name in re.findall(r"^import std\.(\w+)", (ROOT / r["file"]).read_text(), re.M):
                libs = libs + ["--lib", str(ROOT.parent / "std" / f"{name}.vst")]
            got = judge(r["kind"], r["diagnostic"], (ROOT / r["file"]).read_text(),
                        lambda src, libs=libs: compile_(src, libs))
            mark = "" if got == r["expect"] else f"   (predicted {r['expect']})"
            unexpected += got != r["expect"]
            print(f"{r['id']:4} {r['port']:14} {got}{mark}")
    return 1 if unexpected else 0


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    if cmd == "lint":
        found = lint()
        print("\n".join(found) if found else f"lint: {len(rows())} programs, no problems")
        sys.exit(1 if found else 0)
    if cmd == "selftest":
        sys.exit(selftest())
    if cmd == "check":
        sys.exit(check())
    print(__doc__)
    sys.exit(2)
