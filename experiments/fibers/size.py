#!/usr/bin/env python3
"""Stand-in for the compiler's size analysis: sums the frames clang reports for
the suspending chain, and rejects calls from it that no one accounted for."""
import subprocess, sys
CHAIN = ["load_page", "retry", "page_body", "db_user"]
ALLOWED = {"_fib_switch", "_call_on", "_cur", "_worker_sp", "_leaf_format"}
su = {}
for line in open(sys.argv[1]):
    name, size, kind = line.rstrip("\n").split("\t")
    assert kind == "static", line
    su[name.split(":")[-1].removeprefix("split_")] = int(size)
undef = set(subprocess.check_output(["nm", "-u", sys.argv[2]], text=True).split())
if undef - ALLOWED: sys.exit(f"unaccounted calls on the fiber stack: {undef - ALLOWED}")
frames = {f: su[f] for f in CHAIN}
total = sum(frames.values()) + max(160, 16)   # deepest: fib_switch or call_on
print(f"// {frames} + fib_switch 160\nconst unsigned long fiber_need = {total};")
