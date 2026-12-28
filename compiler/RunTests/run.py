#!/usr/bin/env python3
"""Build and run every program in this folder and compare what its header says.

    // exit: 3              the status, 0 where not given
    // stdout: text         one line of output; several lines, several headers
    // trap: 12             ends by a panic reporting line 12

Set VESTRAC to the compiler; names given as arguments select the tests.
"""
import os
import pathlib
import subprocess
import sys
import tempfile


def main() -> int:
    here = pathlib.Path(__file__).resolve().parent
    vestrac = os.environ.get("VESTRAC", str(here.parent / ".build/debug/vestrac"))
    wanted = sys.argv[1:]
    failed = total = 0
    with tempfile.TemporaryDirectory() as scratch:
        for source in sorted(here.glob("*.vst")):
            if wanted and source.stem not in wanted:
                continue
            total += 1
            status, lines, trap = 0, [], None
            for line in source.read_text().splitlines():
                if line.startswith("// exit:"):
                    status = int(line.split(":", 1)[1])
                elif line.startswith("// stdout:"):
                    lines.append(line.split(":", 1)[1].removeprefix(" "))
                elif line.startswith("// trap:"):
                    trap = int(line.split(":", 1)[1])
            binary = os.path.join(scratch, source.stem)
            built = subprocess.run([vestrac, "build", "-o", binary, str(source)], capture_output=True, text=True)
            if built.returncode != 0:
                print(f"{source.stem}: does not build\n{built.stderr}{built.stdout}")
                failed += 1
                continue
            ran = subprocess.run([binary], capture_output=True, text=True, timeout=20)
            problems = []
            if trap is None:
                if ran.returncode != status:
                    problems.append(f"status {ran.returncode}, expected {status}")
            else:
                said = f"panic at {source.name}:{trap}\n"
                if ran.returncode != -6 or ran.stderr != said:
                    problems.append(f"status {ran.returncode} and {ran.stderr!r}, expected an abort and {said!r}")
            if ran.stdout.splitlines() != lines:
                problems.append(f"output {ran.stdout.splitlines()}\n  expected {lines}")
            if problems:
                failed += 1
                print(f"{source.stem}: " + "\n  ".join(problems))
    print(f"{total - failed} of {total} passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
