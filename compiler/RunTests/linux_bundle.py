#!/usr/bin/env python3
"""Build the run tests for Linux, to be run on a Linux machine.

    python3 -I RunTests/linux_bundle.py [OUT]

Writes `OUT` (default `.build/linux-tests`) and `OUT.tar.gz`. Copy the archive
to an x86_64 or aarch64 Linux machine with glibc, unpack it and run
`sh run.sh`, which needs nothing but a shell.

`run.py` says what the headers of a program mean. Not in the bundle: the
programs a build rejects, the C ABI test and the freestanding images.
"""

import os
import pathlib
import shutil
import subprocess
import sys
import tarfile

ARCHES = ["x86_64", "aarch64"]

RUN = """#!/bin/sh
# Runs every program built for this machine and compares what it says.
cd "$(dirname "$0")" || exit 2
arch=$(uname -m)
[ "$arch" = arm64 ] && arch=aarch64
[ -d "$arch" ] || { echo "no programs for $arch"; exit 2; }
ulimit -c 0
passed=0
failed=0
for binary in "$arch"/*.bin; do
    base=${binary%.bin}
    timeout 60 "$binary" > actual.out 2> actual.err
    status=$?
    wrong=
    [ "$status" = "$(cat "$base.status")" ] || wrong="status $status, expected $(cat "$base.status")"
    cmp -s actual.out "$base.out" || wrong="$wrong; output differs from $base.out"
    if [ -f "$base.err" ]; then
        cmp -s actual.err "$base.err" || wrong="$wrong; said $(head -c 200 actual.err)"
    fi
    if [ -z "$wrong" ]; then
        passed=$((passed + 1))
    else
        failed=$((failed + 1))
        echo "FAIL $base: $wrong"
    fi
done
rm -f actual.out actual.err
echo "$passed passed, $failed failed"
[ "$failed" = 0 ]
"""


def headers(text: str) -> tuple:
    status, lines, trap, factor, rejected = 0, [], None, None, False
    for line in text.splitlines():
        if line.startswith("// exit:"):
            status = int(line.split(":", 1)[1])
        elif line.startswith("// stdout:"):
            lines.append(line.split(":", 1)[1].removeprefix(" "))
        elif line.startswith("// trap:"):
            trap = int(line.split(":", 1)[1])
        elif line.startswith("// factor:"):
            factor = int(line.split(":", 1)[1])
        elif line.startswith("// error:"):
            rejected = True
    return status, lines, trap, factor, rejected


def main() -> int:
    here = pathlib.Path(__file__).resolve().parent
    vestrac = os.environ.get("VESTRAC", str(here.parent / ".build/debug/vestrac"))
    out = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else here.parent / ".build/linux-tests").resolve()
    if out.exists() and not (out / "run.sh").exists():
        print(f"{out} exists and is not a bundle: left alone")
        return 2
    shutil.rmtree(out, ignore_errors=True)
    packages = out.with_name(out.name + "-packages")
    shutil.rmtree(packages, ignore_errors=True)
    skipped, made = [], 0

    def build(arch, name, sources, module, main, expected, factors):
        nonlocal made
        status, lines, said = expected
        package = packages / arch / name
        package.mkdir(parents=True)
        for file, text in sources:
            (package / file).write_text(text)
        manifest = f'[package]\nname = "{module}"\n\n[modules]\n'
        if len(sources) == 1:
            manifest += f'"{module}" = ["{sources[0][0]}"]\n'
        else:
            manifest += '"probe.driver" = ["driver.vst"]\n"probe.fx" = ["fx.vst"]\n'
        manifest += (f'\n[[image]]\nname = "{module}"\nkind = "program"\ntargets = ["{arch}-linux"]\n'
                     f'main = "{main}"\npanic = "abort"\n')
        for profile, factor in factors.items():
            manifest += f"\n[profile.{profile}]\nstack-factor = {factor}\n"
        (package / "Vestra.toml").write_text(manifest)
        for profile, flags in [("debug", []), ("release", ["--release"])]:
            if profile == "release" and any("// debug-only" in text for _, text in sources):
                continue
            (out / arch).mkdir(parents=True, exist_ok=True)
            base = out / arch / f"{name}-{profile}"
            built = subprocess.run(
                [vestrac, "build", "--package", str(package), "--target", f"{arch}-linux", "-o", f"{base}.bin", *flags],
                capture_output=True, text=True)
            if built.returncode != 0:
                first = (built.stderr + built.stdout).strip().splitlines()[:1]
                skipped.append(f"{arch} {name} {profile}: {' '.join(first)}")
                continue
            pathlib.Path(f"{base}.status").write_text(f"{status}\n")
            pathlib.Path(f"{base}.out").write_text("".join(one + "\n" for one in lines))
            if said is not None:
                pathlib.Path(f"{base}.err").write_text(said)
            made += 1

    conformance = here.parent.parent / "conformance" / "effects"
    for arch in ARCHES:
        for source in sorted(here.glob("*.vst")):
            text = source.read_text()
            status, lines, trap, factor, rejected = headers(text)
            if rejected or (arch == "x86_64" and "// no-x86_64:" in text):
                continue
            name, said = source.stem, None
            if trap is not None:
                # SIGABRT, as a shell reports it.
                status, said = 134, f"panic at {name}/{source.name}:{trap}\n"
            factors = {"debug": factor, "release": factor} if factor else {}
            build(arch, name, [(source.name, text)], name, f"{name}.main", (status, lines, said), factors)
        for driver in sorted((here / "effects").glob("F*.vst")):
            program = (conformance / driver.name).read_text()
            program = "".join(one for one in program.splitlines(True) if not one.startswith("forbid "))
            body = driver.read_text()
            sources = [("driver.vst", program + (here / "effects" / "common.vst").read_text() + body),
                       ("fx.vst", (conformance / "lib" / "fx.vst").read_text())]
            build(arch, f"effects-{driver.stem}", sources, "probe", "probe.driver.main",
                  (0, headers(body)[1], None), {"debug": 4})
    shutil.rmtree(packages)
    (out / "run.sh").write_text(RUN)
    (out / "skipped.txt").write_text("".join(one + "\n" for one in skipped))
    with tarfile.open(f"{out}.tar.gz", "w:gz") as archive:
        archive.add(out, arcname=out.name)
    print(f"{made} programs in {out}.tar.gz; {len(skipped)} did not build (skipped.txt)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
