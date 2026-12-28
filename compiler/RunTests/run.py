#!/usr/bin/env python3
"""Build and run every program in this folder and compare what its header says.

    // exit: 3              the status, 0 where not given
    // stdout: text         one line of output; several lines, several headers
    // trap: 12             ends by a panic reporting line 12
    // probes: large        the frame of this function is touched in steps

Each program is also compiled without an operating system, where it may leave
undefined only what it declares and what SPEC §13 lets the compiler call.

`boot/` is a program without an operating system for two targets. Where QEMU
is installed, it is linked, booted, and its serial output compared.

Set VESTRAC to the compiler; names given as arguments select the tests.
"""
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile


LLVM = pathlib.Path(os.environ.get("LLVM_BIN", "/opt/homebrew/opt/llvm/bin"))
RUNTIME = {"memcpy", "memmove", "memset", "memcmp"}
MANIFEST = """[package]
name = "{name}"

[modules]
"{name}" = ["{name}.vst"]

[[image]]
name = "{name}"
kind = "program"
targets = ["aarch64-freestanding"]
entry = "{name}.main"
panic = "hang"
"""


def freestanding(vestrac: str, source: pathlib.Path, scratch: str) -> list:
    package = pathlib.Path(scratch, "free-" + source.stem)
    package.mkdir()
    text = source.read_text()
    (package / "Vestra.toml").write_text(MANIFEST.format(name=source.stem))
    (package / source.name).write_text(text)
    made = package / "out.o"
    built = subprocess.run(
        [vestrac, "build", "--package", str(package), "--target", "aarch64-freestanding", "--emit-object",
         "-o", str(made)],
        capture_output=True, text=True)
    if built.returncode != 0:
        return [f"does not build without a system\n{built.stderr}{built.stdout}"]
    listed = subprocess.run([LLVM / "llvm-nm", "-u", "-j", made], capture_output=True, text=True, check=True)
    declared = set(re.findall(r'@extern\("C"\)\s+func\s+(\w+)', text))
    extra = sorted(set(listed.stdout.split()) - declared - RUNTIME)
    return [f"undefined without a system: {', '.join(extra)}"] if extra else []


MACHINES = {
    "aarch64": ["qemu-system-aarch64", "-machine", "virt", "-cpu", "cortex-a72"],
    "riscv64": ["qemu-system-riscv64", "-machine", "virt", "-bios", "none"],
}
BOOTED = ["hello from Vestra", "table 26", "atomic 82", "copy 64162", "page 4096", "bounds 4", "panic boot/boot.vst"]


def booted(vestrac: str, package: pathlib.Path, scratch: str, arch: str) -> list:
    image = os.path.join(scratch, f"boot-{arch}")
    built = subprocess.run(
        [vestrac, "build", "--package", str(package), "--target", f"{arch}-freestanding", "-o", image],
        capture_output=True, text=True)
    if built.returncode != 0:
        return [f"does not link\n{built.stderr}{built.stdout}"]
    command = MACHINES[arch] + ["-display", "none", "-monitor", "none", "-serial", "stdio", "-kernel", image]
    try:
        ran = subprocess.run(command, capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL)
    except subprocess.TimeoutExpired as hung:
        return [f"did not power off; it wrote {hung.stdout!r}"]
    if ran.stdout.splitlines() != BOOTED:
        return [f"output {ran.stdout.splitlines()}\n  expected {BOOTED}\n  {ran.stderr}"]
    return []


def probed(binary: str, name: str) -> list:
    listed = subprocess.run(
        [LLVM / "llvm-objdump", "-d", "--no-show-raw-insn", binary], capture_output=True, text=True, check=True)
    body = re.search(rf"<[^>]*\.{name}>:\n(.*?)\n\n", listed.stdout + "\n\n", re.S)
    # Each step down is followed by a load before anything else.
    if body and re.search(r"sub\s+sp, sp, [^\n]*\n[^\n]*ldr\s+xzr, \[sp\]", body.group(1)):
        return []
    return [f"the frame of `{name}` is not probed"]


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
            status, lines, trap, probes = 0, [], None, []
            for line in source.read_text().splitlines():
                if line.startswith("// exit:"):
                    status = int(line.split(":", 1)[1])
                elif line.startswith("// stdout:"):
                    lines.append(line.split(":", 1)[1].removeprefix(" "))
                elif line.startswith("// probes:"):
                    probes.append(line.split(":", 1)[1].strip())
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
            for name in probes:
                problems += probed(binary, name)
            problems += freestanding(vestrac, source, scratch)
            if problems:
                failed += 1
                print(f"{source.stem}: " + "\n  ".join(problems))
        for arch, machine in MACHINES.items():
            if wanted and "boot" not in wanted:
                continue
            if not (shutil.which(machine[0]) and shutil.which("ld.lld")):
                print(f"boot-{arch}: skipped, {machine[0]} or ld.lld is not installed")
                continue
            total += 1
            problems = booted(vestrac, here / "boot", scratch, arch)
            if problems:
                failed += 1
                print(f"boot-{arch}: " + "\n  ".join(problems))
    print(f"{total - failed} of {total} passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
