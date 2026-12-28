#!/usr/bin/env python3
"""Build and run every program in this folder and compare what its header says.

    // exit: 3              the status, 0 where not given
    // stdout: text         one line of output; several lines, several headers
    // trap: 12             ends by a panic reporting line 12
    // probes: large        the frame of this function is touched in steps
    // error: text          does not build, and says this; several, several headers
    // factor: 4            built as a package whose profile has this `stack-factor`
    // debug-only           what it prints depends on `cfg.profile`
    // no-x86_64: why        is not built for `x86_64`

Each program is built and run in both profiles; a `release` build goes through
LLVM's optimization passes. Probes are looked for in the debug build alone.

Where the host can run `x86_64` programs, each is built and run for
`x86_64-macos` too, and `effects/` with them.

Each program is also compiled without an operating system, where it may leave
undefined only what it declares and what SPEC §13 lets the compiler call.

`cabi/` passes values between C and Vestra, on each host architecture that can
run. `boot/` is a program without an operating system for two targets, linked
with the same C; where QEMU is installed it is booted and its serial output
compared. `kernel/` is an `aarch64` kernel whose drivers forbid raw memory,
devices, assembly and C: it takes timer interrupts, and in an optimized build
its typestate and capability wrappers must be the same instructions as the code
that has none.

Where `zig` is installed, a few programs are also built and linked for Linux.
Those are not run: only that they are ELF executables for the machine is seen.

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


RUNTIME_ROUTINES = {"__vestra_on_worker", "__vestra_pause"}


def suspending(ir: str) -> dict:
    """The suspending functions of a module, by name, with their text."""
    groups = set(re.findall(r'^attributes (#\d+) = \{.*"disable-tail-calls"="true".*\}$', ir, re.M))
    found = {}
    for header, group, body in re.findall(r'^(define [^\n]*?(#\d+)[^\n]*\{)\n(.*?)^\}', ir, re.M | re.S):
        if group in groups:
            found[re.search(r'@("[^"]*"|[^"(\s]+)\(', header).group(1).strip('"')] = body
    return found


def calls_only(ir: str, disassembly: str, prefix: str = "") -> list:
    """A suspending function calls nothing that would run on the fiber's stack
    but what suspends (SPEC §12.7, docs/10-fibers.md §4)."""
    functions = suspending(ir)
    if not functions:
        return ["no suspending function to check"]
    problems = []
    for name, body in functions.items():
        for banned in ("llvm.threadlocal.address", "@llvm.memcpy.p0", "@llvm.memmove", "@llvm.memset.p0",
                       "llvm.lifetime", "div i128", "rem i128"):
            if banned in body:
                problems.append(f"`{name}` holds {banned}")
    # A local label does not end the function it is in.
    listed = re.split(r'^[0-9a-f]+ <(?!\.L|LBB|Ltmp|ltmp)(.*)>:\n', disassembly, flags=re.M)
    seen = set()
    allowed = {prefix + name for name in set(functions) | RUNTIME_ROUTINES}
    for name, text in zip(listed[1::2], listed[2::2]):
        if name not in {prefix + f for f in functions}:
            continue
        seen.add(name)
        # A call through a suspending function value is one through a register,
        # and the IR says how many there are: any other call through a value is
        # in a thunk, so a `dyn` or `fn` of the worker's stack shows as one
        # more (§12.7).
        indirect = len(re.findall(r'\bcall [^\n@]*%[\w.]+\(', functions[name[len(prefix):]]))
        through = 0
        targets = set()
        lines = text.splitlines()
        for number, line in enumerate(lines):
            # `auipc` and `jalr` are one call, which a relocation before the
            # pair names.
            if re.search(r'\tjalr\t', line) and any("R_RISCV_CALL" in one for one in lines[max(0, number - 3):number]):
                continue
            found = re.search(r'\t(?:bl|b|jal|j|jalr|callq|jmp)\t[^<]*<([^>]+)>', line)
            if not found:
                if re.search(r'\t(blr|jalr)\t|\tcallq\t\*', line):
                    through += 1
                continue
            # A relocation on the next line names what is called; without one
            # the instruction shows it.
            after = lines[number + 1] if number + 1 < len(lines) else ""
            named = re.search(r'R_\w*(?:CALL|BRANCH|JAL|JUMP|PLT32)\w*\s+(\S+)', after)
            shown = found.group(1).split("+")[0]
            if named:
                # An `x86_64` relocation is from where the instruction ends.
                targets.add(named.group(1).removesuffix("-0x4"))
            elif shown != name and not shown.startswith((".L", "LBB", "Ltmp")):
                targets.add(shown)
        # riscv64 names what an `auipc` and `jalr` call before the pair.
        targets |= set(re.findall(r'R_RISCV_CALL\w*\s+(\S+)', text))
        if through > indirect:
            problems.append(f"`{name}` calls through a register")
        for target in targets - allowed:
            if not target.startswith((".L", "LBB", "Ltmp")):
                problems.append(f"`{name}` calls `{target}`")
    if len(seen) != len(functions):
        problems.append(f"{len(functions) - len(seen)} suspending functions are not in the disassembly")
    return problems


def freestanding(
        vestrac: str, source: pathlib.Path, scratch: str, arch: str = "aarch64", flags=(), factor=None) -> list:
    package = pathlib.Path(scratch, f"free-{arch}{''.join(flags)}-{source.stem}")
    package.mkdir()
    text = source.read_text()
    manifest = MANIFEST.format(name=source.stem).replace("aarch64", arch)
    if factor:
        manifest += "".join(f"\n[profile.{one}]\nstack-factor = {factor}\n" for one in ["debug", "release"])
    (package / "Vestra.toml").write_text(manifest)
    (package / source.name).write_text(text)
    made = package / "out.o"
    built = subprocess.run(
        [vestrac, "build", "--package", str(package), "--target", f"{arch}-freestanding", "--emit-object",
         "--emit-llvm", "-o", str(made), *flags],
        capture_output=True, text=True)
    if built.returncode != 0:
        return [f"does not build without a system\n{built.stderr}{built.stdout}"]
    listed = subprocess.run([LLVM / "llvm-nm", "-u", "-j", made], capture_output=True, text=True, check=True)
    declared = set(re.findall(r'@extern\("C"\)\s+func\s+(\w+)', text))
    allowed = subprocess.run(
        [vestrac, "build", "--runtime-symbols", "--target", f"{arch}-freestanding"],
        capture_output=True, text=True, check=True).stdout.split()
    if not RUNTIME <= set(allowed):
        return [f"`--runtime-symbols` leaves out {RUNTIME - set(allowed)}"]
    extra = sorted(set(listed.stdout.split()) - declared - set(allowed))
    problems = [f"undefined without a system: {', '.join(extra)}"] if extra else []
    if "using Suspend" in text:
        problems += [f"{arch}: {one}" for one in calls_only(built.stdout, disassemble(made, "-r"))]
    return problems


def expanded(disassembly: str) -> list:
    """A `@nofp` function named `nf_`, and the comparisons made for it, copy and
    compare by themselves, in the integer registers (SPEC §12.3)."""
    listed = re.split(r'^(_\S+):\n', disassembly, flags=re.M)
    problems, seen = [], 0
    for name, text in zip(listed[1::2], listed[2::2]):
        if ".nf_" not in name and not name.lstrip("_").startswith("Vcmp."):
            continue
        seen += 1
        if re.search(r'stub for: _mem(cpy|cmp|set|move)', text):
            problems.append(f"`{name}` calls a memory routine")
        if re.search(r'\t(ldr|str|ldp|stp|ldur|stur|movi)\t[qdv]\d', text):
            problems.append(f"`{name}` uses a vector register")
    return problems if seen else ["no `nf_` function is in the disassembly"]


def disassemble(path, *flags) -> str:
    return subprocess.run(
        [LLVM / "llvm-objdump", "-d", "--no-show-raw-insn", *flags, path], capture_output=True, text=True,
        check=True).stdout


MACHINES = {
    "aarch64": ["qemu-system-aarch64", "-machine", "virt", "-cpu", "cortex-a72"],
    "riscv64": ["qemu-system-riscv64", "-machine", "virt", "-bios", "none"],
}
BOOTED = ["hello from Vestra", "table 26", "atomic 82", "copy 64162", "page 4096", "cabi 0", "arithmetic 0", "fiber 1366",
          "bounds 4", "panic boot/boot.vst"]


# What C is compiled with for each target without a system.
FREESTANDING_C = {
    "aarch64": ["--target=aarch64-unknown-none-elf", "-mstrict-align"],
    "riscv64": ["--target=riscv64-unknown-none-elf", "-march=rv64gc", "-mabi=lp64d", "-mcmodel=medany"],
}
# The host's triples, and how to tell that a program of one can run here.
HOSTED = {"aarch64-macos": "arm64-apple-macosx14.0", "x86_64-macos": "x86_64-apple-macosx14.0"}


def crossed(vestrac: str, package: pathlib.Path, scratch: str, target: str, triple: str) -> list:
    stage = pathlib.Path(scratch, "cabi-" + target)
    shutil.copytree(package, stage)
    subprocess.run(["cc", "-target", triple, "-O1", "-c", stage / "checks.c", "-o", stage / "checks.o"], check=True)
    binary = str(stage / "cabi")
    built = subprocess.run(
        [vestrac, "build", "--package", str(stage), "--target", target, "-o", binary], capture_output=True, text=True)
    if built.returncode != 0:
        return [f"does not build\n{built.stderr}{built.stdout}"]
    ran = subprocess.run([binary], capture_output=True, text=True, timeout=20)
    if ran.returncode != 0 or ran.stdout != "0\n":
        return [f"status {ran.returncode}, {ran.stdout!r} values arrived wrong"]
    return []


def booted(vestrac: str, here: pathlib.Path, scratch: str, arch: str) -> list:
    package = pathlib.Path(scratch, "boot-package-" + arch)
    shutil.copytree(here / "boot", package)
    checks = (here / "cabi" / "checks.vst").read_text()
    (package / "checks.vst").write_text(checks.replace("module cabi.checks", "module boot.checks"))
    for other, flags in FREESTANDING_C.items():
        subprocess.run(
            [LLVM / "clang", *flags, "-ffreestanding", "-O1", "-c", here / "cabi" / "checks.c",
             "-o", package / f"checks-{other}.o"], check=True)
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


KERNEL = ["kernel up", "tick 1", "tick 2", "tick 3", "stray 0", "page 4096", "OK", "bounds 4", "panic kernel/kernel.vst"]
# Each wrapper through a driver, and what it must compile to.
UNWRAPPED = {"wrapped_greet": "raw_greet", "wrapped_arm": "raw_arm"}


def instructions(binary: str, name: str) -> list:
    listed = subprocess.run(
        [LLVM / "llvm-objdump", "-d", "--no-show-raw-insn", binary], capture_output=True, text=True, check=True)
    body = re.search(rf"<{name}>:\n(.*?)\n\n", listed.stdout + "\n\n", re.S)
    return [one.split(":", 1)[1].strip() for one in body.group(1).splitlines()] if body else []


def kernel(vestrac: str, here: pathlib.Path, scratch: str) -> list:
    for flags in [(), ("--release",)]:
        image = os.path.join(scratch, "kernel" + "".join(flags))
        built = subprocess.run(
            [vestrac, "build", "--package", str(here / "kernel"), "--target", "aarch64-freestanding", "-o", image,
             *flags], capture_output=True, text=True)
        if built.returncode != 0:
            return [f"{' '.join(flags)} does not link\n{built.stderr}{built.stdout}"]
        command = MACHINES["aarch64"] + ["-display", "none", "-monitor", "none", "-serial", "stdio", "-kernel", image]
        try:
            ran = subprocess.run(command, capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL)
        except subprocess.TimeoutExpired as hung:
            return [f"{' '.join(flags)} did not power off; it wrote {hung.stdout!r}"]
        if ran.stdout.splitlines() != KERNEL:
            return [f"{' '.join(flags)} output {ran.stdout.splitlines()}\n  expected {KERNEL}\n  {ran.stderr}"]
    problems = []
    for wrapped, raw in UNWRAPPED.items():
        through, direct = instructions(image, wrapped), instructions(image, raw)
        if not direct or through != direct:
            problems.append(f"`{wrapped}` is not `{raw}`: {through} against {direct}")
    return problems


def intel(vestrac: str, source: pathlib.Path, scratch: str, expected: tuple) -> list:
    """The program for `x86_64`: run on this machine, and compiled without a
    system."""
    status, lines, trap, factor = expected
    name = source.stem
    package = pathlib.Path(scratch, "intel-" + name)
    package.mkdir()
    (package / source.name).write_text(source.read_text())
    manifest = (
        f'[package]\nname = "{name}"\n\n[modules]\n"{name}" = ["{source.name}"]\n\n[[image]]\nname = "{name}"\n'
        f'kind = "program"\ntargets = ["x86_64-macos"]\nmain = "{name}.main"\npanic = "abort"\n')
    if factor:
        manifest += "".join(f"\n[profile.{one}]\nstack-factor = {factor}\n" for one in ["debug", "release"])
    (package / "Vestra.toml").write_text(manifest)
    binary = str(package / "out")
    problems = []
    for flags in [()] if "// debug-only" in source.read_text() else [(), ("--release",)]:
        built = subprocess.run(
            [vestrac, "build", "--package", str(package), "--target", "x86_64-macos", "-o", binary, *flags],
            capture_output=True, text=True)
        if built.returncode != 0:
            return [f"{' '.join(flags)} does not build\n{built.stderr}{built.stdout}"]
        ran = subprocess.run([binary], capture_output=True, text=True, timeout=60)
        said = None if trap is None else f"panic at {name}/{source.name}:{trap}\n"
        right = ran.returncode == status if trap is None else ran.returncode == -6 and ran.stderr == said
        if not right or ran.stdout.splitlines() != lines:
            problems.append(f"{' '.join(flags)} status {ran.returncode}, {ran.stderr!r}, output {ran.stdout.splitlines()}")
        problems += freestanding(vestrac, source, scratch, "x86_64", flags, factor)
        if "using Suspend" in source.read_text():
            shown = subprocess.run(
                [vestrac, "build", "--package", str(package), "--target", "x86_64-macos", "--emit-llvm", "-o", binary,
                 *flags], capture_output=True, text=True)
            problems += calls_only(shown.stdout, disassemble(binary), "_")
    return problems


def emitted(vestrac: str, source: pathlib.Path, scratch: str) -> list:
    """Each form the backend writes: textual IR, assembly, bitcode and an object."""
    binary = os.path.join(scratch, "emitted")
    built = subprocess.run(
        [vestrac, "build", "-o", binary, "--emit-llvm", "--emit-asm", "--emit-bitcode", str(source)],
        capture_output=True, text=True)
    if built.returncode != 0:
        return [f"does not build\n{built.stderr}"]
    problems = []
    if "define " not in built.stdout:
        problems.append("`--emit-llvm` prints no IR")
    if not os.path.exists(binary + ".s") or ".globl" not in pathlib.Path(binary + ".s").read_text():
        problems.append("`--emit-asm` writes no assembly")
    if not os.path.exists(binary + ".bc") or not pathlib.Path(binary + ".bc").read_bytes().startswith((b"BC", b"\xde\xc0\x17\x0b")):
        problems.append("`--emit-bitcode` writes no bitcode")
    said = [one.split(":", 1)[1].removeprefix(" ") for one in source.read_text().splitlines()
            if one.startswith("// stdout:")]
    for level in ["-O0", "-O1", "-O3", "-Oz"]:
        leveled = subprocess.run([vestrac, "build", "-o", binary, level, str(source)], capture_output=True, text=True)
        if leveled.returncode != 0:
            problems.append(f"{level} does not build\n{leveled.stderr}")
        elif subprocess.run([binary], capture_output=True, text=True, timeout=20).stdout.splitlines() != said:
            problems.append(f"{level} gives other output")
    made = subprocess.run(
        [vestrac, "build", "-o", binary + ".o", "--emit-object", str(source)], capture_output=True, text=True)
    if made.returncode != 0 or not os.path.exists(binary + ".o"):
        problems.append(f"`--emit-object` writes no object\n{made.stderr}")
    return problems


def probed(binary: str, name: str) -> list:
    listed = subprocess.run(
        [LLVM / "llvm-objdump", "-d", "--no-show-raw-insn", binary], capture_output=True, text=True, check=True)
    body = re.search(rf"<[^>]*\.{name}>:\n(.*?)\n\n", listed.stdout + "\n\n", re.S)
    # Each step down is followed by a load before anything else.
    if body and re.search(r"sub\s+sp, sp, [^\n]*\n[^\n]*ldr\s+xzr, \[sp\]", body.group(1)):
        return []
    return [f"the frame of `{name}` is not probed"]


def rejected(vestrac: str, source: pathlib.Path, binary: str, expected: list) -> list:
    built = subprocess.run([vestrac, "build", "-o", binary, str(source)], capture_output=True, text=True)
    if built.returncode != 1:
        return [f"status {built.returncode}, expected it not to build\n{built.stderr}"]
    return [f"does not say {one!r}\n{built.stderr}" for one in expected if one not in built.stderr]


def factored(vestrac: str, source: pathlib.Path, scratch: str, factor: int, lines: list) -> list:
    package = pathlib.Path(scratch, f"factor-{source.stem}")
    package.mkdir()
    name = source.stem
    (package / source.name).write_text(source.read_text())
    (package / "Vestra.toml").write_text(
        f'[package]\nname = "{name}"\n\n[modules]\n"{name}" = ["{source.name}"]\n\n[[image]]\nname = "{name}"\n'
        f'kind = "program"\ntargets = ["aarch64-macos"]\nmain = "{name}.main"\npanic = "abort"\n\n'
        f'[profile.debug]\nstack-factor = {factor}\n')
    binary = str(package / "out")
    built = subprocess.run([vestrac, "build", "--package", str(package), "-o", binary], capture_output=True, text=True)
    if built.returncode != 0:
        return [f"does not build with a factor of {factor}\n{built.stderr}"]
    ran = subprocess.run([binary], capture_output=True, text=True, timeout=20)
    if ran.returncode != 0 or ran.stdout.splitlines() != lines:
        return [f"with a factor of {factor}: status {ran.returncode}, output {ran.stdout.splitlines()}"]
    return []


LINUX = {"x86_64-linux": 62, "aarch64-linux": 183}
# C ABI, fibers, thread-local storage and what LLVM leaves to the C library.
LINKED = ["fiber_worker", "fiber_migrate", "wide"]


def linux(vestrac: str, here: pathlib.Path, scratch: str, target: str) -> list:
    def built(package: pathlib.Path) -> list:
        binary = package / "out"
        made = subprocess.run(
            [vestrac, "build", "--package", str(package), "--target", target, "-o", binary], capture_output=True,
            text=True)
        if made.returncode != 0:
            return [f"{package.name} does not link\n{made.stderr}{made.stdout}"]
        header = binary.read_bytes()[:20]
        if header[:4] != b"\x7fELF" or int.from_bytes(header[18:20], "little") != LINUX[target]:
            return [f"{package.name} is not an ELF file for {target}"]
        return []

    stage = pathlib.Path(scratch, "cabi-" + target)
    shutil.copytree(here / "cabi", stage)
    subprocess.run(
        ["zig", "cc", "-target", target + "-gnu", "-O1",
         "-c", stage / "checks.c", "-o", stage / "checks.o"], check=True)
    problems = built(stage)
    for name in LINKED:
        package = pathlib.Path(scratch, f"{target}-{name}")
        package.mkdir()
        shutil.copy(here / f"{name}.vst", package)
        (package / "Vestra.toml").write_text(
            f'[package]\nname = "{name}"\n\n[modules]\n"{name}" = ["{name}.vst"]\n\n[[image]]\nname = "{name}"\n'
            f'kind = "program"\nmain = "{name}.main"\npanic = "abort"\n')
        problems += built(package)
    return problems


CLIBRARY = """module clib

// Safety: zlib's `zlibVersion` takes nothing and returns a text.
@extern("C") func zlibVersion() -> Ptr[UInt8]

func main() -> Int32 {
    // Safety: the text starts with its major version.
    with RawMemory, Extern { if zlibVersion().load() == 49 { 0 } else { 1 } }
}
"""


def clibrary(vestrac: str, scratch: str) -> list:
    """A library that `c-libraries` names is linked (SPEC §13)."""
    package = pathlib.Path(scratch, "clib")
    package.mkdir()
    (package / "clib.vst").write_text(CLIBRARY)
    (package / "Vestra.toml").write_text(
        '[package]\nname = "clib"\n\n[modules]\n"clib" = ["clib.vst"]\n\n[[image]]\nname = "clib"\n'
        'kind = "program"\nmain = "clib.main"\npanic = "abort"\nc-libraries = ["z"]\n')
    ran = subprocess.run([vestrac, "run", "--package", str(package)], capture_output=True, text=True, timeout=60)
    return [] if ran.returncode == 0 else [f"status {ran.returncode}\n{ran.stderr}"]


def effects(vestrac: str, here: pathlib.Path, scratch: str, driver: pathlib.Path, arch="aarch64") -> list:
    """A program of `conformance/effects` with the `main` of `effects/`, built
    with room for the frames of a debug build."""
    conformance = here.parent.parent / "conformance" / "effects"
    name = driver.stem
    package = pathlib.Path(scratch, f"effects-{arch}-{name}")
    package.mkdir()
    program = (conformance / driver.name).read_text()
    # The driver writes, which the program forbids itself.
    program = "".join(one for one in program.splitlines(True) if not one.startswith("forbid "))
    body = driver.read_text()
    (package / "driver.vst").write_text(program + (here / "effects" / "common.vst").read_text() + body)
    shutil.copy(conformance / "lib" / "fx.vst", package / "fx.vst")
    (package / "Vestra.toml").write_text(
        '[package]\nname = "probe"\n\n[modules]\n"probe.fx" = ["fx.vst"]\n"probe.driver" = ["driver.vst"]\n\n'
        f'[[image]]\nname = "probe"\nkind = "program"\ntargets = ["{arch}-macos"]\nmain = "probe.driver.main"\n'
        'panic = "abort"\n\n[profile.debug]\nstack-factor = 4\n\n[profile.release]\nstack-factor = 4\n')
    binary = str(package / "out")
    lines = [one.split(":", 1)[1].removeprefix(" ") for one in body.splitlines() if one.startswith("// stdout:")]
    for flags in [(), ("--release",)]:
        built = subprocess.run(
            [vestrac, "build", "--package", str(package), "--target", f"{arch}-macos", "-o", binary, *flags],
            capture_output=True, text=True)
        if built.returncode != 0:
            return [f"{' '.join(flags)} does not build\n{built.stderr}{built.stdout}"]
        ran = subprocess.run([binary], capture_output=True, text=True, timeout=20)
        if ran.returncode != 0 or ran.stdout.splitlines() != lines:
            return [f"{' '.join(flags)} status {ran.returncode}, {ran.stderr!r}, output {ran.stdout.splitlines()}\n  expected {lines}"]
    return []


def main() -> int:
    here = pathlib.Path(__file__).resolve().parent
    vestrac = os.environ.get("VESTRAC", str(here.parent / ".build/debug/vestrac"))
    wanted = sys.argv[1:]
    failed = total = 0
    rosetta = subprocess.run(["arch", "-x86_64", "/usr/bin/true"], capture_output=True).returncode == 0
    if not rosetta:
        print("x86_64: skipped, this machine cannot run it")
    with tempfile.TemporaryDirectory() as scratch:
        for source in sorted(here.glob("*.vst")):
            if wanted and source.stem not in wanted:
                continue
            total += 1
            status, lines, trap, probes = 0, [], None, []
            errors, factor = [], None
            for line in source.read_text().splitlines():
                if line.startswith("// exit:"):
                    status = int(line.split(":", 1)[1])
                elif line.startswith("// stdout:"):
                    lines.append(line.split(":", 1)[1].removeprefix(" "))
                elif line.startswith("// probes:"):
                    probes.append(line.split(":", 1)[1].strip())
                elif line.startswith("// trap:"):
                    trap = int(line.split(":", 1)[1])
                elif line.startswith("// error:"):
                    errors.append(line.split(":", 1)[1].strip())
                elif line.startswith("// factor:"):
                    factor = int(line.split(":", 1)[1])
            binary = os.path.join(scratch, source.stem)
            if rosetta and not errors and "// no-x86_64:" not in source.read_text():
                total += 1
                problems = intel(vestrac, source, scratch, (status, lines, trap, factor))
                if problems:
                    failed += 1
                    print(f"x86_64-{source.stem}: " + "\n  ".join(problems))
            if errors:
                problems = rejected(vestrac, source, binary, errors)
                if problems:
                    failed += 1
                    print(f"{source.stem}: " + "\n  ".join(problems))
                continue
            if factor:
                problems = factored(vestrac, source, scratch, factor, lines)
                if problems:
                    failed += 1
                    print(f"{source.stem}: " + "\n  ".join(problems))
                continue
            problems = []
            text = source.read_text()
            profiles = [()] if "// debug-only" in text else [(), ("--release",)]
            for flags in profiles:
                built = subprocess.run(
                    [vestrac, "build", "-o", binary, str(source), *flags], capture_output=True, text=True)
                if built.returncode != 0:
                    problems.append(f"{' '.join(flags)} does not build\n{built.stderr}{built.stdout}")
                    continue
                ran = subprocess.run([binary], capture_output=True, text=True, timeout=20)
                found = []
                if trap is None:
                    if ran.returncode != status:
                        found.append(f"status {ran.returncode}, expected {status}")
                else:
                    said = f"panic at {source.name}:{trap}\n"
                    if ran.returncode != -6 or ran.stderr != said:
                        found.append(f"status {ran.returncode} and {ran.stderr!r}, expected an abort and {said!r}")
                if ran.stdout.splitlines() != lines:
                    found.append(f"output {ran.stdout.splitlines()}\n  expected {lines}")
                if not flags:
                    for name in probes:
                        found += probed(binary, name)
                found += freestanding(vestrac, source, scratch, flags=flags)
                if "func nf_" in text:
                    # `--macho` names what a stub leads to.
                    found += expanded(disassemble(binary, "--macho"))
                if "using Suspend" in text:
                    found += freestanding(vestrac, source, scratch, "riscv64", flags)
                    shown = subprocess.run(
                        [vestrac, "build", "--emit-llvm", "-o", binary, str(source), *flags],
                        capture_output=True, text=True)
                    found += calls_only(shown.stdout, disassemble(binary), "_")
                problems += [f"{' '.join(flags)} {one}" if flags else one for one in found]
            if problems:
                failed += 1
                print(f"{source.stem}: " + "\n  ".join(problems))
        for driver in sorted((here / "effects").glob("F*.vst")):
            if wanted and driver.stem not in wanted and "effects" not in wanted:
                continue
            for arch in ["aarch64"] + (["x86_64"] if rosetta else []):
                total += 1
                problems = effects(vestrac, here, scratch, driver, arch)
                if problems:
                    failed += 1
                    print(f"effects-{arch}-{driver.stem}: " + "\n  ".join(problems))
        for target, triple in HOSTED.items():
            if wanted and "cabi" not in wanted:
                continue
            runs = subprocess.run(["arch", "-" + triple.split("-")[0], "/usr/bin/true"], capture_output=True)
            if runs.returncode != 0:
                print(f"cabi-{target}: skipped, this machine cannot run it")
                continue
            total += 1
            problems = crossed(vestrac, here / "cabi", scratch, target, triple)
            if problems:
                failed += 1
                print(f"cabi-{target}: " + "\n  ".join(problems))
        for arch, machine in MACHINES.items():
            if wanted and "boot" not in wanted:
                continue
            if not (shutil.which(machine[0]) and shutil.which("ld.lld")):
                print(f"boot-{arch}: skipped, {machine[0]} or ld.lld is not installed")
                continue
            total += 1
            problems = booted(vestrac, here, scratch, arch)
            if problems:
                failed += 1
                print(f"boot-{arch}: " + "\n  ".join(problems))
        for target in LINUX:
            if wanted and "linux" not in wanted:
                continue
            if not shutil.which("zig"):
                print(f"{target}: skipped, zig is not installed")
                continue
            total += 1
            problems = linux(vestrac, here, scratch, target)
            if problems:
                failed += 1
                print(f"{target}: " + "\n  ".join(problems))
        if not wanted or "clib" in wanted:
            total += 1
            problems = clibrary(vestrac, scratch)
            if problems:
                failed += 1
                print("clib: " + "\n  ".join(problems))
        if not wanted or "emit" in wanted:
            total += 1
            problems = emitted(vestrac, here / "control.vst", scratch)
            if problems:
                failed += 1
                print("emit: " + "\n  ".join(problems))
        if not wanted or "kernel" in wanted:
            if not (shutil.which(MACHINES["aarch64"][0]) and shutil.which("ld.lld")):
                print("kernel: skipped, qemu-system-aarch64 or ld.lld is not installed")
            else:
                total += 1
                problems = kernel(vestrac, here, scratch)
                if problems:
                    failed += 1
                    print("kernel: " + "\n  ".join(problems))
    print(f"{total - failed} of {total} passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
