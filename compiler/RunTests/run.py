#!/usr/bin/env python3
"""Build and run every program in this folder and compare what its header says.

    // exit: 3              the status, 0 where not given
    // args: one two        what a program in `std/` is run with, split at spaces
    // stdout: text         one line of output; several lines, several headers
    // trap: 12             ends by a panic reporting line 12
    // probes: large        the frame of this function is touched in steps
    // error: text          does not build, and says this; several, several headers
    // factor: 4            built as a package whose profile has this `stack-factor`
    // debug-only           what it prints depends on `cfg.profile`
    // floor                what §12.7 counts decides it: run at `-O1` too, and
    //                      where it does not build, not in `release` either
    // no-x86_64: why        is not built for `x86_64`

Each program is built and run in both profiles; a `release` build goes through
LLVM's optimization passes. Probes are looked for in the debug build alone.

Where the host can run `x86_64` programs, each is built and run for
`x86_64-macos` too, and `effects/` with them.

Each program is also compiled without an operating system, in both profiles and
with `-Oz`, where it may leave undefined only what it declares and what SPEC §13
lets the compiler call.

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
import platform
import re
import shutil
import subprocess
import sys
import tempfile


def _find_llvm() -> pathlib.Path:
    if env := os.environ.get("LLVM_BIN"):
        return pathlib.Path(env)
    candidates = [
        pathlib.Path("/opt/homebrew/opt/llvm/bin"),
        pathlib.Path("/usr/local/opt/llvm/bin"),
    ]
    for tool in ("llvm-size", "llvm-objdump"):
        if found := shutil.which(tool):
            candidates.append(pathlib.Path(found).resolve().parent)
    candidates.append(pathlib.Path("/usr/bin"))
    for candidate in candidates:
        if all((candidate / t).exists() for t in ("llvm-objdump", "llvm-size", "llvm-nm")):
            return candidate
    return pathlib.Path("/usr/bin")


LLVM = _find_llvm()
HOST_OS = "macos" if sys.platform == "darwin" else "linux" if sys.platform.startswith("linux") else sys.platform
HOST_ARCH = {"arm64": "aarch64", "aarch64": "aarch64", "x86_64": "x86_64", "amd64": "x86_64"}.get(
    platform.machine(), platform.machine())
HOST_TARGET = f"{HOST_ARCH}-{HOST_OS}"
RUNTIME = {"memcpy", "memmove", "memset", "memcmp"}
MANIFEST = """[package]
name = "{name}"

[modules]
"{name}" = ["{name}.vst"]

[[image]]
name = "{name}"
kind = "program"
targets = ["aarch64-freestanding"]
entry = "_start"
panic = "hang"
"""


def freestanding(
        vestrac: str, source: pathlib.Path, scratch: str, arch: str = "aarch64", flags=(), factor=None) -> list:
    package = pathlib.Path(scratch, f"free-{arch}{''.join(flags)}-{source.stem}")
    package.mkdir()
    text = source.read_text()
    # A real entry: without one an optimized build keeps next to nothing.
    if re.search(r'^func main\(', text, re.M):
        text += '\n@symbol("_start") func vestraTestStart() { _ = main() }\n'
    manifest = MANIFEST.format(name=source.stem).replace("aarch64", arch)
    if factor:
        manifest += "".join(f"\n[profile.{one}]\nstack-factor = {factor}\n" for one in ["debug", "release"])
    (package / "Vestra.toml").write_text(manifest)
    (package / source.name).write_text(text)
    made = package / "out.o"
    built = subprocess.run(
        [vestrac, "build", "--package", str(package), "--target", f"{arch}-freestanding", "--emit-object",
         "-o", str(made), *flags],
        capture_output=True, text=True)
    if built.returncode != 0:
        return [f"does not build without a system\n{built.stderr}{built.stdout}"]
    # The object supplies the runtime symbols itself, weakly (§13).
    defined = subprocess.run(
        [LLVM / "llvm-nm", "--defined-only", "-j", made], capture_output=True, text=True, check=True).stdout.split()
    missing = {one for one in RUNTIME if one not in defined}
    if missing:
        return [f"{arch}: `--emit-object` leaves out {missing}"]
    listed = subprocess.run([LLVM / "llvm-nm", "-u", "-j", made], capture_output=True, text=True, check=True)
    declared = set(re.findall(r'@extern\("C"\)\s+func\s+(\w+)', text))
    allowed = subprocess.run(
        [vestrac, "build", "--runtime-symbols", "--target", f"{arch}-freestanding"],
        capture_output=True, text=True, check=True).stdout.split()
    if not RUNTIME <= set(allowed):
        return [f"`--runtime-symbols` leaves out {RUNTIME - set(allowed)}"]
    extra = sorted(set(listed.stdout.split()) - declared - set(allowed))
    return [f"{arch}: undefined without a system: {', '.join(extra)}"] if extra else []


def rolled(vestrac: str, source: pathlib.Path, scratch: str, most: int) -> list:
    """With no `memset` to make of them and no vector register, the loops that
    fill a repeat literal stay loops: the whole object is small."""
    problems = []
    for arch in ["aarch64", "x86_64"]:
        package = pathlib.Path(scratch, f"rolled-{arch}-{source.stem}")
        package.mkdir()
        text = source.read_text() + '\n@symbol("_start") func vestraTestStart() { _ = main() }\n'
        manifest = MANIFEST.format(name=source.stem).replace("aarch64", arch) + "\n[build]\nnofp = true\n"
        (package / "Vestra.toml").write_text(manifest)
        (package / source.name).write_text(text)
        made = package / "out.o"
        built = subprocess.run(
            [vestrac, "build", "--package", str(package), "--target", f"{arch}-freestanding", "--release",
             "--emit-object", "-o", str(made)], capture_output=True, text=True)
        if built.returncode != 0:
            return [f"{arch}: does not build with `nofp`\n{built.stderr}{built.stdout}"]
        sized = subprocess.run([LLVM / "llvm-size", made], capture_output=True, text=True, check=True)
        size = int(sized.stdout.splitlines()[1].split()[0])
        if size > most:
            problems.append(f"{arch}: {size} bytes of code with `nofp`, expected at most {most}")
    return problems


def expanded(disassembly: str) -> list:
    """A `@nofp` function named `nf_`, and the comparisons made for it, copy and
    compare by themselves, in the integer registers (SPEC §12.3)."""
    if HOST_OS == "macos":
        listed = re.split(r'^(_\S+):\n', disassembly, flags=re.M)
    else:
        listed = re.split(r'^[0-9a-f]+ <(\S+)>:\n', disassembly, flags=re.M)
    problems, seen = [], 0
    for name, text in zip(listed[1::2], listed[2::2]):
        if ".nf_" not in name and not name.lstrip("_").startswith("Vcmp."):
            continue
        seen += 1
        if re.search(r'(?:stub for: _|<_?)mem(cpy|cmp|set|move)(?:@plt)?', text):
            problems.append(f"`{name}` calls a memory routine")
        if re.search(r'\t(ldr|str|ldp|stp|ldur|stur|movi)\t[qdv]\d|%[xyz]mm\d', text):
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
HOSTED = (
    {"aarch64-macos": "arm64-apple-macosx14.0", "x86_64-macos": "x86_64-apple-macosx14.0"}
    if HOST_OS == "macos"
    else {HOST_TARGET: f"{HOST_ARCH}-unknown-linux-gnu"}
)


def can_run(target: str) -> bool:
    if HOST_OS == "macos":
        arch = target.split("-")[0].replace("aarch64", "arm64")  # what `arch` calls it
        return target.endswith("-macos") and subprocess.run(
            ["arch", "-" + arch, "/usr/bin/true"], capture_output=True).returncode == 0
    return target == HOST_TARGET


def crossed(vestrac: str, package: pathlib.Path, scratch: str, target: str, triple: str) -> list:
    stage = pathlib.Path(scratch, "cabi-" + target)
    shutil.copytree(package, stage)
    if HOST_OS == "macos":
        subprocess.run(["cc", "-target", triple, "-O1", "-c", stage / "checks.c", "-o", stage / "checks.o"], check=True)
    else:
        subprocess.run(["cc", "-O1", "-c", stage / "checks.c", "-o", stage / "checks.o"], check=True)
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


PIE = ["two", "dyn 911", "fiber 1366", "kept 5", "cfn 42", "kakbkckdpapb", "applied 1", "second", "kept 6", "fn 42",
       "zero one two three four five six many ", "first", "bounds 6", "panic pie/pie.vst"]
# Where each machine is given the flat image, which was linked at 0.
LOADED = {"aarch64": "0x40350000", "riscv64": "0x80350000"}
# What each refused `pie` package is told, by what is put into it.
REFUSED = {
    "weak": ('@extern("C") @weak static gone: UInt8\n', "", "`@weak`"),
    "moved": ("", "linker-script = \"moved.ld\"\n", "linked at address 0"),
    "no-records": ("", "linker-script = \"bare.ld\"\n", "undefined hidden symbol: __vestra_rela_start"),
    "absolute": ("// Safety: a word that cannot be relocated, to be refused.\nasm { \".data\\n.quad kmain\\n.text\" }\n@extern(\"C\") @section(\".text.x\") func abs() "
                 "using Asm {\n    // Safety: never called.\n    with Asm { asm { \"movz x0, #:abs_g0:kmain\" } }\n}\n",
                 "", "R_AARCH64"),
}


def pie(vestrac: str, here: pathlib.Path, scratch: str, arch: str) -> list:
    """Boots `pie/` away from where it was linked, in debug and release."""
    for flags in [(), ("--release",)]:
        image = os.path.join(scratch, f"pie-{arch}" + "".join(flags))
        built = subprocess.run(
            [vestrac, "build", "--package", str(here / "pie"), "--target", f"{arch}-freestanding", "--relocations",
             "-o", image, *flags], capture_output=True, text=True)
        if built.returncode != 0:
            return [f"{' '.join(flags)} does not link\n{built.stderr}{built.stdout}"]
        # The two words of `NAMES`: the compiler makes none of its own.
        if len(built.stdout.splitlines()) != 2:
            return [f"{' '.join(flags)} records {built.stdout.splitlines()}, expected 2"]
        table = subprocess.run([LLVM / "llvm-readelf", "-sW", image], capture_output=True, text=True, check=True)
        seen = {fields[-1]: fields[5] for fields in map(str.split, table.stdout.splitlines())
                if len(fields) == 8 and fields[-1].startswith("seen_")}
        wanted = {"seen_default": "DEFAULT", "seen_protected": "PROTECTED", "seen_unsaid": "HIDDEN"}
        if seen != wanted:
            return [f"{' '.join(flags)} has visibility {seen}, expected {wanted}"]
        subprocess.run([LLVM / "llvm-objcopy", "-O", "binary", image, image + ".bin"], check=True)
        at = LOADED[arch]
        command = MACHINES[arch] + [
            "-display", "none", "-monitor", "none", "-serial", "stdio",
            "-device", f"loader,file={image}.bin,addr={at},force-raw=on", "-device", f"loader,addr={at},cpu-num=0"]
        try:
            ran = subprocess.run(command, capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL)
        except subprocess.TimeoutExpired as hung:
            return [f"{' '.join(flags)} did not power off; it wrote {hung.stdout!r}"]
        if ran.stdout.splitlines() != PIE:
            return [f"{' '.join(flags)} output {ran.stdout.splitlines()}\n  expected {PIE}\n  {ran.stderr}"]
    return []


def pie_refused(vestrac: str, here: pathlib.Path, scratch: str) -> list:
    problems = []
    for name, (source, image, message) in REFUSED.items():
        package = pathlib.Path(scratch, "pie-" + name)
        shutil.copytree(here / "pie", package)
        with (package / "pie.vst").open("a") as out:
            out.write(source)
        with (package / "Vestra.toml").open("a") as out:
            out.write(image)
        (package / "moved.ld").write_text(
            "SECTIONS { . = 0x1000; __vestra_image_start = .; .text : { *(.text*) } "
            ".rela.dyn : { __vestra_rela_start = .; *(.rela*) __vestra_rela_end = .; } }\n")
        (package / "bare.ld").write_text("SECTIONS { . = 0; .text : { *(.text*) } }\n")
        built = subprocess.run(
            [vestrac, "build", "--package", str(package), "--target", "aarch64-freestanding", "-o",
             str(package / "image")], capture_output=True, text=True)
        if built.returncode == 0 or message not in built.stderr + built.stdout:
            problems.append(f"{name}: expected {message!r}, got status {built.returncode}\n{built.stderr}{built.stdout}")
    return problems


# What `system/` writes: the image of a system (§13.3), and a program that
# stands alone beside it. Each machine, and where it is given the flat image.
SYSTEM = {
    "root": ["dyn 9", "applied 1", "answer 42", "step 42", "calls 1", "method 1", "function 2", "mine 3", "direct 4",
             "greeting", "same 1", "missing 0", "late 7", "strong 5"],
    "alone": ["alone 1", "two"],
}
SYSTEM_MACHINES = {
    "aarch64": (MACHINES["aarch64"], "0x40350000"),
    "x86_64": (["qemu-system-x86_64", "-machine", "q35", "-nic", "none"], "0x1350000"),
}
# All that the image of the system exports.
SYSTEM_EXPORTS = {
    "_Vbase.Tally.mark", "_Vbase.line", "_Vbase.own", "_Vbase.powerOff", "_Vbase.put", "_Vbase.start.bias", "_Vbase.start.relocate",
    "_Vbase.text", "_Vbase:Tally.mark", "_Vbase.Tally.LATE", "_Vbase:core.Int.next", "_Vbase:core.UInt.next", "_Vbase:core.Same?{base}.kind", "_Vbase:core.Same?{base.Tally}.kind", "shared", "shared_word", "_Vroot.CALLS", "_Vroot.GREETING", "_Vroot.answer", "_Vroot:Counter.area",
    "_Vroot:Counter.step", "_Vroot:base.Tally.mine"}


def system_image(image: str, exports: set) -> list:
    """What a system needs of an image that it maps, read from its headers."""
    read = subprocess.run([LLVM / "llvm-readelf", "-lW", "--dyn-syms", "-d", image], capture_output=True, text=True, check=True)
    fields = [line.split() for line in read.stdout.splitlines()]
    found = {one[-1] for one in fields if len(one) == 8 and one[4] == "GLOBAL"}
    problems = [] if found == exports else [f"exports {sorted(found ^ exports)} more or less than expected"]
    if "NEEDED" in read.stdout or "INTERP" in read.stdout:
        problems.append("names another image")
    pages = {}
    for one in fields:
        if one and one[0] == "LOAD":
            rights = "".join(one[6:-1])
            if "W" in rights and "E" in rights:
                problems.append("has a segment that is writable and executable")
            first, size = int(one[2], 16), int(one[5], 16)
            for page in range(first // 4096, (first + size + 4095) // 4096):
                if pages.setdefault(page, rights) != rights:
                    problems.append(f"page {page} has two rights")
    return problems


def system(vestrac: str, here: pathlib.Path, scratch: str, arch: str) -> list:
    """Boots the images of `system/` away from where they were linked."""
    machine, at = SYSTEM_MACHINES[arch]
    start = ["-device", f"loader,addr={at},cpu-num=0"]
    if arch == "x86_64":
        stub = os.path.join(scratch, "system-stub")
        subprocess.run([LLVM / "clang", "--target=i386-none-elf", "-c", here / "system/stub.s", "-o", stub + ".o"], check=True)
        subprocess.run(["ld.lld", "-m", "elf_i386", "--image-base=0x100000", "-e", "stub", stub + ".o", "-o", stub], check=True)
        start = ["-kernel", stub]
    for name, expected in SYSTEM.items():
        for flags in [(), ("--release",)]:
            what = f"{name} {' '.join(flags)}"
            image = os.path.join(scratch, f"system-{name}-{arch}" + "".join(flags))
            built = subprocess.run(
                [vestrac, "build", "--package", str(here / "system" / name), "--target", f"toy-{arch}", "-o", image, *flags],
                capture_output=True, text=True)
            if built.returncode != 0:
                return [f"{what} does not link\n{built.stderr}{built.stdout}"]
            problems = system_image(image, SYSTEM_EXPORTS if name == "root" else set())
            if problems:
                return [f"{what} {one}" for one in problems]
            subprocess.run([LLVM / "llvm-objcopy", "-O", "binary", image, image + ".bin"], check=True)
            command = machine + ["-display", "none", "-monitor", "none", "-serial", "stdio",
                                 "-device", f"loader,file={image}.bin,addr={at},force-raw=on"] + start
            try:
                ran = subprocess.run(command, capture_output=True, timeout=30, stdin=subprocess.DEVNULL)
            except subprocess.TimeoutExpired as hung:
                return [f"{what} did not power off; it wrote {hung.stdout!r}"]
            # The firmware of the PC writes nothing to the serial port.
            said = ran.stdout.decode("utf-8", "replace").splitlines()
            if said != expected:
                return [f"{what} output {said}\n  expected {expected}\n  {ran.stderr.decode('utf-8', 'replace')}"]
    # At a fixed address it has the same table.
    package = pathlib.Path(scratch, "system-fixed-" + arch)
    shutil.copytree(here / "system", package)
    manifest = package / "root" / "Vestra.toml"
    manifest.write_text(manifest.read_text().replace("pie = true\n", "linker-script = \"fixed.ld\"\n"))
    # Whether it is there is known when it is linked.
    with (package / "root" / "root.vst").open("a") as out:
        out.write("@weak @extern(\"C\") static maybe_there: UInt8\n"
                  "@extern(\"C\") func isThere() -> Bool { addr(maybe_there) != nil }\n")
    (package / "root" / "fixed.ld").write_text(
        "SECTIONS { . = 0x40000000; __vestra_image_start = .; .text : { *(.text*) } . = ALIGN(4096); "
        ".rela.dyn : { __vestra_rela_start = .; *(.rela*) __vestra_rela_end = .; } .rodata : { *(.rodata*) } "
        ".dynsym : { *(.dynsym) } .hash : { *(.hash) } .dynstr : { *(.dynstr) } . = ALIGN(4096); "
        ".data : { *(.data*) } .dynamic : { *(.dynamic) } .bss : { *(.bss*) } }\n")
    image = str(package / "fixed")
    built = subprocess.run(
        [vestrac, "build", "--package", str(package / "root"), "--target", f"toy-{arch}", "-o", image],
        capture_output=True, text=True)
    if built.returncode != 0:
        return [f"at a fixed address, does not link\n{built.stderr}{built.stdout}"]
    problems = system_image(image, SYSTEM_EXPORTS)
    if "R_" in subprocess.run(
            [LLVM / "llvm-readelf", "-rW", image], capture_output=True, text=True, check=True).stdout:
        problems.append("has relocations")
    if problems:
        return [f"at a fixed address, {one}" for one in problems]
    # Each program with an `entry` is built.
    with (package / "alone" / "Vestra.toml").open("a") as out:
        out.write("\n[[image]]\nname = \"second\"\nkind = \"program\"\nentry = \"_start\"\npie = true\npanic = \"hang\"\n")
    built = subprocess.run(
        [vestrac, "build", "--package", ".", "--target", f"toy-{arch}"], capture_output=True, text=True, cwd=package / "alone")
    made = [name for name in ["alone", "second"] if (package / "alone" / name).is_file()]
    return [] if built.returncode == 0 and len(made) == 2 else [f"of two images builds {made}\n{built.stderr}{built.stdout}"]


# What each refused package of a system is told: which package, what is replaced
# in its manifest or its source and by what.
SYSTEM_REFUSED = {
    "uses": ("root/Vestra.toml", "pie = true\n", "uses = [\"base\"]\n", "root", "has `uses` or `c-libraries`"),
    "alone-exports": ("alone/Vestra.toml", "pie = true\n", "exports = [\"base\"]\n", "alone", "or the image of a system"),
    "unknown-export": ("root/Vestra.toml", "exports = [\"root\", \"base\"]", "exports = [\"other\"]", "root", "not linked into it"),
    "no-image": ("platform/Vestra.toml", "image = \"root\"", "image = \"gone\"", "alone", "has no image `gone`"),
    "not-entry": ("root/Vestra.toml", "entry = \"_start\"\n", "main = \"root.start\"\n", "alone", "a `program` with an `entry`"),
    "hosted": ("platform/Vestra.toml", "os = \"toy\"", "os = \"linux\"", "alone", "no `os` that the compiler knows"),
    "uefi": ("platform/Vestra.toml", "aarch64-freestanding\"\nos = \"toy\"\nguard-size = 16384", "aarch64-uefi\"", "alone", "names no `system`"),
    "derived": (
        "platform/Vestra.toml", "[[target]]\nname = \"toy-x86_64\"", "[[target]]\nname = \"mine\"\nbase = \"toy-aarch64\"\n"
        "os = \"linux\"\n\n[[target]]\nname = \"toy-x86_64\"", "alone", "no `os` that the compiler knows"),
    "system-key": ("platform/Vestra.toml", "image = \"root\"", "name = \"root\"", "alone", "unknown key `name`"),
    "loaded": ("alone/Vestra.toml", "entry = \"_start\"\npie = true\npanic = \"hang\"", "main = \"alone.run\"", "alone", "loads is not built yet"),
    "loaded-panic": ("alone/Vestra.toml", "entry = \"_start\"\npie = true", "main = \"alone.run\"", "alone", "so it has no `panic`"),
}


def system_refused(vestrac: str, here: pathlib.Path, scratch: str) -> list:
    problems = []
    for name, (path, old, new, package, message) in SYSTEM_REFUSED.items():
        folder = pathlib.Path(scratch, "system-refused-" + name)
        shutil.copytree(here / "system", folder)
        text = (folder / path).read_text()
        assert old in text, name
        (folder / path).write_text(text.replace(old, new))
        with (folder / "alone" / "alone.vst").open("a") as out:
            out.write("\npublic func run() -> Int32 { 0 }\n")
        built = subprocess.run(
            [vestrac, "build", "--package", str(folder / package), "--target", "toy-aarch64", "-o", str(folder / "image")],
            capture_output=True, text=True)
        if built.returncode != 1 or message not in built.stderr + built.stdout:
            problems.append(f"{name}: expected {message!r}, got status {built.returncode}\n{built.stderr}{built.stdout}")
    return problems


UEFI = ["two", "dyn 911", "fiber 1366", "second", "fn 42", "deep 41", "wide 1", "cabi 0", "first", "bounds 6",
        "panic uefi/uefi.vst"]
# The machine, its firmware and where on the disk the firmware looks.
FIRMWARE = {
    "aarch64": (["qemu-system-aarch64", "-machine", "virt", "-cpu", "cortex-a72"], "edk2-aarch64-code.fd",
                "BOOTAA64.EFI"),
    "x86_64": (["qemu-system-x86_64", "-machine", "q35"], "edk2-x86_64-code.fd", "BOOTX64.EFI"),
}
# What each refused `uefi` package is told: what is put into its program and
# into its image.
UEFI_REFUSED = {
    "thread-local": ("@thread_local static COUNT: Int = 0\n", "", "no thread-local storage"),
    "script": ("", "linker-script = \"uefi.ld\"\n", "takes no `linker-script`"),
    "pie": ("", "pie = true\n", "`pie` is not for a `uefi` target"),
    "section": ("@section(\".much_too_long\") static WORD: Int = 1\n", "", "at most 8 bytes"),
    "entry-convention": (
        "@extern(\"C\") @symbol(\"other\") func start(_ a: Int) -> Int { a }\n",
        "[[image]]\nname = \"o\"\nkind = \"program\"\ntargets = [\"x86_64-uefi\"]\nentry = \"other\"\n",
        "the entry of a UEFI application"),
    "entry-static": (
        "@symbol(\"blob\") static BLOB: Int = 1\n",
        "[[image]]\nname = \"o\"\nkind = \"program\"\ntargets = [\"x86_64-uefi\"]\nentry = \"blob\"\n",
        "is a `static`"),
    "os": ("", "[[target]]\nname = \"mine\"\nbase = \"x86_64-uefi\"\nos = \"freestanding\"\n", "keeps its `os`"),
}
# Refused on `aarch64` alone.
UEFI_REFUSED_ARM = {
    "weak": ("@extern(\"C\") @weak static gone: UInt8\n", "", "not built for `aarch64-uefi`"),
    "addr32": ("// Safety: a word that cannot be applied, to be refused.\n"
               "asm { \".data\\nshort: .long efi_main\\n.text\" }\n", "", "32-bit address"),
}


FIRMWARE_FALLBACKS = {
    "edk2-aarch64-code.fd": [
        "/usr/share/AAVMF/AAVMF_CODE.fd",
        "/usr/share/edk2/aarch64/QEMU_EFI-silent-pflash.raw",
        "/usr/share/edk2/aarch64/QEMU_EFI-pflash.raw",
        "/usr/share/qemu-efi-aarch64/QEMU_EFI.fd",
    ],
    "edk2-x86_64-code.fd": [
        "/usr/share/edk2/ovmf/OVMF_CODE.fd",
        "/usr/share/OVMF/OVMF_CODE.fd",
        "/usr/share/ovmf/OVMF.fd",
    ],
}


def firmware(machine: str, name: str):
    """The UEFI firmware that QEMU is installed with, or `None`."""
    found = shutil.which(machine)
    if not found:
        return None
    path = pathlib.Path(found).resolve().parent.parent / "share" / "qemu" / name
    if path.exists():
        return path
    for fallback in FIRMWARE_FALLBACKS.get(name, []):
        candidate = pathlib.Path(fallback)
        if candidate.exists():
            return candidate
    return None


def uefi_package(here: pathlib.Path, package: pathlib.Path, arch: str) -> None:
    """`uefi/` with the C ABI checks, and their C side compiled to COFF."""
    shutil.copytree(here / "uefi", package)
    checks = (here / "cabi" / "checks.vst").read_text()
    (package / "checks.vst").write_text(checks.replace("module cabi.checks", "module uefi.checks"))
    made = package / f"checks-{arch}.obj"
    if arch == "aarch64":
        # Clang has no `aarch64` UEFI target: compiled as for no system, which
        # is AAPCS64, and written as COFF by `llc`.
        bitcode = package / "checks.bc"
        subprocess.run(
            [LLVM / "clang", "--target=aarch64-unknown-none-elf", "-mstrict-align", "-ffreestanding",
             "-fshort-wchar", "-ffixed-x18", "-O1", "-emit-llvm", "-c", here / "cabi" / "checks.c", "-o", bitcode],
            check=True)
        subprocess.run(
            [LLVM / "llc", "-mtriple=aarch64-unknown-uefi", "-filetype=obj", bitcode, "-o", made], check=True)
    else:
        # A `long` of UEFI is 32 bits, and what the checks pass is 64.
        source = package / "checks.c"
        source.write_text(re.sub(r"\blong\b", "long long", (here / "cabi" / "checks.c").read_text()))
        subprocess.run(
            [LLVM / "clang", "--target=x86_64-unknown-uefi", "-ffreestanding", "-O1", "-c", source, "-o", made],
            check=True)


def uefi(vestrac: str, here: pathlib.Path, scratch: str, arch: str) -> list:
    """Boots `uefi/` under the firmware, in debug and release."""
    machine, code, boot_name = FIRMWARE[arch]
    package = pathlib.Path(scratch, "uefi-" + arch)
    uefi_package(here, package, arch)
    for flags in [(), ("--release",)]:
        disk = package / ("disk" + "".join(flags))
        (disk / "EFI" / "BOOT").mkdir(parents=True)
        image = disk / "EFI" / "BOOT" / boot_name
        builds = []
        for one in [image, package / "again.efi"]:
            built = subprocess.run(
                [vestrac, "build", "--package", str(package), "--target", f"{arch}-uefi", "-o", str(one), *flags],
                capture_output=True, text=True)
            if built.returncode != 0:
                return [f"{' '.join(flags)} does not link\n{built.stderr}{built.stdout}"]
            builds.append(one.read_bytes())
        if builds[0] != builds[1]:
            return [f"{' '.join(flags)} two builds differ"]
        command = machine + [
            "-m", "256", "-display", "none", "-monitor", "none", "-serial", "stdio", "-nic", "none",
            "-drive", f"if=pflash,format=raw,readonly=on,file={firmware(machine[0], code)}",
            "-drive", f"format=raw,file=fat:rw:{disk}"]
        try:
            ran = subprocess.run(command, capture_output=True, timeout=60, stdin=subprocess.DEVNULL)
        except subprocess.TimeoutExpired as hung:
            said = (hung.stdout or b"").decode("utf-8", "replace")
            return [f"{' '.join(flags)} did not power off; it wrote {said[-2000:]!r}"]
        # The firmware writes first, and moves the cursor as it goes.
        said = re.sub(r"\x1b\[[0-9;=?]*[a-zA-Z]|\r", "", ran.stdout.decode("utf-8", "replace")).splitlines()
        start = next((i for i, line in enumerate(said) if line.endswith(UEFI[0])), None)
        if start is None or said[start + 1:start + len(UEFI)] != UEFI[1:]:
            return [f"{' '.join(flags)} output {said[-16:]}\n  expected {UEFI}"]
    return []


def uefi_refused(vestrac: str, here: pathlib.Path, scratch: str) -> list:
    problems = []
    cases = [("x86_64", one) for one in UEFI_REFUSED.items()] + [("aarch64", one) for one in UEFI_REFUSED_ARM.items()]
    for arch, (name, (source, image, message)) in cases:
        package = pathlib.Path(scratch, "uefi-refused-" + name)
        uefi_package(here, package, arch)
        with (package / "uefi.vst").open("a") as out:
            out.write(source)
        with (package / "Vestra.toml").open("a") as out:
            out.write(image)
        (package / "uefi.ld").write_text("SECTIONS { }\n")
        built = subprocess.run(
            [vestrac, "build", "--package", str(package), "--target", f"{arch}-uefi", "-o", str(package / "image")],
            capture_output=True, text=True)
        if built.returncode == 0 or message not in built.stderr + built.stdout:
            problems.append(f"{name}: expected {message!r}, got status {built.returncode}\n{built.stderr}{built.stdout}")
    return problems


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
        if flags:
            problems += freestanding(vestrac, source, scratch, "x86_64", ("-Oz",), factor)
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
    # Each step down is followed by a load or store before anything else.
    if body and (
        re.search(r"sub\s+sp, sp, [^\n]*\n[^\n]*ldr\s+xzr, \[sp\]", body.group(1))
        or re.search(r"subq\s+\$0x[0-9a-f]+,\s+%rsp[^\n]*\n[^\n]*movq\s+\$0x0,\s+\(%rsp\)", body.group(1))
    ):
        return []
    return [f"the frame of `{name}` is not probed"]


def rejected(vestrac: str, source: pathlib.Path, binary: str, expected: list) -> list:
    profiles = [(), ("--release",)] if "// floor\n" in source.read_text() else [()]
    found = []
    for flags in profiles:
        built = subprocess.run([vestrac, "build", "-o", binary, str(source), *flags], capture_output=True, text=True)
        if built.returncode != 1:
            found.append(f"{' '.join(flags)} status {built.returncode}, expected it not to build\n{built.stderr}")
            continue
        found += [f"{' '.join(flags)} does not say {one!r}\n{built.stderr}" for one in expected if one not in built.stderr]
    return found


def factored(vestrac: str, source: pathlib.Path, scratch: str, factor: int, lines: list) -> list:
    package = pathlib.Path(scratch, f"factor-{source.stem}")
    package.mkdir()
    name = source.stem
    (package / source.name).write_text(source.read_text())
    (package / "Vestra.toml").write_text(
        f'[package]\nname = "{name}"\n\n[modules]\n"{name}" = ["{source.name}"]\n\n[[image]]\nname = "{name}"\n'
        f'kind = "program"\ntargets = ["{HOST_TARGET}"]\nmain = "{name}.main"\npanic = "abort"\n\n'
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

    stage = pathlib.Path(scratch, "linux-cabi-" + target)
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


def clibraries(vestrac: str, here: pathlib.Path, scratch: str) -> list:
    """A `c-library` built from Vestra, called from C and from Vestra (SPEC §13)."""
    root = pathlib.Path(scratch, "vmath")
    mac = HOST_OS == "macos"
    file = "libvmath.dylib" if mac else "libvmath.so"
    for package, source, image in [
            ("lib", "vmath.vst", 'name = "vmath"\nkind = "c-library"\npanic = "abort"\n'),
            ("app", "app.vst", 'name = "app"\nkind = "program"\nmain = "app.main"\npanic = "abort"\n'
             'c-libraries = ["vmath"]\n')]:
        (root / package).mkdir(parents=True)
        shutil.copy(here / "clib" / source, root / package / source)
        module = source.removesuffix(".vst")
        (root / package / "Vestra.toml").write_text(
            f'[package]\nname = "{module}"\n\n[modules]\n"{module}" = ["{source}"]\n\n'
            '[dependencies]\nstd = { toolchain = true }\n\n[[image]]\n' + image)
    env = dict(os.environ, LIBRARY_PATH=str(root), DYLD_LIBRARY_PATH=str(root), LD_LIBRARY_PATH=str(root))

    def run(*command):
        return subprocess.run(command, cwd=root, env=env, capture_output=True, text=True, timeout=120)

    problems = []
    for flags in [[], ["--release"]]:
        build = "release" if flags else "debug"
        made = run(vestrac, "build", "--package", "lib", *flags)
        if made.returncode != 0:
            return [f"{build}: the library does not build\n{made.stderr}{made.stdout}"]
        listed = run(*(["nm", "-gU", file] if mac else ["nm", "-D", "--defined-only", file])).stdout.split("\n")
        exported = {line.split()[-1].removeprefix("_" if mac else "") for line in listed if line.strip()}
        wanted = {"vm_add", "vm_args", "vm_big", "vm_fiber"}
        if exported != wanted:
            problems.append(f"{build}: exports {sorted(exported)}, not {sorted(wanted)}")
        host = run("cc", str(here / "clib" / "host.c"), "-L.", "-lvmath", "-lpthread", "-o", "host")
        if host.returncode != 0:
            return [f"{build}: the C program does not link\n{host.stderr}"]
        ran = run("./host")
        if ran.returncode != 0 or ran.stdout.strip() != "add=5 args=0 bad=0":
            problems.append(f"{build}: from C, status {ran.returncode}\n{ran.stdout}{ran.stderr}")
        panicked = run("./host", "overflow")
        if panicked.returncode == 0 or "panic at" not in panicked.stderr or "returned" in panicked.stdout:
            problems.append(f"{build}: a panic came back to C, status {panicked.returncode}\n{panicked.stderr}")

    made = run(vestrac, "build", "--package", "app", "-o", "app.bin")
    if made.returncode != 0:
        return problems + [f"the program that uses it does not build\n{made.stderr}{made.stdout}"]
    ran = run("./app.bin")
    if ran.returncode != 0:
        problems.append(f"from Vestra, status {ran.returncode}\n{ran.stderr}")
    # Without the symbol, and then without the library, it does not start.
    good = root / "good"
    (root / file).rename(good)
    (root / "other.c").write_text("int vm_other(void) { return 0; }\n")
    run("cc", "-shared", "-fPIC", *(["-install_name", f"@rpath/{file}"] if mac else [f"-Wl,-soname,{file}"]),
        "other.c", "-o", file)
    for what in ["the symbol", "the library"]:
        ran = run("./app.bin")
        if ran.returncode == 0:
            problems.append(f"it starts without {what}")
        (root / file).unlink(missing_ok=True)
    return problems


def effects(vestrac: str, here: pathlib.Path, scratch: str, driver: pathlib.Path, arch="aarch64") -> list:
    """A program of `conformance/effects` with the `main` of `effects/`. A
    debug build has room for its frames; a release build has the budgets as
    they are written."""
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
        f'[[image]]\nname = "probe"\nkind = "program"\ntargets = ["{arch}-{HOST_OS}"]\nmain = "probe.driver.main"\n'
        'panic = "abort"\n\n[profile.debug]\nstack-factor = 4\n')
    binary = str(package / "out")
    lines = [one.split(":", 1)[1].removeprefix(" ") for one in body.splitlines() if one.startswith("// stdout:")]
    for flags in [(), ("--release",)]:
        built = subprocess.run(
            [vestrac, "build", "--package", str(package), "--target", f"{arch}-{HOST_OS}", "-o", binary, *flags],
            capture_output=True, text=True)
        if built.returncode != 0:
            return [f"{' '.join(flags)} does not build\n{built.stderr}{built.stdout}"]
        ran = subprocess.run([binary], capture_output=True, text=True, timeout=20)
        if ran.returncode != 0 or ran.stdout.splitlines() != lines:
            return [f"{' '.join(flags)} status {ran.returncode}, {ran.stderr!r}, output {ran.stdout.splitlines()}\n  expected {lines}"]
    return []


def standard(vestrac: str, source: pathlib.Path, scratch: str) -> list:
    """Built as a package that depends on the toolchain's `std`: run on this machine
    in both profiles, or only built where its header gives a target."""
    name, text = source.stem, source.read_text()
    target = next((l.split(":", 1)[1].strip() for l in text.splitlines() if l.startswith("// target:")), None)
    lines = [l.split(":", 1)[1].removeprefix(" ") for l in text.splitlines() if l.startswith("// stdout:")]
    given = [a for l in text.splitlines() if l.startswith("// args:") for a in l.split(":", 1)[1].split()]
    # A program that ends by a panic, at the file and line it reports.
    trap = next((l.split(":", 1)[1].strip() for l in text.splitlines() if l.startswith("// trap:")), None)
    package = pathlib.Path(scratch, f"std-{name}")
    package.mkdir()
    (package / source.name).write_text(text)
    start = f'entry = "_start"\npanic = "hang"' if target else f'main = "{name}.main"\npanic = "abort"'
    (package / "Vestra.toml").write_text(
        f'[package]\nname = "{name}"\ntargets = ["{target or HOST_TARGET}"]\n\n[modules]\n"{name}" = ["{source.name}"]\n\n'
        f'[dependencies]\nstd = {{ toolchain = true }}\n\n[[image]]\nname = "{name}"\nkind = "program"\n{start}\n')
    for flags in ([], ["--release"]):
        binary = str(package / "out")
        aimed = ["--target", target] if target else []
        built = subprocess.run(
            [vestrac, "build", "--package", str(package), *aimed, "-o", binary, *flags], capture_output=True, text=True)
        if built.returncode != 0:
            return [f"{' '.join(flags)} does not build\n{built.stderr}{built.stdout}"]
        if target:
            continue
        ran = subprocess.run([binary, *given], capture_output=True, text=True, timeout=20, cwd=package)
        if trap:
            said = f"panic at {trap}\n"
            if ran.returncode != -6 or ran.stderr != said:
                return [f"{' '.join(flags)} status {ran.returncode} and {ran.stderr!r}, expected an abort and {said!r}"]
            continue
        if ran.returncode != 0 or ran.stdout.splitlines() != lines:
            return [f"{' '.join(flags)} status {ran.returncode}, output {ran.stdout.splitlines()}\n  expected {lines}"]
    if target or trap:
        return []
    # Other systems a header names: run where this machine can, else only linked.
    also = [t for l in text.splitlines() if l.startswith("// also:") for t in l.split(":", 1)[1].split()]
    for other in also:
        if other == HOST_TARGET:
            continue
        if other.endswith("-macos") and HOST_OS != "macos":
            continue
        if other.endswith("-linux") and other != HOST_TARGET and not shutil.which("zig"):
            print(f"std-{name}: {other} skipped, zig is not installed")
            continue
        manifest = package / "Vestra.toml"
        manifest.write_text(re.sub(r'(?m)^targets = .*$', f'targets = ["{other}"]', manifest.read_text()))
        binary = str(package / f"out-{other}")
        built = subprocess.run(
            [vestrac, "build", "--package", str(package), "--target", other, "-o", binary], capture_output=True, text=True)
        if built.returncode != 0:
            return [f"{other} does not build\n{built.stderr}{built.stdout}"]
        if can_run(other):
            ran = subprocess.run([binary, *given], capture_output=True, text=True, timeout=20, cwd=package)
            if ran.returncode != 0 or ran.stdout.splitlines() != lines:
                return [f"{other} status {ran.returncode}, output {ran.stdout.splitlines()}\n  expected {lines}"]
    # One file without a manifest may import `std` too (SPEC §13.2).
    built = subprocess.run([vestrac, "build", "-o", binary, str(source)], capture_output=True, text=True)
    if built.returncode != 0:
        return [f"does not build as one file\n{built.stderr}{built.stdout}"]
    ran = subprocess.run([binary, *given], capture_output=True, text=True, timeout=20, cwd=package)
    if ran.returncode != 0 or ran.stdout.splitlines() != lines:
        return [f"as one file, status {ran.returncode}, output {ran.stdout.splitlines()}\n  expected {lines}"]
    ran = subprocess.run([vestrac, "run", str(source), "--", *given], capture_output=True, text=True, timeout=60, cwd=package)
    if ran.returncode != 0 or ran.stdout.splitlines() != lines:
        return [f"`run`, status {ran.returncode}, output {ran.stdout.splitlines()}\n  expected {lines}"]
    return []


BARE_RELEASE = """module t
static SEEN: Atomic[UInt64] = Atomic(0)
@inline(.never) func take(_ a: UInt64, _ unused: UInt64) -> UInt64 { SEEN.fetchAdd(a, order: .relaxed) }
@symbol("_start") func start() -> Never {
    _ = take(1, 2)
    _ = take(SEEN.load(order: .relaxed), 3)
    while true {}
}
"""
REMAINDER = '@extern("C") @symbol("rest") func rest(_ a: Float64, _ b: Float64) -> Float64 { a % b }\n'


def bare_release(vestrac: str, scratch: str) -> list:
    """An optimized build without a system. The optimizer drops the argument that
    `take` ignores, and so puts another function in its place: the audit of the
    stack lists it all the same. And `optimize = "size"` counts, except where a
    float remainder would become a call of `trunc`."""
    package = pathlib.Path(scratch, "bare-release")
    package.mkdir()
    manifest = MANIFEST.format(name="t")
    (package / "Vestra.toml").write_text(manifest)
    (package / "t.vst").write_text(BARE_RELEASE)
    audit = subprocess.run(
        [vestrac, "audit", "--stack", "--release", "--package", str(package), "--target", "aarch64-freestanding"], capture_output=True, text=True)
    problems = []
    if audit.returncode != 0 or "t.take: frame" not in audit.stdout:
        problems.append(f"`audit --stack` leaves out `t.take`\n{audit.stdout}{audit.stderr}")
    for source, optimize, small in [
            (BARE_RELEASE, "size", True), (BARE_RELEASE, "speed", False), (BARE_RELEASE + REMAINDER, "size", False)]:
        (package / "t.vst").write_text(source)
        (package / "Vestra.toml").write_text(manifest + f'\n[profile.release]\noptimize = "{optimize}"\n')
        built = subprocess.run(
            [vestrac, "build", "--release", "--emit-llvm", "--emit-object", "-o", str(package / "t.o"),
             "--package", str(package), "--target", "aarch64-freestanding"], capture_output=True, text=True)
        if built.returncode != 0:
            problems.append(f"{optimize} does not build\n{built.stderr}")
        elif ("optsize" in built.stdout) != small:
            problems.append(f"{optimize}: `optsize` is {'missing' if small else 'there'}")
        else:
            undefined = subprocess.run(
                [LLVM / "llvm-nm", "-u", "-j", package / "t.o"], capture_output=True, text=True, check=True).stdout
            if "trunc" in undefined.split():
                problems.append(f"{optimize} calls `trunc`")
    return problems


def main() -> int:
    here = pathlib.Path(__file__).resolve().parent
    vestrac = os.environ.get("VESTRAC", str(here.parent / ".build/debug/vestrac"))
    if "/" in vestrac:
        vestrac = str(pathlib.Path(vestrac).resolve())
    wanted = sys.argv[1:]
    failed = total = 0
    rosetta = HOST_OS == "macos" and HOST_ARCH == "aarch64" and can_run("x86_64-macos")
    if HOST_OS == "macos" and not rosetta:
        print("x86_64: skipped, this machine cannot run it")
    with tempfile.TemporaryDirectory() as scratch:
        for source in sorted(here.glob("std/*.vst")):
            if wanted and source.stem not in wanted:
                continue
            total += 1
            problems = standard(vestrac, source, scratch)
            if problems:
                failed += 1
                print(f"std-{source.stem}: " + "\n  ".join(problems))
        for source in sorted(here.glob("*.vst")):
            if wanted and source.stem not in wanted:
                continue
            total += 1
            status, lines, trap, probes = 0, [], None, []
            errors, factor, most = [], None, None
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
                elif line.startswith("// rolled:"):
                    most = int(line.split(":", 1)[1])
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
            problems = rolled(vestrac, source, scratch, most) if most else []
            text = source.read_text()
            profiles = [()] if "// debug-only" in text else [(), ("--release",)]
            if "// floor\n" in text:
                profiles.append(("-O1",))
            if HOST_ARCH == "x86_64" and "// no-x86_64:" in text:
                for flags in [()] if "// debug-only" in text else [(), ("--release",)]:
                    found = freestanding(vestrac, source, scratch, "aarch64", flags=flags, factor=factor)
                    problems += [f"{' '.join(flags)} {one}" if flags else one for one in found]
                if problems:
                    failed += 1
                    print(f"{source.stem}: " + "\n  ".join(problems))
                continue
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
                if flags == ("-O1",):
                    problems += [f"-O1 {one}" for one in found]
                    continue
                found += freestanding(vestrac, source, scratch, flags=flags)
                if flags:
                    found += [f"-Oz {one}" for one in freestanding(vestrac, source, scratch, flags=("-Oz",))]
                if HOST_ARCH == "x86_64":
                    found += freestanding(vestrac, source, scratch, "x86_64", flags=flags, factor=factor)
                if "func nf_" in text:
                    # `--macho` names what a stub leads to on macOS.
                    found += expanded(disassemble(binary, *(["--macho"] if HOST_OS == "macos" else [])))
                if "using Suspend" in text:
                    found += freestanding(vestrac, source, scratch, "riscv64", flags)
                problems += [f"{' '.join(flags)} {one}" if flags else one for one in found]
            if problems:
                failed += 1
                print(f"{source.stem}: " + "\n  ".join(problems))
        for driver in sorted((here / "effects").glob("F*.vst")):
            if wanted and driver.stem not in wanted and "effects" not in wanted:
                continue
            for arch in [HOST_ARCH] + (["x86_64"] if rosetta else []):
                total += 1
                problems = effects(vestrac, here, scratch, driver, arch)
                if problems:
                    failed += 1
                    print(f"effects-{arch}-{driver.stem}: " + "\n  ".join(problems))
        if not wanted or "bare-release" in wanted:
            total += 1
            problems = bare_release(vestrac, scratch)
            if problems:
                failed += 1
                print("bare-release: " + "\n  ".join(problems))
        for target, triple in HOSTED.items():
            if wanted and "cabi" not in wanted:
                continue
            if not can_run(target):
                print(f"cabi-{target}: skipped, this machine cannot run it")
                continue
            total += 1
            problems = crossed(vestrac, here / "cabi", scratch, target, triple)
            if problems:
                failed += 1
                print(f"cabi-{target}: " + "\n  ".join(problems))
        for arch, (machine, code, _) in FIRMWARE.items():
            if wanted and "uefi" not in wanted:
                continue
            if not firmware(machine[0], code) or not shutil.which("lld-link"):
                print(f"uefi-{arch}: skipped, {machine[0]}, its firmware or lld-link is not installed")
                continue
            total += 1
            problems = uefi(vestrac, here, scratch, arch)
            if problems:
                failed += 1
                print(f"uefi-{arch}: " + "\n  ".join(problems))
        if (not wanted or "uefi" in wanted) and shutil.which("lld-link"):
            total += 1
            problems = uefi_refused(vestrac, here, scratch)
            if problems:
                failed += 1
                print("uefi-refused: " + "\n  ".join(problems))
        for arch, machine in MACHINES.items():
            if wanted and "pie" not in wanted:
                continue
            if not shutil.which(machine[0]) or not shutil.which("ld.lld"):
                print(f"pie-{arch}: skipped, {machine[0]} or ld.lld is not installed")
                continue
            total += 1
            problems = pie(vestrac, here, scratch, arch)
            if problems:
                failed += 1
                print(f"pie-{arch}: " + "\n  ".join(problems))
        if (not wanted or "pie" in wanted) and shutil.which("ld.lld"):
            total += 1
            problems = pie_refused(vestrac, here, scratch)
            if problems:
                failed += 1
                print("pie-refused: " + "\n  ".join(problems))
        for arch, (machine, _) in SYSTEM_MACHINES.items():
            if wanted and "system" not in wanted:
                continue
            if not shutil.which(machine[0]) or not shutil.which("ld.lld"):
                print(f"system-{arch}: skipped, {machine[0]} or ld.lld is not installed")
                continue
            total += 1
            problems = system(vestrac, here, scratch, arch)
            if problems:
                failed += 1
                print(f"system-{arch}: " + "\n  ".join(problems))
        if (not wanted or "system" in wanted) and shutil.which("ld.lld"):
            total += 1
            problems = system_refused(vestrac, here, scratch)
            if problems:
                failed += 1
                print("system-refused: " + "\n  ".join(problems))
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
        if not wanted or "clibraries" in wanted:
            total += 1
            problems = clibraries(vestrac, here, scratch)
            if problems:
                failed += 1
                print("clibraries: " + "\n  ".join(problems))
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
