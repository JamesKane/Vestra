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
import json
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
    # `__vestra_panic` is the system's handler, which every image uses.
    # `Tally.LATE` is not public: it has the name of a `static` that is used.
    "__vestra_panic", "_Vbase:Tally.LATE", "_Vrecord:root",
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


# Where the loader of `loader/` looks for the files, 1 MiB apart.
LOADER_FILES = {"aarch64": 0x48000000, "x86_64": 0x08000000}


def load_images(vestrac: str, here: pathlib.Path, scratch: str, arch: str, root: pathlib.Path, files: list, opened: list = []) -> list:
    """Boots the system's image with these files in memory, and gives what it writes.

    Those of `opened` are for the program to open, each after a page with its size."""
    machine, at = SYSTEM_MACHINES[arch]
    start = ["-device", f"loader,addr={at},cpu-num=0"]
    if arch == "x86_64":
        stub = os.path.join(scratch, "loader-stub")
        if not os.path.exists(stub):
            subprocess.run([LLVM / "clang", "--target=i386-none-elf", "-c", here / "system/stub.s", "-o", stub + ".o"], check=True)
            subprocess.run(["ld.lld", "-m", "elf_i386", "--image-base=0x100000", "-e", "stub", stub + ".o", "-o", stub], check=True)
        start = ["-kernel", stub]
    subprocess.run([LLVM / "llvm-objcopy", "-O", "binary", root, str(root) + ".bin"], check=True)
    loaded = [("-device", f"loader,file={file},addr={LOADER_FILES[arch] + i * 0x100000:#x},force-raw=on") for i, file in enumerate(files)]
    for i, file in enumerate(opened):
        sized = pathlib.Path(f"{file}.sized")
        sized.write_bytes(file.stat().st_size.to_bytes(4096, "little") + file.read_bytes())
        loaded.append(("-device", f"loader,file={sized},addr={LOADER_FILES[arch] + (8 + i) * 0x100000:#x},force-raw=on"))
    command = machine + ["-m", "256", "-display", "none", "-monitor", "none", "-serial", "stdio",
                         "-device", f"loader,file={root}.bin,addr={at},force-raw=on"] + [one for pair in loaded for one in pair] + start
    try:
        ran = subprocess.run(command, capture_output=True, timeout=30, stdin=subprocess.DEVNULL)
    except subprocess.TimeoutExpired as hung:
        return ["did not power off", repr(hung.stdout)]
    return ran.stdout.decode("utf-8", "replace").splitlines() + ran.stderr.decode("utf-8", "replace").splitlines()


def loader(vestrac: str, here: pathlib.Path, scratch: str, arch: str) -> list:
    """A program and two libraries, loaded by the system of `loader/` (§13.3)."""
    problems = []
    for flags in [[], ["--release"]]:
        what = "release" if flags else "debug"
        out = pathlib.Path(scratch, f"loader-{arch}-{what}")
        out.mkdir()
        for name in ["root", "prog"]:
            made = subprocess.run(
                [vestrac, "build", "--package", str(here / "loader" / name), "--target", f"toy-{arch}", "-o", str(out / name), *flags],
                capture_output=True, text=True)
            if made.returncode != 0 or made.stderr:
                return [f"{what}: `{name}` does not build\n{made.stderr}{made.stdout}"]
        # A thread-local is at an offset from the thread pointer, and nothing is called for it.
        listed = subprocess.run([vestrac, "build", "--package", str(here / "loader/geo"), "--target", f"toy-{arch}", "--relocations", *flags],
                                capture_output=True, text=True, cwd=out).stdout
        if {"aarch64": " TLS_TPREL64 - ", "x86_64": " TPOFF64 - "}[arch] not in listed:
            problems.append(f"{what}: `geo` has no offset of a thread-local\n{listed}")
        said = load_images(vestrac, here, scratch, arch, out / "root", [out / one for one in ["prog", "libkit.so", "libgeo.so"]])
        if said != LOADER_SAYS:
            problems.append(f"{what}: output {said}")
        problems += loader_opens(vestrac, here, scratch, arch, flags, what)
    return problems


def loader_opens(vestrac: str, here: pathlib.Path, scratch: str, arch: str, flags: list, what: str) -> list:
    """A program opens images with the system's own loader (§13.4)."""
    folder = pathlib.Path(scratch, f"opens-{arch}-{what}")
    shutil.copytree(here / "loader", folder)
    out = folder / "out"
    out.mkdir()

    def build(package, output):
        made = subprocess.run([vestrac, "build", "--package", str(folder / package), "--target", f"toy-{arch}", "-o", str(out / output), *flags],
                              capture_output=True, text=True)
        return [f"{what}: `{package}` does not build\n{made.stderr}{made.stdout}"] if made.returncode != 0 or made.stderr else []

    problems = build("root", "root") + build("viewer", "viewer") + build("plug", "one.so")
    source = folder / "plug/plug.vst"
    source.write_text(source.read_text().replace("step: Int = 10", "step: Int = 20"))
    problems += build("plug", "two.so")
    if problems:
        return problems
    whole = bytearray((out / "one.so").read_bytes())
    whole[whole.index(b"VESTRA\0\0") + 400] ^= 1
    (out / "bad.so").write_bytes(whole)
    listed = subprocess.run([LLVM / "llvm-readelf", "-dr", "--dyn-syms", "-W", out / "one.so"], capture_output=True, text=True, check=True).stdout
    relocations = {line.split()[2] for line in listed.splitlines() if re.match(r"[0-9a-f]{16} ", line)}
    if relocations - {"R_AARCH64_RELATIVE", "R_X86_64_RELATIVE"} or "NEEDED" in listed or re.search(r" UND \S", listed):
        problems.append(f"{what}: the image asks for a symbol or a library\n{listed}")
    said = load_images(vestrac, here, scratch, arch, out / "root", [out / "viewer", out / "libgeo.so"], [out / one for one in ["one.so", "two.so", "bad.so"]])
    if said != ["status 42", "seen 0"]:
        problems.append(f"{what}: the program that opens images says {said}")
    return problems


LOADER_SAYS = ["status 42", "seen 214"]
ROOT_LINE = 'root = { path = "../root" }\n'
ALL_MANIFESTS = [f"{one}/Vestra.toml" for one in ["root", "geo", "kit", "prog"]]
# What is changed after all images were built, and which of them are built again and
# loaded beside the others; and what is said then. First, what is changed before.
LOADER_STALE = {
    "field": ([], [("geo/geo.vst", "private let tag: Int }", "private let tag: Int32 }")], ["geo"],
              "was built against another interface of the package `geo`"),
    "generic": ([], [("geo/geo.vst", "deinit { note(100) }", "deinit { note(101) }")], ["geo"],
                "was built against another interface of the package `geo`"),
    "system": ([], [("root/root.vst", "// MARK: - The loader", "public func more() -> Int { 1 }")], ["root"],
               "was built against another interface of the package `root`"),
    "opaque": ([], [("geo/geo.vst", "{ self.side * self.side }", "{ let n = self.side; n * n }")], ["geo"], None),
    "stack-factor": ([], [(one, "[modules]", "[profile.debug]\nstack-factor = 2\n\n[modules]") for one in ALL_MANIFESTS], ["geo"],
                     "`geo` was built for another target, or with another `nofp` or `stack-factor`"),
    "two-homes": ([("kit/Vestra.toml", ROOT_LINE, ROOT_LINE + 'low = { path = "../low" }\n')],
                  [("kit/Vestra.toml", 'low = { path = "../low" }\n', ""), ("geo/Vestra.toml", ROOT_LINE, ROOT_LINE + 'low = { path = "../low" }\n')], ["geo"],
                  "the package `low` is in `"),
    # `geo` has `mid` from the start and does not export it, so its hash stays.
    "conformances": ([("kit/Vestra.toml", ROOT_LINE, ROOT_LINE + 'low = { path = "../low" }\n'),
                      ("geo/Vestra.toml", ROOT_LINE, ROOT_LINE + 'mid = { path = "../mid" }\n'),
                      ("mid/wide.vst", "@retroactive extension UInt16: root.Tagged {}", "// Nothing yet.")],
                     [("mid/wide.vst", "// Nothing yet.", "@retroactive extension UInt16: root.Tagged {}")], ["geo"],
                     "the conformance of `UInt16` to `root.Tagged` is in the package `"),
    "copies-equal": ([(f"{one}/Vestra.toml", old, new) for one in ["kit", "geo"]
                      for old, new in [(ROOT_LINE, ROOT_LINE + 'low = { path = "../low" }\n'), ('kind = "library"\n', 'kind = "library"\ncopies = ["low"]\n')]],
                     [], ["geo"], None),
    "copies": ([(f"{one}/Vestra.toml", old, new) for one in ["kit", "geo"]
                for old, new in [(ROOT_LINE, ROOT_LINE + 'low = { path = "../low" }\n'), ('kind = "library"\n', 'kind = "library"\ncopies = ["low"]\n')]],
               [("low/low.vst", "{ 3 }", "{ 4 }")], ["geo"], "has a copy of the package `low`, and an image that is loaded with it has another build of it"),
    "compiler": ([], None, ["kit"], "`kit` was built by another compiler than `prog`"),
}


def loader_refusals(vestrac: str, here: pathlib.Path, scratch: str, arch: str) -> list:
    """What `vestra_start` says of images that were not built for one another (§13.1)."""
    problems = []
    for name, (before, after, again, message) in LOADER_STALE.items():
        folder = pathlib.Path(scratch, f"stale-{arch}-{name}")
        shutil.copytree(here / "loader", folder)
        out = folder / "out"
        out.mkdir()

        def change(edits):
            for path, old, new in edits:
                text = (folder / path).read_text()
                assert old in text, (name, path, old)
                (folder / path).write_text(text.replace(old, new))

        def build(package, output):
            made = subprocess.run([vestrac, "build", "--package", str(folder / package), "--target", f"toy-{arch}", "-o", str(output)],
                                  capture_output=True, text=True)
            return [] if made.returncode == 0 else [f"{name}: `{package}` does not build\n{made.stderr}{made.stdout}"]

        files = {one: out / (one if one in ("root", "prog") else f"lib{one}.so") for one in ["prog", "kit", "geo", "root"]}
        change(before)
        failed = build("root", files["root"]) + build("prog", files["prog"])
        if after is None:
            # Another compiler: one bit of its identity, after the mark.
            data = bytearray(files["kit"].read_bytes())
            at = data.index(b"VESTRA\0\1") + 8
            data[at] ^= 1
            files["kit"].write_bytes(data)
        else:
            change(after)
            (folder / "again").mkdir()
            for one in again:
                failed += build(one, folder / "again" / files[one].name)
                files[one] = folder / "again" / files[one].name
        if failed:
            problems += failed
            continue
        said = load_images(vestrac, here, scratch, arch, files["root"], [files[one] for one in ["prog", "kit", "geo"]])
        if said != LOADER_SAYS if message is None else not (len(said) == 3 and said[0].startswith("refused: ") and message in said[0]
                                                        and said[1:] == ["status -1", "seen 0"]):
            problems.append(f"{name}: output {said}")
    # Code that would run while the image loads, by the name that C gives it in an object.
    folder = pathlib.Path(scratch, f"stale-{arch}-init")
    shutil.copytree(here / "loader", folder)
    subprocess.run([LLVM / "clang", f"--target={arch}-none-elf", "-c", "-x", "c", "-", "-o", folder / "geo" / "init.o"], input=b"void _init(void) {}", check=True)
    manifest = folder / "geo" / "Vestra.toml"
    kept = manifest.read_text()
    manifest.write_text(kept + 'objects = ["init.o"]\n')
    (folder / "out").mkdir()
    def geo(*more):
        return subprocess.run([vestrac, "build", "--package", str(folder / "geo"), "--target", f"toy-{arch}", "-o", str(folder / "out" / "libgeo.so"), *more],
                              capture_output=True, text=True)
    made = geo()
    left = sorted(one.name for one in (folder / "out").iterdir())
    if made.returncode != 1 or "code that runs while it loads" not in made.stderr or left:
        problems.append(f"`_init`: status {made.returncode}, leaves {left}\n{made.stderr}")
    # The same by a name in the source.
    manifest.write_text(kept)
    source = folder / "geo" / "geo.vst"
    text = source.read_text()
    source.write_text(text + '@symbol("_init") func early() {}\n')
    made = geo()
    if made.returncode != 1 or "`_init` is a name that the compiler or the system's loader uses" not in made.stderr:
        problems.append(f"a written `_init`: status {made.returncode}\n{made.stderr}")
    source.write_text(text)
    # A list with `-o` writes the image, and so its interface.
    made = geo("--relocations")
    left = sorted(one.name for one in (folder / "out").iterdir())
    if made.returncode != 0 or left != [f"geo.toy-{arch}.vsta", f"geo.toy-{arch}.vsti", "libgeo.so"]:
        problems.append(f"`--relocations -o`: status {made.returncode}, leaves {left}\n{made.stderr}")
    return problems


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


# What each refused set of images is told: the package built, what is replaced
# or added in the files of `images/`, and the message. The file `None` is added to.
IMAGES_REFUSED = {
    "unknown": ("app", [("app/Vestra.toml", 'uses = ["shapes"]', 'uses = ["gone"]')], "`uses` names `gone`, which is no image"),
    "not-a-library": ("app", [("app/Vestra.toml", 'uses = ["shapes"]', 'uses = ["app"]')], "`uses` names `app`, which is not a `library`"),
    "second-home": ("app", [("shapes/Vestra.toml", 'exports = ["shapes", "low"]', 'exports = ["shapes"]')], "names `low`, whose package the image neither exports nor copies"),
    "contained": (
        "app", [("shapes/Vestra.toml", 'exports = ["shapes", "low"]', 'exports = ["shapes"]'),
                ("shapes/shapes.vst", None, "module shapes\nimport low\npublic func drops() -> Int { low.DROPS.load() }\n"),
                ("shapes/more.vst", None, "module shapes.more\n"),
                ("app/app.vst", None, "module app\nimport shapes\nimport low\nfunc main() { _ = shapes.drops() + low.DROPS.load() }\n")],
        "the package `low` is in `shapes`, which does not export it, and would have a second home here"),
    "copied-static": (
        "app", [("shapes/Vestra.toml", 'exports = ["shapes", "low"]', 'exports = ["shapes"]\ncopies = ["low"]')],
        "`low` cannot be copied into several images, as it has a `static`"),
    "handler": (
        "app", [("low/low.vst", "func scale(", "@panic_handler @nopanic func stop(_ f: StrConst, _ l: UInt32) -> Never { while true {} }\nfunc scale("),
                ("app/Vestra.toml", 'panic = "abort"\n', "")],
        "the program has the `@panic_handler`, and this is another"),
    "circle": (
        "app", [("shapes/Vestra.toml", 'exports = ["shapes", "low"]', 'exports = ["shapes", "low"]\nuses = ["shapes"]')],
        "libraries may not use each other in a circle"),
    "some": (
        "app", [("low/low.vst", "func scale(", "extension Guard: Area { public func area() -> Int { 1 }; public func name() -> StrConst { \"g\" } }\n"
                 "public func hiding() -> some Area { Guard.make(1) }\nfunc scale(")],
        "with a `some` result, which is not built yet"),
    "suspends": (
        "app", [("low/low.vst", "func scale(", "public func waiting() using Suspend { }\nfunc scale(")],
        "suspends, and so declares a budget, `@stack(max: N)`"),
    "two-names": ("app", [("app/Vestra.toml", 'uses = ["shapes"]', 'uses = ["shapes"]\nc-libraries = ["shapes"]')], "two libraries named `shapes`"),
}
# The same of a program that has only the interface files, one of which is changed.
INTERFACES_REFUSED = {
    "missing": ("low", None, None, "there is no interface of `low`"),
    "compiler": ("low", "\ncompiler ", "\ncompiler 0", "was written by another build of the compiler"),
    "target": ("low", "guard default", "guard 65536", "the interface of `low` is for"),
    "stack-factor": ("low", "stack-factor 1", "stack-factor 3", "`stack-factor` is"),
    "nofp": ("low", "nofp false", "nofp true", "`[build] nofp` is false"),
    "cut": ("low", "struct Guard", "", "is not an interface of `low` that this compiler can read"),
    "other-hash": ("shapes", "\nhome low shapes", "\nreads low 00\nhome low shapes", "was built against another interface of `low`"),
    "home": ("low", "\nhome low shapes", "\nhome low other", "both in"),
}


def images(vestrac: str, here: pathlib.Path, scratch: str) -> list:
    """Programs and libraries that share packages by their interfaces (§13.1)."""
    problems = []
    dll = "dylib" if HOST_OS == "macos" else "so"
    host = f"{HOST_ARCH}-{HOST_OS}"
    said = f"panic at shapes/shapes.vst:{1 + (here / 'images/shapes/shapes.vst').read_text().splitlines().index('public func at(_ values: Span[Int], _ i: Int) -> Int { values[i] }')}\n"

    def run(*command, cwd):
        return subprocess.run([str(one) for one in command], cwd=cwd, capture_output=True, text=True, timeout=300)

    def expect(what, ran):
        # It ends in the check that a function of the library makes.
        if ran.stderr != said or ran.returncode not in (-6, 134):
            problems.append(f"{what}: status {ran.returncode}\n{ran.stdout}{ran.stderr}")

    for flags in [[], ["--release"]]:
        build = "release" if flags else "debug"
        folder = pathlib.Path(scratch, "images-" + build)
        shutil.copytree(here / "images", folder)
        out = folder / "out"
        out.mkdir()
        made = run(vestrac, "build", "--package", folder / "app", "-o", out / "app", *flags, cwd=folder)
        if made.returncode != 0:
            return [f"{build}: does not build\n{made.stderr}{made.stdout}"]
        files = sorted(one.name for one in out.iterdir())
        if files != ["app", f"libshapes.{dll}", f"low.{host}.vsti", f"shapes.{host}.vsta", f"shapes.{host}.vsti"]:
            problems.append(f"{build}: wrote {files}")
        expect(build, run(out / "app", cwd=folder))
        expect(f"{build}, `run`", run(vestrac, "run", "--package", folder / "app", *flags, cwd=folder))
        listed = run(*(["nm", "-gU"] if HOST_OS == "macos" else ["nm", "-D", "--defined-only"]), out / f"libshapes.{dll}", cwd=folder).stdout
        shown = {one.split()[-1] for one in listed.splitlines() if one.strip()}
        for name in ["_Vshapes.hidden", "_Vlow:Guard.deinit", "_Vlow.DROPS", "shapes_add"]:
            if name not in {one.removeprefix("_") if HOST_OS == "macos" else one for one in shown}:
                problems.append(f"{build}: does not show `{name}`")
        for name in ["scale", "plus"]:
            if any(one.endswith("." + name) for one in shown):
                problems.append(f"{build}: shows `{name}`, which is in no interface")
        # A library that was built anew, beside a program that was not.
        other = pathlib.Path(scratch, "images-stale-" + build)
        shutil.copytree(folder, other)
        for edit, refused in [(("{ n * 10 }", "{ 10 * n }"), None), (("private let weight: Int", "private let weight: Int64"), "low")]:
            source = other / "low" / "low.vst"
            text = source.read_text().replace(*edit)
            source.write_text(text.replace("weight: scale(id))", "weight: scale(id).to[Int64]())").replace("{ self.weight }", "{ self.weight.to[Int]() }")
                              if refused else text)
            made = run(vestrac, "build", "--package", other / "shapes", "-o", other / "out" / f"libshapes.{dll}", *flags, cwd=other)
            if made.returncode != 0:
                return [f"{build}: the changed library does not build\n{made.stderr}{made.stdout}"]
            ran = run(other / "out" / "app", cwd=other)
            if refused is None:
                expect(f"{build}, a change that no user sees", ran)
            elif ran.returncode != 255 or ran.stderr != (
                    f"the program cannot start: `app` was built against another interface of the package `{refused}` than that of `shapes` here\n"):
                problems.append(f"{build}, a changed field: status {ran.returncode}\n{ran.stderr}")
        # A second build of the library alone, somewhere else, has the same interface.
        again = folder / "again"
        again.mkdir()
        made = run(vestrac, "build", "--package", folder / "shapes", "-o", again / f"libshapes.{dll}", *flags, cwd=again)
        if made.returncode != 0:
            return [f"{build}: the library does not build\n{made.stderr}{made.stdout}"]
        for name in ["low", "shapes"]:
            if (again / f"{name}.{host}.vsti").read_bytes() != (out / f"{name}.{host}.vsti").read_bytes():
                problems.append(f"{build}: two builds have different interfaces of `{name}`")
        # With the sources of both gone.
        for name in ["low", "shapes"]:
            shutil.rmtree(folder / name)
        manifest = folder / "app" / "Vestra.toml"
        manifest.write_text(manifest.read_text().replace('path = "../low"', 'interface = "../again"')
                            .replace('path = "../shapes"', 'interface = "../again"').replace('uses = ["shapes"]\n', ""))
        checked = run(vestrac, "check", "--package", folder / "app", cwd=folder)
        if checked.returncode != 0:
            problems.append(f"{build}: the interfaces alone do not check\n{checked.stderr}")
        made = run(vestrac, "build", "--package", folder / "app", "-o", folder / "alone", *flags, cwd=folder)
        if made.returncode != 0:
            problems.append(f"{build}: does not build from the interfaces\n{made.stderr}{made.stdout}")
        else:
            expect(f"{build}, from the interfaces", run(folder / "alone", cwd=folder))
        if flags:
            continue
        for name, (package, old, new, message) in INTERFACES_REFUSED.items():
            file = again / f"{package}.{host}.vsti"
            kept = file.read_text()
            if old is None:
                file.unlink()
            else:
                assert old in kept, name
                file.write_text(kept.replace(old, new))
            made = run(vestrac, "build", "--package", folder / "app", "-o", folder / "refused", cwd=folder)
            if made.returncode != 1 or message not in made.stderr:
                problems.append(f"{name}: expected {message!r}, got status {made.returncode}\n{made.stderr}{made.stdout}")
            file.write_text(kept)
    for name, (package, edits, message) in IMAGES_REFUSED.items():
        folder = pathlib.Path(scratch, "images-refused-" + name)
        shutil.copytree(here / "images", folder)
        for path, old, new in edits:
            text = (folder / path).read_text()
            assert old is None or old in text, name
            (folder / path).write_text(new if old is None else text.replace(old, new))
        made = run(vestrac, "build", "--package", folder / package, "-o", folder / "refused", cwd=folder)
        if made.returncode != 1 or message not in made.stderr:
            problems.append(f"{name}: expected {message!r}, got status {made.returncode}\n{made.stderr}{made.stdout}")
    return problems


PLUG = "plug/plug.vst"
PLUG_MANIFEST = "plug/Vestra.toml"
HOST_MANIFEST = "host/Vestra.toml"
# What is asked of a `loadable` image when it is built (§13.4): edits, each of a
# file, a text there (or `None`, for what is added) and its replacement, and the error.
LOADABLE_REFUSED = {
    "atomic": ([(PLUG, None, "static N: Atomic[Int] = Atomic(0)\n")], "its own package `plug` has state: `N` is or holds"),
    "cell-within": ([(PLUG, None, "struct Box { let all: [2]Atomic[Int] }\nstatic N: [1]Box = [Box(all: [Atomic(0), Atomic(1)])]\n")], "its own package `plug` has state: `N` is or holds"),
    "thread-local": ([(PLUG, None, "@thread_local static N: RawCell[Int] = RawCell(0)\n")], "has a `@thread_local` `static`"),
    "noinit": ([(PLUG, None, "@noinit static N: [4]UInt8\n")], "has a `@noinit` `static`"),
    "extern-static": ([(PLUG, None, '@extern("C") static environ: UInt\n')], "has a `@extern` `static`"),
    "symbol": ([(PLUG, None, '@symbol("one") func one() {}\n')], "has a `@symbol` item"),
    "section": ([(PLUG, None, '@section("__TEXT,one") func one() {}\n' if HOST_OS == "macos" else '@section(".one") func one() {}\n')], "has a `@section` item"),
    "module-asm": ([(PLUG, None, '// Safety: it is only a name.\nasm {\n    ".globl one"\n}\n')], "has module-level `asm`"),
    "conformance": ([(PLUG, None, "@retroactive extension low.Size: api.Shape {\n    public func area() -> Int { self.n }\n    public func name() -> StrConst { \"\" }\n}\n")],
                    "the conformance of `low.Size` to `Shape`, and neither is of a package of the image's own"),
    "entries-shared": ([(PLUG_MANIFEST, 'entries = ["plug"]', 'entries = ["plug", "api"]')], "`entries` names `api`, which is no package of its own, but in `host`"),
    "entries-copied": ([(PLUG_MANIFEST, 'entries = ["plug"]', 'entries = ["low"]')], "`entries` names `low`, which is no package of its own, but copied from the host"),
    "entries-unknown": ([(PLUG_MANIFEST, 'entries = ["plug"]', 'entries = ["nothing"]')], "`entries` names `nothing`, which is not linked into it"),
    "entries-none": ([(PLUG_MANIFEST, 'entries = ["plug"]\n', "")], "names the packages of its `entries`"),
    "host-none": ([(PLUG_MANIFEST, 'host = { path = "../host", image = "host" }\n', "")], "names the `host` that opens it"),
    "host-unknown": ([(PLUG_MANIFEST, 'image = "host"', 'image = "other"')], "has no image `other`"),
    "host-library": ([(PLUG_MANIFEST, 'host = { path = "../host", image = "host" }', 'host = { path = "../state", image = "state" }')], "a `program` with `main`"),
    "host-without": ([(HOST_MANIFEST, "image = { toolchain = true }\n", ""), ("host/host.vst", None, None)], "has the package `image`, which opens it"),
    "objects": ([(PLUG_MANIFEST, 'entries = ["plug"]', 'entries = ["plug"]\nobjects = ["a.o"]')], "`objects` is for a `program`"),
    "panic": ([(PLUG_MANIFEST, 'entries = ["plug"]', 'entries = ["plug"]\npanic = "abort"')], "`panic` is for a `program`"),
    "uses": ([(PLUG_MANIFEST, 'entries = ["plug"]', 'entries = ["plug"]\nuses = ["state"]')], "`uses` is for a `program`"),
    # A package that the host has for itself, and one that it has with other options.
    "hidden": ([("host/inner.vst", None, ""), (PLUG_MANIFEST, "[[image]]", 'extra = { path = "../extra" }\n\n[[image]]'),
                (HOST_MANIFEST, "[[image]]", 'extra = { path = "../extra" }\n\n[[image]]'),
                ("extra/Vestra.toml", "", '[package]\nname = "extra"\n\n[modules]\n"extra" = ["extra.vst"]\n'),
                ("extra/extra.vst", "", "module extra\npublic func one() -> Int { 1 }\n")],
               "the package `extra` is in `host`, which does not export it"),
    "features": ([("api/Vestra.toml", 'name = "api"', 'name = "api"\nfeatures = ["more"]'), (PLUG_MANIFEST, 'api = { path = "../api" }', 'api = { path = "../api", features = ["more"] }')],
                 "`api` is in `host`, which was built without the feature `more`"),
    "copied-features": ([("low/Vestra.toml", 'name = "low"', 'name = "low"\nfeatures = ["more"]'), (PLUG_MANIFEST, 'low = { path = "../low" }', 'low = { path = "../low", features = ["more"] }')],
                        "its copy of `low` is not the same build as that of an image it is loaded with"),
    "nofp": ([(PLUG_MANIFEST, "[modules]", "[build]\nnofp = true\n\n[modules]")], "`[build] nofp` is true, and false for its `host`"),
    "suspends": ([("api/api.vst", "@stack(max: 4096) public func rest", "public func rest")], "`rest` is in the interface of its package and suspends, and so declares a budget"),
    "budget": ([(PLUG, "@stack(max: 8192) public func wait", "@stack(max: 64) public func wait")], "and its budget is 64"),
    "host-budget": ([("api/api.vst", "@stack(max: 4096)", "@stack(max: 9000)")], "and its budget is 8192"),
    "not-an-fn": ([("host/inner.vst", "module host.inner\n", "module host.inner\nimport image\npublic func bad(_ one: image.Image) throws(image.LoadError) -> Int { try one.find(\"a\") }\n")], "is an `fn` type"),
    "a-parameter": ([("host/inner.vst", "module host.inner\n", "module host.inner\nimport image\npublic func bad[F: Escapable](_ one: image.Image) throws(image.LoadError) -> F { try one.find(\"a\") }\n")], "is an `fn` type"),
    "signature": ([("host/inner.vst", None, "public func bad() -> StrConst { comptime { Type.of(Int).signature } }\n")], "signature"),
    "two-of-one-name": ([("plug/Vestra.toml", '"plug" = ["plug.vst"]', '"plug" = ["plug.vst"]\n"plug.Kind" = ["kind.vst"]'),
                         ("plug/kind.vst", "", "module plug.Kind\npublic func measured() -> Int { 1 }\n")],
                        "two of its entry points are named `plug.Kind.measured`"),
    "requirement-budget": ([(PLUG, None, "protocol Waits { @stack(max: 100) func wait() using Suspend }\nextension Kind: Waits {\n    @stack(max: 200) public func wait() using Suspend { Fiber.pause() }\n}\n")],
                           "declares a budget of 200, and its requirement in `Waits` has 100"),
    "used": ([(HOST_MANIFEST, 'uses = ["state"]', 'uses = ["state", "plug"]'), (HOST_MANIFEST, "[[image]]", 'plug = { path = "../plug" }\n\n[[image]]')], "`uses` names `plug`"),
}


def edited(folder: pathlib.Path, edits: list) -> None:
    for path, old, new in edits:
        file = folder / path
        file.parent.mkdir(exist_ok=True)
        if old is None:
            # With no text either, a program that does nothing.
            file.write_text("module host\nfunc main() {}\n" if new is None else file.read_text() + new)
        elif old == "":
            file.write_text(new)
        else:
            assert old in file.read_text(), (path, old)
            file.write_text(file.read_text().replace(old, new))


def loadable(vestrac: str, here: pathlib.Path, scratch: str) -> list:
    """Images that a program opens while it runs (§13.4)."""
    problems = []
    dll = "dylib" if HOST_OS == "macos" else "so"

    def run(*command, cwd):
        return subprocess.run([str(one) for one in command], cwd=cwd, capture_output=True, text=True, errors="replace", timeout=300)

    def build(what, folder, package, output, *flags):
        made = run(vestrac, "build", "--package", folder / package, "-o", output, *flags, cwd=folder)
        if made.returncode != 0:
            problems.append(f"{what}: does not build\n{made.stderr}{made.stdout}")
        return made

    def says(what, program, files, lines):
        ran = run(program, *files, cwd=program.parent)
        if ran.returncode != 0 or ran.stdout.splitlines() != lines:
            problems.append(f"{what}: expected {lines}, got status {ran.returncode}\n{ran.stdout}{ran.stderr}")

    for flags in [[], ["--release"]]:
        profile = "release" if flags else "debug"
        folder = pathlib.Path(scratch, "loadable-" + profile)
        shutil.copytree(here / "loadable", folder)
        out = folder / "out"
        out.mkdir()
        host, one, two = out / "host", out / f"one.{dll}", out / f"two.{dll}"
        made = build(profile, folder, "host", host, *flags)
        built = build(f"{profile}, one", folder, "plug", one, *flags)
        if problems:
            return problems
        if "`plug.any` is no entry point of the image `plug`, and cannot be found in it: it is generic (§13.4)" not in built.stderr:
            problems.append(f"{profile}: no warning of a generic function\n{built.stderr}")
        listed = run(*(["nm", "-gU"] if HOST_OS == "macos" else ["nm", "-D", "--defined-only"]), one, cwd=folder).stdout
        shown = [line.split()[-1].removeprefix("_" if HOST_OS == "macos" else "") for line in listed.splitlines() if line.strip()]
        if shown != ["_Vloadable"]:
            problems.append(f"{profile}: the image shows {shown}")
        again = out / f"again.{dll}"
        build(f"{profile}, again", folder, "plug", again, *flags)
        if again.read_bytes() != one.read_bytes():
            problems.append(f"{profile}: two builds of one image differ")
        # Two builds are open at once, and one of them twice.
        edited(folder, [(PLUG, "const step: Int = 10", "const step: Int = 20")])
        build(f"{profile}, two", folder, "plug", two, *flags)
        says(f"{profile}, several", host, [one, two, one], ["eleven", "twenty-one", "eleven"])
        says(f"{profile}, no file", host, [out / "none", out, one], ["file ", "file ", "eleven"])

        # Files that are not what was built.
        whole = one.read_bytes()
        bad = out / f"bad.{dll}"
        place = whole.index(b"VESTRA\0\0") + 12 + 300
        for what, text, said in [
                ("empty", b"", "file "), ("short", whole[:100], "format "), ("text", b"no image, but a text of some length, longer than a header is", "format "),
                ("cut", whole[:-1000], "format " if HOST_OS == "macos" else "digest "), ("changed", whole[:place] + bytes([whole[place] ^ 1]) + whole[place + 1:], "digest "),
                ("library", (out / f"libstate.{dll}").read_bytes(), "format ")]:
            bad.write_bytes(text)
            says(f"{profile}, {what}", host, [bad], [said])
        if HOST_OS == "macos":
            bad.write_bytes(whole)
            run("codesign", "-f", "-s", "-", "-i", "another.name", bad, cwd=folder)
            if bad.read_bytes() == whole:
                problems.append("the file was not signed again")
            says(f"{profile}, signed again", host, [bad], ["eleven"])
            # One byte of a load command, and one of the signature's hashes of pages.
            for what, at in [("a load command", 32 + 72 + 16 + 20), ("the signature", whole.rindex(b"\xfa\xde\x0c\x02") + int.from_bytes(whole[whole.rindex(b"\xfa\xde\x0c\x02") + 16:][:4], "big") + 5)]:
                bad.write_bytes(whole[:at] + bytes([whole[at] ^ 0x55]) + whole[at + 1:])
                says(f"{profile}, {what} changed", host, [bad], ["digest "])

        # C's functions, and one that no library has.
        edited(folder, [(PLUG, None, '@extern("C") func abs(_ n: Int32) -> Int32\n@extern("C") func vestra_has_none(_ n: Int32) -> Int32\n'
                         'public func far(_ n: Int32) -> Int32 {\n    // Safety: both take a number.\n    with Extern { abs(n) + vestra_has_none(n) }\n}\n')])
        build(f"{profile}, C", folder, "plug", bad, *flags)
        says(f"{profile}, C", host, [bad], ["function vestra_has_none"])
        edited(folder, [(PLUG, " + vestra_has_none(n)", ""), (PLUG, '@extern("C") func vestra_has_none(_ n: Int32) -> Int32\n', "")])
        build(f"{profile}, C alone", folder, "plug", bad, *flags)
        says(f"{profile}, C alone", host, [bad], ["twenty-one"])
        # What `@when` leaves out is no restriction's business, and a function that asks for a processor is none to find.
        edited(folder, [("plug/Vestra.toml", 'name = "plug"\n\n[modules]', 'name = "plug"\nfeatures = ["more"]\n\n[modules]'),
                        (PLUG, None, '@when(cfg.has("more")) extension Kind { @symbol("zork") static func zork() -> Int { 1 } }\n'
                                     '@cpu("%s") public func special(_ n: Int) -> Int { n }\n' % ("aes" if HOST_ARCH == "aarch64" else "avx2"))])
        made = build(f"{profile}, a feature that is off", folder, "plug", bad, *flags)
        if "`plug.special` is no entry point of the image `plug`, and cannot be found in it: it is `@cpu`" not in made.stderr:
            problems.append(f"{profile}: no warning of a `@cpu` function\n{made.stderr}")
        # In the other profile.
        other = folder / "other"
        other.mkdir()
        build(f"{profile}, the other profile", folder, "plug", other / f"plug.{dll}", *([] if flags else ["--release"]))
        ran = run(host, other / f"plug.{dll}", cwd=folder)
        if ran.returncode != 0 or ran.stdout.split(" ")[0] not in ["settings", "interface"]:
            problems.append(f"{profile}, the other profile: status {ran.returncode}\n{ran.stdout}{ran.stderr}")

        # A program that was built anew since.
        newer = pathlib.Path(scratch, "loadable-newer-" + profile)
        shutil.copytree(folder, newer)
        edited(newer, [("state/state.vst", "KEPT.fetchAdd(n) + n", "n + KEPT.fetchAdd(n)")])
        build(f"{profile}, the same interfaces", newer, "host", newer / "out/host", *flags)
        says(f"{profile}, the same interfaces", newer / "out/host", [one], ["eleven"])
        edited(newer, [("api/api.vst", "public let scale: low.Size", "public let scale: low.Size\n    public let more: Int")])
        edited(newer, [("host/host.vst", "api.State(total: 1, scale: low.Size(n: 3))", "api.made()"),
                       ("api/api.vst", None, "public func made() -> State { State(total: 1, scale: low.Size(n: 3), more: 0) }\n")])
        build(f"{profile}, another interface", newer, "host", newer / "out/host", *flags)
        says(f"{profile}, another interface", newer / "out/host", [one], ["interface api"])
        build(f"{profile}, built for it", newer, "plug", newer / f"out/one.{dll}", *flags)
        says(f"{profile}, built for it", newer / "out/host", [newer / f"out/one.{dll}"], ["twenty-one"])
        says(f"{profile}, built for a later one", host, [newer / f"out/one.{dll}"], ["interface api"])
        # A program that has the image's own package itself.
        linked = pathlib.Path(scratch, "loadable-linked-" + profile)
        shutil.copytree(folder, linked)
        edited(linked, [(HOST_MANIFEST, "[[image]]", 'plug = { path = "../plug" }\n\n[[image]]'), ("host/inner.vst", "module host.inner\n", "module host.inner\nimport plug\npublic func use() -> Int { plug.add(1) }\n")])
        build(f"{profile}, linked", linked, "host", linked / "out/host", *flags)
        says(f"{profile}, linked", linked / "out/host", [one], ["own plug"])

    for name, (edits, message) in LOADABLE_REFUSED.items():
        folder = pathlib.Path(scratch, "loadable-refused-" + name)
        shutil.copytree(here / "loadable", folder)
        edited(folder, edits)
        # An error of the host's is one of the image's too.
        made = run(vestrac, "build", "--package", folder / ("host" if name == "used" else "plug"), "-o", folder / "refused", cwd=folder)
        if made.returncode != 1 or message not in made.stderr:
            problems.append(f"{name}: expected {message!r}, got status {made.returncode}\n{made.stderr}{made.stdout}")
    return problems


# What is put into the library of `images/` for an audit to find.
AUDITED = """
/// Safe to call, and not in its interface how it is done.
public func peek() -> Int {
    // Safety: a constant's own address,
    // which is never written.
    with RawMemory { addr(TEN).load() + below(1) }
}
static TEN: Int = 10
func below(_ n: Int) -> Int { n * 2 }
// Entries of several lines, and a name with a tab in it.
@symbol(
  "odd\tname"
) func odd() -> Int { 3 }
func takes() using Gate, low.Plain[
    Int
] -> Int { 2 }
public capability struct Gate { let n: Int }
"""


def images_audit(vestrac: str, here: pathlib.Path, scratch: str) -> list:
    """An audit says the same of a library by its record as by its sources (§13.1)."""
    problems = []
    dll = "dylib" if HOST_OS == "macos" else "so"
    host = f"{HOST_ARCH}-{HOST_OS}"
    folder = pathlib.Path(scratch, "images-audit")
    shutil.copytree(here / "images", folder)
    with (folder / "shapes/shapes.vst").open("a") as source:
        source.write(AUDITED)
    with (folder / "app/app.vst").open("a") as source:
        source.write("func asks() -> Int { shapes.peek() }\n")
    out = folder / "out"
    out.mkdir()

    def run(*command):
        return subprocess.run([str(one) for one in command], cwd=folder, capture_output=True, text=True)

    def audit(*flags):
        made = run(vestrac, "audit", *flags, "--package", folder / "app")
        return made.returncode, made.stdout, made.stderr

    def lines(text):
        # By section, and the lines that belong to one place together.
        found = re.sub(r"\n    ", "  ", text.replace(str(folder.resolve()) + "/", "").replace(str(folder) + "/", ""))
        return sorted(one for one in found.splitlines() if not one.startswith("(in the image"))

    with (folder / "low/low.vst").open("a") as source:
        source.write("public capability struct Plain[T] { let n: Int }\n")
    # An `asm` block whose lines end as on Windows.
    (folder / "shapes/more.vst").write_bytes((folder / "shapes/more.vst").read_bytes()
                                             + b"func pause() {\r\n    // Safety: it does nothing.\r\n    with Asm {\r\n        asm {\r\n            \"nop\"\r\n            \"nop\"\r\n        }\r\n    }\r\n}\r\n")
    made = run(vestrac, "build", "--package", folder / "app", "-o", out / "app")
    if made.returncode != 0:
        return [f"does not build\n{made.stderr}{made.stdout}"]
    whole, stack = audit(), audit("--stack")
    for name, (status, text, said) in [("audit", whole), ("audit --stack", stack)]:
        if status != 0 or "error" in said:
            problems.append(f"{name}: status {status}\n{said}")
    frames = dict(re.findall(r"^(\S+): frame (\d+)", stack[1], re.M))
    depth = re.search(r"^app\.asks: frame \d+, depth (\d+)", stack[1], re.M)
    wanted = sum(int(frames[one]) for one in ["app.asks", "shapes.peek", "shapes.below"])
    if not depth or int(depth[1]) != wanted:
        problems.append(f"the depth through a library is {depth and depth[1]}, not {wanted}")
    for name in ["low", "shapes"]:
        shutil.rmtree(folder / name)
    manifest = folder / "app/Vestra.toml"
    manifest.write_text(manifest.read_text().replace('path = "../low"', 'interface = "../out"')
                        .replace('path = "../shapes"', 'interface = "../out"').replace('uses = ["shapes"]\n', ""))
    for name, before, after in [("audit", whole, audit()), ("audit --stack", stack, audit("--stack"))]:
        if after[0] != 0 or after[2] or lines(after[1]) != lines(before[1]):
            different = set(lines(before[1])) ^ set(lines(after[1]))
            problems.append(f"{name} from the record: status {after[0]}, differs in {sorted(different)}\n{after[2]}")
    if "which is never written." not in whole[1] or "capability struct Gate" not in whole[1]:
        problems.append(f"audit lacks a line\n{whole[1]}")
    record, library = out / f"shapes.{host}.vsta", out / f"libshapes.{dll}"
    kept, code = record.read_bytes(), library.read_bytes()
    for name, (file, data, message) in {
            "no-record": (record, None, "shapes.%s.vsta` is missing" % host), "no-library": (library, None, f"libshapes.{dll}` is missing"),
            "other-build": (library, code + b"\0", "is of another build than"), "cut": (record, kept[:-4], "is not a record of it"),
            "unsaid": (record, kept.replace(b"\nend\n", b"\nproblem shapes shapes/shapes.vst:1: an unsafe thing\nend\n"), "shapes.vst:1: an unsafe thing"),
            "other-package": (record, re.sub(rb"\npackage low \w+", b"\npackage app 00", kept), "the package `app` in the image `shapes` is another than")}.items():
        was = file.read_bytes()
        file.unlink() if data is None else file.write_bytes(data)
        for flags in [[], ["--stack"]] if name not in ("unsaid",) else [[]]:
            status, _, said = audit(*flags)
            if status != 1 or message not in said:
                problems.append(f"{name} {flags}: status {status}\n{said}")
        file.write_bytes(was)
    return problems


def image_stale_name(vestrac: str, scratch: str) -> list:
    """A library that the program does not read takes a C name of the program's."""
    folder = pathlib.Path(scratch, "stale-name")
    def package(name, source, uses, kind):
        (folder / name).mkdir(parents=True)
        (folder / name / f"{name}.vst").write_text(source)
        (folder / name / "Vestra.toml").write_text(
            f'[package]\nname = "{name}"\n[modules]\n"{name}" = ["{name}.vst"]\n[dependencies]\n' + "".join(f'{one} = {{ path = "../{one}" }}\n' for one in uses)
            + f'[[image]]\nname = "{name}"\nkind = "{kind}"\nuses = {json.dumps(uses)}\n' + (f'main = "{name}.main"\npanic = "abort"\n' if kind == "program" else f'exports = ["{name}"]\n'))
    package("low", "module low\npublic func hk() -> Int { 1 }\npublic func g() -> Int { hk() }\n", [], "library")
    package("lib", "module lib\nimport low\npublic func g() -> Int { low.g() }\n", ["low"], "library")
    package("app", 'module app\nimport lib\n@weak @symbol("hk") func hk() -> Int { 2 }\nfunc main() -> Int32 { (lib.g() * 10 + hk()).to[Int32]() }\n', ["lib"], "program")
    out = folder / "out"
    out.mkdir()
    dll = "dylib" if HOST_OS == "macos" else "so"
    def build(name, file):
        made = subprocess.run([vestrac, "build", "--package", str(folder / name), "-o", str(out / file)], capture_output=True, text=True)
        return [] if made.returncode == 0 else [f"`{name}` does not build\n{made.stderr}"]
    problems = build("app", "app")
    if problems or (ran := subprocess.run([out / "app"]).returncode) != 12:
        return problems or [f"status {ran}, not 12"]
    source = folder / "low" / "low.vst"
    source.write_text(source.read_text().replace("public func hk", '@weak @symbol("hk") public func hk'))
    problems = build("lib", f"liblib.{dll}")
    ran = subprocess.run([out / "app"], capture_output=True, text=True)
    if ran.returncode != 255 or "the symbol `hk` is defined in `" not in ran.stderr:
        problems.append(f"status {ran.returncode}, {ran.stderr!r}")
    # A C library calls back what the program has as `@weak`, with and without `objects`.
    called = folder / "called"
    called.mkdir()
    (called / "c.c").write_text("int prog_cb(int); int c_go(int x) { return prog_cb(x) + 1; }")
    (called / "o.c").write_text("int unrelated;")
    subprocess.run(["cc", "-shared", "-fPIC", *(["-undefined", "dynamic_lookup"] if HOST_OS == "macos" else []), called / "c.c", "-o", called / f"libcgo.{dll}"], check=True)
    subprocess.run(["cc", "-c", called / "o.c", "-o", called / "o.o"], check=True)
    package("one", "module one\npublic func one() -> Int { 1 }\n", [], "library")
    package("back", """module back
import one
@weak @extern("C") func prog_cb(_ a: Int32) -> Int32 { a + 40 }
// Safety: as in C.
@extern("C") func c_go(_ a: Int32) -> Int32
func main() -> Int32 {
    // Safety: it calls `prog_cb`.
    with Extern { c_go(one.one().to[Int32]()) }
}
""", ["one"], "program")
    shutil.copy(called / "o.o", folder / "back" / "o.o")
    manifest = folder / "back" / "Vestra.toml"
    for more in ["", 'objects = ["o.o"]\n']:
        manifest.write_text(manifest.read_text() + ('c-libraries = ["cgo"]\n' if not more else more))
        made = subprocess.run([vestrac, "build", "--package", str(folder / "back"), "-o", str(called / "back")], capture_output=True, text=True,
                              env={**os.environ, "LIBRARY_PATH": str(called)})
        ran = subprocess.run([called / "back"], cwd=called, env={**os.environ, "DYLD_LIBRARY_PATH": str(called), "LD_LIBRARY_PATH": str(called)}).returncode if made.returncode == 0 else None
        if ran != 42:
            problems.append(f"a call back, {more!r}: status {ran}, not 42\n{made.stderr}")
    # Objects that cannot be read for their names: broken, and of two forms of code.
    broken = bytearray(64)
    broken[:6] = b"\x7fELF\x02\x01"
    broken[40:48] = (0x7fffffffffffffff).to_bytes(8, "little")
    for what, data in [("broken", bytes(broken)), ("bitcode", b"BC\xc0\xde" + bytes(60)), ("universal", b"\xca\xfe\xba\xbe" + bytes(60))]:
        (folder / "back" / "o.o").write_bytes(data)
        made = subprocess.run([vestrac, "build", "--package", str(folder / "back"), "-o", str(called / "back")], capture_output=True, text=True)
        if made.returncode != 1 or what != "broken" and "cannot be read" not in made.stderr:
            problems.append(f"an object that is {what}: status {made.returncode}\n{made.stderr}")
    # A name of the compiler's own.
    manifest = folder / "low" / "Vestra.toml"
    manifest.write_text(manifest.read_text().replace('name = "low"\n[modules]', 'name = "_vestra"\n[modules]'))
    made = subprocess.run([vestrac, "check", "--package", str(folder / "low")], capture_output=True, text=True)
    if made.returncode != 1 or "the name of a package of the compiler's own" not in made.stderr:
        problems.append(f"a package `_vestra`: {made.stderr}")
    return problems


def image_case(vestrac: str, path: pathlib.Path, scratch: str) -> list:
    """A library and a program in one file: what it ends with or is told, then
    what it is about, then files after `=== package/file`. `package/image` is the
    end of a manifest, and `package/+` more of `[package]`, `package/x.c` is compiled to `x.o`. It is built with the
    sources, and then with the interfaces alone."""
    expect, _, rest = path.read_text().split("\n", 2)
    parts = re.split(r"^=== (.*)\n", rest, flags=re.M)[1:]
    packages = {}
    for name, text in zip(parts[::2], parts[1::2]):
        package, file = name.strip().split("/", 1)
        packages.setdefault(package, {})[file] = text
    problems = []
    folder = pathlib.Path(scratch, "case-" + path.stem)
    for package, files in packages.items():
        (folder / package).mkdir(parents=True)
        for file, text in files.items():
            if file not in ("image", "+"):
                (folder / package / file).write_text(text)
            if file.endswith(".c"):
                subprocess.run(["cc", "-c", folder / package / file, "-o", folder / package / (file[:-2] + ".o")], check=True)
        imports = {one for text in files.values() for one in re.findall(r"^import (\w+)", text, re.M)}
        image = files.get("image") or ('[[image]]\nname = "app"\nkind = "program"\nmain = "app.main"\nuses = ["lib"]\npanic = "abort"\n' if package == "app"
                                       else f'[[image]]\nname = "{package}"\nkind = "library"\nexports = ["{package}"]\n' if package == "lib" else "")
        (folder / package / "Vestra.toml").write_text(
            f'[package]\nname = "{package}"\n{files.get("+", "")}[modules]\n"{package}" = ["{package}.vst"]\n[dependencies]\n'
            + "".join(f'{one} = {{ path = "../{one}" }}\n' for one in sorted(imports)) + image)

    def build(what):
        made = subprocess.run([vestrac, "build", "--package", str(folder / "app"), "-o", str(folder / "out")], capture_output=True, text=True)
        if expect.isdigit():
            ran = subprocess.run([str(folder / "out")]).returncode if made.returncode == 0 else None
            if ran != int(expect):
                problems.append(f"{what}: status {ran}, not {expect}\n{made.stderr}{made.stdout}")
        elif made.returncode != 1 or expect not in made.stderr:
            problems.append(f"{what}: expected {expect!r}, got status {made.returncode}\n{made.stderr}{made.stdout}")
    build("with the sources")
    if "lib" in packages and not path.stem.startswith("embed"):
        made = subprocess.run([vestrac, "build", "--package", str(folder / "lib"), "-o", str(folder / "lib" / "liblib.x")], capture_output=True, text=True)
        if made.returncode != 0 and not expect.isdigit() and expect in made.stderr:
            return problems
        if made.returncode != 0:
            return problems + [f"the library does not build\n{made.stderr}"]
        for one in (folder / "lib").glob("*.vst"):
            one.unlink()
        shutil.copy(folder / "lib" / "liblib.x", folder / "lib" / ("liblib.dylib" if HOST_OS == "macos" else "liblib.so"))
        manifest = folder / "app" / "Vestra.toml"
        manifest.write_text(re.sub(r'path = "../lib"' if path.stem.startswith("beside") else r'path = "../\w+"', 'interface = "../lib"', manifest.read_text()).replace('uses = ["lib"]\n', ""))
        build("with the interface")
    return problems


def called_back(vestrac: str, scratch: str) -> list:
    """A C library that calls a function of the program by its name, in a program
    that uses a library of Vestra too (§13)."""
    folder = pathlib.Path(scratch, "images-called")
    for name, text, image in [
        ("lib", "module lib\npublic func one() -> Int { 1 }\n", '[[image]]\nname = "lib"\nkind = "library"\nexports = ["lib"]\n'),
        ("app", 'module app\nimport lib\n@extern("C") func prog_cb(_ a: Int32) -> Int32 { a + 40 }\n'
                '// Safety: as in C.\n@extern("C") func c_go(_ a: Int32) -> Int32\n'
                "func main() -> Int32 {\n    // Safety: plain integers.\n    with Extern { c_go(lib.one().to[Int32]()) }\n}\n",
         '[dependencies]\nlib = { path = "../lib" }\n[[image]]\nname = "app"\nkind = "program"\nmain = "app.main"\n'
         'c-libraries = ["cgo"]\nuses = ["lib"]\npanic = "abort"\n')]:
        (folder / name).mkdir(parents=True)
        (folder / name / f"{name}.vst").write_text(text)
        (folder / name / "Vestra.toml").write_text(f'[package]\nname = "{name}"\n[modules]\n"{name}" = ["{name}.vst"]\n{image}')
    (folder / "c.c").write_text("int prog_cb(int);\nint c_go(int x) { return prog_cb(x) + 1; }\n")
    made = subprocess.run(["cc", "-dynamiclib", "-undefined", "dynamic_lookup", "-install_name", "@rpath/libcgo.dylib", "-o",
                           str(folder / "libcgo.dylib"), str(folder / "c.c")], capture_output=True, text=True)
    if made.returncode != 0:
        return [f"the C library does not build\n{made.stderr}"]
    made = subprocess.run([vestrac, "build", "--package", str(folder / "app"), "-o", str(folder / "out")], capture_output=True, text=True,
                          env={**os.environ, "LIBRARY_PATH": str(folder)})
    ran = subprocess.run([str(folder / "out")]).returncode if made.returncode == 0 else None
    return [] if ran == 42 else [f"status {ran}\n{made.stderr}{made.stdout}"]


def copied_package(vestrac: str, scratch: str) -> list:
    """A package that the program and a library have a copy of each (§13.1)."""
    folder = pathlib.Path(scratch, "images-copies")
    for name, text, rest in [
        ("bits", "module bits\npublic struct Pair { public let a: Int; public let b: Int }\npublic func sum(_ p: Pair) -> Int { p.a + p.b }\n", ""),
        ("lib", "module lib\nimport bits\npublic func made() -> bits.Pair { bits.Pair(a: 1, b: 2) }\npublic func twice[T](_ v: T) -> Int { bits.sum(made()) * 2 }\n",
         '[dependencies]\nbits = { path = "../bits" }\n[[image]]\nname = "lib"\nkind = "library"\nexports = ["lib"]\ncopies = ["bits"]\n'),
        ("app", "module app\nimport bits\nimport lib\nfunc main() -> Int32 { if bits.sum(lib.made()) + lib.twice(true) == 9 { 7 } else { 1 } }\n",
         '[dependencies]\nbits = { path = "../bits" }\nlib = { path = "../lib" }\n[[image]]\nname = "app"\nkind = "program"\n'
         'main = "app.main"\nuses = ["lib"]\npanic = "abort"\n')]:
        (folder / name).mkdir(parents=True)
        (folder / name / f"{name}.vst").write_text(text)
        (folder / name / "Vestra.toml").write_text(f'[package]\nname = "{name}"\n[modules]\n"{name}" = ["{name}.vst"]\n{rest}')
    problems = []
    def build(what):
        made = subprocess.run([vestrac, "build", "--package", str(folder / "app"), "-o", str(folder / "out")], capture_output=True, text=True)
        ran = subprocess.run([str(folder / "out")]).returncode if made.returncode == 0 else None
        if ran != 7:
            problems.append(f"{what}: status {ran}\n{made.stderr}{made.stdout}")
    build("a copied package")
    manifest = folder / "app" / "Vestra.toml"
    manifest.write_text(manifest.read_text().replace('path = "../bits"', 'interface = ".."').replace('path = "../lib"', 'interface = ".."').replace('uses = ["lib"]\n', ""))
    gone = manifest.read_text()
    shutil.rmtree(folder / "lib")
    # The source of the copy may be here too, if it is the same build.
    manifest.write_text(gone.replace('bits = { interface = ".." }', 'bits = { path = "../bits" }'))
    build("a copied package with its source beside an interface")
    with (folder / "bits" / "bits.vst").open("a") as file:
        file.write("public struct More { public let a: Int }\n")
    made = subprocess.run([vestrac, "build", "--package", str(folder / "app"), "-o", str(folder / "other")], capture_output=True, text=True)
    if made.returncode != 1 or "its copy of `bits` is not the same build" not in made.stderr:
        problems.append(f"another build of a copied package: status {made.returncode}\n{made.stderr}")
    manifest.write_text(gone)
    shutil.rmtree(folder / "bits")
    build("a copied package with its source gone")
    return problems


def standard_library(vestrac: str, here: pathlib.Path, scratch: str) -> list:
    """The programs of `std/`, with `std` in a library."""
    root = pathlib.Path(scratch, "images-std")
    (root / "all").mkdir(parents=True)
    (root / "all" / "all.vst").write_text("module all\n")
    (root / "all" / "Vestra.toml").write_text(
        '[package]\nname = "all"\n[modules]\n"all" = ["all.vst"]\n[dependencies]\nstd = { toolchain = true }\n'
        '[[image]]\nname = "all"\nkind = "library"\nexports = ["std"]\n')
    problems, same = [], 0
    for source in sorted((here / "std").glob("*.vst")):
        text = source.read_text()
        module = source.stem
        if "\nfunc main(" not in text or "panic_handler" in text or f"module {module}\n" not in text:
            continue
        results = []
        for uses in ["", 'uses = ["all"]\n']:
            package = root / f"{module}{len(uses)}"
            package.mkdir()
            shutil.copy(source, package / source.name)
            (package / "Vestra.toml").write_text(
                f'[package]\nname = "{module}"\n[modules]\n"{module}" = ["{source.name}"]\n[dependencies]\nstd = {{ toolchain = true }}\n'
                f'all = {{ path = "../all" }}\n[[image]]\nname = "{module}"\nkind = "program"\nmain = "{module}.main"\npanic = "abort"\n{uses}')
            made = subprocess.run([vestrac, "build", "--package", str(package), "-o", str(package / "prog")], capture_output=True, text=True)
            if made.returncode != 0:
                results.append(("does not build", made.stderr))
                continue
            ran = subprocess.run([str(package / "prog"), "a", "bc"], capture_output=True, timeout=60, cwd=root)
            results.append((ran.returncode, ran.stdout.replace(str(package).encode(), b""), ran.stderr))
        if results[0] != results[1]:
            problems.append(f"{module}: {results[1]}\n  with `std` linked in: {results[0]}")
        elif results[0][0] != "does not build":
            same += 1
    return problems if same >= 12 else problems + [f"only {same} programs were compared"]


def loaded_by_system(vestrac: str, here: pathlib.Path, scratch: str, arch: str) -> list:
    """The shared objects that a system loads (§13.3, docs/17 §5)."""
    folder = pathlib.Path(scratch, "loaded-" + arch)
    shutil.copytree(here / "system", folder)
    shutil.copytree(here / "images", folder / "images")
    for name in ["low", "shapes", "app"]:
        manifest = folder / "images" / name / "Vestra.toml"
        text = manifest.read_text().replace("[modules]", f'targets = ["toy-aarch64", "toy-x86_64"]\n\n[modules]').replace('panic = "abort"\n', "")
        if name == "low":
            text += '\n[dependencies]\nplatform = { path = "../../platform" }\n'
        manifest.write_text(text)
    problems = []
    for flags in [[], ["--release"]]:
        out = folder / ("out" + "".join(flags))
        out.mkdir()
        made = subprocess.run(
            [vestrac, "build", "--package", str(folder / "images/app"), "--target", f"toy-{arch}", "-o", str(out / "app"), *flags],
            capture_output=True, text=True)
        if made.returncode != 0:
            return [f"does not build\n{made.stderr}{made.stdout}"]
        for file, soname, needed in [("app", [], ["libshapes.so"]), ("libshapes.so", ["libshapes.so"], [])]:
            what = f"{file} {' '.join(flags)}"
            read = subprocess.run([LLVM / "llvm-readelf", "-lW", "--dyn-syms", "-dr", out / file], capture_output=True, text=True, check=True).stdout
            def named(tag):
                return [line.split("[")[-1].rstrip("]") for line in read.splitlines() if f"({tag})" in line]
            if named("SONAME") != soname or named("NEEDED") != needed:
                problems.append(f"{what}: is {named('SONAME')} and needs {named('NEEDED')}")
            for bad in ["(INIT", "(FINI", "TEXTREL", "INTERP", "(GNU_HASH)", "(RELR)", " TLS "]:
                if bad in read:
                    problems.append(f"{what}: has `{bad}`")
            kinds = set(re.findall(r"R_(?:AARCH64|X86_64)_(\w+)", read))
            allowed = {"RELATIVE", "ABS64", "GLOB_DAT", "JUMP_SLOT"} if arch == "aarch64" else {"RELATIVE", "64", "GLOB_DAT", "JUMP_SLOT"}
            # Names are cut in this listing.
            if not {one.replace("JUMP_SLO", "JUMP_SLOT").replace("TT", "T") for one in kinds} <= allowed:
                problems.append(f"{what}: has relocations {kinds}")
            pages = []
            for line in read.splitlines():
                one = line.split()
                if one and one[0] == "LOAD":
                    rights, offset, address, size = "".join(one[6:-1]), int(one[1], 16), int(one[2], 16), int(one[4], 16)
                    if offset % 4096 or address % 4096 or "WE" in rights:
                        problems.append(f"{what}: a segment at {one[1]} with {rights}")
                    pages.append(range(offset // 4096, (offset + size + 4095) // 4096))
            if any(set(a) & set(b) for i, a in enumerate(pages) for b in pages[i + 1:]):
                problems.append(f"{what}: two segments share a page of the file")
            symbols = [line.split() for line in read.splitlines() if len(line.split()) == 8 and line.split()[4] == "GLOBAL"]
            defined = {one[-1] for one in symbols if one[6] != "UND"}
            missing = {one[-1] for one in symbols if one[6] == "UND"}
            if file == "app" and defined != {"vestra_start", "vestra_start_error"}:
                problems.append(f"{what}: shows {sorted(defined)}")
            if file != "app" and missing != {"__vestra_panic", "_Vrecord:root"}:
                problems.append(f"{what}: takes {sorted(missing)} from others")
    # The list of what the system has to apply, which leaves no file.
    made = subprocess.run([vestrac, "build", "--package", str(folder / "images/app"), "--target", f"toy-{arch}", "--relocations"],
                          capture_output=True, text=True, cwd=folder / "out")
    subprocess.run([vestrac, "build", "--package", str(folder / "images/app"), "--target", f"toy-{arch}", "-o", str(folder / "listed")],
                   capture_output=True, check=True)
    read = subprocess.run([LLVM / "llvm-readelf", "-rW", folder / "listed"], capture_output=True, text=True, check=True).stdout
    wanted = len(re.findall(r"^[0-9a-f]{16} ", read, re.M))
    listed = [line.split() for line in made.stdout.splitlines()]
    if made.returncode != 0 or wanted == 0 or len(listed) != wanted or any(len(one) != 4 for one in listed):
        problems.append(f"`--relocations` lists {len(listed)} of {wanted}\n{made.stdout}{made.stderr}")
    if sorted(one.name for one in (folder / "out").iterdir()) != sorted(["app", "libshapes.so", f"low.toy-{arch}.vsti", f"shapes.toy-{arch}.vsti", f"shapes.toy-{arch}.vsta"]):
        problems.append(f"`--relocations` leaves {sorted(one.name for one in (folder / 'out').iterdir())}")
    # The system's image is audited with what it loads, which does not name its packages.
    made = subprocess.run([vestrac, "audit", "--unsafe", "--linkage", "--package", str(folder / "images/app"), "--target", f"toy-{arch}"],
                          capture_output=True, text=True)
    if made.returncode != 0 or made.stdout.count("(in the image `root`)") != 2 or "\nbase/start.vst:" not in made.stdout or "@panic_handler on" not in made.stdout:
        problems.append(f"`audit`: status {made.returncode}\n{made.stdout}{made.stderr}")
    made = subprocess.run([vestrac, "audit", "--stack", "--package", str(folder / "images/app"), "--target", f"toy-{arch}"], capture_output=True, text=True)
    if made.returncode != 0 or [one for one in made.stdout.splitlines() if one.startswith("==")] != [f"== stack of `{one}` ==" for one in ["root", "shapes", "app"]]:
        problems.append(f"`audit --stack`: status {made.returncode}\n{made.stdout}{made.stderr}")
    # What no image has is found when it is built.
    with (folder / "images/app/app.vst").open("a") as out_file:
        out_file.write('@extern("C") func nowhere() -> Int32\npublic func lost() -> Int32 {\n    // Safety: it is never called.\n    with Extern { nowhere() }\n}\n')
    made = subprocess.run(
        [vestrac, "build", "--package", str(folder / "images/app"), "--target", f"toy-{arch}", "-o", str(folder / "lost")], capture_output=True, text=True)
    if made.returncode != 1 or "nothing that it is loaded with defines `nowhere`" not in made.stderr:
        problems.append(f"a symbol that is nowhere: status {made.returncode}\n{made.stderr}")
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
        if not wanted or "images" in wanted:
            for name, test in [
                    ("images", lambda: images(vestrac, here, scratch)), ("images-copies", lambda: copied_package(vestrac, scratch)),
                    *([("images-called", lambda: called_back(vestrac, scratch))] if HOST_OS == "macos" else []),
                    ("images-loadable", lambda: loadable(vestrac, here, scratch)),
                    ("images-std", lambda: standard_library(vestrac, here, scratch)),
                    *[(f"images-{one.stem}", lambda one=one: image_case(vestrac, one, scratch)) for one in sorted((here / "image_cases").glob("*.txt"))],
                    ("images-audit", lambda: images_audit(vestrac, here, scratch)),
                    ("images-stale-name", lambda: image_stale_name(vestrac, scratch)),
                    *[(f"images-loader-{arch}", lambda arch=arch: loader(vestrac, here, scratch, arch) + loader_refusals(vestrac, here, scratch, arch))
                      for arch in SYSTEM_MACHINES if shutil.which("ld.lld") and shutil.which(SYSTEM_MACHINES[arch][0][0])],
                    *[(f"images-{arch}", lambda arch=arch: loaded_by_system(vestrac, here, scratch, arch))
                      for arch in SYSTEM_MACHINES if shutil.which("ld.lld")]]:
                total += 1
                problems = test()
                if problems:
                    failed += 1
                    print(f"{name}: " + "\n  ".join(problems))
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
