# RFD 11: a system's image that can be loaded anywhere, and four gaps in §13

State: **accepted** 2027-01-01, and built. Written 2027-01-01, against `vestrac` at `f30e911`.
Nothing of §13.3 was built then. An exception to the feature freeze.

## The problem

§13.3 lets a target name a `system`: an image that has the entry, the loader and the
panic handler, and that every program for the target is loaded with. Setting
it against a real loader ([docs/17](../17-vectraos-libraries.md)) found one rule
that makes such a system impossible to build, and four places where the text does not
say what a loader has to know.

**1. The system's image cannot be position independent.** §13.2: "`pie` is an
error on an image without an `entry`, on one that has `exports`, on a target that
names a `system` or is not 64-bit, and on a `uefi` target." The system's image is
for such a target and has `exports`, so it is refused twice. A program that
stands alone beside the system (§13.3) is refused once.

Without `pie` it runs at one fixed address, in every process. A system that
places its images at random addresses cannot use that, and neither can one whose
kernel chooses the address.

**2. Thread-locals: where is each block?** §13.3 owes each thread "the
thread-local block of every image loaded with the program, at a fixed offset from
the thread pointer". An executable has its offsets built into its code, which
assumes that its block comes first. The system's image is an executable. The text does
not say that its block is the one that comes first.

**3. What is a library called?** §13.1: "All images are found, checked and bound."
It does not say what an image says of the ones that it needs, so a loader cannot know
which files to open.

**4. Who writes the addresses?** §13.1: a pointer into another image "is filled
in by the loader or by the start function". A loader that makes constant data
read-only has to do so before it calls the start function. If that then writes
there, it faults.

**5. Was it refused?** `vestra_start` returns -1 if the images do not fit, and the
status of `main` otherwise. `main` may return -1.

## Evidence

- **VectraOS**, the Vestra tree, 2027-01-01. Its loader is one image in each process, mapped
  at a random address. All of its freestanding images are `pie` today. It needs
  shared libraries for step 7 of its milestone 3. Points 2 to 5 came from comparing its
  design, and the C loader that carries it out, with §13.
- RFD 8 introduced the rule of point 1. It gives no reason for it, and was written
  when nothing of §13.3 was being built.

One project, and the only one that has asked for a `system`.

## Proposal

**1.** In §13.2, `pie` is an error "on an image without an `entry`, on a target that is not
64-bit, and on a `uefi` target". The two other conditions go. What §13.2 says of a `pie`
image holds for the system's image too: it applies its own relocations, before it reads
a `static` or `const` that holds an address. It has a table of dynamic symbols besides, for what it
exports.

Programs with a `main`, libraries and `loadable` images are not `pie` images. They are shared
objects (§13.3), and the system relocates them.

**2.** In §13.3, item 3 gains: "The block of the system's image is the first: it lies where the ELF
convention of the architecture puts that of the executable. The others follow in any order."

A program that stands alone has its own block there, since nothing else is loaded.

**3.** In §13.3, item 2 gains: "A library `ui` is the file `libui.so`, and says so in its `DT_SONAME`. Every
image names the libraries it was built against in `DT_NEEDED`. The system's image is not named,
as it is there already. Where the system looks for a file is its own business." And in §13.2:
two libraries that a program is loaded with, of either kind, may not have one name.

**4.** In §13.1, after the sentence quoted: "On a system of §13.3 it is always the loader. The start
function writes only to variables."

**5.** In §13.1, on the start function: "Whether it refused is told by `vestra_start_error` and not
by the -1, which `main` may return too."

The grammar and the type system are unchanged.

## What was tried

Point 1, 2 and 4, with C in place of Vestra, `clang` and `ld.lld`, for `aarch64` and `x86_64`:

- A root image linked with `-pie --no-dynamic-linker` and a few exported symbols has relative
  relocations only, as §13.2 demands of `pie`, and a table of dynamic symbols.
- A library that calls it, reads a variable of it, holds the address of one of its functions in
  constant data and has a thread-local needs these relocations and no others: absolute 64-bit, `GLOB_DAT`,
  `JUMP_SLOT`, and an offset from the thread pointer. VectraOS's loader accepts all four, and with them everything
  can be filled in before the start function runs.
- Linked against root as a file, the library names it in `DT_NEEDED`, which point 3 does not want. Linked
  without it, it does not, and then the compiler has to report a symbol that no image has.

The images were linked and their headers read. Nothing was loaded or run.

## Soundness

- Point 1 carries the duty of §13.2 to one more image: an address in data that is read before the
  relocations are applied is wrong, and nothing checks for it. That is a condition of §15 already.
- Points 2 to 4 are conditions on whoever writes a system, and belong to what §15 assumes. A system that breaks
  point 2 gives a thread the wrong memory for a `@thread_local`, without a fault. So the test system must have
  thread-locals in root, in the program and in a library, with different alignments.

## Cost

Small by itself: two conditions in the manifest check, and text. The work is in §13.1 and §13.3, which are
specified and not built; docs/17 §6 has the stages.

One consequence for the compiler, with no change to the specification. In a `pie` image the method
tables behind `dyn` values hold 32-bit distances, and elsewhere they hold addresses. A `dyn` value may pass from
root to a library and back, so all images for a target with a `system` must have tables of one form. Distances
are the better one: they keep what §13.2 promises of `pie`, and a table of addresses would be
relocated, and so private, in every process. An entry for a method in another image is then the distance
to a small adapter in the image of the table.

## Against

- It settles details for a feature that has one user and no implementation. Building it may show that something
  here is wrong.
- Point 3 fixes the names of files, which could be left to each system. Then each would need a
  list from its build tool to say which file holds which library.

## Alternatives

- **The system's image as a shared object,** which the kernel or the spawner relocates. Then `pie` needs no change.
  But whoever starts a process has to apply relocations and lay out thread-locals for it, outside the process, which VectraOS
  gave up on purpose.
- **A small loader that stands alone, and the runtime as a library.** This is the C design. The loader is then not the
  system's image, needs `pie` all the same, and the two meet through a table that no compiler checks.
- **For point 5, another number than -1.** `main` may return any `Int32`.
- **For point 4, the start function makes the data read-only itself.** It would have to call the system before
  the checks have passed, which §13.1 forbids.

## Recommendation

Accept all five. Point 1 is needed before anything of §13.3 can be built for VectraOS; the others cost
nothing now, and would be hard to change once a loader depends on a guess.

## Decision

Accepted as written by the owner, 2027-01-01. It is in `SPEC.md` §13.1 to §13.3.
Points 2 to 5 concern images that a system loads, which are built since ([17](../17-vectraos-libraries.md) §6).
