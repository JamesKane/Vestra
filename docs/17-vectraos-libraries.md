# 17. Shared libraries for VectraOS: a design note

2027-01-01. The owner has accepted the five answers of §7; [RFD 11](rfd/0011-a-system-that-is-loaded-anywhere.md),
which carries the changes of §4, is accepted. Stage 1 of §6 is built. It answers VectraOS's open question
VQ4: its loader ([system §11]) was designed for C libraries, and SPEC §13 has rules of its own, so which gives
way? It also lists what SPEC.md has to change, and the order of building.

"§13.x" is SPEC.md; "VectraOS §n" is `docs/design/system.md` in `VectraOS-workspace/VectraOS-Vestra`.
Its request is `docs/compiler/libraries.md` there.

[system §11]: ../../VectraOS-workspace/VectraOS-Vestra/docs/design/system.md

## 1. In short

- VectraOS's root image is the **system's image** of §13.3: loader, heap, threads, thread-local storage and
  panic handler in one. It stays mapped, as `ld` does today.
- The loader keeps every check on the ELF file. Whether interfaces fit is checked by `vestra_start`.
- `dlopen` becomes `loadable` images (§13.4). `dlclose` goes, and so do initializers and TLS descriptors.
- SPEC.md needs five changes (§4 below). The first one blocks everything: **as §13.2 stands, the root image
  cannot be built**, since an image with `exports` may not be `pie`, and VectraOS maps it at a random address.

## 2. What the processes look like

| Image | Kind in the manifest | Form |
|---|---|---|
| root: entry, loader, start arguments, heap, threads, TLS, panic | `program` with `entry`, `exports` and `pie` | static PIE with a table of dynamic symbols; relocates itself |
| a program | `program` with `main` | ELF shared object with `vestra_start` |
| a library (ipc, ui, text, an app's own) | `library` | ELF shared object |
| a plugin | `loadable` | ELF shared object |
| userboot, bootfs, the remote set | `program` with `entry` and `pie` | static PIE that stands alone |

Starting a program:

1. The spawner maps root and hands it the startup block, as in VectraOS §7.1.
2. Root relocates itself. It reads the program and the libraries it names, and makes the ELF checks on read-only
   mappings.
3. It lays out thread-local storage, maps the images, relocates and binds them, and makes their constant
   data read-only.
4. It calls `vestra_start`, which compares the interfaces and runs `main`.

## 3. What gives way

| VectraOS §11 | Decision proposed | Why |
|---|---|---|
| `ld` and the C runtime are two images that meet through a table, `lib/ldabi` | **One root image.** The table goes | §13.3 wants one image with the entry and the panic handler, and it may not have `uses`. VectraOS desktop §3.12 already describes "one user runtime, the root image" |
| The loader compares interface hashes before anything is mapped to run | **`vestra_start` does**, after binding and before `main` | The records belong to the compiler. No other code of the program has run by then, and the message names the package |
| The hash covers a library's public headers, with inline bodies | **The compiler's hash** (§13.1) | It also covers private fields, generic bodies and `const` values, all of which a user is compiled against. An edit inside an ordinary function still leaves it alone |
| Notes `needs` and `interface` | **The record** (§13.1) | One place for it |
| A note with the stamp of the kernel's interface, in each image | **In the root image only** | Whatever calls the kernel does so through a package that root exports, so the hash of that package stands for the stamp. `@section(".note.…")` on a `static` already gives a `PT_NOTE` segment (tried with a `pie` image) |
| `DT_INIT`, initializers in dependency order, no lock held while they run | **None.** Refused, as now | No code of a Vestra image runs while it loads |
| `dlclose` unmaps | **No `dlclose`** | An `fn` or a `StrConst` may point into the image for ever (§13.1) |
| A plugin may have thread-locals, by TLS descriptors | **It has none**, and no state at all | §13.4. State is the host's, which passes it in |
| The program's TLS block comes first | **Root's does** | Root is an executable, so its offsets are fixed when it is linked. All others take theirs by relocation |
| `dlsym` | **`Image.find`**, which compares the whole type | §13.4 |

**What stays:** the spawner maps one image; W^X, RELRO, random bases and guard pages; every symbol bound at load; the
list of accepted relocations, less `TLSDESC`; no two images export one name; who may load what; text shared
between processes; the code map for crash records; fuzzing of the ELF parser.

**What it costs.**

- A change to what root *exports* means building nearly every program again. A change inside its functions does not. The
  compiler keeps no results between runs, so this will be felt; keep root's exports small.
- A wrong library is found a little later than today, when it is already bound. If a symbol is missing, the loader finds
  that first and can only name the symbol, which carries its package's name.
- A plugin that is opened again and again in new builds uses memory until the program ends. Opening
  the *same* file twice should give back the same image: that is for root's open function to do.

## 4. What SPEC.md has to change

These are corrections to §13.1 to §13.3. [RFD 11](rfd/0011-a-system-that-is-loaded-anywhere.md) has the wording.

1. **`pie` where there is a system.** Allow it on the system's image, with `exports`, and on a program that stands
   alone. Today `pie` is an error with `exports` and on any target that names a `system`. RFD 8 left both out
   without giving a reason; no system existed to need them. Root then applies its own relocations
   before it reads such a `static`, as §13.2 already demands of a `pie` image.
2. **Order of thread-local blocks.** The system's image comes first: nearest the thread pointer,
   as the executable does in the ELF convention of each architecture. §13.3 says only "at a fixed offset".
3. **How an image names another.** §13.1 says that images "are found" and not by what. Proposal: a library `ui` is
   `libui.so`, with that `DT_SONAME`, and its users have a `DT_NEEDED` for it. The system's image is
   in no list, since it is there already.
4. **Who fills in addresses.** §13.1 says "the loader or the start function". On a system of §13.3, always the
   loader: by the time `vestra_start` runs, constant data is read-only.
5. **Telling a refusal from a status.** `vestra_start` returns -1 if it refuses, which `main` may return too. Say that
   `vestra_start_error` decides.

## 5. What the compiler must produce

| Subject | Requirement |
|---|---|
| Relocations, arm64 | `RELATIVE`, `ABS64`, `GLOB_DAT`, `JUMP_SLOT`, `TLS_TPREL64` |
| Relocations, amd64 | `RELATIVE`, `64`, `GLOB_DAT`, `JUMP_SLOT`, `TPOFF64` |
| Where they lie | in writable segments only; `Rela` form, not packed |
| Segments | page size 4096, each starting on a page in the file too (`separate-loadable-segments`); none writable and executable; stack not executable; RELRO |
| Symbols | a SysV hash table, which VectraOS's ELF reader uses; only interface items exported, and `vestra_start` and `vestra_start_error` of a program; nothing left undefined that no named image has |
| Names | `DT_SONAME`, and `DT_NEEDED` for each library. Root is not in `DT_NEEDED`, so it is not given to the linker, and the compiler itself reports a symbol that no image has |
| Method tables | one form in all images for the target. Today a `pie` image has 32-bit distances and every other has addresses, so a `dyn` value from root would be misread in a library. Distances everywhere, with an adapter for a method in another image |
| Absent | initializers, copy relocations, indirect functions, lazy binding |
| `build --relocations` | lists them for every kind, so that `vx` can hold an image to this table |

The segment rule needs attention: a `c-library` built for Linux today has segments that do not start
on a page in the file, which VectraOS refuses.

## 6. Order of building

Each stage ends with its tests passing on both architectures and a review by someone who did not write it. Earlier
reviews of this compiler each found memory safety holes that the tests had missed.

| Stage | What | Shown by |
|---|---|---|
| 0 | RFD 11, accepted | – |
| 1 | `system` in a target; the system's image, `pie` with `exports`; programs that stand alone | a root image boots in QEMU and finds its own exports |
| 2 | interface files and their hash; kind `library`; `uses` | a user compiles from the interface file with the library's source gone; the hash is equal for two builds, and changes for each kind of edit that §13.1 lists |
| 3 | records, `vestra_start`, the relocation listing | a small test loader runs a program with two libraries; the refusals below |
| 4 | `@thread_local` across images, `audit` over all images | threads started before and after |
| 5 | `loadable` images and the package `image` | a plugin opens, a function is found, and one built against another interface is refused |

**The test system** lives in this repository, as `RunTests/boot` does, with a loader of a few hundred lines. The
example in VectraOS's request only shows that three images build. It must also cover:

- a `dyn` value made in root and called in a library, and the other way;
- thread-locals in root, the program and a library, with different alignments;
- a generic function and a generic type from a library, and a conformance declared in one image and used in another;
- one `static` seen by three images at one address;
- a type that is not generic destroyed by another image;
- a call between images from a fiber;
- refused, each naming the package: a changed private field, a changed generic body, another stack factor, a package
  with two homes, two conformances for one type and protocol.

Not in the plan: replacing libraries in running programs (§13.5), which VectraOS decided against (decision 47), and
`c-library` images for its targets, which nothing there asks for.

**Timing.** VectraOS needs this for step 7 of its M3, which may run beside its M4. Until then its programs can stand
alone. M2 and steps 1 to 6 of M3 need none of it.

### Stage 1, as built (2027-01-01)

- `system` in a `[[target]]`. The manifest it points to is read, and the image has to be a `program` with an
  `entry` for that target. What the system would load is checked, with a warning that it is not built.
- The system's image exports the functions and `static`s of its `exports` that users do not compile themselves:
  `public`, not generic, not `comptime`, not `@inline(.always)`. Without `pie` it has the same table.
- **Names** are the same in every build: `_Vroot.answer` for a function or a `static`, `_Vroot:Counter.step` for a
  method, `_Vroot:base.Tally.mine` for a method on a type of the module `base`, and
  `_Vbase:core.Int.next` for one on a type of the language. Nothing outside the
  compiler should rely on them.
- Method tables hold distances in every image for such a target.
- Without a `linker-script`, code, constants and data of a `pie` image for such a target are on pages of their own.
- Each program with an `entry` in a package is built, so `-o` needs a package with one.
- It was reviewed independently on the same day. The review found no hole in memory safety and seven defects,
  which are fixed: exports that were missing or refused because of their names, a `@weak` item that gave way and was
  not exported, an image not built without a word, and checks of a target that were too loose.
- **Left to stage 2**, where the interface file settles what it is: the conformances and destruction of exported types, items
  that are not `public` and that an exported generic body reaches, and the rule that signatures name only exported types.
  A `@thread_local` is not exported; its function comes with stage 4. `@stack(max: N)` on an ordinary function,
  which §13.1 asks of one that suspends, is refused by the compiler today.
- Shown by `RunTests/run.py system`: on `aarch64` and `x86_64`, in debug and release, the image is loaded
  where it was not linked, relocates itself, and finds and calls its exports through its own table.

## 7. Decided by the owner, 2027-01-01

All five as recommended, and RFD 11 as written.

| # | Question | Answer |
|---|---|---|
| 1 | Is the loader part of one root image with the runtime? | Yes |
| 2 | May the interface check come after binding, in `vestra_start`? | Yes |
| 3 | Does `dlclose` go? | Yes |
| 4 | Are plugins part of this work? M3's exit criteria ask for one, and the request says "later" | Yes, as stage 5; M3 is done when it is |
| 5 | May RFD 11 be written, with the five changes of §4? | Yes. It is an exception to the feature freeze |

So VectraOS changes its §11.1 to §11.5 and §11.8, the exit criteria of M3 that speak of thread-locals
across `dlopen`, and closes VQ4. Its `status.md` should say that only step 7 of M3 waits for the compiler.
