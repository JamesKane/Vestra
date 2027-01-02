# 17. Shared libraries for VectraOS: a design note

2027-01-01. The owner has accepted the five answers of §7; [RFD 11](rfd/0011-a-system-that-is-loaded-anywhere.md),
which carries the changes of §4, is accepted. Stages 1 and 2 of §6 are built. It answers VectraOS's open question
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

### Stage 2, as built (2027-01-01)

- **The interface file** is `<package>.<target>.vsti`, beside the library. It is the source of what a user
  needs, which the ordinary parser reads: each `public` item and whatever the bodies that users compile reach.
  Every other body is written `...`, a `static` has no value, and a `deinit` of a type that is not generic has no body.
  Line breaks stay, so a panic names the right line. Before the text stand the compiler (the hash of its own file),
  target, stack factor, `nofp`, profile, features, options, the packages that come with the library, and the
  hash of each interface the library was built against.
- **The hash** is over that configuration and the tokens of the text, with which of them begin a line. Comments, the
  numbers of lines and the insides of opaque bodies are not in it. An item that is not `public` is kept if its *name*
  is used in the text, whatever it is, so the hash may change a little more often than it has to. A method that a
  conformance uses is kept too, `public` or not (§7.3). The methods that are left out are listed by name, and a user's own
  conformance that would have used one is an error. So are the methods that one package adds to a type of another:
  a conformance has to use the same methods in every image, or the build fails. These lists are in the hash, so adding
  a method that is not `public` may change it.
- **A library** has what it exports and what that needs, and not the rest of the package it is listed in. Its
  interface is compiled once more as a user would, with nothing else at hand, so what it lacks is an error when the
  library is built.
- **`uses`** builds the libraries too, beside the program. The program is checked first with all sources, as before,
  and then with the interfaces alone. **`interface`** dependencies work with the sources gone.
- **`copies`** puts the whole source of a package into a file of the same kind. `std` cannot be copied, since it
  has `@symbol` items; a library that is used by a program that uses `std` has to export it. The hash of each copy
  is recorded, and is part of the hash of an interface that names its types: two that differ are refused.
- **Refused when built:** a package with two homes, interfaces of another compiler, target, stack factor or `nofp`,
  another feature or option than asked for, libraries that use each other, two libraries of one name, a second
  `@panic_handler`, a symbol that no image has, and a `@symbol` or C name that two images define. That last check does
  not see the C `objects` of a hosted Linux program, whose names the system's loader may put before a library's.
- **For a system** (§13.3) programs and libraries are shared objects as §5 asks. For macOS and Linux they are
  ordinary shared libraries, found beside the program, which is how most of this is tested.
- **Not built, and refused:** an opaque function in an interface that suspends or has a `some` result, `embedBytes` in
  an interface or a copied package, a `c-library` for a system, and, until stage 4, a `@thread_local` in what a system loads or from another image.
- **Left to stage 3**, which has it: whether the libraries that a program is *loaded* with are those it was built with.
- Shown by `RunTests/run.py images`: a program and a library exchange `dyn` values, closures, errors and values that the other one
  destroys; the same with the sources gone; the programs of `RunTests/std` with all of `std` in a library, which
  behave as with `std` linked in; the refusals; the form of the shared objects for both architectures. Each kind of
  edit that §13.1 lists is a case of `InterfaceTextTests`.
- **Reviewed** independently on 2027-01-01. The review found six holes in memory safety, four of them shown by
  programs that ran: a private method of a conformance that users did not see, copies of different builds (three of the six), a
  symbol of the program in the place of a library's, and a comment that swallowed an attribute. They and nine lesser
  findings are fixed, and most are cases in `RunTests/image_cases`. A second review, of the fixes, found one more hole
  (a method that a third package adds), a crash that the fixes had caused, and three lesser defects, also fixed.
  The review of stage 3 covered those last fixes, and found one hole in them.

### Stage 3, as built (2027-01-01)

- **The record** of an image is the constant `_Vrecord:<image>`, which a library and the system's image export and a
  program keeps to itself. It starts with `VESTRA\0\1` and the hash of the compiler. Then come the target, `nofp` and stack
  factor; the packages, with the hashes of the interfaces that it exports; the hashes of the interfaces it was built
  against; its copies; its conformances; the C names that other images see; and the address of the record of each image it was built against.
- **Every message is a text in a record**, written when the image is built. So the check composes nothing and needs no memory.
- **The check** is written in Vestra (`StartCheck.swift`) and compiled into each program that is one of several images.
  `vestra_start` calls it, and it follows the records from the program's own. Past the mark and the compiler's hash it reads a record only if
  those are its own. It writes only to two words that each record has for a list of the images found.
- **Refused at the start:** an image of another compiler or with other settings, an interface that changed or that no image
  has, a package with two homes, copies of different builds or whose conformances use different methods, two conformances of
  one type and protocol, and one C name in two images.
  A conformance with methods of its own changes an interface more often than not, and is then refused for that.
- **On macOS and Linux** the program writes the reason to the standard error and ends with -1.
- **`build --relocations`** lists each relocation of what a system loads: offset, kind, symbol or `-`, and addend.
  Without `-o` it leaves no file. A kind that §5 does not list fails the build, listed or not, as do initializers.
- **Left to stage 5:** the address of each exported item in the record, which only the package `image` (§13.4) reads.
- Shown by `RunTests/loader`, a small system that boots in QEMU on both architectures. Its image loads a program and two
  libraries from ELF files in memory, binds them and calls `vestra_start`. The program checks `dyn` values each way, a generic
  type and function of a library, one `static` in four images, destruction in another image, and a fiber that calls other images.
  `LOADER_STALE` in `RunTests/run.py` has the refusals, and the changes that are none. `images` does the same with a stale library on the host.
- **Names that are refused** in an image that is one of several: a written name that starts with `_V`, which would stand for
  another image's item; `vestra_start` and `vestra_start_error`; `_init` and `_fini`, but for macOS; `__vestra_panic` in what is not the
  system or the program; and on macOS and Linux what the compiler's own code calls in the C library, unless it is private to a library.
  The system's image may use them for itself. No package may be called `_vestra`. Module-level `asm` and the
  `objects` of an image can still take such a name, for which their author vouches.
- **`@weak` and `objects`:** the compiler reads which names the objects define. A `@weak` item gives way to one of them, and is
  as any other if there is none, since macOS would share a weak name between images. An object that cannot be read is refused if the image
  has such an item, as is one that hides what an interface offers.
- **Reviewed** independently on 2027-01-01 in three rounds, with the last fixes of stage 2. The first found one hole in memory
  safety: on macOS a private `@weak` `static` of a library was replaced by the program's of that name, which a fix of stage 2 had
  caused. It also found two sets of images that started and did not fit (a C name that a library had taken since, and copies whose
  conformances use different methods), two that fitted and were refused, and lesser defects. The second round, of the fixes, found a crash in the
  refusal itself (a library's own `dprintf`), three regressions and lesser defects. The third found four minor ones. All are fixed, and
  nearly all have a test. The fixes of the third round have tests, and no review of their own.

### Stage 4, as built (2027-01-02)

- **A `@thread_local` of another image** is reached through a function of its home, `_Vgeo.TITLE:thread`, which returns where
  the calling thread's instance is. An image exports one for each thread-local in its interface, `public` or reached by a
  body that users compile. The variable itself is exported nowhere, also if an
  object of the library defines it. Within its home it is reached directly.
- **`module.NAME.access(f)`** was refused, also within one image: only the module of the variable could name it. It is accepted now,
  as §4.3 says "by `name.access(f)`" and says nothing of whose.
- **Relocations:** what a system loads has `TLS_TPREL64` or `TPOFF64` and no descriptor, and calls nothing for a
  thread-local. A C object that is compiled for the general model brings others, and the build refuses it.
- **What a system has to do** is in `RunTests/loader/root/root.vst`: `placed` lays out the blocks for both architectures, and `fill` copies
  them for a thread, once the relocations are applied, as a starting value may hold an address. A block's address has to
  equal that of its template but for a multiple of `p_align`, and `p_align` may be larger than a word. The
  system's own image finds its template by names in its `linker-script` (`root.ld`): the compiler's own script defines none.
- **The audit record** `<image>.<target>.vsta` is written beside each library: what `--unsafe`, `--capabilities`, `--asm` and `--linkage`
  list of every package in it, the frames of its functions, and the hash of the library's file. No compilation
  reads it, and it is in no hash.
- **`audit --package`** covers every image of a program: packages with their sources as before, then the system's image, then each
  library known by its interface, from its record. It fails, and says so, if a record is missing, cannot be read or is of another
  build than the library beside it.
  It also fails if two images have packages of one name that are not the same, of which it lists one.
- **`audit --stack`** lists each image, and the depth of a function counts what it calls in others.
- **On macOS** the system aligns thread-locals to 16 bytes at most, for C too, whatever `@repr(align(N))` asks for.
- Shown by `RunTests/loader`: thread-locals of the system, the program and a library, aligned to 32, 64 and 256 bytes, on two threads
  that were there before the images were loaded and one that came after, and a fiber that goes from one to another. On the host by
  `image_cases/beside-thread-local`, and for the audit by `images-audit`, which compares what is said from the sources with what is said from the record.
- **Reviewed** independently on 2027-01-02. The review found no hole in memory safety. It found one wrong result (`a.b.N.access(f)` where
  `a.b.N` is a module too), records that could not be read back if an entry had several lines or a tab, audits that left out a second
  package of one name without a word, and lesser defects. These are fixed.
  A second review, of the fixes, found no defect in them, and one older hole: `access` of a `@weak` `@extern` `@thread_local` that was missing
  read through a null address. The combination is refused now, and §4.3 says so, as the owner decided on 2027-01-02.
- **Left, and older:** `NAME.access(f)` in a `@nopanic` function passes the checks and ends in an internal error of the compiler.

### Stage 5, as built (2027-01-02)

- **Nothing in a `loadable` image is bound by a name of Vestra's.** It has a table of addresses, one for each item that it takes from the
  program's images, and `adopt` fills it from their records: a function is called through a jump of its own, and the address of a
  `static` is read from the table. So its dynamic table names no library of Vestra's and its relocations no symbol, but for C functions.
- **Its record** is a note, `.note.vestra` in ELF and `__TEXT,__vestra` on macOS, which can be read in a file before anything is mapped. It
  holds places and no addresses. Its symbol `_Vloadable` is the only one shown.
- **The record of every other image** now ends with the hash and address of each item that it exports, in order, and the address of the word
  where `vestra_start` leaves the program's record for the package `image`.
- **The digest** is a SHA-256. In ELF it is that of the whole file, with zeros where it is itself. On macOS it leaves out the load
  commands and the signature, so the file can be signed again. What they say is compared with the hashes of pages in the
  signature instead, since macOS ends a process that reads a page that does not fit. A file without a signature, which macOS loads on
  `x86_64` only, is loaded with its load commands unchecked. Of a signature that also or only has hashes other than SHA-256, those are left to macOS.
- **`open`** loads a copy without a name: on Linux one in memory (`memfd_create`), on macOS one in `$TMPDIR` that is removed at once.
  macOS looks at each new file before it runs code of it, which can take seconds.
- **What a system has to do** is in `RunTests/loader`: `root.mapFile` maps and relocates a file, and `viewer.open` calls `check`, then that,
  then `adopt`. A package of the system's that offers `open` makes the same calls.
- **`LoadError`** has `check`, an enum with a case for each check, and `name()`, the package, function or entry point it is about.
  The name is kept up to 120 bytes.
- **`std`** may be used by a plugin if its host exports it, as in `exports = ["api", "std"]`. Otherwise it is refused, since the host has one of
  its own. It may not be in `copies`.
- **An opaque function that suspends** can be called from another image now, at its budget. `@stack(max: N)` is accepted on a
  function that suspends and is not generic, `public` or not. A conforming method in an interface has to write one too, where §13.1 would
  take the requirement's. It may not be larger than that, and where another image calls the method through the requirement, the
  few bytes of the adapter between them are counted as well, so the method's has to be that much smaller. The build warns within 128 bytes.
- **A suspending function held by a local, a field or a tuple** does not become an `fn` with a budget, as its type does not say what it
  needs. It was accepted before, unchecked, also within one image. Name the function itself at the conversion.
- **`embedBytes` and `embedSize`** are refused in what an interface shows and in copied packages, as the file would be read again elsewhere.
- **Older, and fixed here:** a function given to a field of a generic struct, whose type names a parameter of the struct, was stored without being
  converted. Its budget was not checked, and one with fewer errors or capabilities than the field's type was called wrongly.
- **Entry points** that are refused get a warning, as §13.4 asks. `@interrupt` functions, `@cpu` functions, which
  need `Asm` to be called, and those that run at compile time are among them. Two of one name are an error: a type `Kind` in the module `plug` and a module `plug.Kind` can bring that about.
- **The types of a plugin's own packages** are told from others by a hash of its sources, the files that `embedBytes` and `embedSize` read, its options, what it was built
  against and its name. So a file that is opened twice has equal types in both.
- **Limits:** the checks find a mistake, and not an attack. Someone who writes a record by hand, and its digest, can have `adopt` write anywhere.
- Shown by `RunTests/loadable` on the host: two builds open at once and one of them twice, calls each way, `dyn` values, a thread-local, a `deinit`, errors, a
  fiber, five wrong types for `find`, files that were cut, changed and signed again, a host built anew with the same interfaces and with others, and
  each restriction of §13.4. By `RunTests/loader` in QEMU on both architectures, with `check` and `adopt`. The programs of `RunTests/loadable` were
  also built for Linux and run by hand in Debian trixie on both architectures.
- **Reviewed** independently on 2027-01-02 in three rounds. Each found a hole in memory safety: a budget of another image that was not
  checked, a held function that lost its stack need, and a function stored unconverted in a field of a generic struct. The last two are
  older than this stage. All findings are fixed. The fixes of the third round have tests and no review.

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

Decided on 2027-01-02: `std` stays forbidden in `copies`, for plugins too. A host that wants to share it with its plugins exports it.
