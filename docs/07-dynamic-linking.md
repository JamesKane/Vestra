# 7. Dynamic linking: a design draft

Fourth draft, 2026-12-27. Libraries with a C interface, and Vestra libraries that load with the program, are in SPEC.md §13 and §13.1. Systems the compiler does not know (§6 here) are in SPEC §13.3, and loading while the program runs (§7 here) is in SPEC §13.4. Where this document differs from them, they hold. Replacing a library in a running program (§8 here) is in SPEC §13.5. SPEC.md §16 says that dynamic linking is required and lists what
a design must answer. Reviews broke the earlier drafts in several places (§11 below). Nothing here has been built or tested.

## 1. In short

- A program may consist of several **images**: an executable and dynamic libraries. Each is linked by itself, and loaded with the program or while it runs.
- Images meet in one of two ways:
  - **C interface.** `@extern("C")` items, as today. Works with any language and any compiler version. Ownership, errors and capabilities are not checked across it.
  - **Vestra interface.** The `public` items of the packages that a library exports. Everything in a signature is kept: modes, bounds, rows, error sets, promises. A user must have been built against **exactly** the interface that is loaded. If not, loading fails, with the reason, and nothing runs.
- A Vestra interface does not outlive a compiler version. That could be added later (§9), and no present use needs it.
- Loading a Vestra image runs none of its code, every symbol is bound before first use, and an image is never unloaded.

## 2. What it is for

| Use | Interface | Loaded | Step |
|---|---|---|---|
| Graphics drivers and other libraries by other vendors | C | either | 1 |
| A Vestra library used from C, Swift or Rust | C | either | 1 |
| System libraries shared by the programs of one OS build | Vestra | with the program | 2 |
| `main` and libraries on a system the compiler does not know | both | with the program | 2 |
| Hot reload: a host and a rebuilt image of the same program | Vestra | while it runs | 3 |
| A shared library edited while programs use it | Vestra | replaced while they run | 4 |
| Untrusted plug-ins | none: a process of their own | – | – |

VectraOS needs system libraries, hot reload, and the replacement of libraries from its first version. Its requirements are in its `docs/architecture/vestra-requirements.md` (V-01 to V-30), and its loader is in `docs/design/system.md` §11. An image shares the address
space, so **it is trusted code.** The rules below protect a program from an honest library that does not fit, not from a hostile one.

## 3. to 5. Exporting, agreement, and one home

These became SPEC.md §13.1, which is now the only statement of them. The reasons that are not given there:

- **No `@export`.** The second draft marked each item. That made a third state, `public` but not exported: a package could compile when linked statically and fail when a program's manifest made it dynamic. What an author wants to hide from other images is `package` or `internal` already, since a package has one home.
- **"The user's compiler reads the interface file and nothing else."** Two drafts listed what the hash must cover, and reviews found gaps in both lists. With this rule, something forgotten is a compile error in the user.
- **The destruction of a type is opaque.** Otherwise a user builds it from the fields. If `Handle` holds a `Box[Node]` and `Node` gains a field, an old user would free the wrong size and skip a `deinit`, though `Handle` looks the same.
- **A hash for each package, not each image.** An image that depends on others would hash their hashes, which is undefined in a circle and forces rebuilds that nothing needs.

**What it costs.** Almost all containers are generic, so they are source, and each image has its own instances. A fix to `Vec` changes the hash of everything that uses it. A shared standard library shares its opaque part: the scheduler, input and output, formatting, allocators. Each ordinary call from a fiber into another image switches to the worker's stack.

## 6. A system the compiler does not know (step 2)

*Now SPEC §13.3, with records and the start function in §13.1. This is the design as it was before the wording was reviewed.*

SPEC §13.2 forbids `main` and libraries on such a system, because the toolchain cannot tell how a program starts, ends and loads code there. A target can say who knows:

```toml
[[target]]
name = "vectraos-aarch64"
base = "aarch64-freestanding"
os = "vectraos"
guard-size = 16384
system = { path = "../root", image = "root" }
```

**`system`** names a package, and the image that is its home. Every program for the target is loaded with that image, which has the `entry`. It is no dependency of the package that defines the target, and its path may leave that package as a dependency's may. A target whose programs are always one image can leave `image` out and give `entry`: the package is then linked into each program, and there are no libraries.

**The start function.** The compiler puts one into every program, under the symbol `vestra_start`:

```vestra
@extern("C") func vestra_start() -> Int32
```

It makes all checks of SPEC §13.1. If they pass it runs `main` and returns its status. If not, `main` has not run, and the symbol `vestra_start_error` points to a text that names the package that does not fit. Until the checks are made it calls no other image and uses no thread-local. So a stale library, the system's own included, is found before any of its code is called through a Vestra interface by the program.

It needs no list of images. Every image has a **record**, written by the compiler, which points to the records of the images it was built against; the start function follows them from its own. A library without a record cannot be bound. The first bytes of a record, a mark and the identity of the compiler, never change, so that any version can refuse any other.

**What the system owes** (a condition of SPEC §15):

1. `vestra_start` is called once, on a stack with a guard region of the target's `guard-size`, after every image is mapped, relocated and bound, and the thread pointer is set.
2. Libraries are ELF shared objects. `vestra build --relocations` prints the exact relocations that a target needs. There are no copy relocations, no indirect functions, no lazy binding and no initializers. A C library that has some is the system's own business.
3. Every thread has, before Vestra code runs on it, the thread-local block of each image loaded with the program, at a fixed offset from the thread pointer. A system without this says `thread-local = false`, and `@thread_local` is an error there.
4. The system's image has the only `@panic_handler`, which is what `panic = "abort"` means. A program and its libraries have none.
5. What becomes of other threads when `vestra_start` returns is the system's to say.

Threads, files, clocks and the heap are not part of this. They come from the system's packages, or do not exist there.

**On systems the compiler knows,** the toolchain supplies the same. The loaders of Linux, macOS and Windows run the constructors of C libraries before the check; that cannot be avoided. On Windows the address of an item in another image cannot stand in constant data, and the start function fills it in.

**VectraOS.** Its root image holds the entry, the loader, the heap, the threads and the panic handler. The loader maps the program and its libraries inside the process, then calls `vestra_start`. A library there does not name the root's functions by hand: it uses the interface of the packages the root exports.

**Runtime symbols** such as `memcpy` stay hidden in each image, as SPEC §13 says. VectraOS asks for one set in the root (V-19). But a call that the compiler inserts runs on the worker's stack unless the toolchain knows the implementation (§12.7), so every large copy in a fiber would switch stacks.

## 7. Loading while the program runs (step 3)

*Now SPEC §13.4. This is the design as it was before the wording was reviewed.*

### 7.1 One kind of image

A new `kind` in the manifest, `"loadable"`, is an image that one program opens while it runs:

```toml
[[image]]
name = "game-code"
kind = "loadable"
host = { path = "../playerdev", image = "player-dev" }
entries = ["gamecode"]       # the public functions of these packages can be found
```

**The host** is not a dependency: nothing can be imported from its package, and it joins no features. It is built by itself, and may have `exports`. The image is built against the interface files that this wrote, and against the libraries the host is loaded with. What it takes from there has the features, options, profile and `[build]` that the host was built with. Asking for others is an error. A package that the host contains but does not export is an error, unless it is copied (SPEC §13.1). Every other package is the image's **own**.

Several builds of one image can be open at once. Its own packages then exist once in each, which SPEC §13.1 forbids for other images. So these rules hold, checked when it is built:

1. **No state of its own.** Its own packages declare no `static` that is or holds an `Atomic` or a `RawCell`, or one that is `@thread_local`, `@noinit` or `@extern`; no module-level `asm`, `@symbol` or `@section`. The image has no `objects`, `linker-script` or `c-libraries`; an `@extern` function it calls is in a C library loaded with the host. Immutable `static`s are fine.
2. **No conformance that could clash.** In each it declares, the type constructor or the protocol is its own.
3. **Nobody builds against it.** No image reads its interface.

What changes is passed in by the host. So an extension that needs state keeps it in a value of the host's.

### 7.2 Opening and finding

```vestra
// package gamecode, in the image
public func update(_ s: inout game.State, _ events: Span[game.Event]) { ... }

// in the host, whose package `game` declares State and Event
func reload(_ path: Str) using Load throws(LoadError) -> fn(inout State, Span[Event]) -> Unit {
    let image = try Image.open(path)
    return try image.find("gamecode.update")
}
```

**What is checked,** from the record in the file, before anything is mapped:

- the compiler, target, fiber reserve, processor, stack factor and settings for a whole build are those of the program;
- every interface hash that the image recorded, and the hash of every copied package, is that of the package in the running program;
- no package of its own is in the program, in any image, exported or not. A host built again may have gained one;
- the file is whole, by a digest in the record.

Opening changes no table of the program, and a failure leaves nothing behind. `LoadError` has a case for each reason.

**`image.find[F](name)`** gives an entry point as an `F`, an `fn` type.

- The types must be **equal**, by their complete definitions: modes, row, errors, `@nopanic`, `@without` and `@stack` included. One that merely fits is refused, since no adapter can be made. A type of the image's own never equals one that the host can write.
- An entry point is a `public` function that is not generic, and has no `some` in its signature. If it suspends, it declares its budget. One that breaks this is not found, and the build warns.
- An `fn` is `Trivial`, has no bound and may be stored anywhere. A `dyn` is a view and could be neither returned from `reload` nor kept on the heap (§5.4). An image with many entry points has one that returns a struct of `fn`s, whose type the host declares.

**The toolchain package `image`** has the type `Image`, which is `Trivial` with a private field, the capability `Load`, and two functions for whoever writes a loader. The compiler knows only `find`.

| Function | |
|---|---|
| `Image.check(_ file: Span[UInt8]) throws(LoadError)` | Makes all checks on the bytes of a file. On known systems it must come first, since their loaders run constructors of a wrong file |
| `Image.adopt(at base: Ptr[UInt8]) using Load, Extern throws(LoadError) -> Image` | Makes them again in memory, and binds what the image takes from the program, by its record and never by symbol name. Whoever discharges `Extern` promises that the file is mapped whole and relocated for its base, can run on every processor, and is never unmapped once `adopt` has returned; and that every thread sees the image complete before it can get an `fn` from it |

`Image.open(path)` is written with these. It loads a copy of the file under a name of its own, because system loaders give back an image they have already, and Windows locks the file. A system whose programs get code in another way offers a function that suits it.

**Authority.** Whoever loads code trusts it with the whole process. `Load` is a `capability struct`, made by `Load.trusted() using Extern`. A module that must not load code forbids `Load`. It can still call `find` on an `Image` it was given (§8.3).

### 7.3 Hot reload of a program's own code

The host opens the new build beside the old one, finds `update` again, and calls that from the next round on. A fiber suspended in old code finishes there, and an `fn` that the state still holds stays valid.

- **What can be edited freely:** every function of the image, and extensions of the host's types that it declares. **What needs a new host:** anything in a package of the host that its interface shows, an added `public` function included. `open` notices and names the package.
- **A release build** links `gamecode` into the program that ships. `player-dev` is a small program of another package that opens it. Nothing in `gamecode` changes, except that the `[[image]]` stands in its manifest and is ignored.
- **Moving a state of an older layout into a new one** is not offered. A program can write its state out and read it back.
- An address, or a name that `Type.of` gives, does not identify a function or a type across builds.

## 8. Replacing a library in a running program (step 4)

*Now SPEC §13.5. This is the design as it was before the wording was reviewed. One point changed: a new build may add a `static` that changes, but not remove or rename one.*

VectraOS requires that an edit to a shared library reaches the programs that use it, without a restart (its decision 2). A library cannot follow the rules of §7.1: it has state, and declares the types that everybody uses. VectraOS's answer is a **generation**: a new build of a library is loaded beside the old one, and calls are led to it, if the two agree on everything but the bodies of opaque functions and the values of immutable `static`s. A changed layout, signature or generic body still needs a restart. The system does the replacing. Vestra has to supply four things.

### 8.1 A replaceable library

`replaceable = true` on a `library` image, or `replaceable-libraries = true` on a `[[target]]` for all that do not say `false`. The default is `false`: no loader of Linux, macOS or Windows can use it, and it has a cost. In a replaceable library:

- **An opaque function of its interface is opaque to its own image too.** It is called through the image's import table, never inlined there, and nothing is inferred from it. If it suspends, its budget counts. If not, a fiber calls it on the worker's stack. Other functions are called directly.
- **Its `static`s that change, and its thread-locals, are reached through that table** as well, also from inside. So are, from other images, its immutable `static`s.
- **Nothing is inferred about the contents of a private field or a `static`** from the code that writes it. Another generation may write something else.
- **Each call, and each use of a `static` as a place, reads its entry in the table once.** A borrow keeps that address until it ends. Otherwise a length could come from one generation and a pointer from the next.
- The value of an `fn`, and an entry of a witness table, is the address in its own generation.

### 8.2 What the record holds

For each package in a replaceable library, exported or not:

- **Every type and protocol,** private and local ones included, with a hash of its complete definition. A local one is named by the function and the position of its block.
- **Every conformance,** with a hash of the associated types, rows and error sets it binds and of the promises of its methods. A type's layout can depend on them: if `Jpeg: Codec` binds another `Value`, a `Slot[Jpeg]` in the heap changes, though neither definition does.
- **Every `static`:** its complete type, whether it can change, and a hash of its initial value.
- **For a `some` result of the interface,** the complete definition of the hidden type; for a closure, its captured types in order. The size alone is not enough. This goes in the interface file and corrects SPEC §13.1.

### 8.3 The comparison

`Image.compare(old, new) throws(LoadError)`, in the package `image`, takes two records and names what differs. A generation fits if:

1. compiler, target, settings, features, options and the list of packages are equal;
2. the interface hash of each exported package is equal, and so is the hash of each copied package;
3. every type, protocol and conformance that an earlier generation of this process had is unchanged. New ones are free;
4. every `static` that can change is there, with the same type and the same initial value, and there is no new one. Immutable ones are free.

Point 4 is stricter than VectraOS asks. A renamed flag would start again as "free", and a changed initial value usually means that the values themselves changed their meaning.

### 8.4 What no check can see

The first version of this idea held that a package without unchecked code can always be replaced. That is wrong. Safe code makes the tokens that unchecked code elsewhere trusts (§8.1). Suppose that `taken: Atomic[UInt8]` guards the one `Device`, and that an edit swaps the meaning of 0 and 1. If the initial value stays, every check passes, the package has no `RawMemory`, and a second `Device` is made. In a static program that edit is correct.

So replacing a library is **outside the guarantees of SPEC §15**, unless this holds, which is for the author to judge:

> Every property of its `static`s, and of live values of its types, that any code relies on for §15 is kept by every generation, with old and new bodies running in any mixture. This includes safe code that makes a `capability struct`, a `unique` or a `linear` value.

Which packages need their author's word, and in what form, is the system's policy. VectraOS plans to ask it for packages with unchecked code. This draft advises asking it also for packages that declare a `capability struct`. The audit record of an image lists both.

### 8.5 What stays with the system

Noticing a new file, taking several libraries as one set, the author's word (`reload`, `epoch`), limits, and pointing the table entries at the new code. For the last the system owes:

- Every processor that runs the program has passed a barrier after the new images are complete, and before the first entry changes. On Arm, another processor could otherwise jump into the new code and still see its table empty.
- An entry changes by one atomic store with release order.
- New threads get the first generation's initial thread-local values.
- Taking a generation loads code, so it needs `Load`.
- Nothing is unmapped.

Old and new functions can mix within one operation of another thread. By the assumption of §8.4 that keeps memory safe, but the operation may give a wrong answer, or panic and end the program.

## 8a. Answers to VectraOS's list

| Its items | Answer |
|---|---|
| V-01 to V-09, V-13 to V-18 | In SPEC §13.1 and §13.2, or here as asked. V-05: a copied package has no `static` at all, immutable ones included |
| V-10, V-12, V-20 | §7. One kind of image instead of `loadable` and `reloadable` |
| V-19 | The one panic handler: yes, in the root (§6). One set of runtime symbols: no (§6) |
| V-22 | Debug information for each image: a matter for the toolchain, no rule needed |
| V-23 to V-26, V-28 | §8, with a record that holds more, and one reading of each table entry |
| V-27 | `replaceable` in Vestra's manifest, off unless the target turns it on. `reload` and `epoch` in the system's own |
| V-28, the sentence for §12.1 | Not taken. It would forbid what authors may rely on today, and nothing could check it. §8.4 has the assumption instead |
| V-29, V-30 | Tools over `Image.compare` and the audit record |

## 9. What is left out

- **An interface that outlives the compiler.** It needs fixed layouts for optionals, results, enums and tuples, a fixed convention for hidden parameters and `Suspend`, and rules for compatible changes. A vendor needs it to ship binary Vestra libraries. Until somebody does, the C interface serves.
- **Accepting harmless differences,** such as an added function. Agreement for each item instead of each package would allow it. It needs a hash for every kind of item, and the first draft showed how easily one is forgotten.
- **`dyn` values from a loaded image.** They wait for the heap containers of views in §16.

## 10. What the steps add

| Step | Language | Manifest | Toolchain |
|---|---|---|---|
| 2, systems of one's own | nothing | `system`, `guard-size`, `thread-local` and `entry` on a target | the start function, the record |
| 3, loading | the compiler-known `find` | `kind = "loadable"`, `host`, `entries`; `exports` on a program | the package `image` |
| 4, replacing | nothing; an assumption in §15 | `replaceable`, `replaceable-libraries` | code generation of §8.1, a larger record, `Image.compare` |

Step 4 changes how a library is compiled, so the first compiler that builds libraries should have it in mind.

## 11. What the review changed

| First draft | Fault | Now |
|---|---|---|
| A hash for each item, as part of its symbol | Types, constants and generic bodies have no symbol, so a change went unnoticed; `deinit` promises, stack factor and more were missing | One hash over an interface file, and the user's compiler reads nothing else |
| Hot reload beside "one home for each module" | Contradiction; and merely allowing it is unsound | Reloadable images, with three rules |
| Packages without changeable state may be copied | Two versions could work on one value | Only copies of one build, and no `static` at all |
| Only `@retroactive` conformances are compared | Others can clash too | All that concern a type or protocol from elsewhere |
| `find` returned a `dyn` view | Its own example was illegal under §5.4 | `find` returns an `fn` |
| The library declared the types it shares | The program could not start without it | They live on the host's side |

A second review looked at step 2 alone. It found the hole in destruction, private helpers that escaped the rules for exported functions, conforming methods without a budget, thread-locals of another image, and that `@export` was not needed. §3 above and SPEC.md §13.1 have the results.

The third draft had one kind of image to load instead of two. `loadable` and `reloadable` differed in whether an image could have state, and no use in §2 needs one that has.

A third review looked at that draft and at VectraOS's design for generations. Of the draft it said that the system's package could not be both the start of a program and at home in a library, that a list of images passed in could be incomplete, that a host built again could gain a package the image also has, and that features could differ between host and image. Of generations: the hidden type of a `some` result, the double reading of a table entry, and that safe packages are not always safe to replace. The hole with associated types and the missing barrier were found twice, independently.

## 12. Decided (2026-12-27)

The user agreed to all of these, the last five after the fourth draft.

1. Both sides must match exactly. There is no interface that outlives a compiler version.
2. Images are never unloaded.
3. A package with a `static` is confined to one image, not copied.
4. The three rules for hot reload hold, above all that the state's type belongs to the host.
5. Libraries can be replaced in running programs, off by default (agreed in principle on the same day, after VectraOS's requirement).
6. Replacing a library is outside the guarantees of §15 unless its author vouches for what §8.4 says.
7. Vestra supplies the comparison and the code generation; the system has the policy and does the replacing.
8. Runtime symbols stay in each image, against V-19.
9. A system the compiler does not know supplies an image with the entry and the panic handler. The check stays in the program.
