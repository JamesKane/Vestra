# 7. Dynamic linking: a design draft

Second draft, 2026-12-27. The four decisions in §12 are made; the rest is **a proposal, and not part of the specification** until SPEC.md says it. SPEC.md §16 says that dynamic linking is required and lists what
a design must answer. An independent review broke the first draft in several places (§11 below). Nothing here has been built or tested.

## 1. In short

- A program may consist of several **images**: an executable and dynamic libraries. Each is linked by itself, and loaded with the program or while it runs.
- Images meet in one of two ways:
  - **C interface.** `@extern("C")` items, as today. Works with any language and any compiler version. Ownership, errors and capabilities are not checked across it.
  - **Vestra interface.** Items marked `@export`. Everything in a signature is kept: modes, bounds, rows, error sets, promises. A user must have been built against **exactly** the interface that is loaded. If not, loading fails, with the reason, and nothing runs.
- A Vestra interface does not outlive a compiler version. That could be added later (§9), and no present use needs it.
- Loading a Vestra image runs none of its code, every symbol is bound before first use, and an image is never unloaded.

## 2. What it is for

| Use | Interface | Loaded | Step |
|---|---|---|---|
| Graphics drivers and other libraries by other vendors | C | either | 1 |
| A Vestra library used from C, Swift or Rust | C | either | 1 |
| System libraries shared by the programs of one OS build | Vestra | with the program | 2 |
| Hot reload: a host and a rebuilt image of the same program | Vestra | while it runs | 3 |
| Untrusted plug-ins | none: a process of their own | – | – |

VectraOS uses drivers, system libraries and hot reload today, and keeps foreign plug-ins out of a host's process (`docs/plugins.md` there). An image shares the address
space, so **it is trusted code.** The rules below protect a program from an honest library that does not fit, not from a hostile one.

## 3. Exporting

```vestra
module image.codec

@export public struct Header { public let width: UInt32; public let height: UInt32 }
@export public enum DecodeError { case truncated, unsupported }

@export @bounded(by: input)
public func parse(_ input: Span[UInt8]) throws(DecodeError) -> Header { ... }
```

- `@export` may stand on a `public` function, type, protocol, extension, `const` or `static`. On a type or extension it covers the public members, the `deinit` and the conformances declared there. `@interrupt` and `@naked` functions and `@extern` statics cannot be exported.
- A signature may mention only exported types and compiler-known ones, checked where it is written. Using a public item of another image that is not exported is an error that names the missing attribute.
- **Generic functions, `comptime func`s, protocol defaults and `@inline(.always)` functions** are exported as source, and compiled in the user under the configuration of the package that wrote them. What such a body uses that is not public becomes part of the interface by itself. Other packages still cannot name it.
- **Every other body is opaque.** The compiler neither inlines it nor infers anything from it.
- **A function that is not generic may not have `some` in an exported signature,** since the size of the hidden type would be a secret that the caller depends on.
- **An exported suspending function declares a budget,** `@stack(max: N)`, and callers count the budget and not the computed need. A call from a suspending function to an ordinary one in another image runs on the worker's stack (§12.7), as its body is unknown.
- `@export` is not a linkage attribute for §8.4, because the importer is checked. A module that forbids `Extern` may use it. It cannot be combined with `@symbol`, `@weak` or `@visibility`.

## 4. What "exactly" means

The build writes an **interface file** for each image, and one **hash** over it. The file holds everything that a user's compiled code relies on:

- every exported signature with its promises, and every body exported as source;
- every type a user can hold: kind, fields or cases with types and offsets, size, alignment, asserted conformances, and the `@nopanic` and `@without` marks of its `deinit`, private parts included, down through every type held by value;
- protocols with all requirements, conformances with what they bind, and the values of `const`s;
- the compiler's ABI number, the target and its fiber reserve, the baseline CPU features, the profile's stack factor, and settings such as `@nofp` for the whole build;
- the hashes of the interfaces and copied packages (§5) that it builds on.

A user records the hash it was built against, and the loader compares. Any difference is an error, even a harmless one such as a new function. That is the price of one simple check
that cannot miss a kind of item. The images of one OS build, or of one program, are built together anyway. On a mismatch, tools can compare the two interface files and say what changed.

The layout of a type depends only on its declaration, the target and the ABI number, never on the profile or the rest of the program. The hash guards against accidents, not forgery.

## 5. One home for each package

SPEC.md §4.3 gives every `static` one definition. With images this becomes a rule about packages:

- Each loaded package has one **home**, the image that holds its code and its `static`s. Others import it from there. The build refuses a set of images that puts one package in two of them, and so does the loader.
- **Exception, copied packages:** a package that declares no `static` of any kind may be copied into several images, if all copies are the same build: equal hashes over source, configuration and compiler.

Why a refusal, and not two copies: a library may mint a capability once, guarded by an `Atomic[Bool]` in a `static`. Two copies have two flags, and give one device two owners. No type error shows it. Why the same build:
two versions of `Vec` can have one layout and disagree on what a private field means, and a value made by one would be damaged by the other.

**Conformances.** There is at most one conformance of a type to a protocol in a program (§7.3). An image lists each it defines whose type or protocol has its home elsewhere, and the loader refuses a second for the same type constructor and protocol, whatever the type arguments.

## 6. Loading

**With the program.** The manifest marks a dependency as dynamic. All images are found, checked and bound before `main`. If anything is wrong, the program does not start.

**While it runs.** This is a library over the system's loader. The program asks for an exported function by name and type, and gets an `fn`:

```vestra
// in the image
@export public func update(_ s: inout game.State, _ events: Span[game.Event]) { ... }

// in the host, whose package `game` declares State and Event
func reload(_ path: Str) using Load throws(LoadError) -> fn(inout State, Span[Event]) -> Unit {
    let image = try Image.open(path)
    return try image.find("update")
}
```

- **Why an `fn`:** it is `Trivial`, has no bound, may be stored anywhere, and has every promise in its type: row, errors, `@nopanic`, `@without`, `@stack`. A `dyn` would not do. It is a view, so it could be neither returned from `reload` nor kept on the heap (§5.4). A library with many entry points exports a function that returns a struct of `fn`s.
- `find` compares the complete type, down to layouts, with the one in the image. It is the one operation the compiler has to provide.
- **Shared types live on the host's side.** The types in the signature have their home in an image loaded with the program, or in a copied package. Otherwise the program would depend on an image that is not there when it starts.
- **Authority.** Whoever loads code trusts it with the whole process. `Load` is a `capability struct` of the library, obtained by `Load.trusted() using Extern`, so its root is one audited discharge. A module that must not load code forbids `Load`.
- `LoadError` has a case for each reason. All checks are made from a table in the file before any of it is mapped, so a failed load leaves nothing behind.
- **C libraries** are opened separately. A lookup gives a `Ptr[UInt8]?`, and `p.asFunction[F]()`, with `F` an `@extern fn` type, takes `Extern`, because nothing checks that the type is right. A C library may run constructors when it is loaded.

**Binding is eager.** There are no lazy stubs, so a first call takes no lock and no extra stack. `@nopanic` code, interrupt handlers and fibers stay as they are. A call goes through one pointer in a table that is read-only after loading.

**No code runs.** `static`s are initialised at compile time (§4.3), so a Vestra image has no constructors.

**No interposition.** An import names its image as well as the item, and a symbol of the same name elsewhere is never used instead. The runtime symbols of §13, such as `memcpy`, are hidden in each image.

## 7. Never unloaded, but replaceable

A `StrConst`, an `fn` and a view of a `static` are taken to last for ever, and none of them says which image it came from. Unloading would leave them dangling in safe code. So there is no such operation.

**Hot reload** maps the new image beside the old one and keeps both, as VectraOS does. That puts one package in two images, which §5 forbids. So an image must be built as **reloadable**, and obeys three rules instead:

1. **It has no changeable or special `static`:** none that is or holds an `Atomic` or `RawCell`, and no `@thread_local`, `@noinit` or `@extern` one. All state is in what the host passes in. Constants are fine, and exist once in each generation.
2. **The types it shares with the host have their home elsewhere,** normally in the host. A type of its own is a different type in each generation, and cannot reach the state.
3. **It declares conformances only for its own types.**

Then old and new code can both run. An old `fn` that the state still holds stays valid. A fiber suspended in old code finishes there.

What this means in practice: functions in the image can be edited freely, including those that work on the state. An edit to the state's type, or to a method in the package that declares it, needs a new host. `Image.open` notices, since the image was built against another interface, and says so. With a C interface the same edit is silent corruption.

VectraOS also lets an image **migrate** a state block of an older layout. This draft does not: it would read the bytes of one type as another. A program can write its state out and read it back.

## 8. The remaining questions of §16

| Question | Answer |
|---|---|
| Allocators | There is no global one to share. A library takes `using Alloc`, which crosses as it is, or owns an allocator. A `Box[T, A]` frees through the one its type names |
| Panic | The executable has the only `@panic_handler`, and Vestra libraries import it. A library made for a C host has its own |
| `@thread_local` | Allowed in the program and in images built to load with it. An image built to be loaded later, or for a C host, may not declare one: targets differ in whether threads that run already can be given the storage, and in where failure shows |
| `forbid`, `@nopanic`, `@without` | Checked when the library is built. What a user relies on is in the interface |
| `vestra audit` | Uses the interfaces and audit records of all images loaded with the program. For one loaded later it can show only the place that loads it |
| Kernels | Nothing here needs an operating system. A kernel without a loader is one image, and nothing changes for it |
| Several Vestra libraries in one C host | Each is a closed program with a hidden Vestra interface. Nothing coordinates them, so a guard that mints something once does so once for each |

**On existing systems.** The loaders of Linux, macOS and Windows know nothing of homes and hashes. Each image carries a table of its own, checked by the executable's entry stub before `main`, and by `Image.open` before mapping. Three limits follow:

- Windows cannot place an address from another image in constant data. There, a `static` initialiser that names such an item is an error.
- System loaders return the image they already have when asked for the same name, so each generation of a reloadable image needs a name of its own.
- What an image takes from the executable is bound through that table, since on Windows an ordinary import would tie it to the file name of the executable.

## 9. What is left out

- **An interface that outlives the compiler.** It needs fixed layouts for optionals, results, enums and tuples, a fixed convention for hidden parameters and `Suspend`, and rules for compatible changes. A vendor needs it to ship binary Vestra libraries. Until somebody does, the C interface serves.
- **Accepting harmless differences,** such as an added function. Agreement for each item instead of each image would allow it. It needs a hash for every kind of item, and the first draft showed how easily one is forgotten.
- **`dyn` values from a loaded image.** They wait for the heap containers of views in §16.

## 10. What it adds

- **To the language:** `@export`; `@stack(max:)` on an exported suspending function; the compiler-known `find` and `asFunction`.
- **To the manifest:** dynamic dependencies, and the kind of an image: program, library, loadable, reloadable, or library for a C host.
- **To the text of SPEC.md:** §4.3 (one home), §7.3 ("a link error" becomes "a link or load error"), §9.1 (what `audit --stack` can know), §12.7 (budgets), §13 (images).
- **To the toolchain:** interface files, the table in each image, and a loader for each target or an adapter to the system's.

**In steps:** first C libraries, which need the least. Then Vestra libraries loaded with the program. Then `Image.open` and hot reload.

## 11. What the review changed

| First draft | Fault | Now |
|---|---|---|
| A hash for each item, as part of its symbol | Types, constants and generic bodies have no symbol, so a change went unnoticed; `deinit` promises, stack factor and more were missing | One hash over the whole interface |
| Hot reload beside "one home for each module" | Contradiction; and merely allowing it is unsound | Reloadable images, with three rules |
| Packages without changeable state may be copied | Two versions could work on one value | Only copies of one build, and no `static` at all |
| Only `@retroactive` conformances are compared | Others can clash too | All that concern a type or protocol from elsewhere |
| `find` returned a `dyn` view | Its own example was illegal under §5.4 | `find` returns an `fn` |
| The library declared the types it shares | The program could not start without it | They live on the host's side |

## 12. Decided (2026-12-27)

The user agreed to all four.

1. Both sides must match exactly. There is no interface that outlives a compiler version.
2. Images are never unloaded.
3. A package with a `static` is confined to one image, not copied.
4. The three rules for hot reload hold, above all that the state's type belongs to the host.
