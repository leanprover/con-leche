# `pinners/` — one Lake project per committed pin dump

A pin dump (`pins/<toolchain>.json`, see `pins/README.md`) records one
toolchain's own definitions of the pin-certified `Nat` operations, and
it is computed by the generator **running on that toolchain**.  The
repository has one `lean-toolchain`, so until task #275 only the
repository toolchain's dump could be regenerated here and the others
were committed files with no recipe behind them.

A **pinner** is that recipe: a Lake project whose `lean-toolchain` is
the dump's toolchain.

    pinners/leanprover-lean4-v4.33.0/                    lean-toolchain, lakefile.lean, two forks
    pinners/leanprover-lean4-v4.34.0-rc2/                lean-toolchain, lakefile.lean, two forks
    pinners/leanprover-lean4-nightly-nightly-2026-09-10/ lean-toolchain, lakefile.lean, two forks
    pinners/leanprover-lean4-nightly-nightly-2026-11-16/ lean-toolchain, lakefile.lean
    pinners/leanprover-lean4-nightly-nightly-2026-12-12/ lean-toolchain, lakefile.lean
    pinners/leanprover-lean4-pr-releases-pr-release-17298-9d42db6/ lean-toolchain, lakefile.lean

The directory name is the dump's basename without `.json` — the
toolchain string with everything outside `[A-Za-z0-9._-]` turned into
`-`, the generator's own sanitisation.  `tests/pindump.sh` checks that
correspondence in both directions: a dump without a pinner and a pinner
without a dump are both failures.

## Regenerating a dump

    cd pinners/<toolchain> && lake exe natop-pins-export ../../pins

elan reads the `lean-toolchain` beside the lakefile, so `lake` here
runs the Lean the dump is a dump of; the generator reads the same file
(searching upward from the working directory, as elan does) to label
and name its output, and refuses to run if that name disagrees with
`Lean.versionString`.  It writes `<toolchain>.json` and
`<toolchain>.prelude.ndjson` and prints both paths.

There is no pinner for a toolchain whose `Init` a committed pin set
already matches — the repository toolchain, v4.37.0, is one
(task #328; `pins/README.md`).  Its prelude comes from the root
project's own `lake exe natop-pins-export`.

Only the repository toolchain's `.prelude.ndjson` is committed: the
prelude holds the pinned basis blocks and `Bool`/`And`, which have not
drifted across the supported toolchains.  A foreign pinner's regenerated
prelude must match the committed one below its meta line, and the gate
checks it.

## What is shared, and why it can be

Nothing is copied.  Both of a pinner's Lake targets take their sources
from the repository root with `srcDir = "../.."`, so the tree holds
exactly ONE generator — the one the repository's own
`lake exe natop-pins-export` builds.  The cone a pinner compiles is

    PinDump                                the executable root
    ConLeche.PinGen, .Dump, .Prelude       the generator
    ConLeche.PinGen.Certs                  the certificate theorems
    ConLeche.Kernel.{Name,PropWhen,Expr}   the checker's Expr datatypes
    ConLeche.Kernel.PtrDecEq               and what those import:
    ConLeche.Kernel.NatHash                the pointer-first equality, the literal hash

The last three lines are why the generator is not free-standing: a dump
is an encoding of `ConLeche.Expr`, and the splice back into
`ConLeche/Kernel/NatOpPins.lean` names that type's constructors.  So a
pinner does build five checker modules — the term representation and
its imports, none of the checking.

Those ten modules must therefore be written in the subset every
supported toolchain accepts, forks aside.  That is not a hope: it is
what the cold build in `tests/pindump.sh` and in CI checks, on every
toolchain, every time.  A cold pinner build takes a few seconds.

**If a toolchain cannot share a file**, fork it — but note how, because
the obvious way silently does nothing.  Lake resolves a module through
the first library whose ROOTS COVER it, and putting a `srcDir = "."`
library FIRST does not shadow a later library that also covers the
module: the shared copy still wins and the fork is dead code (measured,
task #275).  A fork is therefore a narrowing:

1. replace the shared library's `roots = ["ConLeche"]` with the
   explicit cone above, minus the module being forked;
2. add a `lean_lib` with `srcDir = "."` whose root is that module;
3. put the fixed copy in the pinner's own directory under its module
   path (say `ConLeche/PinGen/Certs.lean`), and say at its top why it
   is forked and how it differs.

Two files are forked.  `ConLeche/Kernel/PtrDecEq.lean` is the one
definition behind the pointer-first equalities (`ptrDecEq`) and the
equation `withPtrEq_eq`.  The shared copy follows the repository
toolchain: `withPtrEqDecEq` takes the pointer test `withPtrEq` as an
argument, and the compiler accepts `withPtrEq` only at a concrete type.
The v4.33.0, v4.34.0-rc2 and nightly-2026-09-10 pinners predate that
change, so each holds the same fork: the old `withPtrEqDecEq a b k`,
and `withPtrEq_eq` proved from the body that `import all Init.Util`
exposes.

`ConLeche/Kernel/NatHash.lean` declares the literal hash `natHash`
against the runtime's `lean_nat_hash` (lean4#16146), and
`ConLeche/Kernel/Expr.lean` uses Init's `mixHash32` (lean4#16107) and
`withIsExclusive` (lean4#15323); all three arrived with v4.37.0, the
repository toolchain.  The same three pinners hold the same fork of
`NatHash.lean`: `natHash` in plain Lean with the runtime's values, and
`mixHash32` and `withIsExclusive` restated (the latter at its logical
definition, `k false`).

The nightly-2026-11-16, nightly-2026-12-12 and pr-release-17298-9d42db6
toolchains have all of the above and share every file.  v4.34.0-rc2 and the nightlies build the shared sources with
deprecation warnings only, and produce byte-identical dumps.  (Since task #328 `ConLeche/PinGen/Certs.lean` silences the
deprecation linter — it keeps the `if_pos`/`dif_pos` spellings every
toolchain has and the blobs cite — so the repository toolchain,
v4.37.0, builds the cone warning-free in the root project.)

## Adding or dropping a toolchain

The recipe is in `pins/README.md` ("Adding a toolchain's variant"):
copy a pinner directory, set its `lean-toolchain`, fork what breaks,
regenerate into `pins/`, add the new dump to `#load_natop_pins` in
`ConLeche/Kernel/NatOpPins.lean`, and commit dump and pinner together.
Dropping one is the reverse.
