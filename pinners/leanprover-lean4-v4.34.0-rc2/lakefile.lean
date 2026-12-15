import Lake

open System Lake DSL

-- A PINNER (task #275): the Lake project that regenerates ONE committed
-- pin dump, on the toolchain that dump describes.
--
--     cd pinners/<toolchain> && lake exe natop-pins-export ../../pins
--
-- The toolchain is `lean-toolchain` beside this file — elan reads it,
-- so `lake` here runs the Lean this dump is a dump of, and the
-- generator reads the same file to label the dump
-- (`ConLeche.PinGen.readToolchainString`).  See `pinners/README.md`.
--
-- WHAT IS SHARED, AND WHY IT CAN BE.  Nothing is copied: both targets
-- take their sources from the repository root with `srcDir = "../.."`,
-- so there is exactly ONE copy of the generator in the tree — the one
-- the repository's own `lake exe natop-pins-export` builds.  The cone
-- reached from `PinDump` is
--
--     PinDump                                the executable root
--     ConLeche.PinGen{,.Dump,.Prelude}       the generator
--     ConLeche.PinGen.Certs                  the certificate theorems
--     ConLeche.Kernel.{PtrDecEq,Name,PropWhen,Expr}
--                                            the checker's Expr datatypes
--     ConLeche.Kernel.NatHash                the literal hash
--
-- — and the last two lines are the reason the generator is not free-standing:
-- a dump is an encoding of `ConLeche.Expr`, so the generator builds the
-- checker's expression datatypes.  Those files, and the five
-- above them, are written in the subset every toolchain accepts;
-- that claim is not a hope, it is what this project's cold build
-- checks, on every toolchain, in `tests/pindump.sh` and in CI.
--
-- IF A TOOLCHAIN CANNOT SHARE A FILE, fork it — but note HOW, because
-- the obvious way silently does nothing (measured, task #275).  Lake
-- resolves a module through the first library whose ROOTS COVER it, and
-- listing a `srcDir = "."` library first does NOT shadow a covering
-- library that comes later: the shared copy still wins and the fork is
-- dead code.  So a fork means narrowing the coverage:
--
--   1. replace `roots = ["ConLeche"]` below with the explicit cone —
--      the `ConLeche.*` modules listed above — MINUS the module
--      being forked;
--   2. add a `lean_lib` with `srcDir = "."` whose root IS that module;
--   3. put the fixed copy in THIS directory under its module path (say
--      `ConLeche/PinGen/Certs.lean`) and say at its top why it is
--      forked and how it differs.
--
-- THIS PINNER FORKS TWO MODULES; the v4.33.0, v4.34.0-rc2 and
-- nightly-2026-09-10 pinners hold the same two copies.
--
-- * `ConLeche.Kernel.PtrDecEq`: its toolchain predates lean4's
--   `withPtrEq` change of 2026-11, so its `withPtrEqDecEq` takes no
--   pointer test and its `withPtrEq` hides the body `withPtrEq_eq` needs.
-- * `ConLeche.Kernel.NatHash`: its toolchain predates v4.37.0 (the
--   repository toolchain), whose runtime has `lean_nat_hash`, the shared
--   file's `@[extern]` target (lean4#16146), and whose Init has
--   `mixHash32` and `withIsExclusive`, which `ConLeche.Kernel.Expr` uses.
--   The copy defines all three in plain Lean, with the runtime's hash
--   values.
--
-- The shared library below lists the cone explicitly, minus those two
-- modules, and `PinnerFork` serves the fixed copies from this directory.

package pinner

lean_lib ConLecheShared where
  srcDir := "../.."
  roots := #[`ConLeche.PinGen, `ConLeche.PinGen.Dump, `ConLeche.PinGen.Prelude,
    `ConLeche.PinGen.Certs, `ConLeche.Kernel.Name, `ConLeche.Kernel.PropWhen,
    `ConLeche.Kernel.Expr]

lean_lib PinnerFork where
  srcDir := "."
  roots := #[`ConLeche.Kernel.PtrDecEq, `ConLeche.Kernel.NatHash]

@[default_target]
lean_exe «natop-pins-export» where
  srcDir := "../.."
  root := `PinDump
