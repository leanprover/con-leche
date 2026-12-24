module

public import ConLeche.Kernel.Env

@[expose] public section

/-!
# The checker's configuration

One record for the settings a run checks with: the mode (`CheckMode`), the largest `Nat`
numeral in bytes the core takes in or computes (`--max-nat-size`), whether loops are partially
evaluated (`--loop-partial-evaluation`), and whether non-standard axioms are accepted
(`--allow-axioms`).  `checkDecls` and the functions below it take it in place of separate
parameters.
-/

namespace ConLeche.Cached

open ConLeche

/-- The official kernel's default maximum `Nat` size, 128 MiB. -/
def maxNatSizeDefault : Nat := 134217728

/-- **The checker's configuration**; the defaults are the shipped checker's without flags. -/
structure Config where
  /-- The checking mode. -/
  mode : CheckMode := .verified
  /-- The largest `Nat` numeral, in bytes, the core takes in or computes. -/
  maxNatSize : Nat := maxNatSizeDefault
  /-- Specialise the recursor of a recursion that loops to its parameters, motives and minor
  premises (`ConLeche/Cached/LoopSpec.lean`). -/
  loopPartialEval : Bool := true
  /-- Accept every well-formed axiom, `sorryAx` among them, as an ordinary constant.  For a
  caller that checks the axioms itself: the theorems then speak of each declaration, under the
  condition that its axioms can hold (`IsModelWithAxioms`). -/
  allowAxioms : Bool := false

/-- **Whether a run installs the axioms its input declares.**  In a challenge, checked with a
solution `J`, it does not: an axiom there is a hole the solution fills, and so is a `sorry`, so
`sorryAx` stands for nothing and a use of it outside a hole declines, whatever the configuration.
What the configuration allows are the solution's axioms. -/
def Config.installs {α : Type} (cfg : Config) (J : Option α) : Bool :=
  match J with
  | none => cfg.allowAxioms
  | some _ => false

/-- The mode's flag. -/
def _root_.ConLeche.CheckMode.flag : CheckMode → String
  | .verified => "--verified"
  | .trusted => "--trusted"

/-- **The configuration as the verdict lines name it**: the mode's flag, and `--allow-axioms`
where it is set, so that a run whose theorem is conditional, or that has none, is never read as an unconditional one. -/
def Config.tag (cfg : Config) : String :=
  cfg.mode.flag ++ if cfg.allowAxioms then " --allow-axioms" else ""

/-- What an accept line of a run that allows axioms says where the checked input declares
non-standard ones. -/
def axiomsWith : String := ", with non-standard axioms"

/-- And where it declares none. -/
def axiomsWithout : String := ", without non-standard axioms"

/-- **What an accept line says of the axioms** where the run allows them (`--allow-axioms`):
whether the checked input declares non-standard ones, `found`.  Not which: a large input has too
many to list. -/
def axiomNote (cfg : Config) (found : Bool) : String :=
  if !cfg.allowAxioms then "" else if found then axiomsWith else axiomsWithout

end ConLeche.Cached
