module

public import ConLeche.Kernel.Env

@[expose] public section

/-!
# The checker's configuration

One record for the settings a run checks with: what the specification depends on (`CheckConfig`:
the mode, `--max-nat-size`, `--allow-axioms`), and whether loops are partially evaluated
(`--loop-partial-evaluation`), which changes no answer.  `checkDecls` and the functions below it take
it in place of separate parameters.
-/

namespace ConLeche.Cached

open ConLeche

/-- **The checker's configuration**; the defaults are the shipped checker's without flags.  Beyond the
specification's configuration it only says how the answer is computed. -/
structure Config extends CheckConfig where
  /-- Specialise the recursor of a recursion that loops to its parameters, motives and minor
  premises (`ConLeche/Cached/LoopSpec.lean`). -/
  loopPartialEval : Bool := true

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
