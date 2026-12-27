--#export markBad
/- End-to-end fixture (task #699), rejected: `markOpen` of `loop_markers.lean` with a wrong summand.  The loop's
   value has it behind a marker. -/
import Lean
open Lean Elab Command

elab "#thm " n:ident " : " t:term " := " v:term : command => liftTermElabM do
  let t ← Term.elabTermEnsuringType t (mkSort .zero)
  Term.synthesizeSyntheticMVarsNoPostponing
  let t ← instantiateMVars t
  let v ← withOptions (debug.skipKernelTC.set · true) do
    let v ← Term.elabTerm v none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars v
  withOptions (debug.skipKernelTC.set · true) do
    addDecl (.thmDecl { name := n.getId, levelParams := [], type := t, value := v })

/- the partial sums, the last one first: every element of the value is an accumulator that no round has evaluated -/
def partials : List Nat → Nat → List Nat → List Nat
  | [], _, r => r
  | x :: xs, a, r => partials xs (a + x) ((a + x) :: r)

#thm markBad : ∀ a : Nat, partials [1, 2, 3] a [] = [a + 1 + 2 + 4, a + 1 + 2, a + 1] :=
  fun a : Nat => Eq.refl [a + 1 + 2 + 4, a + 1 + 2, a + 1]
