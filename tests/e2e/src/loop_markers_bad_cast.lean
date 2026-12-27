--#export markBadCast
/- End-to-end fixture (task #699), rejected: `markCastStuck` of `loop_markers.lean`, with the casts left out: they
   only go away where the two types are the same. -/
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

/- a round casts the accumulator to another type and back -/
def through {A : Type} (h : Nat = A) : Nat → Nat → Nat | 0, a => a | n + 1, a => through h n (cast h.symm (cast h (a + n)))

#thm markBadCast : ∀ (h : Nat = Bool) (a : Nat), through h 2 a = a + 1 + 0 :=
  fun (h : Nat = Bool) (a : Nat) => Eq.refl (a + 1 + 0)
