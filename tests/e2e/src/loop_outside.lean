--#export loopOutside
/- End-to-end fixture (task #694): a loop that asks the plain core a question in every round, where
   each question runs a loop again.

   `go n` has `n` rounds, and round `i` goes through a K-like recursor whose major premise is
   `always_true i : always i = true`: the ι step compares `always i` with `true` outside the loop, and
   evaluating `always i` is a loop of `i` rounds.  The rounds of the first question answer all the later ones, as
   long as what the loops know is still there when the next question is asked.  Where a question
   starts with no such knowledge, the check is quadratic in the number of rounds.

   The theorem is added with `addDecl` under `debug.skipKernelTC`. -/
import Lean
open Lean Elab Command

noncomputable def always (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun _ b => b) n

theorem always_true (n : Nat) : always n = true :=
  Nat.rec (motive := fun n => always n = true) rfl (fun _ h => h) n

noncomputable def go (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun i r => Eq.rec (motive := fun _ _ => Bool) r (always_true i)) n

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

#thm loopOutside : go 20000 = true := Eq.refl true
