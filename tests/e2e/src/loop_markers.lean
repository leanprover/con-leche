--#export markValue markOpen markInfer markCompare markCast markCastStuck
/- End-to-end fixture (task #699): the terms that a loop's rule leaves unevaluated, behind markers
   (`ConLeche/Cached/LoopSpec.lean`), where something other than the loop looks at them.  Accepted with the
   loops' partial evaluation on and off.

   * `markValue`, `markOpen`: they are in the value of the loop, closed and over a variable, and are compared
     there.
   * `markInfer`: one is in a major premise whose type is inferred and compared, for a K-like recursor.
   * `markCompare`: a loop stuck on a variable is compared with a call of it: the accumulators are not alike.
   * `markCast`, `markCastStuck`: one is a cast, which needs a comparison of two types to go away: they are
     the same, and they are not (under an assumption that they are equal).

   The theorems are added with `addDecl` under `debug.skipKernelTC`.  Exported with Lean v4.37.0
   (`TOOLCHAIN`, `LEAN4EXPORT_DIR` of `scripts/export-fixture.sh`). -/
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

def passes : Nat → Nat → Nat | 0, a => a | n + 1, a => passes n (a + n * 2)

noncomputable def always (n : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun _ b => b) n
theorem always_true (n : Nat) : always n = true :=
  Nat.rec (motive := fun n => always n = true) rfl (fun _ h => h) n

/- a round goes through a K-like recursor, whose major premise is about the accumulator -/
noncomputable def check (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun a => a)
    (fun i ih a => Eq.rec (motive := fun _ _ => Nat) (ih (a + i * 2)) (always_true (a % 5))) n

/- a round casts the accumulator to another type and back -/
def through {A : Type} (h : Nat = A) : Nat → Nat → Nat | 0, a => a | n + 1, a => through h n (cast h.symm (cast h (a + n)))

#thm markValue : partials [1, 2, 3, 4, 5] 0 [] = [15, 10, 6, 3, 1] := Eq.refl [15, 10, 6, 3, 1]
#thm markOpen : ∀ a : Nat, partials [1, 2, 3] a [] = [a + 1 + 2 + 3, a + 1 + 2, a + 1] :=
  fun a : Nat => Eq.refl [a + 1 + 2 + 3, a + 1 + 2, a + 1]
#thm markInfer : check 6 1 = 31 := Eq.refl 31
#thm markCompare : ∀ n a : Nat, passes (n + 3) a = passes n (a + (n + 2) * 2 + (n + 1) * 2 + n * 2) :=
  fun n a : Nat => Eq.refl (passes n (a + (n + 2) * 2 + (n + 1) * 2 + n * 2))
#thm markCast : through (Eq.refl Nat) 5 7 = 17 := Eq.refl 17
#thm markCastStuck : ∀ (h : Nat = Bool) (a : Nat),
    through h 2 a = cast h.symm (cast h (cast h.symm (cast h (a + 1)) + 0)) :=
  fun (h : Nat = Bool) (a : Nat) => Eq.refl (cast h.symm (cast h (cast h.symm (cast h (a + 1)) + 0)))
