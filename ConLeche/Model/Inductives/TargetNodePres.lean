module

public import ConLeche.Model.Env.Lfp

public section

namespace ConLeche.Model
open ConLeche.SetModel SetTheory ConLeche.SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Name)

universe w

variable {V : Type w} [SetTheory V]

@[expose] def addOwn (G : Nat → Nat → V → V → Prop) (b N : Nat) (Is Y : Nat → V) :
    Nat → Nat → V → V → Prop :=
  fun b' c t y => G b' c t y ∨ (b' = b ∧ c < N ∧ t ∈ˢ Is c ∧ y ∈ˢ app (Y c) t)

/-- **A call target lands at node `b'`** from node `b`'s decoding
`(m, t, j, fs)`: at every admissible visit `(G, ρ)` of `b` and every hole
tuple `Y` the fields fit at, the target `y` (component `m'`, index `t'`)
is in `Y` (`b' = b`, the own group), satisfies `G` (an enclosing node),
or lies in a deeper node's class at an admissible frame of it, the
caller's tuple added to the hypotheses. -/
@[expose] def NodeLands (nC : Nat) (Db : Nat → LfpDatum V) (ψb : Nat → Name → Nat)
    (frb : Nat → List V)
    (Adm : Nat → (Nat → Nat → V → V → Prop) → List V → Prop)
    (b m : Nat) (t : V) (j : Nat) (fs : List V) (b' m' : Nat) (t' y : V) : Prop :=
  ∀ G ρ, Adm b G ρ → ∀ Y,
    InTupleSpace ((Db b).w (ψb b)) (Db b).N ((Db b).idx (ψb b) (frb b)) Y →
    (Db b).HFits (ψb b) ρ Y t m j fs →
    (b' = b ∧ y ∈ˢ app (Y m') t') ∨ G b' m' t' y ∨
      (b < b' ∧ b' < nC ∧ ∃ ρ', Adm b' (addOwn G b (Db b).N ((Db b).idx (ψb b) (frb b)) Y) ρ' ∧
        y ∈ˢ app ((Db b').carrier (ψb b') ρ' m') t')

end ConLeche.Model
