module

public import ConLeche.SetModel.TeleAccS

@[expose] public section

/-!
# Monotonicity from accessibility (task NOTERM, L5 Cont/Pos)

The study's finding (task #327, the fragment): a telescope accessible along a relation on hole
lists (`TeleAccS`) is MONOTONE in the holes along it, with no separate induction: a fitting
field list's every field has a support of admissible items held at the smaller hole list, and
lies in its domain at every related hole list holding them.  So at two related hole lists where
every admissible held item is held at the second (the holes grow), a fit at the first is a fit
at the second (`TeleAccS.fits_of_holds`).  This is the shape of the hole-fit transfer the
carrier's growth reads (`LfpClauseS.carrier_le_on_group'`'s `hwalk`, the old `ctor_transfer`
from `posD_mono`).
-/

namespace ConLeche.SetModel
open SetTheory

universe u

variable {V : Type u} [SetTheory V]

/-- **A fit moves to a related hole list holding every admissible item the first holds.** -/
theorem TeleAccS.fits_of_holds {w : Nat} {Af : Nat → List V → List V → V}
    {Q : Nat → Nat → Prop} {Dom : Nat → List V → List V → V} :
    ∀ (l n : Nat) (pre : List V) (R : HoleRel V), TeleAccS w Af Q Dom l n pre R →
      ∀ hs hs', R hs hs → R hs hs' → (∀ o, AdmS Q o → HoldsS hs o → HoldsS hs' o) →
      ∀ fs, ConLeche.SetTheory.Tower.FitsS (teleOfDom Dom hs l n pre) fs →
        ConLeche.SetTheory.Tower.FitsS (teleOfDom Dom hs' l n pre) fs
  | _, 0, _, _, _, _, _, _, _, _, fs, hfit => by
    cases fs with
    | nil => trivial
    | cons _ _ => exact hfit.elim
  | _, _ + 1, _, _, _, _, _, _, _, _, [], hfit => hfit.elim
  | l, n + 1, pre, R, ⟨hacc, _, hdom, hrest⟩, hs, hs', hRs, hR', hgrow, a :: fs, ⟨ha, hf⟩ => by
    have haw : SmallAtS w a := fun hw => (tg_isTGUniverse hw).transitive (hdom hs hs hRs hw) ha
    obtain ⟨B, g, -, hg, ht⟩ := hacc hs hs hRs a haw ha
    have ha' : a ∈ˢ Dom l pre hs' := ht hs' hR' fun b hb => hgrow _ (hg b hb).1 (hg b hb).2
    exact ⟨ha', TeleAccS.fits_of_holds (l + 1) n (pre ++ [a]) _ (hrest a) hs hs' ⟨hRs, ha, ha⟩
      ⟨hR', ha, ha'⟩ hgrow fs hf⟩

end ConLeche.SetModel
