module

public import ConLeche.SetModel.PiTele

@[expose] public section

/-!
# The index tuple of an indexed family (task NOTERM, L5 Block)

The value half of `Semantics/Tower/FixTower.lean`.  An index tuple is `ptAt u (mkTower is)` (the
old `tupW u is`), its set the tower over the index telescope `towerSet u T` (the old `idxSet u ρp
Ids`, `T` a value telescope instead of a Term telescope read at a frame).  This file carries the
tuple's retraction (`projS_ptAt_mkTower`), its decoding (`isOfW`, `isOfW_ptAt_mkTower`) and the
elimination of the index set (`mem_towerSet_elim'`); the old index grading `IdxOk` is `TeleIn u T`.
-/

namespace ConLeche.SetModel
open SetTheory
open ConLeche.SetTheory.Tower

universe u

variable {V : Type u} [SetTheory V]

/-- At index level `0` every index value is the point. -/
theorem FitsS.getD_pt_of_teleIn0 : ∀ {n : Nat} {T : TeleS V n} {as : List V},
    TeleIn 0 T → FitsS T as → ∀ l, l < as.length → as.getD l pt = pt
  | _, .nil, [], _, _, _, hl => absurd hl (Nat.not_lt_zero _)
  | _, .nil, _ :: _, _, hf, _, _ => hf.elim
  | _, .cons _ _, [], _, hf, _, _ => hf.elim
  | _, .cons A T, a :: as, hb, hf, l, hl => by
    obtain ⟨ha, hf'⟩ := FitsS_cons.mp hf
    cases l with
    | zero =>
      have h0 : A ∈ˢ (univZero : V) := by have := hb.1; rwa [univ_zero] at this
      exact eq_pt_of_mem_univZero h0 ha
    | succ l => exact FitsS.getD_pt_of_teleIn0 (hb.2 a ha) hf' l (by simpa using hl)

/-- **The index tuple's retraction**, at both regimes. -/
theorem projS_ptAt_mkTower {w n : Nat} {T : TeleS V n} (hI : TeleIn w T) {is : List V}
    (hf : FitsS T is) {l : Nat} (hl : l < n) : projS l (ptAt w (mkTower is)) = is.getD l pt := by
  have hlen : is.length = n := hf.length_eq
  by_cases hw : w = 0
  · subst hw
    rw [ptAt_zero, projS_pt, FitsS.getD_pt_of_teleIn0 hI hf l (by omega)]
  · rw [ptAt_pos hw, projS_mkTower l is (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- **A tuple of the index set is the tuple of a fitting list.** -/
theorem mem_towerSet_elim' {w n : Nat} {T : TeleS V n} {t : V} (ht : t ∈ˢ towerSet w T) :
    ∃ is : List V, FitsS T is ∧ t = ptAt w (mkTower is) := by
  by_cases hw : w = 0
  · subst hw
    obtain ⟨rfl, as, has⟩ := towerSet_zero_elim T ht
    exact ⟨as, has, (ptAt_zero _).symm⟩
  · obtain ⟨hf, heq⟩ := towerSet_elim hw T ht
    exact ⟨_, hf, by rw [ptAt_pos hw]; exact heq⟩

end ConLeche.SetModel
