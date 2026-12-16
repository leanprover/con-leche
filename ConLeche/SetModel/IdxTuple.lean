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

/-- The index list of a tuple (at level `0` every index is a proof). -/
noncomputable def isOfW (w n : Nat) (t : V) : List V :=
  if w = 0 then List.replicate n pt else projList n t

@[fo_def] theorem DefList.isOfW_apply {k : Nat} (w n : Nat) {F : (Fin k → V) → V}
    (hF : DefFun k F) : DefList k n fun env => isOfW w n (F env) := by
  unfold isOfW
  by_cases hw : w = 0
  · simp only [hw, ↓reduceIte]
    exact DefList.replicate n DefFun.pt
  · simp only [hw, ↓reduceIte]
    exact DefList.projList_apply n hF

/-- A fit of a `Prop`-regime telescope is the points. -/
theorem FitsS.eq_replicate_of_teleIn0 : ∀ {n : Nat} {T : TeleS V n} {is : List V},
    TeleIn 0 T → FitsS T is → is = List.replicate n pt
  | _, .nil, [], _, _ => rfl
  | _, .nil, _ :: _, _, h => h.elim
  | _, .cons _ _, [], _, h => h.elim
  | _, .cons A T, a :: is, hb, hf => by
    obtain ⟨ha, hf'⟩ := FitsS_cons.mp hf
    have hpt : a = pt := by
      have := hb.1; rw [univ_zero] at this; exact eq_pt_of_mem_univZero this ha
    subst hpt
    rw [List.replicate_succ]
    exact congrArg _ (FitsS.eq_replicate_of_teleIn0 (hb.2 pt ha) hf')

/-- **The decoding of an index tuple** is its index list. -/
theorem isOfW_ptAt_mkTower {w n : Nat} {T : TeleS V n} (hI : TeleIn w T) {is : List V}
    (hf : FitsS T is) : isOfW w n (ptAt w (mkTower is)) = is := by
  by_cases hw : w = 0
  · rw [isOfW, ite_eq_left hw]
    subst hw
    exact (FitsS.eq_replicate_of_teleIn0 hI hf).symm
  · rw [isOfW, ptAt_pos hw, ite_eq_right hw]
    exact projList_mkTower _ _ hf.length_eq

/-- **A tuple of the index set is the tuple of a fitting list.** -/
theorem mem_towerSet_elim' {w n : Nat} {T : TeleS V n} {hT : HasTele T} {t : V}
    (ht : t ∈ˢ towerSet w T hT) :
    ∃ is : List V, FitsS T is ∧ t = ptAt w (mkTower is) := by
  by_cases hw : w = 0
  · subst hw
    obtain ⟨rfl, as, has⟩ := towerSet_zero_elim T ht
    exact ⟨as, has, (ptAt_zero _).symm⟩
  · obtain ⟨hf, heq⟩ := towerSet_elim hw T ht
    exact ⟨_, hf, by rw [ptAt_pos hw]; exact heq⟩

end ConLeche.SetModel
