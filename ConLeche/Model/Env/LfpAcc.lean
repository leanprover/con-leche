module

public import ConLeche.Model.Env.BlockLfpTup
public import ConLeche.SetModel.TeleAcc
import ConLeche.SetModel.Access

public section

/-!
# Accessibility at the hole lists

* At a `Type`-valued block the holes at their full arity never hold the point.
* **Items are occurrences**: a held member item at a fitting index list is an occurrence of the
  tuple (`occOf`, `inTup_occOf`), and an occurrence held by another tuple holds the item at its
  holes (`holds_of_inTup`); off a fit an item is held alike at every tuple's holes
  (`holds_of_nofit`, `appList_lamTele_nofit`).

An item names its member directly (the old ones named a frame position, `k - 1 - t`), so the
position arithmetic of the old module goes.
-/

namespace ConLeche.Model
open ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq towerSet mkTower ptAt ptAt_mkTower_mem)
open ConLeche (Name)

universe w

variable {V : Type w} [SetTheory V]

/-! ## A finite union -/

/-- A finite union. -/
noncomputable def finUnion (f : Nat → V) : Nat → V
  | 0 => empty
  | n + 1 => binUnion (finUnion f n) (f n)

theorem subset_finUnion {f : Nat → V} : ∀ {n i : Nat}, i < n → f i ⊆ˢ finUnion f n
  | 0, _, h => absurd h (by omega)
  | n + 1, i, h => by
    intro x hx
    show x ∈ˢ binUnion (finUnion f n) (f n)
    by_cases hin : i = n
    · subst hin; exact mem_binUnion.mpr (Or.inr hx)
    · exact mem_binUnion.mpr (Or.inl (subset_finUnion (by omega) x hx))

theorem finUnionS_mem {w' : Nat} (hw : w' ≠ 0) {f : Nat → V} :
    ∀ {n : Nat}, (∀ i, i < n → f i ∈ˢ (tg w' : V)) → finUnion f n ∈ˢ (tg w' : V)
  | 0, _ => empty_mem_tg w'
  | n + 1, h => (tg_isTGUniverse hw).binUnion_mem (empty_mem_tg w')
      (finUnionS_mem hw fun i hi => h i (by omega)) (h n (by omega))

namespace LfpDatum

variable {D : LfpDatum V}

variable (D) in
/-- **The member holes at their full arity.** -/
@[expose] def MemberQ : Nat → Nat → Prop := fun t n => t < D.k ∧ n = D.nIdx t

/-! ## Items and occurrences -/

variable (D) in
/-- **The occurrence of a member item**: the member, the index tuple, the value. -/
@[expose] noncomputable def occOf (ψ : Name → Nat) (o : Occ V) : Nat × V × V :=
  (o.1, ptAt (D.u o.1 ψ) (mkTower o.2.1), o.2.2)

/-- **A held item at a fitting index list is an occurrence.** -/
theorem inTup_occOf (hkN : D.k ≤ D.N) {ψ : Name → Nat} {ps : List V} {X : Nat → V}
    {o : Occ V} (hQ : AdmS D.MemberQ o) (hfit : FitsS (D.ids o.1 ψ ps) o.2.1)
    (hH : HoldsS (D.holes ψ ps X) o) : InTup D.N (D.idx ψ ps) X (D.occOf ψ o) := by
  obtain ⟨t, vs, y⟩ := o
  obtain ⟨ht, -⟩ := hQ
  unfold HoldsS at hH
  simp only at hH hfit ⊢
  rw [holes_getD ht, holeVal_app hfit] at hH
  exact ⟨show t < D.N by omega, ptAt_mkTower_mem hfit, hH⟩

/-- **An occurrence held by another tuple holds the item at its holes** (at a fitting list). -/
theorem holds_of_inTup {ψ : Name → Nat} {ps : List V} {X' : Nat → V} {o : Occ V}
    (hQ : AdmS D.MemberQ o) (hfit : FitsS (D.ids o.1 ψ ps) o.2.1)
    (hin : InTup D.N (D.idx ψ ps) X' (D.occOf ψ o)) : HoldsS (D.holes ψ ps X') o := by
  obtain ⟨t, vs, y⟩ := o
  obtain ⟨ht, -⟩ := hQ
  unfold HoldsS
  simp only at hfit ⊢
  rw [holes_getD ht, holeVal_app hfit]
  exact hin.2.2

/-- **Off a fitting list an item is held alike at every tuple's holes**: the hole's value there
does not read the tuple (its fibres are strict sets or truth values, never the point). -/
theorem holds_of_nofit {ψ : Name → Nat} {ps : List V} {X X' : Nat → V}
    (hX : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X)
    (hX' : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X') (hkN : D.k ≤ D.N) {o : Occ V}
    (hQ : AdmS D.MemberQ o) (hn : ¬ FitsS (D.ids o.1 ψ ps) o.2.1)
    (hH : HoldsS (D.holes ψ ps X) o) : HoldsS (D.holes ψ ps X') o := by
  obtain ⟨t, vs, y⟩ := o
  obtain ⟨ht, hlen⟩ := hQ
  unfold HoldsS at hH ⊢
  simp only at hlen hn hH ⊢
  rw [holes_getD ht] at hH ⊢
  have htN : t < D.N := by omega
  have hne : ∀ (Y : Nat → V), InTupleSpace (D.w ψ) D.N (D.idx ψ ps) Y →
      ∀ ws, FitsS (D.ids t ψ ps) ws →
        SetTheory.app (Y t) (ptAt (D.u t ψ) (mkTower ws)) ≠ pt :=
    fun Y hY ws hws =>
      (IsTy_of_mem_strictU (famSpace_app (hY t htN) (ptAt_mkTower_mem hws))).ne_pt
  unfold holeVal at hH ⊢
  rw [appList_lamTele_nofit _ (hne X' hX') (hne X hX) hlen hn]
  exact hH

/-! ## Point-free holes -/

/-- **The member holes never hold the point** at a positive level. -/
theorem holes_ptFree (hkN : D.k ≤ D.N) {ψ : Name → Nat} {ps : List V} (hw : D.w ψ ≠ 0)
    {X : Nat → V} (hX : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X)
    (t : Nat) (vs : List V) (q : D.MemberQ t vs.length) :
    ¬ (pt : V) ∈ˢ appList ((D.holes ψ ps X).getD t empty) vs := by
  have ⟨ht, hlen⟩ := q
  intro hpt
  have htN : t < D.N := by omega
  rw [holes_getD ht] at hpt
  unfold holeVal at hpt
  rcases appList_lamTele_full (D.ids t ψ ps)
      (fun is => SetTheory.app (X t) (ptAt (D.u t ψ) (mkTower is))) hlen with
    ⟨hf, he⟩ | ⟨-, he | he⟩
  · rw [he] at hpt
    have hs := famSpace_app (hX t htN) (ptAt_mkTower_mem (w := D.u t ψ) hf)
    exact (((mem_strictU_pos hw).mp hs).2).2 hpt
  · rw [he] at hpt
    exact not_mem_empty _ hpt
  · rw [he] at hpt
    exact not_mem_self _ hpt

end LfpDatum

end ConLeche.Model
