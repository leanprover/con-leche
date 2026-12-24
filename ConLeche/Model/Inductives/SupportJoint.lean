module

public import ConLeche.Model.Inductives.SupportMove
import ConLeche.SetModel.PiTeleSort

public section

/-!
# A container's carrier is accessible

`joint` turns supports of the frame's constructors (`constructorSupport`) into supports of the
elements of `D`'s carrier at the frame's parameter values.  Its items are the ancestor walk's
admissible items, held at the ancestor valuation, and its bound is `accPaths` of the
constructors' bounds.  The proof is the least-tuple closure `lfpP_acc_group`
(`SetModel/Access.lean`) with the ancestor valuation as the parameter: an item of a new frame
hole becomes an occurrence in the group's tuple.  `sameHole` and `transferHole` show that
related valuations give equal hole types, so an item whose indices do not fit is held alike.
`supportNested` (SupportNested.lean) uses `joint`.
-/

namespace ConLeche.Model.FrameAt lim

variable {lim : Nat}
open Sem SetTheory SetModel Tower

universe w
variable {V : Type w} [SetTheory V] {E : Env} {m : EnvModel V E} {D : LfpDatum V}
  {ctx : NestCtx} {prog : List NestHole} {us : List Level} {ds : List Expr}
  {φ : Name → Nat} {σ τ : Nat → V} {grp : List (Name × Expr)} {R : SupportFrames V}
  (F : FrameAt lim m ctx prog us ds grp D)

include F

/-- **Related valuations give equal hole types**: the instance type mentions no hole. -/
theorem sameHole (inputs : ∀ ψ, Rules.RulesInputs m ψ)
    (args : ∀ e ∈ ds, Frame (ctx.hiAt prog.length) e)
    (left : ∀ e ∈ ds, FvarsOk m.M φ σ e) (right : ∀ e ∈ ds, FvarsOk m.M φ τ e)
    (ag : ∀ l, ¬ (ctx.nP ≤ l ∧ l < ctx.hiAt prog.length) → σ l = τ l)
    (ps : FitsS (D.params (assign D φ us)) (values m.M φ ds σ))
    (qs : FitsS (D.params (assign D φ us)) (values m.M φ ds τ))
    (c : Nat) (hc : c < D.N) :
    D.holeTy (assign D φ us) (values m.M φ ds σ) c =
      D.holeTy (assign D φ us) (values m.M φ ds τ) c := by
  have hm := List.getElem_mem (F.index_lt (F.width ▸ hc))
  have s := F.keyRead inputs hm args left
  have t := F.keyRead inputs hm args right
  have h := eval_nestOcc_congr (M := m.M) (ψ := φ) s.2.2.1 ag ρ₀
  rw [(s.2.2.2.2.2 ps).1, (t.2.2.2.2.2 qs).1, F.index_member (F.width ▸ hc)] at h
  exact h

omit F in
/-- An item held by member `c`'s hole value at `Y` is held at `Z`, given that it moves at fitting
indices; at indices that do not fit, the two hole values agree. -/
theorem transferHole {q : Name → Nat} {ps qs vs : List V} {Y Z : Nat → V} {c : Nat} {x : V}
    (hc : c < D.N) (ty : D.holeTy q ps c = D.holeTy q qs c)
    (hY : InTupleSpace (D.w q) D.N (D.idx q ps) Y) (hZ : InTupleSpace (D.w q) D.N (D.idx q qs) Z)
    (len : vs.length = D.nIdx c) (mem : x ∈ˢ appList (D.holeVal q ps Y c) vs)
    (step : FitsS (D.ids c q ps) vs → x ∈ˢ SetTheory.app (Y c) (ptAt (D.u c q) (mkTower vs)) →
      x ∈ˢ SetTheory.app (Z c) (ptAt (D.u c q) (mkTower vs))) :
    x ∈ˢ appList (D.holeVal q qs Z c) vs := by
  by_cases fit : FitsS (D.ids c q ps) vs
  · rw [LfpDatum.holeVal_app fit] at mem
    rw [LfpDatum.holeVal_app (piTele_univ_fitsS_of_eq ty fit).1]
    exact step fit mem
  unfold LfpDatum.holeVal at mem ⊢
  rw [← appList_lamTele_nofit_tele ty _ _ len fit]
  · exact mem
  · exact fun _ h => (IsTy_of_mem_strictU (famSpace_app (hY c hc) (ptAt_mkTower_mem h))).ne_pt
  · exact fun _ h => (IsTy_of_mem_strictU (famSpace_app (hZ c hc) (ptAt_mkTower_mem h))).ne_pt

/-- **The carrier is accessible in the ancestor valuation**: given supports of every
constructor's hole fit, every element of member `c`'s carrier at an index has a support of
ancestor items under `accPaths (A σ)` that keeps it in the carrier at every related valuation
with fitting parameter values. -/
theorem joint {u : Nat} (rel : SupportRel u ctx prog R) (inputs : ∀ ψ, Rules.RulesInputs m ψ)
    (args : ∀ e ∈ ds, Frame (ctx.hiAt prog.length) e)
    (place : ∀ σ, R σ σ → ∀ e ∈ ds, FvarsOk m.M φ σ e)
    {A : (Nat → V) → V}
    (step : ∀ σ, R σ σ →
      let q := assign D φ us
      let ps := values m.M φ ds σ
      FitsS (D.params q) ps →
      ∀ Y, InTupleSpace (D.w q) D.N (D.idx q ps) Y →
      ∀ c, c < D.N → ∀ j fs i, D.HFits q ps Y i c j fs →
        ∃ (B : V) (g : V → Occ V), B ⊆ˢ A σ ∧
          (∀ b, b ∈ˢ B → SupportAdm ctx (more ctx prog us ds grp) (g b) ∧
            supportHolds (extend D m.M φ ctx prog us ds grp σ Y) (g b)) ∧
          ∀ τ, R σ τ → let qs := values m.M φ ds τ
            FitsS (D.params q) qs → ∀ Z, InTupleSpace (D.w q) D.N (D.idx q qs) Z →
            (∀ b, b ∈ˢ B → supportHolds (extend D m.M φ ctx prog us ds grp τ Z) (g b)) →
            D.HFits q qs Z i c j fs) :
    ∀ σ, R σ σ → let q := assign D φ us
      let ps := values m.M φ ds σ
      FitsS (D.params q) ps → ∀ c, c < D.N → ∀ i, i ∈ˢ D.idx q ps c →
      ∀ x, x ∈ˢ SetTheory.app (D.carrier q ps c) i →
        ∃ (B : V) (g : V → Occ V), B ⊆ˢ accPaths (A σ) ∧
          (∀ b, b ∈ˢ B → SupportAdm ctx prog (g b) ∧ supportHolds σ (g b)) ∧
          ∀ τ, R σ τ → FitsS (D.params q) (values m.M φ ds τ) →
            (∀ b, b ∈ˢ B → supportHolds τ (g b)) →
            x ∈ˢ SetTheory.app (D.carrier q (values m.M φ ds τ) c) i := by
  let q := assign D φ us
  let ps := values m.M φ ds
  let S := fun σ => R σ σ ∧ FitsS (D.params q) (ps σ)
  let P := fun σ τ => R σ τ ∧ S σ ∧ S τ
  let H := fun σ (o : Occ V) => SupportAdm ctx prog o ∧ supportHolds σ o
  let Is := fun σ => D.idx q (ps σ)
  let Θ := fun σ => D.Φ q (ps σ)
  let ok := (m.lfp_ok D F.stored).1
  have same : ∀ σ τ, P σ τ → ∀ c, c < D.N → D.holeTy q (ps σ) c = D.holeTy q (ps τ) c := by
    intro σ τ hr
    exact F.sameHole inputs args (place σ hr.2.1.1) (place τ hr.2.2.1) (rel.agree σ τ hr.1)
      hr.2.1.2 hr.2.2.2
  have acc : AccJointG (D.w q) D.N Is S P H (· < D.N) Θ A := by
    intro σ Y hs U c hc _ i hi x hx
    obtain ⟨j, fs, hf, rfl⟩ := (ok.fibre q (ps σ) hs.2 Y U c hc i hi x).mp hx
    have ⟨B, g, hb, held, lift⟩ := step σ hs.1 hs.2 Y U c hc j fs i hf
    classical
    let idx := fun (o : Occ V) => D.names.idxOf (grp.getD (o.1 - ctx.hiAt prog.length) default).1
    let keep := fun b => (g b).1 < ctx.hiAt prog.length ∨ FitsS (D.ids (idx (g b)) q (ps σ)) (g b).2.1
    let send := fun b => if (g b).1 < ctx.hiAt prog.length then Sum.inl (g b)
      else Sum.inr (idx (g b), ptAt (D.u (idx (g b)) q) (mkTower (g b).2.1), (g b).2.2)
    refine ⟨sep B keep, send, fun b h => hb _ (sep_subset b h), ?_, ?_⟩
    · intro b h
      have ⟨hB, hK⟩ := mem_sep.mp h
      have ⟨adm, mem⟩ := held b hB
      rcases moreAdm adm with ⟨lt, old⟩ | ⟨t, ht, eq, ar⟩
      · rw [show send b = Sum.inl (g b) from ite_eq_left lt]
        exact ⟨old, (holdsOld (m := m) lt).mp mem⟩
      have ne : ¬ (g b).1 < ctx.hiAt prog.length := by omega
      have id : idx (g b) = D.names.idxOf grp[t].1 := by
        simp [idx, eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
      have fit := hK.resolve_left ne
      rw [id] at fit
      have got := (holdsNew (m := m) ht eq).mp mem
      rw [LfpDatum.holeVal_app fit] at got
      simp only [send, ite_eq_right ne, id, ItemIn]
      have lt : D.names.idxOf grp[t].1 < D.N := F.width.symm ▸ (F.member_index (List.getElem_mem ht)).1
      exact ⟨lt, lt, ptAt_mkTower_mem fit, got⟩
    intro τ Z hr ht W items
    have Hidx : D.idx q (ps σ) c = D.idx q (ps τ) c := LfpDatum.idx_eq_of_holeTy (same _ _ hr _ hc)
    refine (ok.fibre q (ps τ) ht.2 Z W c hc i (Hidx ▸ hi) _).mpr
      ⟨j, fs, lift τ hr.1 ht.2 Z W (fun b hB => ?_), rfl⟩
    have ⟨adm, mem⟩ := held b hB
    rcases moreAdm adm with ⟨lt, old⟩ | ⟨t, ht, eq, ar⟩
    · have h := items b (mem_sep.mpr ⟨hB, Or.inl lt⟩)
      rw [show send b = Sum.inl (g b) from ite_eq_left lt] at h
      exact (holdsOld (m := m) lt).mpr h.2
    let c' := D.names.idxOf grp[t].1
    have nc : c' < D.N := F.width.symm ▸ (F.member_index (List.getElem_mem ht)).1
    have key := F.keyRead inputs (List.getElem_mem ht) args (place σ hs.1)
    have len := ar.trans key.2.2.2.1
    have id : idx (g b) = c' := by simp [idx, eq, c', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    have ne : ¬ (g b).1 < ctx.hiAt prog.length := by omega
    apply (holdsNew (m := m) ht eq).mpr
    refine transferHole nc (same _ _ hr c' nc) U W len ((holdsNew (m := m) ht eq).mp mem) ?_
    intro fit _
    have h := items b (mem_sep.mpr ⟨hB, Or.inr (id.symm ▸ fit)⟩)
    simp only [send, ite_eq_right ne, id, ItemIn] at h
    exact h.2.2.2
  haveI : Nonempty (Occ V) := ⟨(0, [], empty)⟩
  have close := lfpP_acc_group (Sp := S) (Rp := P) (G := (· < D.N)) (IsY := Is) (Θ := Θ)
    (fun σ τ hr c hc => LfpDatum.idx_eq_of_holeTy (same _ _ hr _ hc))
    (fun σ hs => ok.closed hs.2)
    (fun σ hs => ok.maps q (ps σ) hs.2)
    (fun σ hs => (ok.acc q (ps σ) hs.2).elim fun U h => ⟨U, h.2⟩) acc
  intro σ hr q' ps' fit c hc i hi x hx
  have ⟨B, g, hb, mem, lift⟩ := close σ ⟨hr, fit⟩ c hc hc i hi x hx
  exact ⟨B, g, hb, mem, fun τ hr' f hg => lift τ ⟨hr', ⟨hr, fit⟩,
    rel.refl _ _ (rel.symm _ _ hr'), f⟩ ⟨rel.refl _ _ (rel.symm _ _ hr'), f⟩
      (fun b hb => ⟨(mem b hb).1, hg b hb⟩)⟩

end ConLeche.Model.FrameAt lim
