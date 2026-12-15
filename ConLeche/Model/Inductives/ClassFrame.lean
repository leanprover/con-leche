module

public import ConLeche.Model.Inductives.ClassComparison
import ConLeche.Model.Rules.Kit
import ConLeche.Model.Inductives.ContKey
import ConLeche.Verify.Inductives.NestContInv
import ConLeche.SetModel.IdxTuple
import ConLeche.Verify.Level

public section

namespace ConLeche.Model.ClassCalls
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level NestHole ScB ProgScB pureOps ρ₀)

universe w

variable {V : Type w} [SetTheory V] {env : Env}
  {J : ClassCalls V} {m : EnvModel V env}
  {prog : List NestHole} {us : List Level} {ds : List Expr} {grp : List (Name × Expr)}
  {D : LfpDatum V} {σ τ : Nat → V}

structure Selected (J : ClassCalls V) (D : LfpDatum V) : Prop where
  identify : ∀ c, c < J.K → (J.major c).ind ∈ D.names →
    J.C.D c = D ∧ J.C.m c < D.k ∧ D.member (J.C.m c) = (J.major c).ind ∧
    (J.major c).nPc = D.nP ∧ J.C.ψ c = keyLv D J.ψ (J.major c).lvls ∧
    J.C.ps c J.xs = keyVals J.M J.ψ (J.major c).ds (prefixVal J.xs)
  former : ∀ b, b < D.k → ∀ φ ps, FitsS (D.params φ) ps →
    appList (J.M (D.member b) (D.lps.map φ)) ps = D.holeVal φ ps (D.carrier φ ps) b

structure Keys (J : ClassCalls V) (m : EnvModel V env) : Prop where
  off : OffBase env m.M
  agree : AgreeOn env m.M J.M
  par : ∀ x ∈ J.ctx.params, ScB J.ctx.nP x
  infer : InferClaim J.env J.M J.ψ
  defeq : DefEqClaim J.env J.M J.ψ
  select : ∀ A ∈ m.lfpBlocks, ∀ n ∈ A.names,
    ∃ D ∈ m.lfpBlocks, D.names = A.names ∧ J.Selected D
  outside : ∀ A ∈ m.lfpBlocks, ∀ c, c < J.K → (J.major c).ind ∈ A.names →
    ConLeche.familyKeyCheck (pureOps .verified) env env.find? J.p.nP (J.major c).ind
      (J.major c).lvls (J.major c).ds = .ok () ∧
    (∀ x ∈ (J.major c).ds, Frame J.p.nP x ∧ FvarsOk m.M J.ψ (prefixVal J.xs) x) ∧
    ∃ υ, ClassComparison J.M J.ψ (prefixVal J.xs) υ (J.major c).pfvs
      (J.p.formers.map (·.type)) J.p.memberNames (J.p.lps.map .param)

@[expose] def AtGroup (J : ClassCalls V) (prog : List NestHole) (us : List Level)
    (ds : List Expr) (grp : List (Name × Expr)) (c : Nat) : Prop :=
  (J.major c).ind ∈ grp.map (·.1) ∧ J.Matches c us (readArgs J.ctx prog ds)

theorem Keys.instanceAt (K : J.Keys m) (S : J.Stack prog σ τ) (sc : ProgScB J.ctx prog)
    (F : FrameAt m J.ctx prog us ds grp D) (sel : J.Selected D)
    (ht : ∀ x ∈ ds, FvarsOk m.M J.ψ τ x) :
    ClassStep.Instance J.C J.K J.xs D (keyLv D J.ψ us) (keyVals m.M J.ψ ds τ)
      (J.AtGroup prog us ds grp) := by
  constructor
  rintro c hc _ ⟨hn, matchC⟩
  have mem := (F.grp_iff _).mp hn
  have ⟨hd, _, _, _, hv, hp⟩ := sel.identify c hc mem
  have ⟨hk, hf, _, cmp⟩ := K.outside D F.hD c hc mem
  have ⟨he, hm⟩ := ConLeche.targetClassMatch_true matchC
  refine ⟨hd, ?_, ?_⟩
  · rw [hv, keyLv, keyLv, Rules.lv_eq_of_isEquivList he J.ψ]
  obtain ⟨q, hq, eq⟩ := List.mem_map.mp hn
  have ⟨_, hi⟩ := F.inst q hq
  have ⟨cv, caps, ty, hfind, hT, hI⟩ := ConLeche.nestInstType_inv hi
  change J.ctx.find? q.1 = some (.indInfo cv caps) at hfind
  rw [F.cov.find] at hfind
  have ⟨_, fit, vals, _⟩ := familyKey_fit m K.off hfind hT hI.strip (F.keyty q hq)
    (F.cov.find _) hI.lvls (fun x hx => ⟨(F.key x hx).2.1, (F.key x hx).1, (F.key x hx).2.2⟩)
    ht K.agree
  rw [eq] at hfind
  have len : (J.major c).ds.length = ds.length := by
    simpa [readArgs] using (ConLeche.targetParamsDefEq_true hm).1
  have ul : (J.major c).lvls.length = cv.levelParams.length := by
    have h := congrArg List.length (Rules.lv_eq_of_isEquivList he J.ψ)
    rw [List.length_map, List.length_map] at h
    exact h.trans hI.lvls
  have ⟨tel, fit', _⟩ := familyKey_fit m K.off hfind hT (by rw [len]; exact hI.strip)
    hk rfl ul (fun x hx => (hf x hx).1) (fun x hx => (hf x hx).2) K.agree
  have read := S.read K.par sc (ds := ds) (fun x hx => (F.key x hx).2.1.fvarsBelow)
  rw [hp, ← vals, ← read]
  refine cmp.equal K.infer K.defeq hm tel fit' ?_
  rw [read, len]
  unfold teleS at fit ⊢
  rw [evalTele_instLevels, funext (Level.substFn_of_evalEqList cv.levelParams
    (Level.isEquivList_sound he J.ψ))]
  rw [evalTele_instLevels] at fit
  exact fit

theorem Keys.push (K : J.Keys m) (S : J.Stack prog σ τ) (sc : ProgScB J.ctx prog)
    (F : FrameAt m J.ctx prog us ds grp D) (sel : J.Selected D)
    (hs : ∀ x ∈ ds, FvarsOk m.M J.ψ σ x ∧ WellDenoted m.M J.ψ σ ρ₀ x)
    (ht : ∀ x ∈ ds, FvarsOk m.M J.ψ τ x ∧ WellDenoted m.M J.ψ τ ρ₀ x)
    (ks : FitsS (D.params (keyLv D J.ψ us)) (keyVals m.M J.ψ ds σ))
    (kt : FitsS (D.params (keyLv D J.ψ us)) (keyVals m.M J.ψ ds τ))
    {Y : Nat → V} (hY : InTupleSpace (D.w (keyLv D J.ψ us)) D.N
      (D.idx (keyLv D J.ψ us) (keyVals m.M J.ψ ds σ)) Y)
    (le : TupleLe D.N (D.idx (keyLv D J.ψ us) (keyVals m.M J.ψ ds σ))
      Y (D.carrier (keyLv D J.ψ us) (keyVals m.M J.ψ ds τ)))
    (ih : ClassStep.Holds J.C J.K J.xs J.P (J.AtGroup prog us ds grp) Y)
    {b : Nat} (hb : b < D.k) {i : V}
    (hi : i ∈ˢ D.idx (keyLv D J.ψ us) (keyVals m.M J.ψ ds τ) b) :
    J.Stack ((ConLeche.grpNews us ds (J.ctx.hiAt prog.length) grp).reverse ++ prog)
      (frFrame m J.ψ us ds grp D (J.ctx.hiAt prog.length) σ Y)
      (frFrame m J.ψ us ds grp D (J.ctx.hiAt prog.length) τ
        (D.carrier (keyLv D J.ψ us) (keyVals m.M J.ψ ds τ))) := by
  have ⟨_, fit, _⟩ := mem_towerSet_elim' hi
  have ⟨_, _, _, _, tele, sort, _, sem⟩ := F.keyInst K.off (F.gidx_lt hb)
  rw [F.member_gidx hb] at tele sort sem
  have hw := keyInst_sort m tele sort ((sem J.ψ τ ht).2 kt) fit
  have read := S.read K.par sc (ds := ds) (fun x hx => (F.key x hx).2.1.fvarsBelow)
  have I := K.instanceAt S sc F sel (fun x hx => (ht x hx).1)
  apply S.push F K.off
  intro j hj
  have ⟨hlt, hmem⟩ := F.grp_member hj
  have hgrp : grp[j].1 ∈ grp.map (·.1) := List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩
  have hd := (F.grp_iff _).mp hgrp
  have ok := F.cov.block D F.hD
  refine slot (by rw [ok.wid]; exact hlt) hY le
    (F.n2 K.off S.agree hs ht ks kt hlt) (fun hn => hw ▸ hn) I ih ?_ ?_ ?_
  · have ⟨_, inst⟩ := F.inst _ (List.getElem_mem hj)
    have ⟨_, _, _, hf, _, _⟩ := ConLeche.nestInstType_inv inst
    have ⟨_, _, check⟩ := familyKeyCheck_inv hf (F.keyty _ (List.getElem_mem hj))
    have certs := checkSpineAt_certs check
    have eq : keyVals J.M J.ψ ds τ = keyVals m.M J.ψ ds τ :=
      List.map_congr_left fun x hx => (eval_congr_M_rnf K.agree ρ₀ (CertsF.rnf certs x hx)).symm
    have hv := sel.former _ hlt _ _ kt
    have levels : D.lps.map (keyLv D J.ψ us) = us.map (Level.eval J.ψ) :=
      map_assign_self (ok.lpsNodup b hb) (by rw [List.length_map, F.hul])
    rw [levels, hmem] at hv
    rw [eval_mkAppN_appList, eval_const]
    exact (congrArg (appList _) (read.trans eq)).trans hv
  · intro c hc hn
    have ⟨_, _, _, len, _⟩ := sel.identify c hc (hn.symm ▸ hd)
    rw [readArgs, List.length_map, F.hlenP, len]
  · intro c hc hn he
    have ⟨_, hlt', hm, _⟩ := sel.identify c hc (hn.symm ▸ hd)
    refine ⟨⟨hn.symm ▸ hgrp, he⟩, ?_⟩
    rw [← hn, ← hm, F.idxOf_member hlt']

end ConLeche.Model.ClassCalls
