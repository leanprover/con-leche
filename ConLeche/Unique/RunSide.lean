module

public import ConLeche.Unique.RunSig
import ConLeche.Unique.IotaRun
import ConLeche.Unique.Input
import ConLeche.Unique.Run
import ConLeche.Verify.Inductives.GenRecCons
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Model.Inductives.GenParamsLive
import ConLeche.Model.Inductives.GenRuleSyn
import ConLeche.Model.Inductives.GenCallCrestRun
import ConLeche.Verify.Inductives.TargetAuxFire

public section

/-!
# The run side from the run (task #643)

Step 5′: the `RunSide` facts of `RunSig.lean`, discharged from the run where they are the run's.
A plain block's classes are its members at the block's level parameters and the canonical
parameters (`RunView.plainCls`), so a model's carriers `rX` and constructor values `cvOf` read
the level values only at the block's level parameters: at every elimination level they are the
ones at `ℓ = 0` (`RunView.rX_elim`, `RunView.cvOf_elim`).
-/

namespace ConLeche.Unique

open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name Level ConstantInfo BlockShape TargetMajor ClassGen σ₀ ρ₀ mkFEnv)

universe u

variable {V : Type u} [SetTheory V]

variable {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}

/-- **A plain block's class**: at the block's level parameters and the canonical parameters. -/
theorem RunView.plainCls (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true) {t : Nat} (ht : t < R.g.cls.length) :
    (R.g.cls.getD t default).lvls = v.p₁.lps.map .param ∧
      (R.g.cls.getD t default).ds = v.ctx.params.take v.p₁.nP := by
  have hMt : R.Ms[t]? = some (R.g.cls.getD t default) := by
    show R.Ms[t]? = some (R.Ms.getD t default)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < R.Ms.length from ht)]
    rfl
  have hmem : (R.g.cls.getD t default).member.isSome = true := by
    obtain ⟨hlN, hallN⟩ := ConLeche.classesNfs_run R.hMs
    have htl : t < v.Ms.length := by
      have := (List.getElem?_eq_some_iff.mp hMt).1; omega
    obtain ⟨nfs, hMt', -⟩ := hallN t _ (List.getElem?_eq_getElem htl)
    rw [Option.some.inj (hMt.symm.trans hMt')]
    exact hplainB v.Ms[t] (List.getElem_mem htl)
  obtain ⟨-, -, hclv, hcds, -⟩ := v.memberCls R hMt hmem
  exact ⟨hclv, hcds⟩

/-- **A plain block's class, with its former**: member `i` of the block, its index count and its
former type the member's. -/
theorem RunView.plainFormer (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true) {t : Nat} (ht : t < R.g.cls.length) :
    ∃ i, i < v.p₁.k ∧ (R.g.cls.getD t default).member = some i ∧
      (R.g.cls.getD t default).nIdx = (blkMem v.p₁ i).nIdx ∧
      R.g.formerTys.getD t default = (blkMem v.p₁ i).cvT.type := by
  have hMt : R.Ms[t]? = some (R.g.cls.getD t default) := by
    show R.Ms[t]? = some (R.Ms.getD t default)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < R.Ms.length from ht)]
    rfl
  have hmem : (R.g.cls.getD t default).member.isSome = true := by
    obtain ⟨hlN, hallN⟩ := ConLeche.classesNfs_run R.hMs
    have htl : t < v.Ms.length := by
      have := (List.getElem?_eq_some_iff.mp hMt).1; omega
    obtain ⟨nfs, hMt', -⟩ := hallN t _ (List.getElem?_eq_getElem htl)
    rw [Option.some.inj (hMt.symm.trans hMt')]
    exact hplainB v.Ms[t] (List.getElem_mem htl)
  obtain ⟨ms, -, -, -, -, -, i, hmi, hmsi, hnI⟩ := v.memberCls R hMt hmem
  have hik : i < v.p₁.k := (List.getElem?_eq_some_iff.mp hmsi).1
  have hbm : blkMem v.p₁ i = ms := by
    unfold blkMem; rw [List.getD_eq_getElem?_getD, hmsi]; rfl
  obtain ⟨-, hallF⟩ := ConLeche.except_mapM_getElem? R.hformer
  obtain ⟨b, hb, hrun⟩ := hallF t _ hMt
  unfold ConLeche.classFormerTy at hrun
  rw [hmi] at hrun
  simp only [pure, Except.pure, Except.ok.injEq] at hrun
  refine ⟨i, hik, hmi, ?_, ?_⟩
  · rw [hnI, hbm]
  · show R.formerTysC.getD t default = _
    rw [List.getD_eq_getElem?_getD, hb, Option.getD_some, ← hrun, hbm]
    show ((v.p₁.members.map (fun ms : ConLeche.MemberShape => ms.cvT)).getD i default).type = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hmsi]; rfl

/-- The recursors' level values agree with the block's on the block's level parameters. -/
theorem assign_elimVals {p : BlockShape} (hnd : (ConLeche.recLps p).Nodup) {ℓ : Nat}
    {lvals : List Nat} {n : Name} (hn : n ∈ p.lps) :
    Level.assign (ConLeche.recLps p) (elimVals p ℓ lvals) n = Level.assign p.lps lvals n := by
  unfold ConLeche.recLps elimVals at *
  split
  · rename_i hl
    simp only [hl] at hnd
    have hne : p.elim ≠ n := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hn)
    simp [Level.assign, hne]
  · rfl

/-- The block's level parameters, evaluated. -/
theorem lps_eval {lps : List Name} {φ φ' : Name → Nat} (h : ∀ n ∈ lps, φ n = φ' n) :
    (lps.map Level.param).map (Level.eval φ) = (lps.map Level.param).map (Level.eval φ') := by
  simp only [List.map_map]
  exact List.map_congr_left fun n hn => by simp [Level.eval, h n hn]

/-- **The carriers read the level values only at the block's level parameters.** -/
theorem RunView.rX_elim (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true) (hnd : (ConLeche.recLps v.p₁).Nodup)
    (M' : Name → List Nat → V) {ps : List V} (hps : ps.length = R.g.nP) {lvals : List Nat}
    (ℓ ℓ' : Nat) (t : Nat) (is : List V) :
    rX M' (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals)) R.g ps t is =
      rX M' (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ' lvals)) R.g ps t is := by
  by_cases ht : t < R.g.cls.length
  · obtain ⟨hlv, hds⟩ := v.plainCls R hplainB ht
    unfold rX
    rw [hlv, hds, v.params_eval (by rw [hps]; exact Nat.le_refl _), v.params_eval (by rw [hps]; exact Nat.le_refl _),
      lps_eval (φ' := Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ' lvals))
        fun n hn => (assign_elimVals hnd hn).trans (assign_elimVals hnd hn).symm]
  · have : R.g.cls.getD t default = default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ht)]; rfl
    unfold rX; rw [this]; rfl

/-- **The constructor values read the level values only at the block's level parameters.** -/
theorem RunView.cvOf_elim (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true) (hnd : (ConLeche.recLps v.p₁).Nodup)
    (M' : Name → List Nat → V) {ps : List V} (hps : ps.length = R.g.nP) {lvals : List Nat}
    (ℓ ℓ' : Nat) (t j : Nat) :
    cvOf M' (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals)) R.g ps t j =
      cvOf M' (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ' lvals)) R.g ps t j := by
  by_cases ht : t < R.g.cls.length
  · obtain ⟨hlv, hds⟩ := v.plainCls R hplainB ht
    unfold cvOf
    rw [hlv, hds, v.params_eval (by rw [hps]; exact Nat.le_refl _), v.params_eval (by rw [hps]; exact Nat.le_refl _),
      lps_eval (φ' := Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ' lvals))
        fun n hn => (assign_elimVals hnd hn).trans (assign_elimVals hnd hn).symm]
  · have : R.g.cls.getD t default = default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ht)]; rfl
    unfold cvOf; rw [this]; rfl

/-- **The run's facts about a model at one level-value assignment** not yet discharged from the run
(`RunView.runSide` supplies the rest of `RunSide`). -/
structure RunRest (g : ClassGen) (ps : List V) (T : TSig V) (M' : Name → List Nat → V)
    (φ : Name → Nat) : Prop where
  ctorMem : ∀ t j fs, t < T.K → j < T.nC t → FitsS (ftOf M' φ g ps t j) fs →
    appList (cvOf M' φ g ps t j) fs ∈ˢ rX M' φ g ps t (resOf M' φ g ps t j fs)

/-- `instPisWith` succeeds on a long enough `∀`-telescope. -/
theorem instPisWith_isSome_of : ∀ (ds : List Expr) {F : Expr} (n : Nat),
    (F.stripPis (ds.length + n)).isSome = true → ∃ r, ConLeche.instPisWith ds F = some r
  | [], F, _, _ => ⟨F, rfl⟩
  | a :: as, .forallE A B, n, h => by
    have h' : (B.stripPis (as.length + n)).isSome = true := by
      rw [show (a :: as).length + n = (as.length + n) + 1 by simp; omega] at h
      simpa [Expr.stripPis] using h
    exact instPisWith_isSome_of as n (Expr.stripPis_instantiate1_isSome (v := a) _ 0 h')
  | _ :: as, .bvar _, _, h | _ :: as, .fvar _ _, _, h | _ :: as, .sort _, _, h
  | _ :: as, .const _ _, _, h | _ :: as, .app _ _, _, h | _ :: as, .lam _ _, _, h
  | _ :: as, .letE _ _ _, _, h | _ :: as, .lit _, _, h | _ :: as, .proj _ _ _, _, h => by
    rw [List.length_cons, Nat.add_right_comm] at h
    simp [Expr.stripPis] at h

/-- **A plain class's index telescope at the parameters** is read alike in two models agreeing
on the pre-block environment, at two level-value assignments agreeing on the block's level
parameters. -/
theorem RunView.clsTy_tele (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true) {M M' : Name → List Nat → V}
    (hag : AgreeOn env M M') {φ φ' : Name → Nat} (hφ : ∀ n ∈ v.p₁.lps, φ n = φ' n)
    {ps : List V} (hps : ps.length = R.g.nP) {t : Nat} (ht : t < R.g.cls.length) :
    (evalTele M φ (setFs σ₀ 0 ps) (R.g.cls.getD t default).nIdx ρ₀ (clsTy R.g t) : TeleS V _) =
      evalTele M' φ' (setFs σ₀ 0 ps) _ ρ₀ (clsTy R.g t) := by
  obtain ⟨-, hds⟩ := v.plainCls R hplainB ht
  obtain ⟨i, hik, -, hnI, hF⟩ := v.plainFormer R hplainB ht
  obtain ⟨hres, hfv, -, hlpd, ⟨s, bs, hst, -⟩, -⟩ := blockFormer_facts v.hInd v.hAt v.hlps hik
  obtain ⟨hpl, hpv⟩ := v.params_fvars
  have hdl : (v.ctx.params.take v.p₁.nP).length = v.p₁.nP := by simp [hpl]
  have hdb : ∀ a ∈ v.ctx.params.take v.p₁.nP, a.looseBVarsBounded 0 = true := fun a ha => by
    obtain ⟨k, hk⟩ := List.getElem?_of_mem (List.mem_of_mem_take ha)
    obtain ⟨ty, rfl⟩ := hpv k a hk
    rfl
  have hstr : ((blkMem v.p₁ i).cvT.type.stripPis
      ((v.ctx.params.take v.p₁.nP).length + (R.g.cls.getD t default).nIdx)).isSome = true := by
    rw [hdl, hnI, hst]; rfl
  obtain ⟨r, hr⟩ := instPisWith_isSome_of _ _ hstr
  have hc : clsTy R.g t = r := by unfold clsTy; rw [hds, hF, hr]; rfl
  have hpl' : v.p₁.nP ≤ ps.length := by rw [hps]; exact Nat.le_refl _
  have key : ∀ (M : Name → List Nat → V) (φ : Name → Nat),
      (evalTele M φ (setFs σ₀ 0 ps) (R.g.cls.getD t default).nIdx ρ₀ r : TeleS V _) =
        evalTele M φ σ₀ _ (pushList ps ρ₀) (piBody v.p₁.nP (blkMem v.p₁ i).cvT.type) := by
    intro M φ
    rw [(ConLeche.Sem.evalTele_instPisWith (setFs σ₀ 0 ps) _ ρ₀ _ hr hdb hstr).1,
      v.params_eval hpl', List.take_of_length_le (by rw [hps]; exact Nat.le_refl _), hdl,
      evalTele_fvar_irrel _ σ₀ _ _ (hasFvar_piBody _ hfv)]
  rw [hc, key, key, evalTele_congr_M hag _ _ (piBody_constsResolve _ hres),
    evalTele_congr_φ hφ _ _ (piBody_allLevelParamsDefined _ hlpd)]

/-- **The parameters fit the generated prefix in a model** when they fit the block's parameter
telescope (the first former's, the run's datum's `params`) in a model agreeing on the pre-block
environment, at level values agreeing on the block's level parameters. -/
theorem RunView.params_side (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (S : BlockSide v R) {M M' : Name → List Nat → V}
    (hag : AgreeOn env M M') {φ φ' : Name → Nat} (hφ : ∀ n ∈ v.p₁.lps, φ n = φ' n)
    {ps : List V} (hpf : FitsS (evalTele M φ σ₀ v.p₁.nP ρ₀ (blkMem v.p₁ 0).cvT.type) ps) :
    ∀ k, k < R.g.nP → ps.getD k empty ∈ˢ eval M' φ' (setFs σ₀ 0 ps) ρ₀ (R.g.pre.getD k default) := by
  obtain ⟨cv0, fvsP, rest, h0, hop, hctx, -⟩ := ConLeche.blockNestCtx_inv v.hctx
  have hcv0 : cv0 = (blkMem v.p₁ 0).cvT := by
    simp only [ConLeche.BlockShape.formers, List.head?_map, Option.map_eq_some_iff] at h0
    obtain ⟨ms, hms, rfl⟩ := h0
    simp only [blkMem]
    cases hm : v.p₁.members with
    | nil => rw [hm] at hms; exact nomatch hms
    | cons a as => rw [hm] at hms; simp at hms; subst hms; rfl
  subst hcv0
  have hp : R.g.params = fvsP := by show v.ctx.params = fvsP; rw [hctx]; rfl
  obtain ⟨hres, hfv, -, hlpd, -⟩ := blockFormer_facts v.hInd v.hAt v.hlps R.hk
  rw [evalTele_congr_M hag _ _ hres, evalTele_congr_φ hφ _ _ hlpd] at hpf
  obtain ⟨hlen, hheq, -⟩ := openTele_openPisAtFvars (M := M') (φ := φ') ρ₀ v.p₁.nP σ₀ hop
    (fvarsBelow_zero_of_hasFvar hfv)
  have h2 := (FitsS_of_heq (by simpa using hlen) hheq ps).mpr hpf
  have hsc : ∀ (k : Nat) (b : Expr), (fvsP.map Expr.fvarTypeD)[k]? = some b →
      Expr.fvarsBelow (0 + k) b := by
    intro k b hb
    rw [List.getElem?_map] at hb
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨ty, rfl, hty⟩ := S.genScoped.params k x (by rw [hp]; exact hx)
    rw [Nat.zero_add]; exact hty.1.fvarsBelow
  have hmem := FitsS_openTele_mem ρ₀ _ hsc h2
  obtain ⟨slotBs, hpre⟩ := ConLeche.Model.ClassGen.pre_params S.genScoped
  have hpsl : ps.length = fvsP.length := by
    have := FitsS.length_eq h2; simpa using this
  intro k hk
  have hkl : k < fvsP.length := by rw [hlen]; exact hk
  rw [hpre, hp, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simpa using hkl),
    List.getElem?_eq_getElem (by omega : k < ps.length)]
  exact hmem k _ _ (List.getElem?_eq_getElem _) (by simp [hkl])

/-! ## The `ih` majors -/

/-- `recOf` picks the fields at the recursive positions. -/
theorem recOf_eq_filter : ∀ (ks : List Bool) (fs : List V),
    recOf ks fs = ((List.range ks.length).filter (fun i => ks.getD i false)).map
      (fun i => fs.getD i empty)
  | [], _ => rfl
  | b :: ks, fs => by
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    have ih := recOf_eq_filter ks fs.tail
    have hc : ((fun i => (b :: ks).getD i false) ∘ Nat.succ) = fun i => ks.getD i false := rfl
    have hf : (fun i => fs.getD i empty) ∘ Nat.succ = fun i => fs.tail.getD i empty := by
      funext i; cases fs <;> simp
    cases b <;> simp only [recOf, List.getD_cons_zero, Bool.false_eq_true, ite_false, ite_true,
      List.map_cons, List.map_map, hc, hf, ih] <;> cases fs <;> rfl

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
      filterMap_congr_mem fun b hb => h b (List.mem_cons_of_mem a hb)]

/-- The recursive positions of a constructor are its `recs`' field positions. -/
theorem recs_fst (x : ClassCtor) :
    x.recs.map (·.1) = (List.range (kindsB x).length).filter (fun i => (kindsB x).getD i false) := by
  unfold ClassCtor.recs
  rw [kindsB_length, List.map_filterMap, ← List.filterMap_eq_filter]
  refine filterMap_congr_mem fun i hi => ?_
  have hi' : i < x.nF := List.mem_range.mp hi
  simp only [kindsB, List.getD_eq_getElem?_getD, List.getElem?_map]
  split <;> simp_all [Option.guard]

/-- **The `r`-th recursive field** of the fields `fs`. -/
theorem recOf_getD (x : ClassCtor) (fs : List V) {r : Nat} (hr : r < x.recs.length) :
    (recOf (kindsB x) fs).getD r empty = fs.getD (x.recs.getD r default).1 empty := by
  rw [recOf_eq_filter, ← recs_fst, List.map_map, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]

/-- **The `ih` majors are the recursive fields applied** (`RunSide.ihX`), from the layout: every
constructor has a generated rule, so its declared telescope opens at the rule prefix. -/
theorem ihX_of_layout {g : ClassGen} {ps : List V} {M₀ : Name → List Nat → V} {φ₀ : Name → Nat}
    {rof : Nat → Option Name} {rlvls : List Level}
    (L : Layout g (runTSig M₀ φ₀ g ps).sig rof rlvls) (hpsl : ps.length = g.nP)
    (M' : Name → List Nat → V) (φ : Name → Nat) :
    ∀ t j fs, t < (runTSig M₀ φ₀ g ps).K → j < (runTSig M₀ φ₀ g ps).nC t →
      FitsS (ftOf M' φ g ps t j) fs →
      ∀ r (h : r < (genIhd M' φ g (idRd g) (xs0 g ps) t j fs).length) a,
        FitsS (genIhd M' φ g (idRd g) (xs0 g ps) t j fs)[r].tele a →
        (genIhd M' φ g (idRd g) (xs0 g ps) t j fs)[r].x a =
          appList ((recOf ((runTSig M₀ φ₀ g ps).ks t j) fs).getD r empty) a := by
  intro t j fs ht hj hfs r hr a ha
  obtain ⟨rhs, hrule⟩ := L.rule t ht j hj
  obtain ⟨s, fvs, res, ws, ihs, -, -, hop, -⟩ := classGenRule_spec hrule
  have hfl := hfs.length_eq
  have hxl : (xs0 g ps).length = g.pre.length := by
    unfold xs0
    rw [ConLeche.ClassGen.prefixBinders_length L.hg.pre, L.hg.params_len]
    simp [hpsl]
  have hrl : r < (ctorAt g t j).recs.length := by simpa [genIhd, ctorAt] using hr
  rw [genIhdS_x (rd := idRd g) rfl hop hxl hfl (List.getElem?_eq_getElem hrl)
    (List.getElem?_eq_getElem hr) a ha.length_eq]
  show _ = appList ((recOf (kindsB (ctorAt g t j)) fs).getD r empty) a
  rw [recOf_getD _ _ hrl, List.getD_eq_getElem?_getD (l := (ctorAt g t j).recs),
    List.getElem?_eq_getElem hrl]
  rfl

/-- **`RunSide` from the run**: the carriers and constructor values at elimination level `0`
serve every level; the index telescopes and the parameters' fit are the pre-block model's. -/
theorem RunView.runSide (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (S : BlockSide v R) (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true)
    (hnd : (ConLeche.recLps v.p₁).Nodup) {M₀ M' : Name → List Nat → V} (hag : AgreeOn env M₀ M')
    {ps : List V} (hps : ps.length = R.g.nP) {lvals : List Nat}
    (hpf : FitsS (evalTele M₀ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) σ₀
      v.p₁.nP ρ₀ (blkMem v.p₁ 0).cvT.type) ps) {ℓ : Nat}
    {rof : Nat → Option Name} {rlvls : List Level}
    (L : Layout R.g (runTSig M₀ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals))
      R.g ps).sig rof rlvls)
    (hR : RunRest R.g ps (runTSig M₀ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals))
      R.g ps) M' (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals)))
    (hX : ∀ t, t < R.g.cls.length → ∀ i, FitsS ((runTSig M₀
        (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps).IT t) i → IsTy
      (rX M' (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps t i)) :
    RunSide R.g ps (runTSig M₀ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps)
      M' (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals))
      (rX M' (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps)
      (cvOf M' (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps) where
  IT t i ht := by
    show FitsS (evalTele M₀ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals))
      (setFs σ₀ 0 ps) (R.g.cls.getD t default).nIdx ρ₀ (clsTy R.g t)) i ↔ _
    rw [v.clsTy_tele R hplainB hag (φ' := Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals))
      (fun n hn => (assign_elimVals hnd hn).trans (assign_elimVals hnd hn).symm) hps ht]
  ihX := ihX_of_layout L hps M' _
  ctorMem t j fs ht hj hfs := by
    rw [v.cvOf_elim R hplainB hnd M' hps 0 ℓ, v.rX_elim R hplainB hnd M' hps 0 ℓ]
    exact hR.ctorMem t j fs ht hj hfs
  carrier t is := v.rX_elim R hplainB hnd M' hps 0 ℓ t is
  cvEq t j := v.cvOf_elim R hplainB hnd M' hps ℓ 0 t j
  Xty := hX
  params := v.params_side R S hag
    (fun n hn => (assign_elimVals hnd hn).trans (assign_elimVals hnd hn).symm) hpf

/-- **The plain block's uniqueness theorem, carriers and constructor values the models' own**: the
signature is `runTSig` read in the pre-block model at the block's level values `φ₀` (elimination
level `0`), each model's algebra its carriers `rX` and constructor values `cvOf` at `φ₀`. -/
theorem RunView.plain_iso_run {nPd : Nat} (v : RunView env block p₀ env₂)
    (hdp : ConLeche.readBlock nPd block = .ok p₀)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (S : BlockSide v R) (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hnd : (ConLeche.recLps v.p₁).Nodup) {lvals : List Nat} (hlv : lvals.length = v.p₁.lps.length)
    {ps : List V} (hps : ps.length = R.g.nP)
    (hpf : FitsS (evalTele m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) σ₀
      v.p₁.nP ρ₀ (blkMem v.p₁ 0).cvT.type) ps)
    (hW : (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps).sig.WF)
    {M₁ M₂ : Name → List Nat → V} (B₁ : BlockModel v m M₁) (B₂ : BlockModel v m M₂)
    (H₁ : ∀ ℓ, TypingSide R.g ps
        (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps) M₁
        (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals))
        (rX M₁ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps) ∧
      RunRest R.g ps
        (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps) M₁
        (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals)))
    (H₂ : ∀ ℓ, TypingSide R.g ps
        (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps) M₂
        (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals))
        (rX M₂ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps) ∧
      RunRest R.g ps
        (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps) M₂
        (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals)))
    {w : Nat} (hwP : v.p₁.large = false → w = 0)
    (hX₁ : ∀ c, c < R.g.cls.length → ∀ i, FitsS
      ((runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps).IT c) i →
      rX M₁ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps c i ∈ˢ
        (univ w : V))
    (hX₂ : ∀ c, c < R.g.cls.length → ∀ i, FitsS
      ((runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps).IT c) i →
      rX M₂ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps c i ∈ˢ
        (univ w : V)) :
    ∀ c, c < R.g.cls.length → ∀ i,
      FitsS ((runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals))
        R.g ps).IT c) i →
      IsBij (Rel
        (runAlg (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps)
          (rX M₁ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps)
          (cvOf M₁ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps))
        (runAlg (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps)
          (rX M₂ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps)
          (cvOf M₂ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps)) c i)
        (rX M₁ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps c i)
        (rX M₂ (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps c i) := by
  have lay := fun {M' : Name → List Nat → V} (B : BlockModel v m M') => by
    obtain ⟨hF, hC, hRR⟩ := v.inputs hdp M' B.clauses
    obtain ⟨hty, -, -⟩ := v.reads R m hoff hcov M' B.agree hF hC B.ctorOff
      (fun rc h vals hl => (hRR rc h vals hl).1)
    exact v.layout R S hplainB
      (G := (runTSig m.M (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ 0 lvals)) R.g ps).sig)
      rfl (fun _ _ => rfl) M' hty (GenStageRun.recs_lps R)
  exact v.plain_iso_read hdp R S hplainB m hoff hcov hnd _ hps hW hlv B₁ B₂
    (fun ℓ => ⟨(H₁ ℓ).1, v.runSide R S hplainB hnd B₁.agree hps hpf (lay B₁) (H₁ ℓ).2
      fun t ht i hi => IsTy_of_mem_univ (hX₁ t ht i hi)⟩)
    (fun ℓ => ⟨(H₂ ℓ).1, v.runSide R S hplainB hnd B₂.agree hps hpf (lay B₂) (H₂ ℓ).2
      fun t ht i hi => IsTy_of_mem_univ (hX₂ t ht i hi)⟩) hwP hX₁ hX₂

end ConLeche.Unique
