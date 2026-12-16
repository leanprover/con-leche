module

import ConLeche.Model.Inductives.GenRuleWdRun
public import ConLeche.Model.Inductives.GenRuleRowsRun
import ConLeche.Model.Inductives.GenRecPreRun

public section

/-!
# The rule's `Prop` route at the run (task NOTERM, wave B, L5 Gen bulk, phase 3)

`genRun_width` — `GenRuleIn.width` (`GenWidthL`) at a run: a large eliminator, or at `ℓ = 0`,
where the fired parameters agree off the point (`ParamsAgree`), the right-hand side lies in
the recursor's body at the spine.  The fields fit the declared fields at the prefix
(`GenFieldsFit`), hence the clause's fields at the carrier (`GenDecl.fit_iff`), a decoding fit
at the declared indices' tuple (`TgtCls.fit_of_fields`); the right-hand side is the minor
applied to the fields and the `ih` λs at the recursor leaves (`appList_classGenRule`), which
lies in the motive there (`GenSplitHyps.minor`), a truth value (`Good`'s motive row at `ℓ = 0`):
so it is the point, as is the recursor leaf applied at the spine (`leaf_app_mem`), which lies in
the body.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ClassGen ClassRead
  ClassGenScoped GenRecRun BlockShape NestState TargetMajor consBlockRecsT recLps ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

set_option maxHeartbeats 3200000 in
-- the run at one rule unfolded (as `genRuleRowsS_of`), then the minor's typing at the prefix
/-- **`GenRuleIn.width` at a run.** -/
theorem genRun_width
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) (hoff : OffBase envC mC.M) (hg : ClassGenScoped R.g)
    (hnames : GenCtorNames R.g)
    {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length}
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    (hL : GenBlockLink mC R.g R.rd out.length DB) (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (HH : ∀ ψ, GenSplitHyps mC R.g R.rd out.length (genRunTys out) ψ
      (genCls mC.M ψ R.g R.rd DB Dc mc cvc)
      (genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ) (hCdef ψ)))
    (hidxL : ∀ c, c < out.length → ∀ j, j < (R.g.ctors.getD (genClsOf R.rd c) []).length →
      ∀ q ∈ (genCtorAt R.g R.rd c j).recs, ∀ (fvs ws bs idx : List Expr) (res : Expr),
      ConLeche.openPisAtFvars (genCtorAt R.g R.rd c j).nF (genCtorAt R.g R.rd c j).tyD
        R.g.pre.length = some (fvs, res) →
      ConLeche.targetPiDomsWith fvs (genCtorAt R.g R.rd c j).tyN = some ws →
      R.g.ihParts q.2.1 q.2.2 (ws.getD q.1 default)
        (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) = some (bs, idx) →
      idx.length = (genCi R.g R.rd (genRecIdx R.rd q.2.1)).nIdx)
    (hdeclR : ∀ c, c < out.length → ∀ j, j < (R.g.ctors.getD (genClsOf R.rd c) []).length →
      RNF envC (genCtorAt R.g R.rd c j).tyD)
    (hdecl : ∀ ψ c, c < out.length → ∀ j, j < (genCls mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      GenDecl mC ψ R.g R.rd (genCls mC.M ψ R.g R.rd DB Dc mc cvc) c j)
    {hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).Split}
    (φ : Name → Nat) {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules)
    (hfld : GenFieldsFit (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc
      cvc hC hCdef) hS out pp) (consBlockRecsT pp 0 out envC) R.g R.rd φ cv mI rP rl
      ((out.map (·.1.name)).idxOf n)) :
    GenWidthL (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC
        hCdef) hS out pp) (consBlockRecsT pp 0 out envC)
      (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) φ cv mI rP rl
      ((out.map (·.1.name)).idxOf n) := by
  obtain ⟨c, t, gty, hc, ht, hidx, htn, hci, hlps, hmaj, hgty, hty, hok0⟩ := R.new_find hf hn
  obtain ⟨rfl, rfl, rfl, -, rfl⟩ : t.1 = cv ∧ pp.majorIdxAt c = mI ∧ pp.rulePrefixAt c = rP ∧
      recKExpected pp t.2.1 = isK ∧ generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 = rules := by
    injection hci with h1 h2 h3 h4 h5; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  rw [hidx] at hfld ⊢
  obtain ⟨i, ctor, x, gen, hctor, -, hxi, hxcv, -, hrc, -, hrr, -, hgen, -, ⟨RR⟩⟩ :=
    R.rule_at ht hrl
  obtain ⟨hrP, hmI⟩ := R.prefix_eq hg hc
  obtain ⟨-, hnodup, -, hTf, hlpd, hres, S, -, hinf, -⟩ := ConLeche.classConstOk_inv hok0
  have hxe : genCtorAt R.g R.rd c i = x := by
    show (R.g.ctors.getD (R.rd.recCls.getD c 0) []).getD i default = x
    rw [List.getD_eq_getElem?_getD, hxi]; rfl
  have hxi' : (R.g.ctors.getD (genClsOf R.rd c) [])[i]? = some (genCtorAt R.g R.rd c i) := by
    rw [hxe]; exact hxi
  have hj' : i < (R.g.ctors.getD (genClsOf R.rd c) []).length :=
    (List.getElem?_eq_some_iff.mp hxi').1
  have hnm : RecRule.ctor rl = (genCtorAt R.g R.rd c i).cv.name := by rw [hxe, hxcv, hrc]
  have hnd : t.1.levelParams.Nodup := ConLeche.nodup_of_nameNodup hnodup
  have hmem : n ∈ out.map (·.1.name) := List.mem_map.mpr ⟨t, List.mem_of_getElem? ht, htn⟩
  have hag : AgreeOn envC mC.M (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out)
      DB Dc mc cvc hC hCdef) hS out pp) := agreeOn_recConsM (genRun_names_fresh R)
  have htc : genRunTys out c = t.1.type := by
    simp [genRunTys, List.getD_eq_getElem?_getD, ht]
  have hgty' : ConLeche.classGenRecTy R.g (genClsOf R.rd c) = some (genRunTys out c) := by
    rw [htc, hty]; exact hgty
  obtain ⟨s, hs, hsl⟩ := genRun_motive R (c := c) (by simpa [ConLeche.tgtRs] using hc)
  have hpl := genRun_pre_length R hg
  have hmot : genMotPos R.g (genClsOf R.rd c) < R.g.pre.length := by
    show R.g.nP + (ConLeche.ClassRead.motiveSlot ⟨R.rd.slots, []⟩ (genClsOf R.rd c)).getD 0 <
      R.pre.length
    rw [hs, hpl]; exact Nat.add_lt_add_left hsl _
  have hresT : (genRunTys out c).constsResolve envC = true := by rw [htc]; exact hres
  have hinf' : ConLeche.inferTypeCore .verified false envC 0 (genRunTys out c) = .ok S := by
    rw [htc]; exact hinf
  have hTf' : (genRunTys out c).hasFvar = false := by rw [htc]; exact hTf
  obtain ⟨-, hTE, -⟩ := genTypeRows (hS := hS) hag hg hgty' hmot hresT
  have Rr := genRuleRunS_of_run R hnames hc hj' (hidxL c hc i hj')
  have hihdR := genRun_ihdRNF R hg hnames hc i
  have hctor' : (genCi R.g R.rd c).ctors[i]? = some ctor := by
    show (R.g.cls.getD (R.rd.recCls.getD c 0) default).ctors[i]? = some ctor
    rw [← hmaj]; exact hctor
  intro us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp hpin hfit hfitj
  by_cases hℓ : (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef
      (Level.assign t.1.levelParams (lv φ us))).ℓ = 0
  case neg => exact Or.inl hℓ
  refine Or.inr ⟨hℓ, fun hpa => ?_⟩
  generalize hψ : Level.assign t.1.levelParams (lv φ us) = ψ at hℓ ⊢
  have H := HH ψ
  -- the recursor spine at the family's telescope
  have hfit' : FitsS (evalTele (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out)
      DB Dc mc cvc hC hCdef) hS out pp) ψ σ₀ (genNT R.g R.rd c + 1) ρ₀ (genRunTys out c))
      (xs ++ [ctorApp (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc
        cvc hC hCdef) hS out pp) φ rl usj ys]) := by
    have h := hfit
    simp only [teleS] at h
    rw [evalTele_instLevels_assign hus _ ρ₀ hlpd, hmI, hψ] at h
    rw [htc]; exact h
  have hpre : xs.take (pp.rulePrefixAt c) ++ xs.drop (pp.rulePrefixAt c) = xs :=
    List.take_append_drop _ _
  have hpreL : (xs.take (pp.rulePrefixAt c)).length = R.g.pre.length := by
    rw [List.length_take, hxl, hmI, hrP]; omega
  have hfitT : FitsS (((genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef
      ψ).fam (hS ψ)).T c) (xs.take (pp.rulePrefixAt c) ++ xs.drop (pp.rulePrefixAt c) ++
        [ctorApp (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC
          hCdef) hS out pp) φ rl usj ys]) := by
    rw [hpre]
    exact ((hTE ψ).fitsS_iff).mpr hfit'
  -- the prefix fits the shared prefix (at both models)
  obtain ⟨ifs, maj, -, hifl, -, hheq, -⟩ := evalTele_classGenRecTy
    (M := genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS
      out pp) (φ := ψ) hg hgty' hmot σ₀ ρ₀
  have hfo := (FitsS_of_heq (by simp [hifl]; omega) hheq _).mp hfit'
  rw [List.append_assoc, ← hpre, List.append_assoc] at hfo
  have hxs := ((FitsS_openTele_append ρ₀ R.g.pre _ σ₀ 0 hpreL).mp hfo).1
  have hxsC : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) (xs.take (pp.rulePrefixAt c)) := by
    rw [openTele_congr_M_rnf hag ρ₀ _ σ₀ 0 (genRun_pre_rnf R hc)]; exact hxs
  -- the fields fit the declared fields
  have hfF := hfld us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp hpin hfit hfitj hpa
    i hxi' hnm
  rw [hψ] at hfF
  have hfFC : FitsS (evalTele mC.M ψ (setFs σ₀ 0 (xs.take (pp.rulePrefixAt c)))
      (genCtorAt R.g R.rd c i).nF ρ₀ (genCtorAt R.g R.rd c i).tyD) (ys.drop cnP) := by
    rw [evalTele_congr_M_rnf hag _ ρ₀ (hdeclR c hc i hj')]; exact hfF
  -- the class is live at the prefix
  have hl : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Live (xs.take (pp.rulePrefixAt c)) c := by
    obtain ⟨-, hl, -, -⟩ := hS ψ c hc _ _ hfitT
    have hrPG : (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).rP =
        (xs.take (pp.rulePrefixAt c)).length := hpreL.symm
    rw [hrPG, List.take_left' rfl] at hl
    exact hl
  -- the decoding at the declared indices' tuple
  obtain ⟨-, -, hjD, -⟩ := genRun_ctor_cls R mC hL hM hO ψ hc hctor'
  have hjC : i < (genCls mC.M ψ R.g R.rd DB Dc mc cvc).nCt c := hjD
  have D := hdecl ψ c hc i hjC
  have hclsF := (D.fit_iff _ hpreL hl _).mp hfFC
  obtain ⟨hfitC, htupIs⟩ := TgtCls.fit_of_fields (hC ψ) hc hl hjC hclsF
  -- the `ih` λs at the recursor leaves lie in their binders
  obtain ⟨hW, hI⟩ : WhnfClaim envC mC.M ψ ∧ InferClaim envC mC.M ψ :=
    ⟨(checkSound mC hoff ψ).2.1, (checkSound mC hoff ψ).2.2.2.1⟩
  have hWT : WellDenotedTy mC.M ψ σ₀ ρ₀ (genRunTys out c) := H.wd c hc
  let G := genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ
  let pre := xs.take (pp.rulePrefixAt c)
  let fs := ys.drop cnP
  let hv := (G.ihd pre c i fs).map fun q =>
    lamTele q.tele fun bs => appList ((G.fam (hS ψ)).leaf q.t) (pre ++ q.is bs ++ [q.x bs])
  have hhs : ∀ (l : Nat) (q : GenIh V) (h : V), (G.ihd pre c i fs)[l]? = some q → hv[l]? = some h →
      h ∈ˢ piTele q.tele fun bs => G.F pre q.t (G.C.tupOf q.t (q.is bs)) (q.x bs) := by
    intro l q h hq hh
    simp only [hv, List.getElem?_map, hq, Option.map_some, Option.some.injEq] at hh
    subst hh
    have hqm : q ∈ G.ihd pre c i fs := List.mem_of_getElem? hq
    obtain ⟨ht', hfitq⟩ := genFam_callFit H mC.wf hW hI hgty' hmot hinf' hTf' hWT Rr hxsC hfFC q hqm
    have hBF : ∀ bs, FitsS q.tele bs →
        appList ((G.fam (hS ψ)).leaf q.t) (pre ++ q.is bs ++ [q.x bs]) ∈ˢ
            G.F pre q.t (G.C.tupOf q.t (q.is bs)) (q.x bs) ∧
          G.F pre q.t (G.C.tupOf q.t (q.is bs)) (q.x bs) ∈ˢ (univ G.ℓ : V) := by
      intro bs hbs
      have hF := hfitq bs hbs
      obtain ⟨hmem, hBu⟩ := RecFam.leaf_app_mem (G.fam (hS ψ)) ht' (ps := pre ++ q.is bs) hF
      obtain ⟨-, hl', hids', -⟩ := hS ψ q.t ht' _ _ hF
      have hrPG : G.rP = pre.length := hpreL.symm
      rw [hrPG, List.take_left' rfl] at hl'
      rw [hrPG, List.take_left' rfl, List.drop_left' rfl] at hids'
      have hB : (G.fam (hS ψ)).B q.t (pre ++ q.is bs ++ [q.x bs]) =
          G.F pre q.t (G.C.tupOf q.t (q.is bs)) (q.x bs) := by
        show GenFam.B G q.t _ = GenFam.F G _ _ _ _
        simp only [GenFam.B, GenFam.F, List.dropLast_concat, List.getLastD_concat]
        rw [hrPG, List.take_left, List.drop_left, TgtCls.projList_tupOf G.ok ht' hl' hids']
      rw [hB] at hmem hBu
      exact ⟨hmem, hBu⟩
    exact lamTele_mem q.tele (fun bs hbs => (hBF bs hbs).1)
      fun bs hbs => ConLeche.SetTheory.IsTy_of_mem_univ (hBF bs hbs).2
  have hmin := H.minor pre hxsC c hc i hjC _ fs htupIs hfitC hv (List.length_map _) hhs
  -- the motive there is a truth value
  have hgood := genFam_good H hxsC
  have hFu := hgood.1 c hc _ htupIs _ (TgtCls.inj_mem (hC ψ) hc htupIs hfitC)
  have h0 : Level.eval ψ R.g.elim = 0 := hℓ
  have hF0 := hFu
  change _ ∈ˢ (univ (Level.eval ψ R.g.elim) : V) at hF0
  rw [h0, ConLeche.SetTheory.univ_zero] at hF0
  -- the right-hand side is the minor applied
  have hrhs : appList (evalS (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB
      Dc mc cvc hC hCdef) hS out pp) φ ((RecRule.rhs rl).instantiateLevelParams t.1.levelParams us))
      (pre ++ fs) = appList (G.mn pre c i) (fs ++ hv) := by
    have h1 : evalS (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc
        hC hCdef) hS out pp) φ ((RecRule.rhs rl).instantiateLevelParams t.1.levelParams us) =
        eval (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC
          hCdef) hS out pp) ψ σ₀ ρ₀ gen := by
      show eval _ φ σ₀ ρ₀ ((RecRule.rhs rl).instantiateLevelParams t.1.levelParams us) = _
      rw [hrr, ← hψ]
      exact eval_instLevels_assign hus RR.hlp ρ₀
    have hxm : genCtorAt R.g R.rd c i ∈ R.g.ctors.getD (genClsOf R.rd c) [] :=
      List.mem_of_getElem? hxi'
    have hgen' : ConLeche.classGenRule R.g (ConLeche.classRecOf R.rd.recCls R.cvGs)
        (t.1.levelParams.map .param) (genClsOf R.rd c) (genCtorAt R.g R.rd c i) = some gen := by
      rw [hxe]; exact hgen
    have hN : ∀ t' r, ConLeche.classRecOf R.rd.recCls R.cvGs t' = some r →
        genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS
          out pp r ((t.1.levelParams.map Level.param).map (Level.eval ψ)) =
          (G.fam (hS ψ)).leaf (genRecIdx R.rd t') := by
      intro t' r hr
      obtain ⟨hrm, hri⟩ := classRecOf_idx R hr
      show genRecM mC.M (out.map (·.1.name)) (recLps pp) (fun n => (out.map (·.1.name)).idxOf n)
        (fun ψ => (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).fam
          (hS ψ)) r _ = _
      rw [genRecM_leaf hrm, hri, ← hlps, List.map_map]
      have hv' : (t.1.levelParams.map (Level.eval ψ ∘ Level.param)) = lv φ us := by
        show t.1.levelParams.map (fun p => ψ p) = _
        rw [← hψ]
        exact map_assign_self hnd (by simpa [lv] using hus)
      rw [hv', hψ]
    rw [h1, appList_classGenRule hg hxm hgen' _ hN hxs hfF,
      genIhdS_congr hag hihdR ψ pre fs]
    rfl
  -- both the right-hand side and the recursor leaf at the spine are the point
  have hpt : appList (evalS (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB
      Dc mc cvc hC hCdef) hS out pp) φ ((RecRule.rhs rl).instantiateLevelParams t.1.levelParams us))
      (pre ++ fs) = pt := by
    rw [hrhs]; exact ConLeche.SetTheory.eq_pt_of_mem_univZero hF0 hmin
  obtain ⟨hlm, hBu⟩ := RecFam.leaf_app_mem (G.fam (hS ψ)) hc hfitT
  have hB0 : (G.fam (hS ψ)).B c (xs.take (pp.rulePrefixAt c) ++ xs.drop (pp.rulePrefixAt c) ++
      [ctorApp (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC
        hCdef) hS out pp) φ rl usj ys]) ∈ˢ (ConLeche.SetTheory.univZero : V) := by
    have hBu' := hBu
    change _ ∈ˢ (univ (Level.eval ψ R.g.elim) : V) at hBu'
    rw [h0, ConLeche.SetTheory.univ_zero] at hBu'
    exact hBu'
  have hlpt := ConLeche.SetTheory.eq_pt_of_mem_univZero hB0 hlm
  show appList _ (pre ++ fs) ∈ˢ G.B c _
  rw [hpt, ← hlpt]
  exact hlm

end ConLeche.Model
