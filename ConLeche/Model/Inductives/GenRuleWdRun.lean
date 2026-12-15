module

public import ConLeche.Model.Inductives.GenRuleCallRun
public import ConLeche.Model.Inductives.GenOutFit1
import ConLeche.Model.Inductives.GenFitRun
import ConLeche.Model.Inductives.GenIndRun
import ConLeche.Verify.Inductives.TargetAuxFire
import ConLeche.Model.Inductives.BlockRead
import ConLeche.Model.RecRulesCons
import ConLeche.Model.Inductives.GenRuleDec
import ConLeche.Model.Inductives.GenClsRhs
public import ConLeche.Model.Capstone

public section

/-!
# The stored rule's grading at the recursors' model, from the run (task NOTERM, L5 Gen bulk)

The `wd` row of `GenRuleIn` (`GenRecStageRun.lean`): every new rule's right-hand side,
instantiated at the recursor's levels, is graded in the recursors' model.  `WD_classGenRule`
(`GenClsRhs.lean`) at the recursors' model and the recursor's level assignment, with

* the prefix's grading from the stored type's (`wdOpen_of_WDTy_closeTelescope`, `wdOpen_append`),
* the `ih` binders' grading at the constructors' model (`genIhTy_graded`, the claims of
  `checkSound`), carried to the recursors' model (`WD_congr_M_rnf`: the binders name no
  recursor),
* the callees' leaves applied along every `ih` call (`genFam_callFit`: the call typing at a
  field fit, the class live, the family's converse of the split; `RecFam.leaf_mem`).

The kit: `RNF.abstract1`, `RNF.closeTelescope` (the forward directions),
`WD_congr_M_rnf` (`evalTele_congr_M_rnf` is GenRuleWire's).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ClassGen ClassRead
  ClassCtor TargetMajor BlockShape NestState GenRecRun ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 2. The calls at a field fit -/

section Call

variable {env : Env} {m : EnvModel V env} {g : ClassGen} {rd : ClassRead} {K : Nat}
  {tys : Nat → Expr} {ψ : Name → Nat} {C : TgtCls V} {hC : C.Ok m.M K}

/-- **Every `ih` call at a field fit fits its callee's telescope** (`genFam_callBack` at a fit of
the declared fields instead of a decoding: the call typing `genCallTy_fit`). -/
theorem genFam_callFit (H : GenSplitHyps m g rd K tys ψ C (genFamOf m.M g rd K tys ψ C hC))
    (hwf : ConLeche.EnvWF env) (hW : WhnfClaim env m.M ψ) (hI : InferClaim env m.M ψ)
    {c0 : Nat} {T : Expr} (hT : ConLeche.classGenRecTy g c0 = some T)
    (hmot0 : g.nP + (ConLeche.ClassRead.motiveSlot ⟨g.slots, []⟩ c0).getD 0 < g.pre.length)
    (hcheck : CheckedType env [] T)
    (hWT : WellDenotedTy m.M ψ σ₀ ρ₀ T) {c j : Nat} (Rr : GenRuleRun g rd K c j)
    {xs : List V} (hxs : FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs) {fs : List V}
    (hfs : FitsS (evalTele m.M ψ (setFs σ₀ 0 xs) (genCtorAt g rd c j).nF ρ₀
      (genCtorAt g rd c j).tyD) fs) :
    ∀ q ∈ genIhd m.M ψ g rd xs c j fs, q.t < K ∧ ∀ bs, FitsS q.tele bs →
      FitsS ((genFamOf m.M g rd K tys ψ C hC).T q.t) (xs ++ q.is bs ++ [q.x bs]) := by
  intro q hq
  have ⟨ht, hcall⟩ := genCallTy_fit hwf hW hI H.hg hT hmot0 hcheck H.motTy hWT Rr xs hxs fs hfs q hq
  refine ⟨ht, fun bs hbs => ?_⟩
  have ⟨hl, hids, hmaj⟩ := genFam_callLive H.toGenTyping hxs ht (hcall bs hbs)
  exact genFam_back H ht hxs hl hids hmaj

end Call

/-! ## 3. The rule's grading at the run -/

section Run

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

-- the run at one rule unfolded, then `WD_classGenRule`'s five premises
theorem genRule_run
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) (hoff : OffBase envC mC.M) (hg : ClassGenScoped R.g)
    (hnames : GenCtorNames R.g)
    {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length}
    (B : GenBlockRecords R mC DB Dc mc cvc)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hdecl : ∀ ψ c, c < out.length → ∀ j, j < (genCls mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      GenDecl mC ψ R.g R.rd (genCls mC.M ψ R.g R.rd DB Dc mc cvc) c j)
    (HH : ∀ ψ, GenSplitHyps mC R.g R.rd out.length (genRunTys out) ψ
      (genCls mC.M ψ R.g R.rd DB Dc mc cvc)
      (genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ)))
    {hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).Split}
    (φ : Name → Nat) {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules)
    (hlev : RecRuleLevels (consBlockRecsT pp 0 out envC) rl)
    (hsp : GenSpine (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc
      cvc hC) hS out pp) (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC)
      φ cv mI rP ((out.map (·.1.name)).idxOf n))
    (hlv : GenLv (consBlockRecsT pp 0 out envC)
      (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) φ cv rP rl
      ((out.map (·.1.name)).idxOf n))
    (hpc : GenParsCond mC (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out)
      DB Dc mc cvc hC) hS out pp) (genGm mC.M R.g R.rd out.length (genRunTys out)
      DB Dc mc cvc hC) φ cv mI rP rl ((out.map (·.1.name)).idxOf n)) :
    RecRuleFit (consBlockRecsT pp 0 out envC) (genRecMS mC.M (genGm mC.M R.g R.rd out.length
      (genRunTys out) DB Dc mc cvc hC) hS out pp) φ cv mI rP rl ∧
    (∀ us : List Level, us.length = cv.levelParams.length →
      WellDenoted (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC)
        hS out pp) φ σ₀ ρ₀ ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us) ∧
      ∀ lvls pins, RecRule.fire rl = .nested lvls pins → ∀ i, i < pins.length →
        ∀ zs : List V, zs.length = rP →
        FitsS (teleS (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out)
          DB Dc mc cvc hC) hS out pp) φ rP (cv.type.instantiateLevelParams cv.levelParams us)) zs →
        WellDenoted (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out)
          DB Dc mc cvc hC) hS out pp) φ σ₀ (pushList zs ρ₀)
          ((pins.getD i default).instantiateLevelParams cv.levelParams us)) ∧
    GenIotaLaw (consBlockRecsT pp 0 out envC) (genRecMS mC.M (genGm mC.M R.g R.rd out.length
      (genRunTys out) DB Dc mc cvc hC) hS out pp) φ n cv mI rP rl := by
  have ⟨c, t, gty, hc, ht, hidx, htn, hci, hlps, hmaj, hgty, hty, hok0⟩ := R.new_find hf hn
  obtain ⟨rfl, rfl, rfl, -, rfl⟩ : t.1 = cv ∧ pp.majorIdxAt c = mI ∧ pp.rulePrefixAt c = rP ∧
      recKExpected pp t.2.1 = isK ∧ generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 = rules := by
    injection hci with h1 h2 h3 h4 h5; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  have ⟨i, ctor, x, gen, hctor, _, hxi, hxcv, _, hrc, hrn, hrr, hfire, hgen, _, ⟨RR⟩⟩ :=
    R.rule_at ht hrl
  rw [hmaj] at hctor
  obtain ⟨hrP, hmI⟩ := R.prefix_eq hg hc
  have ⟨_, hnodup, _, hTf, hlpd, hres, S, _, hinf, _⟩ := ConLeche.classConstOk_inv hok0
  have hnd : t.1.levelParams.Nodup := ConLeche.nodup_of_nameNodup hnodup
  have hxe : genCtorAt R.g R.rd c i = x := by
    show (R.g.ctors.getD (R.rd.recCls.getD c 0) []).getD i default = x
    rw [List.getD_eq_getElem?_getD, hxi]; rfl
  have hj : i < (R.g.ctors.getD (genClsOf R.rd c) []).length :=
    (List.getElem?_eq_some_iff.mp hxi).1
  have Rr := genRuleRunS_of_run R hnames hc hj
  obtain ⟨s, hslot⟩ := Rr.slot
  have hag : AgreeOn envC mC.M (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out)
      DB Dc mc cvc hC) hS out pp) := agreeOn_recConsM (genRun_names_fresh R)
  have htc : genRunTys out c = t.1.type := by
    simp [genRunTys, List.getD_eq_getElem?_getD, ht]
  have hgty' : ConLeche.classGenRecTy R.g (genClsOf R.rd c) = some (genRunTys out c) := by
    rw [htc, hty]; exact hgty
  obtain ⟨s', hs', hsl'⟩ := genRun_motive R (c := c) (by simpa [ConLeche.tgtRs] using hc)
  have hmot0 : R.g.nP + (ConLeche.ClassRead.motiveSlot ⟨R.g.slots, []⟩ (genClsOf R.rd c)).getD 0
      < R.g.pre.length := by
    have hpl := genRun_pre_length R hg
    show R.g.nP + (ConLeche.ClassRead.motiveSlot ⟨R.rd.slots, []⟩ (genClsOf R.rd c)).getD 0
      < R.pre.length
    rw [hs', hpl]; exact Nat.add_lt_add_left hsl' _
  have hcheck : CheckedType envC [] (genRunTys out c) := by
    rw [htc]; exact CheckedType.stored hok0
  have hres' : (genRunTys out c).constsResolve envC = true := by rw [htc]; exact hres
  have hgen' : ConLeche.classGenRule R.g (ConLeche.classRecOf R.rd.recCls R.cvGs)
      (t.1.levelParams.map .param) (genClsOf R.rd c) (genCtorAt R.g R.rd c i) = some gen := by
    rw [hxe]; exact hgen
  have hpreR := genRun_pre_rnf R hc
  have hihdR : GenIhdRNF envC R.g R.rd c i := by
    have ⟨_, hs⟩ := genSlotOf_spec hslot
    have ⟨fvs, res, hop⟩ := Rr.open_
    have ⟨T, ws, ihs, hT, _, hws, _, hih, _, _, hty, _⟩ :=
      genMinor_syn hg hs Rr.mem rfl Rr.find hgen' hop
    have ht := hpreR T (List.mem_of_getElem? hT)
    rw [hty] at ht
    intro q hq
    have ⟨l, hl⟩ := List.getElem?_of_mem hq
    have ⟨bs, idx, hip, _, hi⟩ := hih l q hl
    have hr := ((RNF.closeTelescope _ _ _).mp ht).1 _
      (List.mem_append_right _ (List.mem_of_getElem? hi))
    simp only [genRecField, genW, genFvs, hop, hws, hip, Option.map_some, Option.getD_some]
    exact hr
  have hpr := genRun_parsRead R mC hC (hS := hS) hg B.link hO φ hn hf hrl
  rw [hidx] at hsp hlv hpc hpr
  have hclass := hmaj
  have ⟨ifs, maj, hmaj, _, hTeq, _⟩ := ConLeche.classGenRecTy_spec hg hgty'
  have hok := closeOk_classGenRecTy hg hmaj hmot0
  unfold RecRuleFit GenIotaLaw
  rw [and_assoc]
  refine ⟨hlev, ?_⟩
  rw [← forall_and, ← forall_and]
  intro us
  rw [← forall_and, ← forall_and]
  intro hus
  let ψ := Level.assign t.1.levelParams (lv φ us)
  let C := genCls mC.M ψ R.g R.rd DB Dc mc cvc
  have ⟨hD, hm, hi, hname, hnF, iT', hf'⟩ := genRun_ctor_cls R mC B.link B.memCtors hO ψ hc hctor
  have hd := hdecl ψ c hc i hi
  have hRd := (HH ψ).read c hc
  have ⟨ci, hci, hlen, hparams⟩ := genMinor_ctorFit mC hoff ψ hg hgty' hmot0 hcheck
    ((HH ψ).wd c hc) hslot Rr.mem rfl Rr.find hgen'
  rw [hxe, hxcv, hf'] at hci
  obtain rfl := Option.some.inj hci
  simp only [ConstantInfo.toConstantVal] at hparams hlen
  have hp := evalTele_closeTelescope_prefix (M := mC.M) (φ := ψ) ρ₀ (σ := σ₀)
    (bs := R.g.pre) (cs := ifs.map R.g.binder ++ [maj]) (by rw [← List.append_assoc]; exact hok)
  have hprefix : ∀ zs, FitsS (teleS (genRecMS mC.M (genGm mC.M R.g R.rd out.length
      (genRunTys out) DB Dc mc cvc hC) hS out pp) φ (pp.rulePrefixAt c)
        (t.1.type.instantiateLevelParams t.1.levelParams us)) zs →
      FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) zs := by
    intro zs hz
    unfold teleS at hz
    rw [evalTele_instLevels_assign hus _ ρ₀ hlpd, ← evalTele_congr_M hag _ ρ₀ hres, ← htc,
      hrP, hTeq, List.append_assoc, hp] at hz
    exact hz
  refine ⟨?_, ?_⟩
  · intro _ cvj p f iT hfj usj husj hsub _ xs ps hxl hfit hread
    have he := (envExtS_genRec R mC.wf).find _ _ hf'
    rw [← hrc] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj (hfj.symm.trans he))
    have ⟨_, _, _, _, hf₂, _, _, hs, _⟩ := (B.own ψ c hc).ctorConcl _ hm i hi
    rw [hname] at hf₂
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj (hf'.symm.trans hf₂))
    have hpx := hpr us hus _ xs ps rfl hxl hfit hread
    have hxp : xs.length = R.g.pre.length := hxl.trans hrP
    have hps := hpx.symm.trans (hRd.ps_eq xs hxp)
    have hxs := hprefix xs hfit
    have hF := (hparams xs hxs).2 (by
      rw [show (R.g.cls.getD (genClsOf R.rd c) default).ds.length = _ from hRd.hlen]
      exact (stripPis_add_isSome _ _ (by rw [hs]; rfl)).1)
    have hwf := mC.wf.consts _ (ConLeche.Env.find?_mem hf')
    have hdef : ctor.1.type.allLevelParamsDefined ctor.1.levelParams = true := hwf.2.1
    have htv : (ctor.1.type.instantiateLevelParams ctor.1.levelParams usj).constsResolve envC = true :=
      constsResolve_storedType mC.wf hf' usj
    have heq := (hlv us hus _ _ _ _ hfj usj husj hsub).trans hd.lvls.symm
    have hcf : ctor.1.type.hasFvar = false := hwf.1
    rw [evalTele_instLevels_assign hlen _ ρ₀ hdef, evalTele_fvar_irrel _ σ₀ _ _ hcf] at hF
    refine ⟨fun _ _ _ => ?_, ?_⟩
    · rw [hps, List.length_map, teleS, ← evalTele_congr_M hag _ ρ₀ htv,
        evalTele_instLevels_assign husj _ ρ₀ hdef]
      unfold lv at heq
      rw [heq]
      exact hF
    intro fs is hfl hil hfitj hpin
    have hfC := hf'
    rw [← hname] at hfC
    have hpl := hread.1
    have hyl : (ps ++ fs).length = (C.D c).nP + (C.D c).nF (C.m c) i := by
      rw [List.length_append, hpl, hfl, hrn, hnF]
    simp only [teleS] at hfitj
    rw [← evalTele_congr_M hag _ ρ₀ htv] at hfitj
    have ⟨hpars, hfs, hin, args, hb, ha, heval⟩ := ctorSpine_class mC hD hm hi hfC
      (B.own ψ c hc).ctorConcl (lfpOwn_lps_nodup hD (B.own ψ c hc) hm) husj
      (hlv us hus _ _ _ _ hfj usj husj hsub) hyl hfitj
    simp only [List.take_left' hpl, List.drop_left' hpl] at hpars hfs hin heval
    have hpin' := ((iotaIndexPinS_iff hag htv _ _ _ _ _ _).1).mpr hpin
    have hnI : (C.D c).nIdx (C.m c) = pp.majorIdxAt c - pp.rulePrefixAt c := by
      rw [hmI, hrP, Nat.add_sub_cancel_left]
      exact hRd.hidx.symm
    have he := pinned_indices hpin' hb (by rw [ha, hnI])
      (by rw [List.length_append, hxl, hil]; omega) heval
    rw [List.drop_left' hxl] at he
    have hiFit := ((hC ψ).cl c hc).resIdxFit _ _ hpars _ ((hC ψ).lt_N hc) i hi _ hfs
    have hpars' : C.ps c xs = ps := hpx
    refine ((hsp.2 us hus).2 _).mpr (genFam_back (HH ψ) hc hxs
      ⟨trivial, by rw [hpars']; exact hpars⟩ ?_ ?_)
    · unfold TgtCls.ids
      rw [hpars', ← he]
      exact hiFit
    · rw [ctorApp, hrc, ← hag _ (by rw [hf']; rfl), ← hname, hpars', ← he]
      exact hin
  rw [and_right_comm]
  refine ⟨?_, ?pins⟩
  case pins =>
    intro lvls pins hfn j hj zs hzl hfit
    cases hmb : t.2.1.member with
    | some _ => rw [hfire, hmb] at hfn; exact nomatch hfn
    | none =>
      rw [hfire, hmb, ConLeche.auxRuleFire] at hfn
      injection hfn with _ hpins
      subst hpins
      have hj' : j < t.2.1.ds.length := by simpa using hj
      have hdm : t.2.1.ds[j] ∈ t.2.1.ds := List.getElem_mem hj'
      have ⟨_, _, hpins, _⟩ := R.nestedRead ht hmb
      have hlp := (hpins _ (List.mem_map_of_mem hdm)).2.1
      have hd' : t.2.1.ds[j] ∈ (genCi R.g R.rd c).ds := by
        rw [genCi, genClsOf, ← hclass]
        exact hdm
      have hsc := (hg.ds (genClsOf R.rd c) _ hd').mono (show R.g.nP ≤ pp.rulePrefixAt c by
        rw [hrP]
        show R.g.nP ≤ R.pre.length
        rw [genRun_pre_length R hg]
        exact Nat.le_add_right _ _)
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj',
        Option.map_some, Option.getD_some, WD_instLevels_assign hus hlp, pushList_eq_instEList,
        WD_abstractPrefix _ 0 σ₀ ρ₀ zs hzl hsc.2 hsc.1.fvarsBelow]
      exact (WD_congr_M_rnf hag ρ₀ (genRun_ds_rnf R hc _ hd')).mp
        ((hparams zs (hprefix zs hfit)).1 _ hd')
  let G := genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ
  have hψ : Level.assign t.1.levelParams (us.map (Level.eval φ)) = ψ := rfl
  rw [hrr, WD_instLevels_assign hus RR.hlp ρ₀]
  ·
    obtain ⟨hW, hI⟩ : WhnfClaim envC mC.M ψ ∧ InferClaim envC mC.M ψ :=
      ⟨(checkSound mC hoff ψ).2.1, (checkSound mC hoff ψ).2.2.2.1⟩
    have H := HH ψ
    have hWT : WellDenotedTy mC.M ψ σ₀ ρ₀ (genRunTys out c) := H.wd c hc
    -- the stored type at the recursors' model
    have hWT' : WellDenotedTy (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB
        Dc mc cvc hC) hS out pp) ψ σ₀ ρ₀ (genRunTys out c) :=
      ⟨(WD_congr_M hag ρ₀ hres').mp hWT.1, by rw [← eval_congr_M hag ρ₀ hres']; exact hWT.2⟩
    rw [hTeq] at hWT'
    have hWO := wdOpen_of_WDTy_closeTelescope ρ₀ _ _ σ₀ 0 hok hWT'
    rw [List.append_assoc, wdOpen_append] at hWO
    -- the fits at the two models
    have hpreEq : ∀ σ, openTele mC.M ψ ρ₀ σ 0 R.g.pre = openTele (genRecMS mC.M
        (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS out pp) ψ ρ₀ σ 0
        R.g.pre := fun σ => openTele_congr_M_rnf hag ρ₀ _ σ 0 hpreR
    have ⟨hD, _, hi', hname, hnF, _⟩ := genRun_ctor_cls R mC B.link B.memCtors hO ψ hc hctor
    have htyDEq : ∀ σ, evalTele mC.M ψ σ (genCtorAt R.g R.rd c i).nF ρ₀
        (genCtorAt R.g R.rd c i).tyD = evalTele (genRecMS mC.M (genGm mC.M R.g R.rd out.length
          (genRunTys out) DB Dc mc cvc hC) hS out pp) ψ σ (genCtorAt R.g R.rd c i).nF ρ₀
        (genCtorAt R.g R.rd c i).tyD := fun σ =>
      evalTele_congr_M_rnf hag _ ρ₀ (hdecl ψ c hc i hi').resolve
    refine And.imp_right ?_ (WD_classGenRule hg hslot rfl Rr.mem rfl Rr.find hgen'
      (fun q hq => (Rr.callee q hq).1) (G.leaf (hS ψ)) ?_ hWO ?_ ?_)
    · intro applied rhs cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub TVj hsp' hpin hfit hfitj hpa
      have ⟨hl, his, hi, hx⟩ := genMajor_of_split hS hc hsp hus hfit
      have ⟨hci, hd, hpin'⟩ := ctorSpine_fired mC hag (envExtS_genRec R mC.wf) (hC ψ) hc hD
        (B.own ψ c hc) hi' (hrc.trans hname.symm) (hrn.trans hnF) hfj husj
        (hlv us hus cvj cnP cnF iT hfj usj husj hsub) hxl hyl hl his hx hfitj
        (fun hp => hpc us hus cnP usj xs ys hp hxl hpa.1 hpa.2) hpin
      have hfitT := ((hsp.2 us hus).2 _).mp hfit
      let pre := xs.take (pp.rulePrefixAt c)
      have hpl : pre.length = R.g.pre.length := by
        unfold pre
        rw [List.length_take, hxl, hmI, hrP]; omega
      have he : pre ++ xs.drop (pp.rulePrefixAt c) = xs := List.take_append_drop _ _
      rw [← he] at hfitT
      have hxs := genFam_prefixFit H hc hpl (List.append_assoc _ _ _ ▸ hfitT)
      have hfs := ((hdecl ψ c hc i hi').fit_iff pre hpl hl _).mpr hd.2.1
      have ⟨hok', hval⟩ := applied pre (ys.drop cnP) (hpreEq σ₀ ▸ hxs) (htyDEq _ ▸ hfs)
      rw [genIhdS_congr hag hihdR, ← genMinorSlot_of rfl rfl hslot] at hval
      have calls := genFam_callFit H mC.wf hW hI hgty' hmot0 hcheck hWT Rr hxs hfs
      have hn : n ∈ out.map (·.1.name) := List.mem_map.mpr ⟨t, List.mem_of_getElem? ht, htn⟩
      have heval : evalS (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB
          Dc mc cvc hC) hS out pp) φ rhs =
          eval (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC)
            hS out pp) ψ σ₀ ρ₀ gen := eval_instLevels_assign hus RR.hlp ρ₀
      rw [heval]
      refine ⟨hpin', ?_, hok'⟩
      have hleaf : genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC)
          hS out pp n (lv φ us) = G.leaf (hS ψ) c := by
        rw [genRecMS, recConsM_of_mem hn, hidx]
        refine congrArg (fun a => (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc
          hC a).leaf (hS a) c) ?_
        rw [← hlps]
      rw [hleaf, hval]
      conv => lhs; arg 2; lhs; rw [← he]
      exact GenFam.leaf_iota (hS ψ) hc hpl hfitT hi hd hci calls
    · -- the callees are the family's leaves
      intro t' r hr
      obtain ⟨hrm, hri⟩ := classRecOf_idx R hr
      rw [genRecMS, recConsM_of_mem hrm, hri]
      have hv : (t.1.levelParams.map (Level.eval ψ ∘ Level.param)) = us.map (Level.eval φ) := by
        show t.1.levelParams.map (fun p => ψ p) = _
        rw [← hψ]
        exact map_assign_self hnd (by simpa using hus)
      refine congrArg (fun a => (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC a).leaf
        (hS a) (genRecIdx R.rd t')) ?_
      rw [← hlps, List.map_map, hv, hψ]
    · -- the `ih` binders, graded at the constructors' model and carried over
      intro xs fs hxs hfs l q fvs ws bs idx res hq hop hws hip
      rw [← hpreEq] at hxs
      rw [← htyDEq] at hfs
      have ⟨h, _⟩ := genIhTy_graded mC.wf hW hI hg hgty' hmot0 hcheck hWT hslot Rr.mem rfl Rr.find
        hgen' xs fs hxs hfs l q fvs ws bs idx res hq hop hws hip
      have hrnf := hihdR q (List.mem_of_getElem? hq)
      simp only [genRecField, genW, genFvs, hop, hws, hip, Option.map_some, Option.getD_some] at hrnf
      exact ⟨(WD_congr_M_rnf hag ρ₀ hrnf).mp h.1, by rw [← eval_congr_M_rnf hag ρ₀ hrnf]; exact h.2⟩
    · -- every call: the callee's leaf applied, spine-ok, in the callee's motive
      intro xs fs hxs hfs q hq bs hbs
      rw [← hpreEq] at hxs
      rw [← htyDEq] at hfs
      rw [genIhdS_congr hag hihdR ψ xs fs] at hq
      have ⟨ht', hfit⟩ := genFam_callFit H mC.wf hW hI hgty' hmot0 hcheck hWT Rr hxs hfs q hq
      have hF := hfit bs hbs
      have hxl : xs.length = R.g.pre.length := FitsS.length_eq (T := openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) hxs
      have hleaf := GenFam.leaf_mem (hS ψ) ht'
      have hmem := appList_mem _ hleaf hF
      have hrP : (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).rP =
          xs.length := hxl.symm
      rw [GenFam.B, List.dropLast_concat, List.getLastD_concat, hrP, List.take_left,
        List.drop_left] at hmem
      refine ⟨?_, hmem⟩
      obtain ⟨ifs', maj', -, hifl', hst, -, -⟩ := evalTele_classGenRecTy (M := mC.M) (φ := ψ) hg
        (H.htys q.t ht') (H.motPos q.t ht') σ₀ ρ₀
      have hTT := teleTy_of_WD (M := mC.M) (φ := ψ) (σ := σ₀) _ hst (H.wd q.t ht').1
      exact spineOk_of_mem _ hleaf hTT hF

end Run

end ConLeche.Model
