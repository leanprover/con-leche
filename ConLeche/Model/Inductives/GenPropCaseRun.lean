module

import ConLeche.Model.Inductives.GenRuleWire
public import ConLeche.Model.Inductives.GenRuleRowsRun
public import ConLeche.Model.Inductives.GenLic
import ConLeche.Model.Inductives.GenDeclRun
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Model.Inductives.BlockRead
import ConLeche.Semantics.EvalLift

public section

/-!
# The `Prop` class under a large eliminator at the run (task NOTERM, L5 Gen bulk, phase 3)

`genRun_propCase` — `GenRuleIn.propCase` (`GenPropCase`) at a run: at class width `0` under
`ℓ ≠ 0`,

* the class has at most one constructor: the block is large (`ℓ ≠ 0`), so the elimination
  guard's counting (`blockLargeElim_counting`) bounds the block's constructors, and an outside
  class of width `0` would set the container bit (`genLic_run`'s argument);
* the fired constructor's result indices at its own parameters are the recursor's indices: at
  width `0` the constructor application is the point (the clause's `ctor` law and `mkZero`), so
  the ι rule's index pin holds; its spine is the stored constructor type's conclusion arguments
  (`LfpOwn.ctorConcl`, the lengths agreeing), which read as the clause's `resIdx`
  (`LfpResIdx`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ClassGen ClassRead
  ClassGenScoped GenRecRun BlockShape NestState TargetMajor consBlockRecsT recLps ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- Two application spines over a constant head and one other head, of one length, have equal
arguments. -/
theorem mkAppN_const_args {H : Expr} {n : Name} {us : List Level} {as bs : List Expr}
    (h : Expr.mkAppN H as = Expr.mkAppN (.const n us) bs) (hl : as.length = bs.length) :
    as = bs := by
  have h1 := congrArg Expr.getAppArgs h
  rw [ConLeche.Expr.getAppArgs_mkAppN, ConLeche.Expr.getAppArgs_mkAppN] at h1
  have h0 : (Expr.const n us).getAppArgs = [] := rfl
  rw [h0, List.nil_append] at h1
  have hlen := congrArg List.length h1
  rw [List.length_append] at hlen
  have hH : H.getAppArgs = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hH, List.nil_append] at h1
  exact h1

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

set_option maxHeartbeats 3200000 in
-- the run at one rule unfolded, the class's constructor read at its clause, then the index pin
/-- **`GenRuleIn.propCase` at a run.** -/
theorem genRun_propCase
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) (hg : ClassGenScoped R.g) (hnames : GenCtorNames R.g)
    {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length}
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    {hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).Split}
    (hL : GenBlockLink mC R.g R.rd out.length DB) (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hlic : GenLicIn R mC DB Dc mc cvc)
    (hres : ∀ D ∈ mC.lfpBlocks, LfpResIdx envC mC.M D)
    (hown : ∀ ψ c, c < out.length → LfpOwn envC ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (φ : Name → Nat) {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules)
    (hcf : GenCtorFit (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc
        cvc hC hCdef) hS out pp) (consBlockRecsT pp 0 out envC) R.g R.rd
      (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) φ cv mI rP rl
      ((out.map (·.1.name)).idxOf n))
    (hlv : GenLv (consBlockRecsT pp 0 out envC)
      (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) φ cv rP rl
      ((out.map (·.1.name)).idxOf n)) :
    GenPropCase (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC
        hCdef) hS out pp) (consBlockRecsT pp 0 out envC) R.g R.rd
      (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) φ cv mI rP rl
      ((out.map (·.1.name)).idxOf n) := by
  have hsp := genSpineS_of R hg (fun c _ => rfl) (hS := hS) φ hn hf
  obtain ⟨c, t, gty, hc, ht, hidx, -, hci, hlps, hmaj, -, -, -⟩ := R.new_find hf hn
  obtain ⟨rfl, rfl, rfl, -, rfl⟩ : t.1 = cv ∧ pp.majorIdxAt c = mI ∧ pp.rulePrefixAt c = rP ∧
      recKExpected pp t.2.1 = isK ∧ generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 = rules := by
    injection hci with h1 h2 h3 h4 h5; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  rw [hidx] at hcf hlv hsp ⊢
  have hag : AgreeOn envC mC.M (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out)
      DB Dc mc cvc hC hCdef) hS out pp) := agreeOn_recConsM (genRun_names_fresh R)
  have hext := envExtS_genRec R mC.wf
  intro us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp' hpin hfitR hfitj
  dsimp only [genGm, genFamOf]
  intro hw hℓ j hxj hnm
  generalize hψ : Level.assign t.1.levelParams (lv φ us) = ψ at hw hℓ ⊢
  -- the class is live at the prefix, the indices fit its index telescope
  obtain ⟨hl, hids, hti, -⟩ := genMajor_of_split hS hc hsp hus hfitR
  rw [hψ] at hl hids hti
  dsimp only [genGm, genFamOf] at hl hids hti
  -- the rule's constructor at its class
  obtain ⟨ctor, hctor, hxcv, -, hrc, hrn, -⟩ := genRun_rule_ctor R hnames ht hrl hxj hnm
  have hctor' : (genCi R.g R.rd c).ctors[j]? = some ctor := by
    show (R.g.cls.getD (R.rd.recCls.getD c 0) default).ctors[j]? = some ctor
    rw [← hmaj]; exact hctor
  obtain ⟨hD, hmk, hjD, hname, hnF, iT0, hfC⟩ := genRun_ctor_cls R mC hL hM hO ψ hc hctor'
  refine ⟨?_, ?_⟩
  · -- at most one constructor: the elimination guard's counting
    have hLg : pp.large = true := by
      cases hlg : pp.large with
      | true => rfl
      | false =>
        exfalso; apply hℓ
        show Level.eval ψ (ConLeche.structElimLevel pp.elim pp.large) = 0
        simp [ConLeche.structElimLevel, hlg, Level.eval]
    have hallow : ConLeche.blockLargeElimAllowed pp (nb || R.Ms₀.any (·.member.isNone)) = true := by
      have he := R.helim
      rw [hLg] at he
      simpa using he
    have hcT : c < (ConLeche.tgtRs out).length := by simpa [ConLeche.tgtRs] using hc
    cases hmb : (genCi R.g R.rd c).member with
    | none =>
      exfalso
      obtain ⟨h1, -, -, -⟩ := genClsS_out (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc) (mc := mc)
        (cvc := cvc) (g := R.g) (rd := R.rd) (c := c) hmb
      have hw' := hw
      change ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).w
        ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c) = 0 at hw'
      rw [h1, hlic.wOut ψ _ c hc hmb _ hti] at hw'
      obtain ⟨-, -, hnest, -⟩ := blockLargeElim_counting hallow hw'
      have hlt := genRun_cls_lt R hcT
      obtain ⟨key, M₀, nfs, hMs, hMs₀, -⟩ := genRun_class R hlt
      have hci : genCi R.g R.rd c = { M₀ with nfs := nfs } := by
        show R.Ms.getD (genClsOf R.rd c) default = _
        rw [List.getD_eq_getElem?_getD, hMs, Option.getD_some]
      have hM0 : M₀.member = none := by rw [hci] at hmb; exact hmb
      have hany : R.Ms₀.any (·.member.isNone) = true :=
        List.any_eq_true.mpr ⟨M₀, List.mem_of_getElem? hMs₀, by simp [hM0]⟩
      rw [hany] at hnest
      simp at hnest
    | some tm =>
      have hms : (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true := by
        show (genCi R.g R.rd c).member.isSome = true
        rw [hmb]; rfl
      obtain ⟨h1, h2, h3, -⟩ := genClsS_member (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
        (mc := mc) (cvc := cvc) (g := R.g) (rd := R.rd) (c := c) hms
      have hw' := hw
      change ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).w
        ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c) = 0 at hw'
      rw [h1, h2] at hw'
      have hw'' : Level.eval ψ pp.resSort = 0 := by rw [← hlic.wB ψ]; exact hw'
      obtain ⟨-, -, -, hnc⟩ := blockLargeElim_counting hallow hw''
      have hmk' : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c < DB.k := by
        have := (hC ψ).mem c hc; rw [h1] at this; exact this
      have hnc' := hlic.nctors _ hmk'
      show ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nctors
        ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) ≤ 1
      rw [h1]; omega
  · -- the result indices: the index pin at the point
    obtain ⟨-, hMeq, hpar, hfld⟩ :=
      hcf us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp' hpin hfitR hfitj j hxj hnm
    rw [hψ] at hMeq hpar hfld
    dsimp only [genGm, genFamOf] at hMeq hpar hfld
    have hlv' := hlv us hus cvj cnP cnF iT hfj usj husj hsub
    rw [hψ] at hlv'
    dsimp only [genGm, genFamOf] at hlv'
    -- the constructor stored in envC is `cvj`
    have hfj' : (consBlockRecsT pp 0 out envC).find? ctor.1.name =
        some (.ctorInfo ctor.1 ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP
          (((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nF
            ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) j) iT0) := hext.find _ _ hfC
    rw [← hrc, hfj] at hfj'
    obtain ⟨rfl, rfl, rfl, -⟩ : cvj = ctor.1 ∧
        cnP = ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP ∧
        cnF = ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nF
          ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) j ∧ iT = iT0 := by
      injection hfj' with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    have hN : ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) < ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).N := (hC ψ).lt_N hc
    have hyl' : ys.length = ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP + ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nF ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) j := by rw [hyl, hrn, hnF]
    have hpl : (ys.take ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP).length = ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP := by rw [List.length_take]; omega
    -- the constructor application is the point
    obtain ⟨hHF, htI⟩ := (hC ψ).cl c hc |>.hfits_of_fields hpar hN hjD hfld
    have hctorLaw := ((hC ψ).cl c hc).ctor ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) hN j ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c) (ys.take ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP) (ys.drop ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP) _ hpar htI hHF
    have happ : ctorApp (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc
        cvc hC hCdef) hS out pp) φ rl usj ys = pt := by
      show appList (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC
        hCdef) hS out pp (RecRule.ctor rl) (lv φ usj)) ys = pt
      rw [hMeq, ← List.take_append_drop ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP ys]
      rw [hctorLaw]
      exact ((hC ψ).cl c hc).mkZero ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c) hw ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) j _
    obtain ⟨Hh, cargs, hbody, hlen, hval⟩ := hpin happ
    -- the stored constructor type's conclusion
    obtain ⟨cv0, nPc, nF0, iT1, hf0, bs, args, hstrip, hargl⟩ := (hown ψ c hc).ctorConcl ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) hmk j hjD
    rw [hname, hfC] at hf0
    obtain ⟨rfl, rfl, rfl, -⟩ : ctor.1 = cv0 ∧ ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP = nPc ∧ ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nF ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) j = nF0 ∧ iT0 = iT1 := by
      injection hf0 with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    have hpb := piBody_of_stripPis _ _ hstrip
    have hwfC := mC.wf.consts _ (ConLeche.Env.find?_mem hfC)
    have halpd : ctor.1.type.allLevelParamsDefined ctor.1.levelParams = true := hwfC.2.1
    have hresC : ctor.1.type.constsResolve envC = true := hwfC.2.2.1
    have hbody' : Expr.mkAppN Hh cargs = Expr.mkAppN
        (.const (((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).member ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c)) ((ctor.1.levelParams.map Level.param).map
          (Level.subst ctor.1.levelParams usj)))
        (args.map (·.instantiateLevelParams ctor.1.levelParams usj)) := by
      rw [← hbody, hyl', piBody_instLevels, hpb]
      rw [ConLeche.instantiateLevelParams_mkAppN]; rfl
    -- the lengths
    have hidsL : (xs.drop (pp.rulePrefixAt c)).length = ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nIdx ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) := hids.length_eq
    have hresL : (((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).resIdx ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c) ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) j (ys.take ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP) (((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).holes ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c) (ys.take ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP)
        (((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).carrier ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c) (ys.take ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP))) (ys.drop ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP)).length = ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nIdx ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) :=
      (((hC ψ).cl c hc).resIdxFit ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c) _ hpar ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) hN j hjD _ hfld).length_eq
    have hxdl : (xs.drop (pp.rulePrefixAt c)).length = pp.majorIdxAt c - pp.rulePrefixAt c := by
      rw [List.length_drop, hxl]
    rcases hlen with h0 | hcl
    · -- no index
      have hz : ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nIdx ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) = 0 := by rw [← hidsL, hxdl, h0]; simp
      rw [List.eq_nil_of_length_eq_zero (hresL.trans hz),
        List.eq_nil_of_length_eq_zero (hidsL.trans hz)]
    · have hca : cargs = args.map (·.instantiateLevelParams ctor.1.levelParams usj) :=
        mkAppN_const_args hbody' (by rw [hcl, List.length_map, hargl, ← hxdl, hidsL])
      -- the clause's result indices are the conclusion's arguments past the parameters
      have hR := hres ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c) hD ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) hmk j hjD ctor.1 iT0 (by rw [hname]; exact hfC) ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c) (ys.take ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP) (ys.drop ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP) hpar hfld
      rw [← piBody_add, hpb, ConLeche.Expr.getAppArgs_mkAppN] at hR
      simp only [show (Expr.const (((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).member ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c)) (ctor.1.levelParams.map Level.param)).getAppArgs
        = [] from rfl, List.nil_append] at hR
      rw [← hR]
      refine List.ext_getElem (by rw [List.length_map, List.length_drop, hargl, hidsL]; omega)
        fun i h1 h2 => ?_
      rw [List.getElem_map, List.getElem_drop, List.getElem_drop]
      have hi : i < pp.majorIdxAt c - pp.rulePrefixAt c := by
        rw [← hxdl]; simpa using h2
      have hv := hval i hi
      rw [hca, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [hargl]; omega), Option.map_some, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hxl]; omega),
        Option.getD_some] at hv
      -- the argument read at the constructor's levels and in the constructors' model
      have harg : args[((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP + i]'(by rw [hargl]; omega) ∈ args := List.getElem_mem _
      have hmA : (Expr.mkAppN (.const (((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).member ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c)) (ctor.1.levelParams.map Level.param)) args).allLevelParamsDefined ctor.1.levelParams = true := by
        rw [← hpb]; exact piBody_allLevelParamsDefined _ halpd
      have hmR : (Expr.mkAppN (.const (((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).member ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c)) (ctor.1.levelParams.map Level.param)) args).constsResolve envC = true := by
        rw [← hpb]; exact constsResolve_piBody _ hresC
      have halpdA : (args[((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP + i]'(by rw [hargl]; omega)).allLevelParamsDefined
          ctor.1.levelParams = true := by
        have := alpd_getAppArgs _ hmA _ (by
          rw [ConLeche.Expr.getAppArgs_mkAppN]; exact List.mem_append_right _ harg)
        exact this
      have hresA := (constsResolve_mkAppN args hmR).2 _ harg
      rw [eval_instLevels_assign husj halpdA, ← eval_congr_M hag _ hresA] at hv
      have hpY : pushList (ys.drop ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP)
          (pushList (ys.take ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP) ρ₀) =
          pushList ys ρ₀ := by rw [← pushList_append, List.take_append_drop]
      simp only [hpY]
      rw [← hv]
      have hcvl : ctor.1.levelParams = ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).lps := by
        obtain ⟨-, hrdC⟩ := (mC.lfp_ok ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c) hD).2.2.2.1
        obtain ⟨cv', iT', hf', -, hlpsC, -⟩ := hrdC ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) hmk j hjD
        rw [hname, hfC] at hf'
        injection hf' with h; injection h with h1; rw [h1]; exact hlpsC
      refine (eval_congr_φ (fun p hp => ?_) _ halpdA).symm
      have hp' : p ∈ ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).lps := hcvl ▸ hp
      show Level.assign ctor.1.levelParams (usj.map (Level.eval φ)) p = ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c) p
      rw [show usj.map (Level.eval φ) = lv φ usj from rfl, hlv', hcvl]
      exact assign_map_self ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c) _ p hp'

end ConLeche.Model
