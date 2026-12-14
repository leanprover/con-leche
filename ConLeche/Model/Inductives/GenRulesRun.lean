module

public import ConLeche.Model.Inductives.GenRecStageRun
public import ConLeche.Model.Inductives.GenOutFit1
import ConLeche.Model.Inductives.GenRuleRowsRun
import ConLeche.Model.Inductives.GenFitRun
import ConLeche.Verify.Inductives.GenNodeFacts
import ConLeche.Model.RecRulesCons
import ConLeche.Model.Inductives.GenSplitRun
import ConLeche.Model.Inductives.GenRuleWdRun
import ConLeche.Model.Inductives.GenDeclRun
import ConLeche.Model.Inductives.GenRunRows
import ConLeche.Model.Inductives.GenRuleWire
import ConLeche.Model.Inductives.GenRunRowsMF
import ConLeche.Model.Inductives.GenClassNodes
import ConLeche.Model.Inductives.GenRuleCallRun
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Model.Env.CanonCrest

public section

/-!
# The generated recursors' stage from the run (task NOTERM, wave B, L5 Gen bulk)

`genRecStage_run` — `BlockRecStaged envC (consBlockRecsT pp 0 out envC) mC` for a run of the
generated recursor stage (`GenRecRun`) at the run's family `genGm` and recursors' model
`genRecMS` (`GenRecRules.lean`), the family's `Split` by `genFamOf_split`:

* the family's split (`GenSplitRun.lean`): `OffBase`, the generator's scoping, the block's and
  the outside classes' links, the constructor names, the counts, the declared readings, the
  elimination guard's uniqueness, the class induction;
* the post-recursor environment's well-formedness and the cons transport of the laws other than
  the fired ι contract (L6's install kit);
* per new rule: the decoding's pieces
  (`GenCtorFit`, `GenDeclTele`, `GenExtraU`), the reduct's
  application clauses and grading, the class parameters' grading
  (`GenPinDs`), `RecRuleExtra`'s class rows (K witness, `GenCtorId`, `GenNZ`, (T), (P), (U))
  and `RecRuleFit`'s (`RecRuleLevels`, `GenFit1`, `GenFit2DecL`, `GenBackL`).
The recorded blocks' converse parameter clause and result indices are read off `mC.lfp_ok`
(`LfpCtorRes`); the split's hypotheses (`genSplitHyps_run`) take the class induction
`GenClassInd` (the node route, `genRun_ind`), and fit1 the member classes' liveness at every
fitting prefix (`GenParamsLive`; an outside class's rule goes by the stored type's inference).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule TargetMajor BlockShape
  ClassGen ClassCtor ClassRead GenRecRun NestState consBlockRecsT recLps mkFEnv ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]
variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **THE GENERATED RECURSORS' STAGE FROM THE RUN, on values**. -/
theorem genRecStage_run
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    (hoff : OffBase envC mC.M) (hg : ConLeche.ClassGenScoped R.g)
    (B : GenBlockRecords R mC DB Dc mc cvc)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc) (hmaj : GenMajNames R.g)
    (hdeclR : ∀ c, c < out.length → ∀ j, j < (R.g.ctors.getD (genClsOf R.rd c) []).length →
      RNF envC (genCtorAt R.g R.rd c j).tyD)
    (hsub : GenLpsSub pp DB) (hlive : GenParamsLive mC R.g R.rd out.length DB Dc mc cvc)
    (laws : ∀ hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).Split,
    RecRules (consBlockRecsT pp 0 out envC)
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS out pp) →
    EnvLaws V (consBlockRecsT pp 0 out envC)
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS out pp))
    (hind : GenClassInd mC.M R.g R.rd out.length DB Dc mc cvc) :
    BlockRecStaged envC (consBlockRecsT pp 0 out envC) mC := by
  have hL := B.link
  have hM := B.memCtors
  have hown := B.own
  have hlic := B.licIn
  have hnames := genCtorNamesS_of R hmaj
  have hres := B.resIdx
  have hnpc : ∀ c, c < out.length → (genCi R.g R.rd c).nPc = (genCi R.g R.rd c).ds.length :=
    fun c _ => R.cls_nPc (genClsOf R.rd c)
  have hdecl := genRun_decl_lfp R mC hg hL hO hM hres hnpc
  have hidxL := genRun_idxLen R mC.wf hg hnames
  have HH := genSplitHyps_run R mC hoff hC hg hL hO hnames (genRun_nCtS R mC hM hO) hidxL hdecl
    (genLic_run R mC hC hlic) hind
  have hS : ∀ ψ, (genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ)).Split :=
    fun ψ => genFamOf_split (HH ψ)
  have hag : AgreeOn envC mC.M
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS out pp) :=
    agreeOn_recConsM (genRun_names_fresh R)
  have ext := envExtS_genRec R mC.wf
  refine blockRecStagedS_of mC B.wf ext.find hag (fun n ci hf hn => ?_)
    (laws hS (recRulesS_ext ext mC.wf mC.laws.rec_ctors hag mC.laws.rec_rules
      fun φ n cv mI rP isK rules hf hn rl hrl => ?_))
    fun D hD => LfpOk.transport mC.wf hag (fun n ci hf _ => ext.find n ci hf) (mC.lfp_ok D hD)
  · obtain ⟨hmem, hlt, hlps, hrec, t, hget, hcv, hok, hgen⟩ := genRun_new_rows R hf hn
    have hgt : out.getD ((out.map (·.1.name)).idxOf n) default = t := by
      rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
    have hty : ci.toConstantVal.type = genRunTys out ((out.map (·.1.name)).idxOf n) := by
      rw [hcv, genRunTys, hgt]
    have hT : ConLeche.classGenRecTy R.g (genClsOf R.rd ((out.map (·.1.name)).idxOf n))
        = some (genRunTys out ((out.map (·.1.name)).idxOf n)) := by
      rw [genRunTys, hgt]; exact hgen
    obtain ⟨s, hs, -⟩ := genRun_motive R (c := (out.map (·.1.name)).idxOf n)
      (by simpa [ConLeche.tgtRs] using hlt)
    have hmot := (genMot_of hg hs).1
    have hres : (genRunTys out ((out.map (·.1.name)).idxOf n)).constsResolve envC = true := by
      rw [← hty, hcv]; exact (ConLeche.classConstOk_inv hok).2.2.2.2.2.1
    obtain ⟨hstrip, hTe, hB⟩ := genTypeRows (hS := hS) hag hg hT hmot hres
    refine ⟨hrec, fun vals _ => ⟨genRun_new_wdTy_of R mC hoff hag hf hn _, ?_⟩⟩
    unfold genRecMS
    rw [genRecM_leaf hmem, hlps, hty]
    exact recLeaf_const_ty _ hlt hstrip (hTe _) (hB _)
  · have hR := genRun_new_rows R hf hn
    have hc : (out.map (·.1.name)).idxOf n < out.length := hR.2.1
    have hsp := genSpineS_of R hg (fun c _ => rfl) (hS := hS) φ hn hf
    have hrPe : rP = R.g.pre.length := (hsp.2 (cv.levelParams.map fun _ => .zero) (by simp)).1
    have hrP : rP ≤ mI := by rw [hsp.1, hrPe]; exact Nat.le_add_right _ _
    have hid := genRun_ctorId R mC hC hL hM hO hn hf hrl
    have hlev := genRun_levels R mC hO hn hf hrl
    have hlvAt := genRun_lvAt R mC hC hL hM hO hown hsub φ hn hf hrl
    have hLv := genLv_of hlev hlvAt
    have hRd := fun ψ => genClsReadS_run (ψ := ψ) hg hL hO hc
    have hD := fun ψ => (hRd ψ).hD
    have hcc := fun ψ => (hown ψ _ hc).ctorConcl
    have hpb : ∀ ψ c, c < out.length →
        LfpCtorParsBack envC mC.M ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c) :=
      fun ψ c hc => lfpCtorParsBackS_of (mC.lfp_ok _ (genClsReadS_run hg hL hO ψ hc).hD).2.2.2.2.2.1
    have hpb' := fun ψ => hpb ψ _ hc
    have hres' := fun ψ => hres _ (hD ψ)
    have htele : GenDeclTele (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc
        mc cvc hC) hS out pp) R.g R.rd (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc
        cvc hC) rP ((out.map (·.1.name)).idxOf n) := by
      rw [hrPe]
      exact genDeclTele_of_decl hag (fun ψ j hj => hdecl ψ _ hc j hj) (hdeclR _ hc)
    have hcf := genRun_ctorFit R mC hC (hS := hS) hL hM hO hown hsub hnames hpb φ hn hf hrl
    have hU := genExtraU_of mC hag ext hS hc hsp hid hlev hlvAt hD hcc hpb' hres'
      (genRun_parsCond R mC hC (hS := hS) hg hL hO φ hn hf hrl)
    have hdec := genRuleDec_of hS hc hsp hcf htele hU
    have hcall : GenRuleCall (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB
        Dc mc cvc hC) hS out pp) mC.M (consBlockRecsT pp 0 out envC)
        (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) φ cv mI rP rl
        ((out.map (·.1.name)).idxOf n) := by
      intro us hus _ _ _ _ _ usj xs ys hxl _ _ _ _ _ hfit _ j hj hIs hfD
      have hsu := hsp.2 us hus
      have hF := (hsu.2 _).mp hfit
      have hrPe : rP = R.g.pre.length := hsu.1
      have hpl : (xs.take rP).length = R.g.pre.length := by
        rw [List.length_take, hxl, hsp.1, ← hrPe]
        exact Nat.min_eq_left (by rw [genNT, hrPe]; exact Nat.le_add_right _ _)
      rw [← List.take_append_drop rP xs, List.append_assoc] at hF
      exact genFam_callBack (HH _) (genFam_prefixFit (HH _) hc hpl hF) hc hj hIs hfD
    have hwd := genRuleWD_run R mC hoff hg hnames HH hidxL hdeclR (hS := hS) φ hn hf hrl
    have hiota := genRuleIota_of R hg (fun c _ => rfl) (hS := hS) φ hn hf hrl hdec
      (genRuleIhdS_of R hg hnames φ hc) hcall hwd
    refine recRuleLawS_of hrP (fun us hus => ⟨hwd us hus, ?_⟩) hiota ?_ ?_
    · exact genRulePins_of' R hg φ hn hf hrl (genRun_pinDs R mC hoff hg φ hn hf) us hus
    · have hnz := genNZS_of B.wf hS hc hsp hid
        (fun ψ => (LfpOk.transport mC.wf hag (fun n ci hf _ => ext.find n ci hf)
          (mC.lfp_ok _ (hD ψ))).2.2.1) hLv.2
      exact genRecRuleExtra hS hc hsp hiota
        (genRun_kwit R mC hC hS hg hL hM hO hown hsub φ hn hf hrl) hid hnz
        (genExtraT_of mC hag ext hS hc hsp hnz hid hlev hlvAt hD hcc hpb' hres')
        (genExtraPS_of mC hag ext hS hc hsp hid hD hcc hLv.1
          (fun ψ => lfpOwn_lps_nodup (hD ψ) (hown ψ _ hc) (hRd ψ).hmm))
        hU
    · obtain ⟨-, -, -, -, t, hget, hcv, hok, hgen⟩ := hR
      have hgt : out.getD ((out.map (·.1.name)).idxOf n) default = t := by
        rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
      have hcvt : cv = t.1 := hcv
      have hty : cv.type = genRunTys out ((out.map (·.1.name)).idxOf n) := by
        rw [genRunTys, hgt, hcvt]
      have hT : ConLeche.classGenRecTy R.g (genClsOf R.rd ((out.map (·.1.name)).idxOf n))
          = some (genRunTys out ((out.map (·.1.name)).idxOf n)) := by
        rw [genRunTys, hgt]; exact hgen
      obtain ⟨s', hs', -⟩ := genRun_motive R (c := (out.map (·.1.name)).idxOf n)
        (by simpa [ConLeche.tgtRs] using hc)
      have hok' := ConLeche.classConstOk_inv hok
      have hres : (genRunTys out ((out.map (·.1.name)).idxOf n)).constsResolve envC = true := by
        rw [← hty, hcvt]; exact hok'.2.2.2.2.2.1
      have hlpd : (genRunTys out ((out.map (·.1.name)).idxOf n)).allLevelParamsDefined
          cv.levelParams = true := by
        rw [← hty, hcvt]; exact hok'.2.2.2.2.1
      have hback := genBackLS_of (hC := hC) (φ := φ) hag hg hty hsp.1 hrPe
        (genRun_cls_lt R (c := (out.map (·.1.name)).idxOf n) (by simpa [ConLeche.tgtRs] using hc))
        hT (genMot_of hg hs').1 hres hlpd (fun us _ => hRd _)
      refine genRecRuleFitL hlev
        (genRun_fit1_all R mC hoff hC hS hg hL hM hO hown hsub hnames hlive φ hn hf hrl)
        (genFit2_of mC hag ext hc hid hlev hlvAt hD hcc hpb' hres' (fun _ _ => trivial)
          (fun ψ => ?_) (genRun_parsRead R mC hC (hS := hS) hg hL hO φ hn hf hrl)) hback
      rw [hsp.1, hrPe]
      show ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D _).nIdx ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m _)
        = genNT R.g R.rd _ - R.g.pre.length
      rw [← (hRd ψ).hidx, genNT, genNIdx]; simp [genCi]

end ConLeche.Model
