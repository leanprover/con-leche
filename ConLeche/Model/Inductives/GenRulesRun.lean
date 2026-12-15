module

public import ConLeche.Model.Inductives.GenRecStageRun
public import ConLeche.Model.Inductives.GenOutFit1
import ConLeche.Model.Inductives.GenRuleRowsRun
import ConLeche.Model.Inductives.GenFitRun
import ConLeche.Model.RecRulesCons
import ConLeche.Model.Inductives.GenSplitRun
import ConLeche.Model.Inductives.GenRuleWdRun
import ConLeche.Model.Inductives.GenDeclRun
import ConLeche.Model.Inductives.GenRunRows
import ConLeche.Model.Inductives.GenRuleWire
import ConLeche.Model.Inductives.GenRunRowsMF
import ConLeche.Model.Inductives.GenClassNodes
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Model.Env.CanonCrest
import ConLeche.Semantics.EvalGen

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
* per new rule: the reduct's application clauses and grading, the class parameters' grading
  and `RecRuleExtra`'s class rows (K witness, `GenCtorId`, `GenNZ`, (T), (P), (U))
  and `RecRuleFit`.
The recorded blocks' converse parameter clause and result indices are read off `mC.lfp_ok`
(`LfpCtorRes`); the split's hypotheses (`genSplitHyps_run`) take the class induction
`GenClassInd` (the node route, `genRun_ind`).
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
    (hsub : GenLpsSub pp DB)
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
  have hdecl := genRun_decl_lfp R mC hg hL hO hM
  have HH := genSplitHyps_run R mC hoff hC hg hL hO hnames (genRun_nCtS R mC hM hO) hdecl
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
    refine ⟨hrec, fun vals _ => ⟨genRun_new_wdTy_of R mC hoff hag hf hn _, ?_⟩⟩
    rw [hlps, hty, ← eval_congr_M hag _ hres]
    unfold genRecMS
    rw [recConsM_of_mem hmem]
    let ψ := Level.assign (recLps pp) vals
    let c := (out.map (·.1.name)).idxOf n
    have ⟨_, _, _, _, hstrip, _, hB⟩ :=
      evalTele_classGenRecTy (M := mC.M) (φ := ψ) hg hT hmot σ₀ ρ₀
    have hleaf := GenFam.leaf_mem (hS ψ) hlt
    rw [eval_piTele (genNT R.g R.rd c + 1) ρ₀ hstrip]
    refine Eq.mp (congrArg (fun B => _ ∈ˢ B) (piTele_congr _ ?_)) hleaf
    intro as hfit
    have hlen : as.length = R.g.pre.length + (R.g.cls.getD (genClsOf R.rd c) default).nIdx + 1 :=
      hfit.length_eq
    rw [show genNT R.g R.rd c = R.g.pre.length + (R.g.cls.getD (genClsOf R.rd c) default).nIdx
      from rfl, hB as hlen]
    have heq := hfit.eq_dropLast
    have hl : R.g.pre.length ≤ as.dropLast.length := by rw [List.length_dropLast, hlen]; omega
    change appList ((as.dropLast.take R.g.pre.length).getD (genMotPos R.g (genClsOf R.rd c)) empty)
      (as.dropLast.drop R.g.pre.length ++ [as.getLastD pt]) =
        appList (as.getD (genMotPos R.g (genClsOf R.rd c)) empty) (as.drop R.g.pre.length)
    conv => rhs; rw [heq, List.drop_append_of_le_length hl]
    have hpos : genMotPos R.g (genClsOf R.rd c) < R.g.pre.length := hmot
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hpos, ↓reduceIte,
      List.getElem?_append_left (Nat.lt_of_lt_of_le hpos hl)]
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
    have ⟨hfit, hwd, hiota⟩ := genRule_run R mC hoff hg hnames B hO hdecl HH (hS := hS)
      φ hn hf hrl hlev hsp hLv.1 (genRun_parsCond R mC hC (hS := hS) hg hL hO φ hn hf hrl)
    refine recRuleLawS_of hrP hwd hiota ?_ hfit
    · have hnz := genNZS_of B.wf hS hc hsp hid
        (fun ψ => (LfpOk.transport mC.wf hag (fun n ci hf _ => ext.find n ci hf)
          (mC.lfp_ok _ (hD ψ))).2.2.1) hLv.2
      exact genRecRuleExtra mC hag ext hS hc hsp hiota
        (genRun_kwit R mC hC hS hg hL hM hO hown hsub φ hn hf hrl) hid hnz hlev hlvAt hD hcc

end ConLeche.Model
