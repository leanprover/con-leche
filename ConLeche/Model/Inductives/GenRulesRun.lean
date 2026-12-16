module

import ConLeche.Model.Inductives.GenRecStageRun
public import ConLeche.Model.Inductives.GenOutFit1
import ConLeche.Model.Inductives.GenWidthRun
import ConLeche.Model.Inductives.GenPropCaseRun
import ConLeche.Verify.Inductives.GenNodeFacts

public section

/-!
# Every new rule's rows at the run (task NOTERM, Gen bulk phase 4, J5)

`genRun_rules` — the `rules` field of `GenOpenRows` (`GenRecStageRun.lean`) from the run and
the block situation's facts: each `GenRuleIn` field is the merged run lemma of its row
(`GenRuleRowsRun`: `ctorFit`, `fields`, `lvAt`; `GenWidthRun`: `width`; `GenPropCaseRun`:
`propCase`; `GenExtraRun`: `pinDs`; `GenOutFit1`: `fit1`; `GenFitWire`: `fit2`, `extraT`,
`extraU`, `kwit`).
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

/-- **A recorded block's result indices, from its record** (`LfpCtorRes`). -/
theorem lfpResIdxS_blocks {env : Env} (m : EnvModel V env) :
    ∀ D ∈ m.lfpBlocks, LfpResIdx env m.M D :=
  fun D hD => (m.lfp_ok D hD).2.2.2.2.2.2

/-- **Every new rule's rows at the run** (`GenOpenRows.rules`). -/
theorem genRun_rules
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    (hoff : OffBase envC mC.M) (hg : ClassGenScoped R.g)
    (hL : GenBlockLink mC R.g R.rd out.length DB) (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hlic : GenLicIn R mC DB Dc mc cvc) (hwf : ConLeche.EnvWF (consBlockRecsT pp 0 out envC))
    (hown : ∀ ψ c, c < out.length → LfpOwn envC ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc) (hmaj : GenMajNames R.g)
    (hdeclR : ∀ c, c < out.length → ∀ j, j < (R.g.ctors.getD (genClsOf R.rd c) []).length →
      RNF envC (genCtorAt R.g R.rd c j).tyD)
    (hsub : GenLpsSub pp DB) (hlive : GenParamsLive mC R.g R.rd out.length DB Dc mc cvc)
    (hind : GenClassInd mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) :
    ∀ hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).Split,
    ∀ (φ : Name → Nat) (n : Name) (cv : ConstantVal) (mI rP : Nat) (isK : Bool)
    (rules : List RecRule), envC.find? n = none →
    (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules) →
    ∀ rl ∈ rules,
    GenRuleIn mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS out
      pp (consBlockRecsT pp 0 out envC) R.g R.rd φ n cv mI rP isK rl
      ((out.map (·.1.name)).idxOf n) := by
  intro hS φ n cv mI rP isK rules hn hf rl hrl
  have hnames := genCtorNamesS_of R hmaj
  have hres := lfpResIdxS_blocks mC
  have hnpc : ∀ c, c < out.length → (genCi R.g R.rd c).nPc = (genCi R.g R.rd c).ds.length :=
    fun c _ => R.cls_nPc (genClsOf R.rd c)
  have hdecl := genRun_decl_lfp R mC hg hL hO hM hres hnpc
  have hidxL := genRun_idxLen R mC.wf hg hnames
  have HH := genSplitHyps_run R mC hoff hC hCdef hg hL hO hnames (genRun_nCtS R mC hM hO) hidxL
    hdecl (genLic_run R mC hC hlic) hind
  have hpb : ∀ ψ c, c < out.length →
      LfpCtorParsBack envC mC.M ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c) :=
    fun ψ c hc => lfpCtorParsBackS_of (mC.lfp_ok _ (genClsReadS_run hg hL hO ψ hc).hD).2.2.2.2.2.1
  have hc : (out.map (·.1.name)).idxOf n < out.length := (genRun_new_rows R hf hn).2.1
  have hag : AgreeOn envC mC.M
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS out
        pp) :=
    agreeOn_recConsM (genRun_names_fresh R)
  have hsp := genSpineS_of R hg (fun c _ => rfl) (hS := hS) φ hn hf
  have hrPe : rP = R.g.pre.length := (hsp.2 (cv.levelParams.map fun _ => .zero) (by simp)).1
  have htele : GenDeclTele (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc
      mc cvc hC hCdef) hS out pp) R.g R.rd
      (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) rP
      ((out.map (·.1.name)).idxOf n) := by
    rw [hrPe]
    exact genDeclTele_of_decl hag (fun ψ j hj => hdecl ψ _ hc j hj) (hdeclR _ hc)
  have hcf := genRun_ctorFit R mC hC (hCdef := hCdef) (hS := hS) hL hM hO hown hsub hnames hpb φ
    hn hf hrl
  have hfld := genRun_fields R mC hC (hCdef := hCdef) (hS := hS) hg hL hM hO hown hsub hnames hpb φ
    hn hf hrl htele
  have hlvAt := genRun_lvAt R mC hC (hCdef := hCdef) hL hM hO hown hsub φ hn hf hrl
  have hlv := (genLv_of (genRun_levels R mC hO hn hf hrl) hlvAt).1
  exact
    { ctorFit := hcf
      width := genRun_width R mC hoff hg hnames hL hM hO HH hidxL hdeclR hdecl φ hn hf hrl hfld
      propCase := genRun_propCase R mC hg hnames hL hM hO hlic hres hown φ hn hf hrl hcf hlv
      fields := hfld
      pinDs := genRun_pinDs R mC hoff hg φ hn hf
      kwit := genRun_kwit R mC hC hS hg hL hM hO hown hsub φ hn hf hrl
      lvAt := hlvAt
      extraT := genRun_extraT hwf R mC hC hS hg hL hM hO hown hsub φ hn hf hrl
      extraU := genRun_extraU R mC hC hS hg hL hM hO hown hsub φ hn hf hrl
      fit1 := genRun_fit1_all R mC hoff hC hS hg hL hM hO hown hsub hnames hlive φ hn hf hrl
      fit2 := genRun_fit2 R mC hC hS hg hL hM hO hown hsub φ hn hf hrl }

end ConLeche.Model
