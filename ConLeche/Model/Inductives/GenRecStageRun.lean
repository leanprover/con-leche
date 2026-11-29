module

public import ConLeche.Model.Inductives.GenRecFinal
public import ConLeche.Model.Inductives.GenSplitRun
public import ConLeche.Model.Inductives.GenExtraRowsTU
public import ConLeche.Model.Inductives.GenRunRows
public import ConLeche.Model.Inductives.GenRuleWire
public import ConLeche.Model.Inductives.GenRunRowsMF
public import ConLeche.Model.Inductives.GenLicS
public import ConLeche.Model.Inductives.GenClassNodes
public import ConLeche.Model.Inductives.GenRuleCallRun
public import ConLeche.Model.Inductives.GenLevelRow
public import ConLeche.Model.Inductives.GenDeclRun
public import ConLeche.Model.Inductives.GenRuleWdRun
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Verify.Inductives.GenNodeFacts
import ConLeche.Model.Env.CanonCrestS

public section

/-!
# The generated recursors' stage from the run (task NOTERM, wave B, L5 Gen bulk)

`genRecStage_run` — `BlockRecStagedS envC (consBlockRecsT pp 0 out envC) mC` for a run of the
generated recursor stage (`GenRecRun`), by `genRecStageS` (`GenRecFinal.lean`) at the run's
family `genGmS` and recursors' model `genRecMS` (`GenRecRules.lean`), the family's `Split` by
`genFamOf_split_run` (`GenSplitRun.lean`).  Every row is filled by the lane's lemmas; what they
still ask is collected in ONE premise structure, `GenStageInputsS`, each field named for its
producer:

* the family's split (`GenSplitRun.lean`): `OffBase`, the generator's scoping, the block's and
  the outside classes' links, the constructor names, the counts, the declared readings, the
  elimination guard's uniqueness, the class induction;
* the post-recursor environment's well-formedness and the cons transport of the laws other than
  the fired ι contract (L6's install kit);
* per new rule (`GenRuleInS`): the rows the reduction lemmas still take — the decoding's pieces
  (`GenCtorInjS`, `GenDeclTeleS`, `GenWidthS`), the reduct's
  application clauses (`GenRuleOkS`), the right-hand side's grading, the class parameters' grading
  (`GenPinDsS`), `RecRuleExtraS`'s class rows (K witness, `GenCtorIdS`, `GenNZS`, (T), (P), (U))
  and `RecRuleFitS`'s (`RecRuleLevelsS`, `GenFit1S`, `GenFit2DecLS`, `GenBackLS`,
  `GenMotLevS`).

The per-rule rows have reductions in the lane (`genNZS_of`, `genExtraPS_of`, `genExtraTS_of`,
`genCtorInj_of`, `genDeclTele_of`, `genBackLS_of`, `WD_classGenRule`, `genIhTy_graded`,
`genCallTy_fit`); the calls (`genFam_callBack`, `GenRuleCallRun.lean`) and the level rows
(`genLv_of`, `GenLevelRow.lean`) are wired.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule TargetMajor BlockShape
  ClassGen ClassCtor ClassRead GenRecRun ClassGenScoped NestState ρ₀ σ₀ consBlockRecsT
  recLps mkFEnv)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The fit with the class live -/

section Fit

variable {Mc : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}

/-- **`GenFit2DecS` with the class live**: a fitting constructor application at the rule's
parameters, indices pinned, is at a live class (its parameters fit), its indices fit the class's
index telescope and it lies in the class's former. -/
@[expose] def GenFit2DecLS (env : Env) (M' : Name → List Nat → V)
    (Gm : (Name → Nat) → GenFamS V Mc K nT) (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat)
    (rl : RecRule) (c : Nat) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
  ∀ usj : List Level, usj.length = cvj.levelParams.length →
    Level.substFn φ cvj.levelParams usj =
      Level.substFn φ cvj.levelParams (cmpLevels rl cnP cv cvj rP us) →
  ∀ (xs ps : List V), xs.length = rP →
    FitsS (teleS M' φ rP (cv.type.instantiateLevelParams cv.levelParams us)) xs →
    RuleParamsReadS M' φ cv cnP us rl xs ps →
  ∀ (fs is : List V), fs.length = RecRule.nfields rl → is.length = mI - rP →
    FitsS (teleS M' φ (ps ++ fs).length (cvj.type.instantiateLevelParams cvj.levelParams usj))
      (ps ++ fs) →
    IotaIndexPinS M' φ (cvj.type.instantiateLevelParams cvj.levelParams usj) (ps ++ fs).length
      (ps ++ fs) cnP mI rP (xs ++ is) →
    (Gm (Level.assign cv.levelParams (lv φ us))).C.Live xs c ∧
    FitsS ((Gm (Level.assign cv.levelParams (lv φ us))).C.ids xs c) is ∧
      ctorApp M' φ rl usj (ps ++ fs) ∈ˢ
        appList (Mc (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).member
            ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c))
          (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps.map
            ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)))
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c xs ++ is)

/-- **`RecRuleFitS` at a live class** (`genRecRuleFitS` with the split's converse at a live
class, `GenBackLS`). -/
theorem genRecRuleFitLS {Gm : (Name → Nat) → GenFamS V Mc K nT} {M' : Name → List Nat → V}
    (hS : ∀ ψ, (Gm ψ).Split) {env : Env} {φ : Name → Nat} {cv : ConstantVal}
    {mI rP c : Nat} {rl : RecRule} (hc : c < K) (hsp : GenSpineS M' Gm φ cv mI rP c)
    (hlev : RecRuleLevelsS env rl) (h1 : GenFit1S env M' φ cv rP rl)
    (hdec : GenFit2DecLS env M' Gm φ cv mI rP rl c) (hback : GenBackLS M' Gm φ cv mI rP c)
    (hmot : GenMotLevS Gm φ cv mI rP) :
    RecRuleFitS env M' φ cv mI rP rl := by
  refine ⟨hlev, fun us hus cvj cnP cnF iT hfj usj husj hsub xs ps hxl hxs hps => ⟨fun _ _ _ =>
    h1 us hus cvj cnP cnF iT hfj usj husj hsub xs ps hxl hxs hps, fun fs is hfl hil hfit hpin =>
    ?_⟩⟩
  obtain ⟨hlive, his, hx⟩ := hdec us hus cvj cnP cnF iT hfj usj husj hsub xs ps hxl hxs hps fs is
    hfl hil hfit hpin
  have hR := hback us hus xs is _ hxl hxs hlive his hx
  refine ⟨hR, fun pre idx rest body u h1' h2' h3' => ?_⟩
  rw [hmot us hus pre idx rest body u h1' h2' h3']
  exact genFit_univ hS hc hsp hus hxl hR

end Fit

/-! ## 2. The inputs -/

section Run

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **The rows one new rule still takes** (at the family `Gm`, its split `hS`, the recursors'
model `genRecMS`, the rule's family position `c`), each the premise of a reduction lemma of the
lane, by the producer named. -/
structure GenRuleInS (Mc : Name → List Nat → V) {K : Nat} {nT : Nat → Nat}
    (Gm : (Name → Nat) → GenFamS V Mc K nT) (hS : ∀ ψ, (Gm ψ).Split)
    (out : List (ConstantVal × TargetMajor × List Expr)) (pp : BlockShape) (env₃ : Env)
    (g : ClassGen) (rd : ClassRead) (φ : Name → Nat) (n : Name) (cv : ConstantVal)
    (mI rP : Nat) (isK : Bool) (rl : RecRule) (c : Nat) : Prop where
  /-- the fired constructor spine read at its class (`GenExtraRowsTU`: the block install's
  constructor reading, with the parameter back-fit `LfpCtorParsBackS`) -/
  ctorFit : GenCtorFitS (genRecMS Mc Gm hS out pp) env₃ g rd Gm φ cv mI rP rl c
  /-- a large eliminator, or the `ℓ = 0` route (the rule's typing at `ℓ = 0`) -/
  width : GenWidthLS (genRecMS Mc Gm hS out pp) env₃ Gm φ cv mI rP rl c
  /-- at a `Prop` class under a large eliminator: one constructor (the counting guard) and the
  fired constructor's result indices are the recursor's (the index pin + `LfpResIdxS`) -/
  propCase : GenPropCaseS (genRecMS Mc Gm hS out pp) env₃ g rd Gm φ cv mI rP rl c
  /-- the fired constructor's fields fit the declared fields at the recursor's prefix where the
  parameters agree off the point (`GenFieldsFitS`: the decoding at a nonzero width, the
  parameters' equality and `LfpCtorParsBackS` at the point; gives `ok` by `genRuleOk_run`) -/
  fields : GenFieldsFitS (genRecMS Mc Gm hS out pp) env₃ g rd φ cv mI rP rl c
  /-- an outside class's parameters are graded at every fitting prefix (the stored type's
  inference: `infer_openPis_dom`, `WD_erasedEq`, `InferClaim`) -/
  pinDs : (g.cls.getD (rd.recCls.getD c 0) default).member = none →
    GenPinDsS (genRecMS Mc Gm hS out pp) φ cv rP (g.cls.getD (rd.recCls.getD c 0) default)
  /-- the K witness (a K target: one `Prop` member, one fieldless constructor) -/
  kwit : isK = true → RecRule.nfields rl = 0 ∧ GenKWitS env₃ (genRecMS Mc Gm hS out pp) φ cv mI rP rl
  /-- the rule's level row: its constructor has the class datum's (distinct) level parameters
  and the comparand levels' values are the class's level assignment there (`GenLevelRow`;
  gives `GenLvS` and `GenCmpLvS` by `genLv_of`) -/
  lvAt : GenLvAtS env₃ Gm φ cv rP rl c
  /-- (T) (`genExtraTS_of` from `GenCtorBackS`) -/
  extraT : GenExtraTS env₃ (genRecMS Mc Gm hS out pp) φ cv mI rP rl
  /-- (U) (`FitsS.eq_of_cond` on the parameter and index telescopes; `GenResIdxS`) -/
  extraU : GenExtraUS env₃ (genRecMS Mc Gm hS out pp) φ cv mI rP rl
  /-- the rule's parameters fit the constructor's parameter binders -/
  fit1 : GenFit1S env₃ (genRecMS Mc Gm hS out pp) φ cv rP rl
  /-- a fitting constructor application is a major of the live class (the decoding) -/
  fit2 : GenFit2DecLS env₃ (genRecMS Mc Gm hS out pp) Gm φ cv mI rP rl c

/-- **The `Prop` fields' criterion at the classes**, from the block datum's (under a large
eliminator a `Prop` class holding an index is the block's own, `genLic_member`). -/
theorem genPropFields_run {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    (H : GenLicInS R mC DB Dc mc cvc) (hpf : pp.large = true → LfpPropFieldsS DB)
    {c : Nat} (hc : c < out.length) :
    ∀ (ψ : Name → Nat) (xs : List V) (i : V),
      (genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ)).ℓ ≠ 0 →
      i ∈ˢ (genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ)).C.Is xs c →
      ((genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ)).C.D c).w
        ((genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ)).C.ψ c) = 0 →
      LfpPropFieldsS ((genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ)).C.D c) := by
  intro ψ xs i hℓ hi hw
  have hms := genLic_member R mC hC H ψ xs hℓ hc hw hi
  obtain ⟨h1, -, -, -⟩ := genClsS_member (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
    (mc := mc) (cvc := cvc) (g := R.g) (rd := R.rd) (c := c) hms
  have hL : pp.large = true := by
    cases hl : pp.large with
    | true => rfl
    | false =>
      exfalso; apply hℓ
      show Level.eval ψ (ConLeche.structElimLevel pp.elim pp.large) = 0
      simp [ConLeche.structElimLevel, hl, Level.eval]
  show LfpPropFieldsS ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c)
  rw [h1]; exact hpf hL


/-- **The block install's records the generated stage reads** (one bundle, each field the
block install's or its coverage's): the block's datum against its member classes, a member
class's constructors, the result indices, the large-elimination inputs, the class data's
ownership, the `Prop` fields' criterion, the post-recursor environment's well-formedness. -/
structure GenBlockRecordsS
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) (DB : LfpDatumS V) (Dc : Nat → LfpDatumS V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) : Prop where
  /-- the block's datum and its member classes (block install) -/
  link : GenBlockLinkS mC R.g R.rd out.length DB
  /-- a member class's constructors are its datum's (`genRun_nCtS`, `genRun_ctorId`) -/
  memCtors : GenMemCtorsS envC R.g R.rd out.length DB
  /-- a recorded block's result indices are its stored constructors' conclusion arguments
  (`LfpResIdxS`, `GenDeclRun.lean`: the block install, to be added to `LfpCtorReadsS`) -/
  resIdx : ∀ D ∈ mC.lfpBlocks, LfpResIdxS envC mC.M D
  /-- the large-elimination criterion's inputs (`genLic_run`) -/
  licIn : GenLicInS R mC DB Dc mc cvc
  /-- the post-recursor environment is well formed (the block install) -/
  wf : ConLeche.EnvWF (consBlockRecsT pp 0 out envC)
  /-- the class data are owned records at the constructors' environment (`LfpOwn`: the
  install's coverage `LfpCover`) -/
  own : ∀ ψ c, c < out.length → LfpOwn envC ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c)
  /-- at a large `Prop` block the block datum's fields are fixed by the result indices (the
  block's large-elimination criterion, `LfpPropFieldsS`: the block install); a `Prop` class
  under a large eliminator is the block's own (`genLic_member`) -/
  propFields : pp.large = true → LfpPropFieldsS DB

/-- **The Gen lane's open rows of the generated recursors' stage** (`GenStageInputsS` but what
the block step proves: the constructors' model off the basis, the generator's scoping, the laws'
transport and the block install's records): the outside classes' records, the majors' names, the
class induction, the declared types' resolution and every new rule's rows. -/
structure GenOpenRowsS
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) (DB : LfpDatumS V) (Dc : Nat → LfpDatumS V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal)
    (hC : ∀ ψ, (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length) : Prop where
  /-- the outside classes' records (install coverage) -/
  outLink : GenOutLinkS mC R.g R.rd out.length DB Dc mc cvc
  /-- the classes' majors list distinct constructors (`genCtorNamesS_of`) -/
  majNames : GenMajNamesS R.g
  /-- the class induction at every fitting prefix (`genRun_ind_plain` at a block whose classes
  are all members, `genRun_ind` otherwise) -/
  pres : GenClassIndS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC
  /-- the generator's declared constructor types resolve in the constructors' environment
  (model-free: `ClassCtorRun.hD`, the stored constructor type resolving) -/
  declRnf : ∀ c, c < out.length → ∀ j, j < (R.g.ctors.getD (genClsOf R.rd c) []).length →
    RNF envC (genCtorAt R.g R.rd c j).tyD
  /-- every new rule's rows -/
  rules : ∀ hS : ∀ ψ, (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).Split,
    ∀ (φ : Name → Nat) (n : Name) (cv : ConstantVal) (mI rP : Nat) (isK : Bool)
    (rules : List RecRule), envC.find? n = none →
    (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules) →
    ∀ rl ∈ rules,
    GenRuleInS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS out pp
      (consBlockRecsT pp 0 out envC) R.g R.rd φ n cv mI rP isK rl ((out.map (·.1.name)).idxOf n)

/-- **What the generated recursors' stage still takes from the block install**: the Gen lane's
open rows (`GenOpenRowsS`), and what the block step proves: the constructors' model off the
basis, the generator's scoping, the cons transport of the laws but the fired ι contract, and the
block install's records. -/
structure GenStageInputsS
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) (DB : LfpDatumS V) (Dc : Nat → LfpDatumS V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal)
    (hC : ∀ ψ, (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length) : Prop
    extends GenOpenRowsS R mC DB Dc mc cvc hC where
  /-- the constructors' model is off the basis (the install's `normalize`) -/
  hoff : OffBase envC mC.M
  /-- the generator's inputs are scoped (`genScoped_of_run` at the block install) -/
  hg : ClassGenScoped R.g
  /-- the laws but the fired ι contract cross the recursors' cons (L6's install kit) -/
  laws : ∀ hS : ∀ ψ, (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).Split,
    RecRulesS (consBlockRecsT pp 0 out envC)
      (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS out pp) →
    EnvLawsS V (consBlockRecsT pp 0 out envC)
      (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS out pp)
  /-- the block install's records -/
  blk : GenBlockRecordsS R mC DB Dc mc cvc

/-! ## 3. The stage -/

/-- **THE GENERATED RECURSORS' STAGE FROM THE RUN, on values**. -/
theorem genRecStage_run
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    (H : GenStageInputsS R mC DB Dc mc cvc hC) :
    BlockRecStagedS envC (consBlockRecsT pp 0 out envC) mC := by
  have hnames := genCtorNamesS_of R H.majNames
  have HH := genSplitHyps_run R mC H.hoff hC H.hg H.blk.link H.outLink hnames
    (genRun_nCtS R mC H.blk.memCtors H.outLink) (genRun_idxLen R mC.wf H.hg hnames)
    (genRun_decl_lfp R mC H.hg H.blk.link H.outLink H.blk.memCtors H.blk.resIdx (fun c _ => R.cls_nPc (genClsOf R.rd c))) (genLic_run R mC hC H.blk.licIn)
    H.pres
  have hS : ∀ ψ, (genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ)).Split :=
    fun ψ => genFamOf_split (HH ψ)
  have hag : AgreeOn envC mC.M
      (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS out pp) :=
    agreeOn_recConsM (genRun_names_fresh R)
  refine genRecStageS
    (Gm := genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC)
    (names := out.map fun t : ConstantVal × TargetMajor × List Expr => t.1.name)
    (lps := recLps pp)
    (idx := fun n => (out.map fun t : ConstantVal × TargetMajor × List Expr => t.1.name).idxOf n)
    (hS := hS) mC
    { wf := H.blk.wf
      ext := envExtS_genRec R mC.wf
      fresh := genRun_names_fresh R
      types := fun n ci hf hn => ?_
      laws := H.laws hS
      rules := fun φ n cv mI rP isK rules hn hf rl hrl => ?_ }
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
    have hmot := (genMot_of H.hg hs).1
    have hres : (genRunTys out ((out.map (·.1.name)).idxOf n)).constsResolve envC = true := by
      rw [← hty, hcv]; exact (ConLeche.classConstOk_inv hok).2.2.2.2.2.1
    obtain ⟨hstrip, hTe, hB⟩ := genTypeRows (hS := hS) hag H.hg hT hmot hres
    refine ⟨hmem, hlt, hlps, hrec, ?_, fun vals _ => ?_, fun vals _ as has => ?_,
      fun vals _ => genRun_new_wdTy_of R mC H.hoff hag hf hn _⟩
    · rw [hty]; exact hstrip
    · rw [hty]; exact hTe _
    · rw [hty]; exact hB _ as has
  · have hR := genRun_new_rows R hf hn
    have hc : (out.map (·.1.name)).idxOf n < out.length := hR.2.1
    have I := H.rules hS φ n cv mI rP isK rules hn hf rl hrl
    have hsp := genSpineS_of R H.hg (fun c _ => rfl) (hS := hS) φ hn hf
    have hrP : rP ≤ mI := by
      have h1 := hsp.1
      have h2 := (hsp.2 (cv.levelParams.map fun _ => .zero) (by simp)).1
      rw [h1, h2]
      exact Nat.le_add_right _ _
    have hcall : GenRuleCallS (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB
        Dc mc cvc hC) hS out pp) mC.M (consBlockRecsT pp 0 out envC)
        (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) φ cv mI rP rl
        ((out.map (·.1.name)).idxOf n) := by
      intro us hus _ _ _ _ _ usj xs ys hxl _ _ _ _ _ hfit _ j hj hIs hfD
      have hsu := hsp.2 us hus
      have hF := (hsu.2.1 _).mp hfit
      have hrPe : rP = R.g.pre.length := hsu.1
      have hpl : (xs.take rP).length = R.g.pre.length := by
        rw [List.length_take, hxl, hsp.1, ← hrPe]
        exact Nat.min_eq_left (by rw [genNT, hrPe]; exact Nat.le_add_right _ _)
      rw [← List.take_append_drop rP xs, List.append_assoc] at hF
      exact genFam_callBack (HH _) (genFam_prefixFit (HH _) hc hpl hF) hc hj hIs hfD
    have hrows := genRuleRowsS_of R H.hg (fun c _ => rfl) (hS := hS) φ hn hf hrl
      (genRuleDecS_all hS hc hsp I.ctorFit
        (by
          have hrPe : rP = R.g.pre.length := (hsp.2 (cv.levelParams.map fun _ => .zero) (by simp)).1
          rw [hrPe]
          exact genDeclTele_of_decl hag (fun ψ j hj => genRun_decl_lfp R mC H.hg H.blk.link H.outLink H.blk.memCtors H.blk.resIdx (fun c _ => R.cls_nPc (genClsOf R.rd c)) ψ _ hc j hj)
            (H.declRnf _ hc))
        I.width I.propCase
        (genPropFields_run R mC hC H.blk.licIn H.blk.propFields hc))
      (genRuleIhdS_of R H.hg hnames φ hc) hcall
      (genRuleOk_run R mC H.hoff H.hg hnames HH (genRun_idxLen R mC.wf H.hg hnames) H.declRnf φ
        hn hf hrl I.fields)
    refine ⟨hc, hrP, hrows, fun us hus => ⟨genRuleWd_run R mC H.hoff H.hg hnames HH
      (genRun_idxLen R mC.wf H.hg hnames) H.declRnf φ hn hf hrl us hus, ?_⟩, ?_, ?_⟩
    · exact genRulePins_of' R H.hg φ hn hf hrl I.pinDs us hus
    · have hLv := genLv_of (genRun_levels R mC H.outLink hn hf hrl) I.lvAt
      have hRd := fun ψ => genClsReadS_run (ψ := ψ) H.hg H.blk.link H.outLink hc
      have hext := envExtS_genRec R mC.wf
      have hnz := genNZS_of H.blk.wf hS hc hsp (genRun_ctorId R mC hC H.blk.link H.blk.memCtors H.outLink hn hf hrl)
        (fun ψ => (LfpOkS.transport mC.wf hag (fun n ci hf _ => hext.find n ci hf)
          (mC.lfp_ok _ (hRd ψ).hD)).2.2.1) hLv.2
      have hP := genExtraPS_of mC hag hext hS hc hsp (genRun_ctorId R mC hC H.blk.link H.blk.memCtors H.outLink hn hf hrl) (fun ψ => (hRd ψ).hD)
        (fun ψ => (H.blk.own ψ _ hc).ctorConcl) hLv.1
        (fun ψ => lfpOwn_lps_nodup (hRd ψ).hD (H.blk.own ψ _ hc) (hRd ψ).hmm)
      exact genRecRuleExtraS hS hc hsp (genIotaS_of_rows hc hrP hrows) I.kwit (genRun_ctorId R mC hC H.blk.link H.blk.memCtors H.outLink hn hf hrl) hnz
        I.extraT hP I.extraU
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
      have hrPe : rP = R.g.pre.length := (hsp.2 (cv.levelParams.map fun _ => .zero) (by simp)).1
      have hback := genBackLS_of (hC := hC) (φ := φ) hag H.hg hty hsp.1 hrPe
        (genRun_cls_lt R (c := (out.map (·.1.name)).idxOf n) (by simpa [ConLeche.tgtRs] using hc))
        hT (genMot_of H.hg hs').1 hres hlpd
        (fun us _ => genClsReadS_run H.hg H.blk.link H.outLink _ hc)
      exact genRecRuleFitLS hS hc hsp (genRun_levels R mC H.outLink hn hf hrl) I.fit1 I.fit2
        hback (genRun_motLev R H.hg mC hC φ hn hf)

end Run

end ConLeche.Model
