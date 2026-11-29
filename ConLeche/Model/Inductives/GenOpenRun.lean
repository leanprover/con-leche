module

public import ConLeche.Model.Inductives.GenWalkBlkRun
public import ConLeche.Model.Inductives.GenRulesRun
public import ConLeche.Model.Inductives.GenParamsLive
public import ConLeche.Model.Inductives.GenBlockFields
public import ConLeche.Model.Inductives.GenWOutRun
public import ConLeche.Model.Inductives.BlockRecsS
import ConLeche.Verify.Cached.GenRecC
import ConLeche.Verify.Inductives.TargetAuxFire
import ConLeche.Verify.Inductives.GenNodeFacts
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# The Gen lane's open rows from the run (task NOTERM, wave B, L5 Gen bulk)

`genOpenS_of` — the block step's one premise `GenOpenS` (`BlockStepS.lean`) assembled from the
lane's pieces at the canonical outside data (`genOutDc`, `genOutMc`, `genOutCvc`): the class
data's clauses (`genClsS_ok_run`), the outside classes' records and widths (`genRun_outLink`,
`genRun_wOut`), the large `Prop` block's fields (`blockFields_run`, `blockPropFields_run`), the
majors' names (`genRun_majNames`), the declared types' resolution (`genRun_declRnf`), the class
induction (`genRun_ind_plain` at a block whose classes are all members, `genRun_ind` otherwise)
and every new rule's rows (`genRun_rules`).  What is still open is three statements at the
block situation of `GenOpenS`, each its own premise:

* `GenWalkSynOpenS` — the model-free reading of the recursive fields (`GenWalkSynS`) at a block
  whose classes are all members;
* `GenOutParamsLiveOpenS` — an outside class's parameters fit its record's telescope at every
  fitting prefix (`GenOutParamsLiveS`);
* `GenNodeListOpenS` — the positivity walk's node lists (`GenNodeListBlkS`) at a block with an
  outside class.

`blockInstallS_of`: the block step (`blockInstallS`) from these three.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal IndCaps BlockShape MemberShape
  NestFieldKind ProjTable TargetMajor ClassRead NestCtx GenRecRun mkFEnv σ₀ ρ₀ pureOps)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The post-recursor environment from the run -/

omit [SetTheory V] in
/-- **The stage's check from its run record** (`GenRecRun.toStage` folded back into
`genRecCheck`). -/
theorem genRun_check {fe₁ : ConLeche.FEnv} {env₁ : Env} {fe : ConLeche.FEnv} {p : BlockShape}
    {nb : Bool} {pos : ConLeche.NestState} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified fe₁ env₁ fe p nb pos block out) :
    ConLeche.genRecCheck (pureOps .verified) fe p nb R.ctx.params R.st.ctorNfs.toList R.rd R.Ms₀
      block = .ok out := by
  have hpins := R.pins
  have hcvRis := R.hcvRis
  have hk := R.hk
  have helim := R.helim
  have hMs := R.hMs
  have hctors := R.hctors
  have hminors := R.hminors
  have hformer := R.hformer
  have hpre := R.hpre
  have hcvGs := R.hcvGs
  have hrules := R.hrules
  unfold ConLeche.genRecCheck
  simp only [ConLeche.genRecGen] at hpre hcvGs hrules
  simp only [bind, Except.bind, hpins, hcvRis, hk, helim, hMs, hctors, hminors, hformer,
    ConLeche.unwrapOr, hpre, hcvGs, hrules, pure, Except.pure,
    ↓reduceIte, beq_self_eq_true, Bool.false_eq_true]

omit [SetTheory V] in
/-- **The generated recursors' environment is well formed, from the run** (`blockRecsWF` at the
run record). -/
theorem genRun_recsWF {env₁ envC : Env} {p : BlockShape} {nb : Bool} {pos : ConLeche.NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (hwfC : ConLeche.EnvWF envC)
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nb pos block out) :
    ConLeche.EnvWF (ConLeche.consBlockRecsT p 0 out envC) := by
  have hMs : ∀ M ∈ R.Ms₀, ConLeche.ClassOutParams p.nP M := by
    intro M hM
    obtain ⟨hlenK, hallK⟩ := R.majors
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hM
    obtain ⟨key, hkey⟩ : ∃ key, R.keys[i]? = some key := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨M', hM', ⟨CR⟩⟩ := hallK i key hkey
    obtain rfl := Option.some.inj (hi.symm.trans hM')
    cases CR.major with
    | member => intro h; exact nomatch h
    | outside I us nPc nIdx ctors sI hfn ht hnq hct hdsLen hdsSc => exact fun _ => ⟨hdsLen, hdsSc⟩
  exact ConLeche.Cached.genRecCheck_recsWF hwfC (genRun_check R) R.ctx_params_length.1 hMs

/-! ## 2. The open statements -/

/-- **The model-free reading of the recursive fields at a plain block** (`GenWalkSynS`), at the
block situation of `GenOpenS`: at a block whose classes are all members. -/
@[expose] def GenWalkSynOpenS (V : Type w) [SetTheory V] : Prop :=
  ∀ {env env₁ : Env} {block : List ConstantInfo} {p p₁ : BlockShape} {isRec : Bool}
    {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
    {nfs : List (List Expr)} {pos : ConLeche.NestState} {isorts : List (List Level)}
    {nb : Bool} {out : List (ConstantVal × TargetMajor × List Expr)}
    (m : EnvModelS V env), OffBase env m.M → LfpCover m [] → NatFacts env →
    ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁) →
    (∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms) →
    (∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) →
    (∀ c ∈ p.allCtors, c.1.levelParams = p.lps) →
    (∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false) →
    (∀ c ∈ p.allCtors, ConLeche.reservedBasisNames.contains c.1.name = false) →
    p.memberNames.Nodup → (p.allCtors.map (·.1.name)).Nodup →
    ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss →
    ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos →
    ConLeche.BlockIdxSortsRun .verified env₁ p₁ p₁.members isorts →
    ∀ mC : EnvModelS V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁),
    AgreeOn env m.M mC.M →
    (∀ c, c < p₁.k →
      mC.M (blkMem p₁ c).cvT.name = (BlockDataS.ofRun m.M p₁ isorts).formerLeaf c) →
    (∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∀ vals : List Nat,
      vals.length = p₁.lps.length →
      mC.M (blkCtor p₁ c j).1.name vals = (BlockDataS.ofRun m.M p₁ isorts).ctorLeaf c j vals) →
    mC.lfpBlocks = (BlockDataS.ofRun m.M p₁ isorts).toLfp :: m.lfpBlocks →
    OffBase (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC.M → LfpCover mC [] →
    ∀ R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out,
    (∀ c, c < out.length → (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true) →
    GenWalkSynS R env₁ p₁ kinds

/-- **The outside classes live at every fitting prefix** (`GenOutParamsLiveS` at the canonical
outside data), at the block situation of `GenOpenS`. -/
@[expose] def GenOutParamsLiveOpenS (V : Type w) [SetTheory V] : Prop :=
  ∀ {env env₁ : Env} {block : List ConstantInfo} {p p₁ : BlockShape} {isRec : Bool}
    {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
    {nfs : List (List Expr)} {pos : ConLeche.NestState} {isorts : List (List Level)}
    {nb : Bool} {out : List (ConstantVal × TargetMajor × List Expr)}
    (m : EnvModelS V env), OffBase env m.M → LfpCover m [] → NatFacts env →
    ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁) →
    (∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms) →
    (∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) →
    (∀ c ∈ p.allCtors, c.1.levelParams = p.lps) →
    (∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false) →
    (∀ c ∈ p.allCtors, ConLeche.reservedBasisNames.contains c.1.name = false) →
    p.memberNames.Nodup → (p.allCtors.map (·.1.name)).Nodup →
    ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss →
    ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos →
    ConLeche.BlockIdxSortsRun .verified env₁ p₁ p₁.members isorts →
    ∀ mC : EnvModelS V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁),
    AgreeOn env m.M mC.M →
    (∀ c, c < p₁.k →
      mC.M (blkMem p₁ c).cvT.name = (BlockDataS.ofRun m.M p₁ isorts).formerLeaf c) →
    (∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∀ vals : List Nat,
      vals.length = p₁.lps.length →
      mC.M (blkCtor p₁ c j).1.name vals = (BlockDataS.ofRun m.M p₁ isorts).ctorLeaf c j vals) →
    mC.lfpBlocks = (BlockDataS.ofRun m.M p₁ isorts).toLfp :: m.lfpBlocks →
    OffBase (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC.M → LfpCover mC [] →
    ∀ R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out,
    GenOutParamsLiveS mC R.g R.rd out.length (BlockDataS.ofRun m.M p₁ isorts).toLfp
      (genOutDc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd)
      (genOutMc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd)
      (genOutCvc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd)

/-- **The positivity walk's node lists at a block with an outside class** (`GenNodeListBlkS` at
the canonical outside data), at the block situation of `GenOpenS`. -/
@[expose] def GenNodeListOpenS (V : Type w) [SetTheory V] : Prop :=
  ∀ {env env₁ : Env} {block : List ConstantInfo} {p p₁ : BlockShape} {isRec : Bool}
    {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
    {nfs : List (List Expr)} {pos : ConLeche.NestState} {isorts : List (List Level)}
    {nb : Bool} {out : List (ConstantVal × TargetMajor × List Expr)}
    (m : EnvModelS V env), OffBase env m.M → LfpCover m [] → NatFacts env →
    ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁) →
    (∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms) →
    (∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) →
    (∀ c ∈ p.allCtors, c.1.levelParams = p.lps) →
    (∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false) →
    (∀ c ∈ p.allCtors, ConLeche.reservedBasisNames.contains c.1.name = false) →
    p.memberNames.Nodup → (p.allCtors.map (·.1.name)).Nodup →
    ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss →
    ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos →
    ConLeche.BlockIdxSortsRun .verified env₁ p₁ p₁.members isorts →
    ∀ mC : EnvModelS V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁),
    AgreeOn env m.M mC.M →
    (∀ c, c < p₁.k →
      mC.M (blkMem p₁ c).cvT.name = (BlockDataS.ofRun m.M p₁ isorts).formerLeaf c) →
    (∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∀ vals : List Nat,
      vals.length = p₁.lps.length →
      mC.M (blkCtor p₁ c j).1.name vals = (BlockDataS.ofRun m.M p₁ isorts).ctorLeaf c j vals) →
    mC.lfpBlocks = (BlockDataS.ofRun m.M p₁ isorts).toLfp :: m.lfpBlocks →
    OffBase (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC.M → LfpCover mC [] →
    ∀ R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out,
    (∃ c, c < out.length ∧ (R.g.cls.getD (genClsOf R.rd c) default).member = none) →
    GenNodeListBlkS mC R.g R.rd out.length (BlockDataS.ofRun m.M p₁ isorts).toLfp
      (genOutDc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd)
      (genOutMc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd)
      (genOutCvc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd)

/-! ## 3. The assembly -/

/-- **THE GEN LANE'S OPEN ROWS FROM THE RUN** (`GenOpenS`, see the module docstring), from the
three open statements. -/
theorem genOpenS_of (hsyn : GenWalkSynOpenS V) (hlive : GenOutParamsLiveOpenS V)
    (hnodes : GenNodeListOpenS V) : GenOpenS V := by
  intro env env₁ block p p₁ isRec sortsss kinds nfs pos isorts nb out m hoff hcov hN hInd hAt
    hlps hClps hresM hresC hnd hndC hCtors hPos hsorts mC hagC hformC hctorC hLC hoffC hcovC R
  -- the run's datum and the generator's scoping
  have hDB : (BlockDataS.ofRun m.M p₁ isorts).toLfp ∈ mC.lfpBlocks := by
    rw [hLC]; exact List.mem_cons_self
  obtain ⟨m₁, -, -, -, -, -⟩ := blockFormers_dummy m hoff hcov hInd hAt hresM hnd
  have hg := blockGenScoped m₁.wf mC.wf hInd hAt hlps hCtors hPos R
  have L := blockGenLink m hInd hAt hlps mC hagC hLC R hg
  have hC := genClsS_ok_run R mC hcovC hDB (fun c hc t hm => (L.mem c hc t hm).1)
  refine ⟨genOutDc mC _ R.g R.rd, genOutMc mC _ R.g R.rd, genOutCvc mC _ R.g R.rd, hC, ?_⟩
  -- the outside classes' records and the block install's records
  have hfindI : ∀ n cv caps,
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n = some (.indInfo cv caps) →
      env₁.find? n = some (.indInfo cv caps) :=
    fun _ _ _ h => ConLeche.Semantics.consBlockCtors_find?_indInfo h
  have O := genRun_outLink R mC hoffC hcovC (BlockDataS.ofRun m.M p₁ isorts).toLfp hfindI
  have hwOut := genRun_wOut R mC hoffC hcovC (BlockDataS.ofRun m.M p₁ isorts).toLfp hfindI
  have hfields := blockFields_run m hoff hcov hInd hAt hlps hClps hresM hresC hnd hndC hCtors
    hPos hsorts
  have hprop := blockPropFields_run m hoff hcov hInd hAt hlps hClps hresM hresC hnd hndC hCtors
    hPos hsorts
  have hmaj := genRun_majNames hInd hndC mC hcovC R
  have hwf := genRun_recsWF mC.wf R
  have B := blockGenRecords m hInd hAt hlps hndC mC hagC hcovC hLC R hg O hwf hwOut hfields hprop
  have hdeclR := genRun_declRnf R mC B.memCtors O
  -- the class induction
  have hind : GenClassIndS mC.M R.g R.rd out.length (genRunTys out)
      (BlockDataS.ofRun m.M p₁ isorts).toLfp _ _ _ hC := by
    by_cases hall : ∀ c, c < out.length →
        (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true
    · exact genRun_ind_plain m hoff hcov hInd hAt hlps hClps hresM hnd hCtors hPos mC hagC R hC
        hg L O B.memCtors hmaj hall
        (hsyn m hoff hcov hN hInd hAt hlps hClps hresM hresC hnd hndC hCtors hPos hsorts mC hagC
          hformC hctorC hLC hoffC hcovC R hall)
    · have hex : ∃ c, c < out.length ∧
          (R.g.cls.getD (genClsOf R.rd c) default).member = none := by
        refine Classical.byContradiction fun hne => hall fun c hc => ?_
        cases hmc : (R.g.cls.getD (genClsOf R.rd c) default).member with
        | none => exact absurd ⟨c, hc, hmc⟩ hne
        | some _ => rfl
      exact genRun_ind R mC hC hg L O B.memCtors hmaj hcovC (fun _ _ _ => rfl)
        (fun h => absurd h hall)
        (hnodes m hoff hcov hN hInd hAt hlps hClps hresM hresC hnd hndC hCtors hPos hsorts mC hagC
          hformC hctorC hLC hoffC hcovC R hex)
  -- the outside classes live
  have h0 : 0 < p₁.k := R.hk
  have hF := blockFormer_facts hInd hAt hlps h0
  have hpl := genParamsLive_of R hg mC m.M hagC hF.1 hF.2.1 isorts
    (hlive m hoff hcov hN hInd hAt hlps hClps hresM hresC hnd hndC hCtors hPos hsorts mC hagC
      hformC hctorC hLC hoffC hcovC R)
  exact
    { rows :=
        { outLink := O
          majNames := hmaj
          pres := hind
          declRnf := hdeclR
          rules := genRun_rules R mC hC hoffC hg L B.memCtors B.licIn hwf B.own O hmaj hdeclR
            (genLpsSubS_ofRun m.M p₁ isorts) hpl hind }
      wOut := hwOut
      fields := hfields
      propFields := hprop }

/-- **THE UNIFORM BLOCK INSTALL ON VALUES, from the three open statements** (`blockInstallS` at
`genOpenS_of`). -/
theorem blockInstallS_of (hsyn : GenWalkSynOpenS V) (hlive : GenOutParamsLiveOpenS V)
    (hnodes : GenNodeListOpenS V) :
    ∀ {env env₂ : Env} {block : List ConstantInfo} {nPd : Nat}
    {p₀ : ConLeche.BlockShape} (m : EnvModelS V env),
    OffBase env m.M → LfpCover m [] → NatFacts env →
    ConLeche.readBlock nPd block = .ok p₀ →
    (∀ c ∈ block, ConLeche.reservedBasisNames.contains c.name = false) →
    ConLeche.Semantics.BlockRun env block p₀ env₂ → ConLeche.EnvWF env₂ →
    ∃ m' : EnvModelS V env₂, AgreeOn env m.M m'.M ∧ LfpCover m' [] ∧ NatFacts env₂ :=
  blockInstallS (genOpenS_of hsyn hlive hnodes)

end ConLeche.Model
