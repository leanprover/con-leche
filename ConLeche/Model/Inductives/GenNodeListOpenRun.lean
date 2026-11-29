module

public import ConLeche.Model.Inductives.GenNodeGrpHolesRun
public import ConLeche.Model.Inductives.GenOpenRun
public import ConLeche.Model.Inductives.NodeMonoTyRun
public import ConLeche.Model.Inductives.GenNodeFamFit
public import ConLeche.Model.Inductives.NodePlacedRun
import ConLeche.Model.Inductives.GenNodeList
import ConLeche.Model.Inductives.GenOpenBlk
import ConLeche.Model.Inductives.GenSplitRun
import ConLeche.Model.Inductives.GenSplitS
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Model.Inductives.BlockRecsS
import ConLeche.Model.Inductives.GenWalkSynRun
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.GenNodeFacts
import ConLeche.Model.Inductives.GenParamsLive
import ConLeche.Model.Inductives.BlockFormersS
import ConLeche.Model.Inductives.BlockInstallS
import ConLeche.Model.Inductives.BlockOffS
import ConLeche.Model.Inductives.ContCoverS
import ConLeche.Model.Inductives.GenOutLive
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# The positivity walk's node lists at the run (task NOTERM, Gen bulk X5)

`genNodeListOpenS_of` — the Gen lane's open statement `GenNodeListOpenS` (`GenOpenRun.lean`)
from the derived nodes' walked-field reading at the run (`GenWalkDerRunS`, the one open
premise): at every fit of the generator's prefix, the forest-wide node list with its parent
pointers (`genNodeList_forest`), its facts, the frame tie (`genRun_nodeFrameTie_placed` at the
keys' placement `genRun_nodePlaced_fit`), the coverage (`nodeListCoverS_of_reached`), the derived
nodes' monotonicity (`nodeMonoTyS_run`), and the walk's fields' landing at the owner map of the
parent pointers (`nlOwnS`): the own-group arm at node `0` (`genNodeFieldLandS_run`), the
container arm at node `0` (`genNodeLandRootOutS_run`: `genWalkDomOutS_of` and
`genNodeLandRootOutS_of`) and the derived-node arm (`genNodeLandDerS_of`, the group holes by
`nodeGrpHolesS_of`, the bridges by `nodeBridgeS_run`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal NestFieldKind NestCtx PosTree
  PosNodeOk pureOps ρ₀ σ₀ BlockShape TargetMajor ClassGen ClassRead GenRecRun NestState mkFEnv)

universe w

variable {V : Type w} [SetTheory V]

section Run

variable {env env₁ : Env} {block : List ConstantInfo} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
  {nfs : List (List Expr)} {pos : NestState} {isorts : List (List Level)} {nb : Bool}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **The model-free reading of the container fields at an outside callee, from the run**
(`genWalkSynOutS_of` at the run's facts, as `genWalkSynS_run`). -/
theorem genWalkSynOutS_run (m : EnvModelS V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hN : NatFacts env)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModelS V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out) :
    GenWalkSynOutS R env₁ p₁ kinds := by
  obtain ⟨-, -, -, -, -, he⟩ := blockInds_keeps hInd
  obtain ⟨m₁, -, -, -, -, -⟩ := blockFormers_dummy m hoff hcov hInd hAt hresM hnd
  have hSF := m₁.storedFacts (natFacts_formers hN hInd hAt hresM)
  have hrun := rootRunS_of m₁.wf hInd hAt hlps hClps hCtors hPos
  have hmem : ∀ ms ∈ p₁.members, ∃ c, c < p₁.k ∧ blkMem p₁ c = ms := by
    intro ms hms
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hms
    exact ⟨c, hc, Option.some.inj ((blkMem_getElem? hc).symm.trans (List.getElem?_eq_getElem hc))⟩
  have henv₁ : ∀ n, (env.find? n).isSome = true → (env₁.find? n).isSome = true := by
    intro n hn
    rw [he, ConLeche.Semantics.consBlockInds_find?_of_ne fun cv hcv hcn => ?_]
    · exact hn
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    have hfr := ConLeche.Semantics.checkBlockInds_fresh hInd ms.cvT (List.mem_map_of_mem hms)
    rw [(hAt ms hms).name, hcn] at hfr
    rw [hfr] at hn; exact nomatch hn
  have hTres : ∀ ms ∈ p₁.members, ms.cvT.type.constsResolve env₁ = true := by
    intro ms hms
    obtain ⟨c, hc, rfl⟩ := hmem ms hms
    exact Expr.constsResolve_of_find henv₁ (blockFormer_facts hInd hAt hlps hc).1
  have hCres : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length →
      (blkCtor p₁ c j).1.type.constsResolve env₁ = true := fun c hc j hj =>
    (ConLeche.checkConstantVal_typeWF (ctorRun_at hCtors hc hj).1).2.2.1
  have hMc : ∀ ms ∈ p₁.members, ms.cvT.type.hasFvar = false := fun ms hms => by
    obtain ⟨c, hc, rfl⟩ := hmem ms hms
    exact (blockFormer_facts hInd hAt hlps hc).2.1
  have hT : ∀ cv ∈ p₁.formers, ConLeche.ScB 0 cv.type := fun cv hcv => by
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    obtain ⟨c, hc, rfl⟩ := hmem ms hms
    exact ConLeche.ScB.of_closed (blockFormer_facts hInd hAt hlps hc).2.1
      (blockFormer_facts hInd hAt hlps hc).2.2.1 0
  have hct : ∀ ctorList ∈ p₁.memberCtors, ∀ c ∈ ctorList, ConLeche.ScB 0 c.1.type :=
    fun ctorList hL ct hct => by
      obtain ⟨c, j, hc, hj, rfl⟩ := memberCtors_blkCtor hL hct
      have h := ConLeche.checkConstantVal_typeWF (ctorRun_at hCtors hc hj).1
      exact ConLeche.ScB.of_closed h.1 h.2.2.2 0
  have hTbl := ConLeche.genRun_tbl_scoped R m₁.wf mC.wf hMc hT hct
    (ConLeche.checkBlockPositivity_nfScoped m₁.wf hMc hT hct hPos)
  exact genWalkSynOutS_of hSF hrun hTres hCres R
    (blockGenScoped m₁.wf mC.wf hInd hAt hlps hCtors hPos R) hTbl

/-- **THE CONTAINER ARM AT NODE `0` AT THE RUN** (`genNodeLandRootOutS_of` at the walk's
container fields `genWalkDomOutS_of`), at the owner map of parent pointers. -/
theorem genNodeLandRootOutS_run (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (m₁ : EnvModelS V env₁) (hag₁ : AgreeOn env m.M m₁.M) (hoff₁ : OffBase env₁ m₁.M)
    (hcov₁ : LfpCover m₁ p₁.memberNames)
    (mC : EnvModelS V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hagC : AgreeOn env m.M mC.M)
    (hDB : (BlockDataS.ofRun m.M p₁ isorts).toLfp ∈ mC.lfpBlocks)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (hsynO : GenWalkSynOutS R env₁ p₁ kinds)
    {Dc : Nat → LfpDatumS V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    (hcls : ∀ c, c < out.length → (genCi R.g R.rd c).member = none →
      TgtOutClsS mC (genCi R.g R.rd c) (Dc c) (mc c) (cvc c))
    (hsel : ∀ c, c < out.length → (genCi R.g R.rd c).member = none →
      Dc c = lfpSel mC (BlockDataS.ofRun m.M p₁ isorts).toLfp (genCi R.g R.rd c).ind)
    {ns : List PosTree} (hforest : GenMemberForestsS env₁ p₁ kinds nfs (rootCtx p₁ env₁) ns)
    (hok : ∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ (rootCtx p₁ env₁) t)
    {par : Nat → Nat} {ψ : Name → Nat} {xs : List V}
    (hxs : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs)
    (hbr : ∀ b, 0 < b → b ≤ ns.length →
      NodeBridgeS m₁ mC (rootCtx p₁ env₁) (BlockDataS.ofRun m.M p₁ isorts).toLfp ns ψ b)
    (htrue : ∀ m', m' < (rootCtx p₁ env₁).names.length →
      nodeValS mC.M ψ (rootCtx p₁ env₁) [] xs ((rootCtx p₁ env₁).nP + m')
        = (BlockDataS.ofRun m.M p₁ isorts).toLfp.holeVal ψ (xs.take R.g.nP)
          ((BlockDataS.ofRun m.M p₁ isorts).toLfp.carrier ψ (xs.take R.g.nP)) m')
    (htv : ∀ b, 0 < b → b < ns.length + 1 →
      nlLiveS mC (rootCtx p₁ env₁) (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g.nP ns ψ xs b →
      NodeKeyPlacedS mC.M ψ (ns.getD (b - 1) default)
        (nlValS mC (rootCtx p₁ env₁) ns ψ xs b)) :
    GenNodeLandRootOutS mC R.g R.rd out.length (BlockDataS.ofRun m.M p₁ isorts).toLfp Dc mc cvc
      (rootCtx p₁ env₁) p₁ (p₁.formers.map (·.type)) ns
      (nlOwnS mC (BlockDataS.ofRun m.M p₁ isorts).toLfp (rootCtx p₁ env₁) ns par) ψ xs := by
  refine genNodeLandRootOutS_of (fun b l hl => nlOwnS_member hl) htrue (fun m' hm' => ?_) ?_
    (genWalkDomOutS_of m hoff hInd hAt hlps hClps hnd hCtors hPos m₁ hag₁ hoff₁ hcov₁ mC hagC R
      hsynO hcls hsel hforest hok hxs hbr htrue htv)
  · have htl : m' < p₁.members.length := by
      simpa [rootCtx_names, BlockShape.memberNames] using hm'
    show p₁.nIdxs.getD m' 0 = (blkMem p₁ m').nIdx
    simp only [BlockShape.nIdxs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem htl, Option.map_some, Option.getD_some, blkMem]
  · have h := (mC.lfp_ok _ hDB).1.kN
    rw [rootCtx_names]
    have hk : (BlockDataS.ofRun m.M p₁ isorts).toLfp.k = p₁.k := rfl
    simpa [BlockShape.memberNames, hk, BlockShape.k] using h

/-- **The members' true values at the run** (`nodeValS_member_holeVal`): at a fit of the
generator's prefix, a member hole's true value is its hole value at the block's carrier. -/
theorem genRun_memberTrue (m : EnvModelS V env)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    {envC : Env} (mC : EnvModelS V envC) (hagC : AgreeOn env m.M mC.M)
    (hDB : (BlockDataS.ofRun m.M p₁ isorts).toLfp ∈ mC.lfpBlocks)
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p₁ nb pos block out)
    (hg : ConLeche.ClassGenScoped R.g) (ψ : Name → Nat) {xs : List V}
    (hfit : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs) :
    ∀ m', m' < (rootCtx p₁ env₁).names.length →
      nodeValS mC.M ψ (rootCtx p₁ env₁) [] xs ((rootCtx p₁ env₁).nP + m')
        = (BlockDataS.ofRun m.M p₁ isorts).toLfp.holeVal ψ (xs.take R.g.nP)
          ((BlockDataS.ofRun m.M p₁ isorts).toLfp.carrier ψ (xs.take R.g.nP)) m' := by
  intro t ht
  have h0 : 0 < p₁.k := R.hk
  have hF0 := blockFormer_facts hInd hAt hlps h0
  have hps := genParamsLive_member R hg m.M mC.M hagC hF0.1 hF0.2.1 isorts ψ xs hfit
  obtain ⟨-, -, -, -, hctx, -⟩ := ConLeche.genRun_ctx R
  have hctxR := (genRun_rootCtx R).1
  have hparR : ∀ (i : Nat) (x : Expr), R.ctx.params[i]? = some x → ∃ ty, x = .fvar i ty :=
    fun i x h => (hg.params i x h).imp fun _ h => h.1
  have hplen := R.ctx_params_length.1
  have hnP : R.ctx.nP = p₁.nP := by rw [hctx]; rfl
  have hgnP : R.g.nP = p₁.nP := rfl
  have hxs : R.ctx.nP ≤ xs.length := by
    have := hps.length_eq; simp only [List.length_take] at this
    have h2 : (BlockDataS.ofRun m.M p₁ isorts).toLfp.nP = p₁.nP := rfl
    omega
  have hnames : R.ctx.names = p₁.memberNames := by rw [hctx]; rfl
  rw [← hctxR] at ht ⊢
  have htk : t < p₁.k := by
    rw [hnames] at ht; simpa [BlockShape.memberNames, BlockShape.k] using ht
  rw [nodeValS_member_holeVal mC hDB ψ R.ctx [] xs hparR (hplen.trans hnP.symm) hxs ht htk
    (by rw [hnames]; rfl) (by rw [hctx]; rfl) (by rw [hnP, ← hgnP]; exact hps), hnP, ← hgnP]

/-- **The derived nodes' walked fields at the run** (`GenWalkDerS` at every fit of the
generator's prefix and every node list of walk nodes with parent pointers whose frames are
recorded in the run's table (`FrameRec`, K.53′'s entries), at the block situation of
`GenNodeListOpenS`): the one premise of `genNodeListOpenS_of`. -/
@[expose] def GenWalkDerRunS (V : Type w) [SetTheory V] : Prop :=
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
    ∀ (ψ : Name → Nat) (xs : List V), FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs →
    ∀ (ns : List PosTree) (par : Nat → Nat),
      (∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ R.ctx t) →
      (∀ t ∈ ns, ConLeche.NodeLeafOk (pureOps .verified) env₁ R.ctx t) →
      NodeListFactsS mC R.ctx ns → ParentPtrsS ns par →
      (∀ t ∈ ns, t.anc = t.occ ∨ t.anc = []) →
      (∀ t ∈ ns, ConLeche.FrameRec (pureOps .verified) env₁ R.ctx R.st.ctorNfs.toList t.anc
        t.key.lvls t.key.ds t.grp) →
      GenWalkDerS mC R.g R.rd out.length (BlockDataS.ofRun m.M p₁ isorts).toLfp
        (genOutDc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd)
        (genOutMc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd)
        (genOutCvc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd) R.ctx p₁
        (p₁.formers.map (·.type)) ns
        (nlOwnS mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.ctx ns par) par ψ xs

end Run

/-- **THE POSITIVITY WALK'S NODE LISTS AT THE RUN** (`GenNodeListOpenS`, see the module
docstring), from the derived nodes' walked-field reading. -/
theorem genNodeListOpenS_of (hW : GenWalkDerRunS V) : GenNodeListOpenS V := by
  intro env env₁ block p p₁ isRec sortsss kinds nfs pos isorts nb out m hoff hcov hN hInd hAt
    hlps hClps hresM hresC hnd hndC hCtors hPos hsorts mC hagC hformC hctorC hLC hoffC hcovC R
    hex ψ xs hxs
  have hDB : (BlockDataS.ofRun m.M p₁ isorts).toLfp ∈ mC.lfpBlocks := by
    rw [hLC]; exact List.mem_cons_self
  obtain ⟨m₁, hag₁, hL₁, hoff₁, hcov₁⟩ :=
    blockFormers_agreeC m hoff hcov hInd hAt hlps hresM hnd isorts mC hagC hformC
  have hg := blockGenScoped m₁.wf mC.wf hInd hAt hlps hCtors hPos R
  -- the run's records
  have L := blockGenLink m hInd hAt hlps mC hagC hLC R hg
  have hC := genClsS_ok_run R mC hcovC hDB (fun c hc t hm => (L.mem c hc t hm).1)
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
  have hcls : ∀ c, c < out.length → (R.g.cls.getD (genClsOf R.rd c) default).member = none →
      TgtOutClsS mC (R.g.cls.getD (genClsOf R.rd c) default)
        (genOutDc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd c)
        (genOutMc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd c)
        (genOutCvc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd c) :=
    fun c hc hm => (O c hc hm).1
  -- the node list
  obtain ⟨ns, par, hok, hleaf, hF, hPP, hanc, hforest, hcoverR, hrec⟩ :=
    genNodeList_forest m₁.wf hInd hAt hlps hClps hCtors hPos mC hcovC R hg
  have hctx := (genRun_rootCtx R).1
  have hplace := genRun_nodePlaced_fit m hoff hcov hN hInd hAt hlps hresM hnd hCtors hPos isorts
    mC hagC hDB hoffC R ψ hxs hok hleaf hF
  have htv : ∀ b, 0 < b → b < ns.length + 1 →
      nlLiveS mC R.ctx (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g.nP ns ψ xs b →
      NodeKeyPlacedS mC.M ψ (ns.getD (b - 1) default) (nlValS mC R.ctx ns ψ xs b) :=
    fun b hb0 hbl _ => hplace _ (getD_mem_of_lt hb0 (by omega))
  obtain ⟨c0, hc0, hm0⟩ := hex
  have hfrT := genRun_nodeFrameTie_placed m hoff hcov hN hInd hAt hlps hresM hnd hCtors hPos mC
    hagC hoffC hcovC (BlockDataS.ofRun m.M p₁ isorts).toLfp
    (Dc := genOutDc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd)
    (mc := genOutMc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd)
    (cvc := genOutCvc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd) R
    (by omega) ψ hxs hF hok hleaf hplace
  have hbr := nodeBridgeS_run m hN hInd hAt hlps hresM hnd hCtors hPos mC hLC hcovC m₁ hag₁ hL₁
    hcov₁ R ψ hok hleaf
  obtain ⟨-, -, hfind, hnames, -, -⟩ :=
    genRun_walkFacts hN hInd hAt hlps hresM hnd hCtors hPos mC m₁ R
  have hcovS : ContCoverS m₁ R.ctx := contCoverS_of (hnames ▸ hcov₁) hfind fun n hn hm => by
    have : R.ctx.names.contains n = true := List.elem_eq_true_of_mem hm
    rw [this] at hn; exact Bool.noConfusion hn
  refine ⟨R.ctx, p₁, p₁.formers.map (·.type), ns,
    nlOwnS mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.ctx ns par, hF, hfrT,
    nodeListCoverS_of_reached hcoverR,
    nodeMonoTyS_run m hoff hN hInd hAt hlps hresM hnd hCtors hPos mC hagC hLC hcovC m₁ hag₁ hL₁
      hoff₁ hcov₁ R ψ hxs hok hleaf hF, htv, ?_⟩
  -- the root container arm
  have henv₁ : ∀ n, (env.find? n).isSome = true → (env₁.find? n).isSome = true := by
    obtain ⟨-, -, -, -, -, he⟩ := blockInds_keeps hInd
    intro n hn
    rw [he, ConLeche.Semantics.consBlockInds_find?_of_ne fun cv hcv hcn => ?_]
    · exact hn
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    have hfr := ConLeche.Semantics.checkBlockInds_fresh hInd ms.cvT (List.mem_map_of_mem hms)
    rw [(hAt ms hms).name, hcn] at hfr
    rw [hfr] at hn; exact nomatch hn
  have hagE : AgreeOn env m.M m₁.M := fun n hn => (hagC n hn).trans (hag₁ n (henv₁ n hn)).symm
  have hroot := genNodeLandRootOutS_run (par := par) m hoff hInd hAt hlps hClps hnd hCtors hPos m₁
    hagE hoff₁ hcov₁ mC hagC hDB R
    (genWalkSynOutS_run m hoff hcov hN hInd hAt hlps hClps hresM hnd hCtors hPos mC R) hcls
    (fun _ _ _ => rfl) (hctx ▸ hforest) (hctx ▸ hok) hxs (hctx ▸ hbr)
    (genRun_memberTrue m hInd hAt hlps mC hagC hDB R hg ψ hxs) (hctx ▸ htv)
  rw [← hctx] at hroot
  -- the derived-node arm
  have hder := genNodeLandDerS_of hcovC hF hcls (fun _ _ _ => rfl) hfrT hPP hanc
    (fun t ht k hk => (hok t ht).2.2.1 k hk)
    (fun b h0 hb => nodeGrpHolesS_of hoff₁ hcovS hDB hF hok hanc h0 hb (hbr b h0 hb)
      (htv b h0 (by omega)) _)
    (hW m hoff hcov hN hInd hAt hlps hClps hresM hresC hnd hndC hCtors hPos hsorts mC hagC hformC
      hctorC hLC hoffC hcovC R ⟨c0, hc0, hm0⟩ ψ xs hxs ns par hok hleaf hF hPP hanc hrec)
  exact genNodeFieldLandS_run m hoff hcov hN hInd hAt hlps hClps hresM hnd hCtors hPos mC hagC R hC
    hg L O B.memCtors hmaj hxs (genNodeFieldLandRestS_of hroot hder)

end ConLeche.Model
