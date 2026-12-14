module

public import ConLeche.Model.Inductives.GenNodeGrpHolesRun
public import ConLeche.Model.Inductives.GenNodeFamFit
import ConLeche.Model.Inductives.GenSplitRun
import ConLeche.Model.Inductives.GenSplit
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Model.Inductives.BlockRecs
import ConLeche.Model.Inductives.GenWalkSynRun
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.GenNodeFacts
import ConLeche.Model.Inductives.GenParamsLive
import ConLeche.Model.Inductives.BlockFormers
import ConLeche.Model.Inductives.BlockInstall
import ConLeche.Model.Inductives.BlockOff
import ConLeche.Model.Inductives.GenOutLive
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Semantics.Inductives.BlockConsFind
import ConLeche.Model.Inductives.NodeTrueVal

public section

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
theorem genWalkSynOutS_run (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hN : NatFacts env)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModel V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out) :
    GenWalkSynOut R env₁ p₁ kinds := by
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
theorem genNodeLandRootOutS_run (m : EnvModel V env) (hoff : OffBase env m.M)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (m₁ : EnvModel V env₁) (hag₁ : AgreeOn env m.M m₁.M) (hoff₁ : OffBase env₁ m₁.M)
    (hcov₁ : LfpCover m₁ p₁.memberNames)
    (mC : EnvModel V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hagC : AgreeOn env m.M mC.M)
    (hDB : (BlockData.ofRun m.M p₁ isorts).toLfp ∈ mC.lfpBlocks)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (hsynO : GenWalkSynOut R env₁ p₁ kinds)
    {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    (hcls : ∀ c, c < out.length → (genCi R.g R.rd c).member = none →
      TgtOutCls mC (genCi R.g R.rd c) (Dc c) (mc c) (cvc c))
    (hsel : ∀ c, c < out.length → (genCi R.g R.rd c).member = none →
      Dc c = lfpSel mC (BlockData.ofRun m.M p₁ isorts).toLfp (genCi R.g R.rd c).ind)
    {ns : List PosTree} (hforest : GenMemberForests env₁ p₁ kinds nfs (rootCtx p₁ env₁) ns)
    (hok : ∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ (rootCtx p₁ env₁) t)
    {par : Nat → Nat} {ψ : Name → Nat} {xs : List V}
    (hxs : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs)
    (hbr : ∀ b, 0 < b → b ≤ ns.length →
      NodeBridge m₁ mC (rootCtx p₁ env₁) (BlockData.ofRun m.M p₁ isorts).toLfp ns ψ b)
    (htrue : ∀ m', m' < (rootCtx p₁ env₁).names.length →
      nodeVal mC.M ψ (rootCtx p₁ env₁) [] xs ((rootCtx p₁ env₁).nP + m')
        = (BlockData.ofRun m.M p₁ isorts).toLfp.holeVal ψ (xs.take R.g.nP)
          ((BlockData.ofRun m.M p₁ isorts).toLfp.carrier ψ (xs.take R.g.nP)) m')
    (htv : ∀ b, 0 < b → b < ns.length + 1 →
      nlLive mC (rootCtx p₁ env₁) (BlockData.ofRun m.M p₁ isorts).toLfp R.g.nP ns ψ xs b →
      NodeKeyPlaced mC.M ψ (ns.getD (b - 1) default)
        (nlVal mC (rootCtx p₁ env₁) ns ψ xs b)) :
    GenNodeLandRootOut mC R.g R.rd out.length (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc cvc
      (rootCtx p₁ env₁) p₁ (p₁.formers.map (·.type)) ns
      (nlOwn mC (BlockData.ofRun m.M p₁ isorts).toLfp (rootCtx p₁ env₁) ns par) ψ xs := by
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
    have hk : (BlockData.ofRun m.M p₁ isorts).toLfp.k = p₁.k := rfl
    simpa [BlockShape.memberNames, hk, BlockShape.k] using h

/-- **The members' true values at the run** (`nodeValS_member_holeVal`): at a fit of the
generator's prefix, a member hole's true value is its hole value at the block's carrier. -/
theorem genRun_memberTrue (m : EnvModel V env)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    {envC : Env} (mC : EnvModel V envC) (hagC : AgreeOn env m.M mC.M)
    (hDB : (BlockData.ofRun m.M p₁ isorts).toLfp ∈ mC.lfpBlocks)
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p₁ nb pos block out)
    (hg : ConLeche.ClassGenScoped R.g) (ψ : Name → Nat) {xs : List V}
    (hfit : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs) :
    ∀ m', m' < (rootCtx p₁ env₁).names.length →
      nodeVal mC.M ψ (rootCtx p₁ env₁) [] xs ((rootCtx p₁ env₁).nP + m')
        = (BlockData.ofRun m.M p₁ isorts).toLfp.holeVal ψ (xs.take R.g.nP)
          ((BlockData.ofRun m.M p₁ isorts).toLfp.carrier ψ (xs.take R.g.nP)) m' := by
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
    have h2 : (BlockData.ofRun m.M p₁ isorts).toLfp.nP = p₁.nP := rfl
    omega
  have hnames : R.ctx.names = p₁.memberNames := by rw [hctx]; rfl
  rw [← hctxR] at ht ⊢
  have htk : t < p₁.k := by
    rw [hnames] at ht; simpa [BlockShape.memberNames, BlockShape.k] using ht
  rw [nodeValS_member_holeVal mC hDB ψ R.ctx [] xs hparR (hplen.trans hnP.symm) hxs ht htk
    (by rw [hnames]; rfl) (by rw [hctx]; rfl) (by rw [hnP, ← hgnP]; exact hps), hnP, ← hgnP]

end Run

end ConLeche.Model
