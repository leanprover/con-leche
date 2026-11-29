module

public import ConLeche.Model.Inductives.GenNodeFamFit
public import ConLeche.Model.Inductives.NodeTrueValS
public import ConLeche.Model.Inductives.StackBaseRun
import ConLeche.Model.Inductives.ContHoleTyS
import ConLeche.Model.Inductives.GenOutLive
import ConLeche.Model.Inductives.RunEnv
import ConLeche.Model.Inductives.BlockFormersS
import ConLeche.Model.Inductives.BlockTablesS
import ConLeche.Model.Capstone
import ConLeche.Verify.Inductives.NestContInv
import ConLeche.Verify.Inductives.GenNodeFacts
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.EnvExt
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# The listed nodes' keys placed at their true valuations, at the run (task NOTERM, Gen bulk X1)

`genRun_nodePlaced`: at the block install's run, every node of a list of walk nodes whose
stacks provide their keys' leaves (`NodeLeafOk`, `genNodeList_forest`) has its key's leaves
placed at its true valuation in the constructors' model `mC` (`NodeKeyPlacedS`, what the
frame tie `genRun_nodeFrameTie_placed` and the admissible frames' `top` (`htv`) read), from the
BASE of the stacks (`StackBasePlacedS`: the canonical parameters and the member holes placed at
the empty stack's true valuation).  The stacks are checked at the formers' environment `env₁`;
the frame-hole step (`frameHole_mem_of`) reads their checks at the constructors' environment
across the extension (`familyTelescope_ext`, `checkSpineAt_ext`: the key's parameters and the
telescope resolve at `env₁`, `stackLeaf_good`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape TargetMajor
  GenRecRun NestCtx NestHole NestFieldKind PosTree PosNodeOk pureOps mkFEnv ρ₀)
open ConLeche.Verify (Res EnvExt StoredFacts res_inst)

universe w

variable {V : Type w} [SetTheory V]

variable {env env₁ : Env} {block : List ConstantInfo} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
  {nfs : List (List Expr)} {pos : ConLeche.NestState} {nb : Bool}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **The listed nodes' keys placed at their true valuations, at the run** (see the module
docstring). -/
theorem genRun_nodePlaced (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hcov : LfpCover m []) (hN : NatFacts env)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModelS V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hoffC : OffBase (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC.M)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (ψ : Name → Nat) (xs : List V) {ns : List PosTree}
    (hok : ∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ R.ctx t)
    (hleaf : ∀ t ∈ ns, ConLeche.NodeLeafOk (pureOps .verified) env₁ R.ctx t)
    (hF : NodeListFactsS mC R.ctx ns)
    (hbase : StackBasePlacedS mC.M mC.M ψ R.ctx xs) :
    ∀ t ∈ ns, NodeKeyPlacedS mC.M ψ t (nodeValS mC.M ψ R.ctx t.occ xs) := by
  obtain ⟨m₁, -, -, -, -, -⟩ := blockFormers_dummy m hoff hcov hInd hAt hresM hnd
  have hg := blockGenScoped m₁.wf mC.wf hInd hAt hlps hCtors hPos R
  have hS₁ : StoredFacts env₁ := EnvModelS.storedFacts m₁ (natFacts_formers hN hInd hAt hresM)
  have hx : EnvExt env₁ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) :=
    envExt_blockCtors hS₁ hCtors
  have hx₁ : EnvExt env₁ env₁ := ⟨fun _ _ h => h, fun _ _ => rfl, hS₁⟩
  obtain ⟨-, -, -, -, hctx, -⟩ := ConLeche.genRun_ctx R
  have hfindR : R.ctx.find? = env₁.find? := by rw [hctx]; rfl
  have hbaseR := genRun_baseLeaves R hg (blockFormers_scB hInd hAt hlps)
    (blockFormers_res hInd hAt hlps hnd)
  intro t ht
  obtain ⟨-, -, -, -, hdsS, hanc⟩ := hok t ht
  have hanc' : t.anc = t.occ ∨ t.anc = [] := by
    rcases hanc with ⟨he, -⟩ | ⟨he, -⟩
    · exact Or.inl he
    · exact Or.inr he
  have hscA : ConLeche.ProgScB R.ctx t.anc := by
    rcases hanc' with he | he
    · rw [he]; exact hF.sc t ht
    · rw [he]; trivial
  have hdsW : ∀ a ∈ t.key.ds, Expr.WScoped (R.ctx.hiAt t.anc.length) a := by
    intro a ha
    rcases hanc with ⟨he, -⟩ | ⟨he, hw⟩
    · rw [he]; exact (hdsS a ha).1
    · rw [he]; exact (hw a ha).2
  have hStk := (hleaf t ht).1
  refine nodeKeyPlacedS_of_stack (hleaf t ht) hanc' hdsW ?_
  refine stackPlacedS_gen hS₁.wf (fun n => by rw [hfindR]) hF.par hscA hStk hbase
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) ?_
  intro j hk hj nI cty hnI hkty hfr σ hσ
  obtain ⟨-, -, -, hdsL⟩ := hStk j hk hj
  obtain ⟨cvC, capsC, tyC, hfC0, hfam₁, hFI⟩ := ConLeche.nestInstType_inv hnI
  have hfI₁ : env₁.find? hk.key.cname = some (.indInfo cvC capsC) := by
    rw [← hfindR]; exact hfC0
  have hfC := hx.find _ _ hfI₁
  have hr : Res env₁ cvC.type := (hS₁.wf.consts _ (ConLeche.Env.find?_mem hfI₁)).2.2.1
  have hfamC := (familyTelescope_ext hx capsC hr).trans hfam₁
  obtain ⟨tyC', hfam', hsp₁⟩ := familyKeyCheck_invS hfC0 hkty
  rw [hfam₁] at hfam'
  obtain rfl : tyC = tyC' := Except.ok.inj hfam'
  have certs₁ := checkSpineAt_certsS hsp₁
  have hgood : ∀ a ∈ hk.key.ds, ∀ l ∈ a.fvarLeaves, Res env₁ l.2 := fun a ha l hl =>
    (stackLeaf_good hS₁ hfindR hbaseR hStk l ((hdsL a ha).2.2 l hl)).1
  have hdsR : ∀ a ∈ hk.key.ds, Res env₁ a := fun a ha => by
    obtain ⟨ta, hta⟩ := CertsF.infer certs₁ a ha
    exact res_of_rnf (Infer.rnf hta rfl) fun l hl => hgood a ha l hl
  have hRT : Res env₁ (tyC.instantiateLevelParams cvC.levelParams hk.key.lvls) :=
    res_inst _ _ (familyTelescope_res hx₁ hr hfam₁)
  have hspC := (checkSpineAt_ext hx _ _ hRT hdsR).trans hsp₁
  have h := frameHole_mem_of mC hoffC hfC hfamC hFI hspC hfr hσ
  exact ⟨h.1, h.2.1⟩

/-- **The listed nodes' keys placed at their true valuations, at every fit of the generator's
prefix** (`genRun_nodePlaced` at the base `stackBasePlacedS_run`): the form the frame tie
(`genRun_nodeFrameTie_placed`'s `hplace`) and the admissible frames' `top` (`htv`) read. -/
theorem genRun_nodePlaced_fit (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hcov : LfpCover m []) (hN : NatFacts env)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (isorts : List (List Level))
    (mC : EnvModelS V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hagC : AgreeOn env m.M mC.M)
    (hDB : (BlockDataS.ofRun m.M p₁ isorts).toLfp ∈ mC.lfpBlocks)
    (hoffC : OffBase (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC.M)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (ψ : Name → Nat) {xs : List V} (hfit : FitsS (openTele mC.M ψ ρ₀ ConLeche.σ₀ 0 R.g.pre) xs)
    {ns : List PosTree}
    (hok : ∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ R.ctx t)
    (hleaf : ∀ t ∈ ns, ConLeche.NodeLeafOk (pureOps .verified) env₁ R.ctx t)
    (hF : NodeListFactsS mC R.ctx ns) :
    ∀ t ∈ ns, NodeKeyPlacedS mC.M ψ t (nodeValS mC.M ψ R.ctx t.occ xs) := by
  obtain ⟨m₁, -, -, -, -, -⟩ := blockFormers_dummy m hoff hcov hInd hAt hresM hnd
  have hg := blockGenScoped m₁.wf mC.wf hInd hAt hlps hCtors hPos R
  exact genRun_nodePlaced m hoff hcov hN hInd hAt hlps hresM hnd hCtors hPos mC hoffC R ψ xs hok
    hleaf hF (stackBasePlacedS_run m hoff hInd hAt hlps isorts mC hagC hDB R hg ψ hfit)

end ConLeche.Model
