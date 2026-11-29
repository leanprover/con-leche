module

public import ConLeche.Model.Inductives.BlockTablesS
public import ConLeche.Model.Inductives.BlockGapsS
public import ConLeche.Model.Inductives.ContCoverS
public import ConLeche.Model.Inductives.ContAccS
import ConLeche.Model.Inductives.BlockEvalKitS
import ConLeche.Verify.BridgeWfImp
import ConLeche.Verify.Inductives.BlockInv

public section

/-!
# The uniform block step on values (task NOTERM, L5 Block install, sub-lane S)

The field `IndTierS.install` of `Model/Fold.lean` (`blockInstallS`): a checked uniform block,
read stage by stage off its run (`BlockRun`, `DeclBlockRun`), at a model `m` of the pre-block
environment valued as the base off its stored names:

* **the constructors' stage** (`blockCtorsStageS`): the dummy model `m₁` of the formers'
  environment (`blockFormers_dummy`), the clause's obligations at the run's datum
  `BlockDataS.ofRun m.M p₁ isorts` (the formers' `hidxOk`, `hparsFit`; the accessibility at the
  nested kit, `ofRun_fitAcc`; the constructors' `hresIdxFit`, `hfieldsOk` through the walk's
  outputs `rootOutS_of_run`; the level locality), the fields at a `Prop`-valued instance
  (`hfieldsZ`, `fieldsZ_of_run`) and the real model at the constructors' environment
  (`blockCtors_model`).

The container kit's frame rule (`FrameReadS`, sub-lane N) is the step's premise `hread`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal IndCaps BlockShape MemberShape
  NestFieldKind ProjTable σ₀ ρ₀ pureOps)

universe w

variable {V : Type w} [SetTheory V]

/-- **The nested frame rule's reading half at every model valued as the base off its stored
names** (sub-lane N's `frameReadS_of`; a premise of the block step until it lands). -/
@[expose] def FrameReadAllS (V : Type w) [SetTheory V] : Prop :=
  ∀ {env : Env} (m : EnvModelS V env), OffBase env m.M →
    ∀ (φ : Name → Nat) (w : Nat) (ctx : ConLeche.NestCtx), FrameReadS m φ w ctx

section Ctors

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
  {nfs : List (List Expr)} {pos : ConLeche.NestState} {isorts : List (List Level)}

omit [SetTheory V] in
/-- **What the run gives of the member constructors' syntax** (`RootRunS`), at the formers'
environment. -/
theorem rootRunS_of (hwf₁ : ConLeche.EnvWF env₁)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos) :
    RootRunS env₁ p₁ kinds nfs pos := by
  obtain ⟨hm, -, hlpsEq, -, -, -⟩ := blockInds_keeps hInd
  have hallC : p₁.allCtors = p.allCtors := by unfold BlockShape.allCtors; rw [hm]
  have hmem : ∀ ms ∈ p₁.members, ∃ c, c < p₁.k ∧ blkMem p₁ c = ms := by
    intro ms hms
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hms
    exact ⟨c, hc, Option.some.inj ((blkMem_getElem? hc).symm.trans (List.getElem?_eq_getElem hc))⟩
  refine ⟨hwf₁, hPos, fun ms hms => ?_, fun ms hms => ?_, fun c hc j hj => ?_, fun c hc j hj => ?_,
    fun c hc j hj => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := hmem ms hms
    exact (blockFormer_facts hInd hAt hlps hc).2.1
  · obtain ⟨c, hc, rfl⟩ := hmem ms hms
    exact (blockFormer_facts hInd hAt hlps hc).2.2.1
  · exact (ConLeche.checkConstantVal_typeWF (ctorRun_at hCtors hc hj).1).1
  · exact (ConLeche.checkConstantVal_typeWF (ctorRun_at hCtors hc hj).1).2.2.2
  · rw [hlpsEq]; exact hClps _ (hallC ▸ blkCtor_mem_allCtors hc hj)

omit [SetTheory V] in
/-- **The constructors' crest facts** (`blockCtors_model`'s `hcrest`), from the run. -/
theorem blockCrest_facts
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hrun : RootRunS env₁ p₁ kinds nfs pos) (hnd : p₁.memberNames.Nodup) :
    ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∃ ty : Expr,
      ConLeche.nestCanonCrest p₁.memberNames (p₁.lps.map .param) p₁.nP (blkCtor p₁ c j).1.type
          = some (blkCrest p₁ c j) ∧
      (blkCrest p₁ c j).nestOcc p₁.memberNames 0 0 = false ∧
      ((blkCrest p₁ c j).stripPis (blkCtor p₁ c j).2).isSome = true ∧
      piBody (blkCtor p₁ c j).2 (blkCrest p₁ c j)
        = Expr.mkAppN (.fvar (p₁.nP + c) ty) (blkIdxArgs p₁ c j) ∧
      (blkCrest p₁ c j).constsResolve env₁ = true ∧
      ∀ a ∈ blkIdxArgs p₁ c j, a.constsResolve env₁ = true := by
  intro c hc j hj
  obtain ⟨A, ty, hA, hcr, hocc, hst, hhd, -, -⟩ := rootCtor_facts hCtors hrun hnd hc hj
  have hres : (blkCrest p₁ c j).constsResolve env₁ = true := by
    obtain ⟨hcc, -⟩ := ctorRun_at hCtors hc hj
    obtain ⟨-, -, -, -, -, -, -, hr, -⟩ := ConLeche.checkConstantVal_inv hcc
    rw [hcr]; exact nestCanonCrest_constsResolve hr hA
  refine ⟨ty, by rw [hcr]; exact hA, by rw [hcr]; exact hocc, by rw [hcr]; exact hst, ?_, hres,
    fun a ha => constsResolve_getAppArgs _ (piBody_constsResolve _ hres) a ha⟩
  unfold blkIdxArgs
  rw [hcr, ← hhd, Expr.mkAppN_getApp]

/-- **The constructors' stage of the block step** (see the module docstring): the dummy model
of the formers' environment, the obligations at the run's datum and the real model at the
constructors' environment. -/
theorem blockCtorsStageS (hread : FrameReadAllS V)
    (m : EnvModelS V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hresC : ∀ c ∈ p.allCtors, ConLeche.reservedBasisNames.contains c.1.name = false)
    (hnd : p.memberNames.Nodup) (hndC : (p.allCtors.map (·.1.name)).Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (hsorts : ConLeche.BlockIdxSortsRun .verified env₁ p₁ p₁.members isorts) :
    (BlockDataS.ofRun m.M p₁ isorts).LvLocal ∧
    (∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∃ ty : Expr,
      ConLeche.nestCanonCrest p₁.memberNames (p₁.lps.map .param) p₁.nP (blkCtor p₁ c j).1.type
          = some (blkCrest p₁ c j) ∧
      (blkCrest p₁ c j).nestOcc p₁.memberNames 0 0 = false ∧
      ((blkCrest p₁ c j).stripPis (blkCtor p₁ c j).2).isSome = true ∧
      piBody (blkCtor p₁ c j).2 (blkCrest p₁ c j)
        = Expr.mkAppN (.fvar (p₁.nP + c) ty) (blkIdxArgs p₁ c j) ∧
      (blkCrest p₁ c j).constsResolve env₁ = true ∧
      ∀ a ∈ blkIdxArgs p₁ c j, a.constsResolve env₁ = true) ∧
    (∀ (ψ : Name → Nat) (ps : List V),
      FitsS ((BlockDataS.ofRun m.M p₁ isorts).params ψ) ps →
      (BlockDataS.ofRun m.M p₁ isorts).w ψ = 0 → p₁.isProp = false →
      ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length →
        TeleIn 0 ((BlockDataS.ofRun m.M p₁ isorts).fields ψ c j ps
          ((BlockDataS.ofRun m.M p₁ isorts).toLfp.holes ψ ps
            ((BlockDataS.ofRun m.M p₁ isorts).toLfp.carrier ψ ps)))) ∧
    ∃ mC : EnvModelS V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁),
      AgreeOn env m.M mC.M ∧
      (∀ c, c < p₁.k →
        mC.M (blkMem p₁ c).cvT.name = (BlockDataS.ofRun m.M p₁ isorts).formerLeaf c) ∧
      (∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∀ vals : List Nat,
        vals.length = p₁.lps.length →
        mC.M (blkCtor p₁ c j).1.name vals = (BlockDataS.ofRun m.M p₁ isorts).ctorLeaf c j vals) ∧
      (∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∀ ψ : Name → Nat,
        TeleEq (teleS mC.M ψ p₁.nP (blkCtor p₁ c j).1.type)
          ((BlockDataS.ofRun m.M p₁ isorts).params ψ)) ∧
      mC.lfpBlocks = (BlockDataS.ofRun m.M p₁ isorts).toLfp :: m.lfpBlocks ∧
      OffBase (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC.M ∧ LfpCover mC [] := by
  obtain ⟨hm, -, hlpsEq, hnm, -, -⟩ := blockInds_keeps hInd
  have hallC : p₁.allCtors = p.allCtors := by unfold BlockShape.allCtors; rw [hm]
  have hnd₁ : p₁.memberNames.Nodup := by rw [hnm]; exact hnd
  -- the dummy model of the formers' environment
  obtain ⟨m₁, hag₁, -, hoff₁, hcov₁, -⟩ := blockFormers_dummy m hoff hcov hInd hAt hresM hnd
  have hrun := rootRunS_of m₁.wf hInd hAt hlps hClps hCtors hPos
  -- the nested kit: its frame rule is `hread`, its coverage the dummy model's
  let K : ∀ ψ : Name → Nat, ContAccKitS m₁.M ψ (p₁.resSort.eval ψ) (rootCtx p₁ env₁) env₁ :=
    fun ψ => ContAccKitS.nested m₁ ψ (p₁.resSort.eval ψ) (rootCtx p₁ env₁)
      (frameStepS_of (hread m₁ hoff₁ ψ _ _))
  have hK : ∀ (ψ : Name → Nat) (c : Nat), c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length →
      (∃ k ∈ (kinds.getD c []).getD j [], k.flat = false) → (K ψ).ok :=
    fun ψ _ _ _ _ _ =>
      (show ContOkS m₁ ψ (p₁.resSort.eval ψ) (rootCtx p₁ env₁) from ⟨rootCtx_contCoverS hcov₁, rfl⟩)
  have hout := rootOutS_of_run m₁ hoff₁ hrun K hK
  have hC := rootReads_of_run m hoff m₁ hag₁ hoff₁ isorts hInd hAt hCtors hrun hnd₁ hout
  -- the level locality
  have hlpsC : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length →
      (blkCtor p₁ c j).1.levelParams = p₁.lps := hrun.ctorLps
  obtain ⟨hCl, hIl⟩ := crests_lvLocal hCtors hlpsC
  have hloc := blockFormers_lvLocal (V := V) m.M isorts hInd hlps hCl hIl
  have hcrest := blockCrest_facts hCtors hrun hnd₁
  refine ⟨hloc, hcrest, fun ψ ps hps hw hprop c hc j hj => ?_, ?_⟩
  · have hisP : (Level.isEquiv p₁.resSort .zero == some true) = false := by
      rw [← blockInds_isProp hInd]; exact hprop
    have h := fieldsZ_of_run m hoff m₁ hag₁ hoff₁ isorts hInd hAt hCtors hrun hnd₁ hout hisP ψ ps
      hps c hc j hj
    rwa [hw] at h
  exact blockCtors_model m hoff hcov hInd hAt hlps hClps hresM hresC hnd hndC hCtors isorts hloc
    (blockFormers_idxOk m hoff hInd hAt hlps hsorts m₁ hag₁ hoff₁)
    (ofRun_fitAcc m.M m₁ hoff₁ isorts hrun K hK hC)
    (resIdxFit_of_run m hoff m₁ hag₁ hoff₁ isorts hInd hAt hCtors hrun hnd₁ hout)
    (fieldsOk_of_run m hoff m₁ hag₁ hoff₁ isorts hInd hAt hCtors hrun hnd₁ hout) hcrest

end Ctors

end ConLeche.Model
