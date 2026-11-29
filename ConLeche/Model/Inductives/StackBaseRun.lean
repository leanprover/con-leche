module

public import ConLeche.Model.Inductives.BlockCtorsS
public import ConLeche.Model.Inductives.NodeTrueValS
public import ConLeche.Verify.Inductives.GenRecRun
public import ConLeche.Semantics.EvalClose
import ConLeche.Model.Inductives.BlockFormersS
import ConLeche.Model.Inductives.BlockHoleRead
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.Inductives.BlockInv
import ConLeche.Verify.Inductives.GenNodeFacts
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Model.Inductives.GenParamsLive
import ConLeche.Model.Inductives.TargetNodeRb

public section

/-!
# The base of the frame stacks, placed (task NOTERM, Gen bulk X1)

The canonical parameters and the member holes of the walk's context (member `0`'s opened
telescope and `nestHoles`) are placed at every hole frame of the block (`blockFrame` at a tuple
`X` of the block's tuple space: the parameters a fitting spine, each member hole its hole value
at `X`) — `basePlaced_holeFrame`, the leaf placement inside `fvarsOk_holeFrame`
(`BlockCtorsS.lean`), stated on its own.  The empty stack's TRUE valuation is the hole frame at
the carrier (`nodeValS_member_holeVal`), so the base of `StackPlacedS` holds there
(`stackBasePlacedS_of`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.SetTheory
open ConLeche.SetTheory.Tower (FitsS TeleS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape MemberShape NestCtx
  pureOps openPisAtFvars instPisWith ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

section Base

variable {env env₁ : Env} (m : EnvModelS V env) (m₁ : EnvModelS V env₁)
  {p : BlockShape} (isorts : List (List Level))

/-- **The walk context's parameters and member holes are placed at every hole frame** (see the
module docstring). -/
theorem basePlaced_holeFrame (hoff : OffBase env m.M) (hag₁ : AgreeOn env m.M m₁.M)
    (hchk : ∀ ms ∈ p.members, ConLeche.checkConstantVal (pureOps .verified) env ms.cvT = .ok ())
    (hbody : ∀ t, t < p.k → ∃ (s : Level) (bs : List Expr),
      (blkMem p t).cvT.type.stripPis (p.nP + (blkMem p t).nIdx) = some (bs, .sort s) ∧
      ∀ ψ : Name → Nat, s.eval ψ = p.resSort.eval ψ)
    (hparsFit : ∀ t, t < p.k → ∀ (ψ : Name → Nat) (ps : List V),
      FitsS ((BlockDataS.ofRun m.M p isorts).pars t ψ) ps ↔
        FitsS ((BlockDataS.ofRun m.M p isorts).params ψ) ps)
    (hk0 : 0 < p.k) {find? : Name → Option ConstantInfo} {fvsP holes : List Expr} {rest : Expr}
    (hop0 : openPisAtFvars p.nP (blkMem p 0).cvT.type 0 = some (fvsP, rest))
    (hholes : ConLeche.nestHoles (p.nestCtx fvsP find?) = some holes)
    (ψ : Name → Nat) {ps : List V}
    (hps : FitsS ((BlockDataS.ofRun m.M p isorts).params ψ) ps) {X : Nat → V}
    (hX : InTupleSpace ((BlockDataS.ofRun m.M p isorts).w ψ) (BlockDataS.ofRun m.M p isorts).k
      ((BlockDataS.ofRun m.M p isorts).toLfp.idx ψ ps) X) :
    ∀ x ∈ fvsP ++ holes, FvarsOk m₁.M ψ (blockFrame p.nP p.k ps
      ((BlockDataS.ofRun m.M p isorts).toLfp.holes ψ ps X) []) x := by
  have hcv0 : p.formers.head? = some (blkMem p 0).cvT := by
    rw [List.head?_eq_getElem?]
    simp only [BlockShape.formers, List.getElem?_map, blkMem_getElem? hk0, Option.map_some]
  generalize (blkMem p 0).cvT = cvTa0 at hop0 hcv0
  have hk : p.memberNames.length = p.k := by simp [BlockShape.memberNames, BlockShape.k]
  have hgr := fun ms (hms : ms ∈ p.members) => checked_graded m hoff (hchk ms hms)
  have hcl : ∀ ms ∈ p.members, ms.cvT.type.hasFvar = false ∧
      ms.cvT.type.looseBVarsBounded 0 = true := fun ms hms =>
    ⟨(hgr ms hms ψ).1, (hgr ms hms ψ).2.1⟩
  obtain ⟨hlenH, hvar, hbnd, hlf⟩ := walkCtx_syntax hcl hcv0 hop0 hholes
  -- member 0
  obtain ⟨ms0, hms0⟩ : ∃ ms0, p.members.head? = some ms0 := by
    cases h : p.members with
    | nil => simp [BlockShape.formers, h] at hcv0
    | cons a _ => exact ⟨a, rfl⟩
  have hcv0' : ms0.cvT = cvTa0 := by
    simp [BlockShape.formers, hms0] at hcv0; exact hcv0
  subst hcv0'
  have hb0 : blkMem p 0 = ms0 := blkMem_of_getElem? (by rwa [List.head?_eq_getElem?] at hms0)
  have hms0m : ms0 ∈ p.members := List.mem_of_mem_head? hms0
  obtain ⟨hf0, hbb0, hr0, -, hwd0⟩ := hgr ms0 hms0m ψ
  have hs0 : (ms0.cvT.type.stripPis p.nP).isSome = true := by
    obtain ⟨_, _, hst, -⟩ := hbody 0 hk0
    have : ((blkMem p 0).cvT.type.stripPis (p.nP + (blkMem p 0).nIdx)).isSome = true := by
      rw [hst]; rfl
    rw [hb0] at this
    exact (stripPis_add_isSome _ _ this).1
  have hfit0 : FitsS (evalTele m₁.M ψ σ₀ p.nP ρ₀ ms0.cvT.type) ps := by
    rw [← evalTele_congr_M hag₁ _ _ hr0]
    have : (BlockDataS.ofRun m.M p isorts).params ψ =
        evalTele m.M ψ σ₀ p.nP ρ₀ ms0.cvT.type := by
      show teleS m.M ψ p.nP (blkMem p 0).cvT.type = _
      rw [hb0]
    rw [← this]; exact hps
  have hwd0₁ : WellDenoted m₁.M ψ σ₀ ρ₀ ms0.cvT.type := (WD_congr_M hag₁ _ hr0).mp hwd0.1
  -- the frames
  have hσp : ∀ l, l < p.nP → blockFrame p.nP p.k ps
      ((BlockDataS.ofRun m.M p isorts).toLfp.holes ψ ps X) [] l = ps.getD l empty := by
    intro l hl; unfold blockFrame; simp [hl]
  obtain ⟨hPar, -⟩ := open_at_fit hop0 hf0 hbb0 hs0 hwd0₁ hfit0 hσp
  have hplace : ∀ x ∈ fvsP ++ holes, FvarsOk m₁.M ψ (blockFrame p.nP p.k ps
      ((BlockDataS.ofRun m.M p isorts).toLfp.holes ψ ps X) []) x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hPar x hx
    obtain ⟨i, cv, ty', hcvi, hty, rfl⟩ := ConLeche.nestHoles_mem hholes x hx
    have hcvi' : (p.members.map (·.cvT))[i]? = some cv := hcvi
    rw [List.getElem?_map] at hcvi'
    obtain ⟨ms, hmsi, rfl⟩ := Option.map_eq_some_iff.mp hcvi'
    have hi : i < p.k := (List.getElem?_eq_some_iff.mp hmsi).1
    have hbi : blkMem p i = ms := blkMem_of_getElem? hmsi
    have hmsm : ms ∈ p.members := List.mem_of_getElem? hmsi
    obtain ⟨hft, hbt, hrt, -, hwdt⟩ := hgr ms hmsm ψ
    have hst : (ms.cvT.type.stripPis p.nP).isSome = true := by
      obtain ⟨_, _, hst, -⟩ := hbody i hi
      have : ((blkMem p i).cvT.type.stripPis (p.nP + (blkMem p i).nIdx)).isSome = true := by
        rw [hst]; rfl
      rw [hbi] at this
      exact (stripPis_add_isSome _ _ this).1
    have hfitt : FitsS (evalTele m₁.M ψ σ₀ p.nP ρ₀ ms.cvT.type) ps := by
      rw [← evalTele_congr_M hag₁ _ _ hrt]
      have h := (hparsFit i hi ψ ps).mpr hps
      have : (BlockDataS.ofRun m.M p isorts).pars i ψ =
          evalTele m.M ψ σ₀ p.nP ρ₀ ms.cvT.type := by
        show teleS m.M ψ p.nP (blkMem p i).cvT.type = _
        rw [hbi]
      rwa [this] at h
    have hwdt₁ : WellDenoted m₁.M ψ σ₀ ρ₀ ms.cvT.type := (WD_congr_M hag₁ _ hrt).mp hwdt.1
    have hTy := holeTy_eval m m₁ isorts hag₁ hbody (fun t ht => by
      exact (hgr _ (blkMem_mem ht) ψ).2.2.1) hi ψ ps
    rw [hbi] at hTy
    refine fvarsOk_hole hop0 hf0 hbb0 hs0 hwd0₁ hfit0 hσp hft hbt hst hwdt₁ hfitt hty ?_ ⟨?_, ?_⟩
    · rw [show (p.nestCtx fvsP find?).nP = p.nP from rfl, hTy,
        blockFrame_hole (by omega) (by omega), Nat.add_sub_cancel_left,
        LfpDatumS.holes_getD hi]
      exact LfpDatumS.holeVal_mem (Nat.le_refl _) hX.toU hi
    · exact WD_piBody_of_fit p.nP hst hwdt₁ hfitt
    · rw [hTy]; exact IsTy_piTele _ fun _ _ => IsTy_univ _
  exact hplace

end Base

section Run

variable {env env₁ : Env} {block : List ConstantInfo} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))} {kinds : List (List (List ConLeche.NestFieldKind))}
  {nfs : List (List Expr)} {pos : ConLeche.NestState} {nb : Bool}
  {out : List (ConstantVal × ConLeche.TargetMajor × List Expr)} {envC : Env}

/-- **The base of the frame stacks at the run's true valuation** (`StackBasePlacedS` at the
walk's context and the list's model `mC`): at every fit of the generator's prefix, the empty
stack's true valuation is the hole frame at the carrier (the parameters the prefix's first
values, each member hole its former applied to them, `nodeValS_member_holeVal`), where the
parameters and the member holes are placed (`basePlaced_holeFrame`). -/
theorem stackBasePlacedS_run (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) (isorts : List (List Level))
    (mC : EnvModelS V envC) (hagC : AgreeOn env m.M mC.M)
    (hDB : (BlockDataS.ofRun m.M p₁ isorts).toLfp ∈ mC.lfpBlocks)
    (R : ConLeche.GenRecRun .verified (ConLeche.mkFEnv env₁) env₁ (ConLeche.mkFEnv envC) p₁ nb
      pos block out)
    (hg : ConLeche.ClassGenScoped R.g) (ψ : Name → Nat) {xs : List V}
    (hfit : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs) :
    StackBasePlacedS mC.M mC.M ψ R.ctx xs := by
  have h0 : 0 < p₁.k := R.hk
  have hF0 := blockFormer_facts hInd hAt hlps h0
  have hps := genParamsLive_member R hg m.M mC.M hagC hF0.1 hF0.2.1 isorts ψ xs hfit
  obtain ⟨cv0, rest, hh0, hop, hctx, -⟩ := ConLeche.genRun_ctx R
  have hcv0 : cv0 = (blkMem p₁ 0).cvT := by
    simp only [ConLeche.BlockShape.formers, List.head?_map, Option.map_eq_some_iff] at hh0
    obtain ⟨ms, hms, rfl⟩ := hh0
    simp only [blkMem]
    cases hm : p₁.members with
    | nil => rw [hm] at hms; exact nomatch hms
    | cons a as => rw [hm] at hms; simp at hms; subst hms; rfl
  subst hcv0
  have hkeep := blockInds_keeps hInd
  have hchk : ∀ ms ∈ p₁.members,
      ConLeche.checkConstantVal (pureOps .verified) env ms.cvT = .ok () :=
    fun ms hms => ConLeche.checkBlockInds_checked hInd ms (hkeep.1 ▸ hms)
  have hbody : ∀ t, t < p₁.k → ∃ (s : Level) (bs : List Expr),
      (blkMem p₁ t).cvT.type.stripPis (p₁.nP + (blkMem p₁ t).nIdx) = some (bs, .sort s) ∧
      ∀ ψ : Name → Nat, s.eval ψ = p₁.resSort.eval ψ := fun t ht => by
    obtain ⟨s, -, ⟨bs, hst⟩, hs⟩ := blockFormer_run hInd ht
    exact ⟨s, bs, hst, hs⟩
  have hparsFit := blockFormers_parsFit m hoff hInd hAt isorts
  have hparR : ∀ (i : Nat) (x : Expr), R.ctx.params[i]? = some x → ∃ ty, x = .fvar i ty :=
    fun i x h => (hg.params i x h).imp fun _ h => h.1
  have hplen := R.ctx_params_length.1
  intro hs hhs x hx
  rw [hctx] at hhs hx hparR hplen ⊢
  have hcl : ∀ ms ∈ p₁.members, ms.cvT.type.hasFvar = false ∧
      ms.cvT.type.looseBVarsBounded 0 = true := fun ms hms => by
    obtain ⟨hf, hb, -⟩ := (checked_graded m hoff (hchk ms hms) ψ)
    exact ⟨hf, hb⟩
  have hcvh : p₁.formers.head? = some (blkMem p₁ 0).cvT := by
    rw [List.head?_eq_getElem?]
    simp only [BlockShape.formers, List.getElem?_map, blkMem_getElem? h0, Option.map_some]
  obtain ⟨hlenH, hvar, hbnd, hlf⟩ := walkCtx_syntax hcl hcvh hop hhs
  have hkN : (BlockDataS.ofRun m.M p₁ isorts).toLfp.k ≤ (BlockDataS.ofRun m.M p₁ isorts).toLfp.N :=
    (mC.lfp_ok _ hDB).1.kN
  have hX : InTupleSpace ((BlockDataS.ofRun m.M p₁ isorts).w ψ) (BlockDataS.ofRun m.M p₁ isorts).k
      ((BlockDataS.ofRun m.M p₁ isorts).toLfp.idx ψ (xs.take R.g.nP))
      ((BlockDataS.ofRun m.M p₁ isorts).toLfp.carrier ψ (xs.take R.g.nP)) :=
    fun i hi => lfpTuple_mem _ _ _ _ i (Nat.lt_of_lt_of_le hi hkN)
  have hplace := basePlaced_holeFrame m mC isorts hoff hagC hchk hbody hparsFit h0 hop hhs ψ hps
    hX x hx
  have hxs : p₁.nP ≤ xs.length := by
    have := hps.length_eq; simp only [List.length_take] at this
    have h2 : (BlockDataS.ofRun m.M p₁ isorts).toLfp.nP = p₁.nP := rfl
    have h3 : R.g.nP = p₁.nP := rfl
    omega
  have hag : ∀ l, l < p₁.nP + p₁.k → blockFrame p₁.nP p₁.k (xs.take R.g.nP)
      ((BlockDataS.ofRun m.M p₁ isorts).toLfp.holes ψ (xs.take R.g.nP)
        ((BlockDataS.ofRun m.M p₁ isorts).toLfp.carrier ψ (xs.take R.g.nP))) [] l =
      nodeValS mC.M ψ (p₁.nestCtx (R.ctx.params) env₁.find?) [] xs l := by
    intro l hl
    have hnP : R.g.nP = p₁.nP := rfl
    by_cases hlp : l < p₁.nP
    · have h1 : nodeValS mC.M ψ (p₁.nestCtx (R.ctx.params) env₁.find?) [] xs l = xs.getD l empty := by
        unfold nodeValS replVal
        rw [nestHoleImg_none_of_lt (ctx := p₁.nestCtx (R.ctx.params) env₁.find?) hlp []]
        rfl
      rw [h1]
      unfold blockFrame
      simp [hlp, hnP, List.getD_eq_getElem?_getD]
    · obtain ⟨i, rfl⟩ : ∃ i, l = p₁.nP + i := ⟨l - p₁.nP, by omega⟩
      have hi : i < p₁.k := by omega
      have hb : blockFrame p₁.nP p₁.k (xs.take R.g.nP)
          ((BlockDataS.ofRun m.M p₁ isorts).toLfp.holes ψ (xs.take R.g.nP)
            ((BlockDataS.ofRun m.M p₁ isorts).toLfp.carrier ψ (xs.take R.g.nP))) [] (p₁.nP + i) =
          (BlockDataS.ofRun m.M p₁ isorts).toLfp.holeVal ψ (xs.take R.g.nP)
            ((BlockDataS.ofRun m.M p₁ isorts).toLfp.carrier ψ (xs.take R.g.nP)) i := by
        unfold blockFrame
        rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
        exact LfpDatumS.holes_getD hi _
      rw [hb]
      exact (nodeValS_member_holeVal mC hDB ψ _ [] xs hparR hplen hxs
        (by simpa [BlockShape.nestCtx, BlockShape.memberNames, BlockShape.k] using hi) hi rfl rfl
        hps).symm
  have hhi : (p₁.nestCtx R.ctx.params env₁.find?).hiAt 0 = p₁.nP + p₁.k := by
    simp [NestCtx.hiAt, BlockShape.nestCtx, BlockShape.memberNames, BlockShape.k]
  refine ⟨hhi ▸ (hvar x hx).1, fun l hl => by simpa [Expr.fvarTypeD] using hbnd _ (hlf x hx l hl),
    FvarsOk.congr_σS hag (hvar x hx).1 hplace⟩

end Run

end ConLeche.Model
