module

import ConLeche.Verify.Inductives.BlockAccept
import ConLeche.Verify.Inductives.BlockRunView
public import ConLeche.Model.Inductives.BlockStep
import ConLeche.Unique.Ctor
public import ConLeche.Unique.RunSig
import ConLeche.Model.Inductives.CtorCrest
import ConLeche.Model.Inductives.BlockCtors
import ConLeche.Model.Inductives.BlockOff
import ConLeche.Model.Inductives.BlockCtorsStage
import ConLeche.Model.Inductives.BlockGaps
import ConLeche.Model.Inductives.ContAcc
import ConLeche.Model.Inductives.ContCover
import ConLeche.Model.Inductives.ContFrameRead
import ConLeche.Model.Inductives.GenWalkRun
import ConLeche.Model.Inductives.GenWalkDerRes
import ConLeche.Model.Inductives.GenWalkSynRun
import ConLeche.Model.Inductives.BlockRecs
import ConLeche.Model.Inductives.BlockAcc
import ConLeche.Verify.EnvExt
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# Declared = walked, in a model of the block's clauses (task #643, handover 5′(e′))

A constructor's declared field telescope, read in a model `M'` at fitting parameters, is its
canonical crest read with the holes valued by `M'`'s formers at the parameters (`hsOf`):
`ctorTy_crest`, the stored type's whole member applications replaced by the holes
(`eval_replaceApps`, as `ctor_reads_carrier` does at the carrier).  The walk's crest is a
graded type at the frame of those holes (`crest_frameDomAt`: `crest_frameDom` at one frame
whose holes are members of their types, which a model's formers are), so the root walk's
outputs read there as the crest's opened domains (`rootOut_at`: `RootOut` at a model of the
formers' environment, `outTele_flat`, `chainS_blockFrame`).
-/

namespace ConLeche.Unique

open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq TeleEq_cons teleNth)
open ConLeche (Env Expr Name Level ConstantInfo BlockShape TargetMajor ClassGen ClassCtor σ₀ ρ₀
  pureOps mkFEnv nestPhs nestCanonSub nestCanonCrest BVarIdx push)

universe u

variable {V : Type u} [SetTheory V]

/-- **The holes valued by a model**: member `c`'s former in `M` at the block's levels, applied
to the parameters `ps`. -/
@[expose] noncomputable def hsOf (M : Name → List Nat → V) (φ : Name → Nat) (p : BlockShape)
    (ps : List V) : List V :=
  (List.range p.k).map fun c =>
    appList (M (blkMem p c).cvT.name ((p.lps.map Level.param).map (Level.eval φ))) ps

theorem hsOf_length (M : Name → List Nat → V) (φ : Name → Nat) (p : BlockShape) (ps : List V) :
    (hsOf M φ p ps).length = p.k := by simp [hsOf]

/-- **The stored constructor type past its parameters is its canonical crest at the model's
holes** (see the module docstring). -/
theorem ctorTy_crest {p : BlockShape} {M : Name → List Nat → V} {φ : Name → Nat} {ps : List V}
    (hp : ps.length = p.nP) {c j : Nat}
    (hfv : (blkCtor p c j).1.type.hasFvar = false)
    (hs : ((blkCtor p c j).1.type.stripPis (p.nP + (blkCtor p c j).2)).isSome = true)
    {A : Expr}
    (hA : nestCanonCrest p.memberNames (p.lps.map .param) p.nP (blkCtor p c j).1.type = some A)
    (σ : Nat → V) :
    evalTele M φ σ (blkCtor p c j).2 (pushList ps ρ₀) (piBody p.nP (blkCtor p c j).1.type) =
      evalTele M φ (crestVal ps (hsOf M φ p ps)) (blkCtor p c j).2 ρ₀ A := by
  unfold nestCanonCrest at hA
  obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.mp hA
  have hphs : ∀ a ∈ nestPhs p.nP, a.looseBVarsBounded 0 = true := by
    intro a ha
    simp only [nestPhs, List.mem_map, List.mem_range] at ha
    obtain ⟨i, -, rfl⟩ := ha
    rfl
  have hlen : (nestPhs p.nP).length = p.nP := by simp [nestPhs]
  have hs' : ((blkCtor p c j).1.type.stripPis ((nestPhs p.nP).length + (blkCtor p c j).2)).isSome
      = true := by
    rw [hlen]; exact hs
  let H := hsOf M φ p ps
  have hvals : (nestPhs p.nP).map (eval M φ (crestVal ps H) ρ₀) = ps := by
    apply List.ext_getElem (by simp [nestPhs, hp])
    intro i h1 h2
    simp only [nestPhs, List.map_map, List.getElem_map, List.getElem_range, Function.comp_def,
      eval_fvar, crestVal]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h2, List.getElem?_eq_getElem h2,
      Option.getD_some]
  have hsub : ∀ c' us' h, nestCanonSub p.memberNames (p.lps.map .param) p.nP c' us' = some h →
      ∀ ρ : BVarIdx → V, eval M φ (crestVal ps H) ρ h =
        appList (M c' (us'.map (Level.eval φ)))
          ((List.range p.nP).map fun i => crestVal ps H (0 + i)) := by
    intro c' us' h hh ρ
    simp only [nestCanonSub] at hh
    split at hh
    · rename_i hus
      obtain ⟨mm, hmm, rfl⟩ := Option.map_eq_some_iff.mp hh
      obtain ⟨hml, hpm, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hmm
      have hmk : mm < p.k := by simpa [BlockShape.memberNames, BlockShape.k] using hml
      have hc' : (blkMem p mm).cvT.name = c' := by
        simp only [beq_iff_eq] at hpm
        rw [← hpm]
        simp [BlockShape.memberNames, blkMem, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show mm < p.members.length from hmk)]
      have hus' : us' = p.lps.map .param := beq_iff_eq.mp hus
      have hr : (List.range p.nP).map (fun i => crestVal ps H (0 + i)) = ps := by
        apply List.ext_getElem (by simp [hp])
        intro i h1 h2
        simp only [List.getElem_map, List.getElem_range, Nat.zero_add, crestVal]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h2,
          List.getElem?_eq_getElem h2, Option.getD_some]
      rw [eval_fvar, hr, hus', ← hc']
      simp only [crestVal, H, hsOf]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hp,
        Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hmk]
      rfl
    · exact nomatch hh
  have hnf : ∀ c' us' h, nestCanonSub p.memberNames (p.lps.map .param) p.nP c' us' = some h →
      ∀ t B, h ≠ .forallE t B := by
    intro c' us' h hh t B
    simp only [nestCanonSub] at hh
    split at hh
    · obtain ⟨mm, -, rfl⟩ := Option.map_eq_some_iff.mp hh
      exact fun h => nomatch h
    · exact nomatch hh
  obtain ⟨-, hTE, -⟩ := evalTele_instPisWith (M := M) (φ := φ) (σ := crestVal ps H)
    (nestPhs p.nP) (blkCtor p c j).2 ρ₀ hphs hs' hE
  rw [hvals, hlen] at hTE
  have hcl0 : (piBody p.nP (blkCtor p c j).1.type).hasFvar = false := hasFvar_piBody _ hfv
  rw [evalTele_fvar_irrel σ (crestVal ps H) _ _ hcl0, ← hTE, evalTele_replaceApps hsub hnf]

/-- **The walk's crest is framed and a graded type at the frame of any holes in their types**
(`crest_frameDom` at one frame: the holes `hs` need not be a tuple of the datum's space, only
members of the hole types; a model's formers at the parameters are, and their fibres need lie
only in the block's universe, not in a strict one). -/
theorem crest_frameDomAt {env env₁ : Env} {p : BlockShape} {isorts : List (List Level)}
    (m : EnvModel V env) (m₁ : EnvModel V env₁) (hoff : OffBase env m.M) (hag₁ : AgreeOn env m.M m₁.M)
    (hoff₁ : OffBase env₁ m₁.M)
    (hchk : ∀ ms ∈ p.members, ConLeche.checkConstantVal (pureOps .verified) env ms.cvT = .ok ())
    (hbody : ∀ t, t < p.k → ∃ (s : Level) (bs : List Expr),
      (blkMem p t).cvT.type.stripPis (p.nP + (blkMem p t).nIdx) = some (bs, .sort s) ∧
      ∀ ψ : Name → Nat, s.eval ψ = p.resSort.eval ψ)
    (hparsFit : ∀ t, t < p.k → ∀ (ψ : Name → Nat) (ps : List V),
      FitsS ((BlockData.ofRun m.M p isorts).pars t ψ) ps ↔
        FitsS ((BlockData.ofRun m.M p isorts).params ψ) ps)
    (hk0 : 0 < p.k) {fvsP holes : List Expr} {rest : Expr}
    (hop0 : openPisAtFvars p.nP (blkMem p 0).cvT.type 0 = some (fvsP, rest))
    (hholes : ConLeche.nestHoles (p.nestCtx fvsP env₁.find?) = some holes)
    {cty crest ty : Expr} {u : Level} (hcf : cty.hasFvar = false)
    (hcb : cty.looseBVarsBounded 0 = true)
    (hcrest : ConLeche.nestCrest p.memberNames (p.lps.map .param) fvsP holes cty = some crest)
    (hinf : (pureOps .verified).inferType env₁ (p.nP + p.k) crest = .ok ty)
    (hsort : (pureOps .verified).ensureSort env₁ (p.nP + p.k) ty = .ok u)
    (ψ : Name → Nat) {ps : List V}
    (hps : FitsS ((BlockData.ofRun m.M p isorts).params ψ) ps) {hs : List V}
    (hH : ∀ i, i < p.k → hs.getD i empty ∈ˢ (BlockData.ofRun m.M p isorts).toLfp.holeTy ψ ps i) :
    Frame (p.nP + p.k) crest ∧
      FrameDom m₁.M ψ (· = blockFrame p.nP p.k ps hs []) crest := by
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
    have : (BlockData.ofRun m.M p isorts).params ψ =
        evalTele m.M ψ σ₀ p.nP ρ₀ ms0.cvT.type := by
      show teleS m.M ψ p.nP (blkMem p 0).cvT.type = _
      rw [hb0]
    rw [← this]; exact hps
  have hwd0₁ : WellDenoted m₁.M ψ σ₀ ρ₀ ms0.cvT.type := (WD_congr_M hag₁ _ hr0).mp hwd0.1
  -- the frame
  have hfr : Frame (p.nP + p.k) crest := by
    refine ⟨ConLeche.WScoped_nestCrest hcf (by simp [hk, hlenH])
        (fun x hx => (hvar x hx).1) hcrest,
      looseBVarsBounded_nestCrest' hcb (fun x hx => (hvar x hx).2) hcrest, fun l hl => ?_⟩
    obtain ⟨a, ha, hla⟩ := ConLeche.fvarLeaves_nestCrest hcf
      (by simp [hk, hlenH]) hcrest l hl
    simpa [Expr.fvarTypeD] using hbnd _ (hlf a ha l hla)
  refine ⟨hfr, ?_⟩
  -- the frames
  rintro σ rfl
  have hσp : ∀ l, l < p.nP → blockFrame p.nP p.k ps
      hs [] l = ps.getD l empty := by
    intro l hl; unfold blockFrame; simp [hl]
  obtain ⟨hPar, -⟩ := open_at_fit hop0 hf0 hbb0 hs0 hwd0₁ hfit0 hσp
  have hplace : ∀ x ∈ fvsP ++ holes, FvarsOk m₁.M ψ (blockFrame p.nP p.k ps
      hs []) x := by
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
      have : (BlockData.ofRun m.M p isorts).pars i ψ =
          evalTele m.M ψ σ₀ p.nP ρ₀ ms.cvT.type := by
        show teleS m.M ψ p.nP (blkMem p i).cvT.type = _
        rw [hbi]
      rwa [this] at h
    have hwdt₁ : WellDenoted m₁.M ψ σ₀ ρ₀ ms.cvT.type := (WD_congr_M hag₁ _ hrt).mp hwdt.1
    have hTy := holeTy_eval m m₁ isorts hag₁ hbody (fun t ht => by
      exact (hgr _ (blkMem_mem ht) ψ).2.2.1) hi ψ ps
    rw [hbi] at hTy
    refine fvarsOk_hole hop0 hf0 hbb0 hs0 hwd0₁ hfit0 hσp hft hbt hst hwdt₁ hfitt hty ?_ ⟨?_, ?_⟩
    · rw [show (p.nestCtx fvsP env₁.find?).nP = p.nP from rfl, hTy,
        blockFrame_hole (by omega) (by omega), Nat.add_sub_cancel_left]
      exact hH i hi
    · exact WD_piBody_of_fit p.nP hst hwdt₁ hfitt
    · rw [hTy]; exact IsTy_piTele _ fun _ _ => IsTy_univ _
  have hσc : FvarsOk m₁.M ψ (blockFrame p.nP p.k ps
      hs []) crest := by
    intro l hl
    obtain ⟨a, ha, hla⟩ := ConLeche.fvarLeaves_nestCrest hcf
      (by simp [hk, hlenH]) hcrest l hl
    exact hplace a ha l hla
  have hcl₁ := harvestClaims m₁ hoff₁ ψ
  obtain ⟨hwdc, hwdty, hmem⟩ := hcl₁.infer hinf hfr _ hσc
  have hsubT : LeavesSub ty crest := ConLeche.inferTypeCore_fvarLeaves m₁.wf hinf hfr.1
  have hfrT : Frame (p.nP + p.k) ty :=
    ⟨ConLeche.inferTypeCore_WScoped m₁.wf hinf hfr.1,
      ConLeche.inferTypeCore_looseBVars m₁.wf hinf hfr.1 hfr.2.1 hfr.2.2,
      fun l hl => hfr.2.2 l (hsubT l hl)⟩
  have heq := (hcl₁.whnf (ConLeche.ensureSortCore_inv hsort) hfrT _ (hσc.of_subset hsubT)
    hwdty.1 hwdty.2.ne_pt).2
  rw [heq, eval_sort] at hmem
  exact ⟨hσc, hwdc, IsTy_of_mem_univ hmem⟩


/-- **The root walk's outputs read as the crest's opened domains at the frame of any holes in
their types** (`RootOut` at the one-frame `crest_frameDomAt`): the walked normal form of
constructor `j` of member `c` closes outputs `nds`, and at a field prefix `xs` fitting the
crest's opened domains, the next output reads as the next opened domain. -/
theorem rootOut_at {env₁ : Env} {p₀ p : BlockShape} {isRec : Bool}
    {sortsss : List (List (List Level))} {kinds : List (List (List ConLeche.NestFieldKind))}
    {nfs : List (List Expr)} {pos : ConLeche.NestState} {isorts : List (List Level)}
    (m : EnvModel V env) (hoff : OffBase env m.M)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p₀ isRec = .ok (env₁, p))
    (hAt : ∀ ms ∈ p₀.members, ConLeche.MemberAt env p₀.nP ms)
    (hlps : ∀ ms ∈ p₀.members, ms.cvT.levelParams = p₀.lps)
    (hClps : ∀ c ∈ p₀.allCtors, c.1.levelParams = p₀.lps)
    (hresM : ∀ ms ∈ p₀.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hN : NatFacts env)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p p.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p kinds nfs pos)
    (mF : EnvModel V env₁) (hagF : AgreeOn env m.M mF.M) (hoffF : OffBase env₁ mF.M)
    (hcovF : LfpCover mF p.memberNames)
    (ψ : Name → Nat) {ps : List V} (hps : FitsS ((BlockData.ofRun m.M p isorts).params ψ) ps)
    {hs : List V}
    (hH : ∀ i, i < p.k → hs.getD i empty ∈ˢ (BlockData.ofRun m.M p isorts).toLfp.holeTy ψ ps i)
    {c j : Nat} (hc : c < p.k) (hj : j < (blkMem p c).ctors.length) :
    ∃ nds cur, (nfs.getD c []).getD j default = ConLeche.closeTelescope nds (p.nP + p.k) cur ∧
      nds.length = (blkCtor p c j).2 ∧ cur.looseBVarsBounded 0 = true ∧
      Frame (p.nP + p.k) ((nfs.getD c []).getD j default) ∧
      LeavesSub ((nfs.getD c []).getD j default) (rootCrest p env₁ c j) ∧
      (∀ l nd, nds[l]? = some nd → nd.looseBVarsBounded 0 = true ∧
        Expr.WScoped (p.nP + p.k + l) nd ∧ nd.constsResolve env₁ = true) ∧
      ∀ (xs : List V) (nd : Expr), nds[xs.length]? = some nd →
        (∀ i, i < xs.length → xs.getD i empty ∈ˢ
          evalF mF.M ψ (openDomE (rootCrest p env₁ c j) (p.nP + p.k) i)
            (blockFrame p.nP p.k ps hs (xs.take i))) →
        evalF mF.M ψ nd (blockFrame p.nP p.k ps hs xs) =
          evalF mF.M ψ (openDomE (rootCrest p env₁ c j) (p.nP + p.k) xs.length)
            (blockFrame p.nP p.k ps hs xs) := by
  have hrun := rootRunS_of mF.wf hInd hAt hlps hClps hCtors hPos
  let K : ∀ ψ : Name → Nat, ContAccKit mF.M ψ (p.resSort.eval ψ) (rootCtx p env₁) env₁ :=
    fun ψ => ContAccKit.nested mF ψ (p.resSort.eval ψ) (rootCtx p env₁)
      (frameStepS_of (frameReadS_of mF hoffF ψ _ _))
  have hK : ∀ (ψ : Name → Nat) (c : Nat), c < p.k → ∀ j, j < (blkMem p c).ctors.length →
      (∃ k ∈ (kinds.getD c []).getD j [], k.flat = false) → (K ψ).ok :=
    fun ψ _ _ _ _ _ =>
      by rw [ContAccKit.nested_ok]; exact ⟨rootCtx_contCover hcovF, rfl⟩
  obtain ⟨ts, nds, cur, htele, htyN, hO⟩ :=
    rootWalk_outTele mF hoffF hrun ψ (K ψ) hc hj (hK ψ c hc j hj)
  obtain ⟨hro, hho, hall0, -⟩ := checkBlockPositivity_derivS hrun.wf hrun.run hrun.formerFvar
    hrun.ctorFvar hrun.ctorLps
  obtain ⟨-, hcr0, -⟩ := hall0 c hc j hj
  have hsyn := posD_frame hrun.wf htele
  simp only [PosFrameJ, Nat.add_zero] at hsyn
  obtain ⟨hlen, hcur, hfrN, hsubN⟩ := hsyn (rootCrest_frame hrun.formerFvar hrun.formerBVar hro hho
    hc (hrun.ctorFvar c hc j hj) (hrun.ctorBVar c hc j hj) hcr0)
  -- the walked outputs resolve at the formers' environment
  have hS : ConLeche.Verify.StoredFacts env₁ :=
    EnvModel.storedFacts mF (natFacts_formers hN hInd hAt hresM)
  have hx₁ : ConLeche.Verify.EnvExt env₁ env₁ := ⟨fun _ _ h => h, fun _ _ => rfl, hS⟩
  have hwr : ∀ d e w, (pureOps .verified).whnf env₁ d e = .ok w →
      e.constsResolve env₁ = true → w.constsResolve env₁ = true :=
    fun d e w hw he => ((ConLeche.Verify.knot_ext .verified hx₁ false).whnf d he).2 w hw
  obtain ⟨hm, -, -, -, -, he⟩ := blockInds_keeps hInd
  have henv₁ : ∀ n, (env.find? n).isSome = true → (env₁.find? n).isSome = true := by
    intro n hn
    rw [he, ConLeche.Semantics.consBlockInds_find?_of_ne fun cv hcv hcn => ?_]
    · exact hn
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    have hfr := ConLeche.Semantics.checkBlockInds_fresh hInd ms.cvT (List.mem_map_of_mem hms)
    rw [(hAt ms hms).name, hcn] at hfr
    rw [hfr] at hn; exact nomatch hn
  have hTres : ∀ ms ∈ p.members, ms.cvT.type.constsResolve env₁ = true := by
    intro ms hms
    obtain ⟨c', hc', rfl⟩ := List.getElem_of_mem hms
    have hb : blkMem p c' = p.members[c'] :=
      Option.some.inj ((blkMem_getElem? hc').symm.trans (List.getElem?_eq_getElem hc'))
    rw [← hb]
    exact ConLeche.Expr.constsResolve_of_find henv₁ (blockFormer_facts hInd hAt hlps hc').1
  have hCres : (blkCtor p c j).1.type.constsResolve env₁ = true := by
    obtain ⟨hcc, -⟩ := ctorRun_at hCtors hc hj
    obtain ⟨-, -, -, -, -, -, -, hr, -⟩ := ConLeche.checkConstantVal_inv hcc
    exact hr
  have hwb : ∀ d e w, (pureOps .verified).whnf env₁ d e = .ok w →
      e.looseBVarsBounded 0 = true → w.looseBVarsBounded 0 = true :=
    fun d e w hw he => ConLeche.whnf_looseBVars hrun.wf hw he
  have hws : ∀ d e w, (pureOps .verified).whnf env₁ d e = .ok w → Expr.WScoped d e →
      Expr.WScoped d w := fun d e w hw he => ConLeche.whnf_WScoped hrun.wf hw he
  obtain ⟨hcrW, hcrB, -⟩ := rootCrest_frame hrun.formerFvar hrun.formerBVar hro hho hc
    (hrun.ctorFvar c hc j hj) (hrun.ctorBVar c hc j hj) hcr0
  obtain ⟨-, -, -, hallF⟩ := posD_teleOut hwb hws hwr htele (Nat.le_refl _) hcrB
    (by simpa using hcrW) (rootCrest_res (by omega) hTres hCres hro hho hcr0)
  have hhi := rootCtx_hiAt p env₁
  rw [hhi] at htyN hfrN hsubN hO
  refine ⟨nds, cur, htyN, hlen, hcur, htyN ▸ hfrN, htyN ▸ hsubN, fun l nd hl => ?_, ?_⟩
  · have hl' : l < (blkCtor p c j).2 := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hl).1
    obtain ⟨_, nd', -, hnd', hF⟩ := hallF l hl'
    rw [hl] at hnd'; obtain rfl := Option.some.inj hnd'
    rw [hhi, Nat.add_zero] at hF
    exact ⟨hF.1, hF.2.1, hF.2.2.1⟩
  -- the crest at the frame
  obtain ⟨A, ty, hA, hcr, hocc, hst, hhd, hlenA, hE, hfrC, ⟨tyI, u, hinf, hsort⟩, ⟨rest, hop0⟩,
    hho, hcrest⟩ := rootCtor_facts hCtors hrun hnd hc hj
  have hk0 : 0 < p.k := by omega
  have hkeep := blockInds_keeps hInd
  have hchk : ∀ ms ∈ p.members, ConLeche.checkConstantVal (pureOps .verified) env ms.cvT = .ok () :=
    fun ms hms => ConLeche.checkBlockInds_checked hInd ms (hkeep.1 ▸ hms)
  have hbody : ∀ t, t < p.k → ∃ (s : Level) (bs : List Expr),
      (blkMem p t).cvT.type.stripPis (p.nP + (blkMem p t).nIdx) = some (bs, .sort s) ∧
      ∀ ψ : Name → Nat, s.eval ψ = p.resSort.eval ψ := fun t ht => by
    obtain ⟨s, -, ⟨bs, hst⟩, hs⟩ := blockFormer_run hInd ht
    exact ⟨s, bs, hst, hs⟩
  have hparsFit := blockFormers_parsFit m hoff hInd hAt isorts
  obtain ⟨-, hdom⟩ := crest_frameDomAt m mF hoff hagF hoffF hchk hbody hparsFit hk0 hop0 hho
    (hrun.ctorFvar c hc j hj) (hrun.ctorBVar c hc j hj) hcrest hinf hsort ψ hps hH
  have hOT := hO hdom
  have hflat := outTele_flat _ _ _ _ _ hOT
  intro xs nd hnd hfit
  have hxl : xs.length < (blkCtor p c j).2 := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hnd).1
  have hstC : ((rootCrest p env₁ c j).stripPis (blkCtor p c j).2).isSome = true := by
    rw [stripPis_isSome_erasedEq _ hE]; exact hst
  have hch := chainS_blockFrame (M := mF.M) (φ := ψ) (nP := p.nP) (k := p.k) (ps := ps) (hs := hs)
    xs (blkCtor p c j).2 (rootCrest p env₁ c j) [] (fun σ => σ = blockFrame p.nP p.k ps hs []) rfl
    (by omega) hstC
    (fun i hi => by simpa using hfit i hi)
  simp only [List.length_nil, Nat.add_zero, List.nil_append] at hch
  exact (hflat xs.length nd hnd).2.2 _ hch


/-- **A plain class's declared field telescope in `M'` is the root walk's crest at `M'`'s
holes**: constructor `(t, j)` is member `i`'s `j`-th, and `ftOf M'` is the flat telescope of the
crest's opened domains at the frames of the holes `hsOf M'` (read in any model `mF` of the
formers' environment agreeing with `m`; the crest names no member). -/
theorem _root_.ConLeche.RunView.ftOf_teleEq {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (v : RunView env block p₀ env₂)
    (hSF : ConLeche.Verify.StoredFacts env)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hplainB : ∀ M ∈ R.g.cls, M.member.isSome = true)
    (m : EnvModel V env) {M' : Name → List Nat → V} (hag : AgreeOn env m.M M')
    (mF : EnvModel V v.env₁) (hagF : AgreeOn env m.M mF.M)
    {φ : Name → Nat} {ps : List V} (hps : ps.length = R.g.nP)
    {t j : Nat} (ht : t < R.g.cls.length) (hts : t < R.g.slots.length)
    (hj : j < (R.g.ctors.getD t []).length) :
    ∃ i, i < v.p₁.k ∧ (R.g.cls.getD t default).member = some i ∧
      j < (blkMem v.p₁ i).ctors.length ∧
      (ctorAt R.g t j).nF = (blkCtor v.p₁ i j).2 ∧
      TeleEq (ftOf M' φ R.g ps t j)
        (teleOfDom (fun l pre hs => evalF mF.M φ
            (openDomE (rootCrest v.p₁ v.env₁ i j) (v.p₁.nP + v.p₁.k) l)
            (blockFrame v.p₁.nP v.p₁.k ps hs pre))
          (hsOf M' φ v.p₁ ps) 0 (ctorAt R.g t j).nF []) := by
  -- the class: member `i`; the constructor: `blkCtor v.p₁ i j`
  have hW' := (v.specWF (v.genRunAt hSF R) hSF).memberAt hplainB ht
  simp only [ConLeche.RunView.specAt_eq] at hW'
  obtain ⟨ms, -, hclv, hcds, hcnPc, hcctors, i, hmi, hmsi, -, hind⟩ := hW'
  have hik : i < v.p₁.k := (List.getElem?_eq_some_iff.mp hmsi).1
  have hbm : blkMem v.p₁ i = ms := by
    unfold blkMem; rw [List.getD_eq_getElem?_getD, hmsi]; rfl
  have hW' := (v.specWF (v.genRunAt hSF R) hSF).ctorOf hts hj
  simp only [ConLeche.RunView.specAt_eq] at hW'
  obtain ⟨ctor, hctorj, hxcv, hxnF, hD⟩ := hW'
  have hD' : ConLeche.instPisWith (R.g.cls.getD t default).ds ctor.1.type =
      some (ctorAt R.g t j).tyD := by
    have : ConLeche.targetCtorAt (R.g.cls.getD t default) ctor.1 = ctor.1.type := by
      unfold ConLeche.targetCtorAt; rw [hmi]
    rwa [this] at hD
  rw [hcctors] at hctorj
  have hj' : j < (blkMem v.p₁ i).ctors.length := by
    rw [hbm]; exact (List.getElem?_eq_some_iff.mp hctorj).1
  have hbc : blkCtor v.p₁ i j = ctor := by
    unfold blkCtor; rw [hbm, List.getD_eq_getElem?_getD, hctorj]; rfl
  subst hbc
  refine ⟨i, hik, hmi, hj', hxnF, ?_⟩
  obtain ⟨hcc, ⟨bs, es, hst⟩, -⟩ := ctorRun_at v.hCtors hik hj'
  obtain ⟨-, -, -, hfC, -, -, -, hrC, -⟩ := ConLeche.checkConstantVal_inv hcc
  -- the parameters
  have hW' := (v.specWF (v.genRunAt hSF R) hSF).params_fvars
  simp only [ConLeche.RunView.specAt_eq] at hW'
  obtain ⟨hpl, hpv⟩ := hW'
  have hdb : ∀ a ∈ (R.g.cls.getD t default).ds, a.looseBVarsBounded 0 = true := by
    intro a ha
    rw [hcds] at ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take ha)
    obtain ⟨ty, he⟩ := hpv k _ (List.getElem?_eq_getElem hk)
    rw [he]; rfl
  have hdl : (R.g.cls.getD t default).ds.length = v.p₁.nP := by
    rw [hcds, List.length_take, hpl]; omega
  have hnP : v.p₁.nP ≤ ps.length := by rw [hps]; exact Nat.le_refl _
  have hdv0 : (R.g.cls.getD t default).ds.map (eval M' φ (setFs σ₀ 0 ps) ρ₀) = ps := by
    rw [hcds]
    exact ((v.specWF (v.genRunAt hSF R) hSF).params_eval hnP ρ₀).trans
      (List.take_of_length_le (by rw [hps]; exact Nat.le_refl _))
  have hsτ0 : ((blkCtor v.p₁ i j).1.type.stripPis (v.p₁.nP + (blkCtor v.p₁ i j).2)).isSome
      = true := by
    rw [hst]; rfl
  have hsτ : ((blkCtor v.p₁ i j).1.type.stripPis (v.p₁.nP + (ctorAt R.g t j).nF)).isSome
      = true := by
    rw [hxnF]; exact hsτ0
  have hsτ' : ((blkCtor v.p₁ i j).1.type.stripPis
      ((R.g.cls.getD t default).ds.length + (ctorAt R.g t j).nF)).isSome = true := by
    rw [hdl]; exact hsτ
  have hti := (evalTele_instPisWith (M := M') (φ := φ) (setFs σ₀ 0 ps) _ ρ₀ _ hD' hdb hsτ').1
  -- the crest
  have hrun := rootRunS_of mF.wf v.hInd v.hAt v.hlps v.hClps v.hCtors v.hPos
  obtain ⟨hkm, -, hklps, hknm, -, -⟩ := blockInds_keeps v.hInd
  have hnd₁ : v.p₁.memberNames.Nodup := by rw [hknm]; exact v.hnd
  obtain ⟨A, ty, hA, hcr, hocc, hstA, -, -, hE, hfrC, -⟩ := rootCtor_facts v.hCtors hrun hnd₁ hik hj'
  have hres : A.constsResolve v.env₁ = true :=
    nestCanonCrest_constsResolve hrC hA
  have hagO : ConLeche.Model.AgreeOff v.env₁ v.p₁.memberNames m.M M' :=
    agreeOff_of_run v.hInd v.hAt hnd₁ m.wf mF.wf mF.laws.basis_pinned.natKinds hag
  have hagO' : ConLeche.Model.AgreeOff v.env₁ v.p₁.memberNames m.M mF.M :=
    agreeOff_of_run v.hInd v.hAt hnd₁ m.wf mF.wf mF.laws.basis_pinned.natKinds hagF
  have hpl' : ps.length = v.p₁.nP := hps
  have hfe := fields_teleEq_openDom (m := m) (m₁ := mF) hagO' v.isorts hA hres hocc hstA hE hfrC.1 φ
    hpl' (hsOf_length M' φ v.p₁ ps)
  have hcrest := ctorTy_crest (M := M') (φ := φ) hpl' hfC hsτ0 hA σ₀
  unfold ftOf
  rw [hti, hdv0, hdl, evalTele_fvar_irrel _ σ₀ _ _ (hasFvar_piBody _ hfC)]
  revert hcrest hfe
  generalize (ctorAt R.g t j).nF = n at hxnF ⊢
  subst hxnF
  intro hfe hcrest
  rw [hcrest, ← evalTele_congr_off hagO _ _ hres hocc, ← hcr]
  exact hfe


/-- **A prefix fit's next field set crosses a `TeleEq`.** -/
theorem teleNth_teleEqP : ∀ {n : Nat} {T T' : TeleS V n}, TeleEq T T' →
    ∀ {as : List V}, FitsP T as → teleNth T as.length as = teleNth T' as.length as
  | _, .nil, .nil, _, [], _ => rfl
  | _, .cons _ _, .cons _ _, h, [], _ => (TeleEq_cons.mp h).1
  | _, .cons _ _, .cons _ _, h, a :: as, hf => by
    obtain ⟨hA, hT⟩ := TeleEq_cons.mp h
    subst hA
    simp only [List.length_cons, teleNth]
    exact teleNth_teleEqP (hT a hf.1) hf.2
  | _, .nil, .nil, _, _ :: _, hf => hf.elim

/-- **A prefix fit's values lie in their field sets.** -/
theorem FitsP.mem : ∀ {n : Nat} {T : TeleS V n} {as : List V}, FitsP T as →
    ∀ i, i < as.length → as.getD i empty ∈ˢ teleNth T i (as.take i)
  | _, .cons _ _, a :: _, hf, 0, _ => by simpa [teleNth] using hf.1
  | _, .cons _ B, a :: as, hf, i + 1, hi => by
    simp only [List.getD_cons_succ, List.take_succ_cons, teleNth]
    exact FitsP.mem hf.2 i (by simpa using hi)
  | _, .nil, _ :: _, hf, _, _ => hf.elim

/-- **A prefix of a prefix fit fits.** -/
theorem FitsP.take : ∀ {n : Nat} {T : TeleS V n} {as : List V}, FitsP T as →
    ∀ i, FitsP T (as.take i)
  | _, _, [], _, i => by simp [FitsP]
  | _, _, _ :: _, _, 0 => by simp [FitsP]
  | _, .cons _ _, _ :: _, hf, i + 1 => ⟨hf.1, FitsP.take hf.2 i⟩
  | _, .nil, _ :: _, hf, _ + 1 => hf.elim

/-- **A plain class's declared field domain in `M'`, at a prefix fit, is the root walk's output
read at `M'`'s holes** (`ftOf_teleEq` + `rootOut_at`): the walked normal form of the
constructor's member constructor closes outputs `nds`, and the next declared field set is the
next output read in `mF` at the frame of `M'`'s holes and the prefix.  `hpf`: the parameters fit
the block's; `hH`: `M'`'s holes lie in their types. -/
theorem _root_.ConLeche.RunView.ftOf_walked {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (v : RunView env block p₀ env₂)
    (hSF : ConLeche.Verify.StoredFacts env)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hplainB : ∀ M ∈ R.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hN : NatFacts env) {M' : Name → List Nat → V}
    (hag : AgreeOn env m.M M')
    (mF : EnvModel V v.env₁) (hagF : AgreeOn env m.M mF.M) (hoffF : OffBase v.env₁ mF.M)
    (hcovF : LfpCover mF v.p₁.memberNames)
    {φ : Name → Nat} {ps : List V} (hps : ps.length = R.g.nP)
    (hpf : FitsS ((BlockData.ofRun m.M v.p₁ v.isorts).params φ) ps)
    (hH : ∀ i, i < v.p₁.k → (hsOf M' φ v.p₁ ps).getD i empty ∈ˢ
      (BlockData.ofRun m.M v.p₁ v.isorts).toLfp.holeTy φ ps i)
    {t j : Nat} (ht : t < R.g.cls.length) (hts : t < R.g.slots.length)
    (hj : j < (R.g.ctors.getD t []).length) :
    ∃ i, i < v.p₁.k ∧ (R.g.cls.getD t default).member = some i ∧
      j < (blkMem v.p₁ i).ctors.length ∧
      (ctorAt R.g t j).nF = (blkCtor v.p₁ i j).2 ∧
      ∃ nds cur, (v.nfs.getD i []).getD j default =
          ConLeche.closeTelescope nds (v.p₁.nP + v.p₁.k) cur ∧
        nds.length = (blkCtor v.p₁ i j).2 ∧ cur.looseBVarsBounded 0 = true ∧
        Frame (v.p₁.nP + v.p₁.k) ((v.nfs.getD i []).getD j default) ∧
        LeavesSub ((v.nfs.getD i []).getD j default) (rootCrest v.p₁ v.env₁ i j) ∧
        (∀ l nd, nds[l]? = some nd → nd.looseBVarsBounded 0 = true ∧
          Expr.WScoped (v.p₁.nP + v.p₁.k + l) nd ∧ nd.constsResolve v.env₁ = true) ∧
        ∀ (as : List V), FitsP (ftOf M' φ R.g ps t j) as → ∀ nd, nds[as.length]? = some nd →
          teleNth (ftOf M' φ R.g ps t j) as.length as =
            evalF mF.M φ nd (blockFrame v.p₁.nP v.p₁.k ps (hsOf M' φ v.p₁ ps) as) := by
  obtain ⟨i, hik, hmi, hj', hnF, hTE⟩ := v.ftOf_teleEq hSF R hplainB m hag mF hagF hps ht hts hj
  obtain ⟨hkm, -, -, hknm, -, -⟩ := blockInds_keeps v.hInd
  have hnd₁ : v.p₁.memberNames.Nodup := by rw [hknm]; exact v.hnd
  obtain ⟨nds, cur, he, hlen, hcur, hfr, hsub, hres, hO⟩ := rootOut_at m hoff v.hInd v.hAt v.hlps
    v.hClps v.hresM hN hnd₁ v.hCtors v.hPos mF hagF hoffF hcovF φ hpf hH hik hj'
  refine ⟨i, hik, hmi, hj', hnF, nds, cur, he, hlen, hcur, hfr, hsub, hres, fun as hfa nd hnd => ?_⟩
  have hxl : as.length < (ctorAt R.g t j).nF := by
    rw [hnF, ← hlen]; exact (List.getElem?_eq_some_iff.mp hnd).1
  have hdom : ∀ i', i' < (ctorAt R.g t j).nF → ∀ bs : List V, bs.length = i' →
      teleNth (teleOfDom (fun l pre hs => evalF mF.M φ
            (openDomE (rootCrest v.p₁ v.env₁ i j) (v.p₁.nP + v.p₁.k) l)
            (blockFrame v.p₁.nP v.p₁.k ps hs pre)) (hsOf M' φ v.p₁ ps) 0 (ctorAt R.g t j).nF [])
          i' bs =
        evalF mF.M φ (openDomE (rootCrest v.p₁ v.env₁ i j) (v.p₁.nP + v.p₁.k) i')
          (blockFrame v.p₁.nP v.p₁.k ps (hsOf M' φ v.p₁ ps) bs) := by
    intro i' hi' bs hbl
    rw [teleNth_teleOfDom _ _ 0 _ [] bs i' hi' hbl]
    simp
  rw [teleNth_teleEqP hTE hfa, hdom _ hxl as rfl, hO as nd hnd fun i' hi' => ?_]
  have hm := FitsP.mem hfa i' hi'
  have hlt : (as.take i').length = i' := by simp; omega
  have e := teleNth_teleEqP hTE (FitsP.take hfa i')
  rw [hlt] at e
  rw [e, hdom i' (by omega) _ hlt] at hm
  exact hm

end ConLeche.Unique
