module

import ConLeche.Unique.PosView
import ConLeche.Unique.Ctor
import ConLeche.Model.Inductives.CtorCrest
public import ConLeche.Model.Inductives.BlockCtors
import ConLeche.Model.Inductives.BlockOff
import ConLeche.Model.Inductives.BlockCtorsStage
import ConLeche.Model.Inductives.BlockGaps
import ConLeche.Model.Inductives.ContAcc
import ConLeche.Model.Inductives.ContCover
import ConLeche.Model.Inductives.ContFrameRead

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
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq teleNth)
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
  have hout := rootOutS_of_run mF hoffF hrun K hK
  obtain ⟨nds, cur, he, hlen, hcur, hfr, hsub, hO⟩ := hout ψ c hc j hj
  refine ⟨nds, cur, he, hlen, hcur, hfr, hsub, ?_⟩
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

end ConLeche.Unique
