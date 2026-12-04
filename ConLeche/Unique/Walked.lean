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
import ConLeche.Model.Inductives.WalkTeleSem
import ConLeche.Verify.Inductives.CrestRes
import ConLeche.Unique.IotaRun
import ConLeche.Model.Inductives.StoredRecs
import ConLeche.Model.Capstone
import ConLeche.Model.Rules.Sound
import ConLeche.Unique.Extend
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# Declared = walked, in a model of the block's clauses (tasks #643, #646)

A constructor's declared field telescope, read in a model `M'` at fitting parameters, is its
canonical crest read with the holes valued by `M'`'s formers at the parameters (`hsOf`):
`ctorTy_crest`, the stored type's whole member applications replaced by the holes
(`eval_replaceApps`, as `ctor_reads_carrier` does at the carrier).  The walk's crest is a
graded type at the frame of those holes (`crest_frameDomAt`: `crest_frameDom` at one frame
whose holes are members of their types, which a model's formers are; its typing is the spec's
`CtorWalk.isType`), so the walked outputs (`SpecWF.walked`) read there as the crest's opened
domains (`SpecWF.walkOut`: `WalkTele.out` at a model of the formers' environment,
`chainS_blockFrame`).  Everything is read off the spec (`SpecWF`), not the run.
-/

namespace ConLeche.Unique

open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq TeleEq_cons teleNth)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal openPisAtFvars WalkTele BlockShape TargetMajor ClassGen ClassCtor σ₀ ρ₀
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

/-- **A canonical hole is a member's whole application**: `nestCanonSub` maps only to variables. -/
theorem nestCanonSub_fvar {names : List Name} {us : List Level} {n : Nat} {c' : Name}
    {us' : List Level} {h : Expr} (hh : ConLeche.nestCanonSub names us n c' us' = some h) :
    ∃ i ty, h = .fvar i ty := by
  simp only [ConLeche.nestCanonSub] at hh
  split at hh
  · obtain ⟨mm, -, rfl⟩ := Option.map_eq_some_iff.mp hh
    exact ⟨_, _, rfl⟩
  · exact nomatch hh

/-- **A canonical hole reads as its member's application to the parameters** at the crest
valuation of the model's holes. -/
theorem nestCanonSub_eval {p : BlockShape} {M : Name → List Nat → V} {φ : Name → Nat}
    {ps : List V} (hp : ps.length = p.nP) :
    ∀ c' us' h, nestCanonSub p.memberNames (p.lps.map .param) p.nP c' us' = some h →
      ∀ ρ : BVarIdx → V, eval M φ (crestVal ps (hsOf M φ p ps)) ρ h =
        appList (M c' (us'.map (Level.eval φ)))
          ((List.range p.nP).map fun i => crestVal ps (hsOf M φ p ps) (0 + i)) := by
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
    have hr : (List.range p.nP).map (fun i => crestVal ps (hsOf M φ p ps) (0 + i)) = ps := by
      apply List.ext_getElem (by simp [hp])
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, Nat.zero_add, crestVal]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h2,
        List.getElem?_eq_getElem h2, Option.getD_some]
    rw [eval_fvar, hr, hus', ← hc']
    simp only [crestVal, hsOf]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hp,
      Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hmk]
    rfl
  · exact nomatch hh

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
  have hsub := nestCanonSub_eval (M := M) (φ := φ) hp
  have hnf : ∀ c' us' h, nestCanonSub p.memberNames (p.lps.map .param) p.nP c' us' = some h →
      ∀ t B, h ≠ .forallE t B := by
    intro c' us' h hh t B
    obtain ⟨i, ty, rfl⟩ := nestCanonSub_fvar hh
    exact fun h => nomatch h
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
    (hok : ∀ ms ∈ p.members, ConLeche.ConstOk env ms.cvT)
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
    (hinf : ConLeche.Rules.Infer env₁ .full (p.nP + p.k) crest ty)
    (hsort : ConLeche.Rules.Red env₁ (p.nP + p.k) ty (.sort u))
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
  have hgr : ∀ ms ∈ p.members, ∀ ψ : Name → Nat, ms.cvT.type.hasFvar = false ∧
      ms.cvT.type.looseBVarsBounded 0 = true ∧ ms.cvT.type.constsResolve env = true ∧
      ms.cvT.type.allLevelParamsDefined ms.cvT.levelParams = true ∧
      WellDenotedTy m.M ψ σ₀ ρ₀ ms.cvT.type := fun ms hms ψ =>
    ⟨(hok ms hms).noFvar, (hok ms hms).closed, (hok ms hms).resolves, (hok ms hms).lpsDef,
      (hok ms hms).wdTy m hoff ψ⟩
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
  have hin := rulesInputsS_of m₁ hoff₁ ψ
  obtain ⟨hfrT, hsubT, hI⟩ :=
    (Rules.infer_sound m₁ hin hinf : Rules.InferSemFull m₁.M ψ (p.nP + p.k) crest ty) hfr
  obtain ⟨hwdc, hwdty, hmem⟩ := hI _ hσc
  have heq := ((Rules.red_sound_ty m₁ hin hsort hfrT).2.2 _ (hσc.of_subset hsubT) hwdty).2
  rw [heq, eval_sort] at hmem
  exact ⟨hσc, hwdc, IsTy_of_mem_univ hmem⟩


section Spec

variable {env : Env} {s : ConLeche.BlockSpec}

/-- **The canonical parameter variables are the generator's parameters**, member 0's first
`nP` binders opened (`SpecWF.params`). -/
theorem _root_.ConLeche.SpecWF.canonParams (W : ConLeche.SpecWF env s) :
    ∃ rest, openPisAtFvars s.p.nP (blkMem s.p 0).cvT.type 0 = some (rootFvs s.p, rest) ∧
      rootFvs s.p = s.g.params := by
  obtain ⟨rest, hop⟩ := W.params
  have hb : blkMem s.p 0 = s.p.members.getD 0 default := rfl
  have hr : rootFvs s.p = s.g.params := by simp only [rootFvs, rootOpen, hb, hop]; rfl
  exact ⟨rest, by rw [hr, hb]; exact hop, hr⟩

/-- **Constructor `j` of member `i`, walked, read in a model of the formers' environment**
(`CtorWalk` at the one-frame `crest_frameDomAt`, `WalkTele.out`): the crest is framed, the
outputs are framed at their levels, the rest past them, and at a field prefix `xs` fitting the
crest's opened domains at the frame of holes `hs` in their types, the next output reads as the
next opened domain. -/
theorem _root_.ConLeche.SpecWF.walkOut (W : ConLeche.SpecWF env s) (m : EnvModel V env)
    (hoff : OffBase env m.M) (mF : EnvModel V (s.env₁ env)) (hagF : AgreeOn env m.M mF.M)
    (hoffF : OffBase (s.env₁ env) mF.M) (ψ : Name → Nat) {ps : List V}
    (hps : FitsS ((BlockData.ofRun m.M s.p []).params ψ) ps) {hs : List V}
    (hH : ∀ i, i < s.p.k → hs.getD i empty ∈ˢ (BlockData.ofRun m.M s.p []).toLfp.holeTy ψ ps i)
    {i j : Nat} {ms : ConLeche.MemberShape} {ct : ConstantVal × Nat}
    (hms : s.p.members[i]? = some ms) (hct : ms.ctors[j]? = some ct) {nds : List Expr}
    {cur : Expr} (CW : ConLeche.CtorWalk (s.env₁ env) s.p i j ct nds cur) :
    Frame (s.p.nP + s.p.k) (rootCrest s.p (s.env₁ env) i j) ∧ nds.length = ct.2 ∧
      Frame (s.p.nP + s.p.k + ct.2) cur ∧
      (∀ l nd, nds[l]? = some nd → Frame (s.p.nP + s.p.k + l) nd) ∧
      ∀ (xs : List V) (nd : Expr), nds[xs.length]? = some nd →
        (∀ l, l < xs.length → xs.getD l empty ∈ˢ
          evalF mF.M ψ (openDomE (rootCrest s.p (s.env₁ env) i j) (s.p.nP + s.p.k) l)
            (blockFrame s.p.nP s.p.k ps hs (xs.take l))) →
        evalF mF.M ψ nd (blockFrame s.p.nP s.p.k ps hs xs) =
          evalF mF.M ψ (openDomE (rootCrest s.p (s.env₁ env) i j) (s.p.nP + s.p.k) xs.length)
            (blockFrame s.p.nP s.p.k ps hs xs) := by
  have hi : i < s.p.k := (List.getElem?_eq_some_iff.mp hms).1
  obtain ⟨hokC, -⟩ := W.ctor i j ms ct hms hct
  obtain ⟨rest, hop0, -⟩ := W.canonParams
  have hok : ∀ ms ∈ s.p.members, ConLeche.ConstOk env ms.cvT := fun ms hms => by
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hms
    exact (W.former c _ (List.getElem?_eq_getElem hc)).1
  have hbody : ∀ t, t < s.p.k → ∃ (u : Level) (bs : List Expr),
      (blkMem s.p t).cvT.type.stripPis (s.p.nP + (blkMem s.p t).nIdx) = some (bs, .sort u) ∧
      ∀ ψ : Name → Nat, u.eval ψ = s.p.resSort.eval ψ :=
    fun t ht => (W.former t _ (blkMem_getElem? ht)).2
  obtain ⟨ty, u, hinf, hsort⟩ := CW.isType
  obtain ⟨hfrC, hdom⟩ := crest_frameDomAt m mF hoff hagF hoffF hok hbody
    (fun t ht ψ ps => W.formerParsFit m hoff ht ψ ps) (by omega) hop0 CW.holes hokC.noFvar
    hokC.closed CW.crest hinf hsort ψ hps hH
  obtain ⟨hfres, hall⟩ := WalkTele.out (redSoundS_of mF hoffF ψ) CW.walk hfrC hdom
  have hlen := CW.walk.length
  refine ⟨hfrC, hlen, hfres, fun l nd h => (hall l nd h).1, fun xs nd hnd hfit => ?_⟩
  have hxl : xs.length ≤ ct.2 := by
    rw [← hlen]; exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp hnd).1
  have hch := chainS_blockFrame (M := mF.M) (φ := ψ) (nP := s.p.nP) (k := s.p.k) (ps := ps)
    (hs := hs) xs ct.2 (rootCrest s.p (s.env₁ env) i j) []
    (fun σ => σ = blockFrame s.p.nP s.p.k ps hs []) rfl hxl CW.walk.stripPis
    (fun l hl => by simpa using hfit l hl)
  simp only [List.length_nil, Nat.add_zero, List.nil_append] at hch
  exact (hall xs.length nd hnd).2 _ hch

/-- **A plain class's declared field telescope in `M'` is the walk's crest at `M'`'s holes**:
constructor `(t, j)` is member `i`'s `j`-th, `ct`, and `ftOf M'` is the flat telescope of the
crest's opened domains at the frames of the holes `hsOf M'`, read in a model `mF` of the formers'
environment agreeing with `M'` there. -/
theorem _root_.ConLeche.SpecWF.ftOf_teleEq (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (mF : EnvModel V (s.env₁ env)) {M' : Name → List Nat → V}
    (hagF₁ : AgreeOn (s.env₁ env) mF.M M') {φ : Name → Nat} {ps : List V}
    (hps : ps.length = s.g.nP) {t j : Nat} (ht : t < s.g.cls.length)
    (hts : t < s.g.slots.length) (hj : j < (s.g.ctors.getD t []).length) :
    ∃ i ms ct, (s.g.cls.getD t default).member = some i ∧ s.p.members[i]? = some ms ∧
      ms.ctors[j]? = some ct ∧ (ctorAt s.g t j).nF = ct.2 ∧
      TeleEq (ftOf M' φ s.g ps t j)
        (teleOfDom (fun l pre hs => evalF mF.M φ
            (openDomE (rootCrest s.p (s.env₁ env) i j) (s.p.nP + s.p.k) l)
            (blockFrame s.p.nP s.p.k ps hs pre))
          (hsOf M' φ s.p ps) 0 (ctorAt s.g t j).nF []) := by
  obtain ⟨ms, -, -, hcds, -, hcctors, i, hmi, hmsi, -, -⟩ := W.memberAt hplainB ht
  have hik : i < s.p.k := (List.getElem?_eq_some_iff.mp hmsi).1
  have hbm : blkMem s.p i = ms := blkMem_of_getElem? hmsi
  obtain ⟨ctor, hctorj, -, hxnF, hD⟩ := W.ctorOf hts hj
  have hD' : ConLeche.instPisWith (s.g.cls.getD t default).ds ctor.1.type =
      some (ctorAt s.g t j).tyD := by
    have : ConLeche.targetCtorAt (s.g.cls.getD t default) ctor.1 = ctor.1.type := by
      unfold ConLeche.targetCtorAt; rw [hmi]
    rwa [this] at hD
  rw [hcctors] at hctorj
  refine ⟨i, ms, ctor, hmi, hmsi, hctorj, hxnF, ?_⟩
  obtain ⟨hokC, -⟩ := W.ctor i j ms ctor hmsi hctorj
  obtain ⟨nds, cur, CW, -⟩ := W.walked i j ms ctor hmsi hctorj
  have hbc : blkCtor s.p i j = ctor := by
    unfold blkCtor; rw [hbm, List.getD_eq_getElem?_getD, hctorj]; rfl
  subst hbc
  have hfC := hokC.noFvar
  -- the parameters
  obtain ⟨hpl, hpv⟩ := W.params_fvars
  have hdb : ∀ a ∈ (s.g.cls.getD t default).ds, a.looseBVarsBounded 0 = true := by
    intro a ha
    rw [hcds] at ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take ha)
    obtain ⟨ty, he⟩ := hpv k _ (List.getElem?_eq_getElem hk)
    rw [he]; rfl
  have hdl : (s.g.cls.getD t default).ds.length = s.p.nP := by
    rw [hcds, List.length_take, hpl]; omega
  have hdv0 : (s.g.cls.getD t default).ds.map (eval M' φ (setFs σ₀ 0 ps) ρ₀) = ps := by
    rw [hcds]
    exact (W.params_eval (by rw [hps, W.gnP]; exact Nat.le_refl _) ρ₀).trans
      (List.take_of_length_le (by rw [hps, W.gnP]; exact Nat.le_refl _))
  have hsτ0 : ((blkCtor s.p i j).1.type.stripPis (s.p.nP + (blkCtor s.p i j).2)).isSome
      = true := by
    obtain ⟨-, bs, es, hst⟩ := W.ctor i j ms _ hmsi hctorj
    rw [hst]; rfl
  have hsτ' : ((blkCtor s.p i j).1.type.stripPis
      ((s.g.cls.getD t default).ds.length + (ctorAt s.g t j).nF)).isSome = true := by
    rw [hdl, hxnF]; exact hsτ0
  have hti := (evalTele_instPisWith (M := M') (φ := φ) (setFs σ₀ 0 ps) _ ρ₀ _ hD' hdb hsτ').1
  -- the crest
  obtain ⟨rest, hop0, -⟩ := W.canonParams
  obtain ⟨A, hA, hE⟩ := walkCrest_canon hop0 CW.holes CW.crest
  have hres : A.constsResolve (s.env₁ env) = true := nestCanonCrest_constsResolve hokC.resolves hA
  have hstA : (A.stripPis (blkCtor s.p i j).2).isSome = true := by
    rw [← stripPis_isSome_erasedEq _ hE]; exact CW.walk.stripPis
  have hok : ∀ ms ∈ s.p.members, ConLeche.ConstOk env ms.cvT := fun ms hms => by
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hms
    exact (W.former c _ (List.getElem?_eq_getElem hc)).1
  obtain ⟨hwC, -, -⟩ := rootCrest_frame (fun ms hms => (hok ms hms).noFvar)
    (fun ms hms => (hok ms hms).closed) ⟨rest, hop0⟩ CW.holes hik hfC hokC.closed CW.crest
  rw [rootCtx_hiAt] at hwC
  have hpl' : ps.length = s.p.nP := by rw [hps, W.gnP]
  have hcrest := ctorTy_crest (M := M') (φ := φ) hpl' hfC hsτ0 hA σ₀
  unfold ftOf
  rw [hti, hdv0, hdl, evalTele_fvar_irrel _ σ₀ _ _ (hasFvar_piBody _ hfC)]
  revert hcrest hstA
  generalize (ctorAt s.g t j).nF = n at hxnF ⊢
  subst hxnF
  intro hstA hcrest
  rw [hcrest, ← evalTele_congr_M hagF₁ _ _ hres]
  exact crest_teleEq_openDom hstA hE hwC φ hpl' (hsOf_length M' φ s.p ps)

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

/-- **A plain class's declared field domain in `M'`, at a prefix fit, is the walk's output read
at `M'`'s holes** (`SpecWF.ftOf_teleEq` + `SpecWF.walkOut`): constructor `(t, j)` is member `i`'s
`j`-th, walked to `nds` with rest `cur` (`SpecWF.walked`, returned), and the next declared field set
is the next output read in `mF` at the frame of `M'`'s holes and the prefix.  `hpf`: the
parameters fit the block's; `hH`: `M'`'s holes lie in their types. -/
theorem _root_.ConLeche.SpecWF.ftOf_walked (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) {M' : Name → List Nat → V}
    (mF : EnvModel V (s.env₁ env)) (hagF : AgreeOn env m.M mF.M)
    (hoffF : OffBase (s.env₁ env) mF.M) (hagF₁ : AgreeOn (s.env₁ env) mF.M M')
    {φ : Name → Nat} {ps : List V} (hps : ps.length = s.g.nP)
    (hpf : FitsS ((BlockData.ofRun m.M s.p []).params φ) ps)
    (hH : ∀ i, i < s.p.k → (hsOf M' φ s.p ps).getD i empty ∈ˢ
      (BlockData.ofRun m.M s.p []).toLfp.holeTy φ ps i)
    {t j : Nat} (ht : t < s.g.cls.length) (hts : t < s.g.slots.length)
    (hj : j < (s.g.ctors.getD t []).length) :
    ∃ i nds cur, (s.g.cls.getD t default).member = some i ∧
      ConLeche.CtorWalk (s.env₁ env) s.p i j (blkCtor s.p i j) nds cur ∧
      (ctorAt s.g t j).tyN = (ConLeche.closeTelescope nds (s.p.nP + s.p.k) cur).replaceFVars
        (ConLeche.nestHoleImg (rootCtx s.p (s.env₁ env)) []) ∧
      nds.length = (ctorAt s.g t j).nF ∧ Frame (s.p.nP + s.p.k + nds.length) cur ∧
      (∀ l nd, nds[l]? = some nd → Frame (s.p.nP + s.p.k + l) nd ∧
        nd.constsResolve (s.env₁ env) = true) ∧
      (∀ l nd, nds[l]? = some nd → ((ctorAt s.g t j).kinds.getD l .ordinary = .ordinary ↔
        nd.nestOcc s.p.memberNames s.p.nP (s.p.nP + s.p.k) = false)) ∧
      (∀ l nd t' tele, nds[l]? = some nd →
        (ctorAt s.g t j).kinds.getD l .ordinary = .recursive t' tele →
        (s.g.cls.getD t' default).member.isSome = true →
        ∃ t₀, (s.g.cls.getD t' default).member = some t₀ ∧
          ConLeche.WalkRecShape (rootCtx s.p (s.env₁ env)) (s.p.nP + s.p.k)
            (s.p.nP + s.p.k + l) t₀ nd ∧ nd.piArity = tele) ∧
      ∀ (as : List V), FitsP (ftOf M' φ s.g ps t j) as → ∀ nd, nds[as.length]? = some nd →
        teleNth (ftOf M' φ s.g ps t j) as.length as =
          evalF mF.M φ nd (blockFrame s.p.nP s.p.k ps (hsOf M' φ s.p ps) as) := by
  obtain ⟨i, ms, ct, hmi, hmsi, hct, hnF, hTE⟩ := W.ftOf_teleEq hplainB mF hagF₁ hps ht hts hj
  obtain ⟨nds, cur, CW, htyN⟩ := W.walked i j ms ct hmsi hct
  obtain ⟨-, hlen, hfres, hfnd, hO⟩ := W.walkOut m hoff mF hagF hoffF φ hpf hH hmsi hct CW
  have hbc : blkCtor s.p i j = ct := by
    unfold blkCtor; rw [blkMem_of_getElem? hmsi, List.getD_eq_getElem?_getD, hct]; rfl
  refine ⟨i, nds, cur, hmi, hbc ▸ CW, (htyN t _ hmi (ctorAt_getElem? hts hj)).1, by rw [hlen, hnF],
    by rw [hlen]; exact hfres, fun l nd h => ⟨hfnd l nd h, CW.resolves nd (List.mem_of_getElem? h)⟩,
    (htyN t _ hmi (ctorAt_getElem? hts hj)).2.1, (htyN t _ hmi (ctorAt_getElem? hts hj)).2.2,
    fun as hfa nd hnd => ?_⟩
  have hxl : as.length < (ctorAt s.g t j).nF := by
    rw [hnF, ← hlen]; exact (List.getElem?_eq_some_iff.mp hnd).1
  have hdom : ∀ i', i' < (ctorAt s.g t j).nF → ∀ bs : List V, bs.length = i' →
      teleNth (teleOfDom (fun l pre hs => evalF mF.M φ
            (openDomE (rootCrest s.p (s.env₁ env) i j) (s.p.nP + s.p.k) l)
            (blockFrame s.p.nP s.p.k ps hs pre)) (hsOf M' φ s.p ps) 0 (ctorAt s.g t j).nF [])
          i' bs =
        evalF mF.M φ (openDomE (rootCrest s.p (s.env₁ env) i j) (s.p.nP + s.p.k) i')
          (blockFrame s.p.nP s.p.k ps (hsOf M' φ s.p ps) bs) := by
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

end Spec

end ConLeche.Unique
