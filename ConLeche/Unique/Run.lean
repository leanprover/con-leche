module

import ConLeche.Unique.Bare
import ConLeche.Verify.Inductives.BlockRunView
import ConLeche.Verify.Inductives.BlockAccept
public import ConLeche.Model.Inductives.BlockStep
import ConLeche.Unique.Extend
public import ConLeche.Verify.Inductives.TargetAuxFire
import ConLeche.Model.Capstone
import ConLeche.Model.Inductives.GenRecTyping
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Cached.GenRecC
import ConLeche.Verify.Cached.PureRun

public section

/-!
# The stream's recursors read in another model of the block (task #643)

At an accepted block's constructors' environment `envC` (`SpecWF`), a valuation `M'` agreeing
with an `EnvModel` of `envC` and holding every generated recursor name in its generated type reads
each stream rule's right-hand side as the generated rule's (`streamRhs_agree`): the comparison
environment (`envR`) is modelled with `M'`'s recursors (`bareRecs_leaves`), the spec's `RuleOk`
is read there by the rules soundness (`RuleOk.eval`), and both sides resolve at that environment,
where the model is `M'`.  The recursor types are read alike (`SpecWF.reads`).
-/

namespace ConLeche.Unique
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape TargetMajor σ₀ ρ₀ pureOps
  mkFEnv)

universe w

variable {V : Type w} [SetTheory V]

/-- **The comparison environment, valued by `M'`'s recursors**: `M'` agrees with a model of the
constructors' environment there and holds every generated recursor in its generated type; then
the comparison environment (`envR`) has a model that is `M'` on every name it resolves. -/
theorem bareModel {env : Env} {s : ConLeche.BlockSpec} (h : ConLeche.SpecWF env s)
    (mC : EnvModel V (s.envC env)) (hoffC : OffBase (s.envC env) mC.M)
    {M' : Name → List Nat → V} (hag : AgreeOn (s.envC env) mC.M M')
    (hrow : ∀ g ∈ s.out, ∀ vals : List Nat, vals.length = g.1.levelParams.length →
      M' g.1.name vals ∈ˢ eval M' (Level.assign g.1.levelParams vals) σ₀ ρ₀ g.1.type) :
    ∃ mB : EnvModel V (s.envR env), OffBase (s.envR env) mB.M ∧ AgreeOn (s.envR env) mB.M M' ∧
      AgreeOn (s.envC env) mC.M mB.M := by
  have hok : ∀ g ∈ s.out, ConLeche.ConstOk (s.envC env) g.1 := fun g hg => by
    obtain ⟨i, rc, hr, ho⟩ := h.outIdx hg
    exact (h.outRec hr ho).2.1
  have hndO : (s.out.map (·.1.name)).Nodup := h.outNames ▸ h.recNodup
  have hname : ∀ g ∈ s.out, ∃ rc ∈ s.p.recs, g.1.name = rc.cvR.name := fun g hg => by
    have : g.1.name ∈ s.p.recs.map (·.cvR.name) := h.outNames ▸ List.mem_map_of_mem hg
    obtain ⟨rc, hrc, he⟩ := List.mem_map.mp this
    exact ⟨rc, hrc, he.symm⟩
  obtain ⟨mB, hMB, hagCB, hoffB⟩ := bareRecs_leaves (q := s.p) mC hoffC
    (fun g hg => (hok g hg).fresh) hndO
    (fun g hg => by obtain ⟨rc, hrc, he⟩ := hname g hg; rw [he]; exact h.recUnres rc hrc)
    (fun g hg => by obtain ⟨rc, hrc, he⟩ := hname g hg; rw [he]; exact h.unresR rc hrc)
    h.wfR (fun g hg => (hok g hg).resolves) M'
    (fun g hg vals hvl => by
      refine ⟨(hok g hg).wdTy mC hoffC _, ?_⟩
      rw [eval_congr_M hag ρ₀ (hok g hg).resolves]
      exact hrow g hg vals hvl)
  refine ⟨mB, hoffB, fun n hn => ?_, hagCB⟩
  rw [hMB]
  by_cases ho : n ∈ s.out.map (·.1.name)
  · simp only [withRecs, ho, ↓reduceIte]
  · simp only [withRecs, ho, ↓reduceIte]
    refine hag n ?_
    rcases find?_consBlockRecsBare_pos (Option.get_mem hn) with hC | ⟨j, t, hj, hnm, -⟩
    · rw [hC]; rfl
    · exact absurd (hnm ▸ List.mem_map_of_mem (List.mem_of_getElem? hj)) ho

/-- **A stream rule's right-hand side is the generated one's in `M'`** (see the module
docstring): `M'` agrees with a model of the constructors' environment there and holds every
generated recursor in its generated type; the rule's `RuleOk` is read at the comparison
environment's model (`RuleOk.eval`), where both sides resolve. -/
theorem streamRhs_agree {env : Env} {s : ConLeche.BlockSpec} (h : ConLeche.SpecWF env s)
    (mC : EnvModel V (s.envC env)) (hoffC : OffBase (s.envC env) mC.M)
    {M' : Name → List Nat → V} (hag : AgreeOn (s.envC env) mC.M M')
    (hrow : ∀ g ∈ s.out, ∀ vals : List Nat, vals.length = g.1.levelParams.length →
      M' g.1.name vals ∈ˢ eval M' (Level.assign g.1.levelParams vals) σ₀ ρ₀ g.1.type)
    {j : Nat} {rc : ConLeche.RecShape} {g : ConstantVal × TargetMajor × List Expr}
    (hr : s.p.recs[j]? = some rc) (hg : s.out[j]? = some g)
    {i : Nat} {r : ConLeche.RecRule} {gi : Expr} (hri : rc.rules[i]? = some r)
    (hgi : g.2.2[i]? = some gi) (φ : Name → Nat) :
    eval M' φ σ₀ ρ₀ r.rhs = eval M' φ σ₀ ρ₀ gi := by
  obtain ⟨mB, hoffB, hagB, -⟩ := bareModel h mC hoffC hag hrow
  have R := h.recs j rc g hr hg
  obtain ⟨c, hc⟩ : ∃ c, g.2.1.ctors[i]? = some c :=
    ⟨_, List.getElem?_eq_getElem (by rw [← R.nCtors]; exact (List.getElem?_eq_some_iff.mp hri).1)⟩
  obtain ⟨-, -, -, hok⟩ := R.rule i r c gi hri hc hgi
  have hgm := List.mem_of_getElem? hg
  have hgim := List.mem_of_getElem? hgi
  have hgR := h.outResolves g hgm gi hgim
  have hres : r.rhs.constsResolve (s.envR env) = true := by
    rcases hok with heq | ⟨-, -, -, -, hres, -⟩
    · rw [heq]; exact hgR
    · exact hres
  rw [← eval_congr_M hagB ρ₀ hres, ← eval_congr_M hagB ρ₀ hgR]
  exact hok.eval mB hoffB (h.outClosed g hgm gi hgim).1 φ

/-- **A stream recursor's type agrees binder-wise with the generated one in `M'`**: the
comparison (`StreamRecOk.ty`) has them equal, or binder by binder up to the major (`RecTyOk`,
read by `RecTyOk.sem` at the comparison environment's model); so their first `k ≤ mI + 1`
binders have one telescope of values. -/
theorem streamTy_tele {env : Env} {s : ConLeche.BlockSpec} (h : ConLeche.SpecWF env s)
    (mC : EnvModel V (s.envC env)) (hoffC : OffBase (s.envC env) mC.M)
    {M' : Name → List Nat → V} (hag : AgreeOn (s.envC env) mC.M M')
    (hrow : ∀ g ∈ s.out, ∀ vals : List Nat, vals.length = g.1.levelParams.length →
      M' g.1.name vals ∈ˢ eval M' (Level.assign g.1.levelParams vals) σ₀ ρ₀ g.1.type)
    {j : Nat} {rc : ConLeche.RecShape} {g : ConstantVal × TargetMajor × List Expr}
    (hr : s.p.recs[j]? = some rc) (hg : s.out[j]? = some g) (φ : Name → Nat) {k : Nat}
    (hk : k ≤ rc.mI + 1) :
    SetTheory.Tower.TeleEq (evalTele M' φ σ₀ k ρ₀ rc.cvR.type) (evalTele M' φ σ₀ k ρ₀ g.1.type) := by
  rcases (h.recs j rc g hr hg).ty with heq | hck
  · rw [heq]; exact SetTheory.Tower.TeleEq.refl _
  obtain ⟨mB, hoffB, hagB, hagCB⟩ := bareModel h mC hoffC hag hrow
  obtain ⟨-, hok, -⟩ := h.outRec hr hg
  have hGr := hok.resolves
  have hGw : ∀ ψ : Name → Nat, WellDenotedTy mB.M ψ σ₀ ρ₀ g.1.type := fun ψ => by
    have hW := hok.wdTy mC hoffC ψ
    exact ⟨(WD_congr_M hagCB ρ₀ hGr).mp hW.1, by rw [← eval_congr_M hagCB ρ₀ hGr]; exact hW.2⟩
  have hck' := hck
  obtain ⟨-, -, -, -, hSr, -, sfvs, srest, gfvs, grest, hopS, hopG, -, -⟩ := hck'
  obtain ⟨-, hte, -, -⟩ := ConLeche.RecTyOk.sem mB hoffB (.inr hck) hok.closed hGw φ
  have h' := teleEq_evalTele_le _ k hk ρ₀ _ _ (stripPis_of_openPisAtFvars _ hopS)
    (stripPis_of_openPisAtFvars _ hopG) hte
  rwa [evalTele_congr_M hagB k ρ₀ hSr, ← evalTele_congr_M hagCB k ρ₀ hGr,
    evalTele_congr_M hag k ρ₀ hGr] at h'

/-- **The stream's recursors read in a model of the block**, from the spec: `M'` agrees with a
model of the constructors' environment and holds the stream's recursors in their types.  Then
the stream and generated recursor types have one value in `M'` (`ConstOk.eval_defEq` of
`SpecWF.recTy`'s definitional equality), and so do a stream rule's right-hand side and the
generated rule's (`streamRhs_agree`), and the types' first binders (`streamTy_tele`). -/
theorem _root_.ConLeche.SpecWF.reads {env : Env} {s : ConLeche.BlockSpec}
    (h : ConLeche.SpecWF env s) {envC : Env} (hE : s.envC env = envC)
    (mC : EnvModel V envC) (hoffC : OffBase envC mC.M)
    {M' : Name → List Nat → V} (hag : AgreeOn envC mC.M M')
    (hR : ∀ rc ∈ s.p.recs, ∀ vals : List Nat, vals.length = rc.cvR.levelParams.length →
      M' rc.cvR.name vals ∈ˢ eval M' (Level.assign rc.cvR.levelParams vals) σ₀ ρ₀ rc.cvR.type) :
    (∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConstantVal × TargetMajor × List Expr),
      s.p.recs[j]? = some rc → s.out[j]? = some g →
        ∀ φ : Name → Nat, eval M' φ σ₀ ρ₀ rc.cvR.type = eval M' φ σ₀ ρ₀ g.1.type) ∧
    (∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConstantVal × TargetMajor × List Expr),
      s.p.recs[j]? = some rc → s.out[j]? = some g →
      ∀ (i : Nat) (r : ConLeche.RecRule) (gi : Expr), rc.rules[i]? = some r →
        g.2.2[i]? = some gi → ∀ φ : Name → Nat,
          eval M' φ σ₀ ρ₀ r.rhs = eval M' φ σ₀ ρ₀ gi) ∧
    (∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConstantVal × TargetMajor × List Expr),
      s.p.recs[j]? = some rc → s.out[j]? = some g → ∀ (φ : Name → Nat) (k : Nat),
        k ≤ rc.mI + 1 →
        SetTheory.Tower.TeleEq (evalTele M' φ σ₀ k ρ₀ rc.cvR.type)
          (evalTele M' φ σ₀ k ρ₀ g.1.type)) := by
  subst hE
  have hty : ∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConstantVal × TargetMajor × List Expr),
      s.p.recs[j]? = some rc → s.out[j]? = some g →
        ∀ φ : Name → Nat, eval M' φ σ₀ ρ₀ rc.cvR.type = eval M' φ σ₀ ρ₀ g.1.type := by
    intro j rc g hr hg φ
    obtain ⟨-, hok, hd⟩ := h.outRec hr hg
    have hokR := h.recChecked rc (List.mem_of_getElem? hr)
    rw [← eval_congr_M hag ρ₀ hokR.resolves, ← eval_congr_M hag ρ₀ hok.resolves]
    exact hokR.eval_defEq mC hoffC hok hd φ
  have hrow : ∀ g ∈ s.out, ∀ vals : List Nat, vals.length = g.1.levelParams.length →
      M' g.1.name vals ∈ˢ eval M' (Level.assign g.1.levelParams vals) σ₀ ρ₀ g.1.type := by
    intro g hg vals hvl
    obtain ⟨j, rc, hr, hgj⟩ := h.outIdx hg
    obtain ⟨⟨gty, hgty⟩, -⟩ := h.outRec hr hgj
    have hn : g.1.name = rc.cvR.name := by rw [hgty]
    have hl : g.1.levelParams = rc.cvR.levelParams := by rw [hgty]
    rw [hn, ← hty j rc g hr hgj, hl]
    exact hR rc (List.mem_of_getElem? hr) vals (hl ▸ hvl)
  exact ⟨hty, fun j rc g hr hg i r gi hri hgi φ =>
    streamRhs_agree h mC hoffC hag hrow hr hg hri hgi φ,
    fun j rc g hr hg φ k hk => streamTy_tele h mC hoffC hag hrow hr hg φ hk⟩

/-- **The stream's recursors read in a model of the block, at a run** (task #643, handover item
1): `M'` agrees with the pre-block model on its environment, holds the formers, the constructors
(the point off their level count) and the stream's recursors in their types; the constructors'
environment then has a model `M'` agrees with (`blockCtors_leaves`), and `SpecWF.reads`
applies. -/
theorem _root_.ConLeche.RunView.reads {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hSF : ConLeche.Verify.StoredFacts env)
    (m : EnvModel V env) (hoff : OffBase env m.M)
    (hcov : LfpCover m []) (M' : Name → List Nat → V) (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < v.p₁.k → ∀ vals : List Nat, vals.length = v.p₁.lps.length →
      M' (blkMem v.p₁ c).cvT.name vals ∈ˢ
        eval M' (Level.assign v.p₁.lps vals) σ₀ ρ₀ (blkMem v.p₁ c).declared.type)
    (hC : ∀ c, c < v.p₁.k → ∀ j, j < (blkMem v.p₁ c).ctors.length → ∀ vals : List Nat,
      vals.length = v.p₁.lps.length →
      M' (blkCtor v.p₁ c j).1.name vals ∈ˢ
        eval M' (Level.assign v.p₁.lps vals) σ₀ ρ₀ (blkCtor v.p₁ c j).1.type)
    (hCoff : ∀ c, c < v.p₁.k → ∀ j, j < (blkMem v.p₁ c).ctors.length → ∀ vals : List Nat,
      vals.length ≠ v.p₁.lps.length → M' (blkCtor v.p₁ c j).1.name vals = pt)
    (hR : ∀ rc ∈ v.p₁.recs, ∀ vals : List Nat, vals.length = rc.cvR.levelParams.length →
      M' rc.cvR.name vals ∈ˢ eval M' (Level.assign rc.cvR.levelParams vals) σ₀ ρ₀ rc.cvR.type) :
    (∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConstantVal × TargetMajor × List Expr),
      v.p₁.recs[j]? = some rc → v.out[j]? = some g →
        ∀ φ : Name → Nat, eval M' φ σ₀ ρ₀ rc.cvR.type = eval M' φ σ₀ ρ₀ g.1.type) ∧
    (∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConstantVal × TargetMajor × List Expr),
      v.p₁.recs[j]? = some rc → v.out[j]? = some g →
      ∀ (i : Nat) (r : ConLeche.RecRule) (gi : Expr), rc.rules[i]? = some r →
        g.2.2[i]? = some gi → ∀ φ : Name → Nat,
          eval M' φ σ₀ ρ₀ r.rhs = eval M' φ σ₀ ρ₀ gi) ∧
    (∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConstantVal × TargetMajor × List Expr),
      v.p₁.recs[j]? = some rc → v.out[j]? = some g → ∀ (φ : Name → Nat) (k : Nat),
        k ≤ rc.mI + 1 →
        SetTheory.Tower.TeleEq (evalTele M' φ σ₀ k ρ₀ rc.cvR.type)
          (evalTele M' φ σ₀ k ρ₀ g.1.type)) := by
  obtain ⟨mC, -, -, -, hoffC, hagF⟩ := blockCtors_leaves m hoff hcov v.hInd v.hAt v.hlps v.hClps
    v.hresM v.hresC v.hnd v.hndC v.hCtors M' hag hF hC
  exact (v.specWF (v.genRunAt hSF R) hSF).reads (v.spec_envC _) mC hoffC (hagF hCoff) hR

end ConLeche.Unique
