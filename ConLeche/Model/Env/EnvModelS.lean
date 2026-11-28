module

public import ConLeche.Semantics.EvalWD
public import ConLeche.Verify.EnvWF

public section

/-!
# `EnvModelS` — the environment model with set-valued constants (task NOTERM, design spike)

The replacement of `EnvModel`'s Term-valued leaf valuation `acval`: a model is the public
statement's own `M : Name → List Nat → V` (`ConLeche/IsModel.lean`), and its laws are stated
over `eval`/`WellDenoted` (`Semantics/Eval.lean`, `Semantics/EvalWD.lean`) at a stored
constant's OWN level parameters, positionally (`Level.assign ps vals`) — the shape of the
public `ModelOf` clause.  So:

* no leaf is a term, so there is no closedness (`cval_closed`), no leaf grading
  (`acval_wellDenoted`), no parameter footprint (`acval_params`: a positional model reads its
  levels by position) and no `LeavesAlike`;
* a use site reads a law through `eval_instLevels_assign` (`EnvModelS.const_at`,
  `EnvModelS.defn_at`), at any free-variable and bound-variable valuation (a stored term is
  closed and free-variable-free);
* environment growth is `EnvModelS.agree`: the laws of the old constants hold in every model
  agreeing with this one on the stored names (`eval_congr_M`, `WD_congr_M`).

Only the two laws the spike's rules read are here (the types and the definitions); the
inductive, basis, literal and projection laws of `Model/Env/Laws.lean` move over in the
porting lanes, each restated on values in this shape (see `_tmp/noterm/RECIPE.md`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal ReducibilityHint ρ₀)

universe w

variable (V : Type w) [SetTheory V]

/-- The free-variable valuation a stored (free-variable-free) term is read at. -/
noncomputable abbrev σ₀ : Nat → V := fun _ => empty

/-- **The environment model** (see the module docstring). -/
structure EnvModelS (env : Env) where
  /-- the shared, model-free environment well-formedness -/
  wf : EnvWF env
  /-- the model: a set per constant per list of level values -/
  M : Name → List Nat → V
  /-- every stored constant's type is a graded type holding it, at every level values -/
  const_ty : ∀ n ci, env.find? n = some ci →
    ∀ vals : List Nat, vals.length = ci.toConstantVal.levelParams.length →
      WellDenotedTy M (Level.assign ci.toConstantVal.levelParams vals) (σ₀ V) ρ₀
          ci.toConstantVal.type ∧
        M n vals ∈ˢ eval M (Level.assign ci.toConstantVal.levelParams vals) (σ₀ V) ρ₀
          ci.toConstantVal.type
  /-- every stored definition is its graded value, at every level values -/
  defn : ∀ n cv value hint, env.find? n = some (.defnInfo cv value hint) →
    ∀ vals : List Nat, vals.length = cv.levelParams.length →
      M n vals = eval M (Level.assign cv.levelParams vals) (σ₀ V) ρ₀ value ∧
        WellDenoted M (Level.assign cv.levelParams vals) (σ₀ V) ρ₀ value

variable {V}

/-- **A stored constant at a use site**: its instantiated type is a graded type holding it, at
every valuation. -/
theorem EnvModelS.const_at {env : Env} (m : EnvModelS V env) {n : Name} {ci : ConstantInfo}
    (hf : env.find? n = some ci) {us : List Level}
    (hus : us.length = ci.toConstantVal.levelParams.length)
    (φ : Name → Nat) (σ : Nat → V) (ρ : Nat → V) :
    WellDenotedTy m.M φ σ ρ
        (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) ∧
      eval m.M φ σ ρ (.const n us) ∈ˢ eval m.M φ σ ρ
        (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) := by
  obtain ⟨hnf, hlp, -, hlb, -⟩ := m.wf.consts _ (ConLeche.Env.find?_mem hf)
  obtain ⟨⟨hwd, hty⟩, hmem⟩ := m.const_ty n ci hf (us.map (Level.eval φ)) (by simpa using hus)
  have he : eval m.M φ σ ρ
      (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
      = eval m.M (Level.assign ci.toConstantVal.levelParams (us.map (Level.eval φ))) (σ₀ V) ρ₀
          ci.toConstantVal.type := by
    rw [eval_instLevels_assign hus hlp, eval_fvar_irrel hnf σ (σ₀ V), eval_closed hlb ρ ρ₀]
  refine ⟨⟨?_, by rw [he]; exact hty⟩, by rw [he, eval_const]; exact hmem⟩
  rw [WD_instLevels_assign hus hlp, WD_fvar_irrel hnf σ (σ₀ V), WD_closed hlb ρ ρ₀]
  exact hwd

/-- **A stored definition at a use site**: the constant is its instantiated value, which is
graded, at every valuation. -/
theorem EnvModelS.defn_at {env : Env} (m : EnvModelS V env) {n : Name} {cv : ConstantVal}
    {value : Expr} {hint : ReducibilityHint} (hf : env.find? n = some (.defnInfo cv value hint))
    {us : List Level} (hus : us.length = cv.levelParams.length)
    (φ : Name → Nat) (σ : Nat → V) (ρ : Nat → V) :
    eval m.M φ σ ρ (.const n us) =
        eval m.M φ σ ρ (value.instantiateLevelParams cv.levelParams us) ∧
      WellDenoted m.M φ σ ρ (value.instantiateLevelParams cv.levelParams us) := by
  obtain ⟨-, -, -, -, hd, -⟩ := m.wf.consts _ (ConLeche.Env.find?_mem hf)
  obtain ⟨hnf, hlp, -, hlb⟩ := hd cv value hint rfl
  obtain ⟨heq, hwd⟩ := m.defn n cv value hint hf (us.map (Level.eval φ)) (by simpa using hus)
  refine ⟨?_, ?_⟩
  · rw [eval_const, heq, eval_instLevels_assign hus hlp, eval_fvar_irrel hnf σ (σ₀ V),
      eval_closed hlb ρ ρ₀]
  · rw [WD_instLevels_assign hus hlp, WD_fvar_irrel hnf σ (σ₀ V), WD_closed hlb ρ ρ₀]
    exact hwd

/-- **Environment growth**: the laws hold in every model agreeing with `m.M` on the stored
names — the stored types and values resolve in `env` (`EnvWF`), so they read alike.  The
extension of an environment by a constant builds `M'` (the old `M` on the old names, the new
constant's set on its own) and proves the new constant's laws; the old ones are this. -/
noncomputable def EnvModelS.agree {env : Env} (m : EnvModelS V env)
    {M' : Name → List Nat → V} (hM : AgreeOn env m.M M') : EnvModelS V env where
  wf := m.wf
  M := M'
  const_ty := by
    intro n ci hf vals hlen
    obtain ⟨-, -, hcr, -, -⟩ := m.wf.consts _ (ConLeche.Env.find?_mem hf)
    obtain ⟨⟨hwd, hty⟩, hmem⟩ := m.const_ty n ci hf vals hlen
    have hn : (env.find? n).isSome = true := by rw [hf]; rfl
    refine ⟨⟨(WD_congr_M hM ρ₀ hcr).mp hwd, ?_⟩, ?_⟩
    · rw [← eval_congr_M hM ρ₀ hcr]; exact hty
    · rw [← eval_congr_M hM ρ₀ hcr, ← hM n hn]; exact hmem
  defn := by
    intro n cv value hint hf vals hlen
    obtain ⟨-, -, -, -, hd, -⟩ := m.wf.consts _ (ConLeche.Env.find?_mem hf)
    obtain ⟨-, -, hcr, -⟩ := hd cv value hint rfl
    obtain ⟨heq, hwd⟩ := m.defn n cv value hint hf vals hlen
    have hn : (env.find? n).isSome = true := by rw [hf]; rfl
    exact ⟨by rw [← hM n hn, heq, eval_congr_M hM ρ₀ hcr], (WD_congr_M hM ρ₀ hcr).mp hwd⟩

end ConLeche.Model
