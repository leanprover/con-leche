module

public import ConLeche.Model.Env.Lfp
public import ConLeche.Model.Env.BasisPinned

public section

/-!
# `EnvModel` — the environment model with set-valued constants (task NOTERM, design spike)

The replacement of `EnvModel`'s Term-valued leaf valuation `acval`: a model is the public
statement's own `M : Name → List Nat → V` (`ConLeche/IsModel.lean`), and its laws are stated
over `eval`/`WellDenoted` (`Semantics/Eval.lean`, `Semantics/EvalWD.lean`) at a stored
constant's OWN level parameters, positionally (`Level.assign ps vals`) — the shape of the
public `ModelOf` clause.  So:

* no leaf is a term, so there is no closedness (`cval_closed`), no leaf grading
  (`acval_wellDenoted`), no parameter footprint (`acval_params`: a positional model reads its
  levels by position) and no `LeavesAlike`;
* a use site reads a law through `eval_instLevels_assign` (`EnvModel.const_at`,
  `EnvModel.defn_at`), at any free-variable and bound-variable valuation (a stored term is
  closed and free-variable-free);
* environment growth is `EnvModel.agree`: the laws of the old constants hold in every model
  agreeing with this one on the stored names (`eval_congr_M`, `WD_congr_M`).

Beyond the types and the definitions, the structure carries every law `EnvModelM` carried,
restated on values (`Model/Env/Laws.lean`, `Model/Env/Lfp.lean`): the literal heads and
recurrences, `Eq`, the opaques, the fired ι contract, the tower projection law and the
recorded blocks' lfp clauses.  `EnvLaws` bundles the `Prop` laws, so that an extension that
builds a new model states them once.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal ReducibilityHint ρ₀ σ₀)

universe w

variable (V : Type w) [SetTheory V]

/-- **The environment laws on values** (`EnvModelM`'s fields past the types and the
definitions; see `Model/Env/Laws.lean`). -/
structure EnvLaws (env : Env) (M : Name → List Nat → V) : Prop where
  /-- every stored projection-table entry is a pinned pair entry with its block stored
  (model-free) -/
  proj_ok : ConLeche.ProjOkT env
  /-- every stored recursor rule's constructor is stored (model-free) -/
  rec_ctors : ConLeche.RecCtorsStored env
  /-- the two `Nat`-literal head facts -/
  nat_heads : NatHeads env M
  /-- the structural-`Nat` recurrences -/
  nat_ops : NatOps env M
  /-- the pin-certified WF operations' guarded recurrences -/
  div_mod : DivMod env M
  /-- the certified byte array operations' recurrences -/
  byte_ops : ByteOps env M
  /-- the string literal's UTF-8 law (task #657) -/
  str_law : StrLaw env M
  /-- `String.ofList`'s law (task #662) -/
  str_of_list : StrOfListLaw env M
  /-- `Char.ofNat`'s law (task #662) -/
  char_of_nat : CharOfNatLaw env M
  /-- the stored `Eq` is equality -/
  eq_law : EqLaw env M
  /-- the stored recursors' fired ι contracts -/
  rec_rules : RecRules env M
  /-- the compiler-trust opaques are the identity -/
  reduce_ops : ReduceOps env M
  /-- the stored projection tables' η laws and their entries' typing and ι laws -/
  tower_ok : ∀ φ : Name → Nat, TowerOk env M φ
  /-- every stored reserved-basis constant is a copy of its pin, valued by it (L4,
  `Model/Env/BasisPinned.lean`) -/
  basis_pinned : BasisPinned env M

/-- **The environment model** (see the module docstring). -/
structure EnvModel (env : Env) where
  /-- the shared, model-free environment well-formedness -/
  wf : EnvWF env
  /-- the model: a set per constant per list of level values -/
  M : Name → List Nat → V
  /-- every stored constant's type is a graded type holding it, at every level values -/
  const_ty : ∀ n ci, env.find? n = some ci →
    ∀ vals : List Nat, vals.length = ci.toConstantVal.levelParams.length →
      WellDenotedTy M (Level.assign ci.toConstantVal.levelParams vals) σ₀ ρ₀
          ci.toConstantVal.type ∧
        M n vals ∈ˢ eval M (Level.assign ci.toConstantVal.levelParams vals) σ₀ ρ₀
          ci.toConstantVal.type
  /-- every stored definition is its graded value, at every level values — of any length
  (`Level.assign` reads a missing value as `0`): a use at the wrong level count, which `eval`
  reads as junk, reads the value too, so a δ-step the checker takes without an arity check
  (`unwrapIdDefs`) is sound -/
  defn : ∀ n cv value hint, env.find? n = some (.defnInfo cv value hint) →
    ∀ vals : List Nat,
      M n vals = eval M (Level.assign cv.levelParams vals) σ₀ ρ₀ value ∧
        WellDenoted M (Level.assign cv.levelParams vals) σ₀ ρ₀ value
  /-- **a stored constructor at a wrong level count is the point** (`eval` reads such a use as
  junk; ι does not compare a fired constructor's level count at case 2, task NOTERM L3) -/
  ctor_arity : ∀ n cv nP nF T, env.find? n = some (.ctorInfo cv nP nF T) →
    ∀ vals : List Nat, vals.length ≠ cv.levelParams.length → M n vals = pt
  /-- the laws on values -/
  laws : EnvLaws V env M
  /-- **the recorded blocks** (a ghost list, filled by the uniform block install) -/
  lfpBlocks : List (LfpDatum V)
  /-- every recorded block's lfp clause and records -/
  lfp_ok : ∀ D ∈ lfpBlocks, LfpOk env M D

variable {V}

/-- **A stored constant at a use site**: its instantiated type is a graded type holding it, at
every valuation. -/
theorem EnvModel.const_at {env : Env} (m : EnvModel V env) {n : Name} {ci : ConstantInfo}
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
      = eval m.M (Level.assign ci.toConstantVal.levelParams (us.map (Level.eval φ))) σ₀ ρ₀
          ci.toConstantVal.type := by
    rw [eval_instLevels_assign hus hlp, eval_fvar_irrel hnf σ σ₀, eval_closed hlb ρ ρ₀]
  refine ⟨⟨?_, by rw [he]; exact hty⟩, by rw [he, eval_const]; exact hmem⟩
  rw [WD_instLevels_assign hus hlp, WD_fvar_irrel hnf σ σ₀, WD_closed hlb ρ ρ₀]
  exact hwd

/-- **A stored definition at a use site**: the constant is its instantiated value, which is
graded, at every valuation. -/
theorem EnvModel.defn_at {env : Env} (m : EnvModel V env) {n : Name} {cv : ConstantVal}
    {value : Expr} {hint : ReducibilityHint} (hf : env.find? n = some (.defnInfo cv value hint))
    {us : List Level} (hus : us.length = cv.levelParams.length)
    (φ : Name → Nat) (σ : Nat → V) (ρ : Nat → V) :
    eval m.M φ σ ρ (.const n us) =
        eval m.M φ σ ρ (value.instantiateLevelParams cv.levelParams us) ∧
      WellDenoted m.M φ σ ρ (value.instantiateLevelParams cv.levelParams us) := by
  obtain ⟨-, -, -, -, hd, -⟩ := m.wf.consts _ (ConLeche.Env.find?_mem hf)
  obtain ⟨hnf, hlp, -, hlb⟩ := hd cv value hint rfl
  obtain ⟨heq, hwd⟩ := m.defn n cv value hint hf (us.map (Level.eval φ))
  refine ⟨?_, ?_⟩
  · rw [eval_const, heq, eval_instLevels_assign hus hlp, eval_fvar_irrel hnf σ σ₀,
      eval_closed hlb ρ ρ₀]
  · rw [WD_instLevels_assign hus hlp, WD_fvar_irrel hnf σ σ₀, WD_closed hlb ρ ρ₀]
    exact hwd

/-- **Environment growth**: the type and definition laws hold in every model agreeing with
`m.M` on the stored names — the stored types and values resolve in `env` (`EnvWF`), so they read
alike.  The value laws and the block records are given for the new model (`hlaws`, `hlfp`):
their transports along `AgreeOn` are the installs' (the old `*_cons_fresh` lemmas, L6). -/
@[expose] noncomputable def EnvModel.agree {env : Env} (m : EnvModel V env)
    {M' : Name → List Nat → V} (hM : AgreeOn env m.M M') (hlaws : EnvLaws V env M')
    (hlfp : ∀ D ∈ m.lfpBlocks, LfpOk env M' D) : EnvModel V env where
  wf := m.wf
  M := M'
  laws := hlaws
  lfpBlocks := m.lfpBlocks
  lfp_ok := hlfp
  const_ty := by
    intro n ci hf vals hlen
    obtain ⟨-, -, hcr, -, -⟩ := m.wf.consts _ (ConLeche.Env.find?_mem hf)
    obtain ⟨⟨hwd, hty⟩, hmem⟩ := m.const_ty n ci hf vals hlen
    have hn : (env.find? n).isSome = true := by rw [hf]; rfl
    refine ⟨⟨(WD_congr_M hM ρ₀ hcr).mp hwd, ?_⟩, ?_⟩
    · rw [← eval_congr_M hM ρ₀ hcr]; exact hty
    · rw [← eval_congr_M hM ρ₀ hcr, ← hM n hn]; exact hmem
  ctor_arity := by
    intro n cv nP nF T hf vals hlen
    have hn : (env.find? n).isSome = true := by rw [hf]; rfl
    rw [← hM n hn]
    exact m.ctor_arity n cv nP nF T hf vals hlen
  defn := by
    intro n cv value hint hf vals
    obtain ⟨-, -, -, -, hd, -⟩ := m.wf.consts _ (ConLeche.Env.find?_mem hf)
    obtain ⟨-, -, hcr, -⟩ := hd cv value hint rfl
    obtain ⟨heq, hwd⟩ := m.defn n cv value hint hf vals
    have hn : (env.find? n).isSome = true := by rw [hf]; rfl
    exact ⟨by rw [← hM n hn, heq, eval_congr_M hM ρ₀ hcr], (WD_congr_M hM ρ₀ hcr).mp hwd⟩

/-- **The empty environment's model** (the fold's base case): every constant `∅`; every law
is vacuous. -/
@[expose] noncomputable def EnvModel.empty : EnvModel V Env.empty where
  wf := ⟨fun c hc => (by cases hc), fun c hc => (by cases hc), fun t ht => (by cases ht),
    fun c hc => (by cases hc), fun c hc => (by cases hc), fun c hc => (by cases hc)⟩
  M := fun _ _ => SetTheory.empty
  const_ty := fun n ci hf => by
    rw [show Env.empty.find? n = none from rfl] at hf; exact nomatch hf
  defn := fun n _ _ _ hf => by
    rw [show Env.empty.find? n = none from rfl] at hf; exact nomatch hf
  ctor_arity := fun n _ _ _ _ hf => by
    rw [show Env.empty.find? n = none from rfl] at hf; exact nomatch hf
  laws :=
    { proj_ok := ConLeche.ProjOkT.empty
      rec_ctors := ConLeche.RecCtorsStored.empty
      nat_heads := fun hg => by
        rw [show ConLeche.natLitSupported Env.empty = false from rfl] at hg; exact nomatch hg
      nat_ops := fun c _ ci hf => by
        rw [show Env.empty.find? c = none from rfl] at hf; exact nomatch hf
      div_mod := fun c _ ci hf => by
        rw [show Env.empty.find? c = none from rfl] at hf; exact nomatch hf
      byte_ops := fun c _ ci hf => by
        rw [show Env.empty.find? c = none from rfl] at hf; exact nomatch hf
      str_law := fun h => by
        rw [show ConLeche.strTableOk Env.empty = false from rfl] at h; exact nomatch h
      str_of_list := fun h => by
        rw [show Env.empty.find? ConLeche.stringOfListName = none from rfl] at h; exact nomatch h
      char_of_nat := fun h => by
        rw [show Env.empty.find? ConLeche.charOfNatName = none from rfl] at h; exact nomatch h
      eq_law := fun _ _ hf => by
        rw [show Env.empty.find? ConLeche.eqName = none from rfl] at hf; exact nomatch hf
      rec_rules := fun _ n _ _ _ _ _ hf => by
        rw [show Env.empty.find? n = none from rfl] at hf; exact nomatch hf
      reduce_ops := fun c _ cv hf => by
        rw [show Env.empty.find? c = none from rfl] at hf; exact nomatch hf
      tower_ok := fun _ =>
        { table := fun T tbl hf => by
            rw [show Env.empty.findTable? T = none from rfl] at hf; exact nomatch hf
          entry := fun T i entry hf => by
            rw [show Env.empty.findProj? T i = none from rfl] at hf; exact nomatch hf }
      basis_pinned := BasisPinned.empty _ }
  lfpBlocks := []
  lfp_ok := fun _ hD => nomatch hD

/-- **Record a block** (`EnvModelM.addLfp`): the block install's production step. -/
@[expose] noncomputable def EnvModel.addLfp {env : Env} (m : EnvModel V env) (D : LfpDatum V)
    (h : LfpOk env m.M D) : EnvModel V env :=
  { m with
    lfpBlocks := D :: m.lfpBlocks
    lfp_ok := fun D' hD' => by
      rcases List.mem_cons.mp hD' with rfl | h'
      · exact h
      · exact m.lfp_ok D' h' }

end ConLeche.Model
