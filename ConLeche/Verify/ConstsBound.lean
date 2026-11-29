module

public import ConLeche.Kernel.Checker
public import ConLeche.Verify.EnvWF
import ConLeche.Kernel.Core
import ConLeche.Verify.EnvWF

@[expose] public section

/-!
# `ConstsBound` — "every constant this term mentions is stored"

`ConstsBound`, its clause kit and its `instantiate1` closure fact: a model-free `Expr`/`Env`
predicate.
-/

namespace ConLeche.Verify

open ConLeche.Verify
open ConLeche (CheckMode Env Expr Name Level ConstantInfo
  natLitSupported strLitSupported)

/-- Every constant the expression mentions is bound in `env₀`
(hereditarily through annotations, like the leaf machinery). -/
def ConstsBound (env₀ : Env) : Expr → Prop
  | .const n _ => (env₀.find? n).isSome = true
  | .app f a => ConstsBound env₀ f ∧ ConstsBound env₀ a
  | .lam ty b => ConstsBound env₀ ty ∧ ConstsBound env₀ b
  | .forallE ty b => ConstsBound env₀ ty ∧ ConstsBound env₀ b
  | .letE t v b =>
      ConstsBound env₀ t ∧ ConstsBound env₀ v ∧ ConstsBound env₀ b
  | .proj _ _ e => ConstsBound env₀ e
  | .fvar _ ty => ConstsBound env₀ ty
  | _ => True
termination_by e => e.sizeF
decreasing_by all_goals first
  | (simp [ConLeche.Expr.sizeF]; omega)
  | simp [ConLeche.Expr.sizeF]

/-! ## The `ConstsBound` kit

The clause equations and the closure facts the binder cases need. -/

@[simp] theorem constsBound_const {env₀ : Env} {n : Name}
    {us : List Level} :
    ConstsBound env₀ (.const n us) ↔ (env₀.find? n).isSome = true := by
  rw [ConstsBound]

@[simp] theorem constsBound_app {env₀ : Env} {f a : Expr} :
    ConstsBound env₀ (.app f a) ↔
      ConstsBound env₀ f ∧ ConstsBound env₀ a := by
  rw [ConstsBound]

@[simp] theorem constsBound_lam {env₀ : Env} {ty b : Expr}
    :
    ConstsBound env₀ (.lam ty b) ↔
      ConstsBound env₀ ty ∧ ConstsBound env₀ b := by
  rw [ConstsBound]

@[simp] theorem constsBound_forallE {env₀ : Env}
    {ty b : Expr} :
    ConstsBound env₀ (.forallE ty b) ↔
      ConstsBound env₀ ty ∧ ConstsBound env₀ b := by
  rw [ConstsBound]

@[simp] theorem constsBound_letE {env₀ : Env}
    {t v b : Expr} :
    ConstsBound env₀ (.letE t v b) ↔
      ConstsBound env₀ t ∧ ConstsBound env₀ v ∧ ConstsBound env₀ b := by
  rw [ConstsBound]

@[simp] theorem constsBound_proj {env₀ : Env} {s : Name} {i : Nat}
    {e : Expr} :
    ConstsBound env₀ (.proj s i e) ↔ ConstsBound env₀ e := by
  rw [ConstsBound]

@[simp] theorem constsBound_fvar {env₀ : Env} {idx : Nat}
    {ty : Expr} :
    ConstsBound env₀ (.fvar idx ty) ↔ ConstsBound env₀ ty := by
  rw [ConstsBound]

@[simp] theorem constsBound_sort {env₀ : Env} {u : Level} :
    ConstsBound env₀ (.sort u) := by rw [ConstsBound] <;> simp

@[simp] theorem constsBound_bvar {env₀ : Env} {i : Nat} :
    ConstsBound env₀ (.bvar i) := by rw [ConstsBound] <;> simp

/-- **The literal case is the catch-all**: `ConstsBound` says
*nothing* about a literal. -/
@[simp] theorem constsBound_lit {env₀ : Env} {l : ConLeche.Literal} :
    ConstsBound env₀ (.lit l) := by rw [ConstsBound] <;> simp

/-- Instantiation preserves prefix-boundness: every constant leaf of
the result comes from the body or from the substituted term. -/
theorem ConstsBound.instantiate1 {env₀ : Env} {v : Expr}
    (hv : ConstsBound env₀ v) :
    ∀ (e : Expr) (d : Nat), ConstsBound env₀ e →
      ConstsBound env₀ (e.instantiate1 v d) := by
  intro e
  induction e with
  | bvar i =>
    intro d _
    rw [ConLeche.Expr.instantiate1]
    split
    · exact hv
    · split <;> simp
  | sort u => intro d _; rw [ConLeche.Expr.instantiate1]; simp
  | const n us => intro d h; rw [ConLeche.Expr.instantiate1]; exact h
  | fvar idx ty => intro d h; rw [ConLeche.Expr.instantiate1]; exact h
  | lit l => intro d _; rw [ConLeche.Expr.instantiate1]; simp
  | app f a ihf iha =>
    intro d h
    rw [constsBound_app] at h
    rw [ConLeche.Expr.instantiate1, constsBound_app]
    exact ⟨ihf d h.1, iha d h.2⟩
  | lam ty b ihty ihb =>
    intro d h
    rw [constsBound_lam] at h
    rw [ConLeche.Expr.instantiate1, constsBound_lam]
    exact ⟨ihty d h.1, ihb (d + 1) h.2⟩
  | forallE ty b ihty ihb =>
    intro d h
    rw [constsBound_forallE] at h
    rw [ConLeche.Expr.instantiate1, constsBound_forallE]
    exact ⟨ihty d h.1, ihb (d + 1) h.2⟩
  | letE t val b iht ihval ihb =>
    intro d h
    rw [constsBound_letE] at h
    rw [ConLeche.Expr.instantiate1, constsBound_letE]
    exact ⟨iht d h.1, ihval d h.2.1, ihb (d + 1) h.2.2⟩
  | proj s i e ihe =>
    intro d h
    rw [constsBound_proj] at h
    rw [ConLeche.Expr.instantiate1, constsBound_proj]
    exact ihe d h

end ConLeche.Verify
