module

public import ConLeche.Semantics.EvalWD

public section

/-!
# The `let` clause of `eval` (task #342, L-let; on `Expr.eval` since NOTERM)

A `let` evaluates to its body at its value; its type is not read, so a `let` whose type is
junk (here a free variable) still evaluates to its body and is still well denoted.  And ζ: a
`let` evaluates as its reduct, at every valuation.
-/

namespace ConLeche.LetEvalTest

open ConLeche.Sem

universe u

variable {V : Type u} [SetTheory V]
  {M : Name → List Nat → V} {φ : LevelParam → Nat} {σ : Nat → V} {ρ : BVarIdx → V}

/-- `let x := Prop; x` is the universe of truth values. -/
example : eval M φ σ ρ (.letE (.sort (.succ .zero)) (.sort .zero) (.bvar 0)) =
    SetTheory.univ (Level.eval φ .zero) := rfl

/-- The type is not read: a free variable in the type position changes nothing… -/
example : eval M φ σ ρ (.letE (.fvar 0 (.sort .zero)) (.sort .zero) (.bvar 0)) =
    SetTheory.univ (Level.eval φ .zero) := rfl

/-- …and does not block the invariant. -/
example : WellDenoted M φ σ ρ (.letE (.fvar 0 (.sort .zero)) (.sort .zero) (.bvar 0)) := by
  simp [WD_letE]

/-- ζ, at every valuation (the value closed, as every `let` value the checker substitutes). -/
example (ty v b : Expr) (hv : v.looseBVarsBounded 0 = true) :
    eval M φ σ ρ (.letE ty v b) = eval M φ σ ρ (b.instantiate1 v) := by
  rw [eval_letE]
  exact (eval_inst0 hv b ρ).symm

end ConLeche.LetEvalTest
