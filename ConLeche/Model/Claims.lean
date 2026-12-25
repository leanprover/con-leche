module

public import ConLeche.Model.Rules.Motive

public section

/-!
# The checker's soundness claims over `eval` (task NOTERM, wave B)

`Model/Claims.lean` and `Model/ClaimsIO.lean` in the one semantics (RECIPE §1.5): a run of the
`.verified` core checker on a framed subject says something at every free-variable valuation
`σ` that places the subject's leaves (`FvarsOk`).  No context list, no reading premise and no
reading of the result: `eval` is total.

* `WhnfCoreClaim`/`WhnfClaim` — the reduct is graded and has the subject's value, where the
  subject is graded and not the point;
* `DefEqClaim` — two graded sides that are not the point are equal (between two types or two
  members of one type, `IsTy.eq_of_ne_pt` removes the condition);
* `InferClaim` — establishment: the subject is graded, its type a graded type holding it;
* `InferClaimIO` — the io lane, premise form: the subject's grading is a premise, the claim the
  hereditary `IORel` at the io-inferred type.
-/

namespace ConLeche.Model

variable {lim : Nat}
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name ρ₀ whnf whnfCore inferTypeCore inferTypeIO)
open ConLeche.Model.Rules (IORel)

universe w

variable {V : Type w} [SetTheory V]

/-- Head normalisation, conditional on the point. -/
@[expose] def WhnfCoreClaim (lim : Nat) (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) : Prop :=
  ∀ {d : Nat} {e e' : Expr}, whnfCore (.verified lim) false env d e = .ok e' → Frame d e →
    ∀ σ : Nat → V, FvarsOk M φ σ e → WellDenoted M φ σ ρ₀ e → eval M φ σ ρ₀ e ≠ pt →
      WellDenoted M φ σ ρ₀ e' ∧ eval M φ σ ρ₀ e = eval M φ σ ρ₀ e'

/-- The reduction loop, conditional on the point. -/
@[expose] def WhnfClaim (lim : Nat) (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) : Prop :=
  ∀ {d : Nat} {e e' : Expr}, whnf (.verified lim) false env d e = .ok e' → Frame d e →
    ∀ σ : Nat → V, FvarsOk M φ σ e → WellDenoted M φ σ ρ₀ e → eval M φ σ ρ₀ e ≠ pt →
      WellDenoted M φ σ ρ₀ e' ∧ eval M φ σ ρ₀ e = eval M φ σ ρ₀ e'

/-- Definitional equality, conditional on the point. -/
@[expose] def DefEqClaim (lim : Nat) (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) : Prop :=
  ∀ {d : Nat} {a b : Expr}, ConLeche.isDefEqCore (.verified lim) false env d a b = .ok true →
    Rules.DefEqSem M φ d a b

/-- Inference, establishment: the subject's grading is a conclusion. -/
@[expose] def InferClaim (lim : Nat) (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) : Prop :=
  ∀ {d : Nat} {e t : Expr}, inferTypeCore (.verified lim) false env d e = .ok t → Frame d e →
    ∀ σ : Nat → V, FvarsOk M φ σ e →
      WellDenoted M φ σ ρ₀ e ∧ WellDenotedTy M φ σ ρ₀ t ∧ eval M φ σ ρ₀ e ∈ˢ eval M φ σ ρ₀ t

/-- **The io inference family, premise form**: the io lane consumes the subject's grading
instead of establishing it. -/
@[expose] def InferClaimIO (lim : Nat) (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) : Prop :=
  ∀ {d : Nat} {e t : Expr}, inferTypeIO (.verified lim) false env d e = .ok t → Frame d e →
    ∀ σ : Nat → V, FvarsOk M φ σ e → WellDenoted M φ σ ρ₀ e →
      IORel M φ σ ρ₀ t (eval M φ σ ρ₀ e)

/-- Two types are equal when they are equal away from the point. -/
theorem eq_of_IsTy_of_ne_pt {x y : V} (hx : IsTy x) (hy : IsTy y)
    (h : x ≠ pt → y ≠ pt → x = y) : x = y :=
  h hx.ne_pt hy.ne_pt

theorem InferClaim.convert {env : Env} {M : Name → List Nat → V} {φ : Name → Nat}
    (hinf : InferClaim lim env M φ) (hde : DefEqClaim lim env M φ) (hwf : EnvWF env)
    {d : Nat} {e t u : Expr} {σ : Nat → V}
    (hi : inferTypeCore (.verified lim) false env d e = .ok t)
    (hd : isDefEqCore (.verified lim) false env d t u = .ok true)
    (hfe : Frame d e) (hσe : FvarsOk M φ σ e) (hfu : Frame d u) (hσu : FvarsOk M φ σ u)
    (hu : WellDenotedTy M φ σ ρ₀ u) :
    WellDenoted M φ σ ρ₀ e ∧ eval M φ σ ρ₀ e ∈ˢ eval M φ σ ρ₀ u := by
  have ⟨he, ht, hm⟩ := hinf hi hfe σ hσe
  have hsub := ConLeche.inferTypeCore_fvarLeaves hwf hi hfe.1
  have hft : Frame d t :=
    ⟨ConLeche.inferTypeCore_WScoped hwf hi hfe.1,
      ConLeche.inferTypeCore_looseBVars hwf hi hfe.1 hfe.2.1 hfe.2.2,
      fun l hl => hfe.2.2 l (hsub l hl)⟩
  have heq := (hde hd).types hft hfu (hσe.of_subset hsub) hσu ht hu
  exact ⟨he, heq ▸ hm⟩

end ConLeche.Model
