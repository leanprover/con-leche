module

public import ConLeche.Verify.FixBridge
public import ConLeche.Verify.Deep

/-!
# Spike: fuel-generic facts transfer to the fuel-free knot

Depth invariance of `Fix.whnf`, from the fueled theorem, through the
equivalence `fix_whnf_ok_iff`.  The memo clause this is for reads
`∀ d, k.wscopedB d → Fix.whnf … d k = .ok v` — no `∃ F` in front.
-/

public section

namespace ConLeche

variable {mode : CheckMode} {eager : Bool} {env : Env}

theorem Fix.whnf_depth_inv (henv : EnvWF env) {d₁ d₂ : Nat} {e v : Expr}
    (h₁ : e.wscopedB d₁ = true) (h₂ : e.wscopedB d₂ = true)
    (h : Fix.whnf mode env eager d₁ e = .ok v) : Fix.whnf mode env eager d₂ e = .ok v := by
  obtain ⟨F, hF⟩ := fix_whnf_ok_iff.mp h
  exact fix_whnf_ok_iff.mpr ⟨F, (ConLeche.whnf_depth_inv henv F h₁ h₂) ▸ hF⟩

/-- The memo clause's shape, fuel-free: one success at one depth is a success at every
depth where the key is well-scoped. -/
theorem Fix.whnf_depth_univ (henv : EnvWF env) {d : Nat} {e v : Expr}
    (hw : e.wscopedB d = true) (h : Fix.whnf mode env eager d e = .ok v) :
    ∀ d', e.wscopedB d' = true → Fix.whnf mode env eager d' e = .ok v :=
  fun _ hw' => Fix.whnf_depth_inv henv hw hw' h

end ConLeche
