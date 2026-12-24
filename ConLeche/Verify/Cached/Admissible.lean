module

public import ConLeche.Cached.CoreOrderC
public import ConLeche.Verify.Cached.Grind
-- `admissible` is not exposed in core
import all Init.Internal.Order.Basic

public section

/-!
# Partial-correctness triples are admissible

The side conditions of the fixpoint inductions over the cached core (its loops and its knot,
`ConLeche/Cached/CoreC.lean`): a triple says something of a run that answers, and the bottom of the
order does not answer.
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

open ConLeche Std.WP
open Lean.Order

/-- A triple from a fixed initial state is admissible in the program. -/
theorem CheckCM.admissible_triple {α : Type} (s₀ : CState) (Q : α → CState → Prop) :
    admissible (fun c : CheckCM α => ⦃fun s => s = s₀⦄ c ⦃fun v s' => Q v s'; ⊤⦄) := by
  simp only [triple_iff_run]
  exact admissible_pi _ fun v => admissible_pi _ fun s' =>
    admissible_apply (fun _ (c : CheckM (α × CState)) => c = .ok (v, s') → Q v s') s₀
      (CheckM.admissible_eq_ok _ _)

/-- What one run that answers implies is admissible in the program. -/
theorem CheckCM.admissible_run {α : Type} (s : CState) (y : α × CState) (Q : Prop) :
    admissible (fun c : CheckCM α => c s = .ok y → Q) :=
  admissible_apply (fun _ (c : CheckM (α × CState)) => c = .ok y → Q) s
    (CheckM.admissible_eq_ok _ _)

/-- What a run that answers implies may speak of the function itself, where it stays true of a
greater one: that another run of the same function answers, say. -/
theorem admissible_run_up {F : Type u} [CCPO F] {β : Type} (ap : F → CheckM β)
    (hap : ∀ P : CheckM β → Prop, admissible P → admissible (fun f => P (ap f))) (y : β)
    (Q : F → Prop) (hQ : ∀ f g, f ⊑ g → Q f → Q g) :
    admissible (fun f => ap f = .ok y → Q f) := by
  intro c hc h hr
  -- the answer of the supremum is the answer of a member
  have : ∃ f, c f ∧ ap f = .ok y :=
    hap (fun x => x = .ok y → ∃ f, c f ∧ ap f = .ok y) (CheckM.admissible_eq_ok _ _) c hc
      (fun f hf hr => ⟨f, hf, hr⟩) hr
  obtain ⟨f, hf, hr⟩ := this
  exact hQ f _ (le_csup hc hf) (h f hf hr)

end ConLeche.Cached
