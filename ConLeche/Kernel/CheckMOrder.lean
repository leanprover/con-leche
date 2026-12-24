module

public import ConLeche.Kernel.Error
-- `FlatOrder.mk` is not exposed in core, so `admissible_flatOrder`'s
-- hypothesis cannot be discharged from a module without seeing it.
import all Init.Internal.Order.Basic

/-!
# The flat order on the checker's monad

`CheckM` as a flat order (bottom: an internal "nontermination" error, never
produced by a body).  It is what makes `partial_fixpoint` available at `CheckM`:
a function defined by it either answers or diverges, with no step budget.  The
pure knot is one (`ConLeche/Kernel/TypeChecker.lean`), and so are the two loops
of the comparison (`lazyDeltaReduction`, `lazyDeltaProjReduction`).  Partial
correctness predicates are admissible (`CheckM.admissible_runs*`), which
discharges the side conditions of the functions' `fixpoint_induct`.
-/

@[expose] public section

namespace ConLeche
open Lean.Order

/-- The bottom of the flat order on `CheckM`: what a diverging run is. -/
def CheckM.bot {α : Type} : CheckM α := .error (.internal "nontermination")

instance {α : Type} : PartialOrder (CheckM α) :=
  inferInstanceAs (PartialOrder (FlatOrder (CheckM.bot (α := α))))
instance {α : Type} : CCPO (CheckM α) :=
  inferInstanceAs (CCPO (FlatOrder (CheckM.bot (α := α))))

instance : MonoBind CheckM where
  bind_mono_left h := by
    cases h
    · exact FlatOrder.rel.bot
    · exact FlatOrder.rel.refl
  bind_mono_right {_ _ a _ _} h := by
    cases a
    · exact FlatOrder.rel.refl
    · exact h _

/-- Partial correctness predicates are admissible. -/
theorem CheckM.admissible_eq_ok {α : Type} (P : Prop) (y : α) :
    admissible (fun (x : CheckM α) => x = .ok y → P) := by
  exact admissible_flatOrder (b := (CheckM.bot (α := α)))
    (fun x => x = .ok y → P) (fun h => nomatch (show (CheckM.bot : CheckM α) = .ok y from h))

theorem CheckM.admissible_runs1 {α : Type} {A : Sort u} (Q : A → α → Prop) :
    admissible (fun f : A → CheckM α => ∀ a v, f a = .ok v → Q a v) :=
  admissible_pi_apply (P := fun a (c : CheckM α) => ∀ v, c = .ok v → Q a v)
    (fun a => admissible_pi _ (fun v => CheckM.admissible_eq_ok (Q a v) v))

/-- `CheckM.admissible_runs1` at a two-argument slot (`whnf`, `infer`,
`inferIO`: depth and term). -/
theorem CheckM.admissible_runs2 {α : Type} {A : Sort u} {B : Sort v} (Q : A → B → α → Prop) :
    admissible (fun f : A → B → CheckM α => ∀ a b v, f a b = .ok v → Q a b v) :=
  admissible_pi_apply (P := fun a (g : B → CheckM α) => ∀ b v, g b = .ok v → Q a b v)
    (fun a => CheckM.admissible_runs1 (Q a))

theorem CheckM.admissible_runs3 {α : Type} {A : Sort u} {B : Sort v} {C : Sort w}
    (Q : A → B → C → α → Prop) :
    admissible (fun f : A → B → C → CheckM α => ∀ a b c v, f a b c = .ok v → Q a b c v) :=
  admissible_pi_apply (P := fun a (g : B → C → CheckM α) => ∀ b c v, g b c = .ok v → Q a b c v)
    (fun a => admissible_pi_apply (P := fun b (g : C → CheckM α) => ∀ c v, g c = .ok v → Q a b c v)
      (fun b => CheckM.admissible_runs1 (Q a b)))

/-- `x ⊑ g` is admissible. -/
theorem admissible_le {α : Sort u} [CCPO α] (g : α) : admissible (fun x => x ⊑ g) :=
  fun _ hc h => csup_le hc h

/-- A bind is monotone in both of its parts. -/
theorem CheckM.bind_le {α β : Type} {x y : CheckM α} {f g : α → CheckM β} (h : x ⊑ y)
    (hf : ∀ a, f a ⊑ g a) : x >>= f ⊑ y >>= g :=
  PartialOrder.rel_trans (MonoBind.bind_mono_left h) (MonoBind.bind_mono_right hf)

end ConLeche
