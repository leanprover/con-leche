module

import ConLeche.Kernel.ExprOps
import ConLeche.Verify.Shift
public import ConLeche.Verify.Abstract
import ConLeche.Verify.Knot

public section

/-!
# The free-variable leaf closure

`fvarLeaves e` lists every reachable `fvar` leaf of `e` together with,
hereditarily, the leaves of their type annotations.  The local-context
assumptions (`LeavesBounded`, `LeafCond`) are conditions on exactly this list, so every
syntactic transformation only needs a subset lemma here.
-/

set_option linter.unusedSimpArgs false

namespace ConLeche.Expr

/-- Closed terms have no leaves. -/
theorem fvarLeaves_eq_nil_of_not_hasFvar :
    ∀ {e : Expr}, e.hasFvar = false → e.fvarLeaves = [] := by
  intro e
  induction e <;> simp_all [hasFvar, fvarLeaves]

/-- Instantiation only introduces the substituted term's leaves. -/
theorem fvarLeaves_instantiate1 {a : Expr} :
    ∀ (e : Expr) (k : Nat) {l}, l ∈ (e.instantiate1 a k).fvarLeaves →
      l ∈ e.fvarLeaves ∨ l ∈ a.fvarLeaves := by
  intro e
  induction e with
  | bvar i =>
    intro k l hl
    simp only [instantiate1] at hl
    split at hl
    · exact Or.inr hl
    · split at hl <;> simp [fvarLeaves] at hl
  | _ =>
    intro k l hl
    simp only [instantiate1, fvarLeaves, List.mem_append, List.not_mem_nil] at hl ⊢ <;> grind

/-- Abstracting the scope's top index removes exactly its leaves: the
survivors are original leaves strictly below it. -/
theorem fvarLeaves_abstract1_lt {D : Nat} :
    ∀ (e : Expr) (k : Nat), WScoped (D + 1) e →
      ∀ l ∈ (e.abstract1 D k).fvarLeaves, l ∈ e.fvarLeaves ∧ l.1 < D := by
  intro e k hw l hl
  refine ⟨?_, fvarLeaves_lt_of_wscoped (WScoped.abstract1 k hw) l hl⟩
  clear hw
  induction e generalizing k with
  | fvar i ty _ =>
    simp only [abstract1] at hl
    split at hl
    · simp [fvarLeaves] at hl
    · exact hl
  | _ =>
    simp only [abstract1, fvarLeaves, List.mem_append, List.not_mem_nil] at hl ⊢ <;> grind

end ConLeche.Expr
