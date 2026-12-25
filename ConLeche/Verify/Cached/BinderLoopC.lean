module

public import ConLeche.Verify.Cached.DiscC3
public import ConLeche.Verify.BinderLoop

public section

/-!
# Cached binder-loop walks (task #163)

Walks relating the cached binder-telescope loops
(`inferLamsI`/`inferPisI`, `ConLeche/Cached/CoreC.lean`) to the pure
mirrors (`ConLeche/Verify/BinderLoop.lean`): `Std.WP` triples proved by
`vcgen` and `grind`, each loop unfolded by its `eq_def`.  What the
mirrors have to do with `inferBody` is `ConLeche/Verify/InferAnswers.lean`'s.

**The peel fuel is not a parameter of these walks.**  Every loop
theorem quantifies over the fuel, so the constant `peelFuel` is an
instance, and no proof below reads a property of the fuel value.
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

open ConLeche
open ConLeche.Expr
open Std.WP
open scoped Lean.Order

variable {cfg : CoreConfig} {eager : Bool}

variable {Tot : Prop} {G : CoreFns} {env : Env} {r₀ : CoreFnsC}

/-! ## The infer-λ loop walks

The cached loops match their term on `.lam`/`.forallE`; the equation
compiler states their successor step as one equation per arm, the
fall-through one conditional, which `vcgen` skips, so each loop is
unfolded by its unconditional `eq_def`, and the pure mirrors' own
equation lemmas go into the `sym` list. -/

theorem inferLamsOutC_spec {d : Nat} :
    ∀ {stk : List Expr} {j : Nat} {cur : Expr} {s₀ : CState},
      ⦃fun s => s = s₀⦄ inferLamsOutI d stk j cur
      ⦃fun v s' => s' = s₀ ∧ inferLamsOut d stk j cur = .ok v; ⊥⦄ := by
  intro stk
  induction stk with
  | nil =>
    intro _ _ _
    sym only [conleche_grind, inferLamsOut.eq_1] => vcgen [inferLamsOutI] <;> finish
  | cons _ rest ih =>
    intro _ _ _
    sym only [conleche_grind, inferLamsOut.eq_2] =>
      vcgen [inferLamsOutI, abstractRangeM_eq, ih] <;> finish

theorem inferLamsLeafC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} {t : Expr} {k : Nat}
    {fvs : Array Expr} {stk : List Expr} {s₀ : CState} (hs : CSOK cfg eager env s₀)
    (hw : Expr.WScoped (d + k) (t.instantiateList fvs.toList.reverse))
    (hG : Tot → Answers (inferLamsLeaf G d t k fvs.toList.reverse stk)) :
    ⦃fun s => s = s₀⦄ inferLamsLeafI r₀ false d t k fvs stk
    ⦃fun v s' => CSOK cfg eager env s' ∧
      inferLamsLeaf G d t k fvs.toList.reverse stk = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, inferLamsLeaf.eq_1] =>
    vcgen [inferLamsLeafI.eq_def, instListRevM_eq, ih.infer, abstractRangeM_eq,
      inferLamsOutC_spec] <;> finish

theorem inferLamsC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} :
    ∀ (fuel : Nat) {t : Expr} {k : Nat} {fvs : Array Expr} {stk : List Expr} {s₀ : CState},
      CSOK cfg eager env s₀ → Expr.WScoped (d + k) (t.instantiateList fvs.toList.reverse) →
      (Tot → Answers (inferLams G d fuel t k fvs.toList.reverse stk)) →
      ⦃fun s => s = s₀⦄ inferLamsI r₀ false d fuel t k fvs stk
      ⦃fun v s' => CSOK cfg eager env s' ∧
        inferLams G d fuel t k fvs.toList.reverse stk = .ok v; FailsOnly Tot⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ hs hw _
    sym only [conleche_grind, inferLams.eq_3] =>
      vcgen [inferLamsI.eq_def, inferLamsLeafC_spec ih] <;> finish
  | succ fuel ihFuel =>
    intro _ _ _ _ _ hs hw _
    sym only [conleche_grind, inferLams.eq_1, inferLams.eq_2] =>
      vcgen [inferLamsI.eq_def, instListRevM_eq, ih.infer, ih.whnf, ihFuel,
        inferLamsLeafC_spec ih] <;> finish

/-! ## The infer-∀ loop walks (task #100 stage 6: the ∀-rule infers
its codomain sort, so the cached side runs a telescope loop) -/

theorem inferPisOutC_spec :
    ∀ {stk : List Level} {v : Level} {s₀ : CState},
      ⦃fun s => s = s₀⦄ inferPisOutI stk v
      ⦃fun r s' => s' = s₀ ∧ inferPisOut stk v = .ok r; ⊥⦄ := by
  intro stk
  induction stk with
  | nil =>
    intro _ _
    sym only [conleche_grind, inferPisOut.eq_1] => vcgen [inferPisOutI] <;> finish
  | cons _ rest ih =>
    intro _ _
    sym only [conleche_grind, inferPisOut.eq_2] =>
      vcgen [inferPisOutI, ih] <;> finish

theorem inferPisLeafC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} {t : Expr} {k : Nat}
    {fvs : Array Expr} {stk : List Level} {s₀ : CState} (hs : CSOK cfg eager env s₀)
    (hw : Expr.WScoped (d + k) (t.instantiateList fvs.toList.reverse))
    (hG : Tot → Answers (inferPisLeaf G d t k fvs.toList.reverse stk)) :
    ⦃fun s => s = s₀⦄ inferPisLeafI r₀ false d t k fvs stk
    ⦃fun v s' => CSOK cfg eager env s' ∧
      inferPisLeaf G d t k fvs.toList.reverse stk = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, inferPisLeaf.eq_1] =>
    vcgen [inferPisLeafI.eq_def, instListRevM_eq, ih.infer, ih.whnf, inferPisOutC_spec]
      <;> finish

theorem inferPisC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} :
    ∀ (fuel : Nat) {t : Expr} {k : Nat} {fvs : Array Expr} {stk : List Level} {s₀ : CState},
      CSOK cfg eager env s₀ → Expr.WScoped (d + k) (t.instantiateList fvs.toList.reverse) →
      (Tot → Answers (inferPis G d fuel t k fvs.toList.reverse stk)) →
      ⦃fun s => s = s₀⦄ inferPisI r₀ false d fuel t k fvs stk
      ⦃fun v s' => CSOK cfg eager env s' ∧
        inferPis G d fuel t k fvs.toList.reverse stk = .ok v; FailsOnly Tot⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ hs hw
    sym only [conleche_grind, inferPis.eq_3] =>
      vcgen [inferPisI.eq_def, inferPisLeafC_spec ih] <;> finish
  | succ fuel ihFuel =>
    intro _ _ _ _ _ hs hw _
    sym only [conleche_grind, inferPis.eq_1, inferPis.eq_2] =>
      vcgen [inferPisI.eq_def, instListRevM_eq, ih.infer, ih.whnf, ihFuel,
        inferPisLeafC_spec ih] <;> finish

/-! ## Tail compositions: the infer loops against the chained bodies'
own tails, with the result scoping recovered from the chained run -/

end ConLeche.Cached
