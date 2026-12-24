module
public import ConLeche.Verify.Cached.CompleteBase
public import ConLeche.Verify.BetaSpine
public section

/-!
# One walk for soundness and completeness (spike, task #690)

A run fails only where `T` does not hold, and under `T` the pure side is assumed to answer.  At
`T := False` this is the simulation (`SSimC`, exception post `⊤`); at `T := True` it is completeness.
-/

set_option experimental.vcgen true
namespace ConLeche.Cached
open ConLeche.Expr Std.WP
open scoped Lean.Order

/-- failure is allowed only without `T` -/
@[expose] def FailsOnly (T : Prop) : CheckError → Prop := fun _ => ¬T
theorem failsOnly_eq (T : Prop) (e : CheckError) : FailsOnly T e = ¬T := rfl

structure Sim2 (T : Prop) (eager : Bool) (env : Env) (G : CoreFns) (r : CoreFnsC) : Prop where
  whnf : ∀ {s₀ : CState} {d : Nat} {i : Expr}, CSOK .verified eager env s₀ →
    Expr.WScoped d i → (T → Answers (G.whnf d i)) →
    ⦃fun s => s = s₀⦄ r.whnf d i
    ⦃fun v s' => CSOK .verified eager env s' ∧ G.whnf d i = .ok v ∧ Expr.WScoped d v; FailsOnly T⦄
  infer : ∀ {s₀ : CState} {d : Nat} {i : Expr}, CSOK .verified eager env s₀ →
    Expr.WScoped d i → (T → Answers (G.infer d i)) →
    ⦃fun s => s = s₀⦄ r.infer false d i
    ⦃fun v s' => CSOK .verified eager env s' ∧ G.infer d i = .ok v ∧ Expr.WScoped d v; FailsOnly T⦄
  defeq : ∀ {s₀ : CState} {d : Nat} {a b : Expr}, CSOK .verified eager env s₀ →
    Expr.WScoped d a → Expr.WScoped d b → (T → Answers (G.defeq d a b)) →
    ⦃fun s => s = s₀⦄ r.defeq d a b
    ⦃fun v s' => CSOK .verified eager env s' ∧ G.defeq d a b = .ok v; FailsOnly T⦄
  defeqE : ∀ {s₀ : CState} {d : Nat} {a b : Expr}, CSOK .verified eager env s₀ →
    Expr.WScoped d a → Expr.WScoped d b → (T → Answers (G.defeqE d a b)) →
    ⦃fun s => s = s₀⦄ r.defeqE d a b
    ⦃fun v s' => CSOK .verified eager env s' ∧ G.defeqE d a b = .ok v; FailsOnly T⦄

variable {T : Prop} {eager : Bool} {env : Env} {G : CoreFns} {r₀ : CoreFnsC}

theorem ensureSortC_both (ih : Sim2 T eager env G r₀) {d : Nat} {i : Expr} {s₀ : CState}
    (hs : CSOK .verified eager env s₀) (hw : Expr.WScoped d i) (hG : T → Answers (ensureSort G env d i)) :
    ⦃fun s => s = s₀⦄ ensureSortI r₀ d i
    ⦃fun v s' => CSOK .verified eager env s' ∧ ensureSort G env d i = .ok v; FailsOnly T⦄ := by
  sym only [conleche_grind, ensureSort, failsOnly_eq] =>
    vcgen [ensureSortI.eq_def, ih.whnf] <;> finish

theorem defeqArgC_both (ih : Sim2 T eager env G r₀) {s₀ : CState} {d : Nat} {a ta ty : Expr}
    (hs : CSOK .verified eager env s₀) (hwta : Expr.WScoped d ta) (hwty : Expr.WScoped d ty)
    (hG : T → Answers (defeqArg G d a ta ty)) :
    ⦃fun s => s = s₀⦄ defeqArgI r₀ d a ta ty
    ⦃fun v s' => CSOK .verified eager env s' ∧ defeqArg G d a ta ty = .ok v; FailsOnly T⦄ := by
  sym only [conleche_grind, defeqArg, failsOnly_eq] =>
    vcgen [defeqArgI.eq_def, ih.defeq hs, ih.defeqE hs] <;> finish

theorem inferSpineC_both (ih : Sim2 T eager env G r₀) {d : Nat} :
    ∀ {args : List Expr} {ty : Expr} {acc : Array Expr} {s₀ : CState}, CSOK .verified eager env s₀ →
      Expr.WScoped d (ty.instantiateList acc.toList.reverse) → AllWS d args →
      (T → Answers (inferSpine G d ty acc.toList.reverse args)) →
      ⦃fun s => s = s₀⦄ inferSpineI r₀ false d ty acc args
      ⦃fun v s' => CSOK .verified eager env s' ∧
        inferSpine G d ty acc.toList.reverse args = .ok v ∧
        Expr.WScoped d v; FailsOnly T⦄ := by
  intro args
  induction args with
  | nil =>
    intro _ _ _ hs _ _ _
    sym only [conleche_grind, inferSpine.eq_1, failsOnly_eq] =>
      vcgen [inferSpineI.eq_def, instListRevM_eq] <;> finish
  | cons _ rest ihr =>
    intro _ _ _ _ _ _ _
    sym only [conleche_grind, inferSpine.eq_2, inferSpine.eq_3, toListRev_singleton, failsOnly_eq] =>
      vcgen [inferSpineI.eq_def, instListRevM_eq, ih.infer, ih.whnf, defeqArgC_both ih,
        ihr] <;> finish
end ConLeche.Cached
