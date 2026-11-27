module

public import ConLeche.Verify.Knot
import ConLeche.Verify.KnotInduct
import ConLeche.Kernel.TypeChecker
import ConLeche.Verify.Shift
import ConLeche.Verify.InstLevels
public import ConLeche.Verify.EnvWF
public import ConLeche.Verify.StrLitExpr
import ConLeche.Verify.InstList
public import ConLeche.Verify.InstSpine
import ConLeche.Verify.IotaReduct

public section

/-!
# Preservation and inversion lemmas for the checker core

Under environment well-formedness (`EnvWF`), reduction preserves the
syntactic invariants the model soundness proofs thread (well-scopedness
here; the free-variable leaf closure in `ConLeche.Verify.InferLeaves`),
and the new mutual-core branches get inversion lemmas so the many
consumers don't re-destructure the do-chains.
-/

set_option linter.unusedSimpArgs false

namespace ConLeche

variable {mode : CheckMode} {eager : Bool}

open Expr

/-! ## Inversion lemmas -/

set_option linter.unusedSimpArgs false in
/-- Inversion for `whnfCore` on applications: either a β step
happened (uniform, no certificate), or an ι step (with the stuck-major
machinery), or the application is stuck.  Over any record. -/
theorem whnfCoreBody_app_inv {r : CoreFns CheckM} {env : Env} {d : Nat} {f a e' : Expr}
    {c : Bool}
    (h : whnfCoreBody mode r env c d (.app f a) = .ok e') :
    ∃ f', r.whnfCore c d f = .ok f' ∧
      ((∃ ty body, f' = .lam ty body ∧
          r.whnfCore c d (body.instantiate1 a) = .ok e') ∨
        (∃ e'', iotaRec mode r env d (.app f' a) = .ok (some e'') ∧
          r.whnfCore c d e'' = .ok e') ∨
        e' = .app f' a) := by
  simp only [whnfCoreBody, Bind.bind, Except.bind] at h
  cases hwf : r.whnfCore c d f with
  | error err => rw [hwf] at h; exact nomatch h
  | ok f' =>
  rw [hwf] at h
  dsimp only at h
  refine ⟨f', rfl, ?_⟩
  match f', h with
  | .lam ty body, h => exact Or.inl ⟨ty, body, rfl, h⟩
  | .sort u, h => ?_
  | .fvar i t', h => ?_
  | .const n' us, h => ?_
  | .forallE t' b', h => ?_
  | .bvar i, h => ?_
  | .app f'' a'', h => ?_
  | .letE t' v' b', h => ?_
  | .lit l', h => ?_
  | .proj s' i' e'', h => ?_
  all_goals
    try simp only [Bind.bind, Except.bind] at h
    cases hio : iotaRec mode r env d (.app _ a) with
    | error err => rw [hio] at h; exact nomatch h
    | ok o =>
      rw [hio] at h
      dsimp only at h
      cases o with
      | some e'' => exact Or.inr (Or.inl ⟨e'', rfl, h⟩)
      | none =>
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inr (Or.inr h.symm)

/-- `whnfCoreBody_app_inv` at the knot. -/
theorem whnf_app_inv {env : Env} {d : Nat} {f a e' : Expr} {c : Bool}
    (h : whnfCore mode eager env d (.app f a) c = .ok e') :
    ∃ f', whnfCore mode eager env d f c = .ok f' ∧
      ((∃ ty body, f' = .lam ty body ∧
          whnfCore mode eager env d (body.instantiate1 a) c = .ok e') ∨
        (∃ e'', iotaRecPure mode eager env d (.app f' a) = .ok (some e'') ∧
          whnfCore mode eager env d e'' c = .ok e') ∨
        e' = .app f' a) :=
  whnfCoreBody_app_inv (by rwa [whnfCore_unfold] at h)

/-- Inversion for one iteration of the reduction loop
(`whnfStep`): head-normalize, then either the literal acceleration
(whose literal is final, any other reduct goes on) or one definition
unfolding hands the reduct to the loop's continuation `k`, or the head
normal form is final.  Task #106: the loop steps are
iteration on `whnfLoop`'s own budget, so this is stated about the
continuation-parameterized body, over any record; `whnfLoop … (n+1)` *is*
`whnfStep … (whnfLoop … n)`, so consumers apply it after `cases` on
the budget and use the budget induction hypothesis for `k`. -/
theorem whnfStep_inv {r : CoreFns CheckM} {env : Env} {d : Nat} {k : Expr → CheckM Expr}
    {e e' : Expr}
    (h : whnfStep r env d k e = .ok e') :
    ∃ e₁, r.whnfCore false d e = .ok e₁ ∧
      ((∃ e₂, reduceNat r env d e₁ = .ok (some e₂) ∧
          ((e₂.isLit = true ∧ e' = e₂) ∨ k e₂ = .ok e')) ∨
       (reduceNat r env d e₁ = .ok none ∧
        ∃ e₂, unfoldDefinition env e₁ = some e₂ ∧
          k e₂ = .ok e') ∨
       (reduceNat r env d e₁ = .ok none ∧
        unfoldDefinition env e₁ = none ∧ e' = e₁)) := by
  simp only [whnfStep, Bind.bind, Except.bind] at h
  cases hwc : r.whnfCore false d e with
  | error err => rw [hwc] at h; exact nomatch h
  | ok e₁ =>
  rw [hwc] at h
  dsimp only at h
  cases hrn : reduceNat r env d e₁ with
  | error err => rw [hrn] at h; exact nomatch h
  | ok o =>
  rw [hrn] at h
  dsimp only at h
  cases o with
  | some e₂ =>
    refine ⟨e₁, rfl, Or.inl ⟨e₂, hrn, ?_⟩⟩
    dsimp only at h
    by_cases hl : e₂.isLit = true
    · rw [ite_eq_left hl] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl ⟨hl, h.symm⟩
    · rw [ite_eq_right hl] at h
      exact Or.inr h
  | none =>
  dsimp only at h
  cases hu : unfoldDefinition env e₁ with
  | some e₂ =>
    rw [hu] at h
    dsimp only at h
    exact ⟨e₁, rfl, Or.inr (Or.inl ⟨hrn, e₂, hu, h⟩)⟩
  | none =>
    rw [hu] at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact ⟨e₁, rfl, Or.inr (Or.inr ⟨hrn, hu, h.symm⟩)⟩

/-- Inversion for the λ-rule of `inferTypeCore` (infer-only: the
domain is reused whole).  The last conjunct is the **codomain
sort** (task #152), delivered at the verified modes only, in the
shape the checker computes it (infer, then whnf to a sort).  At
`.trusted`, which does not run the check, it is vacuous. -/
theorem inferBody_lam_inv {r : CoreFns CheckM} {env : Env} {d : Nat}
    {ty body t : Expr}
    (h : inferBody r env d (.lam ty body) = .ok t) :
    ∃ tty u bt,
      r.infer d ty = .ok tty ∧
      r.whnf d tty = .ok (.sort u) ∧
      r.infer (d + 1)
        (body.instantiate1 (.fvar d ty)) = .ok bt ∧
      t = .forallE ty (bt.abstract1 d) := by
  simp only [inferBody, pure, Except.pure, Bind.bind, Except.bind] at h
  cases htty : r.infer d ty with
  | error err => rw [htty] at h; exact nomatch h
  | ok tty =>
  rw [htty] at h
  dsimp only at h
  cases hwtty : r.whnf d tty with
  | error err => rw [hwtty] at h; exact nomatch h
  | ok wtty =>
  rw [hwtty] at h
  dsimp only at h
  revert h
  match wtty with
  | .sort u => ?_
  | .bvar _ | .fvar _ _ | .const _ _ | .app _ _ | .lam _ _
  | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ =>
    intro h; simp [throw, throwThe, MonadExceptOf.throw] at h
  intro h
  dsimp only at h
  cases hbt : r.infer (d + 1)
      (body.instantiate1 (.fvar d ty)) with
  | error err => rw [hbt] at h; exact nomatch h
  | ok bt =>
  rw [hbt] at h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  exact ⟨tty, u, bt, rfl, hwtty, rfl, h.symm⟩

/-- `inferBody_lam_inv` at the knot. -/
theorem inferTypeCore_lam_inv {env : Env} {d : Nat}
    {ty body t : Expr}
    (h : inferTypeCore mode eager env d (.lam ty body) = .ok t) :
    ∃ tty u bt,
      inferTypeCore mode eager env d ty = .ok tty ∧
      whnf mode eager env d tty = .ok (.sort u) ∧
      inferTypeCore mode eager env (d + 1)
        (body.instantiate1 (.fvar d ty)) = .ok bt ∧
      t = .forallE ty (bt.abstract1 d) :=
  inferBody_lam_inv (by rwa [inferTypeCore_unfold] at h)

/-- Inversion for the application rule of `inferTypeCore` (task #100
de-gating: the per-argument re-check runs unconditionally — the former
possibly-Prop gate of task #49 is unsound-to-model under the
domain-relative collapse). -/
theorem inferBody_app_inv {r : CoreFns CheckM} {env : Env} {d : Nat} {f a t : Expr}
    (h : inferBody r env d (.app f a) = .ok t) :
    ∃ tf ty' body', r.infer d f = .ok tf ∧
      r.whnf d tf = .ok (.forallE ty' body') ∧
      t = body'.instantiate1 a ∧
      ∃ ta, r.infer d a = .ok ta ∧ defeqArg r d a ta ty' = .ok true := by
  simp only [inferBody, pure, Except.pure, Bind.bind, Except.bind] at h
  cases htf : r.infer d f with
  | error err => rw [htf] at h; exact nomatch h
  | ok tf =>
  rw [htf] at h
  dsimp only at h
  cases hw : r.whnf d tf with
  | error err => rw [hw] at h; exact nomatch h
  | ok w =>
  rw [hw] at h
  dsimp only at h
  match w, h with
  | .forallE ty' body', h => ?_
  | .sort u, h => exact nomatch h
  | .fvar i t2, h => exact nomatch h
  | .const n2 us, h => exact nomatch h
  | .lam t2 b2, h => exact nomatch h
  | .bvar i, h => exact nomatch h
  | .app f2 a2, h => exact nomatch h
  | .letE t2 v2 b2, h => exact nomatch h
  | .lit l2, h => exact nomatch h
  | .proj s2 i2 e2, h => exact nomatch h
  dsimp only at h
  cases hta : r.infer d a with
  | error err => rw [hta] at h; exact nomatch h
  | ok ta =>
  rw [hta] at h
  dsimp only at h
  cases hde : defeqArg r d a ta ty' with
  | error err => rw [hde] at h; exact nomatch h
  | ok b =>
  rw [hde] at h
  cases b with
  | false => simp [throw, throwThe, MonadExceptOf.throw] at h
  | true =>
    simp only [ite_true, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨tf, ty', body', rfl, hw, h.symm, ta, rfl, hde⟩

/-- `inferBody_app_inv` at the knot, the argument check read at its flag. -/
theorem inferTypeCore_app_inv {env : Env} {d : Nat} {f a t : Expr}
    (h : inferTypeCore mode eager env d (.app f a) = .ok t) :
    ∃ tf ty' body', inferTypeCore mode eager env d f = .ok tf ∧
      whnf mode eager env d tf = .ok (.forallE ty' body') ∧
      t = body'.instantiate1 a ∧
      ∃ ta, inferTypeCore mode eager env d a = .ok ta ∧
        isDefEqCore mode (argEager eager a) env d ta ty' = .ok true := by
  rw [inferTypeCore_unfold] at h
  obtain ⟨tf, ty', body', h1, h2, h3, ta, h4, h5⟩ := inferBody_app_inv h
  rw [defeqArg_def] at h5
  exact ⟨tf, ty', body', h1, h2, h3, ta, h4, h5⟩

/-- Inversion for the ∀-rule of `inferTypeCore` (task #100 stage 6:
the codomain sort is inferred from the opened body). -/
theorem inferBody_forall_inv {r : CoreFns CheckM} {env : Env} {d : Nat}
    {ty body t : Expr}
    (h : inferBody r env d (.forallE ty body) = .ok t) :
    ∃ tty u bt v, r.infer d ty = .ok tty ∧
      r.whnf d tty = .ok (.sort u) ∧
      r.infer (d + 1)
        (body.instantiate1 (.fvar d ty)) = .ok bt ∧
      ensureSort r env (d + 1) bt = .ok v ∧
      t = .sort (.imax u v) := by
  simp only [inferBody, pure, Except.pure, Bind.bind, Except.bind] at h
  try dsimp only at h
  cases hty : r.infer d ty with
  | error err => rw [hty] at h; exact nomatch h
  | ok tty =>
  rw [hty] at h
  dsimp only at h
  cases hwt : r.whnf d tty with
  | error err => rw [hwt] at h; exact nomatch h
  | ok w =>
  rw [hwt] at h
  dsimp only at h
  revert h
  match w with
  | .sort u => ?_
  | .bvar _ | .fvar _ _ | .const _ _ | .app _ _ | .lam _ _
  | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ =>
    intro h; simp [throw, throwThe, MonadExceptOf.throw] at h
  intro h
  dsimp only at h
  cases hbt : r.infer (d + 1)
      (body.instantiate1 (.fvar d ty)) with
  | error err => rw [hbt] at h; exact nomatch h
  | ok bt =>
  rw [hbt] at h
  dsimp only at h
  cases hes : ensureSort r env (d + 1) bt with
  | error err => rw [hes] at h; exact nomatch h
  | ok v =>
  rw [hes] at h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  exact ⟨tty, u, bt, v, rfl, hwt, rfl, hes, h.symm⟩

/-- `inferBody_forall_inv` at the knot. -/
theorem inferTypeCore_forall_inv {env : Env} {d : Nat}
    {ty body t : Expr}
    (h : inferTypeCore mode eager env d (.forallE ty body) = .ok t) :
    ∃ tty u bt v, inferTypeCore mode eager env d ty = .ok tty ∧
      whnf mode eager env d tty = .ok (.sort u) ∧
      inferTypeCore mode eager env (d + 1)
        (body.instantiate1 (.fvar d ty)) = .ok bt ∧
      ensureSortCore mode eager env (d + 1) bt = .ok v ∧
      t = .sort (.imax u v) :=
  inferBody_forall_inv (by rwa [inferTypeCore_unfold] at h)

/-- Inversion for `ensureSortCore`: the subject whnfs to the sort. -/
theorem ensureSort_inv {r : CoreFns CheckM} {env : Env} {d : Nat} {t : Expr} {u : Level}
    (h : ensureSort r env d t = .ok u) : r.whnf d t = .ok (.sort u) := by
  unfold ensureSort at h
  simp only [Bind.bind, Except.bind] at h
  cases hw : r.whnf d t with
  | error err => rw [hw] at h; exact nomatch h
  | ok w =>
  rw [hw] at h
  revert h
  match w with
  | .sort u' => ?_
  | .bvar _ | .fvar _ _ | .const _ _ | .app _ _ | .lam _ _
  | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ =>
    intro h; simp [throw, throwThe, MonadExceptOf.throw] at h
  intro h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  rw [h]

/-- `ensureSort_inv` at the knot. -/
theorem ensureSortCore_inv {env : Env} {d : Nat} {t : Expr} {u : Level}
    (h : ensureSortCore mode eager env d t = .ok u) :
    whnf mode eager env d t = .ok (.sort u) :=
  ensureSort_inv h

/-- The spine head of a well-scoped expression is well-scoped. -/
theorem Expr.WScoped.getAppFn {d : Nat} :
    ∀ {e : Expr}, WScoped d e → WScoped d e.getAppFn := by
  intro e
  induction e with
  | app f a ihf _ =>
    intro h
    have hfa : WScoped d f ∧ WScoped d a := by
      simpa only [WScoped] using h
    exact ihf hfa.1
  | _ => intro h; exact h

/-- Inversion for the `let` rule of `inferTypeCore` (official
`infer_let`): the type's type is a sort, the value's full-grade type is
definitionally the type, and the result is the body's type at the
value. -/
theorem inferBody_letE_inv {r : CoreFns CheckM} {env : Env} {d : Nat}
    {ty v b t : Expr}
    (h : inferBody r env d (.letE ty v b) = .ok t) :
    ∃ tty u tv, r.infer d ty = .ok tty ∧
      ensureSort r env d tty = .ok u ∧
      r.infer d v = .ok tv ∧
      r.defeq d tv ty = .ok true ∧
      r.infer d (b.instantiate1 v) = .ok t := by
  simp only [inferBody, Bind.bind, Except.bind] at h
  cases hty : r.infer d ty with
  | error err => simp [hty] at h
  | ok tty =>
  cases hes : ensureSort r env d tty with
  | error err => simp [hty, hes] at h
  | ok u =>
  cases hv : r.infer d v with
  | error err => simp [hty, hes, hv] at h
  | ok tv =>
  cases hde : r.defeq d tv ty with
  | error err => simp [hty, hes, hv, hde] at h
  | ok r =>
  cases r with
  | false => simp [hty, hes, hv, hde, throw, throwThe, MonadExceptOf.throw] at h
  | true =>
    simp only [hty, hes, hv, hde] at h
    exact ⟨tty, u, tv, rfl, hes, rfl, hde, h⟩

/-- `inferBody_letE_inv` at the knot. -/
theorem inferTypeCore_letE_inv {env : Env} {d : Nat}
    {ty v b t : Expr}
    (h : inferTypeCore mode eager env d (.letE ty v b) = .ok t) :
    ∃ tty u tv, inferTypeCore mode eager env d ty = .ok tty ∧
      ensureSortCore mode eager env d tty = .ok u ∧
      inferTypeCore mode eager env d v = .ok tv ∧
      isDefEqCore mode eager env d tv ty = .ok true ∧
      inferTypeCore mode eager env d (b.instantiate1 v) = .ok t :=
  inferBody_letE_inv (by rwa [inferTypeCore_unfold] at h)

/-- The ζ arm of `whnfCore`: the body at the value. -/
theorem whnfCoreBody_letE_inv {r : CoreFns CheckM} {env : Env} {d : Nat}
    {ty v b e' : Expr} {c : Bool}
    (h : whnfCoreBody mode r env c d (.letE ty v b) = .ok e') :
    r.whnfCore c d (b.instantiate1 v) = .ok e' := by
  simpa [whnfCoreBody] using h

/-- `whnfCoreBody_letE_inv` at the knot. -/
theorem whnfCore_letE_inv {env : Env} {d : Nat}
    {ty v b e' : Expr} {c : Bool}
    (h : whnfCore mode eager env d (.letE ty v b) c = .ok e') :
    whnfCore mode eager env d (b.instantiate1 v) c = .ok e' :=
  whnfCoreBody_letE_inv (by rwa [whnfCore_unfold] at h)

/-! ## Inversions for the projection walk

The two inversions the native-pair projection's certificate walk
needs.  They are `V`-free inversions of the checker, which is what this
module is for, and the model tier's projection case consumes them from
here. -/

theorem whnf_forallE_eq {env : Env} {d : Nat}
    {t b e' : Expr}
    (h : whnf mode eager env d (.forallE t b) = .ok e') :
    e' = .forallE t b := by
  have h2 : whnf mode eager env d (.forallE t b) =
      .ok (.forallE t b) := by
    -- one iteration of the reduction loop suffices (task #106: the
    -- budget is `irreducible`, so peel it with its positivity witness)
    obtain ⟨k, hk⟩ := whnfLoopFuel_succ
    rw [whnf_unfold]
    show whnfLoop (pureFns mode eager env) env d whnfLoopFuel _ = _
    rw [hk]
    show whnfStep (pureFns mode eager env) env d _ (.forallE t b) = _
    unfold whnfStep
    rw [whnfCore_def, whnfCore_unfold]
    rfl
  rw [h] at h2
  exact Except.ok.inj h2

/-- `inferTypeCore_app_inv` under the name the model tier consumes. -/
theorem inferTypeCore_app_inv' {env : Env} {d : Nat}
    {f a t : Expr} (h : inferTypeCore mode eager env d (.app f a) = .ok t) :
    ∃ tf ty' body', inferTypeCore mode eager env d f = .ok tf ∧
      whnf mode eager env d tf = .ok (.forallE ty' body') ∧
      t = body'.instantiate1 a ∧
      ∃ ta, inferTypeCore mode eager env d a = .ok ta ∧
        isDefEqCore mode (argEager eager a) env d ta ty' = .ok true :=
  inferTypeCore_app_inv h

/-! ## Application-spine helpers -/

theorem getD_mem {α : Type _} {l : List α} {i : Nat} {dflt : α} (h : i < l.length) :
    l.getD i dflt ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp [List.getD]
    | succ j =>
      simp only [List.getD_cons_succ]
      exact List.mem_cons_of_mem _ (ih (by simpa using h))

theorem Expr.WScoped.getAppArgs {d : Nat} :
    ∀ {e : Expr}, WScoped d e → ∀ x ∈ e.getAppArgs, WScoped d x := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro hw x hx
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    simp only [WScoped] at hw
    rcases hx with hx | rfl
    · exact ihf hw.1 x hx
    · exact hw.2
  | _ => intro hw x hx; simp [Expr.getAppArgs] at hx

theorem Expr.WScoped.mkAppN {d : Nat} : ∀ {xs : List Expr} {f : Expr},
    WScoped d f → (∀ x ∈ xs, WScoped d x) → WScoped d (Expr.mkAppN f xs) := by
  intro xs
  induction xs with
  | nil => intro f hf _; exact hf
  | cons x xs ih =>
    intro f hf hxs
    simp only [Expr.mkAppN]
    refine ih ?_ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    simp only [WScoped]
    exact ⟨hf, hxs x List.mem_cons_self⟩

theorem looseBVarsBounded_getAppArgs {k : Nat} :
    ∀ {e : Expr}, e.looseBVarsBounded k = true →
      ∀ x ∈ e.getAppArgs, x.looseBVarsBounded k = true := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro hb x hx
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    rcases hx with hx | rfl
    · exact ihf hb.1 x hx
    · exact hb.2
  | _ => intro hb x hx; simp [Expr.getAppArgs] at hx

theorem Expr.mkAppN_append_one (f : Expr) (l : List Expr) (a : Expr) :
    Expr.mkAppN f (l ++ [a]) = .app (Expr.mkAppN f l) a := by
  induction l generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, Expr.mkAppN]; exact ih _

/-- An expression is its spine head applied to its spine arguments. -/
theorem Expr.mkAppN_getApp : ∀ (e : Expr), Expr.mkAppN e.getAppFn e.getAppArgs = e := by
  intro e
  induction e with
  | app f a ih _ =>
    simp only [Expr.getAppFn, Expr.getAppArgs]
    rw [Expr.mkAppN_append_one]
    exact congrArg (Expr.app · a) ih
  | _ => rfl

/-- The spine head of an application chain is the base's spine head. -/
theorem Expr.getAppFn_mkAppN : ∀ (args : List Expr) (f : Expr),
    (Expr.mkAppN f args).getAppFn = f.getAppFn
  | [], _ => rfl
  | a :: as, f => by
    rw [show Expr.mkAppN f (a :: as) = Expr.mkAppN (.app f a) as from rfl,
      Expr.getAppFn_mkAppN as]
    rfl

/-- The spine arguments of an application chain extend the base's. -/
theorem Expr.getAppArgs_mkAppN : ∀ (args : List Expr) (f : Expr),
    (Expr.mkAppN f args).getAppArgs = f.getAppArgs ++ args
  | [], _ => by simp [Expr.mkAppN]
  | a :: as, f => by
    rw [show Expr.mkAppN f (a :: as) = Expr.mkAppN (.app f a) as from rfl,
      Expr.getAppArgs_mkAppN as]
    simp [Expr.getAppArgs]

/-- Inversion for a firing projection rule (`reduceProjCore`): the
string-literal expansion step (`projLitToCtorPure`), then a firing
table entry, certified, and the selected field. -/
theorem reduceProjCore_inv {r : CoreFns CheckM} {env : Env} {d : Nat} {sn : Name} {i : Nat}
    {c m : Expr}
    (h : reduceProjCore mode r env d sn i c = .ok (some m)) :
    ∃ e₃ us entry, projLitToCtor r env d c = .ok e₃ ∧
      e₃.getAppFn = .const entry.ctor us ∧
      env.findProj? sn i = some entry ∧
      i < entry.numFields ∧
      e₃.getAppArgs.length = entry.numParams + entry.numFields ∧
      us.length = entry.levelParams.length ∧
      m = e₃.getAppArgs.getD (entry.numParams + i) (.bvar 0) ∧
      projCertAt env mode.verifiedChecks entry.ctor e₃.getAppArgs = true := by
  simp only [reduceProjCore, Bind.bind, Except.bind] at h
  cases hlit : projLitToCtor r env d c with
  | error err => rw [hlit] at h; exact nomatch h
  | ok e₃ =>
  rw [hlit] at h
  dsimp only at h
  cases hfp : env.findProj? sn i with
  | none => rw [hfp] at h; simp [pure, Except.pure] at h
  | some entry =>
  rw [hfp] at h
  dsimp only at h
  cases hfn : e₃.getAppFn with
  | const k us =>
    rw [hfn] at h
    dsimp only at h
    split at h
    next hcond =>
      obtain ⟨rfl, hi, hlen, hus⟩ := hcond
      cases hcert : projCertAt env mode.verifiedChecks entry.ctor e₃.getAppArgs with
      | true =>
        simp only [hcert, ite_true, pure, Except.pure, Except.ok.injEq,
          Option.some.injEq] at h
        exact ⟨e₃, us, entry, rfl, hfn, rfl, hi, hlen, hus, h.symm, hcert⟩
      | false => simp [hcert, pure, Except.pure] at h
    next => simp [pure, Except.pure] at h
  | _ => rw [hfn] at h; simp [pure, Except.pure] at h

/-- Inversion for `whnfCore` on projections: the scrutinee reduced
(`whnf`, or the cheap `whnfCore` at `cheap_proj`), then either the input
itself (a stuck projection keeps its scrutinee as it was, official
`whnf_core`: `reduce_proj` fails and the input is returned) or a firing
projection rule (`reduceProjCore`) and the field's head normalization. -/
theorem whnfCoreBody_proj_inv {r : CoreFns CheckM} {env : Env} {d : Nat} {sn : Name}
    {i : Nat} {e e' : Expr} {c : Bool}
    (h : whnfCoreBody mode r env c d (.proj sn i e) = .ok e') :
    ∃ e₂, ((c = true ∧ r.whnfCore true d e = .ok e₂) ∨
        (c = false ∧ r.whnf d e = .ok e₂)) ∧
      (e' = .proj sn i e ∨
        ∃ m, reduceProjCore mode r env d sn i e₂ = .ok (some m) ∧
          r.whnfCore c d m = .ok e') := by
  simp only [whnfCoreBody, Bind.bind, Except.bind] at h
  cases c with
  | true =>
    simp only [↓reduceIte] at h
    cases hx : r.whnfCore true d e with
    | error err => rw [hx] at h; exact nomatch h
    | ok e₂ =>
    rw [hx] at h
    dsimp only at h
    refine ⟨e₂, (Or.inl ⟨rfl, rfl⟩), ?_⟩
    cases hr : reduceProjCore mode r env d sn i e₂ with
    | error err => rw [hr] at h; exact nomatch h
    | ok o =>
    rw [hr] at h
    dsimp only at h
    cases o with
    | some m => exact Or.inr ⟨m, rfl, h⟩
    | none => exact Or.inl (Except.ok.inj h).symm
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hx : r.whnf d e with
    | error err => rw [hx] at h; exact nomatch h
    | ok e₂ =>
    rw [hx] at h
    dsimp only at h
    refine ⟨e₂, (Or.inr ⟨rfl, rfl⟩), ?_⟩
    cases hr : reduceProjCore mode r env d sn i e₂ with
    | error err => rw [hr] at h; exact nomatch h
    | ok o =>
    rw [hr] at h
    dsimp only at h
    cases o with
    | some m => exact Or.inr ⟨m, rfl, h⟩
    | none => exact Or.inl (Except.ok.inj h).symm

/-- `whnfCoreBody_proj_inv` at the knot. -/
theorem whnf_proj_inv {env : Env} {d : Nat} {sn : Name} {i : Nat} {e e' : Expr}
    {c : Bool}
    (h : whnfCore mode eager env d (.proj sn i e) c = .ok e') :
    ∃ e₂, ((c = true ∧ whnfCore mode eager env d e true = .ok e₂) ∨
        (c = false ∧ whnf mode eager env d e = .ok e₂)) ∧
      (e' = .proj sn i e ∨
        ∃ m, reduceProjCorePure mode eager env d sn i e₂ = .ok (some m) ∧
          whnfCore mode eager env d m c = .ok e') :=
  whnfCoreBody_proj_inv (by rwa [whnfCore_unfold] at h)

/-- At the verified mode the fire's gate is the arity check
(`projCertAt`; parity mirrors official, 2026-09-06): the head is a
stored constructor whose telescope has the spine's syntactic arity. -/
theorem projCertAt_verified_inv {env : Env} {c : Name} {args : List Expr}
    (h : projCertAt env CheckMode.verified.verifiedChecks c args = true) :
    ∃ cvC nP nF T, env.find? c = some (.ctorInfo cvC nP nF T) ∧
      teleArityOk cvC.type args = true := by
  simp only [projCertAt, CheckMode.verifiedChecks, ↓reduceIte, projCert] at h
  split at h
  · rename_i cvC nP nF T hf
    exact ⟨cvC, nP, nF, T, hf, h⟩
  · exact nomatch h

/-- **The major chain's induction principle.**  `prepareMajor` runs
`whnf`, the literal conversion and the rescue in one of two orders
(the K-flagged one runs the rescue alone, or the rescue and the literal
conversion; elsewhere the rescue on the raw major, then — failing a
constructor — `whnf`, the literal conversion and the rescue again, task
#342 R2); a property each step preserves is carried from the raw major
to the prepared one whichever order ran.  Task #334: at a K-flagged recursor `whnf` runs only when
the rescue did NOT already produce a constructor (`hca` below) — the
`hwhnf` hypothesis is simply unused on that branch, since `hlit`/`hmaj`
alone connect `a` to `m` there.  Every consumer of the chain (scoping,
bound variables, leaves, the P tier's readings and gradings) is an
instance, so none of them names the order. -/
theorem prepareMajorFueled_ind {r : CoreFns CheckM} {env : Env} {d : Nat} {recName : Name}
    {isK : Bool}
    {rules : List RecRule} {a m : Expr}
    (h : prepareMajor mode r env d recName isK rules a = .ok m)
    (P : Expr → Prop)
    (hwhnf : ∀ {e e' : Expr}, r.whnf d e = .ok e' → P e → P e')
    (hlit : ∀ {e e' : Expr},
      litMajorToCtor r env d e = .ok e' → P e → P e')
    (hmaj : ∀ {e e' : Expr},
      majorToCtor mode r env d recName isK rules e = .ok e' → P e → P e')
    (ha : P a) : P m := by
  simp only [prepareMajor, Bind.bind, Except.bind] at h
  by_cases hk : isK = true
  · rw [ite_eq_left hk] at h
    cases h₁ : majorToCtor mode r env d recName isK rules a with
    | error err => rw [h₁] at h; exact nomatch h
    | ok m₁ =>
      rw [h₁] at h
      dsimp only at h
      by_cases hca : isCtorApp env m₁ = true
      · rw [ite_eq_left hca] at h
        exact hlit h (hmaj h₁ ha)
      · rw [ite_eq_right hca] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact h ▸ hmaj h₁ ha
  · -- the structure rescues on the major as found first (task #342 R2),
    -- then, failing a constructor, whnf, literal and rescue again
    rw [ite_eq_right hk] at h
    by_cases hs : a.isStrLit = true
    · rw [ite_eq_left hs] at h
      simp only [pure, Except.pure] at h
      have hE : P a := ha
      generalize a = mE at h hE
      by_cases hca : (isCtorApp env mE && !mE.isNatSuccApp) = true
      · rw [ite_eq_left hca] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact h ▸ hE
      · rw [ite_eq_right hca] at h
        cases h₁ : r.whnf d mE with
        | error err => rw [h₁] at h; exact nomatch h
        | ok m₁ =>
          rw [h₁] at h
          dsimp only at h
          cases h₂ : litMajorToCtor r env d m₁ with
          | error err => rw [h₂] at h; exact nomatch h
          | ok m₂ =>
            rw [h₂] at h
            dsimp only at h
            exact hmaj h (hlit h₂ (hwhnf h₁ hE))
    · rw [ite_eq_right hs] at h
      cases h₀ : majorToCtor mode r env d recName isK rules a with
      | error err => rw [h₀] at h; exact nomatch h
      | ok mE =>
      rw [h₀] at h
      dsimp only at h
      have hE : P mE := hmaj h₀ ha
      by_cases hca : (isCtorApp env mE && !mE.isNatSuccApp) = true
      · rw [ite_eq_left hca] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact h ▸ hE
      · rw [ite_eq_right hca] at h
        cases h₁ : r.whnf d mE with
        | error err => rw [h₁] at h; exact nomatch h
        | ok m₁ =>
          rw [h₁] at h
          dsimp only at h
          cases h₂ : litMajorToCtor r env d m₁ with
          | error err => rw [h₂] at h; exact nomatch h
          | ok m₂ =>
            rw [h₂] at h
            dsimp only at h
            exact hmaj h (hlit h₂ (hwhnf h₁ hE))

/-- **The recursor's arity at a successful iota step** (task #342 L18):
the stored type has the spine's number of syntactic ∀-binders. -/
theorem iotaRec_arity {r : CoreFns CheckM} {env : Env} {d : Nat} {e eout : Expr} {c : Name}
    {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (h : iotaRec mode r env d e = .ok (some eout))
    (hfn : e.getAppFn = .const c us)
    (hfc : env.find? c = some (.recInfo cv mI rP isK rules)) :
    (Expr.peelPis (mI + 1) cv.type).isSome = true := by
  simp only [iotaRec, Bind.bind, Except.bind] at h
  rw [hfn] at h
  dsimp only at h
  rw [hfc] at h
  dsimp only at h
  by_cases hlen : e.getAppArgs.length = mI + 1 ∧
      us.length = cv.levelParams.length ∧ (Expr.peelPis (mI + 1) cv.type).isSome = true
  · exact hlen.2.2
  · rw [ite_eq_right hlen] at h; exact nomatch h

/-- Inversion of a successful iota step. -/
theorem iotaRec_inv {R : CoreFns CheckM} {env : Env} {d : Nat} {e eout : Expr}
    (h : iotaRec mode R env d e = .ok (some eout)) :
    ∃ c us cv mI rP isK rules major cj usj cvj cnP cnF induct r,
      e.getAppFn = .const c us ∧
      env.find? c = some (.recInfo cv mI rP isK rules) ∧
      e.getAppArgs.length = mI + 1 ∧
      us.length = cv.levelParams.length ∧
      prepareMajor mode R env d c isK rules (e.getAppArgs.getD mI (.bvar 0)) =
        .ok major ∧
      major.getAppFn = .const cj usj ∧
      env.find? cj = some (.ctorInfo cvj cnP cnF induct) ∧
      rules.find? (fun r' => r'.ctor == cj) = some r ∧
      major.getAppArgs.length = cnP + r.nfields ∧
      (mode.verifiedChecks = true → ∃ c3, iotaCaseAt R.whnf
          env.find? isK induct (recFireComparands r cnP cv.levelParams us cvj.levelParams
            e.getAppArgs rP).1 = .ok c3 ∧ (c3 = true →
        Level.isEquivList usj
          (recFireComparands r cnP cv.levelParams us cvj.levelParams
            e.getAppArgs rP).1 = some true ∧
        defEqList R env d (major.getAppArgs.take cnP)
          (recFireComparands r cnP cv.levelParams us cvj.levelParams
            e.getAppArgs rP).2 = .ok true ∧
        iotaCertsFull R env d
          (cvj.type.instantiateLevelParams cvj.levelParams usj)
          major.getAppArgs = .ok true ∧
        iotaIndexOk R env d mI rP cnP
          (cvj.type.instantiateLevelParams cvj.levelParams usj)
          major.getAppArgs ((e.getAppArgs.take mI).drop rP) = .ok true)) ∧
      eout = r.iotaReduct cv.levelParams us rP
        (e.getAppArgs.take rP ++ major.getAppArgs.drop cnP) := by
  simp only [iotaRec, Bind.bind, Except.bind] at h
  revert h
  cases hfn : e.getAppFn with
  | bvar i => intro h; exact nomatch h
  | fvar i ty => intro h; exact nomatch h
  | sort u => intro h; exact nomatch h
  | app f a => intro h; exact nomatch h
  | lam ty body => intro h; exact nomatch h
  | forallE ty body => intro h; exact nomatch h
  | letE ty v body => intro h; exact nomatch h
  | lit l => intro h; exact nomatch h
  | proj sn i pe => intro h; exact nomatch h
  | const c us =>
  intro h
  dsimp only at h
  revert h
  match hfc : env.find? c with
  | none => intro h; exact nomatch h
  | some (.axiomInfo _) => intro h; exact nomatch h
  | some (.defnInfo _ _ _) => intro h; exact nomatch h
  | some (.thmInfo _) => intro h; exact nomatch h
  | some (.indInfo _ _) => intro h; exact nomatch h
  | some (.ctorInfo _ _ _ _) => intro h; exact nomatch h
  | some (.recInfo cv mI rP isK rules) => ?_
  intro h
  dsimp only at h
  by_cases hlen : e.getAppArgs.length = mI + 1 ∧
      us.length = cv.levelParams.length ∧ (Expr.peelPis (mI + 1) cv.type).isSome = true
  case neg => rw [ite_eq_right hlen] at h; exact nomatch h
  rw [ite_eq_left hlen] at h
  try simp only [Bind.bind, Except.bind] at h
  cases hprep : prepareMajor mode R env d c isK rules
      (e.getAppArgs.getD mI (.bvar 0)) with
  | error err => rw [hprep] at h; exact nomatch h
  | ok major =>
  rw [hprep] at h
  dsimp only at h
  revert h
  cases hmfn : major.getAppFn with
  | bvar i => intro h; exact nomatch h
  | fvar i ty => intro h; exact nomatch h
  | sort u => intro h; exact nomatch h
  | app f a => intro h; exact nomatch h
  | lam ty body => intro h; exact nomatch h
  | forallE ty body => intro h; exact nomatch h
  | letE ty v body => intro h; exact nomatch h
  | lit l => intro h; exact nomatch h
  | proj sn i pe => intro h; exact nomatch h
  | const cj usj =>
  intro h
  dsimp only at h
  revert h
  match hfj : env.find? cj with
  | none => intro h; exact nomatch h
  | some (.axiomInfo _) => intro h; exact nomatch h
  | some (.defnInfo _ _ _) => intro h; exact nomatch h
  | some (.thmInfo _) => intro h; exact nomatch h
  | some (.indInfo _ _) => intro h; exact nomatch h
  | some (.recInfo _ _ _ _ _) => intro h; exact nomatch h
  | some (.ctorInfo cvj cnP cnF induct) => ?_
  intro h
  dsimp only at h
  revert h
  cases hrule : rules.find? (fun r' => r'.ctor == cj) with
  | none => intro h; exact nomatch h
  | some r =>
  intro h
  dsimp only at h
  by_cases hml : major.getAppArgs.length = cnP + r.nfields
  case neg => rw [ite_eq_right hml] at h; exact nomatch h
  rw [ite_eq_left hml] at h
  try simp only [Bind.bind, Except.bind] at h
  -- Task #342 (r1): the case-3 decision is a certificate family, gated
  -- off at the trusted mode — one `mode.verifiedChecks` split outside
  -- the case split's.
  by_cases hμ : mode.verifiedChecks = true
  case neg =>
    rw [ite_eq_right hμ] at h
    simp only [pure, Except.pure, ↓reduceIte, Except.ok.injEq,
      Option.some.injEq] at h
    exact ⟨c, us, cv, mI, rP, isK, rules, major, cj, usj, cvj, cnP,
      cnF, induct, r, rfl, hfc, hlen.1, hlen.2.1, hprep, hmfn, hfj, hrule,
      hml, fun hμ' => absurd hμ' hμ, h.symm⟩
  rw [ite_eq_left hμ] at h
  generalize hcmp : recFireComparands r cnP cv.levelParams us cvj.levelParams
    e.getAppArgs rP = cmp at h
  cases hc3 : iotaCaseAt R.whnf env.find? isK induct cmp.1 with
  | error err => rw [hc3] at h; exact nomatch h
  | ok c3 =>
  rw [hc3] at h
  dsimp only at h
  by_cases h3 : c3 = true
  · rw [ite_eq_left h3] at h
    try simp only [Bind.bind, Except.bind] at h
    cases hlev : Level.isEquivList usj cmp.1 with
    | none => rw [hlev] at h; simp [liftFueled] at h
    | some bl =>
    rw [hlev] at h
    simp only [liftFueled, pure, Except.pure] at h
    try dsimp only at h
    cases bl with
    | false => simp [pure, Except.pure] at h
    | true =>
    simp only [↓reduceIte] at h
    try simp only [Bind.bind, Except.bind] at h
    cases hpeq : defEqList R env d (major.getAppArgs.take cnP)
        cmp.2 with
    | error err => rw [hpeq] at h; exact nomatch h
    | ok rp =>
    rw [hpeq] at h
    dsimp only at h
    cases rp with
    | false => simp [pure, Except.pure] at h
    | true =>
    simp only [↓reduceIte] at h
    try simp only [Bind.bind, Except.bind] at h
    cases hmcerts : iotaCertsFull R env d
        (cvj.type.instantiateLevelParams cvj.levelParams usj)
        major.getAppArgs with
    | error err => rw [hmcerts] at h; exact nomatch h
    | ok rmc =>
    rw [hmcerts] at h
    dsimp only at h
    cases rmc with
    | false => simp [pure, Except.pure] at h
    | true =>
    simp only [↓reduceIte] at h
    try simp only [Bind.bind, Except.bind] at h
    -- the index block (`iotaIndexOk`)
    cases hidx : iotaIndexOk R env d mI rP cnP
        (cvj.type.instantiateLevelParams cvj.levelParams usj)
        major.getAppArgs ((e.getAppArgs.take mI).drop rP) with
    | error err => rw [hidx] at h; exact nomatch h
    | ok ri =>
    rw [hidx] at h
    dsimp only at h
    cases ri with
    | false => simp [pure, Except.pure] at h
    | true =>
    simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at h
    exact ⟨c, us, cv, mI, rP, isK, rules, major, cj, usj, cvj, cnP,
      cnF, induct, r, rfl, hfc, hlen.1, hlen.2.1, hprep, hmfn, hfj, hrule,
      hml, fun _ => ⟨c3, by rw [hcmp]; exact hc3,
        fun _ => by rw [hcmp]; exact ⟨hlev, hpeq, hmcerts, hidx⟩⟩, h.symm⟩
  · rw [ite_eq_right h3] at h
    simp only [pure, Except.pure, ↓reduceIte, Except.ok.injEq,
      Option.some.injEq] at h
    exact ⟨c, us, cv, mI, rP, isK, rules, major, cj, usj, cvj, cnP,
      cnF, induct, r, rfl, hfc, hlen.1, hlen.2.1, hprep, hmfn, hfj, hrule,
      hml, fun _ => ⟨c3, by rw [hcmp]; exact hc3, fun h3' => absurd h3' h3⟩, h.symm⟩

/-- Inversion of the canonical-index comparison where the recursor has
indices: the constructor telescope's residual exists and its index
arguments compare equal to the recursor's. -/
theorem iotaIndexOk_inv {r : CoreFns CheckM} {env : Env} {d mI rP cnP : Nat} {tyCtor : Expr}
    {margs idx : List Expr}
    (h : iotaIndexOk r env d mI rP cnP tyCtor margs idx = .ok true)
    (hne : mI ≠ rP) :
    ∃ residual, piResidual tyCtor margs = some residual ∧
      defEqList r env d (residual.getAppArgs.drop cnP) idx =
        .ok true := by
  simp only [iotaIndexOk, ite_eq_right hne] at h
  cases hres : piResidual tyCtor margs with
  | none => rw [hres] at h; simp [pure, Except.pure] at h
  | some residual => rw [hres] at h; exact ⟨residual, rfl, h⟩

/-- Inversion of the stuck-major rescue: either the major is returned
unchanged, or a constructor application was fabricated — in the
K branch certified by proof irrelevance, in the structure-eta branch
guarded by the η law's keys (no certificate), in the `And` branch by proof irrelevance again — and its
scoping was checked syntactically (the scope guard). -/
theorem majorToCtor_inv {r : CoreFns CheckM} {env : Env} {d : Nat} {recName : Name} {isK : Bool}
    {rules : List RecRule} {major major' : Expr}
    (h : majorToCtor mode r env d recName isK rules major = .ok major') :
    major' = major ∨
    (major'.wscopedB d = true ∧ major'.looseBVarsBounded 0 = true ∧
     major'.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true ∧
     ∃ rl cvj cnP cnF tmaj₀ tmaj T ust cvT caps,
       rules = [rl] ∧
       env.find? rl.ctor = some (.ctorInfo cvj cnP cnF T) ∧
       env.find? T = some (.indInfo cvT caps) ∧
       r.inferIO d major = .ok tmaj₀ ∧
       r.whnf d tmaj₀ = .ok tmaj ∧
       tmaj.getAppFn = .const T ust ∧
       ((isK = true ∧
         cvj.levelParams.length = ust.length ∧
         cnP ≤ tmaj.getAppArgs.length ∧
         major' = Expr.mkAppN (.const rl.ctor ust)
           (tmaj.getAppArgs.take cnP) ∧
         (∃ tfab, r.inferIO d major' = .ok tfab ∧
           r.defeq d tmaj tfab = .ok true) ∧
         (mode.verifiedChecks = true →
           proofIrrel r d major' major = .ok true)) ∨
        (∃ tbl, etaRescueTable? (env.findTable? T) rl.ctor cvj cvT caps = some tbl ∧
         tmaj.getAppArgs.length = tbl.numParams ∧
         ust.length = cvT.levelParams.length ∧
         major' = Expr.mkAppN (.const tbl.ctor ust)
           (etaFabArgsE T tmaj.getAppArgs major tbl.numFields)) ∨
        (T = andName ∧
         tmaj.getAppArgs.length = cnP ∧
         cvj.levelParams.length = ust.length ∧
         andRescueSlots env rl.ctor cnP = true ∧
         major' = Expr.mkAppN (.const rl.ctor ust)
           (tmaj.getAppArgs ++ [.proj T 0 major, .proj T 1 major]) ∧
         (∃ tfab, r.inferIO d major' = .ok tfab ∧
           r.defeq d tmaj tfab = .ok true) ∧
         (mode.verifiedChecks = true →
           proofIrrel r d major' major = .ok true)))) := by
  simp only [majorToCtor, Bind.bind, Except.bind] at h
  revert h
  cases hca : isCtorApp env major with
  | true =>
    intro h
    simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    exact Or.inl h.symm
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  match hrs : rules with
  | [] =>
    intro h; dsimp only at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact Or.inl h.symm
  | _ :: _ :: _ =>
    intro h; dsimp only at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact Or.inl h.symm
  | [rl] =>
  intro h
  dsimp only at h
  revert h
  match hfj : env.find? rl.ctor with
  | none =>
    intro h; dsimp only at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact Or.inl h.symm
  | some (.axiomInfo _) | some (.defnInfo _ _ _) | some (.thmInfo _)
  | some (.indInfo _ _) | some (.recInfo _ _ _ _ _) =>
    intro h; dsimp only at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact Or.inl h.symm
  | some (.ctorInfo cvj cnP cnF T) =>
  intro h
  dsimp only at h
  revert h
  match hfT : env.find? T with
  | none =>
    intro h; dsimp only at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact Or.inl h.symm
  | some (.axiomInfo _) | some (.defnInfo _ _ _) | some (.thmInfo _)
  | some (.ctorInfo _ _ _ _) | some (.recInfo _ _ _ _ _) =>
    intro h; dsimp only at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact Or.inl h.symm
  | some (.indInfo cvT caps) =>
  intro h
  dsimp only at h
  by_cases hK : isK = true
  · rw [ite_eq_left hK] at h
    try simp only [Bind.bind, Except.bind] at h
    cases hti : r.inferIO d major with
    | error err => rw [hti] at h; exact nomatch h
    | ok tmaj₀ =>
    rw [hti] at h
    dsimp only at h
    cases htw : r.whnf d tmaj₀ with
    | error err => rw [htw] at h; exact nomatch h
    | ok tmaj =>
    rw [htw] at h
    dsimp only at h
    revert h
    cases hth : tmaj.getAppFn with
    | bvar i =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | fvar i ty =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | sort u =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | app f a =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | lam ty body =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | forallE ty body =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | letE ty v body =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | lit l =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | proj sn i pe =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | const T' ust =>
    intro h
    dsimp only at h
    by_cases hTl : T' = T ∧ cvj.levelParams.length = ust.length
    case neg =>
      rw [ite_eq_right hTl] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    obtain ⟨rfl, hlvl⟩ := hTl
    rw [ite_eq_left ⟨rfl, hlvl⟩] at h
    by_cases harK1 : cnP ≤ tmaj.getAppArgs.length
    case neg =>
      rw [ite_eq_right harK1] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    rw [ite_eq_left harK1] at h
    cases hguard : (Expr.mkAppN (.const rl.ctor ust)
          (tmaj.getAppArgs.take cnP)).wscopedB d &&
        (Expr.mkAppN (.const rl.ctor ust)
          (tmaj.getAppArgs.take cnP)).looseBVarsBounded 0 &&
        (Expr.mkAppN (.const rl.ctor ust)
          (tmaj.getAppArgs.take cnP)).fvarLeaves.all
          (fun l => major.fvarLeaves.contains l) with
    | false =>
      rw [hguard] at h
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at h
      exact Or.inl h.symm
    | true =>
    rw [hguard] at h
    simp only [↓reduceIte] at h
    try simp only [Bind.bind, Except.bind] at h
    cases htf : r.inferIO d
        (Expr.mkAppN (.const rl.ctor ust)
          (tmaj.getAppArgs.take cnP)) with
    | error err => rw [htf] at h; exact nomatch h
    | ok tfab =>
    rw [htf] at h
    dsimp only at h
    cases hdeq : r.defeq d tmaj tfab with
    | error err => rw [hdeq] at h; exact nomatch h
    | ok bde =>
    rw [hdeq] at h
    dsimp only at h
    cases bde with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at h
      exact Or.inl h.symm
    | true =>
    simp only [↓reduceIte] at h
    try simp only [Bind.bind, Except.bind] at h
    -- Task #342 (r1): proof irrelevance here is a certificate family,
    -- gated off at the trusted mode (`certAtI mode (proofIrrelI ...)`
    -- in the cached twin).
    by_cases hμ : mode.verifiedChecks = true
    case neg =>
      rw [ite_eq_right hμ] at h
      simp only [pure, Except.pure, ↓reduceIte, Except.ok.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hguard
      exact Or.inr ⟨hguard.1.1, hguard.1.2, hguard.2,
        rl, cvj, cnP, cnF, tmaj₀, tmaj, T', ust, cvT, caps,
        rfl, hfj, hfT, rfl, htw, hth,
        Or.inl ⟨hK, hlvl, harK1, rfl,
          ⟨tfab, htf, hdeq⟩, fun hμ' => absurd hμ' hμ⟩⟩
    rw [ite_eq_left hμ] at h
    cases hpi : proofIrrel r d
        (Expr.mkAppN (.const rl.ctor ust)
          (tmaj.getAppArgs.take cnP)) major with
    | error err => rw [hpi] at h; exact nomatch h
    | ok bpi =>
    rw [hpi] at h
    dsimp only at h
    cases bpi with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at h
      exact Or.inl h.symm
    | true =>
    simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [Bool.and_eq_true] at hguard
    exact Or.inr ⟨hguard.1.1, hguard.1.2, hguard.2,
      rl, cvj, cnP, cnF, tmaj₀, tmaj, T', ust, cvT, caps,
      rfl, hfj, hfT, rfl, htw, hth,
      Or.inl ⟨hK, hlvl, harK1, rfl,
        ⟨tfab, htf, hdeq⟩, fun _ => hpi⟩⟩
  · rw [ite_eq_right hK] at h
    cases hE : etaRescueTable? (env.findTable? T) rl.ctor cvj cvT caps with
    | none =>
      rw [hE] at h
      dsimp only at h
      by_cases hA : T = andName
      case neg =>
        rw [ite_eq_right hA] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      rw [ite_eq_left hA] at h
      try simp only [Bind.bind, Except.bind] at h
      cases hti : r.inferIO d major with
      | error err => rw [hti] at h; exact nomatch h
      | ok tmaj₀ =>
      rw [hti] at h
      dsimp only at h
      cases htw : r.whnf d tmaj₀ with
      | error err => rw [htw] at h; exact nomatch h
      | ok tmaj =>
      rw [htw] at h
      dsimp only at h
      revert h
      cases hth : tmaj.getAppFn with
      | bvar i =>
        intro h; dsimp only at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      | fvar i ty =>
        intro h; dsimp only at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      | sort u =>
        intro h; dsimp only at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      | app f a =>
        intro h; dsimp only at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      | lam ty body =>
        intro h; dsimp only at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      | forallE ty body =>
        intro h; dsimp only at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      | letE ty v body =>
        intro h; dsimp only at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      | lit l =>
        intro h; dsimp only at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      | proj sn i pe =>
        intro h; dsimp only at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      | const T' ust =>
      intro h
      dsimp only at h
      by_cases hTl : T' = T ∧ tmaj.getAppArgs.length = cnP ∧
          cvj.levelParams.length = ust.length ∧
          andRescueSlots env rl.ctor cnP = true
      case neg =>
        rw [ite_eq_right hTl] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      obtain ⟨rfl, hplen, hlvl, hslots⟩ := hTl
      rw [ite_eq_left ⟨rfl, hplen, hlvl, hslots⟩] at h
      cases hguard : (Expr.mkAppN (.const rl.ctor ust)
            (tmaj.getAppArgs ++ [.proj T' 0 major, .proj T' 1 major])).wscopedB d &&
          (Expr.mkAppN (.const rl.ctor ust)
            (tmaj.getAppArgs ++ [.proj T' 0 major, .proj T' 1 major])).looseBVarsBounded 0 &&
          (Expr.mkAppN (.const rl.ctor ust)
            (tmaj.getAppArgs ++ [.proj T' 0 major, .proj T' 1 major])).fvarLeaves.all
            (fun l => major.fvarLeaves.contains l) with
      | false =>
        rw [hguard] at h
        simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq] at h
        exact Or.inl h.symm
      | true =>
      rw [hguard] at h
      simp only [↓reduceIte] at h
      try simp only [Bind.bind, Except.bind] at h
      cases htf : r.inferIO d (Expr.mkAppN (.const rl.ctor ust)
            (tmaj.getAppArgs ++ [.proj T' 0 major, .proj T' 1 major])) with
      | error err => rw [htf] at h; exact nomatch h
      | ok tfab =>
      rw [htf] at h
      dsimp only at h
      cases hdeq : r.defeq d tmaj tfab with
      | error err => rw [hdeq] at h; exact nomatch h
      | ok bde =>
      rw [hdeq] at h
      dsimp only at h
      cases bde with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq] at h
        exact Or.inl h.symm
      | true =>
      simp only [↓reduceIte] at h
      try simp only [Bind.bind, Except.bind] at h
      -- Task #342 (r1): proof irrelevance here, as in the K branch, is
      -- a certificate family — gated off at the trusted mode.
      by_cases hμ : mode.verifiedChecks = true
      case neg =>
        rw [ite_eq_right hμ] at h
        simp only [pure, Except.pure, ↓reduceIte, Except.ok.injEq] at h
        subst h
        simp only [Bool.and_eq_true] at hguard
        exact Or.inr ⟨hguard.1.1, hguard.1.2, hguard.2,
          rl, cvj, cnP, cnF, tmaj₀, tmaj, T', ust, cvT, caps,
          rfl, hfj, hfT, rfl, htw, hth,
          Or.inr (Or.inr ⟨hA, hplen, hlvl, hslots, rfl,
            ⟨tfab, htf, hdeq⟩, fun hμ' => absurd hμ' hμ⟩)⟩
      rw [ite_eq_left hμ] at h
      cases hpi : proofIrrel r d (Expr.mkAppN (.const rl.ctor ust)
            (tmaj.getAppArgs ++ [.proj T' 0 major, .proj T' 1 major])) major with
      | error err => rw [hpi] at h; exact nomatch h
      | ok bpi =>
      rw [hpi] at h
      dsimp only at h
      cases bpi with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq] at h
        exact Or.inl h.symm
      | true =>
      simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hguard
      exact Or.inr ⟨hguard.1.1, hguard.1.2, hguard.2,
        rl, cvj, cnP, cnF, tmaj₀, tmaj, T', ust, cvT, caps,
        rfl, hfj, hfT, rfl, htw, hth,
        Or.inr (Or.inr ⟨hA, hplen, hlvl, hslots, rfl,
          ⟨tfab, htf, hdeq⟩, fun _ => hpi⟩)⟩
    | some tbl =>
    rw [hE] at h
    dsimp only at h
    try simp only [Bind.bind, Except.bind] at h
    cases hti : r.inferIO d major with
    | error err => rw [hti] at h; exact nomatch h
    | ok tmaj₀ =>
    rw [hti] at h
    dsimp only at h
    cases htw : r.whnf d tmaj₀ with
    | error err => rw [htw] at h; exact nomatch h
    | ok tmaj =>
    rw [htw] at h
    dsimp only at h
    revert h
    cases hth : tmaj.getAppFn with
    | bvar i =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | fvar i ty =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | sort u =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | app f a =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | lam ty body =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | forallE ty body =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | letE ty v body =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | lit l =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | proj sn i pe =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | const T' ust =>
    intro h
    dsimp only at h
    by_cases hTl : T' = T ∧ tmaj.getAppArgs.length = tbl.numParams ∧
        ust.length = cvT.levelParams.length
    case neg =>
      rw [ite_eq_right hTl] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    rw [ite_eq_left hTl] at h
    obtain ⟨rfl, hplen, hlvl⟩ := hTl
    cases hnzr : familyNeverZeroAt r.whnf cvT caps ust with
    | error err => rw [hnzr] at h; exact nomatch h
    | ok nz =>
    rw [hnzr] at h
    dsimp only at h
    cases nz with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | true =>
    simp only [↓reduceIte] at h
    cases hguard : (Expr.mkAppN (.const tbl.ctor ust)
          (etaFabArgsE T' tmaj.getAppArgs major
            tbl.numFields)).wscopedB d &&
        (Expr.mkAppN (.const tbl.ctor ust)
          (etaFabArgsE T' tmaj.getAppArgs major
            tbl.numFields)).looseBVarsBounded 0 &&
        (Expr.mkAppN (.const tbl.ctor ust)
          (etaFabArgsE T' tmaj.getAppArgs major
            tbl.numFields)).fvarLeaves.all
          (fun l => major.fvarLeaves.contains l) with
    | false =>
      rw [hguard] at h
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at h
      exact Or.inl h.symm
    | true =>
    rw [hguard] at h
    simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [Bool.and_eq_true] at hguard
    exact Or.inr ⟨hguard.1.1, hguard.1.2, hguard.2,
      rl, cvj, cnP, cnF, tmaj₀, tmaj, T', ust, cvT, caps,
      rfl, hfj, hfT, rfl, htw, hth,
      Or.inr (Or.inl ⟨tbl, hE, hplen, hlvl, rfl⟩)⟩

/-- Inversion of one pairwise-defeq step. -/
theorem defEqList_step_inv {env : Env} {d : Nat} {a b : Expr}
    {as bs : List Expr}
    (h : defEqListPure mode eager env d (a :: as) (b :: bs) = .ok true) :
    isDefEqCore mode eager env d a b = .ok true ∧
    defEqListPure mode eager env d as bs = .ok true := by
  dsimp only [defEqListPure] at h
  simp only [defEqList, Bind.bind, Except.bind] at h
  simp only [defeq_def, defEqList_fold] at h
  cases hde : isDefEqCore mode eager env d a b with
  | error err => rw [hde] at h; exact nomatch h
  | ok r =>
  rw [hde] at h
  dsimp only at h
  cases r with
  | false => simp [pure, Except.pure] at h
  | true =>
  simp only [↓reduceIte] at h
  exact ⟨rfl, h⟩

/-- Inversion of the lazy delta same-head spine congruence: both sides
are applications of the same constant, at pointwise-equivalent levels,
with pairwise definitionally equal spines of equal length, compared
last to first (the reversed spines). -/
theorem defeqSpine_inv {env : Env} {d : Nat} {a b : Expr}
    (h : defeqSpinePure mode eager env d a b = .ok true) :
    ∃ n us us', a.getAppFn = .const n us ∧ b.getAppFn = .const n us' ∧
      a.getAppArgs.length = b.getAppArgs.length ∧
      Level.isEquivList us us' = some true ∧
      defEqListPure mode eager env d a.getAppArgs.reverse
        b.getAppArgs.reverse = .ok true := by
  dsimp only [defeqSpinePure] at h
  simp only [defeqSpine, defEqList_fold] at h
  revert h
  match hfa : a.getAppFn with
  | .bvar _ | .fvar _ _ | .sort _ | .app _ _ | .lam _ _
  | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ =>
    intro h; simp [pure, Except.pure] at h
  | .const n us => ?_
  intro h
  dsimp only at h
  revert h
  match hfb : b.getAppFn with
  | .bvar _ | .fvar _ _ | .sort _ | .app _ _ | .lam _ _
  | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ =>
    intro h; simp [pure, Except.pure] at h
  | .const n' us' => ?_
  intro h
  dsimp only at h
  revert h
  split
  case isTrue hcond =>
    obtain ⟨rfl, hlen⟩ := hcond
    intro h
    revert h
    match hlev : Level.isEquivList us us' with
    | some true => intro h; exact ⟨n, us, us', rfl, rfl, hlen, hlev, h⟩
    | some false => intro h; simp [pure, Except.pure] at h
    | none => intro h; simp [pure, Except.pure] at h
  case isFalse =>
    intro h; simp [pure, Except.pure] at h

/-- Inversion of one step of the full-grade certificate (task #342
L10): the argument's FULL-grade type is defeq to the domain, and the
rest certifies. -/
theorem iotaCertsFull_step_inv {env : Env} {d : Nat}
    {ty body : Expr} {arg : Expr} {rest : List Expr}
    (h : iotaCertsFullPure mode eager env d (.forallE ty body) (arg :: rest) =
      .ok true) :
    ∃ ta, inferTypeCore mode eager env d arg = .ok ta ∧
      isDefEqCore mode eager env d ta ty = .ok true ∧
      iotaCertsFullPure mode eager env d (body.instantiate1 arg) rest = .ok true := by
  dsimp only [iotaCertsFullPure] at h
  simp only [iotaCertsFull, Bind.bind, Except.bind] at h
  simp only [infer_def, defeq_def, iotaCertsFull_fold] at h
  cases hta : inferTypeCore mode eager env d arg with
  | error err => rw [hta] at h; exact nomatch h
  | ok ta =>
  rw [hta] at h
  dsimp only at h
  cases hde : isDefEqCore mode eager env d ta ty with
  | error err => rw [hde] at h; exact nomatch h
  | ok r =>
  rw [hde] at h
  dsimp only at h
  cases r with
  | false => simp [pure, Except.pure] at h
  | true =>
  simp only [↓reduceIte] at h
  exact ⟨ta, rfl, hde, h⟩

/-- Inversion of a successful hoisted `Prop`-branch certification
(task #168): either the fast "yes" arm fired — both sides'
head-symbol readers say "proof" — or both types' sorts are `Prop` by
the slow branch.  The fast "not a proof" arm only ever answers
`false`, so it contributes nothing here.  Ungated since 2026-09-06:
the arms run in both modes, so no mode conjunct survives. -/
theorem propIrrel_inv {env : Env} {d : Nat} {a b : Expr}
    (h : propIrrelPure mode eager env d a b = .ok true) :
    (isProofFast env.find? env.findTable? a = true ∧ isProofFast env.find? env.findTable? b = true) ∨
    ∃ ta sta uT tb stb vT,
      inferTypeIO mode eager env d a = .ok ta ∧
      inferTypeIO mode eager env d ta = .ok sta ∧
      whnf mode eager env d sta = .ok (.sort uT) ∧
      Level.isEquiv uT .zero = some true ∧
      inferTypeIO mode eager env d b = .ok tb ∧
      inferTypeIO mode eager env d tb = .ok stb ∧
      whnf mode eager env d stb = .ok (.sort vT) ∧
      Level.isEquiv vT .zero = some true := by
  dsimp only [propIrrelPure] at h
  simp only [propIrrel, Bind.bind, Except.bind] at h
  simp only [inferTypeIO_def, whnf_def] at h
  split at h
  · simp [pure, Except.pure] at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true] at hc
    exact Or.inl ⟨hc.1, hc.2⟩
  refine Or.inr ?_
  cases hta : inferTypeIO mode eager env d a with
  | error err => rw [hta] at h; exact nomatch h
  | ok ta =>
  rw [hta] at h
  dsimp only at h
  cases hsta : inferTypeIO mode eager env d ta with
  | error err => rw [hsta] at h; exact nomatch h
  | ok sta =>
  rw [hsta] at h
  dsimp only at h
  cases hwta : whnf mode eager env d sta with
  | error err => rw [hwta] at h; exact nomatch h
  | ok wta =>
  rw [hwta] at h
  match wta, h with
  | .sort uT, h => ?_
  | .bvar i2, h => exact nomatch h
  | .fvar i2 t2, h => exact nomatch h
  | .const n2 us2, h => exact nomatch h
  | .app f2 a2, h => exact nomatch h
  | .lam t2 b2, h => exact nomatch h
  | .forallE t2 b2, h => exact nomatch h
  | .letE t2 v2 b2, h => exact nomatch h
  | .lit l2, h => exact nomatch h
  | .proj s2 i2 e3, h => exact nomatch h
  dsimp only at h
  cases heq1 : Level.isEquiv uT .zero with
  | none => rw [heq1] at h; simp [liftFueled] at h
  | some okA =>
  rw [heq1] at h
  try dsimp only [liftFueled] at h
  try simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  try dsimp only at h
  cases htb : inferTypeIO mode eager env d b with
  | error err => rw [htb] at h; exact nomatch h
  | ok tb =>
  rw [htb] at h
  dsimp only at h
  cases hstb : inferTypeIO mode eager env d tb with
  | error err => rw [hstb] at h; exact nomatch h
  | ok stb =>
  rw [hstb] at h
  dsimp only at h
  cases hwtb : whnf mode eager env d stb with
  | error err => rw [hwtb] at h; exact nomatch h
  | ok wtb =>
  rw [hwtb] at h
  match wtb, h with
  | .sort vT, h => ?_
  | .bvar i2, h => exact nomatch h
  | .fvar i2 t2, h => exact nomatch h
  | .const n2 us2, h => exact nomatch h
  | .app f2 a2, h => exact nomatch h
  | .lam t2 b2, h => exact nomatch h
  | .forallE t2 b2, h => exact nomatch h
  | .letE t2 v2 b2, h => exact nomatch h
  | .lit l2, h => exact nomatch h
  | .proj s2 i2 e3, h => exact nomatch h
  dsimp only at h
  cases heq2 : Level.isEquiv vT .zero with
  | none => rw [heq2] at h; simp [liftFueled] at h
  | some okB =>
  rw [heq2] at h
  try dsimp only [liftFueled] at h
  try simp only [pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨rfl, rfl⟩ : okA = true ∧ okB = true := by
    have := h
    cases okA <;> cases okB <;> simp_all
  exact ⟨ta, sta, uT, tb, stb, vT, rfl, hsta, hwta, heq1, rfl, hstb, hwtb, heq2⟩

/-- Inversion of a successful proof-irrelevance certification: both
types' sorts are `Prop`. -/
theorem proofIrrel_inv {env : Env} {d : Nat} {a b : Expr}
    (h : proofIrrelPure mode eager env d a b = .ok true) :
    ∃ ta sta uT tb stb vT,
      inferTypeIO mode eager env d a = .ok ta ∧
      inferTypeIO mode eager env d ta = .ok sta ∧
      whnf mode eager env d sta = .ok (.sort uT) ∧
      Level.isEquiv uT .zero = some true ∧
      inferTypeIO mode eager env d b = .ok tb ∧
      inferTypeIO mode eager env d tb = .ok stb ∧
      whnf mode eager env d stb = .ok (.sort vT) ∧
      Level.isEquiv vT .zero = some true := by
  dsimp only [proofIrrelPure] at h
  simp only [proofIrrel, Bind.bind, Except.bind] at h
  simp only [inferTypeIO_def, whnf_def] at h
  cases hta : inferTypeIO mode eager env d a with
  | error err => rw [hta] at h; exact nomatch h
  | ok ta =>
  rw [hta] at h
  dsimp only at h
  cases hsta : inferTypeIO mode eager env d ta with
  | error err => rw [hsta] at h; exact nomatch h
  | ok sta =>
  rw [hsta] at h
  dsimp only at h
  cases hwta : whnf mode eager env d sta with
  | error err => rw [hwta] at h; exact nomatch h
  | ok wta =>
  rw [hwta] at h
  match wta, h with
  | .sort uT, h => ?_
  | .bvar i2, h => exact nomatch h
  | .fvar i2 t2, h => exact nomatch h
  | .const n2 us2, h => exact nomatch h
  | .app f2 a2, h => exact nomatch h
  | .lam t2 b2, h => exact nomatch h
  | .forallE t2 b2, h => exact nomatch h
  | .letE t2 v2 b2, h => exact nomatch h
  | .lit l2, h => exact nomatch h
  | .proj s2 i2 e3, h => exact nomatch h
  dsimp only at h
  cases heq1 : Level.isEquiv uT .zero with
  | none => rw [heq1] at h; simp [liftFueled] at h
  | some okA =>
  rw [heq1] at h
  try dsimp only [liftFueled] at h
  try simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  try dsimp only at h
  cases htb : inferTypeIO mode eager env d b with
  | error err => rw [htb] at h; exact nomatch h
  | ok tb =>
  rw [htb] at h
  dsimp only at h
  cases hstb : inferTypeIO mode eager env d tb with
  | error err => rw [hstb] at h; exact nomatch h
  | ok stb =>
  rw [hstb] at h
  dsimp only at h
  cases hwtb : whnf mode eager env d stb with
  | error err => rw [hwtb] at h; exact nomatch h
  | ok wtb =>
  rw [hwtb] at h
  match wtb, h with
  | .sort vT, h => ?_
  | .bvar i2, h => exact nomatch h
  | .fvar i2 t2, h => exact nomatch h
  | .const n2 us2, h => exact nomatch h
  | .app f2 a2, h => exact nomatch h
  | .lam t2 b2, h => exact nomatch h
  | .forallE t2 b2, h => exact nomatch h
  | .letE t2 v2 b2, h => exact nomatch h
  | .lit l2, h => exact nomatch h
  | .proj s2 i2 e3, h => exact nomatch h
  dsimp only at h
  cases heq2 : Level.isEquiv vT .zero with
  | none => rw [heq2] at h; simp [liftFueled] at h
  | some okB =>
  rw [heq2] at h
  try dsimp only [liftFueled] at h
  try simp only [pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨rfl, rfl⟩ : okA = true ∧ okB = true := by
    have := h
    cases okA <;> cases okB <;> simp_all
  exact ⟨ta, sta, uT, tb, stb, vT, rfl, hsta, hwta, heq1, rfl, hstb, hwtb, heq2⟩

/-- `andRescueSlots`, unpacked: both of `And`'s slots are stored tower
entries naming the rule's constructor at the major's parameter count,
two fields. -/
theorem andRescueSlots_inv {env : Env} {ctor : Name} {nP : Nat}
    (h : andRescueSlots env ctor nP = true) :
    ∀ j, j < 2 → ∃ e : ProjEntry, env.findProj? andName j = some e ∧
      e.ctor = ctor ∧ e.numParams = nP ∧ e.numFields = 2 := by
  intro j hj
  have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  revert this
  cases env.findProj? andName j with
  | none => intro h; exact nomatch h
  | some e =>
    intro hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    exact ⟨e, rfl, hb.1.1, hb.1.2, hb.2⟩

set_option maxHeartbeats 3200000 in
/-- Inversion of a successful structural eta certification. -/
theorem structEtaCertWith_inv {env : Env} {d : Nat} {a b wtb : Expr}
    (h : structEtaCertWithPure mode eager env d a b wtb = .ok true) :
    ∃ (c : Name) (us : List Level) (cvc : ConstantVal) (cnP cnF : Nat) (cT : Name)
      (T : Name) (us' : List Level)
      (cvT : ConstantVal) (caps : IndCaps) (tbl : ProjTable),
      a.getAppFn = .const c us ∧
      env.find? c = some (.ctorInfo cvc cnP cnF cT) ∧
      a.getAppArgs.length = cnP + cnF ∧
      wtb.getAppFn = .const T us' ∧
      env.find? T = some (.indInfo cvT caps) ∧
      env.findTable? T = some tbl ∧
      caps.eta = true ∧ tbl.ctor = c ∧
      wtb.getAppArgs.length = tbl.numParams ∧
      us'.length = cvT.levelParams.length ∧
      cvc.levelParams = cvT.levelParams ∧
      Level.isEquivList us us' = some true ∧
      defEqListPure mode eager env d (a.getAppArgs.take tbl.numParams)
        wtb.getAppArgs = .ok true ∧
      defEqListPure mode eager env d (a.getAppArgs.drop tbl.numParams)
        (etaProjs T b tbl.numFields) = .ok true := by
  dsimp only [structEtaCertWithPure] at h
  rw [structEtaCertWith] at h
  simp only [defEqList_fold] at h
  revert h
  match hfn : a.getAppFn with
  | .bvar _ => intro h; exact nomatch h
  | .fvar _ _ => intro h; exact nomatch h
  | .sort _ => intro h; exact nomatch h
  | .app _ _ => intro h; exact nomatch h
  | .lam _ _ => intro h; exact nomatch h
  | .forallE _ _ => intro h; exact nomatch h
  | .letE _ _ _ => intro h; exact nomatch h
  | .lit _ => intro h; exact nomatch h
  | .proj _ _ _ => intro h; exact nomatch h
  | .const c us => ?_
  intro h
  dsimp only at h
  revert h
  match hfc : env.find? c with
  | none => intro h; exact nomatch h
  | some (.axiomInfo _) => intro h; exact nomatch h
  | some (.defnInfo _ _ _) => intro h; exact nomatch h
  | some (.thmInfo _) => intro h; exact nomatch h
  | some (.indInfo _ _) => intro h; exact nomatch h
  | some (.recInfo _ _ _ _ _) => intro h; exact nomatch h
  | some (.ctorInfo cvc cnP cnF cT) => ?_
  intro h
  dsimp only at h
  by_cases hal : a.getAppArgs.length = cnP + cnF
  case neg => rw [ite_eq_right hal] at h; exact nomatch h
  rw [ite_eq_left hal] at h
  revert h
  match hwfn : wtb.getAppFn with
  | .bvar _ => intro h; exact nomatch h
  | .fvar _ _ => intro h; exact nomatch h
  | .sort _ => intro h; exact nomatch h
  | .app _ _ => intro h; exact nomatch h
  | .lam _ _ => intro h; exact nomatch h
  | .forallE _ _ => intro h; exact nomatch h
  | .letE _ _ _ => intro h; exact nomatch h
  | .lit _ => intro h; exact nomatch h
  | .proj _ _ _ => intro h; exact nomatch h
  | .const T us' => ?_
  intro h
  dsimp only at h
  revert h
  match hfT : env.find? T with
  | none => intro h; exact nomatch h
  | some (.axiomInfo _) => intro h; exact nomatch h
  | some (.defnInfo _ _ _) => intro h; exact nomatch h
  | some (.thmInfo _) => intro h; exact nomatch h
  | some (.ctorInfo _ _ _ _) => intro h; exact nomatch h
  | some (.recInfo _ _ _ _ _) => intro h; exact nomatch h
  | some (.indInfo cvT caps) => ?_
  intro h
  dsimp only at h
  revert h
  cases htbl : env.findTable? T with
  | none => intro h; exact nomatch h
  | some tbl => ?_
  intro h
  dsimp only at h
  by_cases hcond : caps.eta = true ∧ tbl.ctor = c ∧
      wtb.getAppArgs.length = tbl.numParams ∧
      us'.length = cvT.levelParams.length ∧
      cvc.levelParams = cvT.levelParams
  case neg => rw [ite_eq_right hcond] at h; exact nomatch h
  rw [ite_eq_left hcond] at h
  obtain ⟨he1, he2, he6, he7, he8⟩ := hcond
  try simp only [Bind.bind, Except.bind] at h
  cases hlev : Level.isEquivList us us' with
  | none => rw [hlev] at h; simp [liftFueled] at h
  | some okL => ?_
  rw [hlev] at h
  try dsimp only [liftFueled] at h
  try simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  cases okL with
  | false => simp at h
  | true => ?_
  simp only [↓reduceIte] at h
  cases hd1 : defEqListPure mode eager env d (a.getAppArgs.take tbl.numParams)
      wtb.getAppArgs with
  | error e => rw [hd1] at h; exact nomatch h
  | ok r₃ => ?_
  rw [hd1] at h
  try dsimp only at h
  cases r₃ with
  | false => simp [pure, Except.pure] at h
  | true => ?_
  simp only [↓reduceIte] at h
  exact ⟨c, us, cvc, cnP, cnF, cT, T, us', cvT, caps, tbl,
    rfl, hfc, hal, rfl, hfT, htbl, he1, he2, he6, he7, he8, hlev, hd1, h⟩

/-- Inversion of the fully-applied structure-eta certificate through its
type reduction: the stuck side's type is inferred and reduced, and the
`With` form of the certificate ran on the result. -/
theorem structEtaFull_inv {env : Env} {d : Nat} {a b : Expr}
    (h : structEtaFullPure mode eager env d a b = .ok true) :
    ∃ tb wtb, inferTypeIO mode eager env d b = .ok tb ∧
      whnf mode eager env d tb = .ok wtb ∧
      structEtaCertWithPure mode eager env d a b wtb = .ok true := by
  dsimp only [structEtaFullPure] at h
  rw [structEtaFull] at h
  split at h
  case isFalse => exact nomatch h
  simp only [Bind.bind, Except.bind] at h
  simp only [inferTypeIO_def, whnf_def, structEtaCertWith_fold] at h
  cases htb : inferTypeIO mode eager env d b with
  | error e => rw [htb] at h; exact nomatch h
  | ok tb =>
  rw [htb] at h
  dsimp only at h
  cases hwtb : whnf mode eager env d tb with
  | error e => rw [hwtb] at h; exact nomatch h
  | ok wtb =>
  rw [hwtb] at h
  dsimp only at h
  exact ⟨tb, wtb, rfl, hwtb, h⟩

/-- Inversion of the η-expansion at `k + 1`: a `∀` whose opened body
carries the expansion one level down. -/
theorem structEtaExpand_succ_inv {env : Env} {k d : Nat} {a b t : Expr}
    (h : structEtaExpandPure mode eager env (k + 1) d a b t = .ok true) :
    ∃ dom body, t = .forallE dom body ∧
      structEtaExpandPure mode eager env k (d + 1) (.app a (.fvar d dom))
        (.app b (.fvar d dom)) (body.instantiate1 (.fvar d dom)) = .ok true := by
  dsimp only [structEtaExpandPure] at h
  cases t with
  | forallE dom body => exact ⟨dom, body, rfl, by rw [structEtaExpand] at h; exact h⟩
  | _ => simp [structEtaExpand, pure, Except.pure] at h

/-- A partially applied constructor is neutral: its head is a constant. -/
theorem ioNeutral_of_etaCtorPartial {env : Env} {a : Expr} {k : Nat}
    (h : etaCtorPartial env a = some k) : a.ioNeutral = true := by
  unfold etaCtorPartial at h
  unfold Expr.ioNeutral
  revert h
  cases a.getAppFn <;> intro h <;> first | rfl | exact nomatch h

/-- Inversion of the structure-eta certificate: the fully applied
certificate, or the partial arm — a neutral other side, the two
io-inferred types compared, and the η-expansion along the constructor
side's type. -/
theorem structEtaCert_inv {env : Env} {d : Nat} {a b : Expr}
    (h : structEtaCertPure mode eager env d a b = .ok true) :
    structEtaFullPure mode eager env d a b = .ok true ∨
      ∃ k ta tb, a.ioNeutral = true ∧ b.ioNeutral = true ∧
        inferTypeIO mode eager env d a = .ok ta ∧
        inferTypeIO mode eager env d b = .ok tb ∧
        isDefEqCore mode eager env d tb ta = .ok true ∧
        structEtaExpandPure mode eager env k d a b ta = .ok true := by
  dsimp only [structEtaCertPure] at h
  rw [structEtaCert] at h
  split at h
  case isTrue => exact Or.inl h
  revert h
  cases hp : etaCtorPartial env a with
  | none => intro h; exact nomatch h
  | some k =>
  intro h
  dsimp only at h
  have hna := ioNeutral_of_etaCtorPartial hp
  cases hn : b.ioNeutral with
  | false => simp [hn, pure, Except.pure] at h
  | true =>
  simp only [hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  simp only [Bind.bind, Except.bind] at h
  simp only [inferTypeIO_def, defeq_def, structEtaExpand_fold] at h
  cases hta : inferTypeIO mode eager env d a with
  | error e => rw [hta] at h; exact nomatch h
  | ok ta =>
  rw [hta] at h
  dsimp only at h
  cases htb : inferTypeIO mode eager env d b with
  | error e => rw [htb] at h; exact nomatch h
  | ok tb =>
  rw [htb] at h
  dsimp only at h
  cases hde : isDefEqCore mode eager env d tb ta with
  | error e => rw [hde] at h; exact nomatch h
  | ok v =>
  rw [hde] at h
  cases v with
  | false => simp [pure, Except.pure] at h
  | true => exact Or.inr ⟨k, ta, tb, hna, rfl, rfl, rfl, hde, h⟩

/-- Inversion of the proposition test (official's `is_prop`). -/
theorem isPropType_inv {env : Env} {d : Nat} {T : Expr}
    (h : isPropTypePure mode eager env d T = .ok true) :
    ∃ tt u, inferTypeIO mode eager env d T = .ok tt ∧
      whnf mode eager env d tt = .ok (.sort u) ∧
      Level.isEquiv u .zero = some true := by
  dsimp only [isPropTypePure] at h
  simp only [isPropType, Bind.bind, Except.bind, inferTypeIO_def, whnf_def] at h
  cases htt : inferTypeIO mode eager env d T with
  | error e => rw [htt] at h; exact nomatch h
  | ok tt =>
  rw [htt] at h
  dsimp only at h
  cases hw : whnf mode eager env d tt with
  | error e => rw [hw] at h; exact nomatch h
  | ok w =>
  rw [hw] at h
  cases w with
  | sort u =>
    refine ⟨tt, u, rfl, hw, ?_⟩
    dsimp only at h
    cases hu : Level.isEquiv u .zero with
    | none => rw [hu] at h; exact nomatch h
    | some v =>
      rw [hu] at h
      simp only [liftFueled, pure, Except.pure, Except.ok.injEq] at h
      rw [h]
  | _ => exact nomatch h

/-- Inversion of the field loop of the unit-like test, one field. -/
theorem unitLikeFields_succ_inv {env : Env} {n d : Nat} {t : Expr}
    {ul : Nat → Expr → CheckM Bool}
    (h : unitLikeFields (pureFns mode eager env) ul (n + 1) d t = .ok true) :
    ∃ dom body, t = .forallE dom body ∧
      (isPropTypePure mode eager env d dom = .ok true ∨ ul d dom = .ok true) ∧
      unitLikeFields (pureFns mode eager env) ul n (d + 1)
        (body.instantiate1 (.fvar d dom)) = .ok true := by
  cases t with
  | forallE dom body =>
    refine ⟨dom, body, rfl, ?_⟩
    rw [unitLikeFields] at h
    simp only [Bind.bind, Except.bind, isPropType_fold] at h
    cases hp : isPropTypePure mode eager env d dom with
    | error e => rw [hp] at h; exact nomatch h
    | ok p =>
    rw [hp] at h
    cases p with
    | true =>
      simp only [↓reduceIte] at h
      exact ⟨Or.inl rfl, h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hu : ul d dom with
      | error e => rw [hu] at h; exact nomatch h
      | ok v =>
      rw [hu] at h
      cases v with
      | false => simp [pure, Except.pure] at h
      | true => exact ⟨Or.inr rfl, h⟩
  | _ => simp [unitLikeFields, pure, Except.pure] at h

/-- Inversion of the structure arm of the unit-like test: an η family
whose field telescope passes the field loop. -/
theorem unitLikeStruct_inv {env : Env} {d : Nat} {w : Expr}
    {ul : Nat → Expr → CheckM Bool}
    (h : unitLikeStruct (pureFns mode eager env) ul env d w = .ok true) :
    ∃ tele n, unitLikeShape env w = some (tele, n) ∧
      unitLikeFields (pureFns mode eager env) ul n d tele = .ok true := by
  unfold unitLikeStruct at h
  revert h
  split
  · rename_i tele n hsh; intro h; exact ⟨tele, n, hsh, h⟩
  · intro h; exact nomatch h

/-- Inversion of a successful unit-like test at `f + 1`: the reduct is
a `∀` whose opened codomain is unit-like one level down, or no `∀` and
passes the structure arm. -/
theorem unitLikeLoop_succ_inv {env : Env} {f d : Nat} {T : Expr}
    (h : unitLikeLoopPure mode eager env (f + 1) d T = .ok true) :
    ∃ w, whnf mode eager env d T = .ok w ∧
      ((∃ dom body, w = .forallE dom body ∧
          unitLikeLoopPure mode eager env f (d + 1)
            (body.instantiate1 (.fvar d dom)) = .ok true) ∨
        unitLikeStruct (pureFns mode eager env)
          (unitLikeLoopPure mode eager env f) env d w = .ok true) := by
  dsimp only [unitLikeLoopPure] at h
  rw [unitLikeLoop] at h
  simp only [Bind.bind, Except.bind, whnf_def] at h
  cases hw : whnf mode eager env d T with
  | error e => rw [hw] at h; exact nomatch h
  | ok w =>
  rw [hw] at h
  dsimp only at h
  refine ⟨w, rfl, ?_⟩
  cases w with
  | forallE dom body => exact Or.inl ⟨dom, body, rfl, h⟩
  | _ => exact Or.inr h

/-- Inversion of a successful unit-likeness certification. -/
theorem structUnitCert_inv {env : Env} {d : Nat} {a b : Expr}
    (h : structUnitCertPure mode eager env d a b = .ok true) :
    ∃ (ta wta tb wtb : Expr),
      inferTypeIO mode eager env d a = .ok ta ∧
      whnf mode eager env d ta = .ok wta ∧
      (wta.isForallE = true → a.ioNeutral = true) ∧
      unitLikeLoopPure mode eager env unitLikeFuel d wta = .ok true ∧
      inferTypeIO mode eager env d b = .ok tb ∧
      whnf mode eager env d tb = .ok wtb ∧
      (wtb.isForallE = true → b.ioNeutral = true) ∧
      isDefEqCore mode eager env d wta wtb = .ok true := by
  dsimp only [structUnitCertPure] at h
  rw [structUnitCert] at h
  simp only [Bind.bind, Except.bind] at h
  simp only [inferTypeIO_def, whnf_def, defeq_def, unitLikeLoop_fold] at h
  cases hta : inferTypeIO mode eager env d a with
  | error e => rw [hta] at h; exact nomatch h
  | ok ta => ?_
  rw [hta] at h
  try dsimp only at h
  cases hwta : whnf mode eager env d ta with
  | error e => rw [hwta] at h; exact nomatch h
  | ok wta => ?_
  rw [hwta] at h
  try dsimp only at h
  have hA : wta.isForallE = true → a.ioNeutral = true := by
    intro hF
    cases hn : a.ioNeutral with
    | true => rfl
    | false => simp [hF, hn, pure, Except.pure] at h
  have hA' : (wta.isForallE && !a.ioNeutral) = false := by
    cases hF : wta.isForallE with
    | false => rfl
    | true => simp [hA hF]
  simp only [hA', Bool.false_eq_true, ↓reduceIte] at h
  cases hu : unitLikeLoopPure mode eager env unitLikeFuel d wta with
  | error e => rw [hu] at h; exact nomatch h
  | ok u => ?_
  rw [hu] at h
  cases u with
  | false => simp [pure, Except.pure] at h
  | true => ?_
  simp only [↓reduceIte] at h
  cases htb : inferTypeIO mode eager env d b with
  | error e => rw [htb] at h; exact nomatch h
  | ok tb => ?_
  rw [htb] at h
  try dsimp only at h
  cases hwtb : whnf mode eager env d tb with
  | error e => rw [hwtb] at h; exact nomatch h
  | ok wtb => ?_
  rw [hwtb] at h
  try dsimp only at h
  have hB : wtb.isForallE = true → b.ioNeutral = true := by
    intro hF
    cases hn : b.ioNeutral with
    | true => rfl
    | false => simp [hF, hn, pure, Except.pure] at h
  have hB' : (wtb.isForallE && !b.ioNeutral) = false := by
    cases hF : wtb.isForallE with
    | false => rfl
    | true => simp [hB hF]
  simp only [hB', Bool.false_eq_true, ↓reduceIte] at h
  exact ⟨ta, wta, tb, wtb, rfl, hwta, hA, hu, rfl, hwtb, hB, h⟩

/-- Inversion of a successful eta certification. -/
theorem etaCert_inv {env : Env} {d : Nat} {ty₁ body₁ b : Expr}
    (h : etaCertPure mode eager env d ty₁ body₁ b = .ok true) :
    b.ioNeutral = true ∧ ∃ tb ty₂ fb,
      inferTypeIO mode eager env d b = .ok tb ∧
      whnf mode eager env d tb = .ok (.forallE ty₂ fb) ∧
      isDefEqCore mode eager env d ty₂ ty₁ = .ok true ∧
      isDefEqCore mode eager env (d + 1) (body₁.instantiate1 (.fvar d ty₁))
        (.app b (.fvar d ty₁)) = .ok true ∧
      (mode.verifiedChecks = true → ∃ t₁,
        inferTypeCore mode eager env (d + 1) (body₁.instantiate1 (.fvar d ty₁)) = .ok t₁ ∧
        isDefEqCore mode eager env (d + 1) t₁ (fb.instantiate1 (.fvar d ty₁)) = .ok true) := by
  dsimp only [etaCertPure] at h
  simp only [etaCert, Bind.bind, Except.bind] at h
  simp only [inferTypeIO_def, whnf_def, defeq_def, infer_def] at h
  cases hneu : b.ioNeutral with
  | false => simp [hneu, pure, Except.pure] at h
  | true =>
  simp only [hneu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  refine ⟨rfl, ?_⟩
  cases htb : inferTypeIO mode eager env d b with
  | error err => rw [htb] at h; exact nomatch h
  | ok tb =>
  rw [htb] at h
  dsimp only at h
  cases hwtb : whnf mode eager env d tb with
  | error err => rw [hwtb] at h; exact nomatch h
  | ok wtb =>
  rw [hwtb] at h
  match wtb, h with
  | .forallE ty₂ fb, h => ?_
  | .bvar i2, h => exact nomatch h
  | .fvar i2 t2, h => exact nomatch h
  | .sort u2, h => exact nomatch h
  | .const n2 us2, h => exact nomatch h
  | .app f2 a2, h => exact nomatch h
  | .lam t2 b2, h => exact nomatch h
  | .letE t2 v2 b2, h => exact nomatch h
  | .lit l2, h => exact nomatch h
  | .proj s2 i2 e3, h => exact nomatch h
  dsimp only at h
  cases hd1 : isDefEqCore mode eager env d ty₂ ty₁ with
  | error err => rw [hd1] at h; exact nomatch h
  | ok r₁ =>
  rw [hd1] at h
  dsimp only at h
  cases r₁ with
  | false => simp [pure, Except.pure] at h
  | true =>
  simp only [↓reduceIte] at h
  cases hd2 : isDefEqCore mode eager env (d + 1)
      (body₁.instantiate1 (.fvar d ty₁)) (.app b (.fvar d ty₁)) with
  | error err => rw [hd2] at h; exact nomatch h
  | ok r₂ =>
  rw [hd2] at h
  dsimp only at h
  cases r₂ with
  | false => simp [pure, Except.pure] at h
  | true =>
  simp only [↓reduceIte] at h
  refine ⟨tb, ty₂, fb, rfl, hwtb, hd1, rfl, ?_⟩
  intro hv
  rw [hv] at h
  simp only [↓reduceIte] at h
  cases ht : inferTypeCore mode eager env (d + 1) (body₁.instantiate1 (.fvar d ty₁)) with
  | error err => simp [ht] at h
  | ok t₁ =>
  cases hd3 : isDefEqCore mode eager env (d + 1) t₁ (fb.instantiate1 (.fvar d ty₁)) with
  | error err => simp [ht, hd3] at h
  | ok r₃ =>
  cases r₃ with
  | false => simp [ht, hd3, pure, Except.pure] at h
  | true => exact ⟨t₁, rfl, hd3⟩

/-- Inversion for the projection rule of `inferTypeCore`: the subject's
type whnfs to a type application whose head has a native
projection-table entry, and the result is the entry type's residual
along the arguments and the subject. -/
theorem inferBody_proj_inv {r : CoreFns CheckM} {env : Env} {d : Nat} {sn : Name} {i : Nat}
    {e t : Expr}
    (h : inferBody r env d (.proj sn i e) = .ok t) :
    ∃ tpe te T us entry,
      r.infer d e = .ok tpe ∧
      r.whnf d tpe = .ok te ∧
      te.getAppFn = .const T us ∧
      env.findProj? T i = some entry ∧
      te.getAppArgs.length = entry.numParams ∧
      us.length = entry.levelParams.length ∧
      -- the official `infer_proj` restriction, at this use
      checkProjGuard r.inferIO r.whnf
        env entry us = .ok () ∧
      -- task #175 S1: the returned type is the entry's body at the
      -- spine and the subject (`ProjEntry.typeAt`)
      (t = entry.typeAt us te.getAppArgs e ∧
       -- task #175 wiring W5: the node's struct name is the head's
       T = sn) := by
  simp only [inferBody, pure, Except.pure, Bind.bind, Except.bind] at h
  cases hte : r.infer d e with
  | error err => rw [hte] at h; exact nomatch h
  | ok tpe =>
  rw [hte] at h
  dsimp only at h
  cases hw : r.whnf d tpe with
  | error err => rw [hw] at h; exact nomatch h
  | ok te =>
  rw [hw] at h
  dsimp only at h
  revert h
  cases hfn : te.getAppFn with
  | const T us => ?_
  | bvar i2 => intro h; exact nomatch h
  | sort u => intro h; exact nomatch h
  | fvar i2 t2 => intro h; exact nomatch h
  | app f2 a2 => intro h; exact nomatch h
  | lam t2 b2 => intro h; exact nomatch h
  | forallE t2 b2 => intro h; exact nomatch h
  | letE t2 v2 b2 => intro h; exact nomatch h
  | lit l2 => intro h; exact nomatch h
  | proj s2 i2 e2 => intro h; exact nomatch h
  intro h
  dsimp only at h
  revert h
  cases hfp : env.findProj? T i with
  | none => intro h; exact nomatch h
  | some entry => ?_
  intro h
  dsimp only at h
  split at h
  case isFalse => exact nomatch h
  case isTrue hcond =>
    obtain ⟨hsn, hlen, hus⟩ := hcond
    -- the guard at this use, then the residual walk's result
    cases hg : checkProjGuard r.inferIO
        r.whnf env entry us with
    | error err => rw [hg] at h; exact nomatch h
    | ok _ =>
      rw [hg] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨tpe, te, T, us, entry, rfl, hw, hfn, hfp, hlen, hus,
        hg, h.symm, hsn⟩

/-- `inferBody_proj_inv` at the knot. -/
theorem inferTypeCore_proj_inv {env : Env} {d : Nat} {sn : Name} {i : Nat}
    {e t : Expr}
    (h : inferTypeCore mode eager env d (.proj sn i e) = .ok t) :
    ∃ tpe te T us entry,
      inferTypeCore mode eager env d e = .ok tpe ∧
      whnf mode eager env d tpe = .ok te ∧
      te.getAppFn = .const T us ∧
      env.findProj? T i = some entry ∧
      te.getAppArgs.length = entry.numParams ∧
      us.length = entry.levelParams.length ∧
      -- the official `infer_proj` restriction, at this use
      checkProjGuard (pureFns mode eager env).inferIO (pureFns mode eager env).whnf
        env entry us = .ok () ∧
      -- task #175 S1: the returned type is the entry's body at the
      -- spine and the subject (`ProjEntry.typeAt`)
      (t = entry.typeAt us te.getAppArgs e ∧
       -- task #175 wiring W5: the node's struct name is the head's
       T = sn) :=
  inferBody_proj_inv (by rwa [inferTypeCore_unfold] at h)

/-! ## The tower-entry helpers (task #175 wiring W2c)

Shared by the inversion's consumers: the stored entry type is a stored
constant's closed type, and `instPisAt` preserves scoping.
(`instPisAt_WScoped` moved here from `BridgeWfImp` so the leaf modules
can reach it.) -/

/-- A stored projection entry's body is well-formed (`EnvWF`'s table
clause at the view, task #175 S1): fvar-free, level-defined,
resolving, scoped at the parameters and the subject. -/
theorem projEntry_body_wf {env : Env} (henv : EnvWF env) {T : Name}
    {i : Nat} {entry : ProjEntry} (hf : env.findProj? T i = some entry) :
    entry.body.hasFvar = false ∧
    entry.body.allLevelParamsDefined entry.levelParams = true ∧
    entry.body.constsResolve env = true ∧
    entry.body.looseBVarsBounded (entry.numParams + 1) = true := by
  obtain ⟨tbl, hf', hi, rfl⟩ := Env.findProj?_some hf
  obtain ⟨-, hsize, hb⟩ := henv.table hf'
  have hlt : i < tbl.bodies.size := by rw [hsize]; exact hi
  have := hb i (tbl.bodies[i]'hlt) (Array.getElem?_eq_getElem hlt)
  simp only [ProjTable.entry_body, ProjTable.entry_levelParams, ProjTable.entry_numParams]
  rw [Array.getD, dite_eq_left hlt]
  exact this

/-- The level-instantiated body has no fvars. -/
theorem projEntry_body_hasFvar {env : Env} (henv : EnvWF env) {T : Name}
    {i : Nat} {entry : ProjEntry} (hf : env.findProj? T i = some entry)
    (us : List Level) :
    (entry.body.instantiateLevelParams entry.levelParams us).hasFvar = false := by
  rw [Expr.hasFvar_instantiateLevelParams]
  exact (projEntry_body_wf henv hf).1

/-- The level-instantiated body is scoped at the parameters and the
subject. -/
theorem projEntry_body_looseBVars {env : Env} (henv : EnvWF env) {T : Name}
    {i : Nat} {entry : ProjEntry} (hf : env.findProj? T i = some entry)
    (us : List Level) :
    (entry.body.instantiateLevelParams entry.levelParams us).looseBVarsBounded
      (entry.numParams + 1) = true := by
  rw [Expr.looseBVarsBounded_instantiateLevelParams]
  exact (projEntry_body_wf henv hf).2.2.2

/-- **The projection's type is the instantiation spine of the body**
(task #175 S1): `ProjEntry.typeAt`'s single `instantiateList` is the
telescope instantiation `instSpine` along the arguments and the
subject, outermost first. -/
theorem ProjEntry.typeAt_eq_instSpine (entry : ProjEntry) (us : List Level)
    {targs : List Expr} (hlen : targs.length = entry.numParams) (pe : Expr) :
    entry.typeAt us targs pe
      = Expr.instSpine (targs ++ [pe]) entry.numParams
          (entry.body.instantiateLevelParams entry.levelParams us) := by
  unfold ProjEntry.typeAt
  rw [Expr.instSpine_eq_instantiateList _ _ _ (by simp [hlen]), List.reverse_append,
    List.reverse_singleton, List.singleton_append]

/-- The projection's type commutes with the shift: the body is
fvar-free, so the shift passes to the spine and the subject. -/
theorem ProjEntry.typeAt_shiftFrom {env : Env} (henv : EnvWF env) {T : Name}
    {i : Nat} {entry : ProjEntry} (hf : env.findProj? T i = some entry)
    (us : List Level) {p : Nat} {targs : List Expr}
    (hlen : targs.length = entry.numParams) (pe : Expr) :
    Expr.shiftFrom p (entry.typeAt us targs pe)
      = entry.typeAt us (targs.map (Expr.shiftFrom p)) (Expr.shiftFrom p pe) := by
  rw [ProjEntry.typeAt_eq_instSpine entry us hlen pe,
    ProjEntry.typeAt_eq_instSpine entry us (by simp [hlen]) _,
    shiftFrom_instSpine, List.map_append,
    shiftFrom_eq_self_of_not_hasFvar (projEntry_body_hasFvar henv hf us)]
  rfl

/-- The projection's type is scoped wherever its arguments are. -/
theorem projEntry_typeAt_WScoped {env : Env} (henv : EnvWF env) {T : Name}
    {i : Nat} {entry : ProjEntry} (hf : env.findProj? T i = some entry)
    (us : List Level) {d : Nat} {targs : List Expr}
    (hlen : targs.length = entry.numParams) {pe : Expr}
    (hargs : ∀ a ∈ targs, WScoped d a) (hpe : WScoped d pe) :
    WScoped d (entry.typeAt us targs pe) := by
  rw [ProjEntry.typeAt_eq_instSpine entry us hlen pe]
  refine instSpine_WScoped _ (WScoped.of_not_hasFvar (projEntry_body_hasFvar henv hf us)) ?_
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact hargs a ha
  · rw [List.mem_singleton] at ha; subst ha; exact hpe

/-- The projection's type is bvar-closed at bvar-closed arguments. -/
theorem projEntry_typeAt_looseBVars {env : Env} (henv : EnvWF env) {T : Name}
    {i : Nat} {entry : ProjEntry} (hf : env.findProj? T i = some entry)
    (us : List Level) {targs : List Expr}
    (hlen : targs.length = entry.numParams) {pe : Expr}
    (hargs : ∀ a ∈ targs, a.looseBVarsBounded 0 = true)
    (hpe : pe.looseBVarsBounded 0 = true) :
    (entry.typeAt us targs pe).looseBVarsBounded 0 = true := by
  rw [ProjEntry.typeAt_eq_instSpine entry us hlen pe]
  have hl : (targs ++ [pe]).length = entry.numParams + 1 := by simp [hlen]
  have := instSpine_closed (args := targs ++ [pe])
    (e := entry.body.instantiateLevelParams entry.levelParams us)
    (fun a ha => by
      rcases List.mem_append.mp ha with ha | ha
      · exact hargs a ha
      · rw [List.mem_singleton] at ha; subst ha; exact hpe)
    (by rw [hl]; exact projEntry_body_looseBVars henv hf us)
  rw [hl, Nat.add_sub_cancel] at this
  exact this

/-- Instantiating a `∀`-telescope at scoped arguments produces scoped
domains and a scoped residual. -/
theorem instPisAt_WScoped {d : Nat} :
    ∀ (args : List Expr) (ty : Expr) {doms : List Expr} {res : Expr},
      Expr.instPisAt args ty = some (doms, res) → WScoped d ty →
      (∀ a ∈ args, WScoped d a) →
      (∀ x ∈ doms, WScoped d x) ∧ WScoped d res
  | [], ty, doms, res, h, hty, _ => by
    simp only [Expr.instPisAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(fun x hx => nomatch hx), hty⟩
  | a :: as, ty, doms, res, h, hty, hargs => by
    cases ty with
    | forallE dom body =>
      simp only [Expr.instPisAt] at h
      revert h
      cases hrec : Expr.instPisAt as (body.instantiate1 a) with
      | none => intro h; exact nomatch h
      | some p =>
        obtain ⟨ds, rest⟩ := p
        intro h
        simp only [Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [WScoped] at hty
        obtain ⟨hdom, hbody⟩ := hty
        have hinst : WScoped d (body.instantiate1 a) :=
          WScoped.instantiate1_gen (hargs a List.mem_cons_self) 0 hbody
        obtain ⟨hds, hres⟩ := instPisAt_WScoped as _ hrec hinst
          (fun x hx => hargs x (List.mem_cons_of_mem _ hx))
        exact ⟨fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hdom
          · exact hds x hx, hres⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _
    | letE _ _ _ | lit _ | proj _ _ _ => exact nomatch h

/-! ## Well-scopedness preservation through reduction -/

/-- The constructor form of a literal is closed. -/
theorem natLitToConstructor_WScoped (n : Nat) {d : Nat} :
    WScoped d (natLitToConstructor n) := by
  cases n <;> simp [natLitToConstructor, WScoped]

/-- Inversion of the literal-major conversion: either the one-layer
`Nat` conversion applied, or the major was a supported string literal
and the result is the reduced constructor form. -/
theorem litMajorToCtorFueled_inv {r : CoreFns CheckM} {env : Env} {d : Nat} {e e₁ : Expr}
    (h : litMajorToCtor r env d e = .ok e₁) :
    e₁ = litToCtorIfNat env e ∨
    ∃ s, e = .lit (.strVal s) ∧ strLitStored env = true ∧
      r.whnf d (strLitToConstructor s) = .ok e₁ := by
  match e with
  | .lit (.strVal s) =>
    dsimp only [litMajorToCtor] at h
    revert h
    split
    · intro h
      exact Or.inr ⟨s, rfl, by assumption, h⟩
    · intro h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact Or.inl rfl
  | .lit (.natVal n) =>
    simp only [litMajorToCtorPure, litMajorToCtor, pure, Except.pure,
      Except.ok.injEq] at h
    exact Or.inl h.symm
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _
  | .lam _ _ | .forallE _ _ | .letE _ _ _ | .proj _ _ _ =>
    simp only [litMajorToCtorPure, litMajorToCtor, pure, Except.pure,
      Except.ok.injEq] at h
    exact Or.inl h.symm

/-- Inversion of the projection-scrutinee literal conversion: either the
identity, or the scrutinee was a supported string literal and the
result is the reduced constructor form. -/
theorem projLitToCtorFueled_inv {r : CoreFns CheckM} {env : Env} {d : Nat} {e e₁ : Expr}
    (h : projLitToCtor r env d e = .ok e₁) :
    e₁ = e ∨
    ∃ s, e = .lit (.strVal s) ∧ strLitStored env = true ∧
      r.whnf d (strLitToConstructor s) = .ok e₁ := by
  match e with
  | .lit (.strVal s) =>
    dsimp only [projLitToCtor] at h
    revert h
    split
    · intro h
      exact Or.inr ⟨s, rfl, by assumption, h⟩
    · intro h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact Or.inl rfl
  | .lit (.natVal n) =>
    simp only [projLitToCtorPure, projLitToCtor, pure, Except.pure,
      Except.ok.injEq] at h
    exact Or.inl h.symm
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _
  | .lam _ _ | .forallE _ _ | .letE _ _ _ | .proj _ _ _ =>
    simp only [projLitToCtorPure, projLitToCtor, pure, Except.pure,
      Except.ok.injEq] at h
    exact Or.inl h.symm

/-- A predicate passes through a firing projection rule
(`reduceProjCore`) when it passes to an application's arguments,
through `whnf` and to a string literal's constructor form. -/
theorem reduceProjCore_pres {r : CoreFns CheckM} {env : Env} {d : Nat} {sn : Name} {i : Nat}
    {c m : Expr} (P : Expr → Prop)
    (hargs : ∀ {x : Expr}, P x → ∀ y ∈ x.getAppArgs, P y)
    (hW : ∀ {x y : Expr}, r.whnf d x = .ok y → P x → P y)
    (hstr : ∀ s, strLitStored env = true → P (strLitToConstructor s))
    (h : reduceProjCore mode r env d sn i c = .ok (some m)) (hc : P c) :
    P m := by
  obtain ⟨e₃, us, entry, hlit, -, -, hi, hlen, -, rfl, -⟩ := reduceProjCore_inv h
  have h3 : P e₃ := by
    rcases projLitToCtorFueled_inv hlit with rfl | ⟨s, -, hs, hred⟩
    · exact hc
    · exact hW hred (hstr s hs)
  exact hargs h3 _ (getD_mem (by omega))
/-- The literal-major conversion preserves well-scopedness. -/
theorem litToCtorIfNat_WScoped {env : Env} {d : Nat} {e : Expr}
    (hw : WScoped d e) : WScoped d (litToCtorIfNat env e) := by
  match e with
  | .lit (.natVal n) =>
    rw [litToCtorIfNat]
    split
    · exact natLitToConstructor_WScoped n
    · exact hw
  | .lit (.strVal _) => exact hw
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _
  | .lam _ _ | .forallE _ _ | .letE _ _ _ | .proj _ _ _ =>
    exact hw

/-- The fast-path reducts are closed atoms. -/
theorem natOpResult_shape {c : Name} {a b : Nat} {e₂ : Expr}
    (h : natOpResult c a b = some e₂) :
    (∃ n, e₂ = .lit (.natVal n)) ∨ (∃ bn, e₂ = .const bn []) := by
  unfold natOpResult at h
  by_cases h1 : c = natPredName
  · rw [ite_eq_left h1] at h
    exact Or.inl ⟨_, (Option.some.inj h).symm⟩
  rw [ite_eq_right h1] at h
  by_cases h2 : c = natAddName
  · rw [ite_eq_left h2] at h
    exact Or.inl ⟨_, (Option.some.inj h).symm⟩
  rw [ite_eq_right h2] at h
  by_cases h3 : c = natSubName
  · rw [ite_eq_left h3] at h
    exact Or.inl ⟨_, (Option.some.inj h).symm⟩
  rw [ite_eq_right h3] at h
  by_cases h4 : c = natMulName
  · rw [ite_eq_left h4] at h
    exact Or.inl ⟨_, (Option.some.inj h).symm⟩
  rw [ite_eq_right h4] at h
  by_cases h5 : c = natPowName
  · rw [ite_eq_left h5] at h
    exact Or.inl ⟨_, (Option.some.inj h).symm⟩
  rw [ite_eq_right h5] at h
  by_cases h6 : c = natDivName
  · rw [ite_eq_left h6] at h
    exact Or.inl ⟨_, (Option.some.inj h).symm⟩
  rw [ite_eq_right h6] at h
  by_cases h7 : c = natModName
  · rw [ite_eq_left h7] at h
    exact Or.inl ⟨_, (Option.some.inj h).symm⟩
  rw [ite_eq_right h7] at h
  by_cases h8 : c = natGcdName
  · rw [ite_eq_left h8] at h
    exact Or.inl ⟨_, (Option.some.inj h).symm⟩
  rw [ite_eq_right h8] at h
  by_cases h9 : c = natLandName
  · rw [ite_eq_left h9] at h
    exact Or.inl ⟨_, (Option.some.inj h).symm⟩
  rw [ite_eq_right h9] at h
  by_cases h10 : c = natLorName
  · rw [ite_eq_left h10] at h
    exact Or.inl ⟨_, (Option.some.inj h).symm⟩
  rw [ite_eq_right h10] at h
  by_cases h11 : c = natXorName
  · rw [ite_eq_left h11] at h
    exact Or.inl ⟨_, (Option.some.inj h).symm⟩
  rw [ite_eq_right h11] at h
  by_cases h12 : c = natShiftLeftName
  · rw [ite_eq_left h12] at h
    exact Or.inl ⟨_, (Option.some.inj h).symm⟩
  rw [ite_eq_right h12] at h
  by_cases h13 : c = natShiftRightName
  · rw [ite_eq_left h13] at h
    exact Or.inl ⟨_, (Option.some.inj h).symm⟩
  rw [ite_eq_right h13] at h
  by_cases h15 : c = natBeqName
  · rw [ite_eq_left h15] at h
    exact Or.inr ⟨_, (Option.some.inj h).symm⟩
  rw [ite_eq_right h15] at h
  by_cases h16 : c = natBleName
  · rw [ite_eq_left h16] at h
    exact Or.inr ⟨_, (Option.some.inj h).symm⟩
  rw [ite_eq_right h16] at h
  exact nomatch h

/-- Literal acceleration produces closed atoms: a literal or a
`Bool`-constant head. -/
theorem reduceNat_inv {r : CoreFns CheckM} {env : Env} {d : Nat} {e e₂ : Expr}
    (h : reduceNat r env d e = .ok (some e₂)) :
    (∃ n, e₂ = .lit (.natVal n)) ∨ (∃ bn, e₂ = .const bn []) := by
  revert h
  match e with
  | .app (.const c []) a => ?_
  | .app (.app (.const c []) a) b => ?_
  | .bvar _ | .fvar _ _ | .sort _ | .lam _ _ | .forallE _ _
  | .letE _ _ _ | .lit _ | .proj _ _ _ | .const _ _ =>
    intro h; simp [reduceNat, pure, Except.pure] at h
  | .app (.bvar _) _ | .app (.fvar _ _) _ | .app (.sort _) _
  | .app (.lam _ _) _ | .app (.forallE _ _) _
  | .app (.letE _ _ _) _ | .app (.lit _) _ | .app (.proj _ _ _) _ =>
    intro h; simp [reduceNat, pure, Except.pure] at h
  | .app (.const c (_ :: _)) _ =>
    intro h; simp [reduceNat, pure, Except.pure] at h
  | .app (.app (.bvar _) _) _ | .app (.app (.fvar _ _) _) _
  | .app (.app (.sort _) _) _ | .app (.app (.app _ _) _) _
  | .app (.app (.lam _ _) _) _ | .app (.app (.forallE _ _) _) _
  | .app (.app (.letE _ _ _) _) _ | .app (.app (.lit _) _) _
  | .app (.app (.proj _ _ _) _) _ =>
    intro h; simp [reduceNat, pure, Except.pure] at h
  | .app (.app (.const c (_ :: _)) _) _ =>
    intro h; simp [reduceNat, pure, Except.pure] at h
  · -- unary heads: `succ` folding or the `pred` fast path
    intro h
    simp only [reduceNat, Bind.bind, Except.bind] at h
    revert h
    split
    · intro h
      revert h
      cases hw0 : r.whnf d a with
      | error err => intro h; exact nomatch h
      | ok a0 =>
      intro h
      dsimp only at h
      revert h
      match rawNatLit? a0 with
      | some n =>
        intro h
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
        exact Or.inl ⟨n + 1, h.symm⟩
      | none => intro h; simp [pure, Except.pure] at h
    · intro h; simp [pure, Except.pure] at h
  · -- binary fast paths
    intro h
    simp only [reduceNat, Bind.bind, Except.bind] at h
    revert h
    split
    · -- first argument first; the second only behind a literal (D15)
      intro h
      revert h
      cases hw1 : r.whnf d a with
      | error err => intro h; exact nomatch h
      | ok a' =>
      intro h
      dsimp only at h
      revert h
      match rawNatLit? a' with
      | none => intro h; simp [pure, Except.pure] at h
      | some n₁ =>
        intro h
        revert h
        cases hw2 : r.whnf d b with
        | error err => intro h; exact nomatch h
        | ok b' =>
        intro h
        dsimp only at h
        revert h
        match rawNatLit? b' with
        | some n₂ =>
          intro h
          dsimp only at h
          cases hres : natOpResult c n₁ n₂ with
          | none => rw [hres] at h; simp [pure, Except.pure] at h
          | some r =>
            rw [hres] at h
            simp only [pure, Except.pure, Except.ok.injEq,
              Option.some.injEq] at h
            exact h ▸ natOpResult_shape hres
        | none => intro h; simp [pure, Except.pure] at h
    · intro h; simp [pure, Except.pure] at h

/-- Unfolding a definition at the head preserves well-scopedness (the
stored value is closed by environment well-formedness). -/
theorem unfoldDefinition_WScoped {env : Env} (henv : EnvWF env)
    {d : Nat} {e e₂ : Expr}
    (h : unfoldDefinition env e = some e₂) (hw : WScoped d e) :
    WScoped d e₂ := by
  unfold unfoldDefinition at h
  revert h
  match hfn : e.getAppFn with
  | .const n us => ?_
  | .bvar _ | .fvar _ _ | .sort _ | .app _ _ | .lam _ _
  | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ =>
    intro h; exact nomatch h
  intro h
  dsimp only at h
  revert h
  match hf : env.find? n with
  | none => intro h; exact nomatch h
  | some (.axiomInfo _) => intro h; exact nomatch h
  | some (.thmInfo _) => intro h; exact nomatch h
  | some (.indInfo _ _) => intro h; exact nomatch h
  | some (.ctorInfo _ _ _ _) => intro h; exact nomatch h
  | some (.recInfo _ _ _ _ _) => intro h; exact nomatch h
  | some (.defnInfo cv value hint) => ?_
  intro h
  dsimp only at h
  revert h
  split
  · intro h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨-, -, -, -, hval, -⟩ := henv.consts _ (Env.find?_mem hf)
    obtain ⟨hvc, -, -, -⟩ := hval cv value hint rfl
    refine Expr.WScoped.mkAppN
      (WScoped.of_not_hasFvar (by
        rw [hasFvar_instantiateLevelParams]; exact hvc)) ?_
    intro x hx
    exact hw.getAppArgs x hx
  · intro h; exact nomatch h

/-- **One head-normalization step preserves well-scopedness**, over any
record whose `whnfCore` and `whnf` slots do. -/
theorem whnfCoreBody_WScoped {env : Env} (henv : EnvWF env) {r : CoreFns CheckM}
    (ihCore : ∀ {c : Bool} {d : Nat} {e e' : Expr}, r.whnfCore c d e = .ok e' →
      WScoped d e → WScoped d e')
    (ihLoop : ∀ {d : Nat} {e e' : Expr}, r.whnf d e = .ok e' → WScoped d e → WScoped d e')
    {c : Bool} {d : Nat} {e e' : Expr}
    (h : whnfCoreBody mode r env c d e = .ok e') (hw : WScoped d e) : WScoped d e' := by
  cases e with
  | sort _ | fvar _ _ | forallE _ _ | lam _ _ | const _ _ | lit _ =>
    simp only [whnfCoreBody, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hw
  | bvar i =>
    simp [whnfCoreBody, throw, throwThe, MonadExceptOf.throw] at h
  | letE tt vv bb =>
    -- ζ: the body at the value
    simp only [WScoped] at hw
    exact ihCore (whnfCoreBody_letE_inv h) (WScoped.instantiate1_gen hw.2.1 0 hw.2.2)
  | app f a =>
    simp only [WScoped] at hw
    obtain ⟨f', hwf, hcase⟩ := whnfCoreBody_app_inv h
    have hwf' : WScoped d f' := ihCore hwf hw.1
    rcases hcase with ⟨ty, body, rfl, hbeta⟩ |
      ⟨e'', hio, hwe''⟩ | rfl
    · simp only [WScoped] at hwf'
      exact ihCore hbeta (WScoped.instantiate1_gen hw.2 0 hwf'.2)
    · -- iota step
      obtain ⟨c, us, cv, mI, rP, isK, rules, major, cj, usj,
        cvj, cnP, cnF, induct, rl, hfn, hfc, hlen, -, hprep,
        hmfn, hfj,
        hrule,
        hml, hlev, hpeq, hmcerts, -, rfl⟩ :=
        iotaRec_inv hio
      have hwapp : WScoped d (Expr.app f' a) := by
        simp only [WScoped]
        exact ⟨hwf', hw.2⟩
      have hargs : ∀ x, x ∈ (Expr.app f' a).getAppArgs → WScoped d x :=
        fun x hx => hwapp.getAppArgs x hx
      have hrf : rl.rhs.hasFvar = false := by
        obtain ⟨-, -, -, -, -, hrules⟩ := henv.consts _ (Env.find?_mem hfc)
        exact (hrules cv mI rP isK rules rfl rl (List.mem_of_find?_eq_some hrule)).1
      -- the major's scoping, through the chain in either order
      have hmajw : WScoped d major :=
        prepareMajorFueled_ind hprep (WScoped d)
          (fun hw' hwe => ihLoop hw' hwe)
          (fun hl hwe => by
            rcases litMajorToCtorFueled_inv hl with rfl | ⟨s, -, -, hred⟩
            · exact litToCtorIfNat_WScoped hwe
            · exact ihLoop hred (strLitToConstructor_WScoped s d))
          (fun hs hwe => by
            rcases majorToCtor_inv hs with rfl | ⟨hwsc, -, -, -⟩
            · exact hwe
            · exact WScoped.of_wscopedB hwsc)
          (hargs _ (getD_mem (by omega)))
      refine ihCore hwe'' ?_
      refine RecRule.iotaReduct_WScoped hrf ?_
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hargs _ (List.mem_of_mem_take hx)
      · exact hmajw.getAppArgs _ (List.mem_of_mem_drop hx)
    · simp only [WScoped]
      exact ⟨hwf', hw.2⟩
  | proj sn i pe =>
    simp only [WScoped] at hw
    obtain ⟨e₂, hst, hcase⟩ := whnfCoreBody_proj_inv h
    have hwe₂ : WScoped d e₂ := by
      rcases hst with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact ihCore h2 hw
      · exact ihLoop h2 hw
    rcases hcase with rfl | ⟨m, hr, hm⟩
    · simpa [WScoped] using hw
    · exact ihCore hm (reduceProjCore_pres (WScoped d)
        (fun hx => hx.getAppArgs) ihLoop
        (fun s _ => strLitToConstructor_WScoped s d) hr hwe₂)

/-- **The reduction loop preserves well-scopedness**, over any record
whose `whnfCore` slot does: the chain is iteration on the loop's own
step budget (task #106), an induction on that budget. -/
theorem whnfBody_WScoped {env : Env} (henv : EnvWF env) {r : CoreFns CheckM}
    (ihCore : ∀ {c : Bool} {d : Nat} {e e' : Expr}, r.whnfCore c d e = .ok e' →
      WScoped d e → WScoped d e')
    {d : Nat} {e e' : Expr} (h : whnfBody r env d e = .ok e') (hw : WScoped d e) :
    WScoped d e' := by
  have hloop : ∀ (n : Nat) {d : Nat} {e e' : Expr},
      whnfLoop r env d n e = .ok e' → WScoped d e → WScoped d e' := by
    intro n
    induction n with
    | zero => intro _ _ _ h _; exact nomatch h
    | succ n ihN =>
      intro d e e' h hw
      obtain ⟨e₁, hwc, hcase⟩ := whnfStep_inv h
      have hwe₁ : WScoped d e₁ := ihCore hwc hw
      rcases hcase with ⟨e₂, hrn, ⟨-, rfl⟩ | hcont⟩ | ⟨-, e₂, hu, hcont⟩ | ⟨-, -, rfl⟩
      · rcases reduceNat_inv hrn with ⟨k, rfl⟩ | ⟨bn, rfl⟩ <;> simp [WScoped]
      · rcases reduceNat_inv hrn with ⟨k, rfl⟩ | ⟨bn, rfl⟩ <;>
          exact ihN hcont (by simp [WScoped])
      · exact ihN hcont (unfoldDefinition_WScoped henv hu hwe₁)
      · exact hwe₁
  exact hloop whnfLoopFuel h hw

/-- Head normalization and the reduction loop preserve
well-scopedness (knot induction over the two step lemmas). -/
theorem whnfPres_WScoped {env : Env} (henv : EnvWF env) :
    (∀ {c : Bool} {d : Nat} {e e' : Expr}, whnfCore mode eager env d e c = .ok e' →
      WScoped d e → WScoped d e') ∧
    (∀ {d : Nat} {e e' : Expr}, whnf mode eager env d e = .ok e' →
      WScoped d e → WScoped d e') := by
  have h := knot_induct_sat
    (fun _ d e _ e' => WScoped d e → WScoped d e') (fun _ d e e' => WScoped d e → WScoped d e')
    (fun _ _ _ _ => True) (fun _ _ _ _ => True) (fun _ _ _ _ _ => True) mode env
    (fun _ _ hr _ _ _ _ h => whnfCoreBody_WScoped henv (fun h => hr.1.1 _ _ _ _ h)
      (fun h => hr.1.2.1 _ _ _ h) h)
    (fun _ _ hr _ _ _ h => whnfBody_WScoped henv (fun h => hr.1.1 _ _ _ _ h) h)
    (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) eager
  exact ⟨fun hx => h.1.1 _ _ _ _ hx, fun hx => h.1.2.1 _ _ _ hx⟩

/-- Head normalization preserves well-scopedness. -/
theorem whnfCore_WScoped {env : Env} (henv : EnvWF env)
    {d : Nat} {e e' : Expr} {c : Bool}
    (h : whnfCore mode eager env d e c = .ok e') (hw : WScoped d e) : WScoped d e' :=
  (whnfPres_WScoped henv).1 h hw

/-- The reduction loop preserves well-scopedness. -/
theorem whnf_WScoped {env : Env} (henv : EnvWF env)
    {d : Nat} {e e' : Expr}
    (h : whnf mode eager env d e = .ok e' ) (hw : WScoped d e) : WScoped d e' :=
  (whnfPres_WScoped henv).2 h hw

/-- The major chain preserves well-scopedness (an instance of
`prepareMajorFueled_ind`). -/
theorem prepareMajorFueled_WScoped {env : Env} (henv : EnvWF env)
    {d : Nat} {recName : Name} {isK : Bool} {rules : List RecRule} {a m : Expr}
    (h : prepareMajorPure mode eager env d recName isK rules a = .ok m)
    (hw : WScoped d a) : WScoped d m :=
  prepareMajorFueled_ind h (WScoped d)
    (fun hw' hwe => whnf_WScoped henv hw' hwe)
    (fun hl hwe => by
      rcases litMajorToCtorFueled_inv hl with rfl | ⟨s, -, -, hred⟩
      · exact litToCtorIfNat_WScoped hwe
      · exact whnf_WScoped henv hred (strLitToConstructor_WScoped s d))
    (fun hs hwe => by
      rcases majorToCtor_inv hs with rfl | ⟨hwsc, -, -, -⟩
      · exact hwe
      · exact WScoped.of_wscopedB hwsc)
    hw

/-- The predecessor of a successor form is in scope. -/
theorem natPred?_WScoped {d : Nat} {e x : Expr} (h : e.natPred? = some x)
    (hw : WScoped d e) : WScoped d x := by
  match e, h with
  | .lit (.natVal (n + 1)), h =>
    simp only [Expr.natPred?, Option.some.injEq] at h
    subst h
    simp [WScoped]
  | .app (.const c []) y, h =>
    simp only [Expr.natPred?] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp only [WScoped] at hw
      exact hw.2
    · exact nomatch h

/-! ## The lazy-delta loops' pairs (lane CHEAPPROJ)

A predicate preserved by unfolding and by `whnfCore` (either mode) is
preserved along the lazy-delta step and loop: every pair they hand on
is reached from the input pair by those operations. -/

section LazyPres

variable {env : Env} {d : Nat}

/-- `deltaQuick` hands on its own pair. -/
theorem deltaQuick_cont {x y a' b' : Expr}
    (h : deltaQuickPure mode eager env d x y = .ok (.cont a' b')) :
    a' = x ∧ b' = y := by
  simp only [deltaQuickPure, deltaQuick, Bind.bind, Except.bind, quickDefEq_fold] at h
  cases hq : quickDefEqPure mode eager env d x y with
  | error err => rw [hq] at h; exact nomatch h
  | ok o =>
  rw [hq] at h
  dsimp only at h
  match o, h with
  | none, h =>
    simp only [pure, Except.pure, Except.ok.injEq, DeltaStep.cont.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  | some true, h => simp [pure, Except.pure] at h
  | some false, h => simp [pure, Except.pure] at h

/-- **The lazy-delta step's pair** is reached by unfolding and
`whnfCore`. -/
theorem lazyDeltaStep_pres (P : Expr → Prop)
    (hu : ∀ {x y : Expr}, unfoldDefinition env x = some y → P x → P y)
    (hC : ∀ {c : Bool} {x y : Expr}, whnfCore mode eager env d x c = .ok y → P x → P y)
    {a b a' b' : Expr}
    (h : lazyDeltaStepPure mode eager env d a b = .ok (.cont a' b'))
    (ha : P a) (hb : P b) : P a' ∧ P b' := by
  simp only [lazyDeltaStepPure, lazyDeltaStep, Bind.bind, Except.bind,
    whnfCore_def, tryUnfoldProjApp_fold, deltaQuick_fold, defeqSpine_fold] at h
  have hT : ∀ {x x' : Expr}, tryUnfoldProjAppPure mode eager env d x = .ok (some x') →
      P x → P x' := by
    intro x x' ht hx
    simp only [tryUnfoldProjAppPure, tryUnfoldProjApp, Bind.bind, Except.bind,
      whnfCore_def] at ht
    split at ht
    · cases hw : whnfCore mode eager env d x with
      | error err => rw [hw] at ht; exact nomatch ht
      | ok x₁ =>
      rw [hw] at ht
      dsimp only at ht
      split at ht
      · simp [pure, Except.pure] at ht
      · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at ht
        subst ht
        exact hC hw hx
    · simp [pure, Except.pure] at ht
  have hQ : ∀ {x y : Expr}, deltaQuickPure mode eager env d x y = .ok (.cont a' b') →
      P x → P y → P a' ∧ P b' := by
    intro x y hq hx hy
    obtain ⟨rfl, rfl⟩ := deltaQuick_cont hq
    exact ⟨hx, hy⟩
  cases hda : unfoldableHead env a <;> cases hdb : unfoldableHead env b <;>
    rw [hda, hdb] at h <;> dsimp only at h
  · simp [pure, Except.pure] at h
  · cases ht : tryUnfoldProjAppPure mode eager env d a with
    | error err => rw [ht] at h; exact nomatch h
    | ok o =>
    rw [ht] at h
    dsimp only at h
    cases o with
    | some a₂ => exact hQ h (hT ht ha) hb
    | none =>
      dsimp only at h
      cases hu' : unfoldDefinition env b with
      | none => rw [hu'] at h; simp [pure, Except.pure] at h
      | some b₂ =>
        rw [hu'] at h; dsimp only at h
        cases hw : whnfCore mode eager env d b₂ true with
        | error err => rw [hw] at h; exact nomatch h
        | ok b₃ => rw [hw] at h; exact hQ h ha (hC hw (hu hu' hb))
  · cases ht : tryUnfoldProjAppPure mode eager env d b with
    | error err => rw [ht] at h; exact nomatch h
    | ok o =>
    rw [ht] at h
    dsimp only at h
    cases o with
    | some b₂ => exact hQ h ha (hT ht hb)
    | none =>
      dsimp only at h
      cases hu' : unfoldDefinition env a with
      | none => rw [hu'] at h; simp [pure, Except.pure] at h
      | some a₂ =>
        rw [hu'] at h; dsimp only at h
        cases hw : whnfCore mode eager env d a₂ true with
        | error err => rw [hw] at h; exact nomatch h
        | ok a₃ => rw [hw] at h; exact hQ h (hC hw (hu hu' ha)) hb
  · split at h
    · cases hu' : unfoldDefinition env a with
      | none => rw [hu'] at h; simp [pure, Except.pure] at h
      | some a₂ =>
        rw [hu'] at h; dsimp only at h
        cases hw : whnfCore mode eager env d a₂ true with
        | error err => rw [hw] at h; exact nomatch h
        | ok a₃ => rw [hw] at h; exact hQ h (hC hw (hu hu' ha)) hb
    split at h
    · cases hu' : unfoldDefinition env b with
      | none => rw [hu'] at h; simp [pure, Except.pure] at h
      | some b₂ =>
        rw [hu'] at h; dsimp only at h
        cases hw : whnfCore mode eager env d b₂ true with
        | error err => rw [hw] at h; exact nomatch h
        | ok b₃ => rw [hw] at h; exact hQ h ha (hC hw (hu hu' hb))
    cases hsp : (if ReducibilityHint.sameRegular (headHint env a) (headHint env b) &&
        sameConstHeads a b then defeqSpinePure mode eager env d a b
        else pure false) with
    | error err => rw [hsp] at h; exact nomatch h
    | ok sp =>
    rw [hsp] at h
    dsimp only at h
    cases sp with
    | true => simp [pure, Except.pure] at h
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hua : unfoldDefinition env a with
    | none => rw [hua] at h; simp [pure, Except.pure] at h
    | some a₂ =>
    cases hub : unfoldDefinition env b with
    | none => rw [hua, hub] at h; simp [pure, Except.pure] at h
    | some b₂ =>
    rw [hua, hub] at h
    dsimp only at h
    cases hwa : whnfCore mode eager env d a₂ true with
    | error err => rw [hwa] at h; exact nomatch h
    | ok a₃ =>
    rw [hwa] at h
    dsimp only at h
    cases hwb : whnfCore mode eager env d b₂ true with
    | error err => rw [hwb] at h; exact nomatch h
    | ok b₃ =>
    rw [hwb] at h
    exact hQ h (hC hwa (hu hua ha)) (hC hwb (hu hub hb))

/-- **The lazy-delta loop's stuck pair** is reached by unfolding and
`whnfCore`. -/
theorem lazyDeltaReduction_pres (P : Expr → Prop)
    (hu : ∀ {x y : Expr}, unfoldDefinition env x = some y → P x → P y)
    (hC : ∀ {c : Bool} {x y : Expr}, whnfCore mode eager env d x c = .ok y → P x → P y) :
    ∀ (n : Nat) {a b a₁ b₁ : Expr},
      lazyDeltaReductionPure mode eager env d n a b = .ok (.unknown a₁ b₁) →
      P a → P b → P a₁ ∧ P b₁
  | 0, _, _, _, _, h, _, _ => by
    simp [lazyDeltaReductionPure, lazyDeltaReduction, throw, throwThe,
      MonadExceptOf.throw] at h
  | n + 1, a, b, a₁, b₁, h, ha, hb => by
    simp only [lazyDeltaReductionPure, lazyDeltaReduction, Bind.bind, Except.bind,
      defeqOffset_fold, reduceNat_fold, lazyDeltaStep_fold, defeq_def] at h
    cases ho : defeqOffsetPure mode eager env d a b with
    | error err => rw [ho] at h; exact nomatch h
    | ok o =>
    rw [ho] at h
    dsimp only at h
    cases o with
    | some v => simp [pure, Except.pure] at h
    | none =>
    dsimp only at h
    cases hna : (if eager || (!a.hasFvar && !b.hasFvar) then
        reduceNatPure mode eager env d a else pure none) with
    | error err => rw [hna] at h; exact nomatch h
    | ok o₁ =>
    rw [hna] at h
    dsimp only at h
    cases o₁ with
    | some a₂ =>
      dsimp only at h
      cases hde : isDefEqCore mode eager env d a₂ b with
      | error err => rw [hde] at h; exact nomatch h
      | ok v => rw [hde] at h; simp [pure, Except.pure] at h
    | none =>
    dsimp only at h
    cases hnb : (if eager || (!a.hasFvar && !b.hasFvar) then
        reduceNatPure mode eager env d b else pure none) with
    | error err => rw [hnb] at h; exact nomatch h
    | ok o₂ =>
    rw [hnb] at h
    dsimp only at h
    cases o₂ with
    | some b₂ =>
      dsimp only at h
      cases hde : isDefEqCore mode eager env d a b₂ with
      | error err => rw [hde] at h; exact nomatch h
      | ok v => rw [hde] at h; simp [pure, Except.pure] at h
    | none =>
    dsimp only at h
    cases hs : lazyDeltaStepPure mode eager env d a b with
    | error err => rw [hs] at h; exact nomatch h
    | ok st =>
    rw [hs] at h
    dsimp only at h
    cases st with
    | cont a' b' =>
      obtain ⟨ha', hb'⟩ := lazyDeltaStep_pres P hu hC hs ha hb
      exact lazyDeltaReduction_pres P hu hC n h ha' hb'
    | eq => simp [pure, Except.pure] at h
    | diff => simp [pure, Except.pure] at h
    | unknown =>
      simp only [pure, Except.pure, Except.ok.injEq, LazyRes.unknown.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ha, hb⟩

end LazyPres

end ConLeche
