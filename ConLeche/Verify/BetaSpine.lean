module

public import ConLeche.Verify.Knot
import ConLeche.Verify.InferLemmas

public section

/-!
# Bulk beta: the spine loop and its identification with `whnfCoreBody`
(task #50)

The cached checker's app case (`whnfAppI`/`betaPeelI`,
`ConLeche/Cached/CoreC.lean`) consumes a whole application spine in one
loop, batching consecutive lambda binders into a single bulk
substitution; a fired ι or a peel with arguments left over hands the
head-normalization loop the term to continue with (`WhnfStep.cont`,
task #342 R2), so every step is the loop's own tail call.  This file
provides the pure mirrors — the step-returning `whnfAppW`/`betaPeelW`/
`whnfCoreStepW` the cached walk simulates — and proves the **soundness of the loop
against the chained spec**: a step at the pure knot, continued
by `whnfCore`, is reproduced by the original one-argument-at-a-time
`whnfCoreBody` recursion (`whnfAppW_sound`,
`whnfCore_of_stepW_cont`, `whnfCore_of_stepW_done`).  The cached walk
(`ConLeche/Verify/Cached/DiscC4`) composes its simulation of each step
with these theorems, so the `Expr`-level specification — and
everything above it — is unchanged.

Key steps:

* `appStep` — the app clause's continuation after the function's
  whnf (`whnfCoreBody_app` re-expresses the body's app case with it).
-/

set_option linter.unusedSimpArgs false

namespace ConLeche

variable {cfg : CoreConfig} {eager : Bool}
variable {mi : CoreConfig}

open Expr


/-- The continuation of `whnfCoreBody`'s app case after the function
part's head normalization: uniform beta on a lambda, iota otherwise. -/
@[expose] def appStep (cfg : CoreConfig) (r : CoreFns) (env : Env) (depth : Nat)
    (k : Expr → CheckM Expr) (w a : Expr) : CheckM Expr :=
  match w with
  | .lam _ body => k (body.instantiate1 a)
  | f' => do
    match ← iotaRec cfg r env depth (.app f' a) with
    | some e'' => k e''
    | none => pure (.app f' a)

/-- `whnfCoreBody`'s app case is one head normalization followed by
`appStep`. -/
theorem whnfCoreBody_app (r : CoreFns) (env : Env) (c : Bool) (depth : Nat)
    (f a : Expr) :
    whnfCoreBody cfg r env c depth (.app f a)
      = r.whnfCore c depth f >>= fun w =>
          appStep cfg r env depth (r.whnfCore c depth) w a := by rfl

/-! ## The step-returning mirrors (task #342 R2)

The cached loop (`whnfAppI`/`betaPeelI`/`whnfCoreStepI`) does not call
its continuation: it *returns* it (`WhnfStep.cont`), so that every
reduction step is the loop's own tail call.  `whnfAppW`/`betaPeelW`/
`whnfCoreStepW` are its pure mirrors. -/

/-- Continue a step's outcome with the continuation `k`. -/
@[expose] def WhnfStep.run (k : Expr → CheckM Expr) : WhnfStep → CheckM Expr
  | .done v => pure v
  | .cont e => k e

mutual

/-- Pure mirror of the cached `whnfAppI`. -/
@[expose] def whnfAppW (cfg : CoreConfig) (r : CoreFns) (env : Env) (depth : Nat) :
    Expr → List Expr → CheckM WhnfStep
  | v, [] => pure (.done v)
  | v, a :: rest =>
    match v with
    | .lam _ body => betaPeelW cfg r env depth body [a] rest
    | v => do
      match ← iotaRec cfg r env depth (.app v a) with
      | some e'' => pure (.cont (Expr.mkAppN e'' rest))
      | none => whnfAppW cfg r env depth (.app v a) rest
termination_by _ args => (args.length, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp; done)
    | (apply Prod.Lex.right' <;> simp)

/-- Pure mirror of the cached `betaPeelI`. -/
@[expose] def betaPeelW (cfg : CoreConfig) (r : CoreFns) (env : Env) (depth : Nat) :
    Expr → List Expr → List Expr → CheckM WhnfStep
  | t, acc, [] => pure (.cont (t.instantiateList acc))
  | t, acc, a :: rest =>
    match t with
    | .lam _ body => betaPeelW cfg r env depth body (a :: acc) rest
    | t => pure (.cont (Expr.mkAppN (t.instantiateList acc) (a :: rest)))
termination_by _ _ args => (args.length, 1)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp; done)
    | (apply Prod.Lex.right' <;> simp)

end

theorem whnfAppW_nil (r : CoreFns) (env : Env) (depth : Nat) (v : Expr) :
    whnfAppW cfg r env depth v [] = pure (.done v) := by
  rw [whnfAppW]

theorem whnfAppW_lam (r : CoreFns) (env : Env) (depth : Nat)
    (ty body : Expr) (a : Expr) (rest : List Expr) :
    whnfAppW cfg r env depth (.lam ty body) (a :: rest)
      = betaPeelW cfg r env depth body [a] rest := by
  rw [whnfAppW]

theorem whnfAppW_ne_lam (r : CoreFns) (env : Env) (depth : Nat)
    {v : Expr} (hv : ∀ ty body, v ≠ .lam ty body)
    (a : Expr) (rest : List Expr) :
    whnfAppW cfg r env depth v (a :: rest)
      = (do
          match ← iotaRec cfg r env depth (.app v a) with
          | some e'' => pure (.cont (Expr.mkAppN e'' rest))
          | none => whnfAppW cfg r env depth (.app v a) rest) := by
  cases v with
  | lam ty body => exact absurd rfl (hv ty body)
  | _ => rw [whnfAppW] <;> exact fun _ _ h => nomatch h

theorem betaPeelW_nil (r : CoreFns) (env : Env) (depth : Nat)
    (t : Expr) (acc : List Expr) :
    betaPeelW cfg r env depth t acc [] = pure (.cont (t.instantiateList acc)) := by
  rw [betaPeelW]

theorem betaPeelW_lam (r : CoreFns) (env : Env) (depth : Nat)
    (ty body : Expr) (acc : List Expr) (a : Expr) (rest : List Expr) :
    betaPeelW cfg r env depth (.lam ty body) acc (a :: rest)
      = betaPeelW cfg r env depth body (a :: acc) rest := by
  rw [betaPeelW]

theorem betaPeelW_ne_lam (r : CoreFns) (env : Env) (depth : Nat)
    {t : Expr} (ht : ∀ ty body, t ≠ .lam ty body)
    (acc : List Expr) (a : Expr) (rest : List Expr) :
    betaPeelW cfg r env depth t acc (a :: rest)
      = pure (.cont (Expr.mkAppN (t.instantiateList acc) (a :: rest))) := by
  cases t with
  | lam ty body => exact absurd rfl (ht ty body)
  | _ => rw [betaPeelW] <;> exact fun _ _ h => nomatch h

/-! ## The head-normalization step mirror (task #106)

The cached `whnfCoreStepI`/`whnfCoreLoopI` run beta, iota and
projection steps as *iteration* instead of
chaining them through the knot.  These are the pure `Expr`-level
mirrors of one step; `ConLeche/Verify/Cached/DiscC4.lean` simulates the
cached step against them, and `whnfCore_of_stepW_cont` /
`whnfCore_of_stepW_done` below carry a step's outcome to the chained
specification `whnfCoreBody` — so the specification (and everything
above it) is unchanged. -/

/-- Pure mirror of `whnfCoreStepI`: one head-normalization step,
returning the head normal form or the term to continue with. -/
@[expose] def whnfCoreStepW (cfg : CoreConfig) (r : CoreFns) (env : Env) (cheap : Bool)
    (depth : Nat) : Expr → CheckM WhnfStep
  | .sort u => pure (.done (.sort u))
  | .fvar idx ty => pure (.done (.fvar idx ty))
  | .forallE ty body => pure (.done (.forallE ty body))
  | .lam ty body => pure (.done (.lam ty body))
  | .const n us => pure (.done (.const n us))
  | .lit l => pure (.done (.lit l))
  | .app f a =>
    r.whnfCore cheap depth (Expr.app f a).getAppFn >>= fun v =>
      whnfAppW cfg r env depth v (Expr.app f a).getAppArgs
  | .proj sn i pe => do
    let c ← if cheap then r.whnfCore true depth pe else r.whnf depth pe
    match reduceProjCore cfg env sn i c with
    | some m' => pure (.cont m')
    | none => pure (.done (.proj sn i pe))
  | .letE _ v b => pure (.cont (b.instantiate1 v))
  | .bvar _ => throw (.notImplemented "whnf beyond the supported fragment")

section Sound

variable {env : Env} {c : Bool}

private theorem bind_ok {α β : Type} {x : Except CheckError α}
    {f : α → Except CheckError β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e =>
    rw [hx] at h
    exact nomatch h
  | ok a =>
    rw [hx] at h
    exact ⟨a, rfl, h⟩

/-- The bulk substitution of a lambda, exposed. -/
theorem instList_lam (ty body : Expr)
    (acc : List Expr) :
    (Expr.lam ty body).instantiateList acc
      = .lam (ty.instantiateList acc) (body.instantiateList acc 1) := by
  simp [Expr.instantiateList]

/-- The bulk substitution splits off its head as the innermost
`instantiate1` (the `d = 0`, one-binder-under form used by the peel). -/
theorem instList_cons0 (body : Expr) (a : Expr)
    (acc : List Expr) :
    body.instantiateList (a :: acc)
      = (body.instantiateList acc 1).instantiate1 a := by
  exact Expr.instantiateList_cons acc body a 0

theorem instList_single (body : Expr) (a : Expr) :
    body.instantiateList [a] = body.instantiate1 a := by
  rw [instList_cons0, Expr.instantiateList_nil]

private theorem ok_bind {α β : Type} (a : α)
    (f : α → Except CheckError β) :
    ((Except.ok a : Except CheckError α) >>= f) = f a := rfl

/-- `whnfCore` is the identity on a lambda. -/
theorem whnfCore_lam (d : Nat) (ty body : Expr) :
    whnfCore cfg eager env d (.lam ty body) c = .ok (.lam ty body) := by
  rw [whnfCore_unfold]; rfl
/-- **Applying to more arguments keeps an equation of `whnfCore`s.** -/
theorem whnfCore_mkAppN {d : Nat} {f g : Expr}
    (h : whnfCore cfg eager env d f c = whnfCore cfg eager env d g c) (xs : List Expr) :
    whnfCore cfg eager env d (mkAppN f xs) c = whnfCore cfg eager env d (mkAppN g xs) c := by
  induction xs generalizing f g with
  | nil => exact h
  | cons a xs ih =>
    apply ih (f := .app f a) (g := .app g a)
    rw [whnfCore_unfold, whnfCore_unfold (e := .app g a), whnfCoreBody_app, whnfCoreBody_app]
    simp only [whnfCore_def, h]

/-- **β at `k` leading λs at once** keeps `whnfCore`. -/
theorem whnfCore_betaN {d : Nat} : ∀ {k : Nat} {t : Expr} {acc xs : List Expr}, k ≤ t.leadingLams →
    k ≤ xs.length →
    whnfCore cfg eager env d (mkAppN (t.instantiateList acc) xs) c =
      whnfCore cfg eager env d
        (mkAppN ((t.lamBody k).instantiateList ((xs.take k).reverse ++ acc)) (xs.drop k)) c
  | 0, t, acc, xs, _, _ => by
    have h : t.lamBody 0 = t := by cases t <;> rfl
    rw [h]; rfl
  | k + 1, .lam ty b, acc, a :: xs, hk, hl => by
    rw [instList_lam, mkAppN]
    have h := whnfCore_betaN (d := d) (acc := a :: acc) (Nat.le_of_succ_le_succ hk)
      (Nat.le_of_succ_le_succ hl)
    simp only [List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.drop_succ_cons, Expr.lamBody]
    rw [← h]
    apply whnfCore_mkAppN
    rw [instList_cons0, whnfCore_unfold, whnfCoreBody_app, whnfCore_def, whnfCore_lam]
    rfl

private theorem betaPeelW_sound {d : Nat} {t : Expr} {acc xs : List Expr} {s : WhnfStep}
    (hs : betaPeelW cfg (pureFns cfg eager env) env d t acc xs = .ok s) :
    whnfCore cfg eager env d (mkAppN (t.instantiateList acc) xs) c =
      s.run (fun e => whnfCore cfg eager env d e c) := by
  induction xs generalizing t acc with
  | nil =>
    rw [betaPeelW_nil] at hs
    injection hs
    subst s
    rfl
  | cons a xs ih =>
    by_cases hl : ∃ ty b, t = Expr.lam ty b
    · obtain ⟨ty, b, rfl⟩ := hl
      rw [betaPeelW_lam] at hs
      rw [instList_lam, mkAppN, ← ih hs]
      apply whnfCore_mkAppN
      rw [instList_cons0, whnfCore_unfold, whnfCoreBody_app, whnfCore_def, whnfCore_lam]
      rfl
    · rw [betaPeelW_ne_lam _ _ _ (fun ty b h => hl ⟨ty, b, h⟩)] at hs
      injection hs
      subst s
      rfl

private theorem whnfAppW_sound {d : Nat} {f v : Expr} {xs : List Expr} {s : WhnfStep}
    (hf : whnfCore cfg eager env d f c = .ok v)
    (hs : whnfAppW cfg (pureFns cfg eager env) env d v xs = .ok s) :
    whnfCore cfg eager env d (mkAppN f xs) c = s.run (fun e => whnfCore cfg eager env d e c) := by
  induction xs generalizing f v with
  | nil =>
    rw [whnfAppW_nil] at hs
    injection hs
    subst s
    exact hf
  | cons a xs ih =>
    rw [mkAppN]
    have step : whnfCore cfg eager env d (.app f a) c =
        appStep cfg (pureFns cfg eager env) env d ((pureFns cfg eager env).whnfCore c d) v a := by
      rw [whnfCore_unfold, whnfCoreBody_app, whnfCore_def, hf, ok_bind]
    by_cases hl : ∃ ty b, v = Expr.lam ty b
    · obtain ⟨ty, b, rfl⟩ := hl
      rw [whnfAppW_lam] at hs
      rw [← betaPeelW_sound (c := c) hs, instList_single]
      exact whnfCore_mkAppN step xs
    · rw [whnfAppW_ne_lam _ _ _ (fun ty b h => hl ⟨ty, b, h⟩)] at hs
      have ⟨o, ho, hs⟩ := bind_ok hs
      unfold appStep at step
      split at step
      · exact (hl ⟨_, _, rfl⟩).elim
      · rw [ho, ok_bind] at step
        cases o with
        | none => exact ih step hs
        | some e =>
          injection hs
          subst s
          exact whnfCore_mkAppN step xs

private theorem whnfCoreStepW_sound {d : Nat} {e : Expr} {s : WhnfStep}
    (hs : whnfCoreStepW cfg (pureFns cfg eager env) env c d e = .ok s) :
    whnfCore cfg eager env d e c = s.run (fun x => whnfCore cfg eager env d x c) := by
  cases e with
  | bvar => exact nomatch hs
  | app f a =>
    rw [whnfCoreStepW] at hs
    have ⟨v, hv, hs⟩ := bind_ok hs
    have h := whnfAppW_sound (cfg := cfg) (eager := eager) (env := env) (c := c) (d := d)
      (f := (Expr.app f a).getAppFn) (v := v) hv hs
    rwa [mkAppN_getApp] at h
  | proj sn i pe =>
    cases c <;> simp only [whnfCoreStepW, Bool.false_eq_true, ↓reduceIte] at hs
    all_goals
      have ⟨w, hw, hs⟩ := bind_ok hs
      rw [whnfCore_unfold]
      simp only [whnfCoreBody, Bool.false_eq_true, ↓reduceIte, hw, ok_bind]
      cases h : reduceProjCore cfg env sn i w <;> simp only [h] at hs <;>
        injection hs <;> subst s <;> rfl
  | _ => rw [whnfCore_unfold]; injection hs; subst s; rfl

/-- **A step that continues** (the cached loop's `.cont`): the chained
`whnfCore` of the term answers what it answers on the continuation.  The
step at the knot record, followed by `whnfCore` itself, is reproduced by
`whnfCoreBody` (`whnfCoreStepW_sound`).  The cached walk composes the
steps it takes with this, a memo hit included, so the specification
never sees the loop. -/
theorem whnfCore_of_stepW_cont {d : Nat} {e e' v : Expr}
    (hs : whnfCoreStepW cfg (pureFns cfg eager env) env c d e = .ok (.cont e'))
    (hk : whnfCore cfg eager env d e' c = .ok v) :
    whnfCore cfg eager env d e c = .ok v := by
  rw [whnfCoreStepW_sound hs]
  exact hk

/-- **A step that answers** (the cached loop's `.done`): its answer is the
chained `whnfCore`'s. -/
theorem whnfCore_of_stepW_done {d : Nat} {e v : Expr}
    (hs : whnfCoreStepW cfg (pureFns cfg eager env) env c d e = .ok (.done v)) :
    whnfCore cfg eager env d e c = .ok v := by
  rw [whnfCoreStepW_sound hs]
  rfl

/-! ### The first step taken ahead

`Expr.headBeta e` is the term that the first step of `whnfCore` at a β-redex `e` continues with: the leading λs
of the head that have an argument are gone.  `unfoldDefinitionI` answers with it. -/

/-- `whnfCore` does not see the difference. -/
theorem whnfCore_headBeta {d : Nat} (e : Expr) :
    whnfCore cfg eager env d e.headBeta c = whnfCore cfg eager env d e c := by
  unfold Expr.headBeta
  dsimp only
  split
  · rfl
  · have h := whnfCore_betaN (cfg := cfg) (eager := eager) (env := env) (c := c) (d := d)
      (k := min e.getAppFn.leadingLams e.getAppArgs.length) (t := e.getAppFn) (acc := []) (xs := e.getAppArgs)
      (Nat.min_le_left _ _) (Nat.min_le_right _ _)
    rw [Expr.instantiateList_nil, List.append_nil, Expr.mkAppN_getApp] at h
    exact h.symm

/-- So `whnf`'s body does not either. -/
theorem whnfBody_headBeta {d : Nat} (e : Expr) :
    whnfBody cfg (pureFns cfg eager env) env d e.headBeta = whnfBody cfg (pureFns cfg eager env) env d e := by
  unfold whnfBody whnfStep
  rw [whnfCore_def, whnfCore_def, whnfCore_headBeta]

end Sound

/-! ## The application-inference spine loop (task #50)

Same construction for `inferBody`'s app case: the type of an
application spine is inferred by walking the Π-telescope with deferred
substitution — syntactic `∀`-binders are peeled against the arguments
(each argument checked against its *substituted domain* only), the
codomain substituted once per peeled group; a non-syntactic telescope
step substitutes and normalizes, exactly like the chained body. -/

/-- The continuation of `inferBody`'s app case after the function
part's inference. -/
def inferStep (r : CoreFns) (depth : Nat) (tf a : Expr) : CheckM Expr := do
  match ← r.whnf depth tf with
  | .forallE ty body => do
    let ta ← r.infer depth a
    unless ← defeqArg r depth a ta ty do
      throw (.invalid "application type mismatch")
    pure (body.instantiate1 a)
  | _ => throw (.invalid "function expected")

/-- `inferBody`'s app case at the pure knot is one inference followed
by `inferStep` (stated at `CheckM`, where the do-notation reduces). -/
theorem inferBody_app_pure (env : Env) (depth : Nat) (f a : Expr) :
    inferBody cfg (pureFns cfg eager env) env depth (.app f a)
      = (pureFns cfg eager env).infer depth f >>= fun tf =>
          inferStep (pureFns cfg eager env) depth tf a := by rfl

/-- Pure mirror of the cached inference spine loop `inferSpineI`:
`ty` is the raw Π-telescope after the binders consumed so far, `acc`
their arguments (innermost first). -/
@[expose] def inferSpine (r : CoreFns) (depth : Nat) :
    Expr → List Expr → List Expr → CheckM Expr
  | ty, acc, [] => pure (ty.instantiateList acc)
  | ty, acc, a :: rest =>
    match ty with
    | .forallE dom body => do
      let ta ← r.infer depth a
      unless ← defeqArg r depth a ta (dom.instantiateList acc) do
        throw (.invalid "application type mismatch")
      inferSpine r depth body (a :: acc) rest
    | ty => do
      match ← r.whnf depth (ty.instantiateList acc) with
      | .forallE dom body => do
        let ta ← r.infer depth a
        unless ← defeqArg r depth a ta dom do
          throw (.invalid "application type mismatch")
        inferSpine r depth body [a] rest
      | _ => throw (.invalid "function expected")

/-- The syntactic-`∀` arm of `inferSpine`. -/
@[expose] def inferSpinePi (r : CoreFns) (depth : Nat) (dom body : Expr)
    (acc : List Expr) (a : Expr) (rest : List Expr) :
    CheckM Expr := do
  let ta ← r.infer depth a
  unless ← defeqArg r depth a ta (dom.instantiateList acc) do
    throw (.invalid "application type mismatch")
  inferSpine r depth body (a :: acc) rest

/-- The normalize-and-retry arm of `inferSpine`. -/
@[expose] def inferSpineWhnf (r : CoreFns) (depth : Nat) (ty : Expr)
    (acc : List Expr) (a : Expr) (rest : List Expr) : CheckM Expr := do
  match ← r.whnf depth (ty.instantiateList acc) with
  | .forallE dom body => do
    let ta ← r.infer depth a
    unless ← defeqArg r depth a ta dom do
      throw (.invalid "application type mismatch")
    inferSpine r depth body [a] rest
  | _ => throw (.invalid "function expected")

theorem inferSpine_nil (r : CoreFns) (depth : Nat) (ty : Expr)
    (acc : List Expr) :
    inferSpine r depth ty acc [] = pure (ty.instantiateList acc) := by
  rw [inferSpine]

theorem inferSpine_pi (r : CoreFns) (depth : Nat)
    (dom body : Expr) (acc : List Expr) (a : Expr)
    (rest : List Expr) :
    inferSpine r depth (.forallE dom body) acc (a :: rest)
      = inferSpinePi r depth dom body acc a rest := by
  rw [inferSpine, inferSpinePi]

theorem inferSpine_ne_pi (r : CoreFns) (depth : Nat) {ty : Expr}
    (hty : ∀ dom body, ty ≠ .forallE dom body)
    (acc : List Expr) (a : Expr) (rest : List Expr) :
    inferSpine r depth ty acc (a :: rest)
      = inferSpineWhnf r depth ty acc a rest := by
  cases ty with
  | forallE dom body => exact absurd rfl (hty dom body)
  | _ => rw [inferSpine, inferSpineWhnf] <;> exact fun _ _ h => nomatch h

/-- The bulk substitution of a `∀`, exposed. -/
theorem instList_forallE (dom body : Expr)
    (acc : List Expr) :
    (Expr.forallE dom body).instantiateList acc
      = .forallE (dom.instantiateList acc)
          (body.instantiateList acc 1) := by
  simp [Expr.instantiateList]

section InferSnoc

variable {env : Env}

/-- `whnf` is the identity on a `∀`. -/
theorem whnf_forallE (d : Nat) (t b : Expr) :
    whnf cfg eager env d (.forallE t b) = .ok (.forallE t b) := by
  rw [whnf_unfold]
  unfold whnfBody whnfStep
  rw [whnfCore_def, whnfCore_unfold]
  rfl

private theorem inferSpine_apply {d : Nat} {xs : List Expr} {h ty res : Expr} {acc : List Expr}
    (hh : inferTypeCore cfg eager env d h = .ok (ty.instantiateList acc))
    (hs : inferSpine (pureFns cfg eager env) d ty acc xs = .ok res) :
    inferTypeCore cfg eager env d (mkAppN h xs) = .ok res := by
  induction xs generalizing h ty acc with
  | nil =>
    rw [inferSpine_nil] at hs
    exact hh.trans hs
  | cons a xs ih =>
    rw [mkAppN]
    have step : inferTypeCore cfg eager env d (.app h a) =
        inferStep (pureFns cfg eager env) d (ty.instantiateList acc) a := by
      rw [inferTypeCore_unfold, inferBody_app_pure, infer_def, hh, ok_bind]
    by_cases hp : ∃ dom b, ty = Expr.forallE dom b
    · obtain ⟨dom, b, rfl⟩ := hp
      rw [inferSpine_pi, inferSpinePi] at hs
      have ⟨ta, ha, hs⟩ := bind_ok hs
      have ⟨ok, hok, hs⟩ := bind_ok hs
      cases ok with
      | false => exact nomatch hs
      | true =>
        refine ih (h := .app h a) (ty := b) (acc := a :: acc) ?_ hs
        rw [step, inferStep, instList_forallE, whnf_def, whnf_forallE, ok_bind]
        simp only [ha, ok_bind, hok, instList_cons0]
        rfl
    · rw [inferSpine_ne_pi _ _ (fun dom b he => hp ⟨dom, b, he⟩), inferSpineWhnf] at hs
      have ⟨w, hw, hs⟩ := bind_ok hs
      cases w with
      | forallE dom b =>
        have ⟨ta, ha, hs⟩ := bind_ok hs
        have ⟨ok, hok, hs⟩ := bind_ok hs
        cases ok with
        | false => exact nomatch hs
        | true =>
          refine ih (h := .app h a) (ty := b) (acc := [a]) ?_ hs
          rw [step, inferStep, hw, ok_bind]
          simp only [ha, ok_bind, hok, instList_single]
          rfl
      | _ => exact nomatch hs

/-- A successful inference-spine run over the head's inferred type is
reproduced by the chained inference on the whole application. -/
theorem inferSpine_sound {d : Nat} (xs : List Expr) (h th vres : Expr)
    (hh : inferTypeCore cfg eager env d h = .ok th)
    (H : inferSpine (pureFns cfg eager env) d th [] xs = .ok vres) :
    inferTypeCore cfg eager env d (Expr.mkAppN h xs) = .ok vres := by
  apply inferSpine_apply (ty := th) (acc := []) _ H
  rwa [instantiateList_nil]

/-- The bridge the cached walk uses. -/
theorem inferSpine_sound_body (d : Nat) (fx ax : Expr) (vres : Expr)
    (H : ((pureFns cfg eager env).infer d (Expr.app fx ax).getAppFn >>=
        fun tf => inferSpine (pureFns cfg eager env) d tf []
          (Expr.app fx ax).getAppArgs) = .ok vres) :
    inferBody cfg (pureFns cfg eager env) env d (.app fx ax) = .ok vres := by
  obtain ⟨th, hth, H⟩ := bind_ok H
  have hP := inferSpine_sound (Expr.app fx ax).getAppArgs (Expr.app fx ax).getAppFn th vres hth H
  rwa [Expr.mkAppN_getApp, inferTypeCore_unfold] at hP

end InferSnoc

section InferIOSpine

/-! ## The io-grade spine (task #172 B4, task #346)

The io twins of `inferStep`/`inferSpine` and their identification
with the io inference body over the io-grade view: what the cached
walks consume at the application clause.  The io grade is official's
`infer_only`: no argument is inferred or compared.  Everything is
stated over the knot's io *slot* family (`inferTypeIO` /
`CoreFns.inferIO`), which is the io lane (`inferTypeIO`). -/


/-- The io continuation of the application clause: the head's type
reduces to a `∀`, whose body at the argument is the result. -/
def inferStepIO (r : CoreFns) (depth : Nat)
    (tf a : Expr) : CheckM Expr := do
  match ← r.whnf depth tf with
  | .forallE _ body => pure (body.instantiate1 a)
  | _ => throw (.invalid "function expected")

/-- The io-grade spine mirror (the cached `inferSpineIOI`'s pure
twin): no argument is checked. -/
@[expose] def inferSpineIO (r : CoreFns) (depth : Nat) :
    Expr → List Expr → List Expr → CheckM Expr
  | ty, acc, [] => pure (ty.instantiateList acc)
  | ty, acc, a :: rest =>
    match ty with
    | .forallE _ body => inferSpineIO r depth body (a :: acc) rest
    | ty => do
      match ← r.whnf depth (ty.instantiateList acc) with
      | .forallE _ body => inferSpineIO r depth body [a] rest
      | _ => throw (.invalid "function expected")

/-- The syntactic-`∀` arm of `inferSpineIO`. -/
@[expose] def inferSpineIOPi (r : CoreFns) (depth : Nat)
    (body : Expr) (acc : List Expr) (a : Expr)
    (rest : List Expr) : CheckM Expr :=
  inferSpineIO r depth body (a :: acc) rest

/-- The normalize-and-retry arm of `inferSpineIO`. -/
@[expose] def inferSpineIOWhnf (r : CoreFns) (depth : Nat)
    (ty : Expr) (acc : List Expr) (a : Expr) (rest : List Expr) :
    CheckM Expr := do
  match ← r.whnf depth (ty.instantiateList acc) with
  | .forallE _ body => inferSpineIO r depth body [a] rest
  | _ => throw (.invalid "function expected")

theorem inferSpineIO_nil (r : CoreFns) (depth : Nat)
    (ty : Expr) (acc : List Expr) :
    inferSpineIO r depth ty acc [] = pure (ty.instantiateList acc) := by
  rw [inferSpineIO]

theorem inferSpineIO_pi (r : CoreFns) (depth : Nat)
    (dom body : Expr) (acc : List Expr)
    (a : Expr) (rest : List Expr) :
    inferSpineIO r depth (.forallE dom body) acc (a :: rest)
      = inferSpineIOPi r depth body acc a rest := by
  rw [inferSpineIO, inferSpineIOPi]

theorem inferSpineIO_ne_pi (r : CoreFns) (depth : Nat)
    {ty : Expr} (hty : ∀ dom body, ty ≠ .forallE dom body)
    (acc : List Expr) (a : Expr) (rest : List Expr) :
    inferSpineIO r depth ty acc (a :: rest)
      = inferSpineIOWhnf r depth ty acc a rest := by
  cases ty with
  | forallE dom body => exact absurd rfl (hty dom body)
  | _ => rw [inferSpineIO, inferSpineIOWhnf] <;>
      exact fun _ _ h => nomatch h

end InferIOSpine

section InferIOSnoc

variable {cfg : CoreConfig} {eager : Bool} {env : Env}

/-- The io inference body's app case over the io-grade view is one
io-slot inference followed by `inferStepIO` (stated at `CheckM`). -/
theorem inferBodyIO_app_pure (env : Env) (depth : Nat) (f a : Expr) :
    inferBodyIO cfg (CoreFns.ioView (pureFns cfg eager env)) env depth
        (.app f a)
      = (pureFns cfg eager env).inferIO depth f >>= fun tf =>
          inferStepIO (CoreFns.ioView (pureFns cfg eager env)) depth
            tf a := by rfl

/-- The io mirrors read only `whnf`, `inferIO` and `defeq`, none of
which the io-grade view touches, so the view is transparent to them. -/
theorem inferStepIO_ioView (d : Nat) (tf a : Expr) :
    inferStepIO (CoreFns.ioView (pureFns cfg eager env)) d tf a
      = inferStepIO (pureFns cfg eager env) d tf a := by rfl

private theorem inferSpineIO_apply {d : Nat} {xs : List Expr} {h ty res : Expr} {acc : List Expr}
    (hh : inferTypeIO cfg eager env d h = .ok (ty.instantiateList acc))
    (hs : inferSpineIO (pureFns cfg eager env) d ty acc xs = .ok res) :
    inferTypeIO cfg eager env d (mkAppN h xs) = .ok res := by
  induction xs generalizing h ty acc with
  | nil =>
    rw [inferSpineIO_nil] at hs
    exact hh.trans hs
  | cons a xs ih =>
    rw [mkAppN]
    have step : inferTypeIO cfg eager env d (.app h a) =
        inferStepIO (pureFns cfg eager env) d (ty.instantiateList acc) a := by
      rw [inferTypeIO_unfold, inferBodyIO_app_pure, inferTypeIO_def, hh, ok_bind, inferStepIO_ioView]
    by_cases hp : ∃ dom b, ty = Expr.forallE dom b
    · obtain ⟨dom, b, rfl⟩ := hp
      rw [inferSpineIO_pi, inferSpineIOPi] at hs
      refine ih (h := .app h a) ?_ hs
      rw [step, inferStepIO, instList_forallE, whnf_def, whnf_forallE, ok_bind, instList_cons0]
      rfl
    · rw [inferSpineIO_ne_pi _ _ (fun dom b he => hp ⟨dom, b, he⟩), inferSpineIOWhnf] at hs
      have ⟨w, hw, hs⟩ := bind_ok hs
      cases w with
      | forallE dom b =>
        refine ih (h := .app h a) (ty := b) (acc := [a]) ?_ hs
        rw [step, inferStepIO, hw, ok_bind, instList_single]
        rfl
      | _ => exact nomatch hs

/-- A successful io-spine run over the head's io-inferred type is
reproduced by the chained io slot on the whole application. -/
theorem inferSpineIO_sound {d : Nat}
    (xs : List Expr) (h th vres : Expr)
    (hh : inferTypeIO cfg eager env d h = .ok th)
    (H : inferSpineIO (pureFns cfg eager env) d th [] xs = .ok vres) :
    inferTypeIO cfg eager env d (Expr.mkAppN h xs) = .ok vres := by
  apply inferSpineIO_apply (ty := th) (acc := []) _ H
  rwa [instantiateList_nil]

/-- The bridge the cached io walk uses. -/
theorem inferSpineIO_sound_body (d : Nat)
    (fx ax : Expr) (vres : Expr)
    (H : ((pureFns cfg eager env).inferIO d (Expr.app fx ax).getAppFn >>=
        fun tf => inferSpineIO (pureFns cfg eager env) d tf []
          (Expr.app fx ax).getAppArgs) = .ok vres) :
    inferBodyIO cfg (CoreFns.ioView (pureFns cfg eager env)) env d (.app fx ax) = .ok vres := by
  obtain ⟨th, hth, H⟩ := bind_ok H
  have hP := inferSpineIO_sound (Expr.app fx ax).getAppArgs
    (Expr.app fx ax).getAppFn th vres hth H
  rwa [Expr.mkAppN_getApp, inferTypeIO_unfold] at hP

end InferIOSnoc

end ConLeche
