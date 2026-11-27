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
`whnfCoreStepW` the cached walk simulates, and the
continuation-passing `whnfApp`/`betaPeel`/`whnfCoreStepM` they equal
followed by `WhnfStep.run` (`whnfApp_run`, …), generic over the core
record like every helper — and proves the **soundness of the loop
against the chained spec**: a step at the pure knot, continued
by `whnfCore`, is reproduced by the original one-argument-at-a-time
`whnfCoreBody` recursion (`whnfApp_sound`,
`whnfCore_of_stepW_cont`, `whnfCore_of_stepW_done`).  The cached walk
(`ConLeche/Verify/Cached/DiscC4`) composes its simulation of each step
with these theorems, so the `Expr`-level specification — and
everything above it — is unchanged.

Key steps:

* `appStep` — the app clause's continuation after the function's
  whnf (`whnfCoreBody_app` re-expresses the body's app case with it);
* `whnfApp_snoc`/`betaPeel_snoc` — peeling the *last* argument off a
  loop run yields a loop run of the prefix followed by one `appStep`
  (the fold decomposition; bulk substitutions split by
  `Expr.instantiateList_cons`);
* `whnfApp_sound` — induction over the spine with the snoc
  decomposition, each step glued by the knot's unfolding equation.
-/

set_option linter.unusedSimpArgs false

namespace ConLeche

variable {mode : CheckMode} {eager : Bool}
variable {mi : CheckMode}

open Expr

variable {m : Type → Type} [Monad m] [MonadExceptOf CheckError m]

/-- The continuation of `whnfCoreBody`'s app case after the function
part's head normalization: uniform beta on a lambda, iota otherwise. -/
def appStep (mode : CheckMode) (r : CoreFns m) (env : Env) (depth : Nat)
    (k : Expr → m Expr) (w a : Expr) : m Expr :=
  match w with
  | .lam _ body => k (body.instantiate1 a)
  | f' => do
    match ← iotaRec mode r env depth (.app f' a) with
    | some e'' => k e''
    | none => pure (.app f' a)

/-- `whnfCoreBody`'s app case is one head normalization followed by
`appStep`. -/
theorem whnfCoreBody_app (r : CoreFns m) (env : Env) (c : Bool) (depth : Nat)
    (f a : Expr) :
    whnfCoreBody mode r env c depth (.app f a)
      = r.whnfCore c depth f >>= fun w =>
          appStep mode r env depth (r.whnfCore c depth) w a := by rfl

mutual

/-- Pure mirror of the cached bulk-beta loop `whnfAppI`: consume the
spine against the whnf'd head. -/
@[expose] def whnfApp (mode : CheckMode) (r : CoreFns m) (env : Env) (depth : Nat)
    (k : Expr → m Expr) :
    Expr → List Expr → m Expr
  | v, [] => pure v
  | v, a :: rest =>
    match v with
    | .lam _ body => betaPeel mode r env depth k body [a] rest
    | v => do
      match ← iotaRec mode r env depth (.app v a) with
      | some e'' => k (Expr.mkAppN e'' rest)
      | none => whnfApp mode r env depth k (.app v a) rest
termination_by _ args => (args.length, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp; done)
    | (apply Prod.Lex.right' <;> simp)

/-- Pure mirror of the cached peel loop `betaPeelI`: `t` is the raw
lambda body after the binders consumed so far, `acc` their arguments
(innermost first; the cached loop reads them in place, as a range of
its spine array). -/
def betaPeel (mode : CheckMode) (r : CoreFns m) (env : Env) (depth : Nat)
    (k : Expr → m Expr) :
    Expr → List Expr → List Expr → m Expr
  | t, acc, [] => k (t.instantiateList acc)
  | t, acc, a :: rest =>
    match t with
    | .lam _ body => betaPeel mode r env depth k body (a :: acc) rest
    | t => k (Expr.mkAppN (t.instantiateList acc) (a :: rest))
termination_by _ _ args => (args.length, 1)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp; done)
    | (apply Prod.Lex.right' <;> simp)

end

/-- The iota arm of `whnfApp` (the loop body for a non-lambda head),
as a standalone computation: `whnfApp_ne_lam` identifies the loop with
it, giving every downstream proof a single equation instead of nine
head shapes. -/
@[expose] def whnfAppIota (mode : CheckMode) (r : CoreFns m) (env : Env) (depth : Nat)
    (k : Expr → m Expr) (v a : Expr) (rest : List Expr) : m Expr := do
  match ← iotaRec mode r env depth (.app v a) with
  | some e'' => k (Expr.mkAppN e'' rest)
  | none => whnfApp mode r env depth k (.app v a) rest

/-- The lambda arm of `whnfApp` (first binder of the peel), as a
standalone computation. -/
@[expose] def whnfAppLam (mode : CheckMode) (r : CoreFns m) (env : Env) (depth : Nat)
    (k : Expr → m Expr)
    (body : Expr) (a : Expr)
    (rest : List Expr) : m Expr :=
  betaPeel mode r env depth k body [a] rest

theorem whnfApp_nil (r : CoreFns m) (env : Env) (depth : Nat)
    (k : Expr → m Expr) (v : Expr) :
    whnfApp mode r env depth k v [] = pure v := by
  rw [whnfApp]

theorem whnfApp_lam (r : CoreFns m) (env : Env) (depth : Nat)
    (k : Expr → m Expr)
    (ty body : Expr) (a : Expr)
    (rest : List Expr) :
    whnfApp mode r env depth k (.lam ty body) (a :: rest)
      = whnfAppLam mode r env depth k body a rest := by
  rw [whnfApp, whnfAppLam]

theorem whnfApp_ne_lam (r : CoreFns m) (env : Env) (depth : Nat)
    (k : Expr → m Expr)
    {v : Expr} (hv : ∀ ty body, v ≠ .lam ty body)
    (a : Expr) (rest : List Expr) :
    whnfApp mode r env depth k v (a :: rest)
      = whnfAppIota mode r env depth k v a rest := by
  cases v with
  | lam ty body => exact absurd rfl (hv ty body)
  | _ => rw [whnfApp, whnfAppIota] <;> exact fun _ _ h => nomatch h

/-- The non-lambda arm of `betaPeel` for a raw body that is not a
lambda: substitute and continue with the rest of the spine. -/
theorem betaPeel_ne_lam (r : CoreFns m) (env : Env) (depth : Nat)
    (k : Expr → m Expr)
    {t : Expr} (ht : ∀ ty body, t ≠ .lam ty body)
    (acc : List Expr) (a : Expr) (rest : List Expr) :
    betaPeel mode r env depth k t acc (a :: rest)
      = k (Expr.mkAppN (t.instantiateList acc) (a :: rest)) := by
  cases t with
  | lam ty body => exact absurd rfl (ht ty body)
  | _ => rw [betaPeel] <;> exact fun _ _ h => nomatch h

theorem betaPeel_nil (r : CoreFns m) (env : Env) (depth : Nat)
    (k : Expr → m Expr) (t : Expr) (acc : List Expr) :
    betaPeel mode r env depth k t acc [] = k (t.instantiateList acc) := by
  rw [betaPeel]

/-- The lambda arm of `betaPeel` (peel one more binder). -/
@[expose] def betaPeelLam (mode : CheckMode) (r : CoreFns m) (env : Env) (depth : Nat)
    (k : Expr → m Expr)
    (body : Expr) (acc : List Expr)
    (a : Expr) (rest : List Expr) : m Expr :=
  betaPeel mode r env depth k body (a :: acc) rest

theorem betaPeel_lam (r : CoreFns m) (env : Env) (depth : Nat)
    (k : Expr → m Expr)
    (ty body : Expr) (acc : List Expr)
    (a : Expr) (rest : List Expr) :
    betaPeel mode r env depth k (.lam ty body) acc (a :: rest)
      = betaPeelLam mode r env depth k body acc a rest := by
  rw [betaPeel, betaPeelLam]

/-! ## The step-returning mirrors (task #342 R2)

The cached loop (`whnfAppI`/`betaPeelI`/`whnfCoreStepI`) does not call
its continuation: it *returns* it (`WhnfStep.cont`), so that every
reduction step is the loop's own tail call.  `whnfAppW`/`betaPeelW`/
`whnfCoreStepW` are its pure mirrors; `whnfApp_run` and friends below
identify each with the continuation-passing mirror above followed by
`WhnfStep.run`, which is where the soundness argument lives. -/

/-- Continue a step's outcome with the continuation `k`. -/
@[expose] def WhnfStep.run (k : Expr → m Expr) : WhnfStep → m Expr
  | .done v => pure v
  | .cont e => k e

mutual

/-- Pure mirror of the cached `whnfAppI`. -/
@[expose] def whnfAppW (mode : CheckMode) (r : CoreFns m) (env : Env) (depth : Nat) :
    Expr → List Expr → m WhnfStep
  | v, [] => pure (.done v)
  | v, a :: rest =>
    match v with
    | .lam _ body => betaPeelW mode r env depth body [a] rest
    | v => do
      match ← iotaRec mode r env depth (.app v a) with
      | some e'' => pure (.cont (Expr.mkAppN e'' rest))
      | none => whnfAppW mode r env depth (.app v a) rest
termination_by _ args => (args.length, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp; done)
    | (apply Prod.Lex.right' <;> simp)

/-- Pure mirror of the cached `betaPeelI`. -/
@[expose] def betaPeelW (mode : CheckMode) (r : CoreFns m) (env : Env) (depth : Nat) :
    Expr → List Expr → List Expr → m WhnfStep
  | t, acc, [] => pure (.cont (t.instantiateList acc))
  | t, acc, a :: rest =>
    match t with
    | .lam _ body => betaPeelW mode r env depth body (a :: acc) rest
    | t => pure (.cont (Expr.mkAppN (t.instantiateList acc) (a :: rest)))
termination_by _ _ args => (args.length, 1)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp; done)
    | (apply Prod.Lex.right' <;> simp)

end

theorem whnfAppW_nil (r : CoreFns m) (env : Env) (depth : Nat) (v : Expr) :
    whnfAppW mode r env depth v [] = pure (.done v) := by
  rw [whnfAppW]

theorem whnfAppW_lam (r : CoreFns m) (env : Env) (depth : Nat)
    (ty body : Expr) (a : Expr) (rest : List Expr) :
    whnfAppW mode r env depth (.lam ty body) (a :: rest)
      = betaPeelW mode r env depth body [a] rest := by
  rw [whnfAppW]

theorem whnfAppW_ne_lam (r : CoreFns m) (env : Env) (depth : Nat)
    {v : Expr} (hv : ∀ ty body, v ≠ .lam ty body)
    (a : Expr) (rest : List Expr) :
    whnfAppW mode r env depth v (a :: rest)
      = (do
          match ← iotaRec mode r env depth (.app v a) with
          | some e'' => pure (.cont (Expr.mkAppN e'' rest))
          | none => whnfAppW mode r env depth (.app v a) rest) := by
  cases v with
  | lam ty body => exact absurd rfl (hv ty body)
  | _ => rw [whnfAppW] <;> exact fun _ _ h => nomatch h

theorem betaPeelW_nil (r : CoreFns m) (env : Env) (depth : Nat)
    (t : Expr) (acc : List Expr) :
    betaPeelW mode r env depth t acc [] = pure (.cont (t.instantiateList acc)) := by
  rw [betaPeelW]

theorem betaPeelW_lam (r : CoreFns m) (env : Env) (depth : Nat)
    (ty body : Expr) (acc : List Expr) (a : Expr) (rest : List Expr) :
    betaPeelW mode r env depth (.lam ty body) acc (a :: rest)
      = betaPeelW mode r env depth body (a :: acc) rest := by
  rw [betaPeelW]

theorem betaPeelW_ne_lam (r : CoreFns m) (env : Env) (depth : Nat)
    {t : Expr} (ht : ∀ ty body, t ≠ .lam ty body)
    (acc : List Expr) (a : Expr) (rest : List Expr) :
    betaPeelW mode r env depth t acc (a :: rest)
      = pure (.cont (Expr.mkAppN (t.instantiateList acc) (a :: rest))) := by
  cases t with
  | lam ty body => exact absurd rfl (ht ty body)
  | _ => rw [betaPeelW] <;> exact fun _ _ h => nomatch h

/-! ## The head-normalization step mirror (task #106)

The cached `whnfCoreStepI`/`whnfCoreLoopI` run beta, iota and
projection steps as *iteration* on their own step budget instead of
chaining them through the knot.  These are the pure `Expr`-level
mirrors of one step; `ConLeche/Verify/Cached/DiscC4.lean` simulates the
cached step against them, and `whnfCore_of_stepW_cont` /
`whnfCore_of_stepW_done` below carry a step's outcome to the chained
specification `whnfCoreBody` — so the specification (and everything
above it) is unchanged. -/

/-- Pure mirror of `whnfCoreStepI`: one head-normalization step with
the loop's continuation `k` abstracted. -/
@[expose] def whnfCoreStepM (mode : CheckMode) (r : CoreFns m) (env : Env) (cheap : Bool)
    (depth : Nat) (k : Expr → m Expr) : Expr → m Expr
  | .sort u => pure (.sort u)
  | .fvar idx ty => pure (.fvar idx ty)
  | .forallE ty body => pure (.forallE ty body)
  | .lam ty body => pure (.lam ty body)
  | .const n us => pure (.const n us)
  | .lit l => pure (.lit l)
  | .app f a =>
    r.whnfCore cheap depth (Expr.app f a).getAppFn >>= fun v =>
      whnfApp mode r env depth k v (Expr.app f a).getAppArgs
  | .proj sn i pe => do
    let c ← if cheap then r.whnfCore true depth pe else r.whnf depth pe
    match ← reduceProjCore mode r env depth sn i c with
    | some m' => k m'
    | none => pure (.proj sn i pe)
  | .letE _ v b => k (b.instantiate1 v)
  | .bvar _ => throw (.notImplemented "whnf beyond the supported fragment")

/-- Pure mirror of `whnfCoreStepI`: one head-normalization step,
returning the head normal form or the term to continue with. -/
@[expose] def whnfCoreStepW (mode : CheckMode) (r : CoreFns m) (env : Env) (cheap : Bool)
    (depth : Nat) : Expr → m WhnfStep
  | .sort u => pure (.done (.sort u))
  | .fvar idx ty => pure (.done (.fvar idx ty))
  | .forallE ty body => pure (.done (.forallE ty body))
  | .lam ty body => pure (.done (.lam ty body))
  | .const n us => pure (.done (.const n us))
  | .lit l => pure (.done (.lit l))
  | .app f a =>
    r.whnfCore cheap depth (Expr.app f a).getAppFn >>= fun v =>
      whnfAppW mode r env depth v (Expr.app f a).getAppArgs
  | .proj sn i pe => do
    let c ← if cheap then r.whnfCore true depth pe else r.whnf depth pe
    match ← reduceProjCore mode r env depth sn i c with
    | some m' => pure (.cont m')
    | none => pure (.done (.proj sn i pe))
  | .letE _ v b => pure (.cont (b.instantiate1 v))
  | .bvar _ => throw (.notImplemented "whnf beyond the supported fragment")

/-! ## The snoc decomposition -/

section Snoc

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
    whnfCore mode eager env d (.lam ty body) c = .ok (.lam ty body) := by
  rw [whnfCore_unfold]; rfl

/-- The chained `whnfCore` of an application splits into the head
normalization of its function part and one `appStep` (the spec's own
app clause). -/
theorem whnfCore_app_split {d : Nat} {X a vres : Expr}
    (H : whnfCore mode eager env d (.app X a) c = .ok vres) :
    ∃ w, whnfCore mode eager env d X c = .ok w ∧
      appStep mode (pureFns mode eager env) env d (fun x => whnfCore mode eager env d x c) w a
        = .ok vres := by
  rw [whnfCore_unfold, whnfCoreBody_app] at H
  exact bind_ok H

mutual

theorem whnfApp_snoc {d : Nat} :
    ∀ (xs : List Expr) (v a : Expr) (vres : Expr),
      whnfApp mode (pureFns mode eager env) env d (fun x => whnfCore mode eager env d x c) v
          (xs ++ [a])
          = .ok vres →
      ∃ w,
        whnfApp mode (pureFns mode eager env) env d (fun x => whnfCore mode eager env d x c)
            v xs = .ok w ∧
        appStep mode (pureFns mode eager env) env d (fun x => whnfCore mode eager env d x c)
            w a = .ok vres
  | [], v, a, vres => by
    intro H
    rw [List.nil_append] at H
    by_cases hlam : ∃ ty body, v = Expr.lam ty body
    · obtain ⟨ty, body, rfl⟩ := hlam
      rw [whnfApp_lam] at H
      unfold whnfAppLam at H
      refine ⟨_, by rw [whnfApp_nil]; rfl, ?_⟩
      unfold appStep
      dsimp only
      rw [betaPeel_nil, instList_single] at H
      exact H
    · have hv : ∀ ty body, v ≠ Expr.lam ty body :=
        fun ty b hh => hlam ⟨ty, b, hh⟩
      rw [whnfApp_ne_lam _ _ _ _ hv] at H
      unfold whnfAppIota at H
      obtain ⟨o, ho, H⟩ := bind_ok H
      refine ⟨v, by rw [whnfApp_nil]; rfl, ?_⟩
      cases v with
      | lam ty body => exact absurd rfl (hv ty body)
      | _ =>
        unfold appStep
        dsimp only
        rw [ho, ok_bind]
        cases o with
        | some e'' => exact H
        | none =>
          rw [whnfApp_nil] at H
          injection H with h
          subst h
          rfl
  | x :: xs', v, a, vres => by
    intro H
    rw [List.cons_append] at H
    by_cases hlam : ∃ ty body, v = Expr.lam ty body
    · obtain ⟨ty, body, rfl⟩ := hlam
      rw [whnfApp_lam] at H
      unfold whnfAppLam at H
      obtain ⟨w, hw, hstep⟩ := betaPeel_snoc xs' body [x] a vres H
      refine ⟨w, ?_, hstep⟩
      rw [whnfApp_lam]
      unfold whnfAppLam
      exact hw
    · have hv : ∀ ty body, v ≠ Expr.lam ty body :=
        fun ty b hh => hlam ⟨ty, b, hh⟩
      rw [whnfApp_ne_lam _ _ _ _ hv] at H
      unfold whnfAppIota at H
      obtain ⟨o, ho, H⟩ := bind_ok H
      cases o with
      | some e'' =>
        -- the ι reduct continues with the whole rest of the spine: split
        -- its last argument off by the chained app clause
        dsimp only at H
        rw [Expr.mkAppN_append_one] at H
        obtain ⟨w, hw, hstep⟩ := whnfCore_app_split H
        refine ⟨w, ?_, hstep⟩
        rw [whnfApp_ne_lam _ _ _ _ hv]
        unfold whnfAppIota
        rw [ho, ok_bind]
        exact hw
      | none =>
        obtain ⟨w, hw, hstep⟩ := whnfApp_snoc xs' (.app v x) a vres H
        refine ⟨w, ?_, hstep⟩
        rw [whnfApp_ne_lam _ _ _ _ hv]
        unfold whnfAppIota
        rw [ho, ok_bind]
        exact hw
termination_by xs => (xs.length, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp; done)
    | (apply Prod.Lex.right' <;> simp)

theorem betaPeel_snoc {d : Nat} :
    ∀ (xs : List Expr) (t : Expr) (acc : List Expr) (a : Expr) (vres : Expr),
      betaPeel mode (pureFns mode eager env) env d (fun x => whnfCore mode eager env d x c) t
          acc (xs ++ [a])
          = .ok vres →
      ∃ w,
        betaPeel mode (pureFns mode eager env) env d (fun x => whnfCore mode eager env d x c)
            t acc xs
          = .ok w ∧
        appStep mode (pureFns mode eager env) env d (fun x => whnfCore mode eager env d x c)
            w a = .ok vres
  | [], t, acc, a, vres => by
    intro H
    rw [List.nil_append] at H
    by_cases hlam : ∃ ty body, t = Expr.lam ty body
    · obtain ⟨ty, body, rfl⟩ := hlam
      rw [betaPeel_lam] at H
      unfold betaPeelLam at H
      have hid : betaPeel mode (pureFns mode eager env) env d
          (fun x => whnfCore mode eager env d x c) (Expr.lam ty body) acc []
          = .ok (.lam (ty.instantiateList acc)
              (body.instantiateList acc 1)) := by
        rw [betaPeel_nil, instList_lam]
        exact whnfCore_lam d _ _
      refine ⟨_, hid, ?_⟩
      unfold appStep
      dsimp only
      rw [betaPeel_nil] at H
      rw [← instList_cons0]
      exact H
    · have ht : ∀ ty body, t ≠ Expr.lam ty body :=
        fun ty b hh => hlam ⟨ty, b, hh⟩
      rw [betaPeel_ne_lam _ _ _ _ ht] at H
      rw [show [a] = ([] : List Expr) ++ [a] from rfl, Expr.mkAppN_append_one] at H
      obtain ⟨w, hw, hstep⟩ := whnfCore_app_split H
      exact ⟨w, by rw [betaPeel_nil]; exact hw, hstep⟩
  | x :: xs', t, acc, a, vres => by
    intro H
    rw [List.cons_append] at H
    by_cases hlam : ∃ ty body, t = Expr.lam ty body
    · obtain ⟨ty, body, rfl⟩ := hlam
      rw [betaPeel_lam] at H
      unfold betaPeelLam at H
      obtain ⟨w, hw, hstep⟩ := betaPeel_snoc xs' body (x :: acc) a vres H
      refine ⟨w, ?_, hstep⟩
      rw [betaPeel_lam]
      unfold betaPeelLam
      exact hw
    · have ht : ∀ ty body, t ≠ Expr.lam ty body :=
        fun ty b hh => hlam ⟨ty, b, hh⟩
      rw [betaPeel_ne_lam _ _ _ _ ht] at H
      rw [← List.cons_append, Expr.mkAppN_append_one] at H
      obtain ⟨w, hw, hstep⟩ := whnfCore_app_split H
      exact ⟨w, by rw [betaPeel_ne_lam _ _ _ _ ht]; exact hw, hstep⟩
termination_by xs => (xs.length, 1)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp; done)
    | (apply Prod.Lex.right' <;> simp)

end

end Snoc

/-! ## Soundness of the loop against the chained body -/

section Sound

variable {env : Env} {c : Bool}

private theorem whnfApp_sound_rev {d : Nat} :
    ∀ (rxs : List Expr) (h vh vres : Expr),
      whnfCore mode eager env d h c = .ok vh →
      whnfApp mode (pureFns mode eager env) env d (fun x => whnfCore mode eager env d x c) vh
          rxs.reverse
          = .ok vres →
      whnfCore mode eager env d (Expr.mkAppN h rxs.reverse) c = .ok vres
  | [], h, vh, vres => by
    intro hh H
    rw [List.reverse_nil, whnfApp_nil] at H
    injection H with h1
    subst h1
    exact hh
  | r :: rrs, h, vh, vres => by
    intro hh H
    rw [List.reverse_cons] at H
    obtain ⟨w, hw, hstep⟩ := whnfApp_snoc rrs.reverse vh r vres H
    have hP := whnfApp_sound_rev rrs h vh w hh hw
    rw [List.reverse_cons, Expr.mkAppN_append_one, whnfCore_unfold,
      whnfCoreBody_app, whnfCore_def, hP, ok_bind]
    exact hstep

/-- A successful loop run over a normalized head is reproduced by the
chained `whnfCore` recursion on the whole application. -/
theorem whnfApp_sound {d : Nat} (xs : List Expr) (h vh vres : Expr)
    (hh : whnfCore mode eager env d h c = .ok vh)
    (H : whnfApp mode (pureFns mode eager env) env d (fun x => whnfCore mode eager env d x c)
        vh xs
      = .ok vres) :
    whnfCore mode eager env d (Expr.mkAppN h xs) c = .ok vres := by
  have hx : xs.reverse.reverse = xs := List.reverse_reverse xs
  have := whnfApp_sound_rev (d := d) xs.reverse h vh vres hh
    (by rw [hx]; exact H)
  rwa [hx] at this

/-! ### From a step to the chained `whnfCore`

A step run continued by `whnfCore` itself is reproduced by the chained
specification body `whnfCoreBody`; the `snoc`/`sound` machinery above
reduces the app arm to it.  This is what lets the cached loop (task
#106) run its reduction chain on its own step budget while the
specification stays chained. -/

/-- One loop *step*, continued by `whnfCore`, is reproduced by the
chained specification body `whnfCoreBody`. -/
theorem whnfCoreStepM_sound {d : Nat} {e res : Expr}
    (H : whnfCoreStepM mode (pureFns mode eager env) env c d
      (fun x => whnfCore mode eager env d x c) e = .ok res) :
    whnfCoreBody mode (pureFns mode eager env) env c d e = .ok res := by
  cases e with
  | bvar j => exact absurd H (by simp [whnfCoreStepM])
  | sort u => exact H
  | fvar idx ty => exact H
  | const nm us => exact H
  | lit l => exact H
  | lam ty bd => exact H
  | forallE ty bd => exact H
  | letE ty v bd =>
    -- ζ: the body at the value
    simp only [whnfCoreStepM] at H
    simp only [whnfCoreBody, whnfCore_def]; exact H
  | app f a =>
    simp only [whnfCoreStepM] at H
    obtain ⟨vh, hvh, H⟩ := bind_ok H
    have hQ := whnfApp_sound (Expr.app f a).getAppArgs (Expr.app f a).getAppFn vh res hvh H
    rwa [Expr.mkAppN_getApp, whnfCore_unfold] at hQ
  | proj sn i pe =>
    cases c with
    | false =>
      simp only [whnfCoreStepM, Bool.false_eq_true, ↓reduceIte] at H
      obtain ⟨w, hw, H⟩ := bind_ok H
      obtain ⟨o, ho, H⟩ := bind_ok H
      simp only [whnfCoreBody, Bool.false_eq_true, ↓reduceIte]
      rw [hw, ok_bind, ho, ok_bind]
      exact H
    | true =>
      simp only [whnfCoreStepM, ↓reduceIte] at H
      obtain ⟨w, hw, H⟩ := bind_ok H
      obtain ⟨o, ho, H⟩ := bind_ok H
      simp only [whnfCoreBody, ↓reduceIte]
      rw [hw, ok_bind, ho, ok_bind]
      exact H

/-! ### The step-returning mirrors are the continuation-passing ones

Every continuation call of `whnfApp`/`betaPeel`/`whnfCoreStepM` is a
tail call, so each is its step-returning mirror followed by
`WhnfStep.run` (task #342 R2). -/

mutual

theorem whnfApp_run {d : Nat} (kF : Expr → CheckM Expr) :
    ∀ (xs : List Expr) (v : Expr),
      whnfApp mode (pureFns mode eager env) env d kF v xs
        = whnfAppW mode (pureFns mode eager env) env d v xs >>= WhnfStep.run kF
  | [], v => by rw [whnfApp_nil, whnfAppW_nil]; rfl
  | a :: rest, v => by
    by_cases hlam : ∃ ty body, v = Expr.lam ty body
    · obtain ⟨ty, body, rfl⟩ := hlam
      rw [whnfApp_lam, whnfAppW_lam]
      unfold whnfAppLam
      exact betaPeel_run kF rest body [a]
    · have hv : ∀ ty body, v ≠ Expr.lam ty body :=
        fun ty b hh => hlam ⟨ty, b, hh⟩
      rw [whnfApp_ne_lam _ _ _ _ hv, whnfAppW_ne_lam _ _ _ hv]
      unfold whnfAppIota
      cases ho : iotaRec mode (pureFns mode eager env) env d (.app v a) with
      | error err => rfl
      | ok o =>
        cases o with
        | some e'' => rfl
        | none => exact whnfApp_run kF rest (.app v a)
termination_by xs => (xs.length, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp; done)
    | (apply Prod.Lex.right' <;> simp)

theorem betaPeel_run {d : Nat} (kF : Expr → CheckM Expr) :
    ∀ (xs : List Expr) (t : Expr) (acc : List Expr),
      betaPeel mode (pureFns mode eager env) env d kF t acc xs
        = betaPeelW mode (pureFns mode eager env) env d t acc xs >>= WhnfStep.run kF
  | [], t, acc => by rw [betaPeel_nil, betaPeelW_nil]; rfl
  | a :: rest, t, acc => by
    by_cases hlam : ∃ ty body, t = Expr.lam ty body
    · obtain ⟨ty, body, rfl⟩ := hlam
      rw [betaPeel_lam, betaPeelW_lam]
      unfold betaPeelLam
      exact betaPeel_run kF rest body (a :: acc)
    · have ht : ∀ ty body, t ≠ Expr.lam ty body :=
        fun ty b hh => hlam ⟨ty, b, hh⟩
      rw [betaPeel_ne_lam _ _ _ _ ht, betaPeelW_ne_lam _ _ _ ht]
      rfl
termination_by xs => (xs.length, 1)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp; done)
    | (apply Prod.Lex.right' <;> simp)

end

theorem whnfCoreStepM_run {d : Nat} (kF : Expr → CheckM Expr) (e : Expr) :
    whnfCoreStepM mode (pureFns mode eager env) env c d kF e
      = whnfCoreStepW mode (pureFns mode eager env) env c d e >>= WhnfStep.run kF := by
  cases e with
  | app f a =>
    simp only [whnfCoreStepM, whnfCoreStepW]
    cases h : (pureFns mode eager env).whnfCore c d (Expr.app f a).getAppFn with
    | error err => rfl
    | ok vh => exact whnfApp_run kF _ vh
  | proj sn i pe =>
    cases c with
    | false =>
      simp only [whnfCoreStepM, whnfCoreStepW, Bool.false_eq_true, ↓reduceIte]
      cases hw : (pureFns mode eager env).whnf d pe with
      | error err => rfl
      | ok w =>
        simp only [Bind.bind, Except.bind]
        cases ho : reduceProjCore mode (pureFns mode eager env) env d sn i w with
        | error err => rfl
        | ok o => cases o <;> rfl
    | true =>
      simp only [whnfCoreStepM, whnfCoreStepW, ↓reduceIte]
      cases hw : (pureFns mode eager env).whnfCore true d pe with
      | error err => rfl
      | ok w =>
        simp only [Bind.bind, Except.bind]
        cases ho : reduceProjCore mode (pureFns mode eager env) env d sn i w with
        | error err => rfl
        | ok o => cases o <;> rfl
  | _ => rfl

/-- **A step that continues** (the cached loop's `.cont`): the chained
`whnfCore` of the term answers what it answers on the continuation.  The
step at the knot record, followed by `whnfCore` itself, is reproduced by
`whnfCoreBody` (`whnfCoreStepM_sound`).  The cached walk composes the
steps it takes with this, a memo hit included, so the specification
never sees the loop. -/
theorem whnfCore_of_stepW_cont {d : Nat} {e e' v : Expr}
    (hs : whnfCoreStepW mode (pureFns mode eager env) env c d e = .ok (.cont e'))
    (hk : whnfCore mode eager env d e' c = .ok v) :
    whnfCore mode eager env d e c = .ok v := by
  have H : whnfCoreStepM mode (pureFns mode eager env) env c d
      (fun x => whnfCore mode eager env d x c) e = .ok v := by
    rw [whnfCoreStepM_run, hs]; exact hk
  rw [whnfCore_unfold]
  exact whnfCoreStepM_sound H

/-- **A step that answers** (the cached loop's `.done`): its answer is the
chained `whnfCore`'s. -/
theorem whnfCore_of_stepW_done {d : Nat} {e v : Expr}
    (hs : whnfCoreStepW mode (pureFns mode eager env) env c d e = .ok (.done v)) :
    whnfCore mode eager env d e c = .ok v := by
  have H : whnfCoreStepM mode (pureFns mode eager env) env c d
      (fun x => whnfCore mode eager env d x c) e = .ok v := by
    rw [whnfCoreStepM_run, hs]; rfl
  rw [whnfCore_unfold]
  exact whnfCoreStepM_sound H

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
def inferStep (r : CoreFns m) (depth : Nat) (tf a : Expr) : m Expr := do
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
    inferBody (pureFns mode eager env) env depth (.app f a)
      = (pureFns mode eager env).infer depth f >>= fun tf =>
          inferStep (pureFns mode eager env) depth tf a := by rfl

/-- Pure mirror of the cached inference spine loop `inferSpineI`:
`ty` is the raw Π-telescope after the binders consumed so far, `acc`
their arguments (innermost first). -/
@[expose] def inferSpine (r : CoreFns m) (depth : Nat) :
    Expr → List Expr → List Expr → m Expr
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
@[expose] def inferSpinePi (r : CoreFns m) (depth : Nat) (dom body : Expr)
    (acc : List Expr) (a : Expr) (rest : List Expr) :
    m Expr := do
  let ta ← r.infer depth a
  unless ← defeqArg r depth a ta (dom.instantiateList acc) do
    throw (.invalid "application type mismatch")
  inferSpine r depth body (a :: acc) rest

/-- The normalize-and-retry arm of `inferSpine`. -/
@[expose] def inferSpineWhnf (r : CoreFns m) (depth : Nat) (ty : Expr)
    (acc : List Expr) (a : Expr) (rest : List Expr) : m Expr := do
  match ← r.whnf depth (ty.instantiateList acc) with
  | .forallE dom body => do
    let ta ← r.infer depth a
    unless ← defeqArg r depth a ta dom do
      throw (.invalid "application type mismatch")
    inferSpine r depth body [a] rest
  | _ => throw (.invalid "function expected")

theorem inferSpine_nil (r : CoreFns m) (depth : Nat) (ty : Expr)
    (acc : List Expr) :
    inferSpine r depth ty acc [] = pure (ty.instantiateList acc) := by
  rw [inferSpine]

theorem inferSpine_pi (r : CoreFns m) (depth : Nat)
    (dom body : Expr) (acc : List Expr) (a : Expr)
    (rest : List Expr) :
    inferSpine r depth (.forallE dom body) acc (a :: rest)
      = inferSpinePi r depth dom body acc a rest := by
  rw [inferSpine, inferSpinePi]

theorem inferSpine_ne_pi (r : CoreFns m) (depth : Nat) {ty : Expr}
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
    whnf mode eager env d (.forallE t b) = .ok (.forallE t b) := by
  -- one iteration of the reduction loop suffices (task #106: the step
  -- budget is `irreducible`, so peel it with its positivity witness)
  obtain ⟨k, hk⟩ := whnfLoopFuel_succ
  rw [whnf_unfold]
  show whnfLoop (pureFns mode eager env) env d whnfLoopFuel _ = _
  rw [hk]
  show whnfStep (pureFns mode eager env) env d _ (.forallE t b) = _
  unfold whnfStep
  rw [whnfCore_def, whnfCore_unfold]
  rfl

theorem inferSpine_snoc {d : Nat} :
    ∀ (xs : List Expr) (ty : Expr) (acc : List Expr) (a : Expr) (vres : Expr),
      inferSpine (pureFns mode eager env) d ty acc (xs ++ [a]) = .ok vres →
      ∃ w, inferSpine (pureFns mode eager env) d ty acc xs = .ok w ∧
        inferStep (pureFns mode eager env) d w a = .ok vres
  | [], ty, acc, a, vres => by
    intro H
    rw [List.nil_append] at H
    by_cases hpi : ∃ dom body, ty = Expr.forallE dom body
    · obtain ⟨dom, body, rfl⟩ := hpi
      rw [inferSpine_pi] at H
      unfold inferSpinePi at H
      obtain ⟨ta, hta, H⟩ := bind_ok H
      obtain ⟨b, hb, H⟩ := bind_ok H
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at H
        exact nomatch H
      | true =>
        simp only [↓reduceIte] at H
        rw [inferSpine_nil] at H
        injection H with h
        subst h
        refine ⟨_, by rw [inferSpine_nil]; rfl, ?_⟩
        unfold inferStep
        rw [instList_forallE, whnf_def, whnf_forallE, ok_bind]
        dsimp only
        rw [hta, ok_bind, hb, ok_bind]
        simp only [↓reduceIte]
        rw [← instList_cons0]
        rfl
    · have hty : ∀ dom body, ty ≠ Expr.forallE dom body :=
        fun dom b hh => hpi ⟨dom, b, hh⟩
      rw [inferSpine_ne_pi _ _ hty] at H
      unfold inferSpineWhnf at H
      obtain ⟨w₀, hw₀, H⟩ := bind_ok H
      refine ⟨ty.instantiateList acc, by rw [inferSpine_nil]; rfl, ?_⟩
      unfold inferStep
      rw [hw₀, ok_bind]
      cases w₀ with
      | forallE dom body =>
        dsimp only at H ⊢
        obtain ⟨ta, hta, H⟩ := bind_ok H
        obtain ⟨b, hb, H⟩ := bind_ok H
        rw [hta, ok_bind, hb, ok_bind]
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at H
          exact nomatch H
        | true =>
          simp only [↓reduceIte] at H ⊢
          rw [inferSpine_nil, instList_single] at H
          exact H
      | bvar i => exact nomatch H
      | fvar idx t => exact nomatch H
      | sort u => exact nomatch H
      | const nm us => exact nomatch H
      | app f' a' => exact nomatch H
      | lam t b => exact nomatch H
      | letE t v b => exact nomatch H
      | lit l => exact nomatch H
      | proj s i e => exact nomatch H
  | x :: xs', ty, acc, a, vres => by
    intro H
    rw [List.cons_append] at H
    by_cases hpi : ∃ dom body, ty = Expr.forallE dom body
    · obtain ⟨dom, body, rfl⟩ := hpi
      rw [inferSpine_pi] at H
      unfold inferSpinePi at H
      obtain ⟨ta, hta, H⟩ := bind_ok H
      obtain ⟨b, hb, H⟩ := bind_ok H
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at H
        exact nomatch H
      | true =>
        simp only [↓reduceIte] at H
        obtain ⟨w, hw, hstep⟩ := inferSpine_snoc xs' body (x :: acc) a vres H
        refine ⟨w, ?_, hstep⟩
        rw [inferSpine_pi]
        unfold inferSpinePi
        rw [hta, ok_bind, hb, ok_bind]
        simp only [↓reduceIte]
        exact hw
    · have hty : ∀ dom body, ty ≠ Expr.forallE dom body :=
        fun dom b hh => hpi ⟨dom, b, hh⟩
      rw [inferSpine_ne_pi _ _ hty] at H
      unfold inferSpineWhnf at H
      obtain ⟨w₀, hw₀, H⟩ := bind_ok H
      cases w₀ with
      | forallE dom body =>
        dsimp only at H
        obtain ⟨ta, hta, H⟩ := bind_ok H
        obtain ⟨b, hb, H⟩ := bind_ok H
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at H
          exact nomatch H
        | true =>
          simp only [↓reduceIte] at H
          obtain ⟨w, hw, hstep⟩ := inferSpine_snoc xs' body [x] a vres H
          refine ⟨w, ?_, hstep⟩
          rw [inferSpine_ne_pi _ _ hty]
          unfold inferSpineWhnf
          rw [hw₀, ok_bind]
          dsimp only
          rw [hta, ok_bind, hb, ok_bind]
          simp only [↓reduceIte]
          exact hw
      | bvar i => exact nomatch H
      | fvar idx t => exact nomatch H
      | sort u => exact nomatch H
      | const nm us => exact nomatch H
      | app f' a' => exact nomatch H
      | lam t b => exact nomatch H
      | letE t v b => exact nomatch H
      | lit l => exact nomatch H
      | proj s i e => exact nomatch H

private theorem inferSpine_sound_rev {d : Nat} :
    ∀ (rxs : List Expr) (h th vres : Expr),
      inferTypeCore mode eager env d h = .ok th →
      inferSpine (pureFns mode eager env) d th [] rxs.reverse = .ok vres →
      inferTypeCore mode eager env d (Expr.mkAppN h rxs.reverse) = .ok vres
  | [], h, th, vres => by
    intro hh H
    rw [List.reverse_nil, inferSpine_nil, Expr.instantiateList_nil] at H
    injection H with h1
    subst h1
    exact hh
  | r :: rrs, h, th, vres => by
    intro hh H
    rw [List.reverse_cons] at H
    obtain ⟨w, hw, hstep⟩ := inferSpine_snoc rrs.reverse th [] r vres H
    have hP := inferSpine_sound_rev rrs h th w hh hw
    rw [List.reverse_cons, Expr.mkAppN_append_one, inferTypeCore_unfold,
      inferBody_app_pure, infer_def, hP, ok_bind]
    exact hstep

/-- A successful inference-spine run over the head's inferred type is
reproduced by the chained inference on the whole application. -/
theorem inferSpine_sound {d : Nat} (xs : List Expr) (h th vres : Expr)
    (hh : inferTypeCore mode eager env d h = .ok th)
    (H : inferSpine (pureFns mode eager env) d th [] xs = .ok vres) :
    inferTypeCore mode eager env d (Expr.mkAppN h xs) = .ok vres := by
  have hx : xs.reverse.reverse = xs := List.reverse_reverse xs
  have := inferSpine_sound_rev (d := d) xs.reverse h th vres hh
    (by rw [hx]; exact H)
  rwa [hx] at this

/-- The bridge the cached walk uses. -/
theorem inferSpine_sound_body (d : Nat) (fx ax : Expr) (vres : Expr)
    (H : ((pureFns mode eager env).infer d (Expr.app fx ax).getAppFn >>=
        fun tf => inferSpine (pureFns mode eager env) d tf []
          (Expr.app fx ax).getAppArgs) = .ok vres) :
    inferBody (pureFns mode eager env) env d (.app fx ax) = .ok vres := by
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
`CoreFns.inferIO`), which is the io lane (`inferTypeIO_on`). -/

variable {m : Type → Type} [Monad m] [MonadExceptOf CheckError m]

/-- The io continuation of the application clause: the head's type
reduces to a `∀`, whose body at the argument is the result. -/
def inferStepIO (r : CoreFns m) (depth : Nat)
    (tf a : Expr) : m Expr := do
  match ← r.whnf depth tf with
  | .forallE _ body => pure (body.instantiate1 a)
  | _ => throw (.invalid "function expected")

/-- The io-grade spine mirror (the cached `inferSpineIOI`'s pure
twin): no argument is checked. -/
@[expose] def inferSpineIO (r : CoreFns m) (depth : Nat) :
    Expr → List Expr → List Expr → m Expr
  | ty, acc, [] => pure (ty.instantiateList acc)
  | ty, acc, a :: rest =>
    match ty with
    | .forallE _ body => inferSpineIO r depth body (a :: acc) rest
    | ty => do
      match ← r.whnf depth (ty.instantiateList acc) with
      | .forallE _ body => inferSpineIO r depth body [a] rest
      | _ => throw (.invalid "function expected")

/-- The syntactic-`∀` arm of `inferSpineIO`. -/
@[expose] def inferSpineIOPi (r : CoreFns m) (depth : Nat)
    (body : Expr) (acc : List Expr) (a : Expr)
    (rest : List Expr) : m Expr :=
  inferSpineIO r depth body (a :: acc) rest

/-- The normalize-and-retry arm of `inferSpineIO`. -/
@[expose] def inferSpineIOWhnf (r : CoreFns m) (depth : Nat)
    (ty : Expr) (acc : List Expr) (a : Expr) (rest : List Expr) :
    m Expr := do
  match ← r.whnf depth (ty.instantiateList acc) with
  | .forallE _ body => inferSpineIO r depth body [a] rest
  | _ => throw (.invalid "function expected")

theorem inferSpineIO_nil (r : CoreFns m) (depth : Nat)
    (ty : Expr) (acc : List Expr) :
    inferSpineIO r depth ty acc [] = pure (ty.instantiateList acc) := by
  rw [inferSpineIO]

theorem inferSpineIO_pi (r : CoreFns m) (depth : Nat)
    (dom body : Expr) (acc : List Expr)
    (a : Expr) (rest : List Expr) :
    inferSpineIO r depth (.forallE dom body) acc (a :: rest)
      = inferSpineIOPi r depth body acc a rest := by
  rw [inferSpineIO, inferSpineIOPi]

theorem inferSpineIO_ne_pi (r : CoreFns m) (depth : Nat)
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

variable {mode : CheckMode} {eager : Bool} {env : Env}

/-- The io inference body's app case over the io-grade view is one
io-slot inference followed by `inferStepIO` (stated at `CheckM`). -/
theorem inferBodyIO_app_pure (env : Env) (depth : Nat) (f a : Expr) :
    inferBodyIO (CoreFns.ioView (pureFns mode eager env)) env depth
        (.app f a)
      = (pureFns mode eager env).inferIO depth f >>= fun tf =>
          inferStepIO (CoreFns.ioView (pureFns mode eager env)) depth
            tf a := by rfl

/-- The io mirrors read only `whnf`, `inferIO` and `defeq`, none of
which the io-grade view touches, so the view is transparent to them. -/
theorem inferStepIO_ioView (d : Nat) (tf a : Expr) :
    inferStepIO (CoreFns.ioView (pureFns mode eager env)) d tf a
      = inferStepIO (pureFns mode eager env) d tf a := by rfl

theorem inferSpineIO_snoc {d : Nat} :
    ∀ (xs : List Expr) (ty : Expr) (acc : List Expr) (a : Expr) (vres : Expr),
      inferSpineIO (pureFns mode eager env) d ty acc (xs ++ [a]) = .ok vres →
      ∃ w, inferSpineIO (pureFns mode eager env) d ty acc xs = .ok w ∧
        inferStepIO (pureFns mode eager env) d w a = .ok vres
  | [], ty, acc, a, vres => by
    intro H
    rw [List.nil_append] at H
    by_cases hpi : ∃ dom body, ty = Expr.forallE dom body
    · obtain ⟨dom, body, rfl⟩ := hpi
      rw [inferSpineIO_pi] at H
      unfold inferSpineIOPi at H
      refine ⟨_, by rw [inferSpineIO_nil]; rfl, ?_⟩
      unfold inferStepIO
      rw [instList_forallE, whnf_def, whnf_forallE, ok_bind]
      dsimp only
      rw [inferSpineIO_nil] at H
      injection H with h1
      subst h1
      rw [← instList_cons0]
      rfl
    · have hty : ∀ dom body, ty ≠ Expr.forallE dom body :=
        fun dom b hh => hpi ⟨dom, b, hh⟩
      rw [inferSpineIO_ne_pi _ _ hty] at H
      unfold inferSpineIOWhnf at H
      obtain ⟨w₀, hw₀, H⟩ := bind_ok H
      refine ⟨ty.instantiateList acc, by rw [inferSpineIO_nil]; rfl, ?_⟩
      unfold inferStepIO
      rw [hw₀, ok_bind]
      cases w₀ with
      | forallE dom body =>
        dsimp only at H ⊢
        rw [inferSpineIO_nil, instList_single] at H
        exact H
      | bvar i => exact nomatch H
      | fvar idx t => exact nomatch H
      | sort u => exact nomatch H
      | const nm us => exact nomatch H
      | app f' a' => exact nomatch H
      | lam t b => exact nomatch H
      | letE t v b => exact nomatch H
      | lit l => exact nomatch H
      | proj s i e => exact nomatch H
  | x :: xs', ty, acc, a, vres => by
    intro H
    rw [List.cons_append] at H
    by_cases hpi : ∃ dom body, ty = Expr.forallE dom body
    · obtain ⟨dom, body, rfl⟩ := hpi
      rw [inferSpineIO_pi] at H
      unfold inferSpineIOPi at H
      obtain ⟨w, hw, hstep⟩ := inferSpineIO_snoc xs' body (x :: acc) a vres H
      refine ⟨w, ?_, hstep⟩
      rw [inferSpineIO_pi]
      unfold inferSpineIOPi
      exact hw
    · have hty : ∀ dom body, ty ≠ Expr.forallE dom body :=
        fun dom b hh => hpi ⟨dom, b, hh⟩
      rw [inferSpineIO_ne_pi _ _ hty] at H
      unfold inferSpineIOWhnf at H
      obtain ⟨w₀, hw₀, H⟩ := bind_ok H
      cases w₀ with
      | forallE dom body =>
        dsimp only at H
        obtain ⟨w, hw, hstep⟩ := inferSpineIO_snoc xs' body [x] a vres H
        refine ⟨w, ?_, hstep⟩
        rw [inferSpineIO_ne_pi _ _ hty]
        unfold inferSpineIOWhnf
        rw [hw₀, ok_bind]
        exact hw
      | bvar i => exact nomatch H
      | fvar idx t => exact nomatch H
      | sort u => exact nomatch H
      | const nm us => exact nomatch H
      | app f' a' => exact nomatch H
      | lam t b => exact nomatch H
      | letE t v b => exact nomatch H
      | lit l => exact nomatch H
      | proj s i e => exact nomatch H

private theorem inferSpineIO_sound_rev {d : Nat} :
    ∀ (rxs : List Expr) (h th vres : Expr),
      inferTypeIO mode eager env d h = .ok th →
      inferSpineIO (pureFns mode eager env) d th [] rxs.reverse
        = .ok vres →
      inferTypeIO mode eager env d (Expr.mkAppN h rxs.reverse) = .ok vres
  | [], h, th, vres => by
    intro hh H
    rw [List.reverse_nil, inferSpineIO_nil, Expr.instantiateList_nil] at H
    injection H with h1
    subst h1
    exact hh
  | r :: rrs, h, th, vres => by
    intro hh H
    rw [List.reverse_cons] at H
    obtain ⟨w, hw, hstep⟩ := inferSpineIO_snoc rrs.reverse th [] r vres H
    have hP := inferSpineIO_sound_rev rrs h th w hh hw
    rw [List.reverse_cons, Expr.mkAppN_append_one, inferTypeIO_unfold,
      inferBodyIO_app_pure, inferTypeIO_def, hP, ok_bind, inferStepIO_ioView]
    exact hstep

/-- A successful io-spine run over the head's io-inferred type is
reproduced by the chained io slot on the whole application. -/
theorem inferSpineIO_sound {d : Nat}
    (xs : List Expr) (h th vres : Expr)
    (hh : inferTypeIO mode eager env d h = .ok th)
    (H : inferSpineIO (pureFns mode eager env) d th [] xs = .ok vres) :
    inferTypeIO mode eager env d (Expr.mkAppN h xs) = .ok vres := by
  have hx : xs.reverse.reverse = xs := List.reverse_reverse xs
  have := inferSpineIO_sound_rev (d := d) xs.reverse h th vres hh
    (by rw [hx]; exact H)
  rwa [hx] at this

/-- The bridge the cached io walk uses. -/
theorem inferSpineIO_sound_body (d : Nat)
    (fx ax : Expr) (vres : Expr)
    (H : ((pureFns mode eager env).inferIO d (Expr.app fx ax).getAppFn >>=
        fun tf => inferSpineIO (pureFns mode eager env) d tf []
          (Expr.app fx ax).getAppArgs) = .ok vres) :
    inferBodyIO (CoreFns.ioView (pureFns mode eager env)) env d (.app fx ax) = .ok vres := by
  obtain ⟨th, hth, H⟩ := bind_ok H
  have hP := inferSpineIO_sound (Expr.app fx ax).getAppArgs
    (Expr.app fx ax).getAppFn th vres hth H
  rwa [Expr.mkAppN_getApp, inferTypeIO_unfold] at hP

end InferIOSnoc

end ConLeche
