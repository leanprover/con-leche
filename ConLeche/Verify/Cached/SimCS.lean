module

public import ConLeche.Verify.Cached.KnotC
public import ConLeche.Verify.Cached.Complete
import ConLeche.Kernel.CheckerBase
import ConLeche.Cached.CheckerC

public section

/-!
# Cached checker: the per-declaration faithfulness kit (task #163)

The cached core simulation (`CSOK`/`SimC`, `ConLeche/Verify/Cached/SimC.lean`, knotted in
`ConLeche/Verify/Cached/KnotC.lean`) is stated for *arbitrary* initial
states, so extending the cache lifetime from one entry call to one
declaration needs no new state invariant: this file provides the shared
entry points' triples (`opI_spec`, `opW_spec`, `opB_spec`,
`opS_spec`) — a successful shared-state operation run from any `CSOK`
state preserves the invariant and answers what the pure operation
answers — and the same triples at the `sharedOpsC` projections a generic
checker function calls (`inferS_spec`, `whnfS_spec`, `defeqS_spec`,
`sortS_spec`: `vcgen` finds a spec by the program's head, and a triple
about `opB …` is not found for `(sharedOpsC …).isDefEq …`).

Two facts the kit relies on live elsewhere:

* `push_mkFEnv` (`ConLeche/Verify/CheckerF.lean`) is `Expr`-level — the
  index of a cons-extended environment is one insert, with no reference
  to any state representation;
* `flushC_csok` (`ConLeche/Verify/Cached/SimC.lean`): after a flush the
  state satisfies `CSOK` for *any* environment, which is what makes the
  driver-directed flush at environment transitions sound.

The runners pass their argument through, so a fabricated node is a
plain `pure` and the `opI`/`opW` result relation stays on `Expr` and is
state-free.

The driver-level walks composing these are in
`ConLeche/Verify/Cached/BridgeCS*.lean`.
-/

namespace ConLeche.Cached

variable {lim : Nat}

open ConLeche
open ConLeche.Expr Std.WP
open scoped Lean.Order

variable {cfg : CoreConfig}

/-! ## Shared entry points simulate the pure operations -/

section Runners

variable {env : Env} {s₀ : CState}

/-- **The cached core's entry points against the pure ones, for any `Tot`**: the simulation
(`ssimC`) at `Tot := False`, the completeness (`ssimC_complete`) at `Tot := True`.  The
declaration checkers' walks are stated once over it. -/
theorem ssimC_tot (henv : EnvWF env) (Tot : Prop) :
    SSimC Tot (.verified lim) false env (pureFns (.verified lim) false env)
      (cachedFns .verified (mkFEnv env) false) := by
  by_cases h : Tot
  · obtain rfl : Tot = True := eq_true h
    exact ssimC_complete henv
  · obtain rfl : Tot = False := eq_false h
    exact ssimC env henv

variable {Tot : Prop}

/-- Shared `inferType` simulates the pure one, and answers where it does. -/
theorem opI_spec (henv : EnvWF env) {d : Nat}
    {e : Expr} (hs : CSOK (.verified lim) false env s₀) (hw : Expr.WScoped d e)
    (hG : Tot → Answers ((pureOps (.verified lim)).inferType env d e)) :
    ⦃fun s => s = s₀⦄ opI .verified (mkFEnv env) d e
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).inferType env d e = .ok v ∧
      Expr.WScoped d v; FailsOnly Tot⦄ :=
  (ssimC_tot henv Tot).infer hs hw hG

/-- Shared `whnf` simulates the pure one, and answers where it does. -/
theorem opW_spec (henv : EnvWF env) {d : Nat}
    {e : Expr} (hs : CSOK (.verified lim) false env s₀) (hw : Expr.WScoped d e)
    (hG : Tot → Answers ((pureOps (.verified lim)).whnf env d e)) :
    ⦃fun s => s = s₀⦄ opW .verified (mkFEnv env) d e
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).whnf env d e = .ok v ∧
      Expr.WScoped d v; FailsOnly Tot⦄ :=
  (ssimC_tot henv Tot).whnf hs hw hG

/-- Shared `isDefEq` simulates the pure one, and answers where it does. -/
theorem opB_spec (henv : EnvWF env) {d : Nat} {a b : Expr}
    (hs : CSOK (.verified lim) false env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hG : Tot → Answers ((pureOps (.verified lim)).isDefEq env d a b)) :
    ⦃fun s => s = s₀⦄ opB .verified (mkFEnv env) d a b
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).isDefEq env d a b = .ok v;
      FailsOnly Tot⦄ :=
  (ssimC_tot henv Tot).defeq hs hwa hwb hG

/-- Shared `ensureSort` simulates the pure one, and answers where it does: the body walk's answer
at the pure helper is the shared operation's (`ensureSort_def`, by definition). -/
theorem opS_spec (henv : EnvWF env) {d : Nat} {e : Expr}
    (hs : CSOK (.verified lim) false env s₀) (hw : Expr.WScoped d e)
    (hG : Tot → Answers ((pureOps (.verified lim)).ensureSort env d e)) :
    ⦃fun s => s = s₀⦄ opS .verified (mkFEnv env) d e
    ⦃fun u s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).ensureSort env d e = .ok u;
      FailsOnly Tot⦄ :=
  ensureSortC_spec (ssimC_tot henv Tot) hs hw hG

/-! The shared operations as triples at the `sharedOpsC` projections, the
form a walk calls them in (`vcgen` finds a spec by the program's head). -/

theorem inferS_spec (henv : EnvWF env) {d : Nat} {e : Expr}
    {s₀ : CState} (hs : CSOK (.verified lim) false env s₀) (hw : Expr.WScoped d e)
    (hG : Tot → Answers ((pureOps (.verified lim)).inferType env d e)) :
    ⦃fun s => s = s₀⦄ (sharedOpsC .verified (mkFEnv env)).inferType env d e
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).inferType env d e = .ok v ∧
      Expr.WScoped d v; FailsOnly Tot⦄ :=
  opI_spec henv hs hw hG

theorem whnfS_spec (henv : EnvWF env) {d : Nat} {e : Expr}
    {s₀ : CState} (hs : CSOK (.verified lim) false env s₀) (hw : Expr.WScoped d e)
    (hG : Tot → Answers ((pureOps (.verified lim)).whnf env d e)) :
    ⦃fun s => s = s₀⦄ (sharedOpsC .verified (mkFEnv env)).whnf env d e
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).whnf env d e = .ok v ∧
      Expr.WScoped d v; FailsOnly Tot⦄ :=
  opW_spec henv hs hw hG

theorem defeqS_spec (henv : EnvWF env) {d : Nat}
    {a b : Expr} {s₀ : CState} (hs : CSOK (.verified lim) false env s₀) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b)
    (hG : Tot → Answers ((pureOps (.verified lim)).isDefEq env d a b)) :
    ⦃fun s => s = s₀⦄ (sharedOpsC .verified (mkFEnv env)).isDefEq env d a b
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).isDefEq env d a b = .ok v;
      FailsOnly Tot⦄ :=
  opB_spec henv hs hwa hwb hG

theorem sortS_spec (henv : EnvWF env) {d : Nat} {e : Expr}
    {s₀ : CState} (hs : CSOK (.verified lim) false env s₀) (hw : Expr.WScoped d e)
    (hG : Tot → Answers ((pureOps (.verified lim)).ensureSort env d e)) :
    ⦃fun s => s = s₀⦄ (sharedOpsC .verified (mkFEnv env)).ensureSort env d e
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).ensureSort env d e = .ok v;
      FailsOnly Tot⦄ :=
  opS_spec (lim := lim) henv hs hw hG


/-! ## Triples with the exception post `FailsOnly Tot` as runs -/

/-- **A triple at `FailsOnly Tot` read as runs**: every successful run satisfies the post, and a
failing run is where `Tot` does not hold. -/
theorem triple_tot_iff_run {β : Type} {Tot : Prop} {s₀ : CState} {c : CheckCM β}
    {Q : β → CState → Prop} :
    (⦃fun s => s = s₀⦄ c ⦃fun v s' => Q v s'; FailsOnly Tot⦄) ↔
      (∀ v' s', c s₀ = .ok (v', s') → Q v' s') ∧ (∀ e, c s₀ = .error e → ¬Tot) := by
  constructor
  · intro h
    refine ⟨fun _ _ hr => run_spec h hr, fun e he => ?_⟩
    have := h.1 s₀ rfl
    rw [StateT.wp_apply_eq, StateT.run, he, Except.wp_apply_eq, Lean.Order.pushExcept_error] at this
    exact this
  · intro ⟨h₁, h₂⟩
    refine ⟨fun s hs => ?_⟩
    obtain rfl : s = s₀ := hs
    rw [StateT.wp_apply_eq, StateT.run, Except.wp_apply_eq]
    cases hc : c s with
    | ok r => obtain ⟨v, s'⟩ := r; exact h₁ v s' hc
    | error e => rw [Lean.Order.pushExcept_error]; exact h₂ e hc

/-- A weaker post at the same exception post, where the weaker post follows from the pure side's
answer: the strengthening a walk takes from a fact about the pure value. -/
theorem triple_tot_imp {β : Type} {Tot : Prop} {s₀ : CState} {c : CheckCM β}
    {Q Q' : β → CState → Prop}
    (h : ⦃fun s => s = s₀⦄ c ⦃fun v s' => Q v s'; FailsOnly Tot⦄)
    (hQ : ∀ v s', Q v s' → Q' v s') :
    ⦃fun s => s = s₀⦄ c ⦃fun v s' => Q' v s'; FailsOnly Tot⦄ := by
  obtain ⟨h₁, h₂⟩ := triple_tot_iff_run.mp h
  exact triple_tot_iff_run.mpr ⟨fun v s' hr => hQ v s' (h₁ v s' hr), h₂⟩

/-- A weaker post, where the step may read the run itself: the strengthening a walk takes from a
fact about the cached run (its shape). -/
theorem triple_tot_imp_run {β : Type} {Tot : Prop} {s₀ : CState} {c : CheckCM β}
    {Q Q' : β → CState → Prop}
    (h : ⦃fun s => s = s₀⦄ c ⦃fun v s' => Q v s'; FailsOnly Tot⦄)
    (hQ : ∀ v s', c s₀ = .ok (v, s') → Q v s' → Q' v s') :
    ⦃fun s => s = s₀⦄ c ⦃fun v s' => Q' v s'; FailsOnly Tot⦄ := by
  obtain ⟨h₁, h₂⟩ := triple_tot_iff_run.mp h
  exact triple_tot_iff_run.mpr ⟨fun v s' hr => hQ v s' hr (h₁ v s' hr), h₂⟩

end Runners

end ConLeche.Cached
