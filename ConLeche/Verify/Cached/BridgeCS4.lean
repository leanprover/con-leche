module

public import ConLeche.Verify.Cached.BridgeCS3
public import ConLeche.Verify.CheckerF
import ConLeche.Verify.Extend.Inversions
import ConLeche.Kernel.Checker
import ConLeche.Verify.Abstract
import ConLeche.Verify.EnvWF
import ConLeche.Verify.Inductives.NestedRead
import ConLeche.Verify.Shift
import ConLeche.Verify.Subst

public section

/-!
# Cached shared-state checker: run-level toolkit

Dissection lemmas for successful `CheckCM` runs, used by the per-declaration composition over the
phase drivers of `ConLeche/Cached/CheckerC.lean`.  Each phase starts
with `flushC`, which re-establishes `CSOK` for the phase's environment
(`flushC_csok`); the state fact threaded across a transition is
`LevelTablesOK`, the part of `CSOK` that is free of the environment.
-/

namespace ConLeche.Cached

open ConLeche
open Expr

variable {cfg : CoreConfig}

/-! ## Run-level toolkit -/

/-- Dissect a successful `CheckCM` bind. -/
theorem bindC_ok {α β : Type} {x : CheckCM α} {k : α → CheckCM β}
    {s₀ : CState} {v : β} {s' : CState}
    (h : (x >>= k) s₀ = .ok (v, s')) :
    ∃ a s₁, x s₀ = .ok (a, s₁) ∧ k a s₁ = .ok (v, s') := by
  simp only [Bind.bind, StateT.bind] at h
  cases hx : x s₀ with
  | error e => rw [hx] at h; exact nomatch h
  | ok pr =>
    obtain ⟨a, s₁⟩ := pr
    rw [hx] at h
    exact ⟨a, s₁, rfl, h⟩

/-- Dissect a failing `CheckCM` bind: the first step fails, or it answers and the rest fails. -/
theorem bindC_error {α β : Type} {x : CheckCM α} {k : α → CheckCM β}
    {s₀ : CState} {e : CheckError}
    (h : (x >>= k) s₀ = .error e) :
    x s₀ = .error e ∨ ∃ a s₁, x s₀ = .ok (a, s₁) ∧ k a s₁ = .error e := by
  simp only [Bind.bind, StateT.bind] at h
  cases hx : x s₀ with
  | error e' => rw [hx] at h; exact Or.inl (by rw [← Except.error.inj h])
  | ok pr =>
    obtain ⟨a, s₁⟩ := pr
    rw [hx] at h
    exact Or.inr ⟨a, s₁, rfl, h⟩

theorem pureC_ok {α : Type} {a : α} {s₀ : CState} {v : α} {s' : CState}
    (h : (pure a : CheckCM α) s₀ = .ok (v, s')) : a = v ∧ s₀ = s' := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at h
  exact h

/-! ## The recursor group -/

/-- A `CheckCM` throw composed with anything never succeeds. -/
theorem throwC_bind_ok {α β : Type} {e : CheckError} {k : α → CheckCM β}
    {s₀ : CState} {v : β} {s' : CState}
    (h : ((throw e : CheckCM α) >>= k) s₀ = .ok (v, s')) : False := by
  exact nomatch h

/-! ## Triples at `FailsOnly Tot`: the bind -/

open Std.WP in
/-- **The bind of two triples at `FailsOnly Tot`**: the first step's post is what the rest is
proved from (it may read the first step's run). -/
theorem triple_tot_bind {α β : Type} {Tot : Prop} {s₀ : CState} {x : CheckCM α}
    {k : α → CheckCM β} {Qa : α → CState → Prop} {Q : β → CState → Prop}
    (h₁ : ⦃fun s => s = s₀⦄ x ⦃fun a s₁ => Qa a s₁; FailsOnly Tot⦄)
    (h₂ : ∀ a s₁, x s₀ = .ok (a, s₁) → Qa a s₁ →
      ⦃fun s => s = s₁⦄ k a ⦃fun v s' => Q v s'; FailsOnly Tot⦄) :
    ⦃fun s => s = s₀⦄ (x >>= k) ⦃fun v s' => Q v s'; FailsOnly Tot⦄ := by
  obtain ⟨hx₁, hx₂⟩ := triple_tot_iff_run.mp h₁
  refine triple_tot_iff_run.mpr ⟨fun v s' hr => ?_, fun e hr => ?_⟩
  · obtain ⟨a, s₁, hxa, hk⟩ := bindC_ok hr
    exact (triple_tot_iff_run.mp (h₂ a s₁ hxa (hx₁ a s₁ hxa))).1 v s' hk
  · rcases bindC_error hr with hxe | ⟨a, s₁, hxa, hk⟩
    · exact hx₂ e hxe
    · exact (triple_tot_iff_run.mp (h₂ a s₁ hxa (hx₁ a s₁ hxa))).2 e hk

open Std.WP in
/-- A step that cannot fail, as a triple. -/
theorem triple_tot_pure {α : Type} {Tot : Prop} {s₀ : CState} {a : α}
    {Q : α → CState → Prop} (h : Q a s₀) :
    ⦃fun s => s = s₀⦄ (pure a : CheckCM α) ⦃fun v s' => Q v s'; FailsOnly Tot⦄ :=
  triple_tot_iff_run.mpr ⟨fun v s' hr => by obtain ⟨rfl, rfl⟩ := pureC_ok hr; exact h,
    fun e hr => nomatch hr⟩

end ConLeche.Cached
