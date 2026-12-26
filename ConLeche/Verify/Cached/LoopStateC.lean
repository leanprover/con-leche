module

public import Std.WP.Monad.Instances
public import Std.Do.Triple.SpecLemmas
public import ConLeche.Verify.Cached.SimC
public import Std.WP.Triple.Basic
import ConLeche.Verify.Cached.Erase
import ConLeche.Verify.Cached.Grind
import Std.Data.HashMap.Lemmas

public section

/-!
# The loops' state operations keep the invariant

The operations of `ConLeche/Cached/LoopSpec.lean` that change `LoopState` and look nothing up in
the knot: the marks, and the unfolding of specialised recursors (`unspecM`) with its memos.
Statements are about successful runs, peeled bind by bind (`run_bind`).
-/

namespace ConLeche.Cached

open ConLeche Expr Std.WP
open scoped Lean.Order

variable {cfg : CoreConfig} {eager : Bool} {env : Env}

/-! ## Runs -/

/-- A successful run of a bind: both parts succeed. -/
theorem run_bind {α β : Type} {x : CheckCM α} {f : α → CheckCM β} {s s' : CState} {b : β} :
    (x >>= f) s = .ok (b, s') ↔ ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  show (x s >>= fun p => f p.1 p.2) = _ ↔ _
  cases h : x s with
  | error e => simp [bind, Except.bind]
  | ok p =>
    obtain ⟨a, s₁⟩ := p
    constructor
    · exact fun h => ⟨a, s₁, rfl, h⟩
    · rintro ⟨_, _, h₁, h₂⟩; cases h₁; exact h₂

theorem run_pure {α : Type} {a b : α} {s s' : CState} :
    (pure a : CheckCM α) s = .ok (b, s') ↔ a = b ∧ s = s' := by
  show Except.ok (a, s) = _ ↔ _
  simp

theorem run_get {s s' t : CState} : (get : CheckCM CState) s = .ok (t, s') ↔ s = t ∧ s = s' := by
  show Except.ok (s, s) = _ ↔ _
  simp

theorem run_modifyLoops {f : LoopState → LoopState} {s s' : CState} {u : Unit} :
    modifyLoops f s = .ok (u, s') ↔ s' = { s with loops := f s.loops } := by
  show Except.ok (_, _) = _ ↔ _
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem run_hasSpecs {s s' : CState} {b : Bool} :
    hasSpecsM s = .ok (b, s') ↔ b = !s.loops.specs.isEmpty ∧ s' = s := by
  show Except.ok (_, _) = _ ↔ _
  simp only [Except.ok.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩⟩

/-- The invariant with other loop tables. -/
theorem CSOK.setLoops {s : CState} (hs : CSOK cfg eager env s) {l : LoopState}
    (hl : LoopOK cfg eager env l) : CSOK cfg eager env { s with loops := l } :=
  { hs with plain := { hs.plain with loops := hl } }

/-! ## The marks -/

/-- The state differs in the marked hypotheses alone. -/
@[expose] def HypsOnly (s s' : CState) : Prop :=
  ∃ h, s' = { s with loops := { s.loops with hyps := h } }

theorem isOpen_false {e : Expr} : isOpen e = false ↔ e.looseBVarsBounded 0 = true := by
  unfold isOpen
  rw [Expr.looseBVarsBounded_iff, ← Expr.bvarB_eq]
  simp

theorem LoopOK.setHyps {l : LoopState} (h : LoopOK cfg eager env l) {m : Std.HashMap Expr Name}
    (hm : ∀ (e : Expr) (u : Name), m[e]? = some u → e.looseBVarsBounded 0 = true) :
    LoopOK cfg eager env { l with hyps := m } :=
  { h with hyps := hm }

theorem markHypM_run {c cj : Name} {a : Expr} {s s' : CState} {u : Unit} (hs : CSOK cfg eager env s)
    (h : markHypM c cj a s = .ok (u, s')) : CSOK cfg eager env s' ∧ HypsOnly s s' := by
  have hsame : ∀ {u' : Unit}, (pure u' : CheckCM Unit) s = .ok (u, s') →
      CSOK cfg eager env s' ∧ HypsOnly s s' := fun h => by
    obtain ⟨-, rfl⟩ := run_pure.mp h; exact ⟨hs, _, rfl⟩
  unfold markHypM at h
  cases hf : Expr.getAppFn a <;> simp only [hf] at h <;> try exact hsame h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain rfl := run_modifyLoops.mp h
    refine ⟨hs.setLoops (hs.loops.setHyps fun e u he => ?_), _, rfl⟩
    rw [Std.HashMap.getElem?_insert] at he
    split at he
    · rename_i hae
      obtain rfl := eq_of_beq hae
      exact isOpen_false.mp hc.2
    · exact hs.loops.hyps e u he
  · exact hsame h

theorem markHypsGo_run (c cj : Name) : ∀ (e : Expr) {s s' : CState} {u : Unit},
    CSOK cfg eager env s → markHypsGo c cj e s = .ok (u, s') →
      CSOK cfg eager env s' ∧ HypsOnly s s' := by
  intro e
  induction e with
  | app f a ihf _ =>
    intro s s' u hs h
    rw [markHypsGo] at h
    obtain ⟨_, s₁, h₁, h₂⟩ := run_bind.mp h
    have key := markHypM_run hs h₁
    obtain ⟨hs', h', rfl⟩ := ihf key.1 h₂
    obtain ⟨-, h'', rfl⟩ := key
    exact ⟨hs', h', rfl⟩
  | _ => intro s s' u hs h; obtain ⟨-, rfl⟩ := run_pure.mp h; exact ⟨hs, _, rfl⟩

theorem markHypsM_run {c cj : Name} {e : Expr} {s s' : CState} {u : Unit}
    (hs : CSOK cfg eager env s) (h : markHypsM c cj e s = .ok (u, s')) :
    CSOK cfg eager env s' ∧ HypsOnly s s' := by
  unfold markHypsM at h
  obtain ⟨t, s₁, h₁, h₂⟩ := run_bind.mp h
  obtain ⟨rfl, rfl⟩ := run_get.mp h₁
  split at h₂
  · exact markHypsGo_run c cj e hs h₂
  · obtain ⟨-, rfl⟩ := run_pure.mp h₂; exact ⟨hs, _, rfl⟩

theorem markHypM_ok (c cj : Name) (a : Expr) (s : CState) : ∃ r, markHypM c cj a s = .ok r := by
  unfold markHypM
  generalize Expr.getAppFn a = f
  cases f with
  | const c' us =>
    cases hb : (c' == c && !isOpen a) <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

theorem markHypsGo_ok (c cj : Name) : ∀ (e : Expr) (s : CState), ∃ r, markHypsGo c cj e s = .ok r := by
  intro e
  induction e with
  | app f a ihf _ =>
    intro s
    obtain ⟨⟨u, s₁⟩, h₁⟩ := markHypM_ok c cj a s
    obtain ⟨r, h₂⟩ := ihf s₁
    exact ⟨r, by rw [markHypsGo]; show (markHypM c cj a s >>= fun p => markHypsGo c cj f p.2) = _
                 rw [h₁]; exact h₂⟩
  | _ => intro s; exact ⟨_, by rw [markHypsGo] <;> first | rfl | (intro f a h; cases h)⟩

/-- Marking the hypotheses answers: it throws nowhere. -/
theorem markHypsM_spec {s₀ : CState} (hs : CSOK cfg eager env s₀) (c cj : Name) (e : Expr) :
    ⦃fun s => s = s₀⦄ markHypsM c cj e ⦃fun _ s' => CSOK cfg eager env s'; ⊥⦄ := by
  have hex : ∃ r, markHypsM c cj e s₀ = .ok r := by
    unfold markHypsM
    show ∃ r, (if s₀.loops.enabled = true then markHypsGo c cj e else pure () : CheckCM Unit) s₀ = .ok r
    cases h : s₀.loops.enabled
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [↓reduceIte]; exact markHypsGo_ok c cj e s₀
  obtain ⟨⟨u, s'⟩, hr⟩ := hex
  exact triple_bot_iff_run.mpr ⟨u, s', hr, (markHypsM_run hs hr).1⟩

end ConLeche.Cached
