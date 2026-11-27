module

public import ConLeche.Verify.Knot
-- `flat_csup` and `FlatOrder.rel`'s constructors are not exposed in core;
-- the attained-supremum argument below reads them.
import all Init.Internal.Order.Basic

/-!
# Knot induction

The pure knot is a least fixed point (`ConLeche/Kernel/TypeChecker.lean`), so
its facts are proved by fixpoint induction: a property of the five entry
points holds if it is *admissible* and every body preserves it over the
record of approximations (`knotRec`).  `knot_induct` packages Lean's
`whnfCore.mutual_fixpoint_induct` with per-slot predicates, the shape every
knot-wide family here has (one claim per entry point, the eager slot read
at `eager := true`).

Admissibility comes in two shapes:

* **one-point**, "a success satisfies `Q`" (`CheckM.admissible_runs*`,
  `ConLeche/Kernel/CoreOrder.lean`) — the bridges and the preservation
  families;
* **two-point**, "two runs are related", `ex f = φ (ey f)` with `φ ⊥ = ⊥`
  (`admissible_two_point`) — the depth-shift bisimulation.  A flat order's
  supremum is attained by a chain element, so both evaluations settle at a
  common element of the chain.
-/

public section

namespace ConLeche
open Lean.Order

/-! ## The record of approximations -/

/-- The knot record over five approximations of the entry points (the
shape `mutual_fixpoint_induct`'s premises read the bodies at). -/
@[expose] def knotRec (wc : Bool → Nat → Expr → Bool → CheckM Expr)
    (io : Bool → Nat → Expr → CheckM Expr) (dq : Bool → Nat → Expr → Expr → CheckM Bool)
    (inf wh : Bool → Nat → Expr → CheckM Expr) (eager : Bool) : CoreFns CheckM :=
  { whnfCore := fun c d e => wc eager d e c, whnf := wh eager, infer := inf eager,
    defeq := dq eager, defeqE := dq true, inferIO := io eager }

/-- The io-grade view of the approximation record: the record the io body
recurses over. -/
theorem knotRec_ioView (wc io dq inf wh) (eager : Bool) :
    (knotRec wc io dq inf wh eager).ioView =
      { whnfCore := fun c d e => wc eager d e c, whnf := wh eager, infer := io eager,
        defeq := dq eager, defeqE := dq true, inferIO := io eager } := rfl

/-- The pure knot is the record of its own entry points. -/
theorem pureFns_eq_knotRec (mode : CheckMode) (env : Env) (eager : Bool) :
    pureFns mode eager env =
      knotRec (fun eager d e c => whnfCore mode eager env d e c) (inferTypeIO mode · env) (isDefEqCore mode · env)
        (inferTypeCore mode · env) (whnf mode · env) eager := rfl

/-! ## Knot induction, per slot -/

/-- **Knot induction.**  Per-slot predicates `Pwc … Pio`, each admissible
at every flag; if every body preserves them over the approximation
record, the knot satisfies them, at every flag.  The step premises see
the approximations' claims at *both* flags (the eager slot is `defeq` at
`eager := true`). -/
theorem knot_induct (mode : CheckMode) (env : Env)
    (Pwc : Bool → (Nat → Expr → Bool → CheckM Expr) → Prop)
    (Pwh Pinf Pio : Bool → (Nat → Expr → CheckM Expr) → Prop)
    (Pdq : Bool → (Nat → Expr → Expr → CheckM Bool) → Prop)
    (awc : ∀ eager, admissible (Pwc eager)) (awh : ∀ eager, admissible (Pwh eager))
    (ainf : ∀ eager, admissible (Pinf eager)) (aio : ∀ eager, admissible (Pio eager))
    (adq : ∀ eager, admissible (Pdq eager))
    (swc : ∀ wc io dq inf wh, (∀ e, Pwc e (wc e)) → (∀ e, Pio e (io e)) → (∀ e, Pdq e (dq e)) →
      (∀ e, Pinf e (inf e)) → (∀ e, Pwh e (wh e)) →
      ∀ eager, Pwc eager fun d e c => whnfCoreBody mode (knotRec wc io dq inf wh eager) env c d e)
    (swh : ∀ wc io dq inf wh, (∀ e, Pwc e (wc e)) → (∀ e, Pio e (io e)) → (∀ e, Pdq e (dq e)) →
      (∀ e, Pinf e (inf e)) → (∀ e, Pwh e (wh e)) →
      ∀ eager, Pwh eager (whnfBody (knotRec wc io dq inf wh eager) env))
    (sinf : ∀ wc io dq inf wh, (∀ e, Pwc e (wc e)) → (∀ e, Pio e (io e)) → (∀ e, Pdq e (dq e)) →
      (∀ e, Pinf e (inf e)) → (∀ e, Pwh e (wh e)) →
      ∀ eager, Pinf eager (inferBody (knotRec wc io dq inf wh eager) env))
    (sio : ∀ wc io dq wh, (∀ e, Pwc e (wc e)) → (∀ e, Pio e (io e)) → (∀ e, Pdq e (dq e)) →
      (∀ e, Pwh e (wh e)) →
      ∀ eager, Pio eager (inferBodyIO (knotRec wc io dq io wh eager).ioView env))
    (sdq : ∀ wc io dq inf wh, (∀ e, Pwc e (wc e)) → (∀ e, Pio e (io e)) → (∀ e, Pdq e (dq e)) →
      (∀ e, Pinf e (inf e)) → (∀ e, Pwh e (wh e)) →
      ∀ eager, Pdq eager (defeqBody mode eager (knotRec wc io dq inf wh eager) env)) :
    ∀ eager, Pwc eager (fun d e c => whnfCore mode eager env d e c) ∧ Pwh eager (whnf mode eager env) ∧
      Pinf eager (inferTypeCore mode eager env) ∧ Pdq eager (isDefEqCore mode eager env) ∧
      Pio eager (inferTypeIO mode eager env) := by
  have h := whnfCore.mutual_fixpoint_induct mode env
    (fun f => ∀ e, Pwc e (f e)) (fun f => ∀ e, Pio e (f e)) (fun f => ∀ e, Pdq e (f e))
    (fun f => ∀ e, Pinf e (f e)) (fun f => ∀ e, Pwh e (f e))
    (admissible_pi_apply _ awc) (admissible_pi_apply _ aio) (admissible_pi_apply _ adq)
    (admissible_pi_apply _ ainf) (admissible_pi_apply _ awh)
    (fun wc io dq inf wh hwc hio hdq hinf hwh => swc wc io dq inf wh hwc hio hdq hinf hwh)
    (fun wc io dq wh hwc hio hdq hwh => sio wc io dq wh hwc hio hdq hwh)
    (fun wc io dq inf wh hwc hio hdq hinf hwh => sdq wc io dq inf wh hwc hio hdq hinf hwh)
    (fun wc io dq inf wh hwc hio hdq hinf hwh => sinf wc io dq inf wh hwc hio hdq hinf hwh)
    (fun wc io dq inf wh hwc hio hdq hinf hwh => swh wc io dq inf wh hwc hio hdq hinf hwh)
  intro eager
  exact ⟨h.1 eager, h.2.2.2.2 eager, h.2.2.2.1 eager, h.2.2.1 eager, h.2.1 eager⟩

/-! ## Two-point admissibility -/

/-- An evaluation `ex` of a CCPO into `CheckM` whose value at a chain's
supremum is attained: either every element evaluates to ⊥ and so does the
supremum, or the supremum evaluates as some non-⊥ element does. -/
@[expose] def Attained {F : Sort u} [CCPO F] {β : Type} (ex : F → CheckM β) : Prop :=
  ∀ (c : F → Prop) (hc : chain c),
    ((∀ f, c f → ex f = CheckM.bot) ∧ ex (CCPO.csup hc) = CheckM.bot) ∨
    ∃ f, c f ∧ ex f ≠ CheckM.bot ∧ ex (CCPO.csup hc) = ex f

/-- The flat supremum is attained. -/
theorem CheckM.csup_attained {β : Type} (D : CheckM β → Prop) (hD : chain D) :
    ((∀ y, D y → y = CheckM.bot) ∧ CCPO.csup hD = CheckM.bot) ∨
    (D (CCPO.csup hD) ∧ CCPO.csup hD ≠ CheckM.bot) := by
  have heq : CCPO.csup hD = flat_csup (b := (CheckM.bot : CheckM β)) D :=
    (flat_csup_eq (b := (CheckM.bot : CheckM β)) D hD).symm
  rw [heq]
  unfold flat_csup
  split
  next h =>
    have := Classical.choose_spec h
    exact Or.inr this
  next h =>
    refine Or.inl ⟨fun y hy => ?_, rfl⟩
    exact Classical.byContradiction fun hne => h ⟨y, hy, hne⟩

/-- Evaluation at a point is attained. -/
theorem attained_apply {α : Sort u} {β : Type} (a : α) :
    Attained (fun f : α → CheckM β => f a) := by
  intro c hc
  show (_ ∧ (CCPO.csup hc) a = _) ∨ ∃ f, c f ∧ f a ≠ _ ∧ (CCPO.csup hc) a = f a
  rw [← fun_csup_eq c hc]
  rcases CheckM.csup_attained _ (chain_apply hc a) with ⟨hall, hbot⟩ | ⟨⟨f, hf, hfa⟩, hne⟩
  · exact Or.inl ⟨fun f hf => hall _ ⟨f, hf, rfl⟩, hbot⟩
  · exact Or.inr ⟨f, hf, hfa ▸ hne, hfa.symm⟩

/-- Attained evaluations compose with evaluation at a point (currying). -/
theorem Attained.comp_apply {α : Sort u} {F : Sort v} [CCPO F] {β : Type} {ex : F → CheckM β}
    (h : Attained ex) (a : α) : Attained (fun f : α → F => ex (f a)) := by
  intro c hc
  show (_ ∧ ex ((CCPO.csup hc) a) = _) ∨ ∃ f, c f ∧ _ ∧ ex ((CCPO.csup hc) a) = ex (f a)
  rw [← fun_csup_eq c hc]
  rcases h _ (chain_apply hc a) with ⟨hall, hbot⟩ | ⟨g, ⟨f, hf, rfl⟩, hne, heq⟩
  · exact Or.inl ⟨fun f hf => hall _ ⟨f, hf, rfl⟩, hbot⟩
  · exact Or.inr ⟨f, hf, hne, heq⟩

private theorem flat_eq_of_le {β : Type} {x y : CheckM β} (h : x ⊑ y) (hx : x ≠ CheckM.bot) :
    x = y := by
  cases h
  · exact absurd rfl hx
  · rfl

private theorem flat_bot_of_le {β : Type} {x : CheckM β} (h : x ⊑ CheckM.bot) : x = CheckM.bot := by
  cases h <;> rfl

/-- **Two-point admissibility**: `ex f = φ (ey f)` is admissible for attained,
monotone evaluations and a `φ` fixing ⊥. -/
theorem admissible_two_point {F : Sort u} [CCPO F] {β γ : Type}
    (ex : F → CheckM γ) (ey : F → CheckM β) (hex : Attained ex) (hey : Attained ey)
    (mex : monotone ex) (mey : monotone ey) (φ : CheckM β → CheckM γ) (hφ : φ CheckM.bot = CheckM.bot) :
    admissible (fun f => ex f = φ (ey f)) := by
  intro c hc hP
  rcases hey c hc with ⟨hally, hboty⟩ | ⟨gy, hgy, hney, heqy⟩
  · -- every element is ⊥ at the second point, hence at the first
    rw [hboty, hφ]
    rcases hex c hc with ⟨_, hbotx⟩ | ⟨gx, hgx, hnex, _⟩
    · exact hbotx
    · exact absurd (by rw [hP gx hgx, hally gx hgx, hφ]) hnex
  · rw [heqy]
    rcases hex c hc with ⟨hallx, hbotx⟩ | ⟨gx, hgx, hnex, heqx⟩
    · rw [hbotx, ← hP gy hgy, hallx gy hgy]
    · rw [heqx]
      rcases hc gx gy hgx hgy with hle | hle
      · -- gx below gy: gx's non-⊥ value persists at gy
        rw [flat_eq_of_le (mex _ _ hle) hnex, hP gy hgy]
      · -- gy below gx: gy's non-⊥ value persists at gx
        rw [hP gx hgx, ← flat_eq_of_le (mey _ _ hle) hney]

end ConLeche
