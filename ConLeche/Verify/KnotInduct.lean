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

/-- "A success satisfies `Q`" at a two-argument slot (`whnf`, `infer`,
`inferIO`: depth and term), the companion of `CheckM.admissible_runs1/3/4`. -/
theorem CheckM.admissible_runs2 {α : Type} {A : Sort u} {B : Sort v} (Q : A → B → α → Prop) :
    admissible (fun f : A → B → CheckM α => ∀ a b v, f a b = .ok v → Q a b v) :=
  admissible_pi_apply (P := fun a (g : B → CheckM α) => ∀ b v, g b = .ok v → Q a b v)
    (fun a => CheckM.admissible_runs1 (Q a))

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

/-! ## Knot induction for success claims

The common shape: every slot's *successes* satisfy a claim
(`Q… eager depth input… output`).  A record satisfies the claims
(`CoreFns.Sat`) when each of its slots does, the eager slot at
`eager := true`; the step premises are then "a body over a record that
satisfies the claims satisfies its claim", and the admissibility side
conditions are discharged once, here.  The io body recurses over the
record's io view, so its premise only sees the slots that view reads
(`CoreFns.SatIO`: everything but `infer`). -/

section Sat
variable (Qwc : Bool → Nat → Expr → Bool → Expr → Prop)
  (Qwh Qinf Qio : Bool → Nat → Expr → Expr → Prop)
  (Qdq : Bool → Nat → Expr → Expr → Bool → Prop)

/-- The claims at every slot but `infer` (the slots the io body reads). -/
@[expose] def CoreFns.SatIO (r : CoreFns CheckM) (eager : Bool) : Prop :=
  (∀ c d e v, r.whnfCore c d e = .ok v → Qwc eager d e c v) ∧
  (∀ d e v, r.whnf d e = .ok v → Qwh eager d e v) ∧
  (∀ d a b v, r.defeq d a b = .ok v → Qdq eager d a b v) ∧
  (∀ d a b v, r.defeqE d a b = .ok v → Qdq true d a b v) ∧
  (∀ d e v, r.inferIO d e = .ok v → Qio eager d e v)

/-- The claims at every slot. -/
@[expose] def CoreFns.Sat (r : CoreFns CheckM) (eager : Bool) : Prop :=
  CoreFns.SatIO Qwc Qwh Qio Qdq r eager ∧ (∀ d e v, r.infer d e = .ok v → Qinf eager d e v)

/-- **Knot induction for success claims.**  If every body, over a record
satisfying the claims, satisfies its own claim, the knot satisfies the
claims, at every flag. -/
theorem knot_induct_sat (mode : CheckMode) (env : Env)
    (swc : ∀ r eager, CoreFns.Sat Qwc Qwh Qinf Qio Qdq r eager →
      ∀ c d e v, whnfCoreBody mode r env c d e = .ok v → Qwc eager d e c v)
    (swh : ∀ r eager, CoreFns.Sat Qwc Qwh Qinf Qio Qdq r eager →
      ∀ d e v, whnfBody r env d e = .ok v → Qwh eager d e v)
    (sinf : ∀ r eager, CoreFns.Sat Qwc Qwh Qinf Qio Qdq r eager →
      ∀ d e v, inferBody r env d e = .ok v → Qinf eager d e v)
    (sio : ∀ r eager, CoreFns.SatIO Qwc Qwh Qio Qdq r eager →
      ∀ d e v, inferBodyIO r.ioView env d e = .ok v → Qio eager d e v)
    (sdq : ∀ r eager, CoreFns.Sat Qwc Qwh Qinf Qio Qdq r eager →
      ∀ d a b v, defeqBody mode eager r env d a b = .ok v → Qdq eager d a b v) :
    ∀ eager, CoreFns.Sat Qwc Qwh Qinf Qio Qdq (pureFns mode eager env) eager := by
  have h := knot_induct mode env
    (fun eager wc => ∀ d e c v, wc d e c = .ok v → Qwc eager d e c v)
    (fun eager wh => ∀ d e v, wh d e = .ok v → Qwh eager d e v)
    (fun eager inf => ∀ d e v, inf d e = .ok v → Qinf eager d e v)
    (fun eager io => ∀ d e v, io d e = .ok v → Qio eager d e v)
    (fun eager dq => ∀ d a b v, dq d a b = .ok v → Qdq eager d a b v)
    (fun _ => CheckM.admissible_runs3 _) (fun _ => CheckM.admissible_runs2 _)
    (fun _ => CheckM.admissible_runs2 _) (fun _ => CheckM.admissible_runs2 _)
    (fun _ => CheckM.admissible_runs3 _)
    (fun _ _ _ _ _ hwc hio hdq hinf hwh eager d e c v hv =>
      swc _ eager ⟨⟨fun c d e v => hwc eager d e c v, hwh eager, hdq eager, hdq true, hio eager⟩,
        hinf eager⟩ c d e v hv)
    (fun _ _ _ _ _ hwc hio hdq hinf hwh eager =>
      swh _ eager ⟨⟨fun c d e v => hwc eager d e c v, hwh eager, hdq eager, hdq true, hio eager⟩,
        hinf eager⟩)
    (fun _ _ _ _ _ hwc hio hdq hinf hwh eager =>
      sinf _ eager ⟨⟨fun c d e v => hwc eager d e c v, hwh eager, hdq eager, hdq true, hio eager⟩,
        hinf eager⟩)
    (fun _ _ _ _ hwc hio hdq hwh eager =>
      sio _ eager ⟨fun c d e v => hwc eager d e c v, hwh eager, hdq eager, hdq true, hio eager⟩)
    (fun _ _ _ _ _ hwc hio hdq hinf hwh eager =>
      sdq _ eager ⟨⟨fun c d e v => hwc eager d e c v, hwh eager, hdq eager, hdq true, hio eager⟩,
        hinf eager⟩)
  intro eager
  obtain ⟨hwc, hwh, hinf, hdq, hio⟩ := h eager
  exact ⟨⟨fun c d e v => hwc d e c v, hwh, hdq, (h true).2.2.2.1, hio⟩, hinf⟩

end Sat

/-! ## Knot induction with the knot in view

A step of fixpoint induction sees an *approximation* of the knot, not the
knot.  Every approximation lies below the knot in the flat order (that is
admissible, and the bodies are monotone in their record, by the
`@[record_monotone]` lemmas), so a step may also use that every success of
the approximation is a success of the knot (`CoreFns.SuccLe`): facts
already proved about the knot then apply inside the step. -/

theorem CheckM.flat_eq_of_le {β : Type} {x y : CheckM β} (h : x ⊑ y) (hx : x ≠ CheckM.bot) :
    x = y := by
  cases h
  · exact absurd rfl hx
  · rfl

theorem CheckM.flat_bot_of_le {β : Type} {x : CheckM β} (h : x ⊑ CheckM.bot) : x = CheckM.bot := by
  cases h <;> rfl

/-- Every success of `r` is the same success of `s`. -/
@[expose] def CoreFns.SuccLe (r s : CoreFns CheckM) : Prop :=
  (∀ c d e v, r.whnfCore c d e = .ok v → s.whnfCore c d e = .ok v) ∧
  (∀ d e v, r.whnf d e = .ok v → s.whnf d e = .ok v) ∧
  (∀ d e v, r.infer d e = .ok v → s.infer d e = .ok v) ∧
  (∀ d a b v, r.defeq d a b = .ok v → s.defeq d a b = .ok v) ∧
  (∀ d a b v, r.defeqE d a b = .ok v → s.defeqE d a b = .ok v) ∧
  (∀ d e v, r.inferIO d e = .ok v → s.inferIO d e = .ok v)

/-- Below in the flat order, successes agree. -/
theorem CheckM.ok_of_le {β : Type} {x y : CheckM β} {v : β} (h : x ⊑ y) (hx : x = .ok v) :
    y = .ok v :=
  (CheckM.flat_eq_of_le h (by rw [hx]; exact fun h => nomatch h)) ▸ hx

theorem CoreFns.SuccLe.of_le {r s : CoreFns CheckM} (h : r ⊑ s) : CoreFns.SuccLe r s :=
  ⟨fun c d e _ => CheckM.ok_of_le (h.1 c d e), fun d e _ => CheckM.ok_of_le (h.2.1 d e),
   fun d e _ => CheckM.ok_of_le (h.2.2.1 d e), fun d a b _ => CheckM.ok_of_le (h.2.2.2.1 d a b),
   fun d a b _ => CheckM.ok_of_le (h.2.2.2.2.1 d a b), fun d e _ => CheckM.ok_of_le (h.2.2.2.2.2 d e)⟩

/-- `x ⊑ g` is admissible. -/
theorem admissible_le {α : Sort u} [CCPO α] (g : α) : admissible (fun x => x ⊑ g) :=
  fun _ hc h => csup_le hc h

section SatLe
variable (Qwc : Bool → Nat → Expr → Bool → Expr → Prop)
  (Qwh Qinf Qio : Bool → Nat → Expr → Expr → Prop)
  (Qdq : Bool → Nat → Expr → Expr → Bool → Prop)

/-- **Knot induction for success claims, with the knot in view.**  As
`knot_induct_sat`, but every step also knows that the record's successes are
the knot's (`CoreFns.SuccLe`), so knot-level lemmas proved earlier apply
inside the step. -/
theorem knot_induct_sat_le (mode : CheckMode) (env : Env)
    (swc : ∀ r eager, CoreFns.Sat Qwc Qwh Qinf Qio Qdq r eager →
      CoreFns.SuccLe r (pureFns mode eager env) →
      ∀ c d e v, whnfCoreBody mode r env c d e = .ok v → Qwc eager d e c v)
    (swh : ∀ r eager, CoreFns.Sat Qwc Qwh Qinf Qio Qdq r eager →
      CoreFns.SuccLe r (pureFns mode eager env) →
      ∀ d e v, whnfBody r env d e = .ok v → Qwh eager d e v)
    (sinf : ∀ r eager, CoreFns.Sat Qwc Qwh Qinf Qio Qdq r eager →
      CoreFns.SuccLe r (pureFns mode eager env) →
      ∀ d e v, inferBody r env d e = .ok v → Qinf eager d e v)
    (sio : ∀ r eager, CoreFns.SatIO Qwc Qwh Qio Qdq r eager →
      CoreFns.SuccLe r.ioView (pureFnsIO mode eager env) →
      ∀ d e v, inferBodyIO r.ioView env d e = .ok v → Qio eager d e v)
    (sdq : ∀ r eager, CoreFns.Sat Qwc Qwh Qinf Qio Qdq r eager →
      CoreFns.SuccLe r (pureFns mode eager env) →
      ∀ d a b v, defeqBody mode eager r env d a b = .ok v → Qdq eager d a b v) :
    ∀ eager, CoreFns.Sat Qwc Qwh Qinf Qio Qdq (pureFns mode eager env) eager := by
  -- the slots of the knot, as the motives' functions
  let Kwc := fun eager => fun d e c => whnfCore mode eager env d e c
  have h := knot_induct mode env
    (fun eager wc => wc ⊑ Kwc eager ∧ ∀ d e c v, wc d e c = .ok v → Qwc eager d e c v)
    (fun eager wh => wh ⊑ whnf mode eager env ∧ ∀ d e v, wh d e = .ok v → Qwh eager d e v)
    (fun eager inf => inf ⊑ inferTypeCore mode eager env ∧
      ∀ d e v, inf d e = .ok v → Qinf eager d e v)
    (fun eager io => io ⊑ inferTypeIO mode eager env ∧ ∀ d e v, io d e = .ok v → Qio eager d e v)
    (fun eager dq => dq ⊑ isDefEqCore mode eager env ∧
      ∀ d a b v, dq d a b = .ok v → Qdq eager d a b v)
    (fun _ => admissible_and _ _ (admissible_le _) (CheckM.admissible_runs3 _))
    (fun _ => admissible_and _ _ (admissible_le _) (CheckM.admissible_runs2 _))
    (fun _ => admissible_and _ _ (admissible_le _) (CheckM.admissible_runs2 _))
    (fun _ => admissible_and _ _ (admissible_le _) (CheckM.admissible_runs2 _))
    (fun _ => admissible_and _ _ (admissible_le _) (CheckM.admissible_runs3 _))
    (fun wc io dq inf wh hwc hio hdq hinf hwh eager => by
      have hle : knotRec wc io dq inf wh eager ⊑ pureFns mode eager env :=
        ⟨fun c d e => (hwc eager).1 d e c, (hwh eager).1, (hinf eager).1, (hdq eager).1,
          (hdq true).1, (hio eager).1⟩
      have hsat : CoreFns.Sat Qwc Qwh Qinf Qio Qdq (knotRec wc io dq inf wh eager) eager :=
        ⟨⟨fun c d e v => (hwc eager).2 d e c v, (hwh eager).2, (hdq eager).2, (hdq true).2,
          (hio eager).2⟩, (hinf eager).2⟩
      refine ⟨fun d e c => ?_, fun d e c v hv => swc _ eager hsat (.of_le hle) c d e v hv⟩
      show _ ⊑ whnfCore mode eager env d e c
      rw [whnfCore_unfold]
      exact whnfCoreBody.record_monotone _ mode id monotone_id env c d e _ _ hle)
    (fun wc io dq inf wh hwc hio hdq hinf hwh eager => by
      have hle : knotRec wc io dq inf wh eager ⊑ pureFns mode eager env :=
        ⟨fun c d e => (hwc eager).1 d e c, (hwh eager).1, (hinf eager).1, (hdq eager).1,
          (hdq true).1, (hio eager).1⟩
      have hsat : CoreFns.Sat Qwc Qwh Qinf Qio Qdq (knotRec wc io dq inf wh eager) eager :=
        ⟨⟨fun c d e v => (hwc eager).2 d e c v, (hwh eager).2, (hdq eager).2, (hdq true).2,
          (hio eager).2⟩, (hinf eager).2⟩
      refine ⟨fun d e => ?_, fun d e v hv => swh _ eager hsat (.of_le hle) d e v hv⟩
      show _ ⊑ whnf mode eager env d e
      rw [whnf_unfold]
      exact whnfBody.record_monotone _ id monotone_id env d e _ _ hle)
    (fun wc io dq inf wh hwc hio hdq hinf hwh eager => by
      have hle : knotRec wc io dq inf wh eager ⊑ pureFns mode eager env :=
        ⟨fun c d e => (hwc eager).1 d e c, (hwh eager).1, (hinf eager).1, (hdq eager).1,
          (hdq true).1, (hio eager).1⟩
      have hsat : CoreFns.Sat Qwc Qwh Qinf Qio Qdq (knotRec wc io dq inf wh eager) eager :=
        ⟨⟨fun c d e v => (hwc eager).2 d e c v, (hwh eager).2, (hdq eager).2, (hdq true).2,
          (hio eager).2⟩, (hinf eager).2⟩
      refine ⟨fun d e => ?_, fun d e v hv => sinf _ eager hsat (.of_le hle) d e v hv⟩
      show _ ⊑ inferTypeCore mode eager env d e
      rw [inferTypeCore_unfold]
      exact inferBody.record_monotone _ id monotone_id env d e _ _ hle)
    (fun wc io dq wh hwc hio hdq hwh eager => by
      have hle : (knotRec wc io dq io wh eager).ioView ⊑ pureFnsIO mode eager env :=
        ⟨fun c d e => (hwc eager).1 d e c, (hwh eager).1, (hio eager).1, (hdq eager).1,
          (hdq true).1, (hio eager).1⟩
      have hsat : CoreFns.SatIO Qwc Qwh Qio Qdq (knotRec wc io dq io wh eager) eager :=
        ⟨fun c d e v => (hwc eager).2 d e c v, (hwh eager).2, (hdq eager).2, (hdq true).2,
          (hio eager).2⟩
      refine ⟨fun d e => ?_, fun d e v hv => sio _ eager hsat (.of_le hle) d e v hv⟩
      show _ ⊑ inferTypeIO mode eager env d e
      rw [inferTypeIO_unfold]
      exact inferBodyIO.record_monotone _ id monotone_id env d e _ _ hle)
    (fun wc io dq inf wh hwc hio hdq hinf hwh eager => by
      have hle : knotRec wc io dq inf wh eager ⊑ pureFns mode eager env :=
        ⟨fun c d e => (hwc eager).1 d e c, (hwh eager).1, (hinf eager).1, (hdq eager).1,
          (hdq true).1, (hio eager).1⟩
      have hsat : CoreFns.Sat Qwc Qwh Qinf Qio Qdq (knotRec wc io dq inf wh eager) eager :=
        ⟨⟨fun c d e v => (hwc eager).2 d e c v, (hwh eager).2, (hdq eager).2, (hdq true).2,
          (hio eager).2⟩, (hinf eager).2⟩
      refine ⟨fun d a b => ?_, fun d a b v hv => sdq _ eager hsat (.of_le hle) d a b v hv⟩
      show _ ⊑ isDefEqCore mode eager env d a b
      rw [isDefEqCore_unfold]
      exact defeqBody.record_monotone _ mode eager id monotone_id env d a b _ _ hle)
  intro eager
  obtain ⟨hwc, hwh, hinf, hdq, hio⟩ := h eager
  exact ⟨⟨fun c d e v => hwc.2 d e c v, hwh.2, hdq.2, (h true).2.2.2.1.2, hio.2⟩, hinf.2⟩

end SatLe

/-! ## Knot induction with the knot below every step

`knot_induct_le` is `knot_induct` whose steps also see that the approximation
record lies below the knot in the flat order: wherever the approximation is
defined it agrees with the knot, so a step may use every result of the
approximation as the knot's own (successes *and* errors), and knot-level
lemmas proved earlier apply.  `knot_induct_sat_le` is its special case for
success claims, exposed as `CoreFns.SuccLe`. -/

/-- The approximation record of `knot_induct`'s premises lies below the knot. -/
private theorem knotRec_le {mode : CheckMode} {env : Env} {wc io dq inf wh}
    (hwc : ∀ e, wc e ⊑ fun d x c => whnfCore mode e env d x c)
    (hwh : ∀ e, wh e ⊑ whnf mode e env) (hinf : ∀ e, inf e ⊑ inferTypeCore mode e env)
    (hdq : ∀ e, dq e ⊑ isDefEqCore mode e env) (hio : ∀ e, io e ⊑ inferTypeIO mode e env)
    (eager : Bool) : knotRec wc io dq inf wh eager ⊑ pureFns mode eager env :=
  ⟨fun c d e => hwc eager d e c, hwh eager, hinf eager, hdq eager, hdq true, hio eager⟩

/-- The io step's record (its `infer` slot is the io approximation) lies below
the knot's io view. -/
private theorem knotRec_ioView_le {mode : CheckMode} {env : Env} {wc io dq wh}
    (hwc : ∀ e, wc e ⊑ fun d x c => whnfCore mode e env d x c)
    (hwh : ∀ e, wh e ⊑ whnf mode e env)
    (hdq : ∀ e, dq e ⊑ isDefEqCore mode e env) (hio : ∀ e, io e ⊑ inferTypeIO mode e env)
    (eager : Bool) : (knotRec wc io dq io wh eager).ioView ⊑ pureFnsIO mode eager env :=
  ⟨fun c d e => hwc eager d e c, hwh eager, hio eager, hdq eager, hdq true, hio eager⟩

/-- **Knot induction, the knot in view.**  As `knot_induct`; every step
also gets that the approximation record lies below the knot (`⊑`, at every
flag; for the io step, its record below the knot's io view). -/
theorem knot_induct_le (mode : CheckMode) (env : Env)
    (Pwc : Bool → (Nat → Expr → Bool → CheckM Expr) → Prop)
    (Pwh Pinf Pio : Bool → (Nat → Expr → CheckM Expr) → Prop)
    (Pdq : Bool → (Nat → Expr → Expr → CheckM Bool) → Prop)
    (awc : ∀ eager, admissible (Pwc eager)) (awh : ∀ eager, admissible (Pwh eager))
    (ainf : ∀ eager, admissible (Pinf eager)) (aio : ∀ eager, admissible (Pio eager))
    (adq : ∀ eager, admissible (Pdq eager))
    (swc : ∀ wc io dq inf wh, (∀ e, Pwc e (wc e)) → (∀ e, Pio e (io e)) → (∀ e, Pdq e (dq e)) →
      (∀ e, Pinf e (inf e)) → (∀ e, Pwh e (wh e)) →
      (∀ e, knotRec wc io dq inf wh e ⊑ pureFns mode e env) →
      ∀ eager, Pwc eager fun d e c => whnfCoreBody mode (knotRec wc io dq inf wh eager) env c d e)
    (swh : ∀ wc io dq inf wh, (∀ e, Pwc e (wc e)) → (∀ e, Pio e (io e)) → (∀ e, Pdq e (dq e)) →
      (∀ e, Pinf e (inf e)) → (∀ e, Pwh e (wh e)) →
      (∀ e, knotRec wc io dq inf wh e ⊑ pureFns mode e env) →
      ∀ eager, Pwh eager (whnfBody (knotRec wc io dq inf wh eager) env))
    (sinf : ∀ wc io dq inf wh, (∀ e, Pwc e (wc e)) → (∀ e, Pio e (io e)) → (∀ e, Pdq e (dq e)) →
      (∀ e, Pinf e (inf e)) → (∀ e, Pwh e (wh e)) →
      (∀ e, knotRec wc io dq inf wh e ⊑ pureFns mode e env) →
      ∀ eager, Pinf eager (inferBody (knotRec wc io dq inf wh eager) env))
    (sio : ∀ wc io dq wh, (∀ e, Pwc e (wc e)) → (∀ e, Pio e (io e)) → (∀ e, Pdq e (dq e)) →
      (∀ e, Pwh e (wh e)) →
      (∀ e, (knotRec wc io dq io wh e).ioView ⊑ pureFnsIO mode e env) →
      ∀ eager, Pio eager (inferBodyIO (knotRec wc io dq io wh eager).ioView env))
    (sdq : ∀ wc io dq inf wh, (∀ e, Pwc e (wc e)) → (∀ e, Pio e (io e)) → (∀ e, Pdq e (dq e)) →
      (∀ e, Pinf e (inf e)) → (∀ e, Pwh e (wh e)) →
      (∀ e, knotRec wc io dq inf wh e ⊑ pureFns mode e env) →
      ∀ eager, Pdq eager (defeqBody mode eager (knotRec wc io dq inf wh eager) env)) :
    ∀ eager, Pwc eager (fun d e c => whnfCore mode eager env d e c) ∧ Pwh eager (whnf mode eager env) ∧
      Pinf eager (inferTypeCore mode eager env) ∧ Pdq eager (isDefEqCore mode eager env) ∧
      Pio eager (inferTypeIO mode eager env) := by
  have h := knot_induct mode env
    (fun eager wc => wc ⊑ (fun d e c => whnfCore mode eager env d e c) ∧ Pwc eager wc)
    (fun eager wh => wh ⊑ whnf mode eager env ∧ Pwh eager wh)
    (fun eager inf => inf ⊑ inferTypeCore mode eager env ∧ Pinf eager inf)
    (fun eager io => io ⊑ inferTypeIO mode eager env ∧ Pio eager io)
    (fun eager dq => dq ⊑ isDefEqCore mode eager env ∧ Pdq eager dq)
    (fun e => admissible_and _ _ (admissible_le _) (awc e))
    (fun e => admissible_and _ _ (admissible_le _) (awh e))
    (fun e => admissible_and _ _ (admissible_le _) (ainf e))
    (fun e => admissible_and _ _ (admissible_le _) (aio e))
    (fun e => admissible_and _ _ (admissible_le _) (adq e))
    (fun wc io dq inf wh hwc hio hdq hinf hwh eager => by
      have hle := knotRec_le (fun e => (hwc e).1) (fun e => (hwh e).1) (fun e => (hinf e).1)
        (fun e => (hdq e).1) (fun e => (hio e).1)
      refine ⟨fun d e c => ?_, swc wc io dq inf wh (fun e => (hwc e).2) (fun e => (hio e).2)
        (fun e => (hdq e).2) (fun e => (hinf e).2) (fun e => (hwh e).2) hle eager⟩
      show _ ⊑ whnfCore mode eager env d e c
      rw [whnfCore_unfold]
      exact whnfCoreBody.record_monotone _ mode id monotone_id env c d e _ _ (hle eager))
    (fun wc io dq inf wh hwc hio hdq hinf hwh eager => by
      have hle := knotRec_le (fun e => (hwc e).1) (fun e => (hwh e).1) (fun e => (hinf e).1)
        (fun e => (hdq e).1) (fun e => (hio e).1)
      refine ⟨fun d e => ?_, swh wc io dq inf wh (fun e => (hwc e).2) (fun e => (hio e).2)
        (fun e => (hdq e).2) (fun e => (hinf e).2) (fun e => (hwh e).2) hle eager⟩
      show _ ⊑ whnf mode eager env d e
      rw [whnf_unfold]
      exact whnfBody.record_monotone _ id monotone_id env d e _ _ (hle eager))
    (fun wc io dq inf wh hwc hio hdq hinf hwh eager => by
      have hle := knotRec_le (fun e => (hwc e).1) (fun e => (hwh e).1) (fun e => (hinf e).1)
        (fun e => (hdq e).1) (fun e => (hio e).1)
      refine ⟨fun d e => ?_, sinf wc io dq inf wh (fun e => (hwc e).2) (fun e => (hio e).2)
        (fun e => (hdq e).2) (fun e => (hinf e).2) (fun e => (hwh e).2) hle eager⟩
      show _ ⊑ inferTypeCore mode eager env d e
      rw [inferTypeCore_unfold]
      exact inferBody.record_monotone _ id monotone_id env d e _ _ (hle eager))
    (fun wc io dq wh hwc hio hdq hwh eager => by
      have hle := knotRec_ioView_le (fun e => (hwc e).1) (fun e => (hwh e).1)
        (fun e => (hdq e).1) (fun e => (hio e).1)
      refine ⟨fun d e => ?_, sio wc io dq wh (fun e => (hwc e).2) (fun e => (hio e).2)
        (fun e => (hdq e).2) (fun e => (hwh e).2) hle eager⟩
      show _ ⊑ inferTypeIO mode eager env d e
      rw [inferTypeIO_unfold]
      exact inferBodyIO.record_monotone _ id monotone_id env d e _ _ (hle eager))
    (fun wc io dq inf wh hwc hio hdq hinf hwh eager => by
      have hle := knotRec_le (fun e => (hwc e).1) (fun e => (hwh e).1) (fun e => (hinf e).1)
        (fun e => (hdq e).1) (fun e => (hio e).1)
      refine ⟨fun d a b => ?_, sdq wc io dq inf wh (fun e => (hwc e).2) (fun e => (hio e).2)
        (fun e => (hdq e).2) (fun e => (hinf e).2) (fun e => (hwh e).2) hle eager⟩
      show _ ⊑ isDefEqCore mode eager env d a b
      rw [isDefEqCore_unfold]
      exact defeqBody.record_monotone _ mode eager id monotone_id env d a b _ _ (hle eager))
  intro eager
  obtain ⟨hwc, hwh, hinf, hdq, hio⟩ := h eager
  exact ⟨hwc.2, hwh.2, hinf.2, hdq.2, hio.2⟩

/-! ## Knot induction over the restricted knot

The call-precise form: no approximation in sight.  `CoreFns.restrict` is the
knot with every success that violates the claims replaced by ⊥.  A body run
over it sees, at each recursive call that answers, exactly "the knot's call
answered `w`, and `w` satisfies the claim" (`CheckM.restrictTo_ok`) — the
hypotheses functional induction gives at a recursive call.  If every body over
the restricted knot satisfies its claim, the knot does
(`knot_induct_restrict`): any approximation that satisfies the claims and lies
below the knot lies below the restricted knot, and the bodies are monotone. -/

open Classical in
/-- Keep a success only where it satisfies `Q`; other results stay. -/
noncomputable def CheckM.restrictTo {α : Type} (Q : α → Prop) (x : CheckM α) : CheckM α :=
  match x with
  | .ok v => if Q v then .ok v else CheckM.bot
  | .error e => .error e

@[simp] theorem CheckM.restrictTo_ok {α : Type} {Q : α → Prop} {x : CheckM α} {v : α} :
    CheckM.restrictTo Q x = .ok v ↔ x = .ok v ∧ Q v := by
  cases x with
  | error e => simp [CheckM.restrictTo]
  | ok w =>
    by_cases hq : Q w
    · simp only [CheckM.restrictTo, hq, ite_true, Except.ok.injEq]
      exact ⟨fun h => h ▸ ⟨rfl, hq⟩, fun h => h.1⟩
    · simp only [CheckM.restrictTo, hq, ite_false, CheckM.bot, reduceCtorEq, Except.ok.injEq,
        false_iff, not_and]
      exact fun h => h ▸ hq

/-- Below `x`, and satisfying `Q` wherever it succeeds: below `restrictTo Q x`. -/
theorem CheckM.le_restrictTo {α : Type} {Q : α → Prop} {x y : CheckM α} (h : y ⊑ x)
    (hq : ∀ v, y = .ok v → Q v) : y ⊑ CheckM.restrictTo Q x := by
  by_cases hy : y = CheckM.bot
  · rw [hy]; exact FlatOrder.rel.bot
  · have := CheckM.flat_eq_of_le h hy
    subst this
    cases hx : y with
    | error e => simp only [CheckM.restrictTo]; exact FlatOrder.rel.refl
    | ok w =>
      simp only [CheckM.restrictTo, hq w hx, ite_true]; exact FlatOrder.rel.refl

section Restrict
variable (Qwc : Bool → Nat → Expr → Bool → Expr → Prop)
  (Qwh Qinf Qio : Bool → Nat → Expr → Expr → Prop)
  (Qdq : Bool → Nat → Expr → Expr → Bool → Prop)

/-- The knot record with every success that violates the claims cut to ⊥
(the eager slot restricted by the claims at `eager := true`). -/
@[expose] noncomputable def CoreFns.restrict (r : CoreFns CheckM) (eager : Bool) : CoreFns CheckM :=
  { whnfCore := fun c d e => CheckM.restrictTo (Qwc eager d e c) (r.whnfCore c d e)
    whnf := fun d e => CheckM.restrictTo (Qwh eager d e) (r.whnf d e)
    infer := fun d e => CheckM.restrictTo (Qinf eager d e) (r.infer d e)
    defeq := fun d a b => CheckM.restrictTo (Qdq eager d a b) (r.defeq d a b)
    defeqE := fun d a b => CheckM.restrictTo (Qdq true d a b) (r.defeqE d a b)
    inferIO := fun d e => CheckM.restrictTo (Qio eager d e) (r.inferIO d e) }

/-- **Knot induction over the restricted knot.**  Every body, run over the knot
restricted to the claims, satisfies its claim: then the knot satisfies the
claims.  The io body runs over the restricted knot's io view (its `infer` slot
is the restricted io slot). -/
theorem knot_induct_restrict (mode : CheckMode) (env : Env)
    (swc : ∀ eager c d e v, whnfCoreBody mode
      (CoreFns.restrict Qwc Qwh Qinf Qio Qdq (pureFns mode eager env) eager) env c d e = .ok v →
      Qwc eager d e c v)
    (swh : ∀ eager d e v, whnfBody
      (CoreFns.restrict Qwc Qwh Qinf Qio Qdq (pureFns mode eager env) eager) env d e = .ok v →
      Qwh eager d e v)
    (sinf : ∀ eager d e v, inferBody
      (CoreFns.restrict Qwc Qwh Qinf Qio Qdq (pureFns mode eager env) eager) env d e = .ok v →
      Qinf eager d e v)
    (sio : ∀ eager d e v, inferBodyIO
      (CoreFns.restrict Qwc Qwh Qinf Qio Qdq (pureFns mode eager env) eager).ioView env d e =
        .ok v → Qio eager d e v)
    (sdq : ∀ eager d a b v, defeqBody mode eager
      (CoreFns.restrict Qwc Qwh Qinf Qio Qdq (pureFns mode eager env) eager) env d a b = .ok v →
      Qdq eager d a b v) :
    ∀ eager, CoreFns.Sat Qwc Qwh Qinf Qio Qdq (pureFns mode eager env) eager := by
  -- the approximation below the restricted knot, from `⊑ knot` and its claims
  have hR : ∀ (wc io dq inf wh) (eager : Bool),
      (∀ e d x c v, wc e d x c = .ok v → Qwc e d x c v) →
      (∀ e d x v, wh e d x = .ok v → Qwh e d x v) →
      (∀ e d x v, inf e d x = .ok v → Qinf e d x v) →
      (∀ e d a b v, dq e d a b = .ok v → Qdq e d a b v) →
      (∀ e d x v, io e d x = .ok v → Qio e d x v) →
      knotRec wc io dq inf wh eager ⊑ pureFns mode eager env →
      knotRec wc io dq inf wh eager ⊑
        CoreFns.restrict Qwc Qwh Qinf Qio Qdq (pureFns mode eager env) eager :=
    fun wc io dq inf wh eager hwc hwh hinf hdq hio hle =>
      ⟨fun c d e => CheckM.le_restrictTo (hle.1 c d e) (hwc eager d e c),
       fun d e => CheckM.le_restrictTo (hle.2.1 d e) (hwh eager d e),
       fun d e => CheckM.le_restrictTo (hle.2.2.1 d e) (hinf eager d e),
       fun d a b => CheckM.le_restrictTo (hle.2.2.2.1 d a b) (hdq eager d a b),
       fun d a b => CheckM.le_restrictTo (hle.2.2.2.2.1 d a b) (hdq true d a b),
       fun d e => CheckM.le_restrictTo (hle.2.2.2.2.2 d e) (hio eager d e)⟩
  have h := knot_induct_le mode env
    (fun eager wc => ∀ d e c v, wc d e c = .ok v → Qwc eager d e c v)
    (fun eager wh => ∀ d e v, wh d e = .ok v → Qwh eager d e v)
    (fun eager inf => ∀ d e v, inf d e = .ok v → Qinf eager d e v)
    (fun eager io => ∀ d e v, io d e = .ok v → Qio eager d e v)
    (fun eager dq => ∀ d a b v, dq d a b = .ok v → Qdq eager d a b v)
    (fun _ => CheckM.admissible_runs3 _) (fun _ => CheckM.admissible_runs2 _)
    (fun _ => CheckM.admissible_runs2 _) (fun _ => CheckM.admissible_runs2 _)
    (fun _ => CheckM.admissible_runs3 _)
    (fun wc io dq inf wh hwc hio hdq hinf hwh hle eager d e c v hv =>
      swc eager c d e v (CheckM.ok_of_le
        (whnfCoreBody.record_monotone _ mode id monotone_id env c d e _ _
          (hR wc io dq inf wh eager hwc hwh hinf hdq hio (hle eager))) hv))
    (fun wc io dq inf wh hwc hio hdq hinf hwh hle eager d e v hv =>
      swh eager d e v (CheckM.ok_of_le
        (whnfBody.record_monotone _ id monotone_id env d e _ _
          (hR wc io dq inf wh eager hwc hwh hinf hdq hio (hle eager))) hv))
    (fun wc io dq inf wh hwc hio hdq hinf hwh hle eager d e v hv =>
      sinf eager d e v (CheckM.ok_of_le
        (inferBody.record_monotone _ id monotone_id env d e _ _
          (hR wc io dq inf wh eager hwc hwh hinf hdq hio (hle eager))) hv))
    (fun wc io dq wh hwc hio hdq hwh hle eager d e v hv => by
      have hle' : (knotRec wc io dq io wh eager).ioView ⊑
          (CoreFns.restrict Qwc Qwh Qinf Qio Qdq (pureFns mode eager env) eager).ioView :=
        let h := hle eager
        ⟨fun c d e => CheckM.le_restrictTo (h.1 c d e) (hwc eager d e c),
         fun d e => CheckM.le_restrictTo (h.2.1 d e) (hwh eager d e),
         fun d e => CheckM.le_restrictTo (h.2.2.1 d e) (hio eager d e),
         fun d a b => CheckM.le_restrictTo (h.2.2.2.1 d a b) (hdq eager d a b),
         fun d a b => CheckM.le_restrictTo (h.2.2.2.2.1 d a b) (hdq true d a b),
         fun d e => CheckM.le_restrictTo (h.2.2.2.2.2 d e) (hio eager d e)⟩
      exact sio eager d e v (CheckM.ok_of_le
        (inferBodyIO.record_monotone _ id monotone_id env d e _ _ hle') hv))
    (fun wc io dq inf wh hwc hio hdq hinf hwh hle eager d a b v hv =>
      sdq eager d a b v (CheckM.ok_of_le
        (defeqBody.record_monotone _ mode eager id monotone_id env d a b _ _
          (hR wc io dq inf wh eager hwc hwh hinf hdq hio (hle eager))) hv))
  intro eager
  obtain ⟨hwc, hwh, hinf, hdq, hio⟩ := h eager
  exact ⟨⟨fun c d e v => hwc d e c v, hwh, hdq, (h true).2.2.2.1, hio⟩, hinf⟩

end Restrict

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
        rw [CheckM.flat_eq_of_le (mex _ _ hle) hnex, hP gy hgy]
      · -- gy below gx: gy's non-⊥ value persists at gx
        rw [hP gx hgx, ← CheckM.flat_eq_of_le (mey _ _ hle) hney]

/-- Two-point admissibility at one slot of two arguments: the run at
`(a, b)` is related by `φ` to the run at `(a', b')` (e.g. a run at
depth `d + 1` on a shifted term against the run at depth `d`). -/
theorem admissible_apply2_eq {A : Sort u} {B : Sort v} {β : Type} (a a' : A) (b b' : B)
    (φ : CheckM β → CheckM β) (hφ : φ CheckM.bot = CheckM.bot) :
    admissible (fun f : A → B → CheckM β => f a b = φ (f a' b')) :=
  admissible_two_point (fun f : A → B → CheckM β => f a b) (fun f => f a' b')
    ((attained_apply b).comp_apply a) ((attained_apply b').comp_apply a')
    (monotone_apply b _ (monotone_apply a _ monotone_id))
    (monotone_apply b' _ (monotone_apply a' _ monotone_id)) φ hφ

/-- Two-point admissibility at one slot of three arguments. -/
theorem admissible_apply3_eq {A : Sort u} {B : Sort v} {C : Sort w} {β : Type}
    (a a' : A) (b b' : B) (c c' : C)
    (φ : CheckM β → CheckM β) (hφ : φ CheckM.bot = CheckM.bot) :
    admissible (fun f : A → B → C → CheckM β => f a b c = φ (f a' b' c')) :=
  admissible_two_point (fun f : A → B → C → CheckM β => f a b c) (fun f => f a' b' c')
    (((attained_apply c).comp_apply b).comp_apply a)
    (((attained_apply c').comp_apply b').comp_apply a')
    (monotone_apply c _ (monotone_apply b _ (monotone_apply a _ monotone_id)))
    (monotone_apply c' _ (monotone_apply b' _ (monotone_apply a' _ monotone_id))) φ hφ

/-- `Except.map` keeps ⊥ (an error), so it is a `φ` of `admissible_two_point`. -/
theorem CheckM.map_bot {α β : Type} (σ : α → β) :
    (CheckM.bot : CheckM α).map σ = CheckM.bot := rfl

end ConLeche
