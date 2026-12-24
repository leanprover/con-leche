module

public import ConLeche.Kernel.CoreOrder
import ConLeche.Verify.KnotInduct

public section

/-!
# The two loops of the comparison, two runs at once

`lazyDeltaReduction` and `lazyDeltaProjReduction` are least fixed points.  A fact about one run
is a fixpoint induction (`lazyDeltaReduction.fixpoint_induct`, over `CheckM.admissible_runs2`).
A fact that relates two runs, at two records or depths, is an induction over both at once
(`lazyDeltaReduction_induct₂`, `lazyDeltaProjReduction_induct₂`, from `fix_induct_pair`).

One iteration is written with the loop abstracted as `k` and the continuations past each monadic
step named (`ldrOffP` … `ldrStepP`, `ldpStepP`): the inductions' steps, and the cached loops'
simulation (`ConLeche/Verify/Cached/DiscC5.lean`), are stated with these.
-/

namespace ConLeche

open Lean.Order

/-! ## One iteration, in named blocks -/

section Blocks

variable (r : CoreFns) (env : Env) (depth : Nat)

/-- Past the step. -/
@[expose] def ldrStepP (k : Expr → Expr → CheckM LazyRes) (a b : Expr) :
    DeltaStep → CheckM LazyRes
  | .cont a' b' => k a' b'
  | .eq => pure (.verdict true)
  | .diff => pure (.verdict false)
  | .unknown => pure (.unknown a b)

/-- Past the right literal acceleration. -/
@[expose] def ldrNatBP (mode : CheckMode) (k : Expr → Expr → CheckM LazyRes) (a b : Expr) :
    Option Expr → CheckM LazyRes
  | some b₂ => r.defeq depth a b₂ >>= fun v => pure (.verdict v)
  | none => lazyDeltaStep mode r env depth a b >>= ldrStepP k a b

/-- Past the left literal acceleration. -/
@[expose] def ldrNatAP (mode : CheckMode) (eager : Bool) (k : Expr → Expr → CheckM LazyRes)
    (a b : Expr) : Option Expr → CheckM LazyRes
  | some a₂ => r.defeq depth a₂ b >>= fun v => pure (.verdict v)
  | none =>
    (if eager || (!a.hasFvar && !b.hasFvar) then reduceNat r env depth b
      else pure none) >>= ldrNatBP r env depth mode k a b

/-- Past the offset check. -/
@[expose] def ldrOffP (mode : CheckMode) (eager : Bool) (k : Expr → Expr → CheckM LazyRes)
    (a b : Expr) : Option Bool → CheckM LazyRes
  | some v => pure (.verdict v)
  | none =>
    (if eager || (!a.hasFvar && !b.hasFvar) then reduceNat r env depth a
      else pure none) >>= ldrNatAP r env depth mode eager k a b

/-- One iteration of the lazy-delta loop, its blocks named. -/
theorem lazyDeltaReduction_eq (mode : CheckMode) (eager : Bool) (a b : Expr) :
    lazyDeltaReduction mode eager r env depth a b =
      defeqOffset r depth a b >>=
        ldrOffP r env depth mode eager (lazyDeltaReduction mode eager r env depth) a b := by
  rw [lazyDeltaReduction.eq_1]; rfl

/-- Past the step of the loop on two scrutinees. -/
@[expose] def ldpStepP (mode : CheckMode) (sn : Name) (i : Nat) (k : Expr → Expr → CheckM Bool)
    (a b : Expr) : DeltaStep → CheckM Bool
  | .cont a' b' => k a' b'
  | .eq => pure true
  | .diff | .unknown =>
    match reduceProjCore mode env sn i a with
    | some x =>
      match reduceProjCore mode env sn i b with
      | some y => r.defeq depth x y
      | none => r.defeq depth a b
    | none => r.defeq depth a b

/-- One iteration of the loop on two scrutinees, its block named. -/
theorem lazyDeltaProjReduction_eq (mode : CheckMode) (sn : Name) (i : Nat) (a b : Expr) :
    lazyDeltaProjReduction mode r env depth sn i a b =
      lazyDeltaStep mode r env depth a b >>=
        ldpStepP r env depth mode sn i (lazyDeltaProjReduction mode r env depth sn i) a b := by
  rw [lazyDeltaProjReduction.eq_1]; rfl

end Blocks

/-! ## Two runs at once -/

private theorem pprod_le {α : Sort u} {β : Sort v} [CCPO α] [CCPO β] {a a' : α} {b b' : β}
    (h₁ : a ⊑ a') (h₂ : b ⊑ b') : (⟨a, b⟩ : α ×' β) ⊑ ⟨a', b'⟩ := ⟨h₁, h₂⟩

private theorem monotone_fst {α : Sort u} {β : Sort v} [CCPO α] [CCPO β] :
    monotone (PProd.fst : α ×' β → α) := fun _ _ h => h.1

private theorem monotone_snd {α : Sort u} {β : Sort v} [CCPO α] [CCPO β] :
    monotone (PProd.snd : α ×' β → β) := fun _ _ h => h.2

/-- Simultaneous fixpoint induction, over the plain pair (`fix_induct_pair`). -/
theorem fix_induct_prod {α : Sort u} {β : Sort v} [CCPO α] [CCPO β] {f : α → α} {g : β → β}
    (hf : monotone f) (hg : monotone g) (P : α → β → Prop)
    (hadm : admissible (fun p : α ×' β => P p.1 p.2)) (step : ∀ a b, P a b → P (f a) (g b)) :
    P (fix f hf) (fix g hg) :=
  fix_induct_pair hf hg PProd.mk PProd.fst PProd.snd (fun _ _ _ _ => pprod_le)
    monotone_fst monotone_snd (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun p => P p.1 p.2) hadm step

/-- **Two lazy-delta loops at once**: a relation that is admissible for the pair and that one
iteration of both preserves holds of the two loops. -/
theorem lazyDeltaReduction_induct₂ {mode : CheckMode} {eager : Bool} {r₂ r₁ : CoreFns}
    {env₂ env₁ : Env} {d₂ d₁ : Nat}
    (P : (Expr → Expr → CheckM LazyRes) → (Expr → Expr → CheckM LazyRes) → Prop)
    (hadm : admissible (fun p : (Expr → Expr → CheckM LazyRes) ×'
      (Expr → Expr → CheckM LazyRes) => P p.1 p.2))
    (step : ∀ k₂ k₁, P k₂ k₁ →
      P (fun a b => defeqOffset r₂ d₂ a b >>= ldrOffP r₂ env₂ d₂ mode eager k₂ a b)
        (fun a b => defeqOffset r₁ d₁ a b >>= ldrOffP r₁ env₁ d₁ mode eager k₁ a b)) :
    P (lazyDeltaReduction mode eager r₂ env₂ d₂) (lazyDeltaReduction mode eager r₁ env₁ d₁) := by
  delta lazyDeltaReduction
  exact fix_induct_prod _ _ P hadm step

/-- **Two loops on scrutinees at once.** -/
theorem lazyDeltaProjReduction_induct₂ {mode : CheckMode} {r₂ r₁ : CoreFns}
    {env₂ env₁ : Env} {d₂ d₁ : Nat} {sn : Name} {i : Nat}
    (P : (Expr → Expr → CheckM Bool) → (Expr → Expr → CheckM Bool) → Prop)
    (hadm : admissible (fun p : (Expr → Expr → CheckM Bool) ×'
      (Expr → Expr → CheckM Bool) => P p.1 p.2))
    (step : ∀ k₂ k₁, P k₂ k₁ →
      P (fun a b => lazyDeltaStep mode r₂ env₂ d₂ a b >>= ldpStepP r₂ env₂ d₂ mode sn i k₂ a b)
        (fun a b => lazyDeltaStep mode r₁ env₁ d₁ a b >>= ldpStepP r₁ env₁ d₁ mode sn i k₁ a b)) :
    P (lazyDeltaProjReduction mode r₂ env₂ d₂ sn i) (lazyDeltaProjReduction mode r₁ env₁ d₁ sn i) := by
  delta lazyDeltaProjReduction
  exact fix_induct_prod _ _ P hadm step

/-- Agreement of two runs at two points, up to a `φ` that keeps ⊥, is admissible for a pair of
loops. -/
theorem admissible_pair_apply2 {A : Sort u} {B : Sort v} {β : Type} (a a' : A) (b b' : B)
    (φ : CheckM β → CheckM β) (hφ : φ CheckM.bot = CheckM.bot) :
    admissible (fun p : (A → B → CheckM β) ×' (A → B → CheckM β) => p.1 a b = φ (p.2 a' b')) :=
  admissible_two_point (fun p : (A → B → CheckM β) ×' (A → B → CheckM β) => p.1 a b)
    (fun p => p.2 a' b')
    (((attained_apply b).comp_apply a).pprod_fst) (((attained_apply b').comp_apply a').pprod_snd)
    (fun _ _ h => (monotone_fst _ _ h) a b) (fun _ _ h => (monotone_snd _ _ h) a' b') φ hφ

end ConLeche
