module

public import ConLeche.Kernel.Core
-- `FlatOrder.mk` is not exposed in core, so `admissible_flatOrder`'s
-- hypothesis cannot be discharged from a module without seeing it.
import all Init.Internal.Order.Basic
meta import ConLeche.Kernel.RecordMono

/-!
# Spike: the fuel-free pure knot

A flat order on `CheckM` (bottom: an internal "nontermination" error), the
pointwise order on `CoreFns CheckM`, and the monotonicity lemmas that let
`partial_fixpoint` tie the core bodies without fuel.
-/

@[expose] public section

namespace ConLeche
open Lean.Order

/-- The bottom of the flat order on `CheckM`: what a diverging run is. -/
def CheckM.bot {α : Type} : CheckM α := .error (.internal "nontermination")

instance {α : Type} : PartialOrder (CheckM α) :=
  inferInstanceAs (PartialOrder (FlatOrder (CheckM.bot (α := α))))
instance {α : Type} : CCPO (CheckM α) :=
  inferInstanceAs (CCPO (FlatOrder (CheckM.bot (α := α))))

instance : MonoBind CheckM where
  bind_mono_left h := by
    cases h
    · exact FlatOrder.rel.bot
    · exact FlatOrder.rel.refl
  bind_mono_right {_ _ a _ _} h := by
    cases a
    · exact FlatOrder.rel.refl
    · exact h _

/-- Partial correctness predicates are admissible. -/
theorem CheckM.admissible_eq_ok {α : Type} (P : Prop) (y : α) :
    admissible (fun (x : CheckM α) => x = .ok y → P) := by
  exact admissible_flatOrder (b := (CheckM.bot (α := α)))
    (fun x => x = .ok y → P) (fun h => nomatch (show (CheckM.bot : CheckM α) = .ok y from h))

theorem CheckM.admissible_runs1 {α : Type} {A : Sort u} (Q : A → α → Prop) :
    admissible (fun f : A → CheckM α => ∀ a v, f a = .ok v → Q a v) :=
  admissible_pi_apply (P := fun a (c : CheckM α) => ∀ v, c = .ok v → Q a v)
    (fun a => admissible_pi _ (fun v => CheckM.admissible_eq_ok (Q a v) v))

theorem CheckM.admissible_runs3 {α : Type} {A : Sort u} {B : Sort v} {C : Sort w}
    (Q : A → B → C → α → Prop) :
    admissible (fun f : A → B → C → CheckM α => ∀ a b c v, f a b c = .ok v → Q a b c v) :=
  admissible_pi_apply (P := fun a (g : B → C → CheckM α) => ∀ b c v, g b c = .ok v → Q a b c v)
    (fun a => admissible_pi_apply (P := fun b (g : C → CheckM α) => ∀ c v, g c = .ok v → Q a b c v)
      (fun b => CheckM.admissible_runs1 (Q a b)))

theorem CheckM.admissible_runs4 {α : Type} {A : Sort u} {B : Sort v} {C : Sort w} {D : Sort x}
    (Q : A → B → C → D → α → Prop) :
    admissible (fun f : A → B → C → D → CheckM α => ∀ a b c d v, f a b c d = .ok v → Q a b c d v) :=
  admissible_pi_apply
    (P := fun a (g : B → C → D → CheckM α) => ∀ b c d v, g b c d = .ok v → Q a b c d v)
    (fun a => CheckM.admissible_runs3 (Q a))

/-! ## The order on the record -/

/-- The record as a nested `PProd` of its six slots. -/
abbrev CoreFns.Tup := ((Bool → Nat → Expr → CheckM Expr) ×'
    (Nat → Expr → CheckM Expr) ×' (Nat → Expr → CheckM Expr) ×'
    (Nat → Expr → Expr → CheckM Bool) ×' (Nat → Expr → Expr → CheckM Bool) ×'
    (Nat → Expr → CheckM Expr))

def CoreFns.toTup (r : CoreFns CheckM) : CoreFns.Tup :=
  ⟨r.whnfCore, r.whnf, r.infer, r.defeq, r.defeqE, r.inferIO⟩

instance : PartialOrder (CoreFns CheckM) where
  rel r s := r.toTup ⊑ s.toTup
  rel_refl := PartialOrder.rel_refl
  rel_trans h₁ h₂ := PartialOrder.rel_trans h₁ h₂
  rel_antisymm {r s} h₁ h₂ := by
    have := PartialOrder.rel_antisymm h₁ h₂
    cases r; cases s; cases this; rfl

section
variable {γ : Sort u} [PartialOrder γ]

@[partial_fixpoint_monotone]
theorem CoreFns.monotone_mk
    (a : γ → Bool → Nat → Expr → CheckM Expr) (b c f : γ → Nat → Expr → CheckM Expr)
    (d e : γ → Nat → Expr → Expr → CheckM Bool)
    (ha : monotone a) (hb : monotone b) (hc : monotone c) (hd : monotone d)
    (he : monotone e) (hf : monotone f) :
    monotone (fun x => (CoreFns.mk (a x) (b x) (c x) (d x) (e x) (f x) : CoreFns CheckM)) :=
  fun _ _ h => ⟨ha _ _ h, hb _ _ h, hc _ _ h, hd _ _ h, he _ _ h, hf _ _ h⟩

variable (r : γ → CoreFns CheckM) (hr : monotone r)
include hr

theorem CoreFns.monotone_whnfCore : monotone (fun x => (r x).whnfCore) :=
  fun _ _ h => (hr _ _ h).1
theorem CoreFns.monotone_whnf : monotone (fun x => (r x).whnf) :=
  fun _ _ h => (hr _ _ h).2.1
theorem CoreFns.monotone_infer : monotone (fun x => (r x).infer) :=
  fun _ _ h => (hr _ _ h).2.2.1
theorem CoreFns.monotone_defeq : monotone (fun x => (r x).defeq) :=
  fun _ _ h => (hr _ _ h).2.2.2.1
theorem CoreFns.monotone_defeqE : monotone (fun x => (r x).defeqE) :=
  fun _ _ h => (hr _ _ h).2.2.2.2.1
theorem CoreFns.monotone_inferIO : monotone (fun x => (r x).inferIO) :=
  fun _ _ h => (hr _ _ h).2.2.2.2.2

-- The applied forms, the shape the bodies use (`r.whnf depth e`).
@[partial_fixpoint_monotone]
theorem CoreFns.monotone_whnfCore_app (c d e) :
    monotone (fun x => (r x).whnfCore c d e) :=
  monotone_apply e _ (monotone_apply d _ (monotone_apply c _ (CoreFns.monotone_whnfCore r hr)))
@[partial_fixpoint_monotone]
theorem CoreFns.monotone_whnf_app (d e) : monotone (fun x => (r x).whnf d e) :=
  monotone_apply e _ (monotone_apply d _ (CoreFns.monotone_whnf r hr))
@[partial_fixpoint_monotone]
theorem CoreFns.monotone_infer_app (d e) : monotone (fun x => (r x).infer d e) :=
  monotone_apply e _ (monotone_apply d _ (CoreFns.monotone_infer r hr))
@[partial_fixpoint_monotone]
theorem CoreFns.monotone_defeq_app (d a b) : monotone (fun x => (r x).defeq d a b) :=
  monotone_apply b _ (monotone_apply a _ (monotone_apply d _ (CoreFns.monotone_defeq r hr)))
@[partial_fixpoint_monotone]
theorem CoreFns.monotone_defeqE_app (d a b) : monotone (fun x => (r x).defeqE d a b) :=
  monotone_apply b _ (monotone_apply a _ (monotone_apply d _ (CoreFns.monotone_defeqE r hr)))
@[partial_fixpoint_monotone]
theorem CoreFns.monotone_inferIO_app (d e) : monotone (fun x => (r x).inferIO d e) :=
  monotone_apply e _ (monotone_apply d _ (CoreFns.monotone_inferIO r hr))

@[partial_fixpoint_monotone]
theorem CoreFns.monotone_ioView : monotone (fun x => (r x).ioView) :=
  fun _ _ h => let h := hr _ _ h; ⟨h.1, h.2.1, h.2.2.2.2.2, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end

/-! ## The bodies -/

attribute [record_monotone]
  reduceNat iotaCertsFull defEqList iotaIndexOk proofIrrel propIrrel
  structEtaCertWith structEtaFull structEtaExpand structEtaCert isPropType unitLikeFields
  unitLikeStruct unitLikeLoop structUnitCert etaCert stuckIrrel formerSortLoop
  formerNeverZeroAt iotaCase3At iotaCaseAt familyNeverZeroAt majorToCtor litMajorToCtor
  projLitToCtor prepareMajor iotaRec reduceProjCore whnfCoreBody whnfStep
  whnfLoop whnfBody ensureSort checkGuardRows projGuardSort checkProjGuard
  defeqArg inferBody inferBodyIO defeqSpine defeqBindersInner defeqDomain
  defeqBinders quickDefEq defeqOffset tryUnfoldProjApp deltaQuick lazyDeltaStep
  lazyDeltaReduction lazyDeltaProjReduction defeqProjPair defeqStuck defeqLazy defeqBody

end ConLeche

/-! ## The knot, without fuel -/

namespace ConLeche
namespace Fix

mutual
def whnfCore (mode : CheckMode) (env : Env) (eager : Bool) (c : Bool) (d : Nat) (e : Expr) :
    CheckM Expr :=
  whnfCoreBody mode
    { whnfCore := whnfCore mode env eager, whnf := whnf mode env eager,
      infer := infer mode env eager, defeq := defeq mode env eager,
      defeqE := defeq mode env true, inferIO := inferIO mode env eager } env c d e
partial_fixpoint

def whnf (mode : CheckMode) (env : Env) (eager : Bool) (d : Nat) (e : Expr) : CheckM Expr :=
  whnfBody
    { whnfCore := whnfCore mode env eager, whnf := whnf mode env eager,
      infer := infer mode env eager, defeq := defeq mode env eager,
      defeqE := defeq mode env true, inferIO := inferIO mode env eager } env d e
partial_fixpoint

def infer (mode : CheckMode) (env : Env) (eager : Bool) (d : Nat) (e : Expr) : CheckM Expr :=
  inferBody
    { whnfCore := whnfCore mode env eager, whnf := whnf mode env eager,
      infer := infer mode env eager, defeq := defeq mode env eager,
      defeqE := defeq mode env true, inferIO := inferIO mode env eager } env d e
partial_fixpoint

def defeq (mode : CheckMode) (env : Env) (eager : Bool) (d : Nat) (a b : Expr) :
    CheckM Bool :=
  defeqBody mode eager
    { whnfCore := whnfCore mode env eager, whnf := whnf mode env eager,
      infer := infer mode env eager, defeq := defeq mode env eager,
      defeqE := defeq mode env true, inferIO := inferIO mode env eager } env d a b
partial_fixpoint

def inferIO (mode : CheckMode) (env : Env) (eager : Bool) (d : Nat) (e : Expr) : CheckM Expr :=
  inferBodyIO
    (CoreFns.ioView
      { whnfCore := whnfCore mode env eager, whnf := whnf mode env eager,
        infer := infer mode env eager, defeq := defeq mode env eager,
        defeqE := defeq mode env true, inferIO := inferIO mode env eager }) env d e
partial_fixpoint
end

/-- The fuel-free knot as a record. -/
def fns (mode : CheckMode) (env : Env) (eager : Bool) : CoreFns CheckM :=
  { whnfCore := whnfCore mode env eager, whnf := whnf mode env eager,
    infer := infer mode env eager, defeq := defeq mode env eager,
    defeqE := defeq mode env true, inferIO := inferIO mode env eager }

end Fix
end ConLeche
