module

public import ConLeche.Kernel.Core
-- `FlatOrder.mk` is not exposed in core, so `admissible_flatOrder`'s
-- hypothesis cannot be discharged from a module without seeing it.
import all Init.Internal.Order.Basic
meta import ConLeche.Kernel.RecordMono

/-!
# The order the pure knot is tied in

A flat order on `CheckM` (bottom: an internal "nontermination" error, never
produced by a body), the pointwise order on `CoreFns`, and one derived
monotonicity lemma per core body (`@[record_monotone]`), so that
`partial_fixpoint` ties the knot (`ConLeche/Kernel/TypeChecker.lean`) without
fuel, and its `fixpoint_induct` premises are discharged by
`CheckM.admissible_runs*`.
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

/-- `CheckM.admissible_runs1` at a two-argument slot (`whnf`, `infer`,
`inferIO`: depth and term). -/
theorem CheckM.admissible_runs2 {α : Type} {A : Sort u} {B : Sort v} (Q : A → B → α → Prop) :
    admissible (fun f : A → B → CheckM α => ∀ a b v, f a b = .ok v → Q a b v) :=
  admissible_pi_apply (P := fun a (g : B → CheckM α) => ∀ b v, g b = .ok v → Q a b v)
    (fun a => CheckM.admissible_runs1 (Q a))

theorem CheckM.admissible_runs3 {α : Type} {A : Sort u} {B : Sort v} {C : Sort w}
    (Q : A → B → C → α → Prop) :
    admissible (fun f : A → B → C → CheckM α => ∀ a b c v, f a b c = .ok v → Q a b c v) :=
  admissible_pi_apply (P := fun a (g : B → C → CheckM α) => ∀ b c v, g b c = .ok v → Q a b c v)
    (fun a => admissible_pi_apply (P := fun b (g : C → CheckM α) => ∀ c v, g c = .ok v → Q a b c v)
      (fun b => CheckM.admissible_runs1 (Q a b)))

/-! ## The order on the record -/

/-- The record as a nested `PProd` of its six slots. -/
abbrev CoreFns.Tup := ((Bool → Nat → Expr → CheckM Expr) ×'
    (Nat → Expr → CheckM Expr) ×' (Nat → Expr → CheckM Expr) ×'
    (Nat → Expr → Expr → CheckM Bool) ×' (Nat → Expr → Expr → CheckM Bool) ×'
    (Nat → Expr → CheckM Expr))

def CoreFns.toTup (r : CoreFns) : CoreFns.Tup :=
  ⟨r.whnfCore, r.whnf, r.infer, r.defeq, r.defeqE, r.inferIO⟩

instance : PartialOrder (CoreFns) where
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
    monotone (fun x => (CoreFns.mk (a x) (b x) (c x) (d x) (e x) (f x) : CoreFns)) :=
  fun _ _ h => ⟨ha _ _ h, hb _ _ h, hc _ _ h, hd _ _ h, he _ _ h, hf _ _ h⟩

variable (r : γ → CoreFns) (hr : monotone r)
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
  structEtaCertWith structEtaFull structEtaExpand structEtaCert isPropType majorIsProof unitLikeFields
  unitLikeStruct unitLikeLoop structUnitCert etaCert formerSortLoop
  formerNeverZeroAt iotaCase3At iotaCaseAt familyNeverZeroAt majorToCtor litMajorToCtor
  projLitToCtor prepareMajor iotaRec recEtaTele recEtaCert stuckIrrel reduceProjCore whnfCoreBody whnfStep
  whnfLoop whnfBody ensureSort checkGuardRows projGuardSort checkProjGuard
  defeqArg inferBody inferBodyIO defeqSpine defeqBindersInner defeqDomain
  defeqBinders quickDefEq defeqOffset tryUnfoldProjApp deltaQuick lazyDeltaStep
  lazyDeltaReduction lazyDeltaProjReduction defeqProjPair defeqStuck defeqLazy defeqBody

end ConLeche
