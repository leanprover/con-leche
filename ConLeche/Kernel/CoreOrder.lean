module

public import ConLeche.Kernel.Core
meta import ConLeche.Kernel.RecordMono

/-!
# The order the pure knot is tied in

The pointwise order on `CoreFns` over the flat order of `CheckM`
(`ConLeche/Kernel/CheckMOrder.lean`), and one derived monotonicity lemma per core body (`@[record_monotone]`), so that
`partial_fixpoint` ties the knot (`ConLeche/Kernel/TypeChecker.lean`) without
fuel, and its `fixpoint_induct` premises are discharged by
`CheckM.admissible_runs*`.
-/

@[expose] public section

namespace ConLeche
open Lean.Order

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
  formerNeverZeroAt iotaCase3At iotaCaseAt majorToCtor
  prepareMajor iotaRec recEtaTele recEtaCert stuckIrrel whnfCoreBody whnfStep
  whnfBody ensureSort checkGuardRows projGuardSort checkProjGuard
  defeqArg inferBody inferBodyIO defeqSpine defeqBindersInner defeqDomain
  defeqBinders quickDefEq defeqOffset tryUnfoldProjApp deltaQuick lazyDeltaStep

/-! The two loops of the comparison are least fixed points themselves, so their
monotonicity in the record is a fixpoint induction. -/

@[partial_fixpoint_monotone]
theorem lazyDeltaReduction.record_monotone {γ : Sort u} [PartialOrder γ] (mode : CheckMode)
    (eager : Bool) (r : γ → CoreFns) (hr : monotone r) (env : Env) (depth : Nat) (a b : Expr) :
    monotone (fun x => lazyDeltaReduction mode eager (r x) env depth a b) := by
  intro x y hxy
  refine lazyDeltaReduction.fixpoint_induct mode eager (r x) env depth
    (fun f => f ⊑ lazyDeltaReduction mode eager (r y) env depth)
    (admissible_le _) (fun f hf a b => ?_) a b
  rw [lazyDeltaReduction.eq_1 mode eager (r y)]
  have ha (e) : (if eager || (!a.hasFvar && !b.hasFvar) then reduceNat (r x) env depth e
      else pure none) ⊑ (if eager || (!a.hasFvar && !b.hasFvar) then reduceNat (r y) env depth e
      else pure none) := by
    split
    · exact reduceNat.record_monotone _ r hr env depth e _ _ hxy
    · exact PartialOrder.rel_refl
  refine CheckM.bind_le (defeqOffset.record_monotone _ r hr depth a b _ _ hxy) fun o => ?_
  cases o with
  | some v => exact PartialOrder.rel_refl
  | none =>
  refine CheckM.bind_le (ha a) fun o => ?_
  cases o with
  | some a₂ =>
    exact CheckM.bind_le (CoreFns.monotone_defeq_app r hr depth a₂ b _ _ hxy)
      fun _ => PartialOrder.rel_refl
  | none =>
  refine CheckM.bind_le (ha b) fun o => ?_
  cases o with
  | some b₂ =>
    exact CheckM.bind_le (CoreFns.monotone_defeq_app r hr depth a b₂ _ _ hxy)
      fun _ => PartialOrder.rel_refl
  | none =>
  refine CheckM.bind_le (lazyDeltaStep.record_monotone _ mode r hr env depth a b _ _ hxy)
    fun st => ?_
  cases st with
  | cont a' b' => exact hf a' b'
  | _ => exact PartialOrder.rel_refl

@[partial_fixpoint_monotone]
theorem lazyDeltaProjReduction.record_monotone {γ : Sort u} [PartialOrder γ] (mode : CheckMode)
    (r : γ → CoreFns) (hr : monotone r) (env : Env) (depth : Nat) (sn : Name) (i : Nat)
    (a b : Expr) :
    monotone (fun x => lazyDeltaProjReduction mode (r x) env depth sn i a b) := by
  intro x y hxy
  refine lazyDeltaProjReduction.fixpoint_induct mode (r x) env depth sn i
    (fun f => f ⊑ lazyDeltaProjReduction mode (r y) env depth sn i)
    (admissible_le _) (fun f hf a b => ?_) a b
  rw [lazyDeltaProjReduction.eq_1 mode (r y)]
  have hd (a b) := CoreFns.monotone_defeq_app r hr depth a b _ _ hxy
  refine CheckM.bind_le (lazyDeltaStep.record_monotone _ mode r hr env depth a b _ _ hxy)
    fun st => ?_
  cases st with
  | cont a' b' => exact hf a' b'
  | eq => exact PartialOrder.rel_refl
  | _ =>
    dsimp only
    cases reduceProjCore mode env sn i a with
    | none => exact hd _ _
    | some x =>
      cases reduceProjCore mode env sn i b with
      | none => exact hd _ _
      | some y => exact hd _ _

attribute [record_monotone] defeqProjPair defeqStuck defeqLazy defeqBody

end ConLeche
