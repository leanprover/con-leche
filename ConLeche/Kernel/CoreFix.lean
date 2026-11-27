module

public import ConLeche.Kernel.Core
-- `FlatOrder.mk` is not exposed in core, so `admissible_flatOrder`'s
-- hypothesis cannot be discharged from a module without seeing it.
import all Init.Internal.Order.Basic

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

/-! ## A first body -/

@[partial_fixpoint_monotone]
theorem defEqList_monotone {γ : Sort u} [PartialOrder γ] (r : γ → CoreFns CheckM)
    (hr : monotone r) (env : Env) (depth : Nat) (as bs : List Expr) :
    monotone (fun x => defEqList (r x) env depth as bs) := by
  induction as generalizing bs with
  | nil => cases bs <;> simp only [defEqList] <;> exact monotone_const _
  | cons a as ih =>
    cases bs with
    | nil => simp only [defEqList]; exact monotone_const _
    | cons b bs =>
      simp only [defEqList]
      repeat' (first | assumption | apply ih | monotonicity)

/-! ## All the bodies (generated statements) -/

section
variable {γ : Sort u} [PartialOrder γ]

@[partial_fixpoint_monotone]
theorem reduceNat_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (e : Expr) :
    monotone (fun x => reduceNat (r x) env depth e) := by
  unfold reduceNat; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem iotaCertsFull_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (a3 : Expr) (a4 : List Expr) :
    monotone (fun x => iotaCertsFull (r x) env depth a3 a4) := by
  induction a4 generalizing depth a3 <;> (unfold iotaCertsFull; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption)))

@[partial_fixpoint_monotone]
theorem iotaIndexOk_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (mI : Nat) (rP : Nat) (cnP : Nat) (tyCtor : Expr) (margs : List Expr) (idx : List Expr) :
    monotone (fun x => iotaIndexOk (r x) env depth mI rP cnP tyCtor margs idx) := by
  unfold iotaIndexOk; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem proofIrrel_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (depth : Nat) (a : Expr) (b : Expr) :
    monotone (fun x => proofIrrel (r x) depth a b) := by
  unfold proofIrrel; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem propIrrel_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (a : Expr) (b : Expr) :
    monotone (fun x => propIrrel (r x) env depth a b) := by
  unfold propIrrel; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem structEtaCertWith_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (a : Expr) (b : Expr) (wtb : Expr) :
    monotone (fun x => structEtaCertWith (r x) env depth a b wtb) := by
  unfold structEtaCertWith; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem structEtaFull_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (a : Expr) (b : Expr) :
    monotone (fun x => structEtaFull (r x) env depth a b) := by
  unfold structEtaFull; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem structEtaExpand_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (a2 : Nat) (a3 : Nat) (a4 : Expr) (a5 : Expr) (a6 : Expr) :
    monotone (fun x => structEtaExpand (r x) env a2 a3 a4 a5 a6) := by
  induction a2 generalizing a3 a4 a5 a6 <;> (unfold structEtaExpand; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption)))

@[partial_fixpoint_monotone]
theorem structEtaCert_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (a : Expr) (b : Expr) :
    monotone (fun x => structEtaCert (r x) env depth a b) := by
  unfold structEtaCert; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem isPropType_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (depth : Nat) (T : Expr) :
    monotone (fun x => isPropType (r x) depth T) := by
  unfold isPropType; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem unitLikeFields_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (ul : γ → Nat → Expr → CheckM Bool) (hul : ∀ y0 y1, monotone (fun x => ul x y0 y1)) (a2 : Nat) (a3 : Nat) (a4 : Expr) :
    monotone (fun x => unitLikeFields (r x) (ul x) a2 a3 a4) := by
  induction a2 generalizing a3 a4 <;> (unfold unitLikeFields; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption)))

@[partial_fixpoint_monotone]
theorem unitLikeStruct_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (ul : γ → Nat → Expr → CheckM Bool) (hul : ∀ y0 y1, monotone (fun x => ul x y0 y1)) (env : Env) (depth : Nat) (w : Expr) :
    monotone (fun x => unitLikeStruct (r x) (ul x) env depth w) := by
  unfold unitLikeStruct; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem unitLikeLoop_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (a2 : Nat) (a3 : Nat) (a4 : Expr) :
    monotone (fun x => unitLikeLoop (r x) env a2 a3 a4) := by
  induction a2 generalizing a3 a4 <;> (unfold unitLikeLoop; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption)))

@[partial_fixpoint_monotone]
theorem structUnitCert_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (a : Expr) (b : Expr) :
    monotone (fun x => structUnitCert (r x) env depth a b) := by
  unfold structUnitCert; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem etaCert_monotone (mode : CheckMode) (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (ty₁ : Expr) (body₁ : Expr) (b : Expr) :
    monotone (fun x => etaCert mode (r x) env depth ty₁ body₁ b) := by
  unfold etaCert; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem stuckIrrel_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (a : Expr) (b : Expr) :
    monotone (fun x => stuckIrrel (r x) env depth a b) := by
  unfold stuckIrrel; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem formerSortLoop_monotone (wh : γ → Nat → Expr → CheckM Expr) (hwh : ∀ y0 y1, monotone (fun x => wh x y0 y1)) (a1 : Nat) (a2 : Nat) (a3 : Expr) :
    monotone (fun x => formerSortLoop (wh x) a1 a2 a3) := by
  induction a2 generalizing a1 a3 <;> (unfold formerSortLoop; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption)))

@[partial_fixpoint_monotone]
theorem formerNeverZeroAt_monotone (wh : γ → Nat → Expr → CheckM Expr) (hwh : ∀ y0 y1, monotone (fun x => wh x y0 y1)) (cvT : ConstantVal) (caps : IndCaps) (us : List Level) :
    monotone (fun x => formerNeverZeroAt (wh x) cvT caps us) := by
  unfold formerNeverZeroAt; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem iotaCase3At_mono (wh : γ → Nat → Expr → CheckM Expr) (hwh : ∀ y0 y1, monotone (fun x => wh x y0 y1)) (find? : Name → Option ConstantInfo) (isK : Bool) (induct : Name) (us : List Level) :
    monotone (fun x => iotaCase3At (wh x) find? isK induct us) := by
  unfold iotaCase3At; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem iotaCaseAt_monotone (wh : γ → Nat → Expr → CheckM Expr) (hwh : ∀ y0 y1, monotone (fun x => wh x y0 y1)) (find? : Name → Option ConstantInfo) (isK : Bool) (induct : Name) (us : List Level) :
    monotone (fun x => iotaCaseAt (wh x) find? isK induct us) := by
  unfold iotaCaseAt; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem familyNeverZeroAt_monotone (wh : γ → Nat → Expr → CheckM Expr) (hwh : ∀ y0 y1, monotone (fun x => wh x y0 y1)) (cvT : ConstantVal) (caps : IndCaps) (us : List Level) :
    monotone (fun x => familyNeverZeroAt (wh x) cvT caps us) := by
  unfold familyNeverZeroAt; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem majorToCtor_monotone (mode : CheckMode) (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (recName : Name) (isK : Bool) (rules : List RecRule) (major : Expr) :
    monotone (fun x => majorToCtor mode (r x) env depth recName isK rules major) := by
  unfold majorToCtor; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem litMajorToCtor_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (a3 : Expr) :
    monotone (fun x => litMajorToCtor (r x) env depth a3) := by
  unfold litMajorToCtor; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem projLitToCtor_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (a3 : Expr) :
    monotone (fun x => projLitToCtor (r x) env depth a3) := by
  unfold projLitToCtor; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem prepareMajor_monotone (mode : CheckMode) (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (recName : Name) (isK : Bool) (rules : List RecRule) (major : Expr) :
    monotone (fun x => prepareMajor mode (r x) env depth recName isK rules major) := by
  unfold prepareMajor; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem iotaRec_monotone (mode : CheckMode) (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (e : Expr) :
    monotone (fun x => iotaRec mode (r x) env depth e) := by
  unfold iotaRec; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem reduceProjCore_monotone (mode : CheckMode) (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (sn : Name) (i : Nat) (c : Expr) :
    monotone (fun x => reduceProjCore mode (r x) env depth sn i c) := by
  unfold reduceProjCore; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem whnfCoreBody_monotone (mode : CheckMode) (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (a3 : Bool) (a4 : Nat) (a5 : Expr) :
    monotone (fun x => whnfCoreBody mode (r x) env a3 a4 a5) := by
  unfold whnfCoreBody; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem whnfStep_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (k : γ → Expr → CheckM Expr) (hk : ∀ y0, monotone (fun x => k x y0)) (e : Expr) :
    monotone (fun x => whnfStep (r x) env depth (k x) e) := by
  unfold whnfStep; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem whnfLoop_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (a3 : Nat) (a4 : Expr) :
    monotone (fun x => whnfLoop (r x) env depth a3 a4) := by
  induction a3 generalizing depth a4 <;> (unfold whnfLoop; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption)))

@[partial_fixpoint_monotone]
theorem whnfBody_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (a2 : Nat) (a3 : Expr) :
    monotone (fun x => whnfBody (r x) env a2 a3) := by
  unfold whnfBody; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem ensureSort_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (e : Expr) :
    monotone (fun x => ensureSort (r x) env depth e) := by
  unfold ensureSort; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem checkGuardRows_monotone (inf : γ → Nat → Expr → CheckM Expr) (hinf : ∀ y0 y1, monotone (fun x => inf x y0 y1)) (wh : γ → Nat → Expr → CheckM Expr) (hwh : ∀ y0 y1, monotone (fun x => wh x y0 y1)) (guardSort : Level) (a3 : List (Nat × Expr)) :
    monotone (fun x => checkGuardRows (inf x) (wh x) guardSort a3) := by
  induction a3 generalizing guardSort <;> (unfold checkGuardRows; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption)))

@[partial_fixpoint_monotone]
theorem projGuardSort_monotone (wh : γ → Nat → Expr → CheckM Expr) (hwh : ∀ y0 y1, monotone (fun x => wh x y0 y1)) (cvT : ConstantVal) (caps : IndCaps) (us : List Level) :
    monotone (fun x => projGuardSort (wh x) cvT caps us) := by
  unfold projGuardSort; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem checkProjGuard_monotone (inf : γ → Nat → Expr → CheckM Expr) (hinf : ∀ y0 y1, monotone (fun x => inf x y0 y1)) (wh : γ → Nat → Expr → CheckM Expr) (hwh : ∀ y0 y1, monotone (fun x => wh x y0 y1)) (env : Env) (entry : ProjEntry) (us : List Level) :
    monotone (fun x => checkProjGuard (inf x) (wh x) env entry us) := by
  unfold checkProjGuard; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem defeqArg_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (depth : Nat) (a : Expr) (ta : Expr) (ty : Expr) :
    monotone (fun x => defeqArg (r x) depth a ta ty) := by
  unfold defeqArg; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem inferBody_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (a2 : Nat) (a3 : Expr) :
    monotone (fun x => inferBody (r x) env a2 a3) := by
  unfold inferBody; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem inferBodyIO_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (a2 : Nat) (a3 : Expr) :
    monotone (fun x => inferBodyIO (r x) env a2 a3) := by
  unfold inferBodyIO; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem defeqSpine_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (a : Expr) (b : Expr) :
    monotone (fun x => defeqSpine (r x) env depth a b) := by
  unfold defeqSpine; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem defeqBindersInner_monotone (mode : CheckMode) (r : γ → CoreFns CheckM) (hr : monotone r) (lam : Bool) (depth : Nat) (b₁ : Expr) (b₂ : Expr) :
    monotone (fun x => defeqBindersInner mode (r x) lam depth b₁ b₂) := by
  unfold defeqBindersInner; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem defeqDomain_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (depth : Nat) (fvs : List Expr) (ty₁ : Expr) (ty₂ : Expr) (dom₂ : Expr) :
    monotone (fun x => defeqDomain (r x) depth fvs ty₁ ty₂ dom₂) := by
  unfold defeqDomain; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem defeqBinders_monotone (mode : CheckMode) (r : γ → CoreFns CheckM) (hr : monotone r) (lam : Bool) (a3 : Nat) (a4 : Nat) (a5 : List Expr) (a6 : Expr) (a7 : Expr) (a8 : Expr) (a9 : Expr) :
    monotone (fun x => defeqBinders mode (r x) lam a3 a4 a5 a6 a7 a8 a9) := by
  induction a3 generalizing a4 a5 a6 a7 a8 a9 <;> (unfold defeqBinders; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption)))

@[partial_fixpoint_monotone]
theorem quickDefEq_monotone (mode : CheckMode) (r : γ → CoreFns CheckM) (hr : monotone r) (depth : Nat) (a : Expr) (b : Expr) :
    monotone (fun x => quickDefEq mode (r x) depth a b) := by
  unfold quickDefEq; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem defeqOffset_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (depth : Nat) (a : Expr) (b : Expr) :
    monotone (fun x => defeqOffset (r x) depth a b) := by
  unfold defeqOffset; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem tryUnfoldProjApp_monotone (r : γ → CoreFns CheckM) (hr : monotone r) (depth : Nat) (e : Expr) :
    monotone (fun x => tryUnfoldProjApp (r x) depth e) := by
  unfold tryUnfoldProjApp; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem deltaQuick_monotone (mode : CheckMode) (r : γ → CoreFns CheckM) (hr : monotone r) (depth : Nat) (a : Expr) (b : Expr) :
    monotone (fun x => deltaQuick mode (r x) depth a b) := by
  unfold deltaQuick; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem lazyDeltaStep_monotone (mode : CheckMode) (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (a : Expr) (b : Expr) :
    monotone (fun x => lazyDeltaStep mode (r x) env depth a b) := by
  unfold lazyDeltaStep; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem lazyDeltaReduction_monotone (mode : CheckMode) (eager : Bool) (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (a5 : Nat) (a6 : Expr) (a7 : Expr) :
    monotone (fun x => lazyDeltaReduction mode eager (r x) env depth a5 a6 a7) := by
  induction a5 generalizing depth a6 a7 <;> (unfold lazyDeltaReduction; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption)))

@[partial_fixpoint_monotone]
theorem lazyDeltaProjReduction_monotone (mode : CheckMode) (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (sn : Name) (i : Nat) (a6 : Nat) (a7 : Expr) (a8 : Expr) :
    monotone (fun x => lazyDeltaProjReduction mode (r x) env depth sn i a6 a7 a8) := by
  induction a6 generalizing depth a7 a8 <;> (unfold lazyDeltaProjReduction; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption)))

@[partial_fixpoint_monotone]
theorem defeqProjPair_monotone (mode : CheckMode) (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (a : Expr) (b : Expr) :
    monotone (fun x => defeqProjPair mode (r x) env depth a b) := by
  unfold defeqProjPair; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem defeqStuck_monotone (mode : CheckMode) (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (a : Expr) (b : Expr) :
    monotone (fun x => defeqStuck mode (r x) env depth a b) := by
  unfold defeqStuck; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem defeqLazy_monotone (mode : CheckMode) (eager : Bool) (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (depth : Nat) (a : Expr) (b : Expr) :
    monotone (fun x => defeqLazy mode eager (r x) env depth a b) := by
  unfold defeqLazy; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))

@[partial_fixpoint_monotone]
theorem defeqBody_monotone (mode : CheckMode) (eager : Bool) (r : γ → CoreFns CheckM) (hr : monotone r) (env : Env) (a4 : Nat) (a5 : Expr) (a6 : Expr) :
    monotone (fun x => defeqBody mode eager (r x) env a4 a5 a6) := by
  unfold defeqBody; repeat' (first | monotonicity | assumption | apply_assumption | (injections; subst_vars; apply_assumption))


end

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
