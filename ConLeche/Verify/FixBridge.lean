module

public import ConLeche.Kernel.CoreFix
public import ConLeche.Verify.Fueled
public import ConLeche.Verify.Mono
import all Init.Internal.Order.Basic

/-!
# Spike: the fuel-free knot is reproduced by the fueled knot

`Fix.* = .ok v → ∃ F, (fueled at F) = .ok v`, by one `fixpoint_induct` whose
step cases are the pair-monad body lemmas, instantiated at the relation
"ok on the fuel-free side → ok at some fuel on the fueled side".
-/

public section

namespace ConLeche
open Lean.Order

/-- `c` succeeding with `v` is reproduced by the family `p` at some fuel. -/
@[expose] def FixRuns {α : Type} (c : CheckM α) (p : FueledM α) : Prop :=
  ∀ v, c = .ok v → ∃ F, p.val F = .ok v

@[expose] def fixRel : MonadRel CheckM FueledM where
  R := FixRuns
  pure_rel a := fun v h => ⟨0, h⟩
  bind_rel {α β x₁ x₂ f₁ f₂} hx hf := by
    intro v h
    cases hx1 : x₁ with
    | error e =>
      rw [show (x₁ >>= f₁) = Except.bind x₁ f₁ from rfl, hx1] at h
      exact nomatch h
    | ok a =>
      rw [show (x₁ >>= f₁) = Except.bind x₁ f₁ from rfl, hx1] at h
      obtain ⟨F₁, h₁⟩ := hx a hx1
      obtain ⟨F₂, h₂⟩ := hf a v h
      refine ⟨max F₁ F₂, ?_⟩
      rw [FueledM.atF_bind, x₂.property (Nat.le_max_left F₁ F₂) h₁]
      exact (f₂ a).property (Nat.le_max_right F₁ F₂) h₂
  throw_rel _ := fun _ h => nomatch h

variable {mode : CheckMode} {env : Env}

/-! ## Per-body: a related record gives related bodies -/

section
variable {r : CoreFns CheckM} {eager : Bool}
  (h : FnsRel fixRel r (fueledFns mode eager env))
include h

theorem whnfCoreBody_fix (c : Bool) (d : Nat) (e : Expr) :
    ∀ v, whnfCoreBody mode r env c d e = .ok v → ∃ F, whnfCore mode eager env F d e c = .ok v := by
  intro v hv
  have := (whnfCoreBody mode (pairFns r _ h) env c d e).property
  rw [whnfCoreBody_fst_proj, whnfCoreBody_snd_proj] at this
  obtain ⟨F, hF⟩ := this v hv
  exact ⟨F + 1, by rw [whnfCore_succ, ← whnfCoreBody_atF]; exact hF⟩

theorem whnfBody_fix (d : Nat) (e : Expr) :
    ∀ v, whnfBody r env d e = .ok v → ∃ F, whnf mode eager env F d e = .ok v := by
  intro v hv
  have := (whnfBody (pairFns r _ h) env d e).property
  rw [whnfBody_fst_proj, whnfBody_snd_proj] at this
  obtain ⟨F, hF⟩ := this v hv
  exact ⟨F + 1, by rw [whnf_succ, ← whnfBody_atF]; exact hF⟩

theorem inferBody_fix (d : Nat) (e : Expr) :
    ∀ v, inferBody r env d e = .ok v → ∃ F, inferTypeCore mode eager env F d e = .ok v := by
  intro v hv
  have := (inferBody (pairFns r _ h) env d e).property
  rw [inferBody_fst_proj, inferBody_snd_proj] at this
  obtain ⟨F, hF⟩ := this v hv
  exact ⟨F + 1, by rw [inferTypeCore_succ, ← inferBody_atF]; exact hF⟩

theorem defeqBody_fix (d : Nat) (a b : Expr) :
    ∀ v, defeqBody mode eager r env d a b = .ok v →
      ∃ F, isDefEqCore mode eager env F d a b = .ok v := by
  intro v hv
  have := (defeqBody mode eager (pairFns r _ h) env d a b).property
  rw [defeqBody_fst_proj, defeqBody_snd_proj] at this
  obtain ⟨F, hF⟩ := this v hv
  exact ⟨F + 1, by rw [isDefEqCore_succ, ← defeqBody_atF]; exact hF⟩

theorem inferBodyIO_fix (d : Nat) (e : Expr) :
    ∀ v, inferBodyIO r.ioView env d e = .ok v → ∃ F, inferTypeIO mode eager env F d e = .ok v := by
  intro v hv
  have := (inferBodyIO (pairFns r.ioView _ h.ioView) env d e).property
  rw [inferBodyIO_fst_proj, inferBodyIO_snd_proj] at this
  obtain ⟨F, hF⟩ := this v hv
  exact ⟨F + 1, by rw [inferTypeIO_succ, ← inferBodyIO_atF]; exact hF⟩

end

/-- The record of the approximations is related to the fueled record. -/
theorem approx_rel (wc : Bool → Bool → Nat → Expr → CheckM Expr) (io : Bool → Nat → Expr → CheckM Expr)
    (dq : Bool → Nat → Expr → Expr → CheckM Bool) (inf wh : Bool → Nat → Expr → CheckM Expr)
    (hwc : ∀ eager c d e v, wc eager c d e = .ok v → ∃ F, whnfCore mode eager env F d e c = .ok v)
    (hio : ∀ eager d e v, io eager d e = .ok v → ∃ F, inferTypeIO mode eager env F d e = .ok v)
    (hdq : ∀ eager d a b v, dq eager d a b = .ok v → ∃ F, isDefEqCore mode eager env F d a b = .ok v)
    (hinf : ∀ eager d e v, inf eager d e = .ok v → ∃ F, inferTypeCore mode eager env F d e = .ok v)
    (hwh : ∀ eager d e v, wh eager d e = .ok v → ∃ F, whnf mode eager env F d e = .ok v)
    (eager : Bool) :
    FnsRel fixRel
      { whnfCore := wc eager, whnf := wh eager, infer := inf eager, defeq := dq eager,
        defeqE := dq true, inferIO := io eager } (fueledFns mode eager env) :=
  ⟨fun c d e => hwc eager c d e, fun d e => hwh eager d e, fun d e => hinf eager d e,
   fun d a b => hdq eager d a b,
   fun d a b v hv => by
     obtain ⟨F, hF⟩ := hdq true d a b v hv
     refine ⟨F, ?_⟩
     cases F with
     | zero => exact hF
     | succ F => exact hF,
   fun d e => hio eager d e⟩

/-! ## The knot -/

/-- The five fuel-free entry points are reproduced by the fueled knot. -/
theorem fix_runs_all :
    (∀ eager c d e v, Fix.whnfCore mode env eager c d e = .ok v →
      ∃ F, whnfCore mode eager env F d e c = .ok v) ∧
    (∀ eager d e v, Fix.inferIO mode env eager d e = .ok v →
      ∃ F, inferTypeIO mode eager env F d e = .ok v) ∧
    (∀ eager d a b v, Fix.defeq mode env eager d a b = .ok v →
      ∃ F, isDefEqCore mode eager env F d a b = .ok v) ∧
    (∀ eager d e v, Fix.infer mode env eager d e = .ok v →
      ∃ F, inferTypeCore mode eager env F d e = .ok v) ∧
    (∀ eager d e v, Fix.whnf mode env eager d e = .ok v →
      ∃ F, whnf mode eager env F d e = .ok v) := by
  refine Fix.whnfCore.mutual_fixpoint_induct mode env
    (fun f => ∀ eager c d e v, f eager c d e = .ok v → ∃ F, whnfCore mode eager env F d e c = .ok v)
    (fun f => ∀ eager d e v, f eager d e = .ok v → ∃ F, inferTypeIO mode eager env F d e = .ok v)
    (fun f => ∀ eager d a b v, f eager d a b = .ok v → ∃ F, isDefEqCore mode eager env F d a b = .ok v)
    (fun f => ∀ eager d e v, f eager d e = .ok v → ∃ F, inferTypeCore mode eager env F d e = .ok v)
    (fun f => ∀ eager d e v, f eager d e = .ok v → ∃ F, whnf mode eager env F d e = .ok v)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | exact CheckM.admissible_runs4 _ | exact CheckM.admissible_runs3 _
    | skip
  all_goals intro wc io dq inf wh hwc hio hdq hinf hwh
  all_goals have hR := approx_rel (mode := mode) (env := env) wc io dq inf wh hwc hio hdq hinf hwh
  · exact fun eager c d e => whnfCoreBody_fix (hR eager) c d e
  · exact fun eager d e => inferBodyIO_fix (hR eager) d e
  · exact fun eager d a b => defeqBody_fix (hR eager) d a b
  · exact fun eager d e => inferBody_fix (hR eager) d e
  · exact fun eager d e => whnfBody_fix (hR eager) d e

end ConLeche

/-! ## The converse: the fueled knot approximates the fuel-free one -/

namespace ConLeche

variable {mode : CheckMode} {env : Env}

theorem Fix.fns_whnfCore (eager c d e) :
    (Fix.fns mode env eager).whnfCore c d e = whnfCoreBody mode (Fix.fns mode env eager) env c d e := by
  rw [show (Fix.fns mode env eager).whnfCore c d e = Fix.whnfCore mode env eager c d e from rfl,
    Fix.whnfCore.eq_1]; rfl
theorem Fix.fns_whnf (eager d e) :
    (Fix.fns mode env eager).whnf d e = whnfBody (Fix.fns mode env eager) env d e := by
  rw [show (Fix.fns mode env eager).whnf d e = Fix.whnf mode env eager d e from rfl,
    Fix.whnf.eq_1]; rfl
theorem Fix.fns_infer (eager d e) :
    (Fix.fns mode env eager).infer d e = inferBody (Fix.fns mode env eager) env d e := by
  rw [show (Fix.fns mode env eager).infer d e = Fix.infer mode env eager d e from rfl,
    Fix.infer.eq_1]; rfl
theorem Fix.fns_defeq (eager d a b) :
    (Fix.fns mode env eager).defeq d a b = defeqBody mode eager (Fix.fns mode env eager) env d a b := by
  rw [show (Fix.fns mode env eager).defeq d a b = Fix.defeq mode env eager d a b from rfl,
    Fix.defeq.eq_1]; rfl
theorem Fix.fns_defeqE (eager d a b) :
    (Fix.fns mode env eager).defeqE d a b = defeqBody mode true (Fix.fns mode env true) env d a b := by
  rw [show (Fix.fns mode env eager).defeqE d a b = Fix.defeq mode env true d a b from rfl,
    Fix.defeq.eq_1]; rfl
theorem Fix.fns_inferIO (eager d e) :
    (Fix.fns mode env eager).inferIO d e = inferBodyIO (Fix.fns mode env eager).ioView env d e := by
  rw [show (Fix.fns mode env eager).inferIO d e = Fix.inferIO mode env eager d e from rfl,
    Fix.inferIO.eq_1]; rfl

/-- Every fueled success is a fuel-free success. -/
theorem pureFns_refines_fix : ∀ (F : Nat) (eager : Bool),
    FnsRefines (pureFns mode eager env F) (Fix.fns mode env eager)
  | 0, eager => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intros; intro _ hv
       simp only [pureFns, coreKnot, throw, throwThe, MonadExceptOf.throw] at hv
       exact nomatch hv)
  | F + 1, eager => by
    have ih := pureFns_refines_fix F eager
    have ihE := pureFns_refines_fix F true
    refine ⟨fun c d e => ?_, fun d e => ?_, fun d e => ?_, fun d a b => ?_, fun d a b => ?_,
      fun d e => ?_⟩
    · rw [Fix.fns_whnfCore]; exact whnfCoreBody_mono ih c d e
    · rw [Fix.fns_whnf]; exact whnfBody_mono ih d e
    · rw [Fix.fns_infer]; exact inferBody_mono ih d e
    · rw [Fix.fns_defeq]; exact defeqBody_mono ih d a b
    · rw [Fix.fns_defeqE]; exact defeqBody_mono ihE d a b
    · rw [Fix.fns_inferIO]; exact inferBodyIO_mono ih.ioView d e

/-! ## The equivalences -/

theorem fix_whnf_ok_iff {eager d e v} :
    Fix.whnf mode env eager d e = .ok v ↔ ∃ F, whnf mode eager env F d e = .ok v :=
  ⟨fix_runs_all.2.2.2.2 eager d e v, fun ⟨F, h⟩ => (pureFns_refines_fix F eager).2.1 d e v h⟩

theorem fix_whnfCore_ok_iff {eager c d e v} :
    Fix.whnfCore mode env eager c d e = .ok v ↔ ∃ F, whnfCore mode eager env F d e c = .ok v :=
  ⟨fix_runs_all.1 eager c d e v, fun ⟨F, h⟩ => (pureFns_refines_fix F eager).1 c d e v h⟩

theorem fix_infer_ok_iff {eager d e v} :
    Fix.infer mode env eager d e = .ok v ↔ ∃ F, inferTypeCore mode eager env F d e = .ok v :=
  ⟨fix_runs_all.2.2.2.1 eager d e v, fun ⟨F, h⟩ => (pureFns_refines_fix F eager).2.2.1 d e v h⟩

theorem fix_defeq_ok_iff {eager d a b v} :
    Fix.defeq mode env eager d a b = .ok v ↔ ∃ F, isDefEqCore mode eager env F d a b = .ok v :=
  ⟨fix_runs_all.2.2.1 eager d a b v, fun ⟨F, h⟩ => (pureFns_refines_fix F eager).2.2.2.1 d a b v h⟩

theorem fix_inferIO_ok_iff {eager d e v} :
    Fix.inferIO mode env eager d e = .ok v ↔ ∃ F, inferTypeIO mode eager env F d e = .ok v :=
  ⟨fix_runs_all.2.1 eager d e v, fun ⟨F, h⟩ => (pureFns_refines_fix F eager).2.2.2.2.2 d e v h⟩

end ConLeche
