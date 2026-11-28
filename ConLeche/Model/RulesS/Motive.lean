module

public import ConLeche.Model.Env.EnvModelS
public import ConLeche.Rules.Rel
public import ConLeche.Semantics.Frame

public section

/-!
# The soundness motives over `eval` (task NOTERM, design spike)

The motives of `Model/Rules/Motive.lean`, restated over the one semantics `eval` and the
invariant `WellDenoted` on `Expr`.  What goes:

* the reading premise `denote … e = some ea` and the existence of the reduct's / type's
  reading (`∃ ea', denote … e' = some ea'`): `eval` is total, so a reduct and an inferred
  type always have a value;
* the context `Δa : List Term`, its satisfaction `Sat V Δa ρ`, the structural discipline
  `CtxOkS` and the per-valuation leaf grading `LeavesGr`: all four are `FvarsOk M φ σ e`, at
  the one free-variable valuation `σ` the claim speaks about.

What stays: the frame (`Frame`, now `Sem.Frame`) and the leaf inclusion of the conclusion
(`LeavesSub`), the per-valuation shape, and the conditionality on the point.  Bound variables
are read at `ρ₀`: every subject is closed (`Frame`'s second conjunct), so the valuation is
immaterial (`eval_closed`).

The motives are parametrized by the model `M` alone; a rule that reads the environment's laws
takes the `EnvModelS` whose `M` it is.
-/

namespace ConLeche.Model.RulesS
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- **`Red`'s motive**: a reduction of a framed subject preserves the frame and adds no
leaf; at a valuation where the subject's leaves are placed, the subject is graded and not the
point, the reduct is graded and has the same value. -/
@[expose] def RedSem (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (e e' : Expr) :
    Prop :=
  Frame d e →
  Frame d e' ∧ LeavesSub e' e ∧
    ∀ σ : Nat → V, FvarsOk M φ σ e → WellDenoted M φ σ ρ₀ e → eval M φ σ ρ₀ e ≠ pt →
      WellDenoted M φ σ ρ₀ e' ∧ eval M φ σ ρ₀ e = eval M φ σ ρ₀ e'

/-- `RedSem` without the point condition. -/
@[expose] def RedSemU (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (e e' : Expr) :
    Prop :=
  Frame d e →
  Frame d e' ∧ LeavesSub e' e ∧
    ∀ σ : Nat → V, FvarsOk M φ σ e → WellDenoted M φ σ ρ₀ e →
      WellDenoted M φ σ ρ₀ e' ∧ eval M φ σ ρ₀ e = eval M φ σ ρ₀ e'

/-- **`DefEq`'s motive**: at a valuation where both sides are placed and graded and neither is
the point, they are equal. -/
@[expose] def DefEqSem (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (a b : Expr) :
    Prop :=
  Frame d a → Frame d b →
  ∀ σ : Nat → V, FvarsOk M φ σ a → FvarsOk M φ σ b →
    WellDenoted M φ σ ρ₀ a → WellDenoted M φ σ ρ₀ b →
    eval M φ σ ρ₀ a ≠ pt → eval M φ σ ρ₀ b ≠ pt →
    eval M φ σ ρ₀ a = eval M φ σ ρ₀ b

/-- **`Infer`'s motive at the full grade**: the subject's grading is a conclusion, the type is
a graded type holding the subject. -/
@[expose] def InferSemFull (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (e t : Expr) :
    Prop :=
  Frame d e →
  Frame d t ∧ LeavesSub t e ∧
    ∀ σ : Nat → V, FvarsOk M φ σ e →
      WellDenoted M φ σ ρ₀ e ∧ WellDenotedTy M φ σ ρ₀ t ∧ eval M φ σ ρ₀ e ∈ˢ eval M φ σ ρ₀ t

theorem RedSemU.cond {M : Name → List Nat → V} {φ : Name → Nat} {d : Nat} {e e' : Expr}
    (h : RedSemU M φ d e e') : RedSem M φ d e e' := fun hf =>
  let ⟨hf', hs, hr⟩ := h hf
  ⟨hf', hs, fun σ hσ hg _ => hr σ hσ hg⟩

/-! ## The frame kit (model-free) -/

/-- The application's two frames. -/
theorem Frame.app {d : Nat} {f a : Expr} (h : Frame d (.app f a)) : Frame d f ∧ Frame d a := by
  obtain ⟨hws, hb, hLb⟩ := h
  simp only [Expr.WScoped] at hws
  simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
  exact ⟨⟨hws.1, hb.1, fun l hl => hLb l (by simp [Expr.fvarLeaves, hl])⟩,
    ⟨hws.2, hb.2, fun l hl => hLb l (by simp [Expr.fvarLeaves, hl])⟩⟩

/-- A head's reduct rebuilds the application's frame. -/
theorem Frame.app_fn {d : Nat} {f f' a : Expr} (h : Frame d (.app f a)) (hf' : Frame d f')
    (hsub : LeavesSub f' f) :
    Frame d (.app f' a) ∧ LeavesSub (.app f' a) (.app f a) := by
  obtain ⟨hws, hb, hLb⟩ := h
  obtain ⟨hwf', hbf', hLf'⟩ := hf'
  simp only [Expr.WScoped] at hws
  simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
  refine ⟨⟨by simp only [Expr.WScoped]; exact ⟨hwf', hws.2⟩, by
      simp only [Expr.looseBVarsBounded, Bool.and_eq_true]; exact ⟨hbf', hb.2⟩,
      fun l hl => ?_⟩, fun l hl => ?_⟩
  · simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact hLf' l hl
    · exact hLb l (by simp [Expr.fvarLeaves, hl])
  · simp only [Expr.fvarLeaves, List.mem_append] at hl ⊢
    exact hl.imp (hsub l) id

/-- The two leaf inclusions of an application. -/
theorem LeavesSub.app_fn {f a : Expr} : LeavesSub f (.app f a) := fun l hl => by
  simp [Expr.fvarLeaves, hl]
theorem LeavesSub.app_arg {f a : Expr} : LeavesSub a (.app f a) := fun l hl => by
  simp [Expr.fvarLeaves, hl]
theorem LeavesSub.trans {a b c : Expr} (h₁ : LeavesSub a b) (h₂ : LeavesSub b c) :
    LeavesSub a c := fun l hl => h₂ l (h₁ l hl)

/-- The binder's two frames and two leaf inclusions (λ and ∀ alike). -/
theorem Frame.binder {d : Nat} {ty body e : Expr}
    (he : e = .lam ty body ∨ e = .forallE ty body) (h : Frame d e) :
    Frame d ty ∧ Expr.WScoped d body ∧ body.looseBVarsBounded 1 = true ∧
      Expr.LeavesBounded body ∧ LeavesSub ty e ∧ LeavesSub body e := by
  obtain ⟨hws, hb, hLb⟩ := h
  have hsty : LeavesSub ty e := fun l hl => by
    rcases he with rfl | rfl <;> simp [Expr.fvarLeaves, hl]
  have hsb : LeavesSub body e := fun l hl => by
    rcases he with rfl | rfl <;> simp [Expr.fvarLeaves, hl]
  rcases he with rfl | rfl <;>
  · simp only [Expr.WScoped] at hws
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    exact ⟨⟨hws.1, hb.1, fun l hl => hLb l (hsty l hl)⟩, hws.2, hb.2,
      fun l hl => hLb l (hsb l hl), hsty, hsb⟩

/-- The binder body opened at `fvar d`: framed at `d + 1`, its leaves the body's and the
domain's plus the new one. -/
theorem Frame.open {d : Nat} {ty body : Expr} (hty : Frame d ty) (hwb : Expr.WScoped d body)
    (hbb : body.looseBVarsBounded 1 = true) (hLb : Expr.LeavesBounded body) :
    Frame (d + 1) (body.instantiate1 (.fvar d ty)) :=
  ConLeche.Semantics.frame_open2 hty.1 hty.2.1 hwb hbb hty.2.2 hLb

/-- A body instantiated at a framed closed term: framed, its leaves the body's and the
term's. -/
theorem Frame.inst {d : Nat} {body a : Expr} (hwb : Expr.WScoped d body)
    (hbb : body.looseBVarsBounded 1 = true) (hLb : Expr.LeavesBounded body) (ha : Frame d a) :
    Frame d (body.instantiate1 a) ∧
      ∀ l ∈ (body.instantiate1 a).fvarLeaves, l ∈ body.fvarLeaves ∨ l ∈ a.fvarLeaves := by
  have hsub := fun l (hl : l ∈ (body.instantiate1 a).fvarLeaves) =>
    ConLeche.Expr.fvarLeaves_instantiate1 body 0 hl
  refine ⟨⟨ConLeche.Expr.WScoped.instantiate1_gen ha.1 0 hwb,
    ConLeche.Expr.looseBVarsBounded_instantiate1_gen ha.2.1 hbb, fun l hl => ?_⟩, hsub⟩
  rcases hsub l hl with h | h
  · exact hLb l h
  · exact ha.2.2 l h

/-- A leaf-free term framed at every depth. -/
theorem frame_atom {d : Nat} {e : Expr} (h : e.fvarLeaves = [])
    (hw : Expr.WScoped d e) (hb : e.looseBVarsBounded 0 = true) :
    Frame d e ∧ ∀ (x : Expr), LeavesSub e x :=
  ⟨⟨hw, hb, fun l hl => by rw [h] at hl; exact nomatch hl⟩,
   fun _ l hl => by rw [h] at hl; exact nomatch hl⟩

end ConLeche.Model.RulesS
