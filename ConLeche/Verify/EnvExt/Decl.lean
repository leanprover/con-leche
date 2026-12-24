module

public import ConLeche.Verify.EnvExt
public import ConLeche.Verify.CheckDeclInv
import ConLeche.Verify.EnvWF
import ConLeche.Verify.ExceptBind

public section

/-!
# A record's check does not see an extension of the environment (task #683, experiment)

The record level of `knot_ext`: a record accepted at an extension `env₂` of `env₁`, whose terms
resolve in `env₁`, is accepted at `env₁`, and installs the same constants there.
-/

namespace ConLeche.Verify

open ConLeche

variable {env₁ env₂ : Env} {allow : Bool} {pins : List NatOpPinSet}

/-- A success at the extension is one at the base, the two results related by `R`. -/
def RelTo {α : Type} (R : α → α → Prop) (x₂ x₁ : CheckM α) : Prop :=
  ∀ y₂, x₂ = .ok y₂ → ∃ y₁, x₁ = .ok y₁ ∧ R y₂ y₁

/-- A success at the extension is the same success at the base, with `P`. -/
abbrev RelOk {α : Type} (P : α → Prop) : CheckM α → CheckM α → Prop :=
  RelTo fun y₂ y₁ => y₂ = y₁ ∧ P y₁

theorem Rel.toOk {α : Type} {P : α → Prop} {x₂ x₁ : CheckM α} (h : Rel P x₂ x₁) :
    RelOk P x₂ x₁ := fun y hy => ⟨y, h.1 ▸ hy, rfl, h.2 y (h.1 ▸ hy)⟩

namespace RelTo

variable {α β : Type} {R : α → α → Prop} {S : β → β → Prop}

theorem bind {x₂ x₁ : CheckM α} {k₂ k₁ : α → CheckM β} (hx : RelTo R x₂ x₁)
    (hk : ∀ a₂ a₁, R a₂ a₁ → RelTo S (k₂ a₂) (k₁ a₁)) : RelTo S (x₂ >>= k₂) (x₁ >>= k₁) := by
  intro y hy
  cases h : x₂ with
  | error e => rw [h] at hy; exact nomatch hy
  | ok a =>
    obtain ⟨a₁, h₁, hR⟩ := hx a h
    rw [h] at hy
    rw [h₁]
    exact hk a a₁ hR y hy

theorem ok {a₂ a₁ : α} (h : R a₂ a₁) : RelTo R (pure a₂ : CheckM α) (pure a₁) :=
  fun _ hy => by cases hy; exact ⟨a₁, rfl, h⟩

theorem err {e : CheckError} {x₁ : CheckM α} : RelTo R (throw e) x₁ := fun _ hy => nomatch hy

theorem ite {c : Prop} [Decidable c] {t₂ t₁ f₂ f₁ : CheckM α}
    (ht : c → RelTo R t₂ t₁) (hf : ¬ c → RelTo R f₂ f₁) :
    RelTo R (if c then t₂ else f₂) (if c then t₁ else f₁) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact hf hc

end RelTo

variable (hx : EnvExt env₁ env₂)
include hx

theorem inferType_ext {e : Expr} (d : Nat) (he : Res env₁ e) :
    RelOk (Res env₁) ((pureOps .verified).inferType env₂ d e)
      ((pureOps .verified).inferType env₁ d e) :=
  ((knot_ext .verified hx false).infer d he).toOk

theorem isDefEq_ext {a b : Expr} (d : Nat) (ha : Res env₁ a) (hb : Res env₁ b) :
    RelOk TT ((pureOps .verified).isDefEq env₂ d a b) ((pureOps .verified).isDefEq env₁ d a b) :=
  ((knot_ext .verified hx false).defeq d ha hb).toOk

theorem whnf_ext {e : Expr} (d : Nat) (he : Res env₁ e) :
    RelOk (Res env₁) ((pureOps .verified).whnf env₂ d e) ((pureOps .verified).whnf env₁ d e) :=
  ((knot_ext .verified hx false).whnf d he).toOk

theorem ensureSort_ext {e : Expr} (d : Nat) (he : Res env₁ e) :
    RelOk TT ((pureOps .verified).ensureSort env₂ d e) ((pureOps .verified).ensureSort env₁ d e) :=
  (ensureSort_rel (env₂ := env₂) (knot_ext .verified hx false) d he).toOk

/-- The checks common to all declarations. -/
theorem checkConstantVal_ext {cv : ConstantVal} (a b c : Bool) (ht : Res env₁ cv.type) :
    RelOk TT (checkConstantVal (pureOps .verified) env₂ cv a b c)
      (checkConstantVal (pureOps .verified) env₁ cv a b c) := by
  intro y hy
  have hfr : env₁.find? cv.name = none := by
    cases h : env₁.find? cv.name with
    | none => rfl
    | some ci =>
      simp [checkConstantVal, hx.find _ _ h, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at hy
  have hfr₂ : env₂.find? cv.name = none := by
    cases h : env₂.find? cv.name with
    | none => rfl
    | some ci =>
      simp [checkConstantVal, h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hy
  revert y hy
  show RelOk TT _ _
  have hr₂ : cv.type.constsResolve env₂ = true :=
    Expr.constsResolve_of_find (fun n h => by rw [hx.find_of_isSome h]; exact h) ht
  unfold checkConstantVal
  simp only [hfr, hfr₂, hr₂, show cv.type.constsResolve env₁ = true from ht,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  repeat' first
    | exact RelTo.err
    | exact RelTo.ok ⟨rfl, trivial⟩
    | (refine RelTo.bind (inferType_ext hx 0 ht) ?_
       rintro st _ ⟨rfl, hs⟩
       refine RelTo.bind (ensureSort_ext hx 0 hs) fun _ _ _ => RelTo.ok ⟨rfl, trivial⟩)
    | refine RelTo.ite (fun _ => ?_) (fun _ => ?_)
    | refine RelTo.bind (R := fun _ _ => True) ?_ fun _ _ _ => ?_

/-- **What a record's check pushes**, at the extension and at the base: the same constants and
tables. -/
def Pushes (env₂ env₁ : Env) (y₂ y₁ : Env) : Prop :=
  ∃ L Q, y₂ = env₂.pushDelta L Q ∧ y₁ = env₁.pushDelta L Q

/-- **A theorem's record**, accepted at an extension, is accepted at the base. -/
theorem checkThm_ext {cv : ConstantVal} {value : Expr} (ht : Res env₁ cv.type)
    (hv : Res env₁ value) :
    RelTo (Pushes env₂ env₁)
      (checkDeclKind (pureOps .verified) allow pins env₂ (.thmDecl cv value))
      (checkDeclKind (pureOps .verified) allow pins env₁ (.thmDecl cv value)) := by
  have hr₂ : value.constsResolve env₂ = true :=
    Expr.constsResolve_of_find (fun n h => by rw [hx.find_of_isSome h]; exact h) hv
  simp only [checkDeclKind]
  refine RelTo.bind (checkConstantVal_ext hx false false false ht) fun _ _ _ => ?_
  unfold checkThmVal
  refine RelTo.bind (inferType_ext hx 0 ht) fun st _ ⟨he, hs⟩ => ?_
  subst he
  refine RelTo.bind (ensureSort_ext hx 0 hs) fun u _ ⟨he, _⟩ => ?_
  subst he
  simp only [hr₂, show value.constsResolve env₁ = true from hv, ↓reduceIte]
  repeat' first
    | exact RelTo.err
    | (refine RelTo.bind (inferType_ext hx 0 hv) ?_
       rintro vt _ ⟨rfl, hvt⟩
       refine RelTo.bind (isDefEq_ext hx 0 hvt ht) ?_
       rintro ok _ ⟨rfl, _⟩
       cases ok
       · exact RelTo.err
       · exact RelTo.ok ⟨[.thmInfo cv], [], rfl, rfl⟩)
    | refine RelTo.ite (fun _ => ?_) (fun _ => ?_)
    | refine RelTo.bind (R := fun _ _ => True) ?_ fun _ _ _ => ?_
    | exact RelTo.ok trivial

end ConLeche.Verify
