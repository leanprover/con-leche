module

public import ConLeche.Model.Env.EnvModel
public import ConLeche.Model.Rules.IORel
import ConLeche.Rules.Rel
import ConLeche.Semantics.Frame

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
takes the `EnvModel` whose `M` it is.
-/

namespace ConLeche.Model.Rules
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ρ₀)
open ConLeche.SetTheory.Tower (TeleS FitsS)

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

theorem DefEqSem.types {M : Name → List Nat → V} {φ : Name → Nat} {d : Nat} {a b : Expr}
    (h : DefEqSem M φ d a b) (ha : Frame d a) (hb : Frame d b) {σ : Nat → V}
    (hσa : FvarsOk M φ σ a) (hσb : FvarsOk M φ σ b)
    (hta : WellDenotedTy M φ σ ρ₀ a) (htb : WellDenotedTy M φ σ ρ₀ b) :
    eval M φ σ ρ₀ a = eval M φ σ ρ₀ b :=
  h ha hb σ hσa hσb hta.1 htb.1 hta.2.ne_pt htb.2.ne_pt

theorem DefEqSem.atType {M : Name → List Nat → V} {φ : Name → Nat} {d : Nat} {a b : Expr}
    (h : DefEqSem M φ d a b) (ha : Frame d a) (hb : Frame d b) {σ : Nat → V}
    (hσa : FvarsOk M φ σ a) (hσb : FvarsOk M φ σ b)
    (hwa : WellDenoted M φ σ ρ₀ a) (hwb : WellDenoted M φ σ ρ₀ b)
    {T : V} (ht : IsTy T) (hma : eval M φ σ ρ₀ a ∈ˢ T) (hmb : eval M φ σ ρ₀ b ∈ˢ T) :
    eval M φ σ ρ₀ a = eval M φ σ ρ₀ b :=
  ht.eq_of_ne_pt hma hmb (h ha hb σ hσa hσb hwa hwb)

/-- **`Infer`'s motive at the full grade**: the subject's grading is a conclusion, the type is
a graded type holding the subject. -/
@[expose] def InferSemFull (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (e t : Expr) :
    Prop :=
  Frame d e →
  Frame d t ∧ LeavesSub t e ∧
    ∀ σ : Nat → V, FvarsOk M φ σ e →
      WellDenoted M φ σ ρ₀ e ∧ WellDenotedTy M φ σ ρ₀ t ∧ eval M φ σ ρ₀ e ∈ˢ eval M φ σ ρ₀ t

/-- `DefEqSem` without the point condition. -/
@[expose] def DefEqSemU (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (a b : Expr) :
    Prop :=
  Frame d a → Frame d b →
  ∀ σ : Nat → V, FvarsOk M φ σ a → FvarsOk M φ σ b →
    WellDenoted M φ σ ρ₀ a → WellDenoted M φ σ ρ₀ b →
    eval M φ σ ρ₀ a = eval M φ σ ρ₀ b

/-- **`DefEqLams`' motive**: unconditional, the point included (the innermost body-type
comparison puts the two bodies in one type). -/
@[expose] def DefEqLamsSem (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (a b : Expr) :
    Prop :=
  DefEqSemU M φ d a b

/-- **`Infer`'s motive at the io grade**: the subject's grading is a premise; the claim is the
hereditary `IORelN` at the io-inferred type (`Model/Rules/IORel.lean`). -/
@[expose] def InferSemIO (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (e t : Expr) :
    Prop :=
  Frame d e →
  Frame d t ∧ LeavesSub t e ∧
    ∀ σ : Nat → V, FvarsOk M φ σ e → WellDenoted M φ σ ρ₀ e →
      IORelN M φ σ ρ₀ e t (eval M φ σ ρ₀ e)

/-- The grade-dispatched inference motive. -/
@[expose] def InferSem (M : Name → List Nat → V) (φ : Name → Nat) :
    ConLeche.Rules.Grade → Nat → Expr → Expr → Prop
  | .full, d, e, t => InferSemFull M φ d e t
  | .io, d, e, t => InferSemIO M φ d e t

/-- **A proposition's io claim is the point** (proof irrelevance at the io grade). -/
@[expose] def PropPt (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (T : Expr) : Prop :=
  Frame d T →
  ∀ (σ : Nat → V) (v : V), FvarsOk M φ σ T → IORel M φ σ ρ₀ T v → v = pt

/-- **The guard rows' motive** (`GuardRows`). -/
@[expose] def GuardRowsSem {env : Env} (M : Name → List Nat → V) (φ : Name → Nat)
    (guardSort : Level) (rows : List (Nat × Expr)) : Prop :=
  ∀ p ∈ rows, ∃ (t : Expr) (u : Level), InferSemIO M φ p.1 p.2 t ∧
    RedSem M φ p.1 t (.sort u) ∧ ConLeche.Rules.Red env p.1 t (.sort u) ∧
    Level.zeroWhereZero guardSort u = true

/-- **A projection's guard's motive** (`ProjGuard`): at a stored constructor, the typing
law's premise. -/
@[expose] def ProjGuardSem (env : Env) (M : Name → List Nat → V) (φ : Name → Nat)
    (entry : ConLeche.ProjEntry) (us : List Level) : Prop :=
  ∀ (cvC : ConLeche.ConstantVal) (nP nF : Nat) (iT : Name),
    env.find? entry.ctor = some (.ctorInfo cvC nP nF iT) → us.length = cvC.levelParams.length →
    (∀ cvT caps, env.find? entry.structName = some (.indInfo cvT caps) →
      us.length = cvT.levelParams.length) →
    TowerGuardAt env M φ entry us cvC

/-- **The walk to a sort's motive** (`FormerSort`). -/
@[expose] def FormerSortSem (M : Name → List Nat → V) (φ : Name → Nat) (d n : Nat) (e : Expr)
    (s : Level) : Prop :=
  Frame d e →
  ∀ σ : Nat → V, FvarsOk M φ σ e → WellDenoted M φ σ ρ₀ e →
    TowerEndsPt n (eval M φ σ ρ₀ e) (s.eval φ)

/-- **The ι case split's motive** (`IotaCase`). -/
@[expose] def IotaCaseSem (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) (isK : Bool)
    (cvj : ConLeche.ConstantVal) (us : List Level) (c3 : Bool) : Prop :=
  c3 = false → isK = false → FamNZ env M φ cvj us

/-- **The arity-checked telescope's motive**: where the spine's values are graded, the
head's value `f` lies in the telescope's value, its application clauses hold along the spine
and the application is not the point, the spine fits the telescope and the residual is
graded. -/
@[expose] def TeleAritySem (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (ty : Expr)
    (args : List Expr) : Prop :=
  Frame d ty → (∀ x ∈ args, Frame d x) →
  (ty.stripPis args.length).isSome = true ∧
  ∀ σ : Nat → V, FvarsOk M φ σ ty → (∀ x ∈ args, FvarsOk M φ σ x) →
    WellDenoted M φ σ ρ₀ ty → (∀ x ∈ args, WellDenoted M φ σ ρ₀ x) →
    ∀ f : V, f ∈ˢ eval M φ σ ρ₀ ty → SpineOk f (args.map (eval M φ σ ρ₀)) →
      appList f (args.map (eval M φ σ ρ₀)) ≠ pt →
      FitsS (evalTele M φ σ args.length ρ₀ ty) (args.map (eval M φ σ ρ₀)) ∧
        WellDenoted M φ σ (pushList (args.map (eval M φ σ ρ₀)) ρ₀) (piBody args.length ty)

/-- **The checker's substitution-peeling fit** of a spine against a telescope (the old
`TeleFitPA` with its residual graded): each argument's value lies in its domain instantiated
at the earlier arguments, and the residual is graded. -/
@[expose] def PeelFit (M : Name → List Nat → V) (φ : Name → Nat) (σ : Nat → V) :
    Expr → List Expr → Prop
  | T, [] => WellDenoted M φ σ ρ₀ T
  | .forallE A B, a :: as =>
    eval M φ σ ρ₀ a ∈ˢ eval M φ σ ρ₀ A ∧ PeelFit M φ σ (B.instantiate1 a) as
  | _, _ :: _ => False

/-- **`CertsF`' motive**: the full-grade certificate establishes its arguments' grading and
their substitution-peeling fit. -/
@[expose] def CertsFSem (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (ty : Expr)
    (args : List Expr) : Prop :=
  Frame d ty → (∀ x ∈ args, Frame d x) →
  ∀ σ : Nat → V, FvarsOk M φ σ ty → (∀ x ∈ args, FvarsOk M φ σ x) →
    WellDenoted M φ σ ρ₀ ty →
    (∀ x ∈ args, WellDenoted M φ σ ρ₀ x) ∧ PeelFit M φ σ ty args

/-- **`DefEqList`'s motive**: the length, and pointwise equality where neither side is the
point. -/
@[expose] def DefEqListSem (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat)
    (as bs : List Expr) : Prop :=
  as.length = bs.length ∧
  ((∀ x ∈ as, Frame d x) → (∀ x ∈ bs, Frame d x) →
    ∀ σ : Nat → V, (∀ x ∈ as, FvarsOk M φ σ x) → (∀ x ∈ bs, FvarsOk M φ σ x) →
      (∀ x ∈ as, WellDenoted M φ σ ρ₀ x) → (∀ x ∈ bs, WellDenoted M φ σ ρ₀ x) →
      ∀ p ∈ (as.map (eval M φ σ ρ₀)).zip (bs.map (eval M φ σ ρ₀)),
        p.1 ≠ pt → p.2 ≠ pt → p.1 = p.2)

/-- **The unit-like motive** (`UnitLike`): any two members of the graded type are equal. -/
@[expose] def UnitLikeSem (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (T : Expr) :
    Prop :=
  Frame d T →
  ∀ σ : Nat → V, FvarsOk M φ σ T → WellDenotedTy M φ σ ρ₀ T →
    ∀ x y : V, x ∈ˢ eval M φ σ ρ₀ T → y ∈ˢ eval M φ σ ρ₀ T → x = y

/-- **The field motive** (`UnitFields`): two spines fitting the graded telescope's first `n`
binders are equal. -/
@[expose] def UnitFieldsSem (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat) (tele : Expr)
    (n : Nat) : Prop :=
  Frame d tele →
  ∀ σ : Nat → V, FvarsOk M φ σ tele → WellDenoted M φ σ ρ₀ tele →
    ∀ xs ys : List V, FitsS (evalTele M φ σ n ρ₀ tele) xs →
      FitsS (evalTele M φ σ n ρ₀ tele) ys → xs = ys

/-- **The η-expansion's motive** (`DefEqExpand`): two members of the graded type are equal. -/
@[expose] def DefEqExpandSem (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat)
    (a b T : Expr) : Prop :=
  Frame d a → Frame d b → Frame d T →
  ∀ σ : Nat → V, FvarsOk M φ σ a → FvarsOk M φ σ b → FvarsOk M φ σ T →
    WellDenoted M φ σ ρ₀ a → WellDenoted M φ σ ρ₀ b → WellDenotedTy M φ σ ρ₀ T →
    eval M φ σ ρ₀ a ∈ˢ eval M φ σ ρ₀ T → eval M φ σ ρ₀ b ∈ˢ eval M φ σ ρ₀ T →
    eval M φ σ ρ₀ a = eval M φ σ ρ₀ b

/-- **The reduced η-expansion's motive** (`RecEtaTele`): the result is framed, its leaves are
the side's or its type's, and at a valuation where the side is a graded member of its graded
type, the result is graded and has the side's value — the point included. -/
@[expose] def RecEtaTeleSem (M : Name → List Nat → V) (φ : Name → Nat) (d : Nat)
    (f T e : Expr) : Prop :=
  Frame d f → Frame d T →
  Frame d e ∧ (∀ l ∈ e.fvarLeaves, l ∈ f.fvarLeaves ∨ l ∈ T.fvarLeaves) ∧
    ∀ σ : Nat → V, FvarsOk M φ σ f → FvarsOk M φ σ T →
      WellDenoted M φ σ ρ₀ f → WellDenotedTy M φ σ ρ₀ T → eval M φ σ ρ₀ f ∈ˢ eval M φ σ ρ₀ T →
      WellDenoted M φ σ ρ₀ e ∧ eval M φ σ ρ₀ e = eval M φ σ ρ₀ f

theorem DefEqSemU.cond {M : Name → List Nat → V} {φ : Name → Nat} {d : Nat} {a b : Expr}
    (h : DefEqSemU M φ d a b) : DefEqSem M φ d a b :=
  fun hfa hfb σ hσa hσb hga hgb _ _ => h hfa hfb σ hσa hσb hga hgb

theorem DefEqLamsSem.cond {M : Name → List Nat → V} {φ : Name → Nat} {d : Nat} {a b : Expr}
    (h : DefEqLamsSem M φ d a b) : DefEqSem M φ d a b := DefEqSemU.cond h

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

end ConLeche.Model.Rules
