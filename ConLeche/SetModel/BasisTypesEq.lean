module

public import ConLeche.SetModel.Value
public import ConLeche.SetModel.PiTele
import ConLeche.SetModel.DefTactic

@[expose] public section

/-!
# The `Eq` and `Quot` basis constants' type spaces and values (task NOTERM, L4; RECIPE §5.2 (h))

The set-level TYPES of the pinned `Eq` and `Quot` constants, beside their values: each type
space is the value its pinned stored type evaluates to (`Semantics/BasisTypesEq.lean`), and
each pinned value inhabits its space.  They replace the `Term` spellings of `Model/BasisEq`
(`eqTy`, `eqReflTy`, `eqRecTy`, …), `Model/BasisQuot` (`quotIndTy`, `quotLiftTy`,
`quotSoundTy`, …), `Semantics/EqTower` (`eqValT`, `eqReflValT`, `eqRecValT`) and the quotient
cases of `Semantics/BasisOk`.

The spaces are fixed-arity iterated function spaces, written as nested `piV` (the
`piTele` over the constant's telescope unfolds to exactly this, definitionally).

| constant | value | type space |
|---|---|---|
| `Eq.{u}` | `eqVal u` (`λ A a b, eqv a b`) | `eqTyV u` |
| `Eq.refl.{u}` | `pt` | `eqReflTyV u` |
| `Eq.rec.{w,u}` | `eqRecVal w u` (the minor premise) | `eqRecTyV w u` |
| `Quot.{u}` | `quotV u c` | `quotTyV u c` |
| `Quot.mk.{u}` | `quotMkV u c` | `quotMkTyV u c` |
| `Quot.lift.{u,v}` | `quotLiftV u v c` | `quotLiftTyV u v c` |
| `Quot.ind.{u}` | `pt` | `quotIndTyV u c` |
| `Quot.sound.{u}` | `pt` | `quotSoundTyV u c` |

`c` is the level the quotient is built at (`qcl`: `u`, or `max 1 u` in the lifted form).
-/

namespace ConLeche.SetModel

open SetTheory ConLeche.SetModel

universe w

variable (V : Type w) [SetTheory V]

/-- **The point inhabits a function space whose fibres are types holding it.** -/
theorem pt_mem_piV_of_ty {A : V} {B : V → V} {hS : HasSigmaPairs A B}
    (h : ∀ x, x ∈ˢ A → (pt : V) ∈ˢ B x)
    (hB : ∀ x, x ∈ˢ A → IsTy (B x)) : (pt : V) ∈ˢ piV A B hS :=
  (pt_mem_piV_iff hB).mpr h

/-! ## `Eq` -/

/-- `Eq.{u}`'s value: the former, eta-expanded over the equation's truth value. -/
noncomputable def eqVal (u : Nat) : V :=
  lamV (univ u) fun A => lamV A fun a => lamV A fun b => eqv a b

/-- `Eq.{u}`'s type: `∀ (α : Sort u), α → α → Prop`. -/
noncomputable def eqTyV (u : Nat) : V :=
  piV (univ u) fun A => piV A fun _ => piV A fun _ => univ 0

theorem eqValS_app₃ {u : Nat} {A a b : V} (hA : A ∈ˢ (univ u : V)) (ha : a ∈ˢ A)
    (hb : b ∈ˢ A) : app (app (app (eqVal V u) A) a) b = eqv a b := by
  rw [eqVal, app_lamV hA, app_lamV ha, app_lamV hb]

theorem eqValS_mem (u : Nat) : eqVal V u ∈ˢ eqTyV V u :=
  lamV_mem (fun _ _ => lamV_mem (fun _ _ => lamV_mem
    (fun _ _ => by rw [univ_zero]; exact eqv_mem_univZero _ _)
    (fun _ _ => IsTy_univ _)) fun _ _ => IsTy_piV) fun _ _ => IsTy_piV

/-- The `Eq` spine's application clauses over its domains. -/
theorem eqValS_spineOk {u : Nat} {A a b : V} (hA : A ∈ˢ (univ u : V)) (ha : a ∈ˢ A)
    (hb : b ∈ˢ A) : SpineOk (eqVal V u) [A, a, b] := by
  have h0 := eqValS_mem V u
  have h1 := app_mem_piV h0 hA
  have h2 := app_mem_piV h1 ha
  exact ⟨appliesTo_of_mem_piV h0 (IsTy_univ _) hA, appliesTo_of_mem_piV h1
    (IsTy_of_mem_univ hA) ha, appliesTo_of_mem_piV h2 (IsTy_of_mem_univ hA) hb, trivial⟩

/-- `Eq.refl.{u}`'s type: `∀ (α : Sort u) (a : α), a = a`. -/
noncomputable def eqReflTyV (u : Nat) : V :=
  piV (univ u) fun A => piV A fun a => eqv a a

theorem pt_mem_eqReflTyV (u : Nat) : (pt : V) ∈ˢ eqReflTyV V u :=
  pt_mem_piV_of_ty V (fun _ _ => pt_mem_piV_of_ty V (fun a _ => pt_mem_eqv_self a)
    fun _ _ => IsTy_eqv _ _) fun _ _ => IsTy_piV

/-- `Eq.rec`'s motive space at `α`, `a`: `∀ b, a = b → Sort w`. -/
noncomputable def eqRecMotiveSpace (w : Nat) (A a : V) : V :=
  piV A fun b => piV (eqv a b) fun _ => univ w

@[fo_def] theorem defFun_eqRecMotiveSpace {V : Type w} [SetTheory V] {k : Nat} (w : Nat)
    {A a : (Fin k → V) → V} (hA : DefFun k A) (ha : DefFun k a) :
    DefFun k fun env => eqRecMotiveSpace V w (A env) (a env) := by
  unfold eqRecMotiveSpace; fo_def

/-- `Eq.rec.{w,u}`'s type:
`∀ α a (motive : ∀ b, a = b → Sort w), motive a refl → ∀ b (t : a = b), motive b t`. -/
noncomputable def eqRecTyV (w u : Nat) : V :=
  piV (univ u) fun A => piV A fun a => piV (eqRecMotiveSpace V w A a) fun mot =>
    piV (app (app mot a) pt) fun _ => piV A fun b => piV (eqv a b) fun t => app (app mot b) t

/-- `Eq.rec.{w,u}`'s value: the minor premise, returned (transport is the identity). -/
noncomputable def eqRecVal (w u : Nat) : V :=
  lamV (univ u) fun A => lamV A fun a => lamV (eqRecMotiveSpace V w A a) fun mot =>
    lamV (app (app mot a) pt) fun r => lamV A fun b => lamV (eqv a b) fun _ => r

/-- A member of `a = b` forces `a = b` and is the point. -/
theorem eqv_mem_collapse {a b h : V} (hh : h ∈ˢ eqv a b) : a = b ∧ h = pt :=
  ⟨eq_of_mem_eqv hh, eq_pt_of_mem_univZero (eqv_mem_univZero a b) hh⟩

/-- The motive's fibre is a type. -/
theorem IsTy_eqRecMotive {w : Nat} {A a mot b t : V} (hm : mot ∈ˢ eqRecMotiveSpace V w A a)
    (hb : b ∈ˢ A) (ht : t ∈ˢ eqv a b) : IsTy (app (app mot b) t) := by
  unfold eqRecMotiveSpace at hm
  have h1 := app_mem_piV hm hb
  exact IsTy_of_mem_univ (app_mem_piV h1 ht)

theorem eqRecValS_mem (w u : Nat) : eqRecVal V w u ∈ˢ eqRecTyV V w u := by
  refine lamV_mem (fun A _ => lamV_mem (fun a ha => lamV_mem (fun mot hm => ?_)
    fun _ _ => IsTy_piV) fun _ _ => IsTy_piV) fun _ _ => IsTy_piV
  refine lamV_mem (fun r hr => lamV_mem (fun b hb => lamV_mem (fun t ht => ?_)
    fun t ht => IsTy_eqRecMotive V hm hb ht) fun _ _ => IsTy_piV) fun _ _ => IsTy_piV
  obtain ⟨rfl, rfl⟩ := eqv_mem_collapse V ht
  exact hr

/-- **ι for `Eq.rec`**: six βs; the value is the minor premise. -/
theorem eqRecValS_app₆ {w u : Nat} {A a mot r b t : V} (hA : A ∈ˢ (univ u : V)) (ha : a ∈ˢ A)
    (hm : mot ∈ˢ eqRecMotiveSpace V w A a) (hr : r ∈ˢ app (app mot a) pt) (hb : b ∈ˢ A)
    (ht : t ∈ˢ eqv a b) :
    app (app (app (app (app (app (eqRecVal V w u) A) a) mot) r) b) t = r := by
  rw [eqRecVal, app_lamV hA, app_lamV ha, app_lamV hm, app_lamV hr, app_lamV hb,
    app_lamV ht]

/-- `Eq.rec`'s stored rule's right-hand side, `λ α a motive refl, refl`, as a set. -/
noncomputable def eqRecRhs (w u : Nat) : V :=
  lamV (univ u) fun A => lamV A fun a => lamV (eqRecMotiveSpace V w A a) fun mot =>
    lamV (app (app mot a) pt) fun r => r

theorem eqRecRhsS_app₄ {w u : Nat} {A a mot r : V} (hA : A ∈ˢ (univ u : V)) (ha : a ∈ˢ A)
    (hm : mot ∈ˢ eqRecMotiveSpace V w A a) (hr : r ∈ˢ app (app mot a) pt) :
    app (app (app (app (eqRecRhs V w u) A) a) mot) r = r := by
  rw [eqRecRhs, app_lamV hA, app_lamV ha, app_lamV hm, app_lamV hr]

theorem eqRecRhsS_spineOk {w u : Nat} {A a mot r : V} (hA : A ∈ˢ (univ u : V)) (ha : a ∈ˢ A)
    (hm : mot ∈ˢ eqRecMotiveSpace V w A a) (hr : r ∈ˢ app (app mot a) pt) :
    SpineOk (eqRecRhs V w u) [A, a, mot, r] := by
  have hmt : IsTy (app (app mot a) pt) := by
    have hm' := hm
    unfold eqRecMotiveSpace at hm'
    have h1 := app_mem_piV hm' ha
    exact IsTy_of_mem_univ (app_mem_piV h1 (pt_mem_eqv_self a))
  have h0 : eqRecRhs V w u ∈ˢ piV (univ u) fun A => piV A fun a =>
      piV (eqRecMotiveSpace V w A a) fun mot => piV (app (app mot a) pt) fun _ =>
        app (app mot a) pt :=
    lamV_mem (fun _ _ => lamV_mem (fun _ _ => lamV_mem (fun _ _ => lamV_mem (fun _ h => h)
      fun _ _ => ?_) fun _ _ => IsTy_piV) fun _ _ => IsTy_piV) fun _ _ => IsTy_piV
  · have h1 := app_mem_piV h0 hA
    have h2 := app_mem_piV h1 ha
    have h3 := app_mem_piV h2 hm
    exact ⟨appliesTo_of_mem_piV h0 (IsTy_univ _) hA,
      appliesTo_of_mem_piV h1 (IsTy_of_mem_univ hA) ha,
      appliesTo_of_mem_piV h2 IsTy_piV hm, appliesTo_of_mem_piV h3 hmt hr, trivial⟩
  · rename_i A' hA' a' ha' mot' hm' _ _
    unfold eqRecMotiveSpace at hm'
    have h1 := app_mem_piV hm' ha'
    exact IsTy_of_mem_univ (app_mem_piV h1 (pt_mem_eqv_self a'))

/-! ## `Quot`

Each quotient constant builds its quotient at a construction level `c` at least its domain
level `u`: `u` in the released form, `max 1 u` in the lifted one (`qcl`). -/

/-- `Quot.{u}`'s type: `∀ (α : Sort u), (α → α → Prop) → Sort c`. -/
noncomputable def quotTyV (u c : Nat) : V :=
  piV (univ u) fun A => piV (relSpace V A) fun _ => univ c

theorem quotV_mem {u c : Nat} (huc : u ≤ c) : quotV V u c ∈ˢ quotTyV V u c :=
  lamV_mem (fun _ hA => lamV_mem (fun _ _ => quotSet_mem_univ (univ_mono huc _ hA))
    fun _ _ => IsTy_univ _) fun _ _ => IsTy_piV

/-- `Quot.mk.{u}`'s type: `∀ α r, α → Quot α r`. -/
noncomputable def quotMkTyV (u c : Nat) : V :=
  piV (univ u) fun A => piV (relSpace V A) fun R => piV A fun _ => quotSet c A R

theorem quotMkV_mem {u c : Nat} (huc : u ≤ c) : quotMkV V u c ∈ˢ quotMkTyV V u c :=
  lamV_mem (fun _ hA => lamV_mem (fun _ _ => lamV_mem (fun _ ha => quotClass_mem ha)
    fun _ _ => IsTy_of_mem_univ (quotSet_mem_univ (univ_mono huc _ hA))) fun _ _ => IsTy_piV)
    fun _ _ => IsTy_piV

/-- `Quot.lift.{u,v}`'s type: `∀ α r β (f : α → β), (∀ a b, r a b → f a = f b) →
Quot α r → β`. -/
noncomputable def quotLiftTyV (u v c : Nat) : V :=
  piV (univ u) fun A => piV (relSpace V A) fun R => piV (univ v) fun B =>
    piV (piV A fun _ => B) fun f => piV (quotInvSpace V A R f) fun _ =>
      piV (quotSet c A R) fun _ => B

theorem quotLiftV_mem' {u v c : Nat} (huc : u ≤ c) :
    quotLiftV V u v c ∈ˢ quotLiftTyV V u v c :=
  quotLiftV_mem V huc

/-- `Quot.ind`'s motive space: `Quot α r → Prop`. -/
noncomputable def quotIndMotiveSpace (c : Nat) (A R : V) : V :=
  piV (quotSet c A R) fun _ => univ 0

@[fo_def] theorem defFun_quotIndMotiveSpace {V : Type w} [SetTheory V] {k : Nat} (c : Nat)
    {A R : (Fin k → V) → V} (hA : DefFun k A) (hR : DefFun k R) :
    DefFun k fun env => quotIndMotiveSpace V c (A env) (R env) := by
  unfold quotIndMotiveSpace; fo_def

/-- `Quot.ind.{u}`'s type: `∀ α r (β : Quot α r → Prop), (∀ a, β (Quot.mk r a)) →
∀ q, β q`. -/
noncomputable def quotIndTyV (u c : Nat) : V :=
  piV (univ u) fun A => piV (relSpace V A) fun R => piV (quotIndMotiveSpace V c A R) fun β =>
    piV (piV A fun a => app β (quotClass c A R a)) fun _ =>
      piV (quotSet c A R) fun q => app β q

theorem pt_mem_quotIndTyV (u c : Nat) : (pt : V) ∈ˢ quotIndTyV V u c := by
  refine pt_mem_piV_of_ty V (fun A hA => pt_mem_piV_of_ty V (fun R hR => pt_mem_piV_of_ty V
    (fun β hβ => pt_mem_piV_of_ty V (fun mi hmi => pt_mem_piV_of_ty V (fun q hq => ?_)
      fun q hq => IsTy_of_mem_univ (app_mem_piV hβ hq)) fun _ _ => IsTy_piV)
      fun _ _ => IsTy_piV) fun _ _ => IsTy_piV) fun _ _ => IsTy_piV
  have hβq : app β q ∈ˢ (univ 0 : V) := app_mem_piV hβ hq
  obtain ⟨a, ha, rfl⟩ := quotClass_surj hq
  have h1 := app_mem_piV hmi ha
  exact mem_univ_zero hβq h1 ▸ h1

/-- `Quot.sound.{u}`'s type: `∀ α r a b, r a b → Quot.mk r a = Quot.mk r b`. -/
noncomputable def quotSoundTyV (u c : Nat) : V :=
  piV (univ u) fun A => piV (relSpace V A) fun R => piV A fun a => piV A fun b =>
    piV (app (app R a) b) fun _ => eqv (quotClass c A R a) (quotClass c A R b)

theorem pt_mem_quotSoundTyV (u c : Nat) : (pt : V) ∈ˢ quotSoundTyV V u c := by
  refine pt_mem_piV_of_ty V (fun A hA => pt_mem_piV_of_ty V (fun R hR => pt_mem_piV_of_ty V
    (fun a ha => pt_mem_piV_of_ty V (fun b hb => pt_mem_piV_of_ty V (fun _ hw => ?_)
      fun _ _ => IsTy_eqv _ _) fun _ _ => IsTy_piV) fun _ _ => IsTy_piV)
      fun _ _ => IsTy_piV) fun _ _ => IsTy_piV
  rw [SetTheory.quotSound ha hb hw]
  exact pt_mem_eqv_self _

end ConLeche.SetModel
