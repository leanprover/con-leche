module

public import ConLeche.Model.Cover
public import ConLeche.Verify.EnvExt

public section

/-!
# What a run reads of an environment

A family's telescope walk (`familyTelescope`), named as any run reads it (`readTelescope`),
reads alike at an extension of the environment it ran at (`familyTelescope_ext`).  What a run
needs of an environment to be read at its extensions is `NatFacts` (now in `Model/Cover.lean`); the tables across added
constants keep their old names' entries (`findTable_of_added`).
-/

namespace ConLeche.Model
open ConLeche.Semantics
open ConLeche.Verify

open ConLeche (Env Expr Name ConstantVal ConstantInfo IndCaps pureOps)

universe w

variable {V : Type w} [SetTheory V]

/-- **A family's telescope, as any run reads it** (its declared type where no run reaches one). -/
noncomputable def readTelescope (env : Env) (cv : ConstantVal) (caps : IndCaps) : Expr :=
  match ConLeche.familyTelescope (pureOps .verified) env cv caps with
  | .ok ty => ty
  | .error _ => cv.type

theorem readTelescope_eq {env : Env} {cv : ConstantVal} {caps : IndCaps} {ty : Expr}
    (h : ConLeche.familyTelescope (pureOps .verified) env cv caps = .ok ty) :
    readTelescope env cv caps = ty := by
  unfold readTelescope
  rw [h]

/-- The tables on the old names across added constants and no table. -/
theorem findTable_of_added {env env₂ : Env} {new : List ConstantInfo}
    (hnew : env₂.consts = new ++ env.consts) (htab : env₂.tables = env.tables) (T : Name)
    (hT : (env.find? T).isSome = true) : env₂.findTable? T = env.findTable? T := by
  have hs₂ : (env₂.find? T).isSome = true := by
    show (env₂.consts.find? (·.name == T)).isSome = true
    rw [hnew, List.find?_append, Option.isSome_or]
    exact Bool.or_eq_true_iff.mpr (Or.inr hT)
  unfold Env.findTable?
  rw [hs₂, hT, htab]

/-- A family's telescope reads alike at an extension. -/
theorem familyTelescope_ext {env₁ env₂ : Env} (hx : EnvExt env₁ env₂) {cv : ConstantVal}
    (caps : IndCaps) (hr : cv.type.constsResolve env₁ = true) :
    ConLeche.familyTelescope (pureOps .verified) env₂ cv caps
      = ConLeche.familyTelescope (pureOps .verified) env₁ cv caps := by
  unfold ConLeche.familyTelescope ConLeche.reducedFormer
  rw [whnfTelescope_ext hx _ 0 hr]

end ConLeche.Model
