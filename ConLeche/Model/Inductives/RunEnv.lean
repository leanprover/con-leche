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

/-- A family's telescope reads alike at an extension. -/
theorem familyTelescope_ext {env₁ env₂ : Env} (hx : EnvExt env₁ env₂) {cv : ConstantVal}
    (caps : IndCaps) (hr : cv.type.constsResolve env₁ = true) :
    ConLeche.familyTelescope (pureOps .verified) env₂ cv caps
      = ConLeche.familyTelescope (pureOps .verified) env₁ cv caps := by
  unfold ConLeche.familyTelescope ConLeche.reducedFormer
  rw [whnfTelescope_ext hx _ 0 hr]

end ConLeche.Model
