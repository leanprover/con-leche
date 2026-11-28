module

public import ConLeche.Model.Inductives.GenRecAssembly

public section

/-!
# The class induction at the generated calls, at outside classes (lane GENREC-B2)

The old `genClassInd` proved the class induction at the GENERATED calls (`GenClassInd` over
`genCallT`) through the target check's node route: the node presentation over the positivity
derivation's node list (`TgtNodePres`), the calls landing at the admissible frames
(`genNodeCalls`, over `TargetNodeCalls.nestedNodeCalls`), the frame tie (`genNodeFrameTie`,
`GenFrameTie.lean`), the outside classes' key fit (`GenOutKeyFit.lean`) and counts
(`GenOutFacts.lean`).  That route reads the old model throughout and is not ported (task
NOTERM): at a block with OUTSIDE classes the induction is a premise of the stage, stated here
on values (`GenClassIndS`).  At a block whose classes are all members it is proved from the
clause's carrier induction (`TgtClsS.classInd_single`, `GenClsSem.lean`).

`GenClassIndS` is famKit's `hind` (`GenFamS.Good`'s last conjunct) at every level assignment
`ψ` and every prefix spine fitting the generated prefix: the induction over the majors of the
run's classes (`genClsS`, at the constructors' model `Mc`) along the family's generated calls
(`GenFamS.call` of `genFamOf`, i.e. `genCallS` of `genIhdS`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Expr Name ConstantVal ClassGen ClassRead ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- **The class induction at the generated calls, on values** — the premise the old node route
(`genClassInd`) discharged: at every level assignment `ψ` and every prefix spine `xs` fitting
the generated prefix `g.pre` (read in `Mc` at `ψ`), the run's classes satisfy famKit's
induction along the generated family's calls. -/
@[expose] def GenClassIndS (Mc : Name → List Nat → V) (g : ClassGen) (rd : ClassRead) (K : Nat)
    (tys : Nat → Expr) (DB : LfpDatumS V) (Dc : Nat → LfpDatumS V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (hC : ∀ ψ, (genClsS Mc ψ g rd DB Dc mc cvc).Ok Mc K) : Prop :=
  ∀ (ψ : Name → Nat) (xs : List V), FitsS (openTele Mc ψ ρ₀ σ₀ 0 g.pre) xs →
    (genClsS Mc ψ g rd DB Dc mc cvc).ClassInd K
      ((genFamOf Mc g rd K tys ψ (genClsS Mc ψ g rd DB Dc mc cvc) (hC ψ)).call xs) xs

end ConLeche.Model
