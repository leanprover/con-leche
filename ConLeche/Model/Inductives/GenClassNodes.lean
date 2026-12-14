module

public import ConLeche.Model.Inductives.GenRecAssembly

public section

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Name ConstantVal ClassGen ClassRead ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- **The class induction at the generated calls, on values** — the premise the old node route
(`genClassInd`) discharged: at every level assignment `ψ` and every prefix spine `xs` fitting
the generated prefix `g.pre` (read in `Mc` at `ψ`), the run's classes satisfy famKit's
induction along the generated family's calls. -/
@[expose] def GenClassInd (Mc : Name → List Nat → V) (g : ClassGen) (rd : ClassRead) (K : Nat)
    (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat) (cvc : Nat → ConstantVal) : Prop :=
  ∀ (ψ : Name → Nat) (xs : List V), FitsS (openTele Mc ψ ρ₀ σ₀ 0 g.pre) xs →
    (genCls Mc ψ g rd DB Dc mc cvc).ClassInd K
      (genCall (genIhd Mc ψ g rd xs) (genCls Mc ψ g rd DB Dc mc cvc).tupOf) xs

end ConLeche.Model
