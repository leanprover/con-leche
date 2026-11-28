module

public import ConLeche.Model.Inductives.GenRecAssembly
public import ConLeche.Model.Inductives.TargetNodePresS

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

`genClassIndS_of_pres` reduces it to a NODE PRESENTATION per level assignment and fitting prefix
(`GenNodePresS`: a `TgtNodePresS` of the run's classes and generated calls covering every live
class, `TgtNodeHex`), through Target's `classInd_of_pres`.  What produces a presentation is the
old node route, not yet on values (the Pos/Cont node semantics it reads — `PosDerivNodes`,
`PosDerivTie`, the frames' monotonicity — has no value port; the accessibility route replaced
it for the lfp clauses only):

* the STATIC part (old `TargetNodeList.tgtNodePres_of_list`): node `0` the block's datum at `ψ`
  and the prefix's first `nP` values, node `b + 1` the positivity walk's `b`-th node (`PosTree`)
  at the recorded block holding its key's container, the key's levels and its parameters read
  back at the prefix (`nodeRb`); the class → node relation (member classes at node `0`, an
  outside class at a node whose key its major matches, `NodeMajor`); the class tie (`tgtNodeTie`)
  and the frame tie (`NodeFrameTie`: the class match's defeq soundness);
* the DYNAMIC part (old `TargetNodeDynOf`): the admissible frames `nodeAdm` with `hAdm`, `top`,
  `trans` (the frames' monotonicity at the node's derivation);
* the CALLS (old `GenNodeCalls.genNodeCalls`, `TargetNodeCalls`): every generated call lands
  (`NodeLands`) at a node related to its callee's class — K.53′ node agreement at the node's
  own table entry, the walk side's `callWalkSyn`/`fieldCall_core`.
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

/-- **A node presentation of the run's classes at every fitting prefix** (see the module
docstring): the premise the node route discharges. -/
@[expose] def GenNodePresS (Mc : Name → List Nat → V) (g : ClassGen) (rd : ClassRead) (K : Nat)
    (tys : Nat → Expr) (DB : LfpDatumS V) (Dc : Nat → LfpDatumS V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (hC : ∀ ψ, (genClsS Mc ψ g rd DB Dc mc cvc).Ok Mc K) : Prop :=
  ∀ (ψ : Name → Nat) (xs : List V), FitsS (openTele Mc ψ ρ₀ σ₀ 0 g.pre) xs →
    ∃ P : TgtNodePresS (genClsS Mc ψ g rd DB Dc mc cvc) Mc K xs
      ((genFamOf Mc g rd K tys ψ (genClsS Mc ψ g rd DB Dc mc cvc) (hC ψ)).call xs),
      TgtNodeHex P

/-- **The class induction at the generated calls from node presentations** (`genClassInd` on
values: `classInd_of_pres` at every fitting prefix). -/
theorem genClassIndS_of_pres {Mc : Name → List Nat → V} {g : ClassGen} {rd : ClassRead} {K : Nat}
    {tys : Nat → Expr} {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} {hC : ∀ ψ, (genClsS Mc ψ g rd DB Dc mc cvc).Ok Mc K}
    (h : GenNodePresS Mc g rd K tys DB Dc mc cvc hC) :
    GenClassIndS Mc g rd K tys DB Dc mc cvc hC := fun ψ xs hxs => by
  obtain ⟨P, hex⟩ := h ψ xs hxs
  exact classInd_of_pres P hex

end ConLeche.Model
