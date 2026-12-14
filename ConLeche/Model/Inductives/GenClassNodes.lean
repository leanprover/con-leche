module

public import ConLeche.Model.Inductives.GenRecAssembly
public import ConLeche.Model.Inductives.TargetNodePres
public import ConLeche.Model.Inductives.TargetNodeList

public section

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name ConstantVal ClassGen ClassRead NestCtx PosTree BlockShape TargetMajor ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- **The class induction at the generated calls, on values** — the premise the old node route
(`genClassInd`) discharged: at every level assignment `ψ` and every prefix spine `xs` fitting
the generated prefix `g.pre` (read in `Mc` at `ψ`), the run's classes satisfy famKit's
induction along the generated family's calls. -/
@[expose] def GenClassInd (Mc : Name → List Nat → V) (g : ClassGen) (rd : ClassRead) (K : Nat)
    (tys : Nat → Expr) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (hC : ∀ ψ, (genCls Mc ψ g rd DB Dc mc cvc).Ok Mc K) : Prop :=
  ∀ (ψ : Name → Nat) (xs : List V), FitsS (openTele Mc ψ ρ₀ σ₀ 0 g.pre) xs →
    (genCls Mc ψ g rd DB Dc mc cvc).ClassInd K
      ((genFamOf Mc g rd K tys ψ (genCls Mc ψ g rd DB Dc mc cvc) (hC ψ)).call xs) xs

/-- **The walk's fields land** (the positivity walk's soundness at a node list, the block
install's: `checkBlockPositivity_derivM`'s recorded normal forms read at the admissible frames):
at a related (class, node) pair and a decoding at the true carrier, every generated `ih` of the
decoding — its applied field `q.x bs` along a fit of its telescope, at the tuple of its index
arguments — lands (`NodeLands`) at SOME node related to the `ih`'s callee class.  It is the old
`nestedNodeCalls`' walk half (`TargetNodeCalls`, `TargetCall*`, `TargetNodeDynOf`'s landings)
with the generated call unwrapped (`genCall`, `tagged_inj`). -/
@[expose] def GenNodeFieldLand {envC : Env} (mC : EnvModel V envC) (g : ClassGen)
    (rd : ClassRead) (K : Nat) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (ctx : NestCtx) (p : BlockShape) (formerTys : List Expr)
    (ns : List PosTree) (own : Nat → Nat → Nat × Nat) (ψ : Name → Nat) (xs : List V) : Prop :=
  ∀ c b, c < K → nlRel envC ctx p formerTys (genCls mC.M ψ g rd DB Dc mc cvc)
      (fun c => g.cls.getD (genClsOf rd c) default) ns xs c b → ∀ t j fs,
    t ∈ˢ (nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlFr mC ctx g.nP ns ψ xs b)
      ((genCls mC.M ψ g rd DB Dc mc cvc).m c) →
    (nlDb mC DB ns b).HFits (nlψ envC ns ψ b) (nlFr mC ctx g.nP ns ψ xs b)
      ((nlDb mC DB ns b).carrier (nlψ envC ns ψ b) (nlFr mC ctx g.nP ns ψ xs b)) t
      ((genCls mC.M ψ g rd DB Dc mc cvc).m c) j fs →
    ∀ q ∈ genIhd mC.M ψ g rd xs c j fs, ∀ bs, FitsS q.tele bs →
      (genCls mC.M ψ g rd DB Dc mc cvc).Live xs q.t →
      (genCls mC.M ψ g rd DB Dc mc cvc).tupOf q.t (q.is bs) ∈ˢ
        (genCls mC.M ψ g rd DB Dc mc cvc).Is xs q.t →
      ∃ b', nlRel envC ctx p formerTys (genCls mC.M ψ g rd DB Dc mc cvc)
          (fun c => g.cls.getD (genClsOf rd c) default) ns xs q.t b' ∧
        NodeLands (ns.length + 1) (nlDb mC DB ns) (nlψ envC ns ψ)
          (nlFr mC ctx g.nP ns ψ xs) (nlDp ns) (nodeAdm mC ctx DB g.nP ns ψ xs own) b
          ((genCls mC.M ψ g rd DB Dc mc cvc).m c) t j fs b'
          ((genCls mC.M ψ g rd DB Dc mc cvc).m q.t)
          ((genCls mC.M ψ g rd DB Dc mc cvc).tupOf q.t (q.is bs)) (q.x bs)

end ConLeche.Model
