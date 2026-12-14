module

public import ConLeche.Model.Inductives.TargetNodeList
public import ConLeche.Model.Inductives.NestPosAcc

public section

/-!
# A derived node's monotonicity from its constructors' accessibility (task NOTERM, Gen bulk W7)

`NodeMono` (`TargetNodeList.lean`, the `trans` of the admissible frames `nodeAdm` at a derived
node) from the accessibility of the node's container constructors along a frame relation
relating every valuation below the true one to the true one (`FrameCtorAccT`,
`ContFrameAcc.lean`, the index-tuple-free form the walked constructor's support gives,
`FrameAt.ctorAcc`): a fit at holes below the true carrier is first moved to the true carrier at
the same frame (the clause's `fitsMono`, the index sets agreeing), then along the relation
(`hwalk_of_frameCtorAccT`), the held enclosing items growing because the hole values do.  No
monotone induction (`posD_mono` is not ported, Overnight decision 1).

`nodeMonoAS_of_ctorAcc` is the same at the holes' arities (`NodeMonoA`, what the admissible
frames' `trans` reads): the admissible items' lists have their hole's arity (`HoleQ`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Name NestCtx PosTree)

universe w

variable {V : Type w} [SetTheory V]

variable {envC : Env} {mC : EnvModel V envC} {ctx : NestCtx} {DB : LfpDatum V} {nP : Nat}
  {ns : List PosTree} {ψ : Name → Nat} {xs : List V}

/-- **An admissible item of a node's frame stack is a hole level at its arity** (`HoleQ` at the
node's derivation stack `anc`, which is its occurrence stack or empty, `PosNodeOk`). -/
theorem holeQS_nlArity {b : Nat} {anc : List ConLeche.NestHole}
    (hanc : anc = (ns.getD (b - 1) default).occ ∨ anc = []) {i n : Nat}
    (h : HoleQ ctx anc i n) : nlHole ctx ns b i ∧ n = nlArity ctx ns b i := by
  have hlt := holeQS_lt h
  have hle : ctx.hiAt anc.length ≤ ctx.hiAt (ns.getD (b - 1) default).occ.length := by
    simp only [NestCtx.hiAt]
    rcases hanc with rfl | rfl
    · exact Nat.le_refl _
    · simp
  refine ⟨⟨hlt.1, Nat.lt_of_lt_of_le hlt.2 hle⟩, ?_⟩
  rcases h with ⟨t, ht, rfl, rfl⟩ | ⟨j, hk, hj, rfl, rfl⟩
  · unfold nlArity
    rw [ite_eq_left (by simp only [NestCtx.hiAt]; omega), Nat.add_sub_cancel_left]
  · rcases hanc with rfl | rfl
    · unfold nlArity
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, hj,
        Option.getD_some]
    · simp at hj

end ConLeche.Model
