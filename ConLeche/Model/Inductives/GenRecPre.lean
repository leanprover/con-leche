module

public import ConLeche.Verify.Inductives.RecStage

public section

/-!
# The generated recursor stage's family premise (model-free remainder)

The family premise of the old generated stage (`BlockRecPre` at the generated family: the
candidate through the graph producer, the chain frame, the equations' grading) is superseded
by the value-level family (`GenFamS`, `GenFamS.lean`; its premises `GenFamS.good_of`) and the
stage from rows (`GenRecFinal.genRecStageS`).  What stays is the record's major-index fact.
-/

namespace ConLeche.Model

open ConLeche (Env Expr ConstantVal BlockShape)

/-- A stored recursor's major index is its rule prefix and its major's index count
(`RecTyGen.mI_eq`). -/
theorem genRec_mI {envC : Env} {pp : BlockShape} {out : List (ConstantVal × ConLeche.TargetMajor × List Expr)}
    (h : ConLeche.RecStageG .verified envC pp (ConLeche.tgtRs out)) {c : Nat}
    {r : ConstantVal × List Expr × Nat × List (ConstantVal × Nat)}
    (hr : (ConLeche.tgtRs out)[c]? = some r) :
    pp.majorIdxAt c = pp.rulePrefixAt c + r.2.2.1 := by
  obtain ⟨R⟩ := h
  obtain ⟨rc, u, hrc, hcu, hE⟩ := R.tyGenAt hr
  obtain ⟨E⟩ := hE
  exact ConLeche.RecTyGen.mI_eq E

end ConLeche.Model
