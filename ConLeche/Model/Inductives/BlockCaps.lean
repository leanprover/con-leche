module

public import ConLeche.Model.Inductives.FixKit
import ConLeche.Kernel.Inductives.BlockInstall
public section

/-!
# A block member's capability record, read

`blockCapsAt p₁ mi isRec` is the record every member's former carries;
it claims η only at a member with EXACTLY ONE constructor and no index
(`blockCapsAt_cases`), and counts the member's telescope
(`blockCapsAt_telescope`).  The η law itself is the member's projection
table's (`TowerTableLaw`), established at the table's install.
-/

namespace ConLeche.Model
open ConLeche.Semantics
open ConLeche.SetModel

open ConLeche.Term ConLeche.Verify SetTheory ConLeche.SetTheory.Tower

open ConLeche (Env Expr Name Level ConstantInfo ConstantVal IndCaps BlockShape)

universe w'

variable {V : Type w'} [SetTheory V] {env : Env}

/-! ## Reading the record -/

/-- A member's capability record counts its telescope. -/
theorem blockCapsAt_telescope (p : BlockShape) (mi : Nat) (isRec : Bool) :
    (blockCapsAt p mi isRec).nparams + (blockCapsAt p mi isRec).nIdx
      = p.nP + (p.members.getD mi default).nIdx := by
  unfold blockCapsAt
  split <;> rfl

end ConLeche.Model
