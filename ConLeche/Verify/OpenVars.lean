module

import ConLeche.Kernel.ExprOps
import ConLeche.Verify.Shift
public import ConLeche.Verify.Subst

public section

/-!
# The canonical opening variables

`openFvars d k` — the `k` opening variables of a telescope at depth
`d`, outermost first.  A leaf module: the definition and its index
bookkeeping live here, and `ConLeche/Verify/TeleOpen.lean`
re-exports them.

The evaluation reads neither an opening variable's name nor its annotation, so canonical ones
are as good as the binders' own — which is what lets a single opening stand for every
telescope an alignment relates.
-/

namespace ConLeche.Verify

/-- The `k` opening variables of a telescope at depth `d`, outermost
first. -/
@[expose] def openFvars : Nat → Nat → List Expr
  | _, 0 => []
  | d, k + 1 => Expr.fvar d (.sort .zero) :: openFvars (d + 1) k

theorem openFvars_succ (d k : Nat) :
    openFvars d (k + 1) =
      Expr.fvar d (.sort .zero) :: openFvars (d + 1) k := by rfl

end ConLeche.Verify
