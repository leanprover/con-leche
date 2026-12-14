module

public import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Verify.Inductives.HoleImg

public section

/-!
# A call's callee against the walk's normal form of its field

K.53′ says (`k53_want`), up to erasure, that the called field's recorded
normal form (read back, opened at the rule's fields) is the field's
telescope over the callee's container, at the leaf's own levels and
parameters (which match the callee's class) and the callee's index
arguments — call that the callee's major type below.  The recorded normal form is the walk's own
(`targetPiDomsWith_close`), so, with ONE parallel substitution
`callSubst` (parameters kept, every hole to the application it stands
for, the earlier
fields to the rule's, the telescope's variables moved from the walk's
depth to the rule's), the callee's telescope is the walk's field
telescope substituted and its major the walk's leaf substituted
(`callTie`).
-/

namespace ConLeche.Model
open ConLeche (Env Expr Name Level NestCtx NestHole nestHoleImg extendF)

/-- **The one substitution** of a field's walk variables below the field
(`b = hiAt |prog| + i`): the block's parameters kept, each hole to the
application it stands for (`nestHoleImg`), the earlier fields to the
rule's `fvsF`. -/
@[expose] def callSubst (ctx : NestCtx) (prog : List NestHole) (fvsF : List Expr) : Nat → Expr :=
  fun v => if v < ctx.nP then .fvar v (.sort .zero)
    else if v < ctx.hiAt prog.length then (nestHoleImg ctx prog v).getD default
    else (fvsF[v - ctx.hiAt prog.length]?).getD default

/-- **The recorded field, as the one substitution**: the `i`-th opened
domain of the read-back telescope is the walk's normal form substituted,
up to erasure. -/
theorem dom_erasedEq_callSubst {ctx : NestCtx} {prog : List NestHole} {fvsF : List Expr} {i B : Nat}
    (hi : i ≤ fvsF.length) {nd : Expr} (hnd : nd.fvarsBelow (ctx.hiAt prog.length + i)) :
    Expr.ErasedEq (nd.replaceFVars (extendF (nestHoleImg ctx prog) (ctx.hiAt prog.length)
        (fvsF.take i)))
      (Expr.substFvars (ctx.hiAt prog.length + i) B (callSubst ctx prog fvsF) nd) := by
  refine Expr.replaceFVars_erasedEq_substFvars (fun v hv ty => ?_) nd hnd
  simp only [extendF, callSubst, List.length_take, Nat.min_eq_left hi]
  by_cases h1 : v < ctx.nP
  · rw [ite_eq_right (by simp [NestCtx.hiAt] at *; omega), ConLeche.nestHoleImg_lt_nP h1, ite_eq_left h1]
    simp [Expr.ErasedEq]
  · rw [ite_eq_right h1]
    by_cases h2 : v < ctx.hiAt prog.length
    · rw [ite_eq_right (by omega), ite_eq_left h2]
      obtain ⟨e, hc⟩ := ConLeche.nestHoleImg_hole (prog := prog) (by omega) h2
      rw [hc]
      exact Expr.ErasedEq.rfl _
    · rw [ite_eq_left ⟨by omega, hv⟩, ite_eq_right h2, List.getElem?_take_of_lt (by omega)]
      have hl : v - ctx.hiAt prog.length < fvsF.length := by omega
      rw [List.getElem?_eq_getElem hl]
      exact Expr.ErasedEq.rfl _

/-! ## Towers of one length -/

end ConLeche.Model
