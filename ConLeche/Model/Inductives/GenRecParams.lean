module

import ConLeche.Verify.Denote.IndFrame
public import ConLeche.Model.Inductives.GenRecStage
import ConLeche.Verify.Denote.ErasedEq
import ConLeche.Verify.Inductives.GenRecScoped

public section

/-!
# The generated recursors' parameter domains (model-free)

The old `genParams_fit_run` (a spine fitting a generated recursor's rule prefix fits the block's
parameters on its first `nP` values) was a reading; what stays is its syntax. The generated type's first binders are the canonical parameters' own
(`ClassGen.prefixBinders`), and those open the first member's telescope (`genRun_ctx`): the
recursor's parameter domains read as that telescope's, with no comparison between them.
-/

namespace ConLeche

/-- An application spine erasure-equal to another: heads and arguments
pairwise. -/
theorem erasedEq_mkAppN_args :
    ∀ (as : List Expr) {as' : List Expr} {f f' : Expr}, as'.length = as.length →
      Expr.ErasedEq (Expr.mkAppN f' as') (Expr.mkAppN f as) →
      Expr.ErasedEq f' f ∧
        ∀ (j : Nat) (x x' : Expr), as[j]? = some x → as'[j]? = some x' → Expr.ErasedEq x' x
  | [], [], _, _, _, h => ⟨h, fun j x x' hx _ => nomatch hx⟩
  | a :: as, a' :: as', f, f', hl, h => by
    obtain ⟨hh, hargs⟩ := erasedEq_mkAppN_args as (as' := as') (f := .app f a) (f' := .app f' a')
      (by simpa using hl) h
    refine ⟨hh.1, fun j x x' hx hx' => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hx'
      subst hx hx'
      exact hh.2
    | succ j => exact hargs j x x' (by simpa using hx) (by simpa using hx')

end ConLeche

namespace ConLeche.Model
open ConLeche.Verify

open ConLeche (CheckMode Env Expr Name Level ConstantVal ConstantInfo openPisAtFvars closeTelescope
  ClassGen ClassGenScoped SameDoms classGenRecTy classBinder GenRecRun ClassRecTyRun
  FEnv mkFEnv NestState TargetMajor RecShape BlockShape BlockShape instPisWith)

section GenRun

variable {env₁ envC : Env} {p : BlockShape} {nestedBit : Bool} {pos : NestState}
  {formers : List ConstantVal} {block : List ConstantInfo}
  {memberCtors : List (List (ConstantVal × Nat))}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **A member class, as the run checked it**: the member's own
inductive, at the block's levels, over the canonical parameters. -/
theorem genRec_memberClass
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nestedBit pos
      block out)
    {c t : Nat} (hm : (R.Ms.getD c default).member = some t) :
    p.memberNames.findIdx? (· == (R.Ms.getD c default).ind) = some t ∧
    (R.Ms.getD c default).lvls = p.lps.map .param ∧
    (R.Ms.getD c default).ds = R.ctx.params.take p.nP := by
  by_cases hc : c < R.Ms.length
  · obtain ⟨hlenN, hallN⟩ := ConLeche.classesNfs_run R.hMs
    obtain ⟨hlenK, hallK⟩ := R.majors
    have hc₀ : c < R.Ms₀.length := by omega
    obtain ⟨nfs, hMc, -⟩ := hallN c _ (List.getElem?_eq_getElem hc₀)
    have hck : c < R.keys.length := by
      omega
    obtain ⟨M, hM, ⟨CM⟩⟩ := hallK c _ (List.getElem?_eq_getElem hck)
    rw [List.getElem?_eq_getElem hc₀, Option.some.injEq] at hM
    have hget : R.Ms.getD c default = { M with nfs := nfs } := by
      rw [List.getD_eq_getElem?_getD, hMc, hM, Option.getD_some]
    rw [hget] at hm ⊢
    have hmaj := CM.major
    cases hmaj with
    | member I t' ms hfn ht hms hpar nfs' =>
      simp only [Option.some.injEq] at hm
      subst hm
      exact ⟨ht, rfl, rfl⟩
    | outside => exact nomatch hm
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none] at hm
    exact nomatch hm

end GenRun

/-! ## The parameters' fit -/

section Fit

/-- A generated type's first binders are the canonical parameters'. -/
theorem ClassGen_pre_param {g : ConLeche.ClassGen} (hg : ConLeche.ClassGenScoped g) {i : Nat}
    {x : Expr} (h : g.params[i]? = some x) : g.pre[i]? = some (g.binder x) := by
  have hp := hg.pre
  unfold ConLeche.ClassGen.prefixBinders at hp
  simp only [bind, Option.bind] at hp
  split at hp
  · simp at hp
  · have hpe := Option.some.inj hp
    rw [← hpe, List.getElem?_append_left (by
      simpa using (List.getElem?_eq_some_iff.mp h).1), List.getElem?_map, h]
    rfl

end Fit

end ConLeche.Model
