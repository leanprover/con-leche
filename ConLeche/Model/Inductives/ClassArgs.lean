module

public import ConLeche.Model.Inductives.ClassTree
public import ConLeche.Model.Inductives.ClassField
import ConLeche.Model.Inductives.PosOcc
import ConLeche.Semantics.EvalKit

public section

namespace ConLeche.Model.ClassCalls
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ErasedEqs NestHole ρ₀)

universe w

variable {V : Type w} [SetTheory V] {env : Env} {J : ClassCalls V} {m : EnvModel V env}
  {prog : List NestHole} {b d : Nat} {s : Nat → Expr} {σ υ : Nat → V}

structure Substitution (J : ClassCalls V) (m : EnvModel V env) (prog : List NestHole)
    (b d : Nat) (s : Nat → Expr) (σ υ : Nat → V) : Prop where
  agree : AgreeOn env m.M J.M
  scope : ∀ i, i < b → (s i).fvarsBelow d
  closed : ∀ i, i < b → (s i).looseBVarsBounded 0 = true
  variableAt : ∀ i, i < b → ¬ (J.ctx.nP ≤ i ∧ i < J.ctx.hiAt prog.length) →
    (s i).nestOcc J.ctx.names 0 0 = false ∧ eval J.M J.ψ υ ρ₀ (s i) = σ i

namespace Substitution

variable (S : J.Substitution m prog b d s σ υ)

include S in
theorem value (as : List V) {x y : Expr} (sc : x.fvarsBelow (b + as.length))
    (rn : RNF env x) (free : x.nestOcc J.ctx.names J.ctx.nP (J.ctx.hiAt prog.length) = false)
    (eq : Expr.ErasedEq y (Expr.substFvars b d s x)) :
    eval J.M J.ψ (setFs υ d as) ρ₀ y = eval m.M J.ψ (setFs σ b as) ρ₀ x := by
  rw [eval_erasedEq _ eq ρ₀, eval_substFvars S.closed, eval_congr_M_rnf S.agree ρ₀ rn]
  let u := substFvarsVal J.M J.ψ b d s (setFs υ d as)
  let v := fun i => if i < b + as.length then u i else setFs σ b as i
  refine (eval_congr_σ (σ' := v) (fun _ h => (ite_eq_left h).symm) ρ₀ sc).trans ?_
  refine invOnF_of_nestOcc (M := J.M) (φ := J.ψ) free v _ fun i hi => ?_
  unfold v
  split
  · rename_i h
    unfold u substFvarsVal
    by_cases lt : i < b
    · rw [ite_eq_left lt, setFs_lt as lt, ← (S.variableAt i lt hi).2]
      exact eval_congr_σ (fun _ h => setFs_lt as h) _ (S.scope i lt)
    rw [ite_eq_right lt]
    obtain ⟨k, rfl⟩ : ∃ k, i = b + k := ⟨i - b, by omega⟩
    rw [show b + k - b + d = d + k by omega, setFs_at as (by omega), setFs_at as (by omega)]
  · rfl

include S in
theorem fits {bs ys : List Expr} (pre : List V) (fr : FramesAt (b + pre.length) bs)
    (ok : ∀ x ∈ bs, RNF env x ∧ x.nestOcc J.ctx.names J.ctx.nP (J.ctx.hiAt prog.length) = false)
    (eq : ErasedEqs ys (bs.map (Expr.substFvars b d s))) {as : List V}
    (fit : FitsS (openTele J.M J.ψ ρ₀ (setFs υ d pre) (d + pre.length) ys) as) :
    FitsS (openTele m.M J.ψ ρ₀ (setFs σ b pre) (b + pre.length) bs) as := by
  induction bs generalizing pre ys as with
  | nil =>
    cases ys with
    | nil => exact fit
    | cons => exact eq.elim
  | cons x bs ih =>
    cases ys with
    | nil => exact eq.elim
    | cons y ys =>
    cases as with
    | nil => exact fit.elim
    | cons a as =>
    have ⟨rn, free⟩ := ok x List.mem_cons_self
    have ev := S.value pre (fr 0 (by simp)).1.fvarsBelow rn free eq.1
    refine ⟨ev ▸ fit.1, ?_⟩
    have fr' : FramesAt (b + (pre ++ [a]).length) bs := by
      intro k hk
      have h := fr (k + 1) (by simpa using hk)
      simp only [List.getElem_cons_succ] at h
      rw [List.length_append, List.length_singleton,
        show b + (pre.length + 1) + k = b + pre.length + (k + 1) by omega]
      exact h
    have step := ih (pre ++ [a]) fr' (fun z hz => ok z (List.mem_cons_of_mem _ hz))
      (ys := ys) eq.2 (as := as)
    simp only [setFs_append, setFs_cons, setFs_nil, List.length_append, List.length_singleton,
      ← Nat.add_assoc] at step
    exact step fit.2

include S in
theorem indices {args ys : List Expr} (as : List V)
    (ok : ∀ x ∈ args, x.fvarsBelow (b + as.length) ∧ RNF env x ∧
      x.nestOcc J.ctx.names J.ctx.nP (J.ctx.hiAt prog.length) = false)
    (eq : ErasedEqs ys (args.map (Expr.substFvars b d s))) :
    keyVals J.M J.ψ ys (setFs υ d as) = keyVals m.M J.ψ args (setFs σ b as) := by
  induction args generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons => exact eq.elim
  | cons a args ih =>
    cases ys with
    | nil => exact eq.elim
    | cons y ys =>
      have ⟨sc, rn, free⟩ := ok a List.mem_cons_self
      rw [keyVals, keyVals, List.map_cons, List.map_cons, S.value as sc rn free eq.1]
      exact congrArg (List.cons _) (ih (ys := ys) (fun z hz => ok z (List.mem_cons_of_mem _ hz)) eq.2)

end Substitution
end ConLeche.Model.ClassCalls
