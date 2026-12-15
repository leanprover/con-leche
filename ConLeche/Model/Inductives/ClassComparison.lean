module

public import ConLeche.Model.Inductives.ClassKey
import ConLeche.Verify.Inductives.RecCheckScope
import ConLeche.Verify.Rules.Bridge

public section

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS TeleS)
open ConLeche (Env Expr Name Level BVarIdx ScB targetAbs targetHoles targetCanonParams ρ₀ pureOps)

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {ψ : Name → Nat}
  {σ τ : Nat → V} {pfvs tys : List Expr} {names : List Name} {ls : List Level}

structure ClassComparison (M : Name → List Nat → V) (ψ : Name → Nat) (σ τ : Nat → V)
    (pfvs tys : List Expr) (names : List Name) (ls : List Level) : Prop where
  param : ∀ i x, pfvs[i]? = some x → ∃ ty, x = .fvar i ty ∧ τ i = σ i
  former : ∀ n i, names.findIdx? (· == n) = some i → i < tys.length →
    τ (pfvs.length + i) = M n (ls.map (Level.eval ψ))
  ok : ∀ x ∈ pfvs ++ targetHoles tys pfvs.length,
    Expr.WScoped (pfvs.length + tys.length) x ∧ Expr.LeavesBounded x ∧ FvarsOk M ψ τ x

namespace ClassComparison

variable (C : ClassComparison M ψ σ τ pfvs tys names ls)

include C in
theorem value (e : Expr) (he : e.fvarsBelow pfvs.length) (ρ : BVarIdx → V) :
    eval M ψ τ ρ (targetAbs names ls (targetHoles tys pfvs.length) (targetCanonParams pfvs e)) =
      eval M ψ σ ρ e := by
  unfold targetCanonParams
  induction e generalizing ρ with
  | bvar | sort => rfl
  | lit => rw [Expr.replaceFVars, targetAbs]; exact eval_fvar_irrel rfl τ σ ρ
  | fvar i t =>
    have hi : i < pfvs.length := he
    have ⟨ty, eq, val⟩ := C.param i _ (List.getElem?_eq_getElem hi)
    rw [Expr.replaceFVars, List.getElem?_eq_getElem hi, Option.getD_some, eq,
      targetAbs, eval_fvar, eval_fvar, val]
  | const n us =>
    rw [Expr.replaceFVars, targetAbs]
    split
    · rename_i h
      have : us = ls := by simpa using h
      subst us
      split
      · rename_i i hi
        rw [List.getD_eq_getElem?_getD, targetHoles, List.getElem?_map]
        by_cases lt : i < tys.length
        · rw [List.getElem?_range lt, Option.map_some, Option.getD_some, eval_fvar, eval_const]
          exact C.former n i hi lt
        rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt lt)]
        rfl
      · rfl
    · rfl
  | app f a ihf iha =>
    rw [Expr.replaceFVars, targetAbs, eval_app, eval_app, ihf he.1, iha he.2]
  | lam t b iht ihb =>
    rw [Expr.replaceFVars, targetAbs, eval_lam, eval_lam, iht he.1]
    congr 1; funext x; exact ihb he.2 _
  | forallE t b iht ihb =>
    rw [Expr.replaceFVars, targetAbs, eval_forallE, eval_forallE, iht he.1]
    congr 1; funext x; exact ihb he.2 _
  | letE t v b _ ihv ihb =>
    rw [Expr.replaceFVars, targetAbs, eval_letE, eval_letE, ihv he.2.1, ihb he.2.2]
  | proj s i e ih =>
    rw [Expr.replaceFVars, targetAbs, eval_proj, eval_proj, ih he]

private theorem leaves (e : Expr) (he : e.fvarsBelow pfvs.length) :
    ∀ l ∈ (targetCanonParams pfvs e).fvarLeaves, ∃ x ∈ pfvs, l ∈ x.fvarLeaves := by
  unfold targetCanonParams
  induction e with
  | bvar | sort | lit | const => simp [Expr.replaceFVars, Expr.fvarLeaves]
  | fvar i ty =>
    have hi : i < pfvs.length := he
    rw [Expr.replaceFVars, List.getElem?_eq_getElem hi, Option.getD_some]
    exact fun _ h => ⟨_, List.getElem_mem hi, h⟩
  | app _ _ h g | lam _ _ h g | forallE _ _ h g =>
    simp only [Expr.replaceFVars, Expr.fvarLeaves, List.mem_append]
    exact fun l hl => hl.elim (h he.1 l) (g he.2 l)
  | letE _ _ _ h g f =>
    simp only [Expr.replaceFVars, Expr.fvarLeaves, List.mem_append]
    exact fun l hl => hl.elim (fun h' => h'.elim (h he.1 l) (g he.2.1 l)) (f he.2.2 l)
  | proj _ _ _ h => rw [Expr.replaceFVars, Expr.fvarLeaves]; exact h he

include C in
theorem frame {env : Env} {e t : Expr} (he : e.fvarsBelow pfvs.length)
    (hi : ConLeche.inferTypeCore .verified false env (pfvs.length + tys.length)
      (targetAbs names ls (targetHoles tys pfvs.length) (targetCanonParams pfvs e)) = .ok t) :
    Frame (pfvs.length + tys.length)
      (targetAbs names ls (targetHoles tys pfvs.length) (targetCanonParams pfvs e)) ∧
    FvarsOk M ψ τ (targetAbs names ls (targetHoles tys pfvs.length) (targetCanonParams pfvs e)) := by
  have placed : ∀ l ∈ (targetAbs names ls (targetHoles tys pfvs.length)
      (targetCanonParams pfvs e)).fvarLeaves, ∃ x ∈ pfvs ++ targetHoles tys pfvs.length,
        l ∈ x.fvarLeaves := by
    intro l hl
    rcases ConLeche.targetAbs_fvarLeaves _ l hl with h | ⟨x, hx, h⟩
    · have ⟨x, hx, hlx⟩ := leaves e he l h
      exact ⟨x, List.mem_append_left _ hx, hlx⟩
    · exact ⟨x, List.mem_append_right _ hx, h⟩
  refine ⟨⟨ConLeche.targetAbs_WScoped (fun x h => (C.ok x (List.mem_append_right _ h)).1) _
    (ConLeche.targetCanonParams_WScoped (fun x h => (C.ok x (List.mem_append_left _ h)).1) e he),
    ConLeche.infer_full_bvarClosed (ConLeche.Rules.inferTypeCore_bridge hi),
    fun l hl => ?_⟩, fun l hl => ?_⟩
  · have ⟨x, hx, h⟩ := placed l hl
    exact (C.ok x hx).2.1 l h
  · have ⟨x, hx, h⟩ := placed l hl
    exact (C.ok x hx).2.2 l h

include C in
theorem equal {env : Env} (hI : InferClaim env M ψ) (hD : DefEqClaim env M ψ)
    {as bs : List Expr}
    (hm : ConLeche.targetParamsDefEq (pureOps .verified) env (pfvs.length + tys.length)
      (targetAbs names ls (targetHoles tys pfvs.length)) pfvs as bs = .ok true)
    {T : TeleS V as.length} (ht : TeleTy T) (ha : FitsS T (keyVals M ψ as σ))
    (hb : FitsS T (keyVals M ψ bs σ)) : keyVals M ψ as σ = keyVals M ψ bs σ := by
  have ⟨len, h⟩ := ConLeche.targetParamsDefEq_true hm
  refine FitsS.eq_of_cond_getD ht ha hb fun i hi => ?_
  have hj : i < bs.length := len ▸ hi
  have ⟨_, _, h₁, h₂, cmp⟩ := h i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
  have a := Expr.fvarsBelow_iff.mpr (Expr.fvarB_eq as[i] ▸ h₁ : as[i].fvarRange ≤ pfvs.length)
  have b := Expr.fvarsBelow_iff.mpr (Expr.fvarB_eq bs[i] ▸ h₂ : bs[i].fvarRange ≤ pfvs.length)
  simp only [keyVals, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  rw [← C.value _ a, ← C.value _ b]
  rcases cmp with eq | ⟨⟨ta, ia⟩, ⟨tb, ib⟩, hd⟩
  · rw [eq]; exact fun _ _ => rfl
  have ⟨fa, va⟩ := C.frame a (t := ta) (env := env) ia
  have ⟨fb, vb⟩ := C.frame b (t := tb) (env := env) ib
  exact hD hd fa fb τ va vb (hI ia fa τ va).1 (hI ib fb τ vb).1

end ClassComparison
end ConLeche.Model
