module

public import ConLeche.Model.Inductives.Components
public import ConLeche.Semantics.EvalLift
import ConLeche.Semantics.EvalKit
import ConLeche.Semantics.EvalGen
import ConLeche.Verify.LooseBVar

public section

/-!
# The types of a structure's projections

A projection table's body for field `t` is that field's domain in the constructor's type, read
in the context of the parameters and the subject (bound variable 0), with each earlier field
replaced by the subject's projection (`structProjBodies`).  `projectionBody` reads that body on values: at a
subject `x` whose projections up to `t` are well-formed, and are the fields `fs` at `t` and
wherever a later field uses them, the body is a well-denoted type and projection `t + 1` of
`x` lies in it.  `Stored.projectType` (`Model/Inductives/Projection.lean`) applies it to the
block's tables.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} {ρ : BVarIdx → V} {e : Expr}
  {n : Nat} {k : Nat} [SetTheory V]

/-- `eval_instE_unused` for a telescope: one in which bound variable `k` does not occur reads alike
whatever value `k` takes. -/
theorem evalTele_instE_unused (h : e.hasLooseBVar k = false) (strip : (e.stripPis n).isSome = true)
    (x y : V) (ρ : Nat → V) :
    evalTele M ψ σ₀ n (instE k x ρ) e = evalTele M ψ σ₀ n (instE k y ρ) e := by
  induction n generalizing e k ρ with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_, _, rfl, hb⟩ := stripPis_succ strip
    have ⟨ha, h⟩ := Bool.or_eq_false_iff.mp h
    rw [evalTele, evalTele, (eval_instE_unused ha x y ρ).1]
    refine congrArg (TeleS.cons _) (funext fun z => ?_)
    rw [push_instE, push_instE]
    exact ih h hb _

end

section
variable {e : Expr} {n : Nat} {k : Nat}

theorem piBody_looseBVarsBounded (cl : e.looseBVarsBounded k = true)
    (strip : (e.stripPis n).isSome = true) :
    (piBody n e).looseBVarsBounded (k + n) = true := by
  induction n generalizing e k with
  | zero => exact cl
  | succ n ih =>
    obtain ⟨A, B, rfl, hb⟩ := stripPis_succ strip
    have ⟨_, h⟩ := Bool.and_eq_true_iff.mp cl
    rw [show k + (n + 1) = k + 1 + n by omega]
    exact ih h hb

end

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} {ρ : BVarIdx → V} {τ : BVarIdx → V}
  {n : Nat} [SetTheory V]

theorem push_ilV_of_below {vs : List Expr} {a : Expr} (hv : vs.length = n)
    (eq : ∀ j, j < n → ρ j = ilV M ψ σ₀ vs 0 τ j) :
    ∀ j, j < n + 1 → push (eval M ψ σ₀ τ a) ρ j = ilV M ψ σ₀ (a :: vs) 0 τ j := by
  intro j hj
  cases j with
  | zero => simp [ilV, push]
  | succ j =>
    have h := eq j (by omega)
    simp only [ilV, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.length_cons,
      show j < vs.length by omega, show j + 1 < vs.length + 1 by omega,
      List.getElem_cons_succ, push] at h ⊢
    exact h

end

end ConLeche.Model

namespace ConLeche.Model.IndSig lim
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {ψ : Name → Nat}
  {ρ τ : BVarIdx → V} {e : Expr} {n k : Nat}

/-- The induction behind `projectionBody`, over the field binders from `i` on: `rows` are the
bodies `structProjBodiesGo` builds from binder `i`, read in the frame `τ` of the parameters
and the subject. -/
theorem projectionRow {C : Expr} {T : Name} {p i t : Nat} {fs : List V} {x : V}
    (subject : τ 0 = x) (lt : t < fs.length)
    (ok : ∀ j, j ≤ t → FieldOk (j + 1) x)
    (read : ∀ j, (h : j ≤ t) → (j = t ∨ structUsedLater C p j = true) →
      field (j + 1) x = fs[j]'(Nat.lt_of_le_of_lt h lt))
    {vs rows : List Expr} (go : structProjBodiesGo T vs n i e = some rows)
    (he : piBody (p + i) C = e) (all : (C.stripPis (p + i + n)).isSome = true)
    (cl : e.looseBVarsBounded (p + i) = true)
    (wd : WellDenoted M ψ σ₀ ρ e) (fit : FitsS (evalTele M ψ σ₀ n ρ e) (fs.drop i))
    (len : vs.length = p + i) (args : ∀ v ∈ vs, WellDenoted M ψ σ₀ τ v)
    (eq : ∀ j, j < p + i → ρ j = ilV M ψ σ₀ vs 0 τ j) (lo : i ≤ t) (hi : t < i + n) :
    let body := rows.getD (t - i) default
    WellDenotedTy M ψ σ₀ τ body ∧ field (t + 1) x ∈ˢ eval M ψ σ₀ τ body := by
  induction n generalizing i ρ e vs rows with
  | zero => omega
  | succ n ih =>
    have sh := stripPis_piBody _ _ _ all
    rw [he] at sh
    obtain ⟨A, B, rfl, tail⟩ := stripPis_succ sh
    have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp cl
    have ⟨dom, rest⟩ := WD_forallE_hoist wd
    rw [List.drop_eq_getElem_cons (Nat.lt_of_le_of_lt lo lt)] at fit
    have ⟨hx, hf⟩ := FitsS_cons.mp fit
    rw [structProjBodiesGo] at go
    obtain ⟨bs, next, rfl⟩ := Option.map_eq_some_iff.mp go
    by_cases last : i = t
    · subst i
      simp only [Nat.sub_self, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        Option.getD_some, WellDenotedTy, WD_instantiateLift vs A 0 τ args,
        eval_instantiateLift, ← WD_congr_ρ ha eq, ← eval_congr_ρ ha eq]
      rw [read t (Nat.le_refl _) (.inl rfl)]
      exact ⟨dom, hx⟩
    have bound : (C.stripPis (p + i + 1)).isSome = true :=
      stripPis_isSome_le (by omega) all
    have eB : piBody (p + i + 1) C = B := by rw [← piBody_piBody bound, he]; rfl
    let a := structProjArgP T i
    have av : eval M ψ σ₀ τ a = field (i + 1) x := by
      rw [show a = Expr.proj T i (.bvar 0) from rfl, eval_proj, eval_bvar, subject]
    have step : WellDenoted M ψ σ₀ (push (eval M ψ σ₀ τ a) ρ) B ∧
        FitsS (evalTele M ψ σ₀ n (push (eval M ψ σ₀ τ a) ρ) B) (fs.drop (i + 1)) := by
      rw [av]
      by_cases use : structUsedLater C p i = true
      · rw [read i lo (.inr use)]
        exact ⟨(rest _ hx).1, hf⟩
      have ⟨⟨_, b⟩, st⟩ := Option.isSome_iff_exists.mp bound
      have eb := (piBody_of_stripPis st).symm.trans eB
      subst b
      have free : B.hasLooseBVar 0 = false := by
        simpa [structUsedLater, st, Expr.hasLooseBVarB_eq] using use
      have w := (eval_instE_unused (M := M) (ψ := ψ) free (field (i + 1) x) fs[i] ρ).2
      have f := evalTele_instE_unused (M := M) (ψ := ψ) free tail (field (i + 1) x) fs[i] ρ
      rw [instE_zero, instE_zero] at w f
      rw [w, f]
      exact ⟨(rest _ hx).1, hf⟩
    have arg : WellDenoted M ψ σ₀ τ a := by
      rw [show a = Expr.proj T i (.bvar 0) from rfl, WD_proj, eval_bvar, subject]
      exact ⟨trivial, ok i lo⟩
    rw [Nat.add_comm n 1, ← Nat.add_assoc (p + i)] at all
    have res := ih next eB all hb step.1 step.2 (by simp [len, Nat.add_assoc])
      (by simpa using And.intro arg args) (push_ilV_of_below len eq) (by omega) (by omega)
    dsimp only
    rw [show t - i = t - (i + 1) + 1 by omega, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ]
    exact res

/-- **A projection body is the projection's type**: at a subject `x` that reads as the fitting
fields `fs` where the body uses them, the body for field `t`, read under the parameters `ps`
and `x`, is a well-denoted type containing projection `t + 1` of `x`. -/
theorem projectionBody {T : Name} {ps fs : List V} {x : V} {p t : Nat} {rows : Array Expr}
    (bodies : structProjBodies T p n e = some rows)
    (strip : (e.stripPis (p + n)).isSome = true) (cl : e.looseBVarsBounded 0 = true)
    (wd : WellDenotedTy M ψ σ₀ ρ₀ e)
    (pars : FitsS (evalTele M ψ σ₀ p ρ₀ e) ps)
    (fit : FitsS (evalTele M ψ σ₀ n (pushList ps ρ₀) (piBody p e)) fs)
    (lt : t < fs.length)
    (ok : ∀ j, j ≤ t → FieldOk (j + 1) x)
    (read : ∀ j, (h : j ≤ t) → (j = t ∨ structUsedLater e p j = true) →
      field (j + 1) x = fs[j]'(Nat.lt_of_le_of_lt h lt)) :
    WellDenotedTy M ψ σ₀ (pushList (ps ++ [x]) ρ₀) (rows.getD t default) ∧
    field (t + 1) x ∈ˢ eval M ψ σ₀ (pushList (ps ++ [x]) ρ₀) (rows.getD t default) := by
  have sh := stripPis_isSome_le (Nat.le_add_right _ _) strip
  have ⟨⟨_, b⟩, h⟩ := Option.isSome_iff_exists.mp sh
  unfold structProjBodies at bodies
  rw [h, ← piBody_of_stripPis h] at bodies
  obtain ⟨bs, go, rfl⟩ := Option.map_eq_some_iff.mp bodies
  let τ := push x (pushList ps ρ₀)
  have size : (structProjPs p).reverse.length = p := by simp [structProjPs]
  have init : ∀ v ∈ (structProjPs p).reverse, WellDenoted M ψ σ₀ τ v := by
    intro v hv
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    trivial
  have eq : ∀ j, j < p → pushList ps ρ₀ j = ilV M ψ σ₀ (structProjPs p).reverse 0 τ j := by
    intro j hj
    simp only [ilV, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.length_reverse,
      structProjPs, List.getElem_map, List.getElem_range, List.length_map, List.length_range,
      hj, List.getElem_reverse, eval_bvar]
    rw [show p - (p - 1 - j) = j + 1 by omega]
    rfl
  have bounds := piBody_looseBVarsBounded cl sh
  rw [Nat.zero_add] at bounds
  have after := wellDenotedTy_piBody_of_fit sh wd pars
  have res := projectionRow (C := e) (p := p) (τ := τ) rfl lt ok read go rfl strip bounds
    after.1 fit size init eq (Nat.zero_le _) (by have := fit.length_eq; omega)
  rw [pushList_append]
  by_cases h : t < bs.length
  · simpa [τ, pushList, push, Array.getD, List.getD_eq_getElem?_getD, h] using res
  simpa [τ, pushList, push, Array.getD, List.getD_eq_getElem?_getD, h,
    List.getElem?_eq_none (Nat.le_of_not_lt h)] using res

end ConLeche.Model.IndSig lim
