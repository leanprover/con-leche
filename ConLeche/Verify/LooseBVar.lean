module

public import ConLeche.Kernel.CoreDefs

public section

/-!
# Loose bound variables

Facts about `Expr.hasLooseBVar` and its executed form `Expr.hasLooseBVarB`
(the `bvarB` cutoff walk): the cutoff is sound, the occurrence of an index
is untouched by substituting a closed term for a higher one, and a bound
tightens where the top index does not occur.
-/

namespace ConLeche

private theorem bounded_succ_iff (e : Expr) (i : Nat) :
    e.looseBVarsBounded i = true ↔
      e.looseBVarsBounded (i + 1) = true ∧ e.hasLooseBVar i = false := by
  induction e generalizing i <;>
    simp only [Expr.looseBVarsBounded, Expr.hasLooseBVar, Bool.and_eq_true, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne, decide_eq_true_eq] <;> grind

/-- A node bounded at or below `i` has no loose `bvar i`. -/
theorem Expr.hasLooseBVar_eq_false_of_bound (e : Expr) (i : Nat) (h : e.bvarBound ≤ i) :
    e.hasLooseBVar i = false :=
  ((bounded_succ_iff e i).mp (Expr.looseBVarsBounded_iff.mpr h)).2

/-- **The cutoff walk is `hasLooseBVar`.** -/
theorem Expr.hasLooseBVarB_eq : ∀ (i : Nat) (e : Expr), e.hasLooseBVarB i = e.hasLooseBVar i := by
  intro i e
  induction e generalizing i <;> rw [Expr.hasLooseBVarB.eq_def] <;>
    refine iteInduction (motive := (· = _))
      (fun h => (Expr.hasLooseBVar_eq_false_of_bound _ _ (by rw [← Expr.bvarB_eq]; exact h)).symm)
      (fun _ => ?_) <;>
    simp only [Expr.hasLooseBVar, *]

/-- A term bounded by `k` has no loose index at or above `k`. -/
theorem Expr.hasLooseBVar_eq_false_of_bounded (e : Expr) {k j : Nat}
    (h : e.looseBVarsBounded k = true) (hle : k ≤ j) : e.hasLooseBVar j = false :=
  Expr.hasLooseBVar_eq_false_of_bound e j (Nat.le_trans (Expr.looseBVarsBounded_iff.mp h) hle)

/-- **A bound tightens where its top index does not occur.** -/
theorem Expr.looseBVarsBounded_of_not_hasLooseBVar :
    ∀ (e : Expr) {k : Nat}, e.looseBVarsBounded (k + 1) = true → e.hasLooseBVar k = false →
      e.looseBVarsBounded k = true := by
  intro e k hb hn
  exact (bounded_succ_iff e k).mpr ⟨hb, hn⟩

/-- **Substituting a closed term for a higher index leaves a lower index's
occurrence as it was.** -/
theorem Expr.hasLooseBVar_instantiate1_lt {v : Expr} (hv : v.looseBVarsBounded 0 = true) :
    ∀ (e : Expr) {i j : Nat}, j < i → (e.instantiate1 v i).hasLooseBVar j = e.hasLooseBVar j := by
  intro e i j hji
  induction e generalizing i j with
  | bvar k =>
    simp only [Expr.instantiate1, Expr.hasLooseBVar]
    split
    · rw [Expr.hasLooseBVar_eq_false_of_bounded v hv (Nat.zero_le j)]
      exact (beq_eq_false_iff_ne.mpr (by omega)).symm
    · split
      · simp only [Expr.hasLooseBVar]
        rw [beq_eq_false_iff_ne.mpr (by omega), beq_eq_false_iff_ne.mpr (by omega)]
      · rfl
  | _ =>
    have hs := Nat.succ_lt_succ hji
    simp only [Expr.instantiate1, Expr.hasLooseBVar, *]

/-- Level instantiation leaves every index's occurrence as it was. -/
theorem Expr.hasLooseBVar_instantiateLevelParams (ks : List Name) (us : List Level) :
    ∀ (e : Expr) (j : Nat), (e.instantiateLevelParams ks us).hasLooseBVar j = e.hasLooseBVar j := by
  intro e
  induction e <;> intro j <;> simp_all [Expr.instantiateLevelParams, Expr.hasLooseBVar]

end ConLeche
