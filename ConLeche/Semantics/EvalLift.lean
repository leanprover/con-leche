module

public import ConLeche.Semantics.EvalTele

@[expose] public section

/-!
# Lifting and simultaneous instantiation as bound-variable updates (task NOTERM, L5 Struct)

`Expr.liftLooseBVars` and `Expr.instantiateLift` (the simultaneous substitution of open values
that builds a structure's projection bodies, `structProjBodies`) read, under `eval` and
`WellDenoted`, as changes of the bound-variable valuation: `liftV a c ρ` skips `a` slots at the
cutoff `c` (`eval_liftLooseBVars`, `WD_liftLooseBVars`), and `ilV vs d ρ` reads the slots
`d, d + 1, …` as the values' readings below the `d` binders crossed (`eval_instantiateLift`,
`WD_instantiateLift`).  The list form of `pushList` (`pushList_lt`, `pushList_ge`,
`pushList_append`) is here too.
-/

namespace ConLeche.Sem

open SetTheory ConLeche.SetModel
open ConLeche (Expr Name Level LevelParam BVarIdx push)

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : LevelParam → Nat}
  {σ : Nat → V}

/-! ## `pushList` as a list -/

omit [SetTheory V] in
theorem pushList_append : ∀ (as bs : List V) (ρ : BVarIdx → V),
    pushList (as ++ bs) ρ = pushList bs (pushList as ρ)
  | [], _, _ => rfl
  | a :: as, bs, ρ => pushList_append as bs (push a ρ)

omit [SetTheory V] in
theorem pushList_ge : ∀ (as : List V) (ρ : BVarIdx → V) (j : Nat), as.length ≤ j →
    pushList as ρ j = ρ (j - as.length)
  | [], _, j, _ => by simp [pushList]
  | a :: as, ρ, j, h => by
    simp only [List.length_cons] at h ⊢
    show pushList as (push a ρ) j = _
    rw [pushList_ge as _ j (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, j - as.length = k + 1 := ⟨j - as.length - 1, by omega⟩
    rw [hk, show j - (as.length + 1) = k by omega]
    rfl

theorem pushList_lt : ∀ (as : List V) (ρ : BVarIdx → V) (j : Nat), j < as.length →
    pushList as ρ j = as.reverse.getD j empty
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: as, ρ, j, h => by
    show pushList as (push a ρ) j = _
    rw [List.reverse_cons, List.getD_eq_getElem?_getD]
    by_cases hj : j < as.length
    · rw [pushList_lt as _ j hj, List.getElem?_append_left (by simpa using hj),
        ← List.getD_eq_getElem?_getD]
    · simp only [List.length_cons] at h
      rw [pushList_ge as _ j (by omega), show j - as.length = 0 by omega,
        List.getElem?_append_right (by simp; omega), show j - as.reverse.length = 0 by simp; omega]
      rfl

/-! ## Lifting -/

/-- The valuation a lift by `a` at the cutoff `c` reads at. -/
def liftV (a c : Nat) (ρ : BVarIdx → V) : BVarIdx → V :=
  fun i => if i < c then ρ i else ρ (i + a)

omit [SetTheory V] in
theorem push_liftV (x : V) (a c : Nat) (ρ : BVarIdx → V) :
    push x (liftV a c ρ) = liftV a (c + 1) (push x ρ) := by
  funext i
  cases i with
  | zero => simp [liftV, push]
  | succ i =>
    show (if i < c then ρ i else ρ (i + a)) =
      (if i + 1 < c + 1 then push x ρ (i + 1) else push x ρ (i + 1 + a))
    by_cases h : i < c
    · rw [ite_eq_left h, ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right h, ite_eq_right (by omega), show i + 1 + a = (i + a) + 1 by omega]; rfl

/-- **A lift is a skip of `a` bound slots at the cutoff.** -/
theorem eval_liftLooseBVars (a : Nat) : ∀ (e : Expr) (c : Nat) (ρ : BVarIdx → V),
    eval M φ σ ρ (e.liftLooseBVars a c) = eval M φ σ (liftV a c ρ) e := by
  intro e
  induction e with
  | bvar i =>
    intro c ρ
    by_cases h : i ≥ c
    · simp [Expr.liftLooseBVars, h, liftV, show ¬ i < c by omega]
    · simp [Expr.liftLooseBVars, h, liftV, show i < c by omega]
  | fvar | sort | const => intro _ _; rfl
  | lit l => intro _ _; cases l <;> rfl
  | app f x ihf ihx => intro c ρ; simp only [Expr.liftLooseBVars, eval_app, ihf, ihx]
  | lam ty b iht ihb =>
    intro c ρ
    simp only [Expr.liftLooseBVars, eval_lam, iht]; congr 1; funext x
    rw [ihb, push_liftV]
  | forallE ty b iht ihb =>
    intro c ρ
    simp only [Expr.liftLooseBVars, eval_forallE, iht]; congr 1; funext x
    rw [ihb, push_liftV]
  | letE ty v b _ ihv ihb =>
    intro c ρ
    simp only [Expr.liftLooseBVars, eval_letE, ihv]
    rw [ihb, push_liftV]
  | proj s i e ih => intro c ρ; simp only [Expr.liftLooseBVars, eval_proj, ih]

/-- The grading twin of `eval_liftLooseBVars`. -/
theorem WD_liftLooseBVars (a : Nat) : ∀ (e : Expr) (c : Nat) (ρ : BVarIdx → V),
    WellDenoted M φ σ ρ (e.liftLooseBVars a c) ↔ WellDenoted M φ σ (liftV a c ρ) e := by
  intro e
  induction e with
  | bvar i => intro c ρ; by_cases h : i ≥ c <;> simp [Expr.liftLooseBVars, h]
  | fvar | sort | const => intro _ _; simp [Expr.liftLooseBVars]
  | lit l => intro _ _; cases l <;> simp [Expr.liftLooseBVars]
  | app f x ihf ihx =>
    intro c ρ
    simp only [Expr.liftLooseBVars]
    rw [WD_app, WD_app, ihf, ihx, eval_liftLooseBVars, eval_liftLooseBVars]
  | lam ty b iht ihb =>
    intro c ρ
    simp only [Expr.liftLooseBVars]
    rw [WD_lam, WD_lam, iht, eval_liftLooseBVars]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x => imp_congr Iff.rfl ?_))
    rw [ihb, push_liftV]
  | forallE ty b iht ihb =>
    intro c ρ
    simp only [Expr.liftLooseBVars]
    rw [WD_forallE, WD_forallE, iht, eval_liftLooseBVars]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (forall_congr' fun x => imp_congr Iff.rfl ?_)
      (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    · rw [ihb, push_liftV]
    · rw [eval_liftLooseBVars, push_liftV]
  | letE ty v b _ ihv ihb =>
    intro c ρ
    simp only [Expr.liftLooseBVars]
    rw [WD_letE, WD_letE, ihv, eval_liftLooseBVars, ihb, push_liftV]
  | proj s i e ih =>
    intro c ρ
    simp only [Expr.liftLooseBVars]
    rw [WD_proj, WD_proj, ih, eval_liftLooseBVars]

omit [SetTheory V] in
theorem liftV_zero (a : Nat) (ρ : BVarIdx → V) : liftV a 0 ρ = fun i => ρ (i + a) := by
  funext i; simp [liftV]

/-! ## Simultaneous instantiation -/

/-- The valuation `instantiateLift e vs d` reads `e` at: below `d` the binders crossed, then the
values read below them, then the rest lowered by the values' count. -/
noncomputable def ilV (M : Name → List Nat → V) (φ : LevelParam → Nat) (σ : Nat → V)
    (vs : List Expr) (d : Nat) (ρ : BVarIdx → V) : BVarIdx → V :=
  fun j => if j < d then ρ j else
    if h : j - d < vs.length then eval M φ σ (fun i => ρ (i + d)) vs[j - d]
    else ρ (j - vs.length)

theorem push_ilV (x : V) (vs : List Expr) (d : Nat) (ρ : BVarIdx → V) :
    push x (ilV M φ σ vs d ρ) = ilV M φ σ vs (d + 1) (push x ρ) := by
  funext j
  cases j with
  | zero => simp [ilV, push]
  | succ j =>
    show (if j < d then ρ j else
        if h : j - d < vs.length then eval M φ σ (fun i => ρ (i + d)) vs[j - d]
        else ρ (j - vs.length)) =
      (if j + 1 < d + 1 then push x ρ (j + 1) else
        if h : j + 1 - (d + 1) < vs.length then
          eval M φ σ (fun i => push x ρ (i + (d + 1))) vs[j + 1 - (d + 1)]
        else push x ρ (j + 1 - vs.length))
    simp only [Nat.add_sub_add_right]
    by_cases h1 : j < d
    · rw [ite_eq_left h1, ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right h1, ite_eq_right (by omega)]
      by_cases h2 : j - d < vs.length
      · rw [dite_eq_left h2, dite_eq_left h2]; rfl
      · rw [dite_eq_right h2, dite_eq_right h2, show j + 1 - vs.length = (j - vs.length) + 1 by omega]; rfl

/-- **Simultaneous instantiation is a bound-variable update** (`ilV`). -/
theorem eval_instantiateLift (vs : List Expr) : ∀ (e : Expr) (d : Nat) (ρ : BVarIdx → V),
    eval M φ σ ρ (e.instantiateLift vs d) = eval M φ σ (ilV M φ σ vs d ρ) e := by
  intro e
  induction e with
  | bvar j =>
    intro d ρ
    simp only [Expr.instantiateLift]
    by_cases h1 : j < d
    · simp [h1, ilV]
    · by_cases h2 : j - d < vs.length
      · simp only [h1, ↓reduceIte, h2, ↓reduceDIte, eval_liftLooseBVars, liftV_zero, eval_bvar,
          ilV]
      · simp [h1, h2, ilV]
  | fvar | sort | const => intro _ _; rfl
  | lit l => intro _ _; cases l <;> rfl
  | app f x ihf ihx => intro d ρ; simp only [Expr.instantiateLift, eval_app, ihf, ihx]
  | lam ty b iht ihb =>
    intro d ρ
    simp only [Expr.instantiateLift, eval_lam, iht]; congr 1; funext x
    rw [ihb, push_ilV]
  | forallE ty b iht ihb =>
    intro d ρ
    simp only [Expr.instantiateLift, eval_forallE, iht]; congr 1; funext x
    rw [ihb, push_ilV]
  | letE ty v b _ ihv ihb =>
    intro d ρ
    simp only [Expr.instantiateLift, eval_letE, ihv]
    rw [ihb, push_ilV]
  | proj s i e ih => intro d ρ; simp only [Expr.instantiateLift, eval_proj, ih]

/-- The grading twin of `eval_instantiateLift`, where the values are graded below the binders
crossed. -/
theorem WD_instantiateLift (vs : List Expr) : ∀ (e : Expr) (d : Nat) (ρ : BVarIdx → V),
    (∀ v ∈ vs, WellDenoted M φ σ (fun i => ρ (i + d)) v) →
    (WellDenoted M φ σ ρ (e.instantiateLift vs d) ↔ WellDenoted M φ σ (ilV M φ σ vs d ρ) e) := by
  have hsh : ∀ (x : V) (d : Nat) (ρ : BVarIdx → V),
      (fun i => push x ρ (i + (d + 1))) = fun i => ρ (i + d) := fun _ _ _ => rfl
  intro e
  induction e with
  | bvar j =>
    intro d ρ hv
    simp only [Expr.instantiateLift]
    by_cases h1 : j < d
    · simp [h1]
    · by_cases h2 : j - d < vs.length
      · simp only [h1, ↓reduceIte, h2, ↓reduceDIte, WD_liftLooseBVars, liftV_zero, WD_bvar,
          iff_true]
        exact hv _ (List.getElem_mem _)
      · simp [h1, h2]
  | fvar | sort | const => intro _ _ _; simp [Expr.instantiateLift]
  | lit l => intro _ _ _; cases l <;> simp [Expr.instantiateLift]
  | app f x ihf ihx =>
    intro d ρ hv
    simp only [Expr.instantiateLift]
    rw [WD_app, WD_app, ihf d ρ hv, ihx d ρ hv, eval_instantiateLift, eval_instantiateLift]
  | lam ty b iht ihb =>
    intro d ρ hv
    simp only [Expr.instantiateLift]
    rw [WD_lam, WD_lam, iht d ρ hv, eval_instantiateLift]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x => imp_congr Iff.rfl ?_))
    rw [ihb (d + 1) (push x ρ) (by rw [hsh]; exact hv), push_ilV]
  | forallE ty b iht ihb =>
    intro d ρ hv
    simp only [Expr.instantiateLift]
    rw [WD_forallE, WD_forallE, iht d ρ hv, eval_instantiateLift]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (forall_congr' fun x => imp_congr Iff.rfl ?_)
      (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    · rw [ihb (d + 1) (push x ρ) (by rw [hsh]; exact hv), push_ilV]
    · rw [eval_instantiateLift, push_ilV]
  | letE ty v b _ ihv ihb =>
    intro d ρ hv
    simp only [Expr.instantiateLift]
    rw [WD_letE, WD_letE, ihv d ρ hv, eval_instantiateLift,
      ihb (d + 1) _ (by rw [hsh]; exact hv), push_ilV]
  | proj s i e ih =>
    intro d ρ hv
    simp only [Expr.instantiateLift]
    rw [WD_proj, WD_proj, ih d ρ hv, eval_instantiateLift]

end ConLeche.Sem
