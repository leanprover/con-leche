module

public import ConLeche.Semantics.EvalWD

public section

/-!
# The level footprint `eval` reads (`lpDefFS`, task NOTERM, wave B)

`Model/Reading/LpDefF.lean` on values: `Expr.allLevelParamsDefined` looks inside a free
variable's type annotation, which `eval` and `WellDenoted` never read (a free variable reads
`σ`).  `lpDefFS` is the same footprint with the annotations ignored: an opening at free
variables keeps it (`lpDefFS_instantiate1`), and the value and the grading are level-congruent
under it (`eval_congr_φF`, `WD_congr_φF`).  The `denote` crossing laws of `Model/Reading/Levels.lean`
and `Model/Levels.lean` have no counterpart beyond `eval_instLevels`/`eval_instLevels_assign`
(`Semantics/Eval.lean`); `Model/Reading/SubstFvars.lean`'s is `eval_substFvars`
(`Semantics/EvalKit.lean`).
-/

namespace ConLeche.Model
open ConLeche.Sem SetTheory
open ConLeche (Expr Name Level LevelParam BVarIdx push)

universe w

variable {V : Type w} [SetTheory V]

/-- Are the level parameters `eval` can read among `ps`? `Expr.allLevelParamsDefined` with
the free variables' annotations ignored. -/
@[expose] def lpDefFS (ps : List Name) : Expr → Bool
  | .bvar _ => true
  | .fvar _ _ => true
  | .sort u => u.allParamsDefined ps
  | .const _ us => us.all (Level.allParamsDefined ps)
  | .app f a => lpDefFS ps f && lpDefFS ps a
  | .lam t b => lpDefFS ps t && lpDefFS ps b
  | .forallE t b => lpDefFS ps t && lpDefFS ps b
  | .letE t v b => lpDefFS ps t && lpDefFS ps v && lpDefFS ps b
  | .lit _ => true
  | .proj _ _ e => lpDefFS ps e

variable {ps : List Name}

omit [SetTheory V] in
theorem lpDefFS_of_allLevelParamsDefined :
    ∀ (e : Expr), e.allLevelParamsDefined ps = true → lpDefFS ps e = true := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [lpDefFS, ihf h.1, iha h.2, Bool.and_self]
  | lam t b iht ihb =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [lpDefFS, iht h.1, ihb h.2, Bool.and_self]
  | forallE t b iht ihb =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [lpDefFS, iht h.1, ihb h.2, Bool.and_self]
  | letE t v b iht ihv ihb =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [lpDefFS, iht h.1.1, ihv h.1.2, ihb h.2, Bool.and_self]
  | proj s i e ihe =>
    intro h
    simp only [Expr.allLevelParamsDefined] at h
    simp only [lpDefFS, ihe h]
  | bvar => intro _; rfl
  | fvar => intro _; rfl
  | lit => intro _; rfl
  | sort u => intro h; simpa [lpDefFS, Expr.allLevelParamsDefined] using h
  | const n us => intro h; simpa [lpDefFS, Expr.allLevelParamsDefined] using h

omit [SetTheory V] in
theorem lpDefFS_instantiate1 {v : Expr} (hv : lpDefFS ps v = true) :
    ∀ (e : Expr) (k : Nat), lpDefFS ps e = true → lpDefFS ps (e.instantiate1 v k) = true := by
  intro e
  induction e <;> intro k h <;> simp_all [Expr.instantiate1, lpDefFS]
  case bvar i =>
    split
    · exact hv
    · split <;> rfl


variable {M : Name → List Nat → V} {φ φ' : LevelParam → Nat}

/-- **The value reads the levels only at the footprint.** -/
theorem eval_congr_φF (hφ : ∀ p ∈ ps, φ p = φ' p) {σ : Nat → V} :
    ∀ {e : Expr} (ρ : BVarIdx → V), lpDefFS ps e = true →
      eval M φ σ ρ e = eval M φ' σ ρ e := by
  intro e
  induction e with
  | bvar | fvar => intro _ _; rfl
  | lit l => intro _ _; cases l <;> rfl
  | sort u => intro ρ h; simp only [eval_sort, Level.eval_ext h hφ]
  | const n us =>
    intro ρ h
    simp only [lpDefFS, List.all_eq_true] at h
    simp only [eval_const]
    congr 1
    exact List.map_congr_left fun u hu => Level.eval_ext (h u hu) hφ
  | app f a ihf iha =>
    intro ρ h; simp only [lpDefFS, Bool.and_eq_true] at h
    simp only [eval_app, ihf ρ h.1, iha ρ h.2]
  | lam ty b iht ihb =>
    intro ρ h; simp only [lpDefFS, Bool.and_eq_true] at h
    simp only [eval_lam, iht ρ h.1]; congr 1; funext x; exact ihb _ h.2
  | forallE ty b iht ihb =>
    intro ρ h; simp only [lpDefFS, Bool.and_eq_true] at h
    simp only [eval_forallE, iht ρ h.1]; congr 1; funext x; exact ihb _ h.2
  | letE ty v b _ ihv ihb =>
    intro ρ h; simp only [lpDefFS, Bool.and_eq_true] at h
    simp only [eval_letE, ihv ρ h.1.2]; exact ihb _ h.2
  | proj s i e ih => intro ρ h; simp only [lpDefFS] at h
                     simp only [eval_proj, ih ρ h]

/-- **The grading reads the levels only at the footprint.** -/
theorem WD_congr_φF (hφ : ∀ p ∈ ps, φ p = φ' p) {σ : Nat → V} :
    ∀ {e : Expr} (ρ : BVarIdx → V), lpDefFS ps e = true →
      (WellDenoted M φ σ ρ e ↔ WellDenoted M φ' σ ρ e) := by
  intro e
  induction e with
  | bvar | fvar | sort | const => intro _ _; simp
  | lit l => intro _ _; cases l <;> simp
  | app f a ihf iha =>
    intro ρ h; simp only [lpDefFS, Bool.and_eq_true] at h
    rw [WD_app, WD_app, ihf ρ h.1, iha ρ h.2, eval_congr_φF hφ ρ h.1, eval_congr_φF hφ ρ h.2]
  | lam ty b iht ihb =>
    intro ρ h; simp only [lpDefFS, Bool.and_eq_true] at h
    rw [WD_lam, WD_lam, iht ρ h.1, eval_congr_φF hφ ρ h.1]
    exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x =>
      imp_congr Iff.rfl (ihb _ h.2)))
  | forallE ty b iht ihb =>
    intro ρ h; simp only [lpDefFS, Bool.and_eq_true] at h
    rw [WD_forallE, WD_forallE, iht ρ h.1, eval_congr_φF hφ ρ h.1]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall_congr' fun x =>
      imp_congr Iff.rfl (ihb _ h.2)) (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    rw [eval_congr_φF hφ _ h.2]
  | letE ty v b _ ihv ihb =>
    intro ρ h; simp only [lpDefFS, Bool.and_eq_true] at h
    rw [WD_letE, WD_letE, ihv ρ h.1.2, eval_congr_φF hφ ρ h.1.2, ihb _ h.2]
  | proj s i e ih =>
    intro ρ h; simp only [lpDefFS] at h
    rw [WD_proj, WD_proj, ih ρ h, eval_congr_φF hφ ρ (e := e) h]

end ConLeche.Model
