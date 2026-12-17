module

public import ConLeche.Kernel.Inductives.Positivity
public import ConLeche.Kernel.Inductives.RecCheck
public import ConLeche.Kernel.Inductives.StructParts
public import ConLeche.Verify.Subst
public import ConLeche.Verify.Inductives.ClassGenScope
public import ConLeche.Verify.Shift
import ConLeche.Verify.Inductives.ReplaceApps
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.InstLevels
import ConLeche.Verify.Level
import ConLeche.Verify.SubstFvars

public section

/-!
# Syntax facts for the inductive tier

Facts about terms that the model's inductive tier uses: annotations (`Expr.ErasedEq`),
scoping, application spines, telescopes and level lists.
-/

namespace ConLeche

theorem structPsAt_succ_instantiate1 (a : Expr) (k n : Nat) :
    (structPsAt k (n + 1)).map (·.instantiate1 a (k + n)) = a :: structPsAt k n := by
  apply List.ext_getElem
  · simp [structPsAt]
  intro i hi _
  cases i with
  | zero => simp [structPsAt, Expr.instantiate1]
  | succ i =>
    simp only [structPsAt, List.length_map, List.length_range] at hi
    have lt : k + (n + 1) - 1 - (i + 1) < k + n := by omega
    simp only [structPsAt, List.getElem_cons_succ, List.getElem_map, List.getElem_range,
      Expr.instantiate1, ite_eq_right (Nat.ne_of_lt lt), ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt lt))]
    congr 1
    omega

/-- Abstracting over the members keeps the level parameters defined. -/
theorem allLevelParamsDefined_nestCanonCrest {ps ns : List Name} {us : List Level} {n : Nat}
    {e A : Expr}
    (he : e.allLevelParamsDefined ps = true) (h : nestCanonCrest ns us n e = some A) :
    A.allLevelParamsDefined ps = true := by
  obtain ⟨r, op, rfl⟩ := Option.map_eq_some_iff.mp h
  clear h
  have vars : ∀ x ∈ nestPhs n, ∃ i, x = Expr.fvar i (.sort .zero) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨i, rfl⟩
  have hr : r.allLevelParamsDefined ps = true := by
    generalize nestPhs n = xs at op vars
    induction xs generalizing e with
    | nil => exact (Option.some.inj op : e = r) ▸ he
    | cons x xs ih =>
      obtain ⟨i, rfl⟩ := vars x List.mem_cons_self
      cases e <;> simp only [instPisWith, reduceCtorEq] at op
      exact ih (Expr.allLevelParamsDefined_instantiate1 (ty := .sort .zero) (d := i) rfl 0
        (Bool.and_eq_true_iff.mp he).2) op (fun _ hx => vars _ (List.mem_cons_of_mem _ hx))
  clear op
  have hole : ∀ {x y : Expr}, x.appHole? (nestCanonSub ns us n) 0 n = some y →
      y.allLevelParamsDefined ps = true := by
    intro x y hy
    have ⟨_, _, hf⟩ := Expr.appHole?_some hy
    obtain ⟨_, _, _, _, rfl⟩ := nestCanonSub_some hf
    rfl
  induction r with
  | app _ _ f a =>
    rw [Expr.replaceApps_app]
    split
    · exact hole (by assumption)
    exact Bool.and_eq_true_iff.mpr ⟨f (Bool.and_eq_true_iff.mp hr).1, a (Bool.and_eq_true_iff.mp hr).2⟩
  | const =>
    rw [Expr.replaceApps_const]
    split
    · exact hole (by assumption)
    exact hr
  | _ => simp_all [Expr.replaceApps, Expr.allLevelParamsDefined]

/-- Opening a bound variable at a free variable commutes with taking the application
arguments. -/
theorem Expr.getAppArgs_instantiate1_fvar (e ty : Expr) (d k : Nat) :
    (e.instantiate1 (.fvar d ty) k).getAppArgs =
      e.getAppArgs.map (·.instantiate1 (.fvar d ty) k) := by
  induction e with
  | app f a ih => simp [Expr.instantiate1, Expr.getAppArgs, ih]
  | bvar => simp only [Expr.instantiate1]; split <;> simp [Expr.getAppArgs] <;> split <;> rfl
  | _ => rfl

theorem Nat.le_foldl_max {n b : Nat} {ns : List Nat} (h : n ≤ b ∨ n ∈ ns) : n ≤ ns.foldl max b := by
  induction ns generalizing b with
  | nil => simpa using h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    apply ih
    rcases h with le | rfl | tail
    · exact .inl (Nat.le_trans le (Nat.le_max_left _ _))
    · exact .inl (Nat.le_max_right _ _)
    exact .inr tail

/-- Replacements that agree below `d` agree on a term scoped below `d`. -/
theorem Expr.replaceFVars_congr_below {f g : Nat → Option Expr} {d : Nat} (same : ∀ i,
    i < d → f i = g i)
    (e : Expr) (sc : e.fvarsBelow d) : e.replaceFVars f = e.replaceFVars g := by
  induction e <;> simp_all only [Expr.fvarsBelow, Expr.replaceFVars]

/-- Terms that differ only in annotations have the same variable bounds. -/
theorem Expr.erasedEq_ranges {a b : Expr} (eq : Expr.ErasedEq a b) :
    a.fvarRange = b.fvarRange ∧ a.bvarBound = b.bvarBound := by
  induction a generalizing b <;> cases b <;> simp only [Expr.ErasedEq] at eq <;>
    simp only [Expr.fvarRange, Expr.bvarBound] <;> grind

/-- Moving to the openers forgets the annotations of the variables below them. -/
theorem targetCanonParams_erasedEq {pfvs : List Expr} {a b : Expr}
    (eq : Expr.ErasedEq a b) (sc : a.fvarsBelow pfvs.length) :
    targetCanonParams pfvs a = targetCanonParams pfvs b := by
  unfold targetCanonParams
  induction a generalizing b with
  | fvar i A =>
    cases b <;> simp only [Expr.ErasedEq] at eq
    subst eq
    have hi : i < pfvs.length := sc
    simp [Expr.replaceFVars, List.getElem?_eq_getElem hi]
  | _ => cases b <;> simp only [Expr.ErasedEq] at eq <;>
    simp only [Expr.fvarsBelow, Expr.replaceFVars] at sc ⊢ <;> grind

theorem Level.isEquivList_self (ls : List Level) : Level.isEquivList ls ls = true := by
  induction ls with
  | nil => rfl
  | cons u us ih =>
    have h : Level.isEquiv u u = true := Level.isEquiv_of_beq (by simp)
    simp [Level.isEquivList, h, ih]

section
variable {d : Nat}

/-- The motive's type: the index binders and then the major binder, closed over a sort. -/
theorem closeTelescope_forallE_sort (bs : List Expr) (a : Expr) (u : Level) (d : Nat) :
    closeTelescope bs d (.forallE a (.sort u)) =
      closeTelescope (bs ++ [a]) d (.sort u) := by
  induction bs generalizing d with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, closeTelescope, ih]

end

section
variable {p : Nat} {d : Nat}

/-- Scoping at depth `p` carries back along `Expr.ErasedEq`, which keeps free variables. -/
theorem Expr.wscoped_of_erasedEq {a b : Expr} (h : Expr.ErasedEq a b)
    (ha : Expr.WScoped d a) (hb : Expr.WScoped p b) : Expr.WScoped p a := by
  induction a generalizing b with
  | fvar =>
    cases b <;> simp only [Expr.ErasedEq] at h
    simp only [Expr.WScoped] at ha hb ⊢
    exact ⟨h.symm ▸ hb.1, ha.2⟩
  | _ => cases b <;> simp_all [Expr.ErasedEq, Expr.WScoped] <;> grind

end

section
variable {d : Nat}

/-- Abstracting a free variable and instantiating it again gives the expression back, up to
the variable's annotation. -/
theorem Expr.instantiate1_abstract1_erasedEq (a e : Expr) (k : Nat)
    (h : e.looseBVarsBounded k = true) :
    Expr.ErasedEq ((e.abstract1 d k).instantiate1 (.fvar d a) k) e := by
  induction e generalizing k with
  | bvar =>
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp [Expr.abstract1, Nat.ne_of_lt h, Nat.not_lt_of_ge (Nat.le_of_lt h),
      Expr.ErasedEq]
  | fvar i ty =>
    by_cases hi : i = d <;> simp [hi, Expr.abstract1, Expr.ErasedEq]
  | _ => simp_all [Expr.looseBVarsBounded, Expr.abstract1, Expr.instantiate1, Expr.ErasedEq]

end

/-- Replacing free variables by the same variables with other annotations changes a term only
in its annotations. -/
theorem Expr.replaceFVars_fvars_erasedEq {g : Nat → Option Expr}
    (h : ∀ i a, g i = some a → ∃ ty, a = .fvar i ty) (e : Expr) :
    Expr.ErasedEq (e.replaceFVars g) e := by
  induction e with
  | fvar i ty =>
    simp only [Expr.replaceFVars]
    cases hg : g i with
    | none => exact Expr.ErasedEq.rfl _
    | some a =>
      obtain ⟨ty, rfl⟩ := h i a hg
      rfl
  | _ => simp_all [Expr.replaceFVars, Expr.ErasedEq]

section
variable {vs : List Expr}

/-- The free variables `d + k` with types scoped at their positions are scoped at any depth
`n ≥ d + vs.length`. -/
theorem scB_of_fvars {d : Nat} {vs : List Expr}
    (vars : ∀ (k : Nat) (v : Expr), vs[k]? = some v → ∃ a, v = .fvar (d + k) a ∧ ScB (d + k) a)
    {n : Nat} (hl : d + vs.length ≤ n) : ∀ v ∈ vs, ScB n v := by
  intro v h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  have ⟨_, eq, sc⟩ := vars _ _ (List.getElem?_eq_getElem hk)
  rw [eq]
  exact ScB.fvar (by omega) sc

end

/-- Two applications of the same constant to the canonical variables `0 ..< n` differ only in
annotations. -/
theorem Expr.erasedEq_of_phApp? {n : Nat} {p : Name × List Level} {a b : Expr}
    (ha : a.phApp? 0 n = some p) (hb : b.phApp? 0 n = some p) : Expr.ErasedEq a b := by
  induction n generalizing a b with
  | zero => rw [Expr.phApp?_zero ha, Expr.phApp?_zero hb]; exact Expr.ErasedEq.rfl _
  | succ n ih =>
    obtain ⟨f, A, rfl, hf⟩ := Expr.phApp?_succ ha
    obtain ⟨g, B, rfl, hg⟩ := Expr.phApp?_succ hb
    exact ⟨ih hf hg, rfl⟩

section
variable {us : List Level} {ds : List Expr}

theorem Expr.mkAppN_const_inj {n n' : Name} {us us' : List Level} {ds ds' : List Expr}
    (h : some (Expr.mkAppN (.const n us) ds) = some (Expr.mkAppN (.const n' us') ds')) :
    n = n' ∧ us = us' ∧ ds = ds' := by
  have head := congrArg Expr.getAppFn (Option.some.inj h)
  have args := congrArg Expr.getAppArgs (Option.some.inj h)
  rw [Expr.getAppFn_mkAppN, Expr.getAppFn_mkAppN] at head
  rw [Expr.getAppArgs_mkAppN, Expr.getAppArgs_mkAppN] at args
  have ⟨hn, hu⟩ := Expr.const.inj head
  exact ⟨hn, hu, args⟩

end

end ConLeche
