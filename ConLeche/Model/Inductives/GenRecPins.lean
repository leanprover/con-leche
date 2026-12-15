module

public import ConLeche.Model.Inductives.GenRecRules

public section

/-!
# The `.nested` pins' grading on values (task NOTERM, wave B, L5 Gen bulk)

The second half of the grading row of `GenRows.rules` (`GenRecFinal.lean`): every `.nested`
pin of a generated rule, instantiated at a use of the recursor, is graded under every prefix
spine fitting the recursor's rule prefix.  An outside class's rules fire `auxRuleFire`
(`Kernel/Inductives/RecCheck.lean`): the pins are the class's parameter expressions `ds` closed
over the rule prefix (`Expr.abstractPrefix rP 0`), so under `pushList zs ρ₀` a pin reads as its
`ds` entry at the prefix values `setFs σ₀ 0 zs` (`WD_abstractPrefix`).  The old file
(`recStagePinsOk`, `storedMajorArg_graded`) read the pins through the stored type's inference.

* `WD_abstractPrefix` — a term closed over its first `k` free variables, read under the values
  pushed, is the term read at those values (generic);
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule TargetMajor BlockShape
  ClassGen ClassRead GenRecRun ClassGenScoped NestState ρ₀ σ₀ consBlockRecsT recLps mkFEnv)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. Closing a prefix of free variables -/

omit [SetTheory V] in
/-- `pushList` is the bulk insertion of the reversed list at cursor `0`. -/
theorem pushList_eq_instEList : ∀ (zs : List V) (ρ : BVarIdx → V),
    pushList zs ρ = instEList 0 zs.reverse ρ
  | [], ρ => by rw [List.reverse_nil, instEList_nil]; rfl
  | z :: zs, ρ => by
    rw [pushList, pushList_eq_instEList zs (push z ρ), List.reverse_cons]
    funext i
    simp only [instEList, Nat.not_lt_zero, ite_false, Nat.sub_zero, List.length_append,
      List.length_reverse, List.length_singleton]
    by_cases h1 : i < zs.length
    · have h1' : i < zs.length + 1 := by omega
      simp only [h1, h1', dite_true]
      rw [List.getElem_append_left (by simpa using h1)]
    · by_cases h2 : i = zs.length
      · subst h2; simp [push]
      · have h3 : ¬ i < zs.length + 1 := by omega
        simp only [h1, h3, dite_false]
        obtain ⟨j, hj⟩ : ∃ j, i - zs.length = j + 1 := ⟨i - zs.length - 1, by omega⟩
        have hk : i - (zs.length + 1) = j := by omega
        rw [hj, hk]; rfl

/-- Abstracting the last of `k + 1` free variables leaves the others below `k`. -/
theorem fvarsBelow_abstract1_last {k : Nat} : ∀ {e : Expr} {c : Nat},
    Expr.fvarsBelow (k + 1) e → Expr.fvarsBelow k (e.abstract1 k c)
  | .bvar _, _, _ => by simp [Expr.abstract1, Expr.fvarsBelow]
  | .fvar l _, _, h => by
    simp only [Expr.fvarsBelow] at h
    simp only [Expr.abstract1]
    split
    · simp [Expr.fvarsBelow]
    · simp only [Expr.fvarsBelow]; omega
  | .sort _, _, _ => by simp [Expr.abstract1, Expr.fvarsBelow]
  | .const _ _, _, _ => by simp [Expr.abstract1, Expr.fvarsBelow]
  | .lit _, _, _ => by simp [Expr.abstract1, Expr.fvarsBelow]
  | .app f a, _, h => by
    simp only [Expr.fvarsBelow] at h
    simp only [Expr.abstract1, Expr.fvarsBelow]
    exact ⟨fvarsBelow_abstract1_last h.1, fvarsBelow_abstract1_last h.2⟩
  | .lam t b, _, h => by
    simp only [Expr.fvarsBelow] at h
    simp only [Expr.abstract1, Expr.fvarsBelow]
    exact ⟨fvarsBelow_abstract1_last h.1, fvarsBelow_abstract1_last h.2⟩
  | .forallE t b, _, h => by
    simp only [Expr.fvarsBelow] at h
    simp only [Expr.abstract1, Expr.fvarsBelow]
    exact ⟨fvarsBelow_abstract1_last h.1, fvarsBelow_abstract1_last h.2⟩
  | .letE t v b, _, h => by
    simp only [Expr.fvarsBelow] at h
    simp only [Expr.abstract1, Expr.fvarsBelow]
    exact ⟨fvarsBelow_abstract1_last h.1, fvarsBelow_abstract1_last h.2.1,
      fvarsBelow_abstract1_last h.2.2⟩
  | .proj _ _ e, _, h => by
    simp only [Expr.fvarsBelow] at h
    simp only [Expr.abstract1, Expr.fvarsBelow]
    exact fvarsBelow_abstract1_last h

/-- **A term closed over its first `k` free variables at cursor `c`** (`Expr.abstractPrefix`),
read with the values inserted there, is the term read at those values. -/
theorem WD_abstractPrefix {M : Name → List Nat → V} {φ : Name → Nat} :
    ∀ (k c : Nat) {e : Expr} (σ : Nat → V) (ρ : BVarIdx → V) (zs : List V), zs.length = k →
      e.looseBVarsBounded c = true → Expr.fvarsBelow k e →
      (WellDenoted M φ σ (instEList c zs.reverse ρ) (Expr.abstractPrefix k c e) ↔
        WellDenoted M φ (setFs σ 0 zs) ρ e)
  | 0, c, e, σ, ρ, zs, hl, _, _ => by
    rw [List.length_eq_zero_iff.mp hl]
    simp [Expr.abstractPrefix, instEList_nil]
  | k + 1, c, e, σ, ρ, zs, hl, hb, hf => by
    obtain ⟨zs', z, rfl⟩ : ∃ zs' z, zs = zs' ++ [z] := by
      rcases List.eq_nil_or_concat zs with h | ⟨zs', z, h⟩
      · subst h; exact absurd hl (by simp)
      · exact ⟨zs', z, by rw [h, List.concat_eq_append]⟩
    have hl' : zs'.length = k := by simpa using hl
    rw [Expr.abstractPrefix, List.reverse_append, List.reverse_singleton, List.singleton_append,
      ← instEList_cons,
      WD_abstractPrefix k (c + 1) σ (instE c z ρ) zs' hl'
        (looseBVarsBounded_abstract1 e c hb) (fvarsBelow_abstract1_last hf),
      setFs_append, hl', Nat.zero_add, setFs_cons, setFs_nil]
    exact WD_abstract1F z hb hf

end ConLeche.Model
