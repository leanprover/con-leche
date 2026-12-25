module

public import ConLeche.Kernel.Justify
import ConLeche.Verify.Closure

/-!
# The solution's justification, read

`Solution.justifies_iff`: a statement is justified exactly if the solution has a constant of its
name with the same statement, and there is a set of names, holding everything the statement's type
reads, that is a **shared cone** (`Solution.Cone`): each of its names is the same constant in both
environments, and what that constant's laws, table and mates read is in the set.  The model's step
for a justified axiom reads the solution model's values on that set.
-/

public section

namespace ConLeche

/-- **A shared cone**: every name of `T` is shared, and what its constant follows is in `T`. -/
@[expose] def Solution.Cone (S : Solution) (E : Env) (T : Name → Prop) : Prop :=
  ∀ n, T n → S.shares E n = true ∧ ∀ m ∈ S.follows E n, T m

/-- **The solution justifies the statement `cv`** at the environment `E`, as a relation. -/
@[expose] def Solution.Justified (S : Solution) (E : Env) (cv : ConstantVal) : Prop :=
  ∃ c, S.env.find? cv.name = some c ∧ sameStatement cv c.toConstantVal = true ∧
    ∃ T : Name → Prop, S.Cone E T ∧ ∀ n ∈ cv.type.needs, T n

/-- What a shared name is. -/
theorem Solution.shares_iff {S : Solution} {E : Env} {n : Name} :
    S.shares E n = true ↔ ∃ ci ci', E.find? n = some ci ∧ S.env.find? n = some ci' ∧
      refines ci ci' = true ∧ E.findTable? n = S.env.findTable? n := by
  unfold Solution.shares
  constructor
  · intro h
    split at h
    · next ci ci' h1 h2 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨ci, ci', h1, h2, h.1, h.2⟩
    · exact nomatch h
  · rintro ⟨ci, ci', h1, h2, h3, h4⟩
    simp only [h1, h2, h3, h4, decide_true, Bool.and_self]

/-- **The justification is a shared cone** that holds what the type reads. -/
theorem Solution.justifies_iff {S : Solution} {E : Env} {cv : ConstantVal} :
    S.justifies E cv = true ↔ S.Justified E cv := by
  have hK : ∀ n, S.follows E n ≠ [] → n ∈ E.consts.map (·.name) := by
    intro n h
    unfold Solution.follows Env.find? at h
    split at h
    · next ci hf =>
      exact List.mem_map.mpr ⟨ci, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
    · exact absurd rfl h
  have hmem : ∀ n, n ∈ closeNames (S.follows E) E.consts.length cv.type.needs ↔
      Reachable (S.follows E) cv.type.needs n := fun n =>
    mem_closeNames hK (by simp)
  unfold Solution.justifies Solution.Justified
  cases hf : S.env.find? cv.name with
  | none => simp
  | some c =>
    simp only [Bool.and_eq_true, List.all_eq_true, Option.some.injEq, exists_eq_left']
    refine and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
    · exact ⟨Reachable (S.follows E) cv.type.needs, fun n hn => ⟨h n ((hmem n).mpr hn), fun m hm => .step hn hm⟩,
        fun n hn => .start hn⟩
    · rintro ⟨T, hT, hn⟩ n h
      exact (hT n (((hmem n).mp h).closed hn fun n h => (hT n h).2)).1

end ConLeche
