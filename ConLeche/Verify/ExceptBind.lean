module

public section

/-!
# Peeling `Except` binds

The generic lemmas the checker's do-block inversions share.
-/

namespace ConLeche

/-- Peel one `Except` bind.  Peeling rather than inlining the whole
do-block is what keeps these inversions cheap: `simp only [bind,
Except.bind]` materialises the entire nested block and `split`'s
internal `simp` then exceeds its step budget on the larger checkers. -/
theorem exceptBind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β}
    {b : β} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact absurd h (by simp [bind, Except.bind])
  | ok a => exact ⟨a, rfl, h⟩

/-- A successful `Option` `filterMapM` ran its function successfully at every element. -/
theorem option_filterMapM_all {α β : Type} {f : α → Option (Option β)} :
    ∀ {l : List α} {ys : List β}, l.filterMapM f = some ys → ∀ a ∈ l, ∃ o, f a = some o := by
  intro l
  induction l with
  | nil => intro ys h a ha; exact nomatch ha
  | cons a l ih =>
    intro ys h b hb
    rw [List.filterMapM_cons] at h
    simp only [bind, Option.bind] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some oa =>
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨oa, ha⟩
      · simp only [ha] at h
        cases oa with
        | none => exact ih h b hb
        | some c =>
          simp only at h
          cases hl : l.filterMapM f with
          | none => simp [hl] at h
          | some ys' => exact ih hl b hb

end ConLeche
