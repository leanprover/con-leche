module

public import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Inductives.UniformOcc

public section

namespace ConLeche

theorem piResult_of_stripPis_sort :
    ∀ (n : Nat) {e : Expr} {bs : List Expr} {s : Level},
      e.stripPis n = some (bs, .sort s) → e.piResult = .sort s
  | 0, e, bs, s, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2]; rfl
  | n + 1, e, bs, s, h => by
    match e with
    | .forallE ty b =>
      simp only [Expr.stripPis, Option.map_eq_some_iff] at h
      obtain ⟨⟨bs', r⟩, hr, heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨-, rfl⟩ := heq
      show b.piResult = _
      exact piResult_of_stripPis_sort n hr
    | .bvar _ | .sort _ | .const _ _ | .lit _ | .fvar _ _ | .app _ _ | .lam _ _
    | .letE _ _ _ | .proj _ _ _ => exact absurd h (by simp [Expr.stripPis])

/-- A former whose type is a syntactic telescope ending in `Sort s` has `s`'s
zero-ness datum. -/
theorem formerZ_of_stripPis {cv : ConstantVal} {n : Nat} {bs : List Expr} {s : Level}
    (h : cv.type.stripPis n = some (bs, .sort s)) :
    formerZ cv = Level.zeronessOf s := by
  simp only [formerZ, formerResSort, piResult_of_stripPis_sort n h]
/-! ### The string-support declarations' result types are no sorts -/

theorem listNilTyOk_piResult {ci : ConstantInfo} (h : listNilTyOk (some ci) = true) :
    ∀ s, ci.toConstantVal.type.piResult ≠ .sort s := by
  simp only [listNilTyOk] at h
  split at h
  · split at h
    · rename_i heq
      intro s
      rw [heq]
      simp [Expr.piResult]
    · exact nomatch h
  · exact nomatch h

theorem listConsTyOk_piResult {ci : ConstantInfo} (h : listConsTyOk (some ci) = true) :
    ∀ s, ci.toConstantVal.type.piResult ≠ .sort s := by
  simp only [listConsTyOk] at h
  split at h
  · split at h
    · rename_i heq
      intro s
      rw [heq]
      simp [Expr.piResult]
    · exact nomatch h
  · exact nomatch h
end ConLeche
