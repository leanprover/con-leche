module

public import ConLeche.Kernel.Basis.Names

public section

/-!
# `Nat`'s block, stored at once (task #646; moved from `Model/Cover`)

`NatFacts env`: `Nat`'s three names are stored together or not at all — the fact of an
environment beyond `EnvWF` that a run reads at its extensions; the formers' stage carries it
forward (`natFacts_formers`), and so does the fold.
-/

namespace ConLeche

/-- **What a run needs of an environment to be read at its extensions** (moved from
`Model/Inductives/RunEnv.lean`): `Nat`'s three names are stored together or not at all. -/
structure NatFacts (env : Env) : Prop where
  trio : (env.find? ConLeche.natName).isSome = true ∨
      (env.find? ConLeche.natZeroName).isSome = true ∨
      (env.find? ConLeche.natSuccName).isSome = true →
    (env.find? ConLeche.natName).isSome = true ∧
      (env.find? ConLeche.natZeroName).isSome = true ∧
      (env.find? ConLeche.natSuccName).isSome = true

/-- An unreserved name is none of `Nat`'s block's three. -/
theorem nat_names_of_unreserved {n : Name} (h : ConLeche.reservedBasisNames.contains n = false) :
    n ≠ ConLeche.natName ∧ n ≠ ConLeche.natZeroName ∧ n ≠ ConLeche.natSuccName := by
  refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; revert h; decide)

/-- New constants named none of `Nat`'s block's names. -/
theorem NatFacts.append {env env₂ : Env} {new : List ConstantInfo} (hN : NatFacts env)
    (hnew : env₂.consts = new ++ env.consts)
    (hres : ∀ c ∈ new, c.name ≠ ConLeche.natName ∧ c.name ≠ ConLeche.natZeroName ∧
      c.name ≠ ConLeche.natSuccName) : NatFacts env₂ := by
  have hf : ∀ n, (∀ c ∈ new, c.name ≠ n) → env₂.find? n = env.find? n := by
    intro n hn
    show env₂.consts.find? (·.name == n) = _
    rw [hnew, List.find?_append]
    rw [List.find?_eq_none.mpr (fun c hc => by
      intro he
      exact hn c hc (by simpa using he))]
    rfl
  have h₁ := hf ConLeche.natName fun c hc => (hres c hc).1
  have h₂ := hf ConLeche.natZeroName fun c hc => (hres c hc).2.1
  have h₃ := hf ConLeche.natSuccName fun c hc => (hres c hc).2.2
  exact ⟨by rw [h₁, h₂, h₃]; exact hN.trio⟩

end ConLeche
