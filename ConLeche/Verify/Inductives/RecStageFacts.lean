module

import ConLeche.Verify.Shift
import ConLeche.Verify.Inductives.DirectGen
public import ConLeche.Kernel.Inductives.BlockRec

public section

namespace ConLeche
/-- **The counting guard's four facts, from the verdict at a `Prop`
result.** -/
theorem blockLargeElim_counting {q : ConLeche.BlockShape} {nested : Bool}
    (hallow : ConLeche.blockLargeElimAllowed q nested = true)
    {ψ : Name → Nat} (hz : q.resSort.eval ψ = 0) :
    q.large = true ∧ q.k = 1 ∧ nested = false ∧ q.numCtors ≤ 1 := by
  rw [ConLeche.blockLargeElimAllowed, Bool.or_eq_true] at hallow
  rcases hallow with hnz | hrest
  · exact absurd hz (ConLeche.Level.isNeverZero_sound ψ _ hnz)
  · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hrest
    obtain ⟨⟨⟨hl, hk⟩, hn⟩, hc⟩ := hrest
    refine ⟨hl, by simpa using hk, by simpa using hn, ?_⟩
    rcases (Bool.or_eq_true _ _).mp hc with hc' | hc' <;>
      · rw [beq_iff_eq] at hc'; omega
end ConLeche
