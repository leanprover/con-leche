module

public import ConLeche.Model.Env.Lfp
import ConLeche.SetModel.HoleClose

public section

/-!
# The container case of the carrier's growth (task NOTERM, L5 Block)

`Model/Env/BlockLfpMono.lean` on the value clause (`LfpClause`): a stored container's reached
group-mates, read at two parameter lists, grow as soon as the hole fit at the larger carrier on
the group does (`LfpClause.carrier_le_on_group'`, through `lfpTuple_le_on`).  The proof is the
old one with the parameter frame a list of values.
-/

namespace ConLeche.Model
open ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Name)

universe w

variable {V : Type w} [SetTheory V]

namespace LfpClause

variable {M : Name → List Nat → V} {D : LfpDatum V}

open Classical in
/-- **The carrier below on a group, with the index sets agreeing on `G` only** (see
`LfpClause.carrier_le_on_group'`). -/
theorem carrier_le_on_group' (h : LfpClause M D) {ψ : Name → Nat} {ps ps' : List V}
    (hs : FitsS (D.params ψ) ps) (hs' : FitsS (D.params ψ) ps')
    (G : Nat → Prop) (hidx : ∀ g, g < D.N → G g → D.idx ψ ps g = D.idx ψ ps' g)
    (hwalk : ∀ g, g < D.N → G g → ∀ t, t ∈ˢ D.idx ψ ps g → ∀ j fs,
      D.HFits ψ ps (fun x => if G x then D.carrier ψ ps' x else D.carrier ψ ps x) t g j fs →
      D.HFits ψ ps' (D.carrier ψ ps') t g j fs) :
    ∀ g, g < D.N → G g → FamLe (D.idx ψ ps g) (D.carrier ψ ps g) (D.carrier ψ ps' g) := by
  have hmono := h.mono hs
  have hcl := h.closed hs
  let B : Nat → V := fun x => if G x then D.carrier ψ ps' x else D.carrier ψ ps x
  have hB : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) B := by
    intro m hm
    by_cases hGm : G m
    · simp only [B, ite_eq_left hGm, hidx m hm hGm]; exact lfpTuple_mem _ _ _ _ m hm
    · simp only [B, ite_eq_right hGm]; exact lfpTuple_mem _ _ _ _ m hm
  have hle := lfpTuple_le_on (hΦ := D.Φ_def_at ψ ps) hcl hmono (h.maps ψ ps hs) G hB
    fun g hg hG t ht x hx => ?_
  · intro g hg hG
    have := hle g hg hG
    simp only [B, ite_eq_left hG] at this
    exact this
  · change x ∈ˢ app (D.Φ ψ ps (fun x => if G x then B x else D.carrier ψ ps x) g) t at hx
    have hZeq : (fun x => if G x then B x else D.carrier ψ ps x)
        = fun x => if G x then D.carrier ψ ps' x else D.carrier ψ ps x := by
      funext x; by_cases hx : G x <;> simp [B, hx]
    rw [hZeq] at hx
    have hZ : InTupleSpace (D.w ψ) D.N (D.idx ψ ps)
        (fun x => if G x then D.carrier ψ ps' x else D.carrier ψ ps x) := hB
    obtain ⟨j, fs, hf, rfl⟩ := (h.fibre ψ ps hs _ hZ g hg t ht x).mp hx
    have hf' := hwalk g hg hG t ht j fs hf
    simp only [B, ite_eq_left hG]
    rw [← h.carrier_eq hs' hg]
    exact (h.fibre ψ ps' hs' _ (lfpTuple_mem _ _ _ _) g hg t (by rw [← hidx g hg hG]; exact ht)
      _).mpr ⟨j, fs, hf', rfl⟩

end LfpClause

end ConLeche.Model
