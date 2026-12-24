module

public import ConLeche.Model.Inductives.Storage
import ConLeche.SetModel.IdxTuple

public section

/-!
# The block's carriers satisfy the lfp clause

`Positive D` collects the five facts about the block's datum `D = I.datum M`
(`Model/Inductives/Storage.lean`) that the checks of a block establish: the index and field
telescopes lie in the block's sort, the members share the block's parameters, the hole fit is
accessible, and the constructors' result indices fit.  `IndSig.Realizes M N` says that a model
`N` interprets the formers and constructors as the block's carriers built from `M`.  Together
they give the block's `LfpClause` in `N` (`IndSig.clause`): the record the environment model
stores for the block (`Model/Env/Lfp.lean`).  `blockInstall` proves `Positive` from the
block's run.
-/

namespace ConLeche.Model

variable {lim : Nat}
open SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V]

/-- **The block's datum is well-formed**: the facts of the lfp clause (`LfpClause`) that the
datum's construction alone does not give, each at fitting parameters. -/
structure Positive (D : LfpDatum V) : Prop where
  /-- Every member's index telescope lies in its index sort. -/
  indices : ∀ ψ ps, FitsS (D.params ψ) ps → ∀ c, c < D.N → TeleIn (D.u c ψ) (D.ids c ψ ps)
  /-- Each member's parameter telescope fits exactly where the block's does. -/
  parameters : ∀ c, c < D.k → ∀ ψ ps, FitsS (D.pars c ψ) ps ↔ FitsS (D.params ψ) ps
  /-- The hole fit is accessible, with a bound in the block's universe at a block outside
  `Prop` (the closure witness of `SetModel/Access.lean`). -/
  support : ∀ ψ ps, FitsS (D.params ψ) ps →
    ∃ A, (D.w ψ ≠ 0 → A ∈ˢ (tg (D.w ψ) : V)) ∧ D.FitAcc ψ ps A
  /-- At a block outside `Prop`, every constructor's field telescope lies in the block's
  universe, at every tuple of holes in the tuple space. -/
  fields : ∀ ψ ps, FitsS (D.params ψ) ps → D.w ψ ≠ 0 →
    ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X → ∀ c, c < D.N → ∀ j, j < D.nctors c →
      TeleIn (D.w ψ) (D.fields ψ c j ps (D.holes ψ ps X))
  /-- The constructors' result indices fit the index telescope, at the carrier. -/
  target : ∀ ψ ps, FitsS (D.params ψ) ps → ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ fs,
    FitsS (D.fields ψ c j ps (D.holes ψ ps (D.carrier ψ ps))) fs →
    FitsS (D.ids c ψ ps) (D.resIdx ψ c j ps (D.holes ψ ps (D.carrier ψ ps)) fs)

namespace IndSig lim

variable {env env₂ : Env} {block : List ConstantInfo} {raw : BlockShape}
  (I : IndSig lim env block raw env₂) (M N : Name → List Nat → V)

/-- **`N` interprets the block as built from `M`**: at every level list of the right length,
each member's former is `I.former M` and each constructor is `I.constructor M`. -/
structure Realizes : Prop where
  former : ∀ c, c < I.p.k → ∀ ls, ls.length = I.p.lps.length →
    N ((I.datum M).member c) ls = I.former M ls c
  constructor : ∀ c, c < I.p.k → ∀ j, j < (I.member c).ctors.length →
    ∀ ls, ls.length = I.p.lps.length →
      N (I.entry c j).1.name ls = I.constructor M ls c j

/-- **The lfp clause**: a well-formed datum, realized by `N`, is a lawful block of `N`. -/
theorem clause (h : Positive (I.datum M)) (r : I.Realizes M N) :
    LfpClause N (I.datum M) where
  kN := Nat.le_refl _
  idxOk := h.indices
  maps ψ ps hp := LfpDatum.holeOp_maps (D := I.datum M) (h.fields ψ ps hp)
  fitAcc := h.support
  fibre ψ ps _ X _ c _ t ht x := LfpDatum.holeOp_fibre (D := I.datum M) X ht x
  leaf c hc ψ ps xs hp hx := by
    change appList (N ((I.datum M).member c) (I.p.lps.map ψ)) (ps ++ xs) = _
    rw [r.former c hc _ (List.length_map _)]
    exact I.former_app M _ hp hx
  ctor c hc j ψ ps fs t hp _ hf := by
    change appList (N (I.entry c j).1.name (I.p.lps.map ψ)) (ps ++ fs) = _
    rw [r.constructor c hc j hf.1 _ (List.length_map _)]
    exact I.constructor_app M _ hp hf.2.1
  mkZero ψ hw c j fs := by
    change blockInj ((I.datum M).w ψ) j fs = pt
    rw [hw, blockInj_zero]
  mkInj ψ hw c _ j fs j' fs' _ _ hl hl' eq := by
    change blockInj ((I.datum M).w ψ) j fs = blockInj ((I.datum M).w ψ) j' fs' at eq
    unfold blockInj at eq
    rw [ptAt_pos hw, ptAt_pos hw] at eq
    obtain ⟨rfl, e⟩ := inj_inj eq
    exact ⟨rfl, List.append_cancel_right (mkTower_inj (by simp [hl, hl']) e)⟩
  parsFit := h.parameters
  resIdxFit := h.target
  injNePt _ hw _ := blockInj_ne_pt hw
  injFrame _ _ hw hw' _ := blockInj_frame hw hw'
  fieldsOk := h.fields

end IndSig lim

namespace LfpClause

variable {M : Name → List Nat → V} {D : LfpDatum V}

/-- A constructor applied to fitting parameters and fields lies in the carrier at its result
indices. -/
theorem introduce (h : LfpClause M D) {ψ : Name → Nat} {ps fs : List V} {c j : Nat}
    (hp : FitsS (D.params ψ) ps) (hc : c < D.N) (hj : j < D.nctors c)
    (hf : FitsS (D.fields ψ c j ps (D.holes ψ ps (D.carrier ψ ps))) fs) :
    let args := D.resIdx ψ c j ps (D.holes ψ ps (D.carrier ψ ps)) fs
    D.inj ψ c j fs ∈ˢ SetTheory.app (D.carrier ψ ps c) (ptAt (D.u c ψ) (mkTower args)) := by
  have hi := h.resIdxFit ψ ps hp c hc j hj fs hf
  refine h.inj_mem hp hc (ptAt_mkTower_mem hi) ⟨hj, hf, hi.length_eq, fun i hi' => ?_⟩
  rw [projS_ptAt_mkTower (h.idxOk ψ ps hp c hc) hi hi']
  have lt := hi.length_eq.symm ▸ hi'
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]

end LfpClause
end ConLeche.Model
