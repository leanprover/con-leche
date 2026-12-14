module

public import ConLeche.Model.Env.Lfp
import ConLeche.SetModel.IdxTuple
import ConLeche.SetModel.PiTeleSort

public section

/-!
# The holes' values (task NOTERM, L5 Block)

`Model/Env/BlockLfpTup.lean` on the value datum (`LfpDatum`, `Model/Env/Lfp.lean`).  The
holes are a list of values (`LfpDatum.holes`), so the old hole-frame arithmetic
(`frame_hole`, `frame_param`) becomes list indexing (`holes_getD`, `holes_length`), and a hole
value inhabits its member's hole type — the function space over the member's indices into the
block's universe (`LfpDatum.holeVal_mem`).
-/

namespace ConLeche.Model
open ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS towerSet mkTower ptAt ptAt_mkTower_mem)
open ConLeche (Name)

universe w

variable {V : Type w} [SetTheory V]

namespace LfpDatum

variable {D : LfpDatum V}

/-- The holes are one per member. -/
@[simp] theorem holes_length (ψ : Name → Nat) (ps : List V) (X : Nat → V) :
    (D.holes ψ ps X).length = D.k := by
  simp [holes]

/-- **Member `t`'s hole** is its hole value. -/
theorem holes_getD {ψ : Name → Nat} {ps : List V} {X : Nat → V} {t : Nat} (ht : t < D.k)
    (d : V) : (D.holes ψ ps X).getD t d = D.holeVal ψ ps X t := by
  simp [holes, List.getD_eq_getElem?_getD, ht]

/-- **The hole type** of member `t` at the parameters: the function space over its indices into
the block's universe. -/
@[expose] noncomputable def holeTy (ψ : Name → Nat) (ps : List V) (t : Nat) : V :=
  piTele (D.ids t ψ ps) fun _ => (univ (D.w ψ) : V)

theorem idx_eq_of_holeTy {ψ : Name → Nat} {ps qs : List V} {c : Nat}
    (h : D.holeTy ψ ps c = D.holeTy ψ qs c) : D.idx ψ ps c = D.idx ψ qs c := by
  unfold holeTy at h
  unfold LfpDatum.idx
  refine SetTheory.ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨is, his, rfl⟩ := ConLeche.SetModel.mem_towerSet_elim' ht
    exact ptAt_mkTower_mem ((piTele_univ_fitsS_iff h is).1.mp his)
  · obtain ⟨is, his, rfl⟩ := ConLeche.SetModel.mem_towerSet_elim' ht
    exact ptAt_mkTower_mem ((piTele_univ_fitsS_iff h is).1.mpr his)

/-- **A hole value inhabits its member's hole type** at a tuple of families of types. -/
theorem holeVal_mem (hkN : D.k ≤ D.N) {ψ : Name → Nat} {ps : List V} {X : Nat → V}
    (hX : InTupleSpaceU (D.w ψ) D.N (D.idx ψ ps) X) {t : Nat} (ht : t < D.k) :
    D.holeVal ψ ps X t ∈ˢ D.holeTy ψ ps t :=
  lamTele_mem _ (fun _ his => famSpaceIn_app (hX t (by omega)) (ptAt_mkTower_mem (w := D.u t ψ) his))
    fun _ _ => IsTy_univ _

/-- **Every hole inhabits its hole type** (the premise of `LfpCtorReads`). -/
theorem holes_mem (hkN : D.k ≤ D.N) {ψ : Name → Nat} {ps : List V} {X : Nat → V}
    (hX : InTupleSpaceU (D.w ψ) D.N (D.idx ψ ps) X) :
    ∀ m, m < D.k → (D.holes ψ ps X).getD m empty ∈ˢ D.holeTy ψ ps m := fun m hm => by
  rw [holes_getD hm]; exact holeVal_mem hkN hX hm

/-- The holes depend on the tuple only through its member components. -/
theorem holes_congr {ψ : Name → Nat} {ps : List V} {X Y : Nat → V}
    (h : ∀ m, m < D.k → X m = Y m) : D.holes ψ ps X = D.holes ψ ps Y := by
  unfold holes holeVal
  refine List.map_congr_left fun m hm => ?_
  rw [h m (List.mem_range.mp hm)]

end LfpDatum

end ConLeche.Model
