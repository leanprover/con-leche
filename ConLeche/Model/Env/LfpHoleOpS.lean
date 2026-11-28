module

public import ConLeche.Model.Env.BlockLfpTupS
public import ConLeche.SetModel.Truth
public import ConLeche.SetModel.TaggedSum

public section

/-!
# The hole operator of a value datum (task NOTERM, L5 Block)

`Model/Env/LfpHoleOp.lean` without the spelling.  The old module spelled a block's operator as
a `Term` (`BlockTower`'s `blockPhiG` at the hole chains `holeChs`, with the hole terms
`holeTmAV`) and proved that its reading is what the clause says.  On the value datum the
operator IS a set construction of the library:

* component `c`'s fibre at the index tuple `t` is the tagged sum over its constructors
  (`sumSet`) of the tuple towers over their fields with holes (`towerSetQ` at the datum's
  `fields … (holes X)`), each ended by the one-field tower of the index equations' truth value
  (`LfpDatumS.ctorFib`);
* the operator is the family of the fibres over the index-tuple set (`famOf`,
  `LfpDatumS.holeOp`);
* the injection is `blockInj w j fs = ptAt w (inj j (mkTower (fs ++ [pt])))`, the old
  `BlockData.withPhi` injection.

Its laws: **the fibre is the hole fit** (`LfpDatumS.holeOp_fibre`, the old `holeOp_fibre`, now
with no hole-term frame to identify), and **it maps the tuple space** where the fields with
holes are small (`LfpDatumS.holeOp_maps`, the old `holeChains_ok` + `blockPhi_maps_of`).
-/

namespace ConLeche.Model
open ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
open ConLeche (Name)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Two tower facts -/

/-- The tupler with a tuple as terminal value is the tuple of the concatenation. -/
theorem mkTowerQ_mkTower : ∀ (as bs : List V), mkTowerQ as (mkTower bs) = mkTower (as ++ bs)
  | [], _ => rfl
  | a :: as, bs => by
    rw [mkTowerQ_cons, mkTowerQ_mkTower as bs]; rfl

/-- **The one-field tower of a truth value**: its member is the tupled point at the level,
exactly where the proposition holds. -/
theorem mem_towerSet_truth {w : Nat} {p : Prop} {x : V} :
    x ∈ˢ towerSet w (.cons (truthVal p) fun _ => .nil) ↔ p ∧ x = ptAt w (mkTower [pt]) := by
  constructor
  · intro hx
    by_cases hw : w = 0
    · subst hw
      obtain ⟨rfl, as, has⟩ := towerSet_zero_elim _ hx
      cases as with
      | nil => exact has.elim
      | cons a as => exact ⟨(mem_truthVal.mp has.1).1, rfl⟩
    · obtain ⟨hf, hx⟩ := towerSet_elim hw _ hx
      obtain ⟨hp, hpt⟩ := mem_truthVal.mp hf.1
      refine ⟨hp, ?_⟩
      rw [ptAt_pos hw, hx]
      show mkTower [projS 0 x] = mkTower [pt]
      rw [show projS 0 x = sfst x from rfl, ← hpt]
  · rintro ⟨hp, rfl⟩
    exact ptAt_mkTower_mem (T := .cons (truthVal p) fun _ => .nil)
      ⟨pt_mem_truthVal_iff.mpr hp, trivial⟩

/-! ## The injection -/

/-- **A uniform block's injection**: the tagged tuple of the fields and the index equations'
proof, the point at a `Prop`-valued block. -/
@[expose] noncomputable def blockInj (w j : Nat) (fs : List V) : V :=
  ptAt w (inj j (mkTower (fs ++ [pt])))

theorem blockInj_zero (j : Nat) (fs : List V) : blockInj 0 j fs = (pt : V) := rfl

theorem blockInj_ne_pt {w : Nat} (hw : w ≠ 0) (j : Nat) (fs : List V) :
    blockInj w j fs ≠ (pt : V) := by
  unfold blockInj; rw [ptAt_pos hw]; exact inj_ne_pt _ _

theorem blockInj_frame {w w' : Nat} (hw : w ≠ 0) (hw' : w' ≠ 0) (j : Nat) (fs : List V) :
    blockInj w j fs = (blockInj w' j fs : V) := by
  unfold blockInj; rw [ptAt_pos hw, ptAt_pos hw']

/-- Above `Prop` the injection is injective (at field lists of one length). -/
theorem blockInj_inj {w : Nat} (hw : w ≠ 0) {j j' : Nat} {fs fs' : List V}
    (hl : fs.length = fs'.length) (h : blockInj w j fs = (blockInj w j' fs' : V)) :
    j = j' ∧ fs = fs' := by
  unfold blockInj at h
  rw [ptAt_pos hw, ptAt_pos hw] at h
  obtain ⟨rfl, h2⟩ := inj_inj h
  refine ⟨rfl, ?_⟩
  have := mkTower_inj (by simp [hl]) h2
  exact List.append_cancel_right this

/-! ## The operator -/

namespace LfpDatumS

variable (D : LfpDatumS V)

/-- **The index equations** of component `c`'s constructor `j` at the holes `hs` and the fields
`fs`: the result index values are the index tuple `t`'s components. -/
@[expose] def ResAt (ψ : Name → Nat) (ps hs : List V) (c j : Nat) (t : V) (fs : List V) :
    Prop :=
  (D.resIdx ψ c j ps hs fs).length = D.nIdx c ∧
    ∀ l, l < D.nIdx c → (D.resIdx ψ c j ps hs fs).getD l empty = projS l t

/-- **Constructor `j`'s part of component `c`'s fibre** at `(X, t)`: the tuple tower over its
fields with holes, ended by the index equations' truth value. -/
@[expose] noncomputable def ctorFib (ψ : Name → Nat) (ps : List V) (X : Nat → V) (c j : Nat)
    (t : V) : V :=
  towerSetQ (D.w ψ) (D.fields ψ c j ps (D.holes ψ ps X)) fun fs =>
    towerSet (D.w ψ) (.cons (truthVal (D.ResAt ψ ps (D.holes ψ ps X) c j t fs)) fun _ => .nil)

/-- **Component `c`'s fibre** at `(X, t)`: the tagged sum of its constructors' parts. -/
@[expose] noncomputable def holeFib (ψ : Name → Nat) (ps : List V) (X : Nat → V) (c : Nat)
    (t : V) : V :=
  sumSet (D.w ψ) fun j => if j < D.nctors c then D.ctorFib ψ ps X c j t else empty

/-- **The hole operator**: component `c` is the family of its fibres over its index-tuple set. -/
@[expose] noncomputable def holeOp (ψ : Name → Nat) (ps : List V) (X : Nat → V) (c : Nat) : V :=
  famOf (D.holeFib ψ ps X c) (D.idx ψ ps c)

variable {D}

/-- **The hole operator's fibre is the hole fit**, at any tuple. -/
theorem holeOp_fibre {ψ : Name → Nat} {ps : List V} (X : Nat → V) {c : Nat} {t : V}
    (ht : t ∈ˢ D.idx ψ ps c) (x : V) :
    x ∈ˢ SetTheory.app (D.holeOp ψ ps X c) t ↔
      ∃ j fs, D.HFits ψ ps X t c j fs ∧ x = blockInj (D.w ψ) j fs := by
  unfold holeOp
  rw [app_famOf ht]
  unfold holeFib
  rw [mem_sumSet_iff]
  -- a constructor's part
  have hQ0 : D.w ψ = 0 → ∀ (j : Nat) fs, (towerSet (D.w ψ) (.cons (truthVal
      (D.ResAt ψ ps (D.holes ψ ps X) c j t fs)) fun _ => .nil) : V) ∈ˢ (univZero : V) :=
    fun hw j fs => by rw [hw]; exact towerSet_zero_mem_univZero _
  have hpart : ∀ j a, a ∈ˢ (if j < D.nctors c then D.ctorFib ψ ps X c j t else empty) ↔
      ∃ fs, D.HFits ψ ps X t c j fs ∧
        ((D.w ψ = 0 ∧ a = pt) ∨ (D.w ψ ≠ 0 ∧ a = mkTower (fs ++ [pt]))) := by
    intro j a
    by_cases hj : j < D.nctors c
    · rw [ite_eq_left hj]
      unfold ctorFib
      rw [mem_towerSetQ_iff fun hw fs _ => hQ0 hw j fs]
      constructor
      · rintro (⟨hw, rfl, fs, q, hfs, hq⟩ | ⟨hw, fs, q, hfs, hq, rfl⟩)
        · exact ⟨fs, ⟨hj, hfs, (mem_towerSet_truth.mp hq).1⟩, Or.inl ⟨hw, rfl⟩⟩
        · obtain ⟨hr, rfl⟩ := mem_towerSet_truth.mp hq
          refine ⟨fs, ⟨hj, hfs, hr⟩, Or.inr ⟨hw, ?_⟩⟩
          rw [ptAt_pos hw, mkTowerQ_mkTower]
      · rintro ⟨fs, ⟨-, hfs, hr⟩, ⟨hw, rfl⟩ | ⟨hw, rfl⟩⟩
        · exact Or.inl ⟨hw, rfl, fs, _, hfs, mem_towerSet_truth.mpr ⟨hr, rfl⟩⟩
        · refine Or.inr ⟨hw, fs, _, hfs, mem_towerSet_truth.mpr ⟨hr, rfl⟩, ?_⟩
          rw [ptAt_pos hw, mkTowerQ_mkTower]
    · rw [ite_eq_right hj]
      exact ⟨fun h => absurd h (not_mem_empty _), fun ⟨_, hf, _⟩ => absurd hf.1 hj⟩
  constructor
  · rintro (⟨hw, rfl, j, a, ha⟩ | ⟨hw, j, a, ha, rfl⟩)
    · obtain ⟨fs, hf, -⟩ := (hpart j a).mp ha
      exact ⟨j, fs, hf, by unfold blockInj; rw [hw]; rfl⟩
    · obtain ⟨fs, hf, ⟨hw', -⟩ | ⟨-, rfl⟩⟩ := (hpart j a).mp ha
      · exact absurd hw' hw
      · exact ⟨j, fs, hf, by unfold blockInj; rw [ptAt_pos hw]⟩
  · rintro ⟨j, fs, hf, rfl⟩
    by_cases hw : D.w ψ = 0
    · refine Or.inl ⟨hw, by unfold blockInj; rw [hw]; rfl, j, pt, (hpart j pt).mpr
        ⟨fs, hf, Or.inl ⟨hw, rfl⟩⟩⟩
    · refine Or.inr ⟨hw, j, _, (hpart j _).mpr ⟨fs, hf, Or.inr ⟨hw, rfl⟩⟩, ?_⟩
      unfold blockInj; rw [ptAt_pos hw]

/-- **The hole operator maps the tuple space into itself**, where (at a `Type`-valued block)
the constructors' fields with holes lie in the block's universe at every tuple of the space —
the clause's `fieldsOk`. -/
theorem holeOp_maps {ψ : Name → Nat} {ps : List V}
    (hF : D.w ψ ≠ 0 → ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X → ∀ c, c < D.N →
      ∀ j, j < D.nctors c → TeleIn (D.w ψ) (D.fields ψ c j ps (D.holes ψ ps X))) :
    MapsTuple (D.w ψ) D.N (D.idx ψ ps) (D.holeOp ψ ps) := by
  intro X hX c hc
  refine famOf_mem_famSpace fun t _ => ?_
  by_cases hw : D.w ψ = 0
  · unfold holeFib; rw [hw, strictU_zero]; exact sumSet_zero_mem_univZero _
  · refine mem_strictU_of_univ (sumSet_mem_univ hw fun j => ?_) fun _ => strict_sumSet hw _
    by_cases hj : j < D.nctors c
    · rw [ite_eq_left hj]
      exact towerSetQ_mem_univ _ (hF hw X hX c hc j hj).boundS fun _ _ =>
        towerSet_mem_univ _ ⟨truthVal_mem_univ_all _ _, fun _ _ => trivial⟩
    · rw [ite_eq_right hj]; exact empty_mem_univ _

/-- The hole operator reads the tuple only through the member components. -/
theorem holeOp_congr {ψ : Name → Nat} {ps : List V} {X Y : Nat → V}
    (h : ∀ m, m < D.k → X m = Y m) (c : Nat) : D.holeOp ψ ps X c = D.holeOp ψ ps Y c := by
  unfold holeOp holeFib ctorFib
  rw [holes_congr h]

end LfpDatumS

end ConLeche.Model
