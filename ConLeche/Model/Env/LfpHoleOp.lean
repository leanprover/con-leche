module

public import ConLeche.Model.Env.BlockLfpTup
import ConLeche.SetModel.Truth
import ConLeche.SetModel.TaggedSum
import ConLeche.SetModel.DefTactic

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
  (`LfpDatum.ctorFib`);
* the operator is the family of the fibres over the index-tuple set (`famOf`,
  `LfpDatum.holeOp`);
* the injection is `blockInj w j fs = ptAt w (inj j (mkTower (fs ++ [pt])))`, the old
  `BlockData.withPhi` injection.

Its laws: **the fibre is the hole fit** (`LfpDatum.holeOp_fibre`, the old `holeOp_fibre`, now
with no hole-term frame to identify), and **it maps the tuple space** where the fields with
holes are small (`LfpDatum.holeOp_maps`, the old `holeChains_ok` + `blockPhi_maps_of`).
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

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.blockInj_apply {k n : Nat} (w j : Nat)
    {Fs : (Fin k → V) → List V} (hFs : DefList k n Fs) :
    DefFun k fun env => blockInj w j (Fs env) := by
  unfold blockInj
  exact ConLeche.SetTheory.Tower.DefFun.ptAt_apply w
    (DefFun.inj_apply j (ConLeche.SetTheory.Tower.DefFun.mkTower_apply
      (DefList.append hFs (DefList.cons DefFun.pt DefList.nil))))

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

namespace LfpDatum

variable (D : LfpDatum V)

private theorem defList_comp_tuple {m p n : Nat} {L : (Fin m → V) → List V}
    {E : (Fin p → V) → (Fin m → V)}
    (hL : DefList m n L) (hE : ∀ i : Fin m, DefFun p fun env => E env i) :
    DefList p n fun env => L (E env) :=
  ⟨fun env => hL.length (E env),
   fun i hi => DefFun.comp_tuple (hL.getD i hi) hE⟩

/-- **The index equations** of component `c`'s constructor `j` at the holes `hs` and the fields
`fs`: the result index values are the index tuple `t`'s components. -/
@[expose] def ResAt (ψ : Name → Nat) (ps hs : List V) (c j : Nat) (t : V) (fs : List V) :
    Prop :=
  (D.resIdx ψ c j ps hs fs).length = D.nIdx c ∧
    ∀ l, l < D.nIdx c → (D.resIdx ψ c j ps hs fs).getD l empty = projS l t

@[fo_def] theorem _root_.ConLeche.SetTheory.DefRel.lfpDatum_resAt_constPs {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) (ps : List V) (c j : Nat)
    {Hs : (Fin m → V) → List V} {T : (Fin m → V) → V} {Fs : (Fin m → V) → List V}
    (hHs : DefList m D.k Hs) (hT : DefFun m T) (hFs : DefList m (D.nF c j) Fs) :
    DefRel m fun env => D.ResAt ψ ps (Hs env) c j (T env) (Fs env) := by
  unfold ResAt
  refine DefRel.and ?_ (DefRel.finForall_lt fun l _ =>
    DefRel.eq_apply (DefFun.lfpDatum_resIdx_getD_constPs D ψ c j l ps hHs hFs)
      (ConLeche.SetTheory.Tower.DefFun.projS_apply l hT))
  exact (DefRel.constProp (V := V) (P := (D.resIdx ψ c j [] [] []).length = D.nIdx c)).congr
    fun env => by simp only [D.resIdx_len ψ c j ps (Hs env) (Fs env)]

@[fo_def] theorem _root_.ConLeche.SetTheory.DefRel.lfpDatum_resAt {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) (c j : Nat)
    {Ps Hs : (Fin m → V) → List V} {T : (Fin m → V) → V} {Fs : (Fin m → V) → List V}
    (hPs : DefList m D.nP Ps) (hHs : DefList m D.k Hs) (hT : DefFun m T)
    (hFs : DefList m (D.nF c j) Fs) :
    DefRel m fun env => D.ResAt ψ (Ps env) (Hs env) c j (T env) (Fs env) := by
  unfold ResAt
  refine DefRel.and ?_ (DefRel.finForall_lt fun l _ =>
    DefRel.eq_apply (DefFun.lfpDatum_resIdx_getD D ψ c j l hPs hHs hFs)
      (ConLeche.SetTheory.Tower.DefFun.projS_apply l hT))
  exact (DefRel.constProp (V := V) (P := (D.resIdx ψ c j [] [] []).length = D.nIdx c)).congr
    fun env => by simp only [D.resIdx_len ψ c j (Ps env) (Hs env) (Fs env)]

/-- **Constructor `j`'s part of component `c`'s fibre** at `(X, t)`: the tuple tower over its
fields with holes, ended by the index equations' truth value. -/
@[expose] noncomputable def ctorFib (ψ : Name → Nat) (ps : List V) (X : Nat → V) (c j : Nat)
    (t : V) : V :=
  towerSetQ (D.w ψ) (D.fields ψ c j ps (D.holes ψ ps X))
    (fun fs => towerSet (D.w ψ)
      (.cons (truthVal (D.ResAt ψ ps (D.holes ψ ps X) c j t fs)) fun _ => .nil)
      ⟨DefFun.const _, DefTeleS.nil⟩)
    (DefTeleS.lfpDatum_fields_constPs D ψ c j ps
      ⟨fun _ => holes_length ψ ps X, fun _ _ => DefFun.const _⟩)
    (DefListFun.of_defList fun p _ L _ hL =>
      ConLeche.SetTheory.Tower.DefFun.towerSet_apply
        (T := fun v => .cons (truthVal (D.ResAt ψ ps (D.holes ψ ps X) c j t (L v))) fun _ => .nil)
        (k := p) (n := 1)
        ⟨DefFun.truthVal_apply (DefRel.lfpDatum_resAt_constPs D ψ ps c j
          ⟨fun _ => holes_length ψ ps X, fun _ _ => DefFun.const _⟩ (DefFun.const t) hL),
         trivial⟩)

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.lfpDatum_ctorFib_constPs {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) (ps : List V) (c j : Nat)
    {X : (Fin m → V) → Nat → V} {T : (Fin m → V) → V}
    (hX : ∀ i, i < D.k → DefFun m fun env => X env i) (hT : DefFun m T) :
    DefFun m fun env => D.ctorFib ψ ps (X env) c j (T env) := by
  unfold ctorFib
  refine ConLeche.SetTheory.Tower.DefFun.towerSetQ_apply
    (DefTeleS.lfpDatum_fields_constPs D ψ c j ps (DefList.lfpDatum_holes_constPs D ψ ps hX)) ?_
  refine DefListFun.of_defList fun p E L hE hL => ?_
  have hHs : DefList p D.k fun v => D.holes ψ ps (X (E v)) :=
    DefList.lfpDatum_holes_constPs D ψ ps fun i hi => DefFun.comp_tuple (hX i hi) hE
  have hTp : DefFun p fun v => T (E v) := DefFun.comp_tuple hT hE
  exact ConLeche.SetTheory.Tower.DefFun.towerSet_apply
    (T := fun v => .cons (truthVal (D.ResAt ψ ps (D.holes ψ ps (X (E v))) c j (T (E v)) (L v)))
      fun _ => .nil)
    (k := p) (n := 1)
    ⟨DefFun.truthVal_apply (DefRel.lfpDatum_resAt_constPs D ψ ps c j hHs hTp hL), trivial⟩

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.lfpDatum_ctorFib {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) (c j : Nat)
    {Ps : (Fin m → V) → List V} {X : (Fin m → V) → Nat → V} {T : (Fin m → V) → V}
    (hPs : DefList m D.nP Ps) (hX : ∀ i, i < D.k → DefFun m fun env => X env i) (hT : DefFun m T) :
    DefFun m fun env => D.ctorFib ψ (Ps env) (X env) c j (T env) := by
  unfold ctorFib
  refine ConLeche.SetTheory.Tower.DefFun.towerSetQ_apply
    (DefTeleS.lfpDatum_fields D ψ c j hPs (DefList.lfpDatum_holes D ψ hPs hX)) ?_
  refine DefListFun.of_defList fun p E L hE hL => ?_
  have hPsp : DefList p D.nP fun v => Ps (E v) := defList_comp_tuple hPs hE
  have hHs : DefList p D.k fun v => D.holes ψ (Ps (E v)) (X (E v)) :=
    DefList.lfpDatum_holes D ψ hPsp fun i hi => DefFun.comp_tuple (hX i hi) hE
  have hTp : DefFun p fun v => T (E v) := DefFun.comp_tuple hT hE
  exact ConLeche.SetTheory.Tower.DefFun.towerSet_apply
    (T := fun v => .cons
      (truthVal (D.ResAt ψ (Ps (E v)) (D.holes ψ (Ps (E v)) (X (E v))) c j (T (E v)) (L v)))
      fun _ => .nil)
    (k := p) (n := 1)
    ⟨DefFun.truthVal_apply (DefRel.lfpDatum_resAt D ψ c j hPsp hHs hTp hL), trivial⟩

/-- **Component `c`'s fibre** at `(X, t)`: the tagged sum of its constructors' parts. -/
@[expose] noncomputable def holeFib (ψ : Name → Nat) (ps : List V) (X : Nat → V) (c : Nat)
    (t : V) : V :=
  sumSet (D.w ψ) (D.nctors c) (fun j => D.ctorFib ψ ps X c j t)

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.lfpDatum_holeFib_constPs {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) (ps : List V) (c : Nat)
    {X : (Fin m → V) → Nat → V} {T : (Fin m → V) → V}
    (hX : ∀ i, i < D.k → DefFun m fun env => X env i) (hT : DefFun m T) :
    DefFun m fun env => D.holeFib ψ ps (X env) c (T env) := by
  unfold holeFib
  exact DefFun.sumSet_apply (D.w ψ) (D.nctors c) fun j _ =>
    DefFun.lfpDatum_ctorFib_constPs D ψ ps c j hX hT

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.lfpDatum_holeFib {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) (c : Nat)
    {Ps : (Fin m → V) → List V} {X : (Fin m → V) → Nat → V} {T : (Fin m → V) → V}
    (hPs : DefList m D.nP Ps) (hX : ∀ i, i < D.k → DefFun m fun env => X env i) (hT : DefFun m T) :
    DefFun m fun env => D.holeFib ψ (Ps env) (X env) c (T env) := by
  unfold holeFib
  exact DefFun.sumSet_apply (D.w ψ) (D.nctors c) fun j _ =>
    DefFun.lfpDatum_ctorFib D ψ c j hPs hX hT

/-- **The hole operator**: component `c` is the family of its fibres over its index-tuple set. -/
@[expose] noncomputable def holeOp (ψ : Name → Nat) (ps : List V) (X : Nat → V) (c : Nat) : V :=
  famOf (D.holeFib ψ ps X c) (D.idx ψ ps c)
    (hasGraph_of_defFun1 (DefFun.lfpDatum_holeFib_constPs D ψ ps c
      (fun _ _ => DefFun.const _) (DefFun.proj 0)))

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.lfpDatum_holeOp_constPs {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) (ps : List V) (c : Nat)
    {X : (Fin m → V) → Nat → V} (hX : ∀ i, i < D.k → DefFun m fun env => X env i) :
    DefFun m fun env => D.holeOp ψ ps (X env) c := by
  unfold holeOp
  refine DefFun.famOf_apply_curry ?_ (DefFun.lfpDatum_idx_const D ψ ps c)
  exact DefFun.lfpDatum_holeFib_constPs D ψ ps c
    (fun i hi => DefFun.comp_tuple (hX i hi) fun j => DefFun.proj j.succ) (DefFun.proj 0)

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.lfpDatum_holeOp {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat)
    {Ps : (Fin m → V) → List V} (hPs : DefList m D.nP Ps) (c : Nat)
    {X : (Fin m → V) → Nat → V} (hX : ∀ i, i < D.k → DefFun m fun env => X env i) :
    DefFun m fun env => D.holeOp ψ (Ps env) (X env) c := by
  unfold holeOp
  refine DefFun.famOf_apply_curry ?_ (DefFun.lfpDatum_idx D ψ hPs c)
  exact DefFun.lfpDatum_holeFib D ψ c
    (defList_comp_tuple hPs fun j => DefFun.proj j.succ)
    (fun i hi => DefFun.comp_tuple (hX i hi) fun j => DefFun.proj j.succ) (DefFun.proj 0)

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
  have hQ0 : D.w ψ = 0 → ∀ (j : Nat) fs, (towerSet (D.w ψ) (.cons (truthVal
      (D.ResAt ψ ps (D.holes ψ ps X) c j t fs)) fun _ => .nil) : V) ∈ˢ (univZero : V) :=
    fun hw j fs => by rw [hw]; exact towerSet_zero_mem_univZero _
  have hpart : ∀ j a, j < D.nctors c → (a ∈ˢ D.ctorFib ψ ps X c j t ↔
      ∃ fs, D.HFits ψ ps X t c j fs ∧
        ((D.w ψ = 0 ∧ a = pt) ∨ (D.w ψ ≠ 0 ∧ a = mkTower (fs ++ [pt])))) := by
    intro j a hj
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
  constructor
  · rintro (⟨hw, rfl, j, hj, a, ha⟩ | ⟨hw, j, hj, a, ha, rfl⟩)
    · obtain ⟨fs, hf, -⟩ := (hpart j a hj).mp ha
      exact ⟨j, fs, hf, by unfold blockInj; rw [hw]; rfl⟩
    · obtain ⟨fs, hf, ⟨hw', -⟩ | ⟨-, rfl⟩⟩ := (hpart j a hj).mp ha
      · exact absurd hw' hw
      · exact ⟨j, fs, hf, by unfold blockInj; rw [ptAt_pos hw]⟩
  · rintro ⟨j, fs, hf, rfl⟩
    by_cases hw : D.w ψ = 0
    · refine Or.inl ⟨hw, by unfold blockInj; rw [hw]; rfl, j, hf.1, pt,
        (hpart j pt hf.1).mpr ⟨fs, hf, Or.inl ⟨hw, rfl⟩⟩⟩
    · refine Or.inr ⟨hw, j, hf.1, _, (hpart j _ hf.1).mpr ⟨fs, hf, Or.inr ⟨hw, rfl⟩⟩, ?_⟩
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
  · unfold holeFib; rw [hw, strictU_zero]; exact sumSet_zero_mem_univZero _ _
  · refine mem_strictU_of_univ (sumSet_mem_univ hw fun j hj => ?_)
      fun _ => strict_sumSet hw (D.nctors c) _
    exact towerSetQ_mem_univ _ (hF hw X hX c hc j hj).boundS fun fs _ =>
      towerSet_mem_univ _ (show ConLeche.SetTheory.Tower.BoundS (D.w ψ)
        (.cons (truthVal (D.ResAt ψ ps (D.holes ψ ps X) c j t fs)) fun _ => .nil) from
        ⟨truthVal_mem_univ_all _ _, fun _ _ => trivial⟩)

/-- The hole operator reads the tuple only through the member components. -/
theorem holeOp_congr {ψ : Name → Nat} {ps : List V} {X Y : Nat → V}
    (h : ∀ m, m < D.k → X m = Y m) (c : Nat) : D.holeOp ψ ps X c = D.holeOp ψ ps Y c := by
  unfold holeOp holeFib ctorFib
  have hH : D.holes ψ ps X = D.holes ψ ps Y := holes_congr h
  refine famOf_ext rfl fun t _ => ?_
  refine sumSet_congr fun j _ => ?_
  exact towerSetQ_congr (D.w ψ) (by rw [hH]; exact TeleEq.refl _) fun fs _ =>
    towerSet_congr (D.w ψ) ⟨by rw [hH], fun _ _ => trivial⟩

/-- First-order definability + `N`-cutoff extensionality of `D.holeOp ψ ps`. -/
theorem holeOp_def_at (hkN : D.k ≤ D.N) (ψ : Name → Nat) (ps : List V) :
    DefTupleOp D.N (D.holeOp ψ ps) :=
  ⟨fun _ _ h c _ => holeOp_congr (fun m hm => h m (Nat.lt_of_lt_of_le hm hkN)) c,
   fun c _ => DefFun.lfpDatum_holeOp_constPs D ψ ps c fun m _ =>
     DefFun.padTuple_apply m fun i => DefFun.proj i⟩

/-- Joint first-order definability of `D.holeOp ψ` in `(X, ps)`. -/
theorem holeOp_def (_hkN : D.k ≤ D.N) (ψ : Name → Nat) (c : Nat) (_hc : c < D.N) :
    DefFun (D.N + D.nP) fun v => D.holeOp ψ (List.ofFn (fdrop v)) (padTuple (ftake v)) c :=
  DefFun.lfpDatum_holeOp D ψ (DefList.ofFn fun j => DefFun.fdrop_proj j) c fun m _ =>
    DefFun.padTuple_apply m fun i => DefFun.ftake_proj i

end LfpDatum

end ConLeche.Model
