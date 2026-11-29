module

public import ConLeche.Model.Env.LfpHoleOpS

public section

/-!
# A uniform block's representation on values: the datum, its leaves, its clause
(task NOTERM, L5 Block)

`Model/Inductives/{BlockRep, BlockModel, BlockLfpHoles}.lean` without `Term`.  The old datum
`BlockData` carried the Term readings of the stored types (`ppsM`, `dsF`, `esF`, `absFF`), the
members' former leaves were the spelled block operator (`blockTyG … (holeChains ψ)`) and the
constructors' leaves the spelled tagged tuples (`sumMkAV`); `BlockModelAt` related them and
`BlockModelAt.toLfp` produced the lfp clause.  On values:

* **the datum** (`BlockDataS`) is the value telescopes of an lfp datum without the operator and
  the injections (the install reads them off the stored types: `teleS`, `evalTele` at
  `crestVal`); `BlockDataS.toLfp` completes it with the hole operator (`LfpDatumS.holeOp`) and
  the tagged injections (`blockInj`) — the old `BlockData.withPhi`;
* **the leaves are sets** (`formerLeaf`, `ctorLeaf`): a member's former is the abstraction over
  the parameters and its indices of the carrier's component at the index tuple; a constructor is
  the abstraction over the parameters and its fields with holes at the carrier of its injection;
  both at the positional level values, read at `Level.assign lps vals`;
* **the clause** (`BlockDataS.lfpClause`): every clause of `LfpClauseS` at a model whose block
  names are the leaves, from what only the block's check can show — the index telescopes in
  their sorts, the fit's accessibility, the members' parameter telescopes, the constructors'
  result index fit and their fields' sizes — and the level locality of the datum (`LvLocal`:
  the datum reads only the block's level parameters, as `eval` of a stored type does,
  `eval_congr_φ`).

`fibre`, `leaf`, `ctor`, `maps`, `mkZero`, `mkInj`, `injNePt`, `injFrame` are no longer
obligations of the install: they are the library's laws of the construction.
-/

namespace ConLeche.Model
open ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
open ConLeche (Name Level)

universe w

variable {V : Type w} [SetTheory V]

/-- **The value datum of a uniform block** (see the module docstring): an `LfpDatumS` without
the operator and the injections, its width its member count. -/
structure BlockDataS (V : Type w) where
  names : List Name
  lps : List Name
  k : Nat
  w : (Name → Nat) → Nat
  nP : Nat
  params : (Name → Nat) → TeleS V nP
  pars : Nat → (Name → Nat) → TeleS V nP
  nIdx : Nat → Nat
  ids : (c : Nat) → (Name → Nat) → List V → TeleS V (nIdx c)
  u : Nat → (Name → Nat) → Nat
  nctors : Nat → Nat
  ctorName : Nat → Nat → Name
  nF : Nat → Nat → Nat
  fields : (Name → Nat) → (c j : Nat) → List V → List V → TeleS V (nF c j)
  resIdx : (Name → Nat) → Nat → Nat → List V → List V → List V → List V

namespace BlockDataS

variable (d : BlockDataS V)

/-- The datum with a placeholder operator (the hole operator reads neither). -/
@[expose] noncomputable def pre : LfpDatumS V where
  names := d.names
  lps := d.lps
  k := d.k
  N := d.k
  w := d.w
  nP := d.nP
  params := d.params
  pars := d.pars
  nIdx := d.nIdx
  ids := d.ids
  u := d.u
  Φ := fun _ _ X => X
  inj := fun _ _ _ _ => pt
  nctors := d.nctors
  ctorName := d.ctorName
  nF := d.nF
  fields := d.fields
  resIdx := d.resIdx

/-- **The block's lfp datum**: the hole operator and the tagged injections (`BlockData.withPhi`). -/
@[expose] noncomputable def toLfp : LfpDatumS V :=
  { d.pre with
    Φ := d.pre.holeOp
    inj := fun ψ _ j fs => blockInj (d.w ψ) j fs }

/-- **A member's former leaf** at the level values `vals`. -/
@[expose] noncomputable def formerLeaf (mm : Nat) (vals : List Nat) : V :=
  let ψ := Level.assign d.lps vals
  lamTele (d.params ψ) fun ps => lamTele (d.ids mm ψ ps) fun is =>
    SetTheory.app (d.toLfp.carrier ψ ps mm) (ptAt (d.u mm ψ) (mkTower is))

/-- **A constructor's leaf** at the level values `vals`. -/
@[expose] noncomputable def ctorLeaf (c j : Nat) (vals : List Nat) : V :=
  let ψ := Level.assign d.lps vals
  lamTele (d.params ψ) fun ps =>
    lamTele (d.fields ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps))) fun fs =>
      blockInj (d.w ψ) j fs

/-- **The datum reads only the block's level parameters.** -/
@[expose] def LvLocal : Prop :=
  ∀ ψ ψ' : Name → Nat, (∀ p ∈ d.lps, ψ p = ψ' p) →
    d.w ψ = d.w ψ' ∧ d.params ψ = d.params ψ' ∧ (∀ m, d.pars m ψ = d.pars m ψ') ∧
      (∀ c, d.ids c ψ = d.ids c ψ') ∧ (∀ c, d.u c ψ = d.u c ψ') ∧
      d.fields ψ = d.fields ψ' ∧ d.resIdx ψ = d.resIdx ψ'

variable {d}

omit [SetTheory V] in
theorem assign_map_local (ψ : Name → Nat) :
    ∀ (ps : List Name), ∀ p ∈ ps, Level.assign ps (ps.map ψ) p = ψ p
  | [], _, hp => nomatch hp
  | q :: ps, p, hp => by
    simp only [List.map_cons, Level.assign]
    by_cases hq : q = p
    · simp [hq]
    · simp only [hq, ↓reduceIte]
      exact assign_map_local ψ ps p
        (by rcases List.mem_cons.mp hp with h' | h'; exact absurd h'.symm hq; exact h')

omit [SetTheory V] in
/-- At a level-local datum, the leaves' own assignment reads the datum as `ψ` does. -/
theorem LvLocal.at (h : d.LvLocal) (ψ : Name → Nat) :
    let ψ' := Level.assign d.lps (d.lps.map ψ)
    d.w ψ' = d.w ψ ∧ d.params ψ' = d.params ψ ∧ (∀ m, d.pars m ψ' = d.pars m ψ) ∧
      (∀ c, d.ids c ψ' = d.ids c ψ) ∧ (∀ c, d.u c ψ' = d.u c ψ) ∧
      d.fields ψ' = d.fields ψ ∧ d.resIdx ψ' = d.resIdx ψ :=
  h _ _ fun p hp => assign_map_local ψ _ p hp

/-- The operator, the carrier and the holes at `ψ` are determined by the datum at `ψ`. -/
theorem carrier_congr {ψ ψ' : Name → Nat} (hw : d.w ψ' = d.w ψ)
    (hi : ∀ c, d.ids c ψ' = d.ids c ψ) (hu : ∀ c, d.u c ψ' = d.u c ψ)
    (hf : d.fields ψ' = d.fields ψ) (hr : d.resIdx ψ' = d.resIdx ψ) (ps : List V) :
    d.toLfp.carrier ψ' ps = d.toLfp.carrier ψ ps := by
  have hidx : d.toLfp.idx ψ' ps = d.toLfp.idx ψ ps := by
    funext c; show towerSet (d.u c ψ') (d.ids c ψ' ps) = towerSet (d.u c ψ) (d.ids c ψ ps)
    rw [hu c, hi c]
  have hholes : ∀ X, d.toLfp.holes ψ' ps X = d.toLfp.holes ψ ps X := by
    intro X
    show (List.range d.k).map (fun m => lamTele (d.ids m ψ' ps) fun is =>
        SetTheory.app (X m) (ptAt (d.u m ψ') (mkTower is))) =
      (List.range d.k).map (fun m => lamTele (d.ids m ψ ps) fun is =>
        SetTheory.app (X m) (ptAt (d.u m ψ) (mkTower is)))
    refine List.map_congr_left fun m _ => ?_
    rw [hi m, hu m]
  have hop : d.toLfp.Φ ψ' ps = d.toLfp.Φ ψ ps := by
    funext X c
    show famOf (fun t => sumSet (d.w ψ') fun j => if j < d.nctors c then
        towerSetQ (d.w ψ') (d.fields ψ' c j ps (d.toLfp.holes ψ' ps X)) (fun fs =>
          towerSet (d.w ψ') (.cons (truthVal ((d.resIdx ψ' c j ps (d.toLfp.holes ψ' ps X) fs).length
            = d.nIdx c ∧ ∀ l, l < d.nIdx c →
              (d.resIdx ψ' c j ps (d.toLfp.holes ψ' ps X) fs).getD l empty = projS l t))
            fun _ => .nil)) else empty) (d.toLfp.idx ψ' ps c) =
      famOf (fun t => sumSet (d.w ψ) fun j => if j < d.nctors c then
        towerSetQ (d.w ψ) (d.fields ψ c j ps (d.toLfp.holes ψ ps X)) (fun fs =>
          towerSet (d.w ψ) (.cons (truthVal ((d.resIdx ψ c j ps (d.toLfp.holes ψ ps X) fs).length
            = d.nIdx c ∧ ∀ l, l < d.nIdx c →
              (d.resIdx ψ c j ps (d.toLfp.holes ψ ps X) fs).getD l empty = projS l t))
            fun _ => .nil)) else empty) (d.toLfp.idx ψ ps c)
    rw [hw, hf, hr, hholes X, hidx]
  show lfpTuple (d.w ψ') d.k (d.toLfp.idx ψ' ps) (d.toLfp.Φ ψ' ps) =
    lfpTuple (d.w ψ) d.k (d.toLfp.idx ψ ps) (d.toLfp.Φ ψ ps)
  rw [hw, hidx, hop]

/-- **The former leaf at fitting parameters and indices is the carrier's component** (the
clause's `leaf`). -/
theorem formerLeaf_app (hloc : d.LvLocal) {mm : Nat} {ψ : Name → Nat} {ps is : List V}
    (hp : FitsS (d.params ψ) ps) (hi : FitsS (d.ids mm ψ ps) is) :
    appList (d.formerLeaf mm (d.lps.map ψ)) (ps ++ is)
      = SetTheory.app (d.toLfp.carrier ψ ps mm) (ptAt (d.u mm ψ) (mkTower is)) := by
  obtain ⟨hw, hpa, -, hid, hu, hf, hr⟩ := hloc.at ψ
  unfold formerLeaf
  simp only
  rw [hpa, appList_append, appList_lamTele _ hp]
  rw [hid mm, appList_lamTele _ hi, carrier_congr hw hid hu hf hr, hu mm]

/-- **The constructor leaf at fitting parameters and fields at the carrier is its injection**
(the clause's `ctor`). -/
theorem ctorLeaf_app (hloc : d.LvLocal) {c j : Nat} {ψ : Name → Nat} {ps fs : List V}
    (hp : FitsS (d.params ψ) ps)
    (hf : FitsS (d.fields ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps))) fs) :
    appList (d.ctorLeaf c j (d.lps.map ψ)) (ps ++ fs) = blockInj (d.w ψ) j fs := by
  obtain ⟨hw, hpa, -, hid, hu, hfl, hr⟩ := hloc.at ψ
  unfold ctorLeaf
  simp only
  have hhole : ∀ X, d.toLfp.holes (Level.assign d.lps (d.lps.map ψ)) ps X = d.toLfp.holes ψ ps X := by
    intro X
    show (List.range d.k).map (fun m => lamTele (d.ids m _ ps) fun is =>
        SetTheory.app (X m) (ptAt (d.u m _) (mkTower is))) =
      (List.range d.k).map (fun m => lamTele (d.ids m ψ ps) fun is =>
        SetTheory.app (X m) (ptAt (d.u m ψ) (mkTower is)))
    refine List.map_congr_left fun m _ => ?_
    rw [hid m, hu m]
  rw [hpa, appList_append, appList_lamTele _ hp, carrier_congr hw hid hu hfl hr, hhole, hfl,
    appList_lamTele _ hf, hw]

end BlockDataS

/-! ## The clause -/

namespace BlockDataS

variable {d : BlockDataS V}

/-- **A uniform block's lfp clause** at a model whose block names are the leaves (see the module
docstring). -/
theorem lfpClause {M : Name → List Nat → V} (hloc : d.LvLocal)
    (hformer : ∀ mm, mm < d.k → M (d.toLfp.member mm) = d.formerLeaf mm)
    (hctor : ∀ c, c < d.k → ∀ j, j < d.nctors c → ∀ vals : List Nat, vals.length = d.lps.length →
      M (d.ctorName c j) vals = d.ctorLeaf c j vals)
    (hidxOk : ∀ (ψ : Name → Nat) (ps : List V), FitsS (d.params ψ) ps →
      ∀ c, c < d.k → TeleIn (d.u c ψ) (d.ids c ψ ps))
    (hfitAcc : ∀ (ψ : Name → Nat) (ps : List V), FitsS (d.params ψ) ps →
      ∃ A, (d.w ψ ≠ 0 → A ∈ˢ (tg (d.w ψ) : V)) ∧ d.toLfp.FitAcc ψ ps A)
    (hparsFit : ∀ mm, mm < d.k → ∀ (ψ : Name → Nat) (ps : List V),
      FitsS (d.pars mm ψ) ps ↔ FitsS (d.params ψ) ps)
    (hresIdxFit : ∀ (ψ : Name → Nat) (ps : List V), FitsS (d.params ψ) ps →
      ∀ c, c < d.k → ∀ j, j < d.nctors c → ∀ fs : List V,
        FitsS (d.fields ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps))) fs →
        FitsS (d.ids c ψ ps) (d.resIdx ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps)) fs))
    (hfieldsOk : ∀ (ψ : Name → Nat) (ps : List V), FitsS (d.params ψ) ps → d.w ψ ≠ 0 →
      ∀ X, InTupleSpace (d.w ψ) d.k (d.toLfp.idx ψ ps) X → ∀ c, c < d.k → ∀ j, j < d.nctors c →
        TeleIn (d.w ψ) (d.fields ψ c j ps (d.toLfp.holes ψ ps X))) :
    LfpClauseS M d.toLfp where
  kN := Nat.le_refl _
  idxOk := hidxOk
  maps := fun ψ ps hp => LfpDatumS.holeOp_maps (D := d.pre) (hfieldsOk ψ ps hp)
  fitAcc := hfitAcc
  fibre := fun ψ ps _ X _ c _ t ht x => LfpDatumS.holeOp_fibre (D := d.pre) X ht x
  leaf := fun mm hmm ψ ps is hp hi => by
    rw [hformer mm hmm]; exact formerLeaf_app hloc hp hi
  mkZero := fun ψ hw c j fs => by
    show blockInj (d.w ψ) j fs = pt; rw [show d.w ψ = 0 from hw]; rfl
  mkInj := fun ψ hw c _ j fs j' fs' _ _ hl hl' h => by
    change blockInj (d.w ψ) j fs = blockInj (d.w ψ) j' fs' at h
    have hw : d.w ψ ≠ 0 := hw
    unfold blockInj at h
    rw [ptAt_pos hw, ptAt_pos hw] at h
    obtain ⟨rfl, h2⟩ := inj_inj h
    exact ⟨rfl, List.append_cancel_right (mkTower_inj (by simp [hl, hl']) h2)⟩
  ctor := fun c hc j ψ ps fs t hp _ hf => by
    show appList (M (d.ctorName c j) (d.lps.map ψ)) (ps ++ fs) = blockInj (d.w ψ) j fs
    rw [hctor c hc j hf.1 _ (List.length_map _)]; exact ctorLeaf_app hloc hp hf.2.1
  parsFit := hparsFit
  resIdxFit := hresIdxFit
  injNePt := fun ψ hw c j fs => blockInj_ne_pt hw j fs
  injFrame := fun ψ ψ' hw hw' c j fs => blockInj_frame hw hw' j fs
  fieldsOk := hfieldsOk

end BlockDataS

end ConLeche.Model
