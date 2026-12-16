module

public import ConLeche.Model.Env.LfpHoleOp
import ConLeche.SetModel.DefTactic

public section

/-!
# A uniform block's representation on values: the datum, its leaves, its clause
(task NOTERM, L5 Block)

`Model/Inductives/{BlockRep, BlockModel, BlockLfpHoles}.lean` without `Term`.  The old datum
`BlockData` carried the Term readings of the stored types (`ppsM`, `dsF`, `esF`, `absFF`), the
members' former leaves were the spelled block operator (`blockTyG … (holeChains ψ)`) and the
constructors' leaves the spelled tagged tuples (`sumMkAV`); `BlockModelAt` related them and
`BlockModelAt.toLfp` produced the lfp clause.  On values:

* **the datum** (`BlockData`) is the value telescopes of an lfp datum without the operator and
  the injections (the install reads them off the stored types: `teleS`, `evalTele` at
  `crestVal`); `BlockData.toLfp` completes it with the hole operator (`LfpDatum.holeOp`) and
  the tagged injections (`blockInj`) — the old `BlockData.withPhi`;
* **the leaves are sets** (`formerLeaf`, `ctorLeaf`): a member's former is the abstraction over
  the parameters and its indices of the carrier's component at the index tuple; a constructor is
  the abstraction over the parameters and its fields with holes at the carrier of its injection;
  both at the positional level values, read at `Level.assign lps vals`;
* **the clause** (`BlockData.lfpClause`): every clause of `LfpClause` at a model whose block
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

/-- **The value datum of a uniform block** (see the module docstring): an `LfpDatum` without
the operator and the injections, its width its member count. -/
structure BlockData (V : Type w) [SetTheory V] where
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
  params_def : ∀ ψ, HasTele (params ψ)
  pars_def : ∀ m ψ, HasTele (pars m ψ)
  ids_def_at : ∀ c ψ ps, HasTele (ids c ψ ps)
  ids_def : ∀ c ψ, DefListTeleS 0 nP (nIdx c) fun _ ps => ids c ψ ps
  fields_def_at : ∀ ψ c j ps, DefListTeleS 0 k (nF c j) fun _ hs => fields ψ c j ps hs
  fields_def : ∀ ψ c j, DefTeleS (nP + k) (nF c j) fun v =>
    fields ψ c j (List.ofFn (ftake v)) (List.ofFn (fdrop v))
  resIdx_len : ∀ ψ c j ps hs fs, (resIdx ψ c j ps hs fs).length = (resIdx ψ c j [] [] []).length
  resIdx_def_at : ∀ ψ c j ps l, DefFun (k + nF c j) fun v =>
    (resIdx ψ c j ps (List.ofFn (ftake v)) (List.ofFn (fdrop v))).getD l empty
  resIdx_def : ∀ ψ c j l, DefFun (nP + k + nF c j) fun v =>
    (resIdx ψ c j (List.ofFn (ftake (ftake v))) (List.ofFn (fdrop (ftake v)))
      (List.ofFn (fdrop v))).getD l empty

namespace BlockData

variable (d : BlockData V)

/-- The datum with a placeholder operator (the hole operator reads neither). -/
@[expose] noncomputable def pre : LfpDatum V where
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
  params_def := d.params_def
  pars_def := d.pars_def
  ids_def_at := d.ids_def_at
  ids_def := d.ids_def
  Φ_def_at := fun _ _ =>
    ⟨fun _ _ h c hc => h c hc, fun c _ => DefFun.padTuple_apply c fun i => DefFun.proj i⟩
  Φ_def := fun _ c _ => DefFun.padTuple_apply c fun i => DefFun.ftake_proj i
  fields_def_at := d.fields_def_at
  fields_def := d.fields_def
  resIdx_len := d.resIdx_len
  resIdx_def_at := d.resIdx_def_at
  resIdx_def := d.resIdx_def
  inj_def := fun _ _ _ => DefListFun.constV pt

/-- **The block's lfp datum**: the hole operator and the tagged injections (`BlockData.withPhi`). -/
@[expose] noncomputable def toLfp : LfpDatum V :=
  { d.pre with
    Φ := d.pre.holeOp
    inj := fun ψ _ j fs => blockInj (d.w ψ) j fs
    Φ_def_at := d.pre.holeOp_def_at (Nat.le_refl _)
    Φ_def := d.pre.holeOp_def (Nat.le_refl _)
    inj_def := fun ψ _ j => DefListFun.of_defList fun _ _ _ _ hL =>
      DefFun.blockInj_apply (d.w ψ) j hL }

@[fo_def] theorem _root_.ConLeche.SetTheory.Tower.DefTeleS.blockData_params {m : Nat}
    (d : BlockData V) (ψ : Name → Nat) :
    DefTeleS m d.nP fun _ => d.params ψ :=
  DefTeleS.const (d.params_def ψ)

@[fo_def] theorem _root_.ConLeche.SetTheory.Tower.DefTeleS.blockData_pars {m : Nat}
    (d : BlockData V) (mm : Nat) (ψ : Name → Nat) :
    DefTeleS m d.nP fun _ => d.pars mm ψ :=
  DefTeleS.const (d.pars_def mm ψ)

@[fo_def] theorem _root_.ConLeche.SetTheory.Tower.DefListTeleS.blockData_ids {m : Nat}
    (d : BlockData V) (c : Nat) (ψ : Name → Nat) :
    DefListTeleS m d.nP (d.nIdx c) fun _ ps => d.ids c ψ ps :=
  DefListTeleS.lfpDatum_ids d.toLfp c ψ

@[fo_def] theorem _root_.ConLeche.SetTheory.Tower.DefTeleS.blockData_ids_const {m : Nat}
    (d : BlockData V) (c : Nat) (ψ : Name → Nat) (ps : List V) :
    DefTeleS m (d.nIdx c) fun _ => d.ids c ψ ps :=
  DefTeleS.const (d.ids_def_at c ψ ps)

@[fo_def] theorem _root_.ConLeche.SetTheory.Tower.DefTeleS.blockData_ids {m : Nat}
    (d : BlockData V) (c : Nat) (ψ : Name → Nat) {Ps : (Fin m → V) → List V}
    (hPs : DefList m d.nP Ps) :
    DefTeleS m (d.nIdx c) fun env => d.ids c ψ (Ps env) :=
  DefTeleS.lfpDatum_ids d.toLfp c ψ hPs

theorem defFun_toLfp_carrier_all {k : Nat} (ψ : Name → Nat)
    {Ps : (Fin k → V) → List V} (hPs : DefList k d.nP Ps) (m : Nat) :
    DefFun k fun env => d.toLfp.carrier ψ (Ps env) m := by
  by_cases hm : m < d.toLfp.N
  · exact DefFun.lfpDatum_carrier d.toLfp ψ hPs hm
  · refine (DefFun.famOf_apply_curry (G := fun _ _ => empty)
      (h := fun env => hasGraph_const empty (d.toLfp.idx ψ (Ps env) m))
      (DefFun.empty (k := k + 1)) (DefFun.lfpDatum_idx d.toLfp ψ hPs m)).congr fun env => ?_
    unfold LfpDatum.carrier lfpTuple
    refine famOf_congr fun i _ => ?_
    unfold lfpTupleFibre
    split
    · case isTrue h =>
      have hemp : sep (app (Classical.choose h m) i)
          (fun x => ∀ X, IsClosedTuple (d.toLfp.w ψ) d.toLfp.N (d.toLfp.idx ψ (Ps env))
            (d.toLfp.Φ ψ (Ps env)) X → x ∈ˢ app (X m) i)
          (hasSep_lfpTuple (d.toLfp.w ψ) d.toLfp.N (d.toLfp.idx ψ (Ps env))
            (d.toLfp.Φ ψ (Ps env)) (d.toLfp.Φ_def_at ψ (Ps env)) m
            (app (Classical.choose h m) i) i) = empty := by
        apply eq_empty; intro x hx
        exact absurd (mem_sep.mp hx).2
          (forall_isClosedTuple_ge_false (d.toLfp.Φ_def_at ψ (Ps env)) h hm i x)
      rw [hemp, dropTo_of_mem (empty_mem_strictU _)]
    · rfl

/-- **A member's former leaf** at a level assignment `ψ`. -/
@[expose] noncomputable def formerLeafAt (mm : Nat) (ψ : Name → Nat) : V :=
  lamTele (d.params ψ) (fun ps => lamTele (d.ids mm ψ ps) (fun is =>
    SetTheory.app (d.toLfp.carrier ψ ps mm) (ptAt (d.u mm ψ) (mkTower is)))
    (d.ids_def_at mm ψ ps)
    (DefListFun.of_defList fun _ _ _ _ hL =>
      DefFun.app_apply (DefFun.lfpDatum_carrier_const d.toLfp ψ ps mm)
        (ConLeche.SetTheory.Tower.DefFun.ptAt_apply _
          (ConLeche.SetTheory.Tower.DefFun.mkTower_apply hL))))
    (d.params_def ψ)
    (DefListFun.of_defList fun _ _ _ _ hPs =>
      DefFun.lamTele_apply (DefTeleS.lfpDatum_ids d.toLfp mm ψ hPs)
        (DefListFun.of_defList fun _ _ _ hE hL =>
          DefFun.app_apply
            (DefFun.comp_tuple (defFun_toLfp_carrier_all d ψ hPs mm) hE)
            (ConLeche.SetTheory.Tower.DefFun.ptAt_apply _
              (ConLeche.SetTheory.Tower.DefFun.mkTower_apply hL))))

/-- **A member's former leaf** at the level values `vals`. -/
@[expose] noncomputable def formerLeaf (mm : Nat) (vals : List Nat) : V :=
  d.formerLeafAt mm (Level.assign d.lps vals)

/-- **A constructor's leaf** at a level assignment `ψ`. -/
@[expose] noncomputable def ctorLeafAt (c j : Nat) (ψ : Name → Nat) : V :=
  lamTele (d.params ψ) (fun ps =>
    lamTele (d.fields ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps)))
      (fun fs => blockInj (d.w ψ) j fs)
      (DefTeleS.lfpDatum_fields_constPs d.toLfp ψ c j ps
        (DefList.lfpDatum_holes_constPs d.toLfp ψ ps fun _ _ =>
          DefFun.lfpDatum_carrier_const d.toLfp ψ ps _))
      (DefListFun.of_defList fun _ _ _ _ hL => DefFun.blockInj_apply (d.w ψ) j hL))
    (d.params_def ψ)
    (DefListFun.of_defList fun _ _ _ _ hPs =>
      DefFun.lamTele_apply
        (DefTeleS.lfpDatum_fields d.toLfp ψ c j hPs
          (DefList.lfpDatum_holes d.toLfp ψ hPs fun _ hm =>
            DefFun.lfpDatum_carrier d.toLfp ψ hPs hm))
        (DefListFun.of_defList fun _ _ _ _ hL => DefFun.blockInj_apply (d.w ψ) j hL))

/-- **A constructor's leaf** at the level values `vals`. -/
@[expose] noncomputable def ctorLeaf (c j : Nat) (vals : List Nat) : V :=
  d.ctorLeafAt c j (Level.assign d.lps vals)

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

/-- At a level-local datum, the leaves' own assignment reads the datum as `ψ` does. -/
theorem LvLocal.at (h : d.LvLocal) (ψ : Name → Nat) :
    let ψ' := Level.assign d.lps (d.lps.map ψ)
    d.w ψ' = d.w ψ ∧ d.params ψ' = d.params ψ ∧ (∀ m, d.pars m ψ' = d.pars m ψ) ∧
      (∀ c, d.ids c ψ' = d.ids c ψ) ∧ (∀ c, d.u c ψ' = d.u c ψ) ∧
      d.fields ψ' = d.fields ψ ∧ d.resIdx ψ' = d.resIdx ψ :=
  h _ _ fun p hp => assign_map_local ψ _ p hp

private theorem lamTele_eq_of {n : Nat} {T T' : TeleS V n} {g g' : List V → V}
    {hT : HasTele T} {hT' : HasTele T'} {hg : HasListFun n g} {hg' : HasListFun n g'}
    (heqT : T = T') (heqg : ∀ as, FitsS T as → g as = g' as) :
    lamTele T g hT hg = lamTele T' g' hT' hg' := by
  subst heqT; exact lamTele_congr T heqg

private theorem lfpTuple_ge_empty {w k : Nat} {Is : Nat → V} {Φ : (Nat → V) → Nat → V}
    {hΦ : DefTupleOp k Φ} {m : Nat} (hm : ¬ m < k) :
    lfpTuple w k Is Φ hΦ m = famOf (fun _ => empty) (Is m) (hasGraph_const empty (Is m)) := by
  unfold lfpTuple
  refine famOf_congr fun i _ => ?_
  unfold lfpTupleFibre
  split
  · case isTrue h =>
    have hemp : sep (app (Classical.choose h m) i)
        (fun x => ∀ X, IsClosedTuple w k Is Φ X → x ∈ˢ app (X m) i)
        (hasSep_lfpTuple w k Is Φ hΦ m (app (Classical.choose h m) i) i) = empty := by
      apply eq_empty; intro x hx
      exact absurd (mem_sep.mp hx).2 (forall_isClosedTuple_ge_false hΦ h hm i x)
    rw [hemp, dropTo_of_mem (empty_mem_strictU w)]
  · rfl

private theorem sumSet_eq_of {w₁ w₂ n : Nat} {f₁ f₂ : Nat → V} (hw : w₁ = w₂)
    (hf : ∀ j, j < n → f₁ j = f₂ j) : sumSet w₁ n f₁ = sumSet w₂ n f₂ := by
  subst hw; exact sumSet_congr hf

private theorem towerSetQ_eq_of {w₁ w₂ n : Nat} {T₁ T₂ : TeleS V n} {Q₁ Q₂ : List V → V}
    {hT₁ : HasTele T₁} {hT₂ : HasTele T₂} {hQ₁ : HasListFun n Q₁} {hQ₂ : HasListFun n Q₂}
    (hw : w₁ = w₂) (hT : TeleEq T₁ T₂) (hQ : ∀ as, FitsS T₁ as → Q₁ as = Q₂ as) :
    towerSetQ w₁ T₁ Q₁ hT₁ hQ₁ = towerSetQ w₂ T₂ Q₂ hT₂ hQ₂ := by
  subst hw; exact towerSetQ_congr w₁ hT hQ

private theorem towerSet_eq_of {w₁ w₂ n : Nat} {T₁ T₂ : TeleS V n}
    {hT₁ : HasTele T₁} {hT₂ : HasTele T₂} (hw : w₁ = w₂) (hT : TeleEq T₁ T₂) :
    towerSet w₁ T₁ hT₁ = towerSet w₂ T₂ hT₂ := by
  subst hw; exact towerSet_congr w₁ hT

/-- The operator, the carrier and the holes at `ψ` are determined by the datum at `ψ`. -/
theorem carrier_congr {ψ ψ' : Name → Nat} (hw : d.w ψ' = d.w ψ)
    (hi : ∀ c, d.ids c ψ' = d.ids c ψ) (hu : ∀ c, d.u c ψ' = d.u c ψ)
    (hf : d.fields ψ' = d.fields ψ) (hr : d.resIdx ψ' = d.resIdx ψ) (ps : List V) :
    d.toLfp.carrier ψ' ps = d.toLfp.carrier ψ ps := by
  have hidx : ∀ c, d.toLfp.idx ψ' ps c = d.toLfp.idx ψ ps c := fun c => by
    unfold LfpDatum.idx
    have hu' : d.toLfp.u c ψ' = d.toLfp.u c ψ := hu c
    have hi' : d.toLfp.ids c ψ' ps = d.toLfp.ids c ψ ps := congrFun (hi c) ps
    rw [hu']
    exact towerSet_congr _ (by rw [hi']; exact TeleEq.refl _)
  have hholes : ∀ X, d.toLfp.holes ψ' ps X = d.toLfp.holes ψ ps X := fun X => by
    unfold LfpDatum.holes LfpDatum.holeVal
    refine List.map_congr_left fun m _ => ?_
    exact lamTele_eq_of (congrFun (hi m) ps) fun is _ => by
      rw [show d.toLfp.u m ψ' = d.toLfp.u m ψ from hu m]
  have hop : ∀ X c, d.toLfp.Φ ψ' ps X c = d.toLfp.Φ ψ ps X c := fun X c => by
    change d.pre.holeOp ψ' ps X c = d.pre.holeOp ψ ps X c
    unfold LfpDatum.holeOp LfpDatum.holeFib LfpDatum.ctorFib
    refine famOf_ext (hidx c) fun t _ => ?_
    refine sumSet_eq_of hw fun j _ => ?_
    refine towerSetQ_eq_of hw ?_ fun fs _ => towerSet_eq_of hw ?_
    · have hfeq : d.pre.fields ψ' c j ps (d.pre.holes ψ' ps X) =
          d.pre.fields ψ c j ps (d.pre.holes ψ ps X) := by
        have hh' : d.pre.holes ψ' ps X = d.pre.holes ψ ps X := hholes X
        have hf' : d.pre.fields ψ' = d.pre.fields ψ := hf
        rw [hf', hh']
      rw [hfeq]; exact TeleEq.refl _
    · have hreq : d.pre.ResAt ψ' ps (d.pre.holes ψ' ps X) c j t fs =
          d.pre.ResAt ψ ps (d.pre.holes ψ ps X) c j t fs := by
        unfold LfpDatum.ResAt
        have hh' : d.pre.holes ψ' ps X = d.pre.holes ψ ps X := hholes X
        have hr' : d.pre.resIdx ψ' = d.pre.resIdx ψ := hr
        rw [hr', hh']
      rw [hreq]; exact TeleEq.refl _
  funext m
  unfold LfpDatum.carrier
  have hw' : d.toLfp.w ψ' = d.toLfp.w ψ := hw
  rw [hw']
  by_cases hm : m < d.toLfp.N
  · exact lfpTuple_congr (fun c _ => hidx c) (fun X _ c _ => hop X c) hm
  · rw [lfpTuple_ge_empty hm, lfpTuple_ge_empty hm]
    exact famOf_ext (hidx m) fun _ _ => rfl

/-- **The former leaf at fitting parameters and indices is the carrier's component** (the
clause's `leaf`). -/
theorem formerLeaf_app (hloc : d.LvLocal) {mm : Nat} {ψ : Name → Nat} {ps is : List V}
    (hp : FitsS (d.params ψ) ps) (hi : FitsS (d.ids mm ψ ps) is) :
    appList (d.formerLeaf mm (d.lps.map ψ)) (ps ++ is)
      = SetTheory.app (d.toLfp.carrier ψ ps mm) (ptAt (d.u mm ψ) (mkTower is)) := by
  obtain ⟨hw, hpa, -, hid, hu, hf, hr⟩ := hloc.at ψ
  have heq : d.formerLeaf mm (d.lps.map ψ) = d.formerLeafAt mm ψ := by
    unfold formerLeaf formerLeafAt
    refine lamTele_eq_of hpa fun ps _ => lamTele_eq_of (congrFun (hid mm) ps) fun is _ => ?_
    rw [carrier_congr hw hid hu hf hr, hu mm]
  rw [heq]
  unfold formerLeafAt
  rw [appList_append, appList_lamTele _ hp, appList_lamTele _ hi]

/-- **The constructor leaf at fitting parameters and fields at the carrier is its injection**
(the clause's `ctor`). -/
theorem ctorLeaf_app (hloc : d.LvLocal) {c j : Nat} {ψ : Name → Nat} {ps fs : List V}
    (hp : FitsS (d.params ψ) ps)
    (hf : FitsS (d.fields ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps))) fs) :
    appList (d.ctorLeaf c j (d.lps.map ψ)) (ps ++ fs) = blockInj (d.w ψ) j fs := by
  obtain ⟨hw, hpa, -, hid, hu, hfl, hr⟩ := hloc.at ψ
  have hhole : ∀ ps X, d.toLfp.holes (Level.assign d.lps (d.lps.map ψ)) ps X = d.toLfp.holes ψ ps X := by
    intro ps X
    unfold LfpDatum.holes LfpDatum.holeVal
    refine List.map_congr_left fun m _ => ?_
    exact lamTele_eq_of (congrFun (hid m) ps) fun is _ => by
      rw [show d.toLfp.u m (Level.assign d.lps (d.lps.map ψ)) = d.toLfp.u m ψ from hu m]
  have heq : d.ctorLeaf c j (d.lps.map ψ) = d.ctorLeafAt c j ψ := by
    unfold ctorLeaf ctorLeafAt
    refine lamTele_eq_of hpa fun ps _ => lamTele_eq_of ?_ fun fs _ => by rw [hw]
    rw [carrier_congr hw hid hu hfl hr, hhole, hfl]
  rw [heq]
  unfold ctorLeafAt
  rw [appList_append, appList_lamTele _ hp]
  exact appList_lamTele _ hf

end BlockData

/-! ## The clause -/

namespace BlockData

variable {d : BlockData V}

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
    LfpClause M d.toLfp where
  kN := Nat.le_refl _
  idxOk := hidxOk
  maps := fun ψ ps hp => LfpDatum.holeOp_maps (D := d.pre) (hfieldsOk ψ ps hp)
  fitAcc := hfitAcc
  fibre := fun ψ ps _ X _ c _ t ht x => LfpDatum.holeOp_fibre (D := d.pre) X ht x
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

end BlockData

end ConLeche.Model
