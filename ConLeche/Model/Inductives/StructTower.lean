module

public import ConLeche.Model.Inductives.SumKit

public section

/-!
# The structure tower laws on values (task NOTERM, L5 Struct/Sum/Fix)

`Model/Inductives/FixKit.lean`'s projection-entry cores (`fixFibre_elim`, `fixEntryTypingCore`,
`fixEntryIotaCore`, `fixEntryEtaCore`, `fixEntryEtaFitCore`) and the law content of
`stageFixTable`, without `Term`.  A STRUCTURE-LIKE member of a uniform block — one constructor,
no index — has, at fitting parameters `ts`, the carrier of the tagged tuples
`blockInj w 0 fs = ptAt w (inj 0 (mkTower (fs ++ [pt])))` of the fields `fs` fitting its field
telescope (`LfpHoleOp.lean`).  On values:

* **the family** is `StructFam`: the former's and the constructor's leaves `L`, `K` at one
  level assignment, the parameter and field telescopes, and the five facts the laws read — the
  former applied off its fits is junk (`fit`), at a fit its members are the tagged tuples
  (`mem`), the constructor at a fit is the tagged tuple (`ctor`), at `Prop` it is the point
  (`ctorZero`), the fields are small above `Prop` (`fieldsIn`).  `StructFam.ofBlock` reads them
  off a uniform block's value datum (`BlockData`) and its lfp clause;
* **field `i` of a member is `projS (i + 1)`** (the tag in front): `field_blockInj`,
  `etaSpine_blockInj`; the pair chain the projection reads is graded (`FieldOk_blockInj`,
  `FieldOk_pt`);
* **the laws**: (A) the typing law `StructFam.typing`, (B) the ι law `StructFam.iota`, (C) the
  η law `StructFam.eta`, (D) the η constructor's coherence `StructFam.etaFit`.  The
  constructor's stored telescope is related to the family's by `CtorTele` (a fit of the stored
  type is a parameter fit followed by a field fit);
* **assembled**: `towerEntryLawS_of`, `towerTableLawS_of` (`TowerEntryLaw`, `TowerTableLaw`
  with `EtaCoherent`, `Model/Env/Laws.lean`), and `TowerOk.pushTable`, the table install's
  step of `TowerOk`.

The projection body's reading (the old `bodyFrames`, at the stored `structProjBodies`) is the
typing law's `hpos`/`hzero` premises: the body at the tagged tuple of a field fit is a graded
type holding the field, and at `Prop` (under the use's guard) one holding the point.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal IndCaps ProjEntry ProjTable field
  σ₀ ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Fields of a tagged tuple -/

/-- `field` is the uniform projection `projS`. -/
theorem field_eq_projS' : ∀ (i : Nat) (p : V), field i p = projS i p
  | 0, _ => rfl
  | i + 1, p => field_eq_projS' i (ssnd p)

/-- **Field `i` of a structure member is the tuple's**, past the tag. -/
theorem field_blockInj {w' : Nat} (hw : w' ≠ 0) {fs : List V} {i : Nat} (hi : i < fs.length) :
    field (i + 1) (blockInj w' 0 fs) = fs.getD i pt := by
  unfold blockInj
  rw [ptAt_pos hw, field_eq_projS', show projS (i + 1) (inj 0 (mkTower (fs ++ [pt]))) =
    projS i (mkTower (fs ++ [pt])) from congrArg (projS i) (ssnd_inj 0 _)]
  exact projS_mkTower_getD hi

/-- **The η projections of a member are its fields.** -/
theorem etaSpine_blockInj {w' : Nat} (hw : w' ≠ 0) (ts fs : List V) :
    etaSpine fs.length ts (blockInj w' 0 fs) = ts ++ fs := by
  unfold etaSpine
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_range]
  unfold blockInj
  rw [ptAt_pos hw, show projS (j + 1) (inj 0 (mkTower (fs ++ [pt]))) =
    projS j (mkTower (fs ++ [pt])) from congrArg (projS j) (ssnd_inj 0 _),
    projS_mkTower_getD h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
    Option.getD_some]

/-! ## The projection's pair chain -/

/-- The point's pair chain is graded at every step (the squash regime). -/
theorem FieldOk_pt : ∀ i : Nat, FieldOk i (pt : V)
  | 0 => sigmaOk_pt
  | i + 1 => ⟨sigmaOk_pt, by rw [ssnd_pt]; exact FieldOk_pt i⟩
where
  sigmaOk_pt : SigmaOk (pt : V) :=
    ⟨0, 0, unitSet, fun _ => unitSet, hasSigmaPairs_const unitSet unitSet,
      pt_mem_sigma pt_mem_unitSet pt_mem_unitSet,
      unitSet_mem_univ 0, fun _ _ => unitSet_mem_univ 0⟩

private theorem mkTowerQ_mem_tg {w' : Nat} (hw : w' ≠ 0) :
    ∀ {n : Nat} {T : TeleS V n} {Q : List V → V} {as : List V} {q : V},
      TeleIn w' T → (∀ bs, FitsS T bs → Q bs ∈ˢ (univ w' : V)) → FitsS T as → q ∈ˢ Q as →
      mkTowerQ as q ∈ˢ tg w'
  | _, .nil, _, [], q, _, hQ, _, hq =>
    (tg_isGrothendieck hw).transitive (mem_tg_of_mem_univ (hQ [] trivial)) hq
  | _, .cons A B, Q, a :: as, q, hT, hQ, has, hq => by
    have ha : a ∈ˢ tg w' := (tg_isGrothendieck hw).transitive (mem_tg_of_mem_univ hT.1) has.1
    have hrest : mkTowerQ as q ∈ˢ tg w' :=
      mkTowerQ_mem_tg hw (hT.2 a has.1) (fun bs hbs => hQ (a :: bs) ⟨has.1, hbs⟩) has.2 hq
    rw [mkTowerQ_cons, spair_eq_kpair]
    exact (tg_isGrothendieck hw).kpair_mem ha hrest

private theorem nonPtTg_mem_univ_succ {w' : Nat} (_hw : w' ≠ 0) :
    let S := sep (tg w') (fun z : V => z ≠ pt)
      (hasSep_of_defPred (DefRel.not (DefRel.eq_apply (DefFun.proj 0) DefFun.pt)))
    S ∈ˢ (univ (w' + 1) : V) := by
  intro S
  refine mem_univ_of_tg_strict ((tg_isGrothendieck (Nat.succ_ne_zero w')).mem_of_subset_mem
    (tg_mem_tg w') sep_subset) ⟨?_, fun hp => (mem_sep.mp hp).2 rfl⟩
  intro hSpt
  have hemp : (empty : V) ∈ˢ pt := hSpt ▸ mem_sep.mpr ⟨empty_mem_tg w', pt_ne_empty.symm⟩
  have htag := mem_pt.mp hemp
  have hmem := empty_mem_ptTag (V := V)
  rw [← htag] at hmem
  exact not_mem_empty _ hmem

/-- A tupled fit with a terminal value, in a tower of small domains and terminal sets, is
graded along its tupled part. -/
theorem FieldOk_mkTowerQ {w' : Nat} (hw : w' ≠ 0) :
    ∀ {n : Nat} {T : TeleS V n} {Q : List V → V} {as : List V} {q : V},
      TeleIn w' T → (∀ bs, FitsS T bs → Q bs ∈ˢ (univ w' : V)) → FitsS T as → q ∈ˢ Q as →
      ∀ i, i < n → FieldOk i (mkTowerQ as q)
  | _, .nil, _, _, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | _, .cons A B, Q, a :: as, q, hT, hQ, has, hq, i, hi => by
    have hrest : mkTowerQ as q ∈ˢ tg w' :=
      mkTowerQ_mem_tg hw (hT.2 a has.1) (fun bs hbs => hQ (a :: bs) ⟨has.1, hbs⟩) has.2 hq
    let S := sep (tg w') (fun z : V => z ≠ pt)
      (hasSep_of_defPred (DefRel.not (DefRel.eq_apply (DefFun.proj 0) DefFun.pt)))
    have hne : Nat.max w' (w' + 1) ≠ 0 := by simp
    have hsig : SigmaOk (mkTowerQ (a :: as) q) := by
      by_cases hpt : mkTowerQ as q = pt
      · exact ⟨w', w' + 1, A, fun _ => unitSet, hasSigmaPairs_const A unitSet,
          by rw [mkTowerQ_cons, hpt]; exact spair_mem hne has.1 pt_mem_unitSet,
          hT.1, fun _ _ => unitSet_mem_univ (w' + 1)⟩
      · exact ⟨w', w' + 1, A, fun _ => S, hasSigmaPairs_const A S,
          by rw [mkTowerQ_cons]; exact spair_mem hne has.1 (mem_sep.mpr ⟨hrest, hpt⟩),
          hT.1, fun _ _ => nonPtTg_mem_univ_succ hw⟩
    cases i with
    | zero => exact hsig
    | succ i =>
      refine ⟨hsig, ?_⟩
      rw [mkTowerQ_cons, ssnd_spair]
      exact FieldOk_mkTowerQ hw (hT.2 a has.1) (fun bs hbs => hQ (a :: bs) ⟨has.1, hbs⟩)
        has.2 hq i (Nat.lt_of_succ_lt_succ hi)

/-- **A structure member's projection chain is graded** (the old `wellDenoted_projNV_succ_fibre`):
the tag step is a Σ over the numerals, the rest the tuple tower over the small fields. -/
theorem FieldOk_blockInj {w' n : Nat} {T : TeleS V n} (hT : w' ≠ 0 → TeleIn w' T) {fs : List V}
    (hfs : FitsS T fs) {i : Nat} (hi : i < n) : FieldOk (i + 1) (blockInj w' 0 fs) := by
  by_cases hw : w' = 0
  · subst hw; exact FieldOk_pt (i + 1)
  have hT := hT hw
  -- the terminal: the singleton of `mkTower [pt]`
  have hpt : (pt : V) ∈ˢ tg w' :=
    (tg_isGrothendieck hw).transitive (unitSet_mem_tg w') pt_mem_unitSet
  have hmk : mkTower [(pt : V)] ∈ˢ tg w' := by
    show spair (pt : V) empty ∈ˢ tg w'
    rw [spair_eq_kpair]
    exact (tg_isGrothendieck hw).kpair_mem hpt (empty_mem_tg w')
  have hsing : sing (mkTower [(pt : V)]) ∈ˢ (univ w' : V) := by
    refine mem_univ_of_tg_strict ((tg_isGrothendieck hw).sing_mem hmk) ?_
    exact strict_of_kpairs fun z hz => by
      rw [mem_sing.mp hz]
      exact ⟨pt, empty, by
        show spair (pt : V) (mkTower []) = kpair pt empty
        rw [show (mkTower [] : V) = empty from rfl, spair_eq_kpair]⟩
  let Q : List V → V := fun _ => sing (mkTower [(pt : V)])
  have hQ : ∀ bs, FitsS T bs → Q bs ∈ˢ (univ w' : V) := fun _ _ => hsing
  have hq : mkTower [(pt : V)] ∈ˢ Q fs := mem_sing.mpr rfl
  have htup : mkTower (fs ++ [(pt : V)]) = mkTowerQ fs (mkTower [(pt : V)]) :=
    (mkTowerQ_mkTower fs [pt]).symm
  have hmem_tg : mkTowerQ fs (mkTower [(pt : V)]) ∈ˢ tg w' := mkTowerQ_mem_tg hw hT hQ hfs hq
  let S := sep (tg w') (fun z : V => z ≠ pt)
    (hasSep_of_defPred (DefRel.not (DefRel.eq_apply (DefFun.proj 0) DefFun.pt)))
  have hne : Nat.max w' (w' + 1) ≠ 0 := by simp
  unfold blockInj
  rw [ptAt_pos hw]
  refine ⟨?_, ?_⟩
  · by_cases hpt' : mkTowerQ fs (mkTower [(pt : V)]) = pt
    · exact ⟨w', w' + 1, omega, fun _ => unitSet, hasSigmaPairs_const omega unitSet,
        by rw [htup, hpt']; exact spair_mem hne (vnat_mem_omega 0) pt_mem_unitSet,
        omega_mem_univ_of_ne_zero hw, fun _ _ => unitSet_mem_univ (w' + 1)⟩
    · exact ⟨w', w' + 1, omega, fun _ => S, hasSigmaPairs_const omega S,
        by rw [htup]; exact spair_mem hne (vnat_mem_omega 0) (mem_sep.mpr ⟨hmem_tg, hpt'⟩),
        omega_mem_univ_of_ne_zero hw, fun _ _ => nonPtTg_mem_univ_succ hw⟩
  · rw [show ssnd (inj 0 (mkTower (fs ++ [pt]))) = mkTower (fs ++ [pt]) from ssnd_inj 0 _, htup]
    exact FieldOk_mkTowerQ hw hT hQ hfs hq i hi

/-! ## The structure-like family -/

/-- **A structure-like family on values** at one level assignment (see the module docstring):
the former's leaf `L` and the constructor's leaf `K`, the sort's value `w`, the parameter
telescope `pars` and the field telescope `fields` at the parameters, and what the laws read of
them. -/
structure StructFam (V : Type w) [SetTheory V] where
  w : Nat
  nP : Nat
  nF : Nat
  pars : TeleS V nP
  fields : List V → TeleS V nF
  L : V
  K : V
  /-- the former applied off a parameter fit is junk: a nonempty value that is not the point
  sits at a fit -/
  fit : ∀ (ts : List V) (x : V), ts.length = nP → appList L ts ≠ pt → x ∈ˢ appList L ts →
    FitsS pars ts
  /-- at a parameter fit the members are the tagged tuples of the field fits -/
  mem : ∀ ts, FitsS pars ts → ∀ x, x ∈ˢ appList L ts ↔
    ∃ fs, FitsS (fields ts) fs ∧ x = blockInj w 0 fs
  /-- the constructor at a parameter fit and a field fit is the tagged tuple -/
  ctor : ∀ ts fs, FitsS pars ts → FitsS (fields ts) fs → appList K (ts ++ fs) = blockInj w 0 fs
  /-- at `Prop` the constructor is the point -/
  ctorZero : w = 0 → K = pt
  /-- above `Prop` the fields are small -/
  fieldsIn : w ≠ 0 → ∀ ts, FitsS pars ts → TeleIn w (fields ts)

/-- **The constructor's stored telescope is the family's**: a spine of its arity fits the stored
constructor type `cty` exactly where its parameters fit the parameters and its fields the
fields. -/
@[expose] def CtorTele (F : StructFam V) (M : Name → List Nat → V) (φ : Name → Nat)
    (cty : Expr) : Prop :=
  ∀ ys : List V, ys.length = F.nP + F.nF →
    (FitsS (teleS M φ ys.length cty) ys ↔
      FitsS F.pars (ys.take F.nP) ∧ FitsS (F.fields (ys.take F.nP)) (ys.drop F.nP))

namespace StructFam

variable (F : StructFam V)

/-- A member at a fit is a tagged tuple of a field fit (`fixFibre_elim`); at `Prop`, the point. -/
theorem member_cases {ts : List V} (hp : FitsS F.pars ts) {x : V} (hx : x ∈ˢ appList F.L ts) :
    ∃ fs, FitsS (F.fields ts) fs ∧ x = blockInj F.w 0 fs :=
  (F.mem ts hp x).mp hx

/-- **(A) the typing law** (`fixEntryTypingCore`): a member `x` of the family at parameters `vs`
projects at `i + 1` into the entry body `body` read under `vs ++ [x]`, graded.  `hpos`: the body
at the tagged tuple of a field fit is a graded type holding the field; `hzero`: at `Prop`, under
the use's guard `G`, a graded type holding the point. -/
theorem typing {M : Name → List Nat → V} {φ : Name → Nat} {body : Expr} {i : Nat}
    (hi : i < F.nF) {G : Prop}
    (hpos : ∀ ts fs, FitsS F.pars ts → FitsS (F.fields ts) fs → F.w ≠ 0 →
      WellDenotedTy M φ σ₀ (pushList (ts ++ [blockInj F.w 0 fs]) ρ₀) body ∧
        fs.getD i pt ∈ˢ eval M φ σ₀ (pushList (ts ++ [blockInj F.w 0 fs]) ρ₀) body)
    (hzero : F.w = 0 → G → ∀ ts fs, FitsS F.pars ts → FitsS (F.fields ts) fs →
      WellDenotedTy M φ σ₀ (pushList (ts ++ [pt]) ρ₀) body ∧
        (pt : V) ∈ˢ eval M φ σ₀ (pushList (ts ++ [pt]) ρ₀) body)
    {vs : List V} {x : V} (hlen : vs.length = F.nP) (hne : appList F.L vs ≠ pt)
    (hx : x ∈ˢ appList F.L vs) (hg : G ∨ x ≠ pt) :
    FieldOk (i + 1) x ∧ WellDenotedTy M φ σ₀ (pushList (vs ++ [x]) ρ₀) body ∧
      field (i + 1) x ∈ˢ eval M φ σ₀ (pushList (vs ++ [x]) ρ₀) body := by
  have hp := F.fit vs x hlen hne hx
  obtain ⟨fs, hfs, rfl⟩ := F.member_cases hp hx
  have hlenF : fs.length = F.nF := hfs.length_eq
  refine ⟨FieldOk_blockInj (fun hw => F.fieldsIn hw vs hp) hfs hi, ?_⟩
  by_cases hw : F.w = 0
  · have hpt : blockInj F.w 0 fs = (pt : V) := by rw [hw]; rfl
    have hG : G := hg.resolve_right fun h => h hpt
    rw [hpt, field_pt]
    exact hzero hw hG vs fs hp hfs
  · obtain ⟨hty, hm⟩ := hpos vs fs hp hfs hw
    refine ⟨hty, ?_⟩
    rw [field_blockInj hw (by omega)]
    exact hm

/-- **(B) the ι law** (`fixEntryIotaCore`, `fixEntryIotaZeroPt`): the projection of the
constructor at a fitting spine, where not the point, is the selected field. -/
theorem iota {i : Nat} (hi : i < F.nF) {ys : List V} (hlen : ys.length = F.nP + F.nF)
    (hp : FitsS F.pars (ys.take F.nP)) (hf : FitsS (F.fields (ys.take F.nP)) (ys.drop F.nP))
    (hne : field (i + 1) (appList F.K ys) ≠ pt) :
    field (i + 1) (appList F.K ys) = ys.getD (F.nP + i) empty := by
  by_cases hw : F.w = 0
  · rw [F.ctorZero hw, appList_pt, field_pt] at hne; exact absurd rfl hne
  have hys : ys = ys.take F.nP ++ ys.drop F.nP := (List.take_append_drop _ _).symm
  have hlenT : (ys.take F.nP).length = F.nP := by simp [hlen]
  have hlenD : (ys.drop F.nP).length = F.nF := by simp [hlen]
  rw [hys, F.ctor _ _ hp hf, field_blockInj hw (by omega)]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right
    (by omega), hlenT, Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by omega)]
  simp

/-- **(C) the η law** (`fixEntryEtaCore`): a member is the constructor at the parameters and
its own projections below the tag. -/
theorem eta {ts : List V} {x : V} (hlen : ts.length = F.nP) (hne : appList F.L ts ≠ pt)
    (hx : x ∈ˢ appList F.L ts) : x = appList F.K (etaSpine F.nF ts x) := by
  have hp := F.fit ts x hlen hne hx
  obtain ⟨fs, hfs, rfl⟩ := F.member_cases hp hx
  by_cases hw : F.w = 0
  · rw [F.ctorZero hw, appList_pt]; rw [hw]; rfl
  · rw [← hfs.length_eq, etaSpine_blockInj hw, F.ctor _ _ hp hfs]

/-- **(D) the η constructor's coherence** (`fixEntryEtaFitCore`): a member that is not the
point, with its parameters, fits the constructor's stored telescope. -/
theorem etaFit {M : Name → List Nat → V} {φ : Name → Nat} {cty : Expr}
    (hC : CtorTele F M φ cty) {ts : List V} {x : V} (hlen : ts.length = F.nP)
    (hne : appList F.L ts ≠ pt) (hx : x ∈ˢ appList F.L ts) (hxne : x ≠ pt) :
    FitsS (teleS M φ (etaSpine F.nF ts x).length cty) (etaSpine F.nF ts x) := by
  have hp := F.fit ts x hlen hne hx
  obtain ⟨fs, hfs, rfl⟩ := F.member_cases hp hx
  have hw : F.w ≠ 0 := fun hw => hxne (by rw [hw]; rfl)
  rw [← hfs.length_eq, etaSpine_blockInj hw]
  refine (hC (ts ++ fs) (by simp [hlen, hfs.length_eq])).mpr ?_
  rw [List.take_left' hlen, List.drop_left' hlen]
  exact ⟨hp, hfs⟩

end StructFam

/-! ## From a uniform block -/

namespace StructFam

/-- **A structure-like member of a uniform block** (one constructor, no index) at the level
values `vals`: its former and constructor leaves (`BlockData.formerLeaf`, `ctorLeaf`), the
fields with holes at the carrier.  Any lfp clause of the datum (its operator laws) gives the
facts. -/
@[expose] noncomputable def ofBlock {d : BlockData V} {M : Name → List Nat → V}
    (hcl : LfpClause M d.toLfp) {mm : Nat} (hmm : mm < d.k) (hn : d.nctors mm = 1)
    (hI : d.nIdx mm = 0) (vals : List Nat) : StructFam V :=
  have hc' : d.toLfp.nctors mm = 1 := hn
  have hI' : d.toLfp.nIdx mm = 0 := hI
  { w := d.w (Level.assign d.lps vals)
    nP := d.nP
    nF := d.nF mm 0
    pars := d.params (Level.assign d.lps vals)
    fields := fun ts => d.fields (Level.assign d.lps vals) mm 0 ts
      (d.toLfp.holes (Level.assign d.lps vals) ts (d.toLfp.carrier (Level.assign d.lps vals) ts))
    L := d.formerLeaf mm vals
    K := d.ctorLeaf mm 0 vals
    fit := fun _ _ hlen hne hx => BlockData.formerLeaf_fit hlen hne hx
    mem := fun ts hp x => by
      have h := BlockData.formerLeaf_mem_iff hcl hmm vals hp (FitsS_nil_of_len_zero _ hI) x
      rw [List.append_nil] at h
      rw [h]
      constructor
      · rintro ⟨j, fs, ⟨hj, hfs, -⟩, rfl⟩
        obtain rfl : j = 0 := by omega
        exact ⟨fs, hfs, rfl⟩
      · rintro ⟨fs, hfs, rfl⟩
        have hres := hcl.resIdxFit (Level.assign d.lps vals) ts hp mm hmm 0 (by omega) fs hfs
        exact ⟨0, fs, ⟨by omega, hfs, by rw [hres.length_eq], fun l hl => absurd hl (by omega)⟩,
          rfl⟩
    ctor := fun _ _ hp hf => BlockData.ctorLeaf_app' hp hf
    ctorZero := BlockData.ctorLeaf_zero
    fieldsIn := fun hw ts hp =>
      hcl.fieldsOk (Level.assign d.lps vals) ts hp hw _ (lfpTuple_mem _ _ _ _) mm hmm 0 (by omega) }

end StructFam

/-! ## The laws assembled -/

/-- **One tower-backed entry's projection law** (`TowerEntryLaw`) of a structure-like family:
the table's stored facts, and at every use's levels the family (`StructFam`) with its leaves
the model's, its constructor's stored telescope (`CtorTele`), and the entry body's reading
(`StructFam.typing`'s premises, at the use's guard). -/
theorem towerEntryLawS_of {env : Env} {M : Name → List Nat → V} {φ : Name → Nat} {T : Name}
    {i : Nat} {entry : ProjEntry}
    (hsn : entry.structName = T) (hidx : entry.idx = i) (hi : i < entry.numFields)
    (hT : ∃ (cvT : ConstantVal) (capsT : IndCaps), env.find? T = some (.indInfo cvT capsT) ∧
      cvT.levelParams = entry.levelParams)
    {cvC : ConstantVal} {iT : Name}
    (hfC : env.find? entry.ctor = some (.ctorInfo cvC entry.numParams entry.numFields iT))
    (hlpsC : cvC.levelParams = entry.levelParams)
    (hF : ∀ us : List Level, us.length = entry.levelParams.length →
      ∃ F : StructFam V, F.L = M T (lv φ us) ∧ F.K = M entry.ctor (lv φ us) ∧
        F.nP = entry.numParams ∧ F.nF = entry.numFields ∧
        CtorTele F M φ (cvC.type.instantiateLevelParams cvC.levelParams us) ∧
        let body := entry.body.instantiateLevelParams entry.levelParams us
        (∀ ts fs, FitsS F.pars ts → FitsS (F.fields ts) fs → F.w ≠ 0 →
          WellDenotedTy M φ σ₀ (pushList (ts ++ [blockInj F.w 0 fs]) ρ₀) body ∧
            fs.getD i pt ∈ˢ eval M φ σ₀ (pushList (ts ++ [blockInj F.w 0 fs]) ρ₀) body) ∧
        (F.w = 0 → TowerGuardAt env M φ entry us cvC → ∀ ts fs, FitsS F.pars ts →
          FitsS (F.fields ts) fs →
          WellDenotedTy M φ σ₀ (pushList (ts ++ [pt]) ρ₀) body ∧
            (pt : V) ∈ˢ eval M φ σ₀ (pushList (ts ++ [pt]) ρ₀) body)) :
    TowerEntryLaw env M φ T i entry := by
  refine ⟨hsn, hidx, hi, hT, cvC, iT, hfC, hlpsC, fun us hus => ?_⟩
  obtain ⟨F, hL, hK, hnP, hnF, hC, hpos, hzero⟩ := hF us hus
  refine ⟨fun vs x hlen _ hne hx hg => ?_, fun ys hlen _ hfit hne => ?_⟩
  · rw [← hL] at hne hx
    exact F.typing (by omega) hpos hzero (by omega) hne hx hg
  · rw [← hK] at hne ⊢
    have h := (hC ys (by omega)).mp hfit
    rw [← hnP]
    exact F.iota (by omega) (by omega) h.1 h.2 hne

/-- **One stored table's law** (`TowerTableLaw`) of a structure-like family: the η law, and at
an η structure the η constructor's coherence (`EtaCoherent`). -/
theorem towerTableLawS_of {env : Env} {M : Name → List Nat → V} {φ : Name → Nat} {T : Name}
    {tbl : ProjTable}
    (hT : ∃ (cvT : ConstantVal) (capsT : IndCaps), env.find? T = some (.indInfo cvT capsT) ∧
      cvT.levelParams = tbl.levelParams)
    (hF : ∀ us : List Level, us.length = tbl.levelParams.length →
      ∃ F : StructFam V, F.L = M T (lv φ us) ∧ F.K = M tbl.ctor (lv φ us) ∧
        F.nP = tbl.numParams ∧ F.nF = tbl.numFields ∧
        ∀ (cvC : ConstantVal) (nPc nFc : Nat) (iT : Name),
          env.find? tbl.ctor = some (.ctorInfo cvC nPc nFc iT) →
          CtorTele F M φ (cvC.type.instantiateLevelParams cvC.levelParams us)) :
    TowerTableLaw env M φ T tbl := by
  refine ⟨hT, fun cvT capsT _ us hus => ?_⟩
  obtain ⟨F, hL, hK, hnP, hnF, hC⟩ := hF us hus
  refine ⟨fun ts x hlen hfit hx => ?_, fun _ cvC nPc nFc iT hf ts x hlen hfit hx hxne => ?_⟩
  · rw [← hL] at hfit hx
    rw [← hK, ← hnF]
    exact F.eta (by omega) hfit.2 hx
  · rw [← hL] at hfit hx
    rw [← hnF]
    exact F.etaFit (hC cvC nPc nFc iT hf) (by omega) hfit.2 hx hxne

/-- **The table install's step of the tower projection law**: a new table whose own law and
entry laws hold extends `TowerOk` (the laws read only the constants, which a table install
leaves alone). -/
theorem TowerOk.pushTable {env : Env} {M : Name → List Nat → V} {φ : Name → Nat}
    (h : TowerOk env M φ) {t : ProjTable}
    (htbl : TowerTableLaw env M φ t.structName t)
    (hent : ∀ i, i < t.numFields → TowerEntryLaw env M φ t.structName i (t.entry i)) :
    TowerOk ⟨env.consts, t :: env.tables⟩ M φ := by
  have hnew : ∀ T, Env.findTable? ⟨env.consts, t :: env.tables⟩ T =
      if t.structName = T ∧ (env.find? T).isSome = true then some t else env.findTable? T :=
    Env.findTable?_pushTable env t
  refine ⟨fun T tbl hf => ?_, fun T i entry hf => ?_⟩
  · rw [hnew] at hf
    split at hf
    · next hc => obtain rfl := Option.some.inj hf; rw [← hc.1]; exact htbl
    · exact h.table T tbl hf
  · unfold Env.findProj? at hf
    rw [hnew] at hf
    split at hf
    · next tbl' heq =>
      split at heq
      · next hc =>
        obtain rfl := Option.some.inj heq
        split at hf
        · next hi => obtain rfl := Option.some.inj hf; rw [← hc.1]; exact hent i hi
        · exact nomatch hf
      · exact h.entry T i entry (by unfold Env.findProj?; rw [heq]; exact hf)
    · exact nomatch hf

end ConLeche.Model
