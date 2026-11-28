module

public import ConLeche.Model.Inductives.BlockRepS

public section

/-!
# The structure tower laws on values (task NOTERM, L5 Struct/Sum/Fix)

`Model/Inductives/FixKit.lean`'s projection-entry cores (`fixFibre_elim`, `fixEntryTypingCore`,
`fixEntryIotaCore`, `fixEntryEtaCore`, `fixEntryEtaFitCore`) and the law content of
`stageFixTable`, without `Term`.  A STRUCTURE-LIKE member of a uniform block — one constructor,
no index — has, at fitting parameters `ts`, the carrier of the tagged tuples
`blockInj w 0 fs = ptAt w (inj 0 (mkTower (fs ++ [pt])))` of the fields `fs` fitting its field
telescope (`LfpHoleOpS.lean`).  On values:

* **the family** is `StructFamS`: the former's and the constructor's leaves `L`, `K` at one
  level assignment, the parameter and field telescopes, and the five facts the laws read — the
  former applied off its fits is junk (`fit`), at a fit its members are the tagged tuples
  (`mem`), the constructor at a fit is the tagged tuple (`ctor`), at `Prop` it is the point
  (`ctorZero`), the fields are small above `Prop` (`fieldsIn`).  `StructFamS.ofBlock` reads them
  off a uniform block's value datum (`BlockDataS`) and its lfp clause;
* **field `i` of a member is `projS (i + 1)`** (the tag in front): `field_blockInj`,
  `etaSpine_blockInj`; the pair chain the projection reads is graded (`FieldOk_blockInj`,
  `FieldOk_pt`);
* **the laws**: (A) the typing law `StructFamS.typing`, (B) the ι law `StructFamS.iota`, (C) the
  η law `StructFamS.eta`, (D) the η constructor's coherence `StructFamS.etaFit`.  The
  constructor's stored telescope is related to the family's by `CtorTeleS` (a fit of the stored
  type is a parameter fit followed by a field fit);
* **assembled**: `towerEntryLawS_of`, `towerTableLawS_of` (`TowerEntryLawS`, `TowerTableLawS`
  with `EtaCoherentS`, `Model/Env/LawsS.lean`), and `TowerOkS.pushTable`, the table install's
  step of `TowerOkS`.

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
    ⟨0, 0, unitSet, fun _ => unitSet, pt_mem_sigma pt_mem_unitSet pt_mem_unitSet,
      unitSet_mem_univ 0, fun _ _ => unitSet_mem_univ 0⟩

/-- A tupled fit with a terminal value, in a tower of small domains and terminal sets, is
graded along its tupled part. -/
theorem FieldOk_mkTowerQ {w' : Nat} (hw : w' ≠ 0) :
    ∀ {n : Nat} {T : TeleS V n} {Q : List V → V} {as : List V} {q : V},
      TeleIn w' T → (∀ bs, FitsS T bs → Q bs ∈ˢ (univ w' : V)) → FitsS T as → q ∈ˢ Q as →
      ∀ i, i < n → FieldOk i (mkTowerQ as q)
  | _, .nil, _, _, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | _, .cons A B, Q, a :: as, q, hT, hQ, has, hq, i, hi => by
    have hmem : mkTowerQ (a :: as) q ∈ˢ sigmaSet (Nat.max w' w') A
        (fun a => towerSetQ w' (B a) fun bs => Q (a :: bs)) := by
      rw [show Nat.max w' w' = w' from Nat.max_self w']
      exact mkTowerQ_mem (T := .cons A B) hw has hq
    have hsig : SigmaOk (mkTowerQ (a :: as) q) :=
      ⟨w', w', A, _, hmem, hT.1, fun x hx =>
        towerSetQ_mem_univ (B x) (hT.2 x hx).boundS fun bs hbs => hQ (x :: bs) ⟨hx, hbs⟩⟩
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
  -- the terminal: the one-field tower of the trivial index equations
  let Q : List V → V := fun _ => towerSet w' (.cons (truthVal True : V) fun _ => .nil)
  have hQ : ∀ bs, FitsS T bs → Q bs ∈ˢ (univ w' : V) := fun _ _ =>
    towerSet_mem_univ _ ⟨truthVal_mem_univ_all _ _, fun _ _ => trivial⟩
  have hq : mkTower [pt] ∈ˢ Q fs := by
    have h := (mem_towerSet_truth (V := V) (w := w') (p := True) (x := ptAt w' (mkTower [pt]))).mpr
      ⟨trivial, rfl⟩
    rwa [ptAt_pos hw] at h
  have htup : mkTower (fs ++ [pt]) = mkTowerQ fs (mkTower [pt]) := (mkTowerQ_mkTower fs [pt]).symm
  unfold blockInj
  rw [ptAt_pos hw]
  refine ⟨⟨w', w', omega, fun _ => towerSetQ w' T Q, ?_, omega_mem_univ_of_ne_zero hw,
    fun _ _ => towerSetQ_mem_univ T hT.boundS hQ⟩, ?_⟩
  · rw [show Nat.max w' w' = w' from Nat.max_self w', htup]
    exact spair_mem hw (vnat_mem_omega 0) (mkTowerQ_mem hw hfs hq)
  · rw [show ssnd (inj 0 (mkTower (fs ++ [pt]))) = mkTower (fs ++ [pt]) from ssnd_inj 0 _, htup]
    exact FieldOk_mkTowerQ hw hT hQ hfs hq i hi

/-! ## The structure-like family -/

/-- **A structure-like family on values** at one level assignment (see the module docstring):
the former's leaf `L` and the constructor's leaf `K`, the sort's value `w`, the parameter
telescope `pars` and the field telescope `fields` at the parameters, and what the laws read of
them. -/
structure StructFamS (V : Type w) [SetTheory V] where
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
@[expose] def CtorTeleS (F : StructFamS V) (M : Name → List Nat → V) (φ : Name → Nat)
    (cty : Expr) : Prop :=
  ∀ ys : List V, ys.length = F.nP + F.nF →
    (FitsS (teleS M φ ys.length cty) ys ↔
      FitsS F.pars (ys.take F.nP) ∧ FitsS (F.fields (ys.take F.nP)) (ys.drop F.nP))

namespace StructFamS

variable (F : StructFamS V)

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
    (hC : CtorTeleS F M φ cty) {ts : List V} {x : V} (hlen : ts.length = F.nP)
    (hne : appList F.L ts ≠ pt) (hx : x ∈ˢ appList F.L ts) (hxne : x ≠ pt) :
    FitsS (teleS M φ (etaSpine F.nF ts x).length cty) (etaSpine F.nF ts x) := by
  have hp := F.fit ts x hlen hne hx
  obtain ⟨fs, hfs, rfl⟩ := F.member_cases hp hx
  have hw : F.w ≠ 0 := fun hw => hxne (by rw [hw]; rfl)
  rw [← hfs.length_eq, etaSpine_blockInj hw]
  refine (hC (ts ++ fs) (by simp [hlen, hfs.length_eq])).mpr ?_
  rw [List.take_left' hlen, List.drop_left' hlen]
  exact ⟨hp, hfs⟩

end StructFamS

/-! ## From a uniform block -/

namespace StructFamS

/-- **A structure-like member of a uniform block** (one constructor, no index) at the level
values `vals`: its former and constructor leaves (`BlockDataS.formerLeaf`, `ctorLeaf`), the
fields with holes at the carrier.  Any lfp clause of the datum (its operator laws) gives the
facts. -/
@[expose] noncomputable def ofBlock {d : BlockDataS V} {M : Name → List Nat → V}
    (hcl : LfpClauseS M d.toLfp) {mm : Nat} (hmm : mm < d.k) (hn : d.nctors mm = 1)
    (hI : d.nIdx mm = 0) (vals : List Nat) : StructFamS V :=
  have hN : mm < d.toLfp.N := hmm
  have hc' : d.toLfp.nctors mm = 1 := hn
  have hI' : d.toLfp.nIdx mm = 0 := hI
  { w := d.w (Level.assign d.lps vals)
    nP := d.nP
    nF := d.nF mm 0
    pars := d.params (Level.assign d.lps vals)
    fields := fun ts => d.fields (Level.assign d.lps vals) mm 0 ts (d.toLfp.holes (Level.assign d.lps vals) ts (d.toLfp.carrier (Level.assign d.lps vals) ts))
    L := d.formerLeaf mm vals
    K := d.ctorLeaf mm 0 vals
    fit := fun ts x hlen hne hx => by
      unfold BlockDataS.formerLeaf at hne hx
      rcases appList_lamTele_full (d.params (Level.assign d.lps vals)) _ (vs := ts) hlen with ⟨hf, -⟩ | ⟨-, he | he⟩
      · exact hf
      · rw [he] at hx; exact absurd hx (not_mem_empty _)
      · exact absurd he hne
    mem := fun ts hp x => by
      have hc : mm < d.toLfp.N := hmm
      have ht : ptAt (d.u mm (Level.assign d.lps vals)) (mkTower []) ∈ˢ d.toLfp.idx (Level.assign d.lps vals) ts mm :=
        ptAt_mkTower_mem (FitsS_nil_of_len_zero _ hI)
      show x ∈ˢ appList (lamTele (d.params (Level.assign d.lps vals)) fun ps => lamTele (d.ids mm (Level.assign d.lps vals) ps) fun is =>
        SetTheory.app (d.toLfp.carrier (Level.assign d.lps vals) ps mm) (ptAt (d.u mm (Level.assign d.lps vals)) (mkTower is))) ts ↔ _
      rw [appList_lamTele _ hp, lamTele_of_len_zero _ _ hI]
      constructor
      · intro hx
        obtain ⟨j, fs, ⟨hj, hfs, -⟩, rfl⟩ := hcl.carrier_case hp hc ht hx
        obtain rfl : j = 0 := by omega
        exact ⟨fs, hfs, rfl⟩
      · rintro ⟨fs, hfs, rfl⟩
        have hres := hcl.resIdxFit (Level.assign d.lps vals) ts hp mm hc 0 (by omega) fs hfs
        exact hcl.inj_mem hp hc ht (j := 0)
          ⟨by omega, hfs, by rw [hres.length_eq], fun l hl => absurd hl (by omega)⟩
    ctor := fun ts fs hp hf => by
      show appList (lamTele (d.params (Level.assign d.lps vals)) fun ps =>
        lamTele (d.fields (Level.assign d.lps vals) mm 0 ps (d.toLfp.holes (Level.assign d.lps vals) ps (d.toLfp.carrier (Level.assign d.lps vals) ps))) fun fs =>
          blockInj (d.w (Level.assign d.lps vals)) 0 fs) (ts ++ fs) = _
      rw [appList_append, appList_lamTele _ hp, appList_lamTele _ hf]
    ctorZero := fun hw => by
      show (lamTele (d.params (Level.assign d.lps vals)) fun ps =>
        lamTele (d.fields (Level.assign d.lps vals) mm 0 ps (d.toLfp.holes (Level.assign d.lps vals) ps (d.toLfp.carrier (Level.assign d.lps vals) ps))) fun fs =>
          blockInj (d.w (Level.assign d.lps vals)) 0 fs) = pt
      exact lamTele_eq_pt_of _ fun ps _ => lamTele_eq_pt_of _ fun fs _ => by
        rw [hw]; exact blockInj_zero 0 fs
    fieldsIn := fun hw ts hp =>
      hcl.fieldsOk (Level.assign d.lps vals) ts hp hw _ (lfpTuple_mem _ _ _ _) mm hmm 0 (by omega) }

end StructFamS

/-! ## The laws assembled -/

/-- **One tower-backed entry's projection law** (`TowerEntryLawS`) of a structure-like family:
the table's stored facts, and at every use's levels the family (`StructFamS`) with its leaves
the model's, its constructor's stored telescope (`CtorTeleS`), and the entry body's reading
(`StructFamS.typing`'s premises, at the use's guard). -/
theorem towerEntryLawS_of {env : Env} {M : Name → List Nat → V} {φ : Name → Nat} {T : Name}
    {i : Nat} {entry : ProjEntry}
    (hsn : entry.structName = T) (hidx : entry.idx = i) (hi : i < entry.numFields)
    (hT : ∃ (cvT : ConstantVal) (capsT : IndCaps), env.find? T = some (.indInfo cvT capsT) ∧
      cvT.levelParams = entry.levelParams)
    {cvC : ConstantVal} {iT : Name}
    (hfC : env.find? entry.ctor = some (.ctorInfo cvC entry.numParams entry.numFields iT))
    (hlpsC : cvC.levelParams = entry.levelParams)
    (hF : ∀ us : List Level, us.length = entry.levelParams.length →
      ∃ F : StructFamS V, F.L = M T (lv φ us) ∧ F.K = M entry.ctor (lv φ us) ∧
        F.nP = entry.numParams ∧ F.nF = entry.numFields ∧
        CtorTeleS F M φ (cvC.type.instantiateLevelParams cvC.levelParams us) ∧
        let body := entry.body.instantiateLevelParams entry.levelParams us
        (∀ ts fs, FitsS F.pars ts → FitsS (F.fields ts) fs → F.w ≠ 0 →
          WellDenotedTy M φ σ₀ (pushList (ts ++ [blockInj F.w 0 fs]) ρ₀) body ∧
            fs.getD i pt ∈ˢ eval M φ σ₀ (pushList (ts ++ [blockInj F.w 0 fs]) ρ₀) body) ∧
        (F.w = 0 → TowerGuardAtS env M φ entry us cvC → ∀ ts fs, FitsS F.pars ts →
          FitsS (F.fields ts) fs →
          WellDenotedTy M φ σ₀ (pushList (ts ++ [pt]) ρ₀) body ∧
            (pt : V) ∈ˢ eval M φ σ₀ (pushList (ts ++ [pt]) ρ₀) body)) :
    TowerEntryLawS env M φ T i entry := by
  refine ⟨hsn, hidx, hi, hT, cvC, iT, hfC, hlpsC, fun us hus => ?_⟩
  obtain ⟨F, hL, hK, hnP, hnF, hC, hpos, hzero⟩ := hF us hus
  refine ⟨fun vs x hlen _ hne hx hg => ?_, fun ys hlen _ hfit hne => ?_⟩
  · rw [← hL] at hne hx
    exact F.typing (by omega) hpos hzero (by omega) hne hx hg
  · rw [← hK] at hne ⊢
    have h := (hC ys (by omega)).mp hfit
    rw [← hnP]
    exact F.iota (by omega) (by omega) h.1 h.2 hne

/-- **One stored table's law** (`TowerTableLawS`) of a structure-like family: the η law, and at
an η structure the η constructor's coherence (`EtaCoherentS`). -/
theorem towerTableLawS_of {env : Env} {M : Name → List Nat → V} {φ : Name → Nat} {T : Name}
    {tbl : ProjTable}
    (hT : ∃ (cvT : ConstantVal) (capsT : IndCaps), env.find? T = some (.indInfo cvT capsT) ∧
      cvT.levelParams = tbl.levelParams)
    (hF : ∀ us : List Level, us.length = tbl.levelParams.length →
      ∃ F : StructFamS V, F.L = M T (lv φ us) ∧ F.K = M tbl.ctor (lv φ us) ∧
        F.nP = tbl.numParams ∧ F.nF = tbl.numFields ∧
        ∀ (cvC : ConstantVal) (nPc nFc : Nat) (iT : Name),
          env.find? tbl.ctor = some (.ctorInfo cvC nPc nFc iT) →
          CtorTeleS F M φ (cvC.type.instantiateLevelParams cvC.levelParams us)) :
    TowerTableLawS env M φ T tbl := by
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
entry laws hold extends `TowerOkS` (the laws read only the constants, which a table install
leaves alone). -/
theorem TowerOkS.pushTable {env : Env} {M : Name → List Nat → V} {φ : Name → Nat}
    (h : TowerOkS env M φ) {t : ProjTable}
    (htbl : TowerTableLawS env M φ t.structName t)
    (hent : ∀ i, i < t.numFields → TowerEntryLawS env M φ t.structName i (t.entry i)) :
    TowerOkS ⟨env.consts, t :: env.tables⟩ M φ := by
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
