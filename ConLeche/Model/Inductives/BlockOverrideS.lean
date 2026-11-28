module

public import ConLeche.Model.Inductives.BlockReadS
public import ConLeche.Model.Inductives.StructTowerS
import ConLeche.Model.Inductives.BlockEvalKitS
import ConLeche.Model.Env.BlockLfpTupS
import ConLeche.Model.RulesS.Kit
import ConLeche.Model.RulesS.OpenKit
import ConLeche.Verify.Inductives.HoleBack
import ConLeche.SetModel.IdxTuple
import ConLeche.Model.Inductives.PosOccS
import ConLeche.Model.Inductives.BlockFormersS

public section

/-!
# The override law: a stored constructor type at the real model (task NOTERM, L5 Block install,
sub-lane T)

The old `HoleOverride.lean` (the Term substitution `substAV` at `substTau` read at a hole frame)
and the constructor/former halves of `BlockStageCtors`' leaf typing, on values.  At a model `M`
whose block names are the former leaves (`BlockDataS.formerLeaf`), a stored constructor type of
the block reads as the parameter telescope, then the fields with holes at the CARRIER's holes,
into the carrier's fibre at the result indices:

* **the override** (`BlockDataS.override_eval`, `override_tele`): the type's body under fitting
  parameters is its canonical crest (`nestCanonCrest`) read at the crest valuation of the
  parameters and the carrier's holes — `instPisWith (nestPhs nP)` read by
  `eval_instPisWith_phs`, the whole applications put back by
  `Verify/Inductives/HoleBack`'s `substFvars_replaceApps_erasedEq` (read by `eval_substFvars`,
  `eval_erasedEq`), and each put-back application `T_m.{lps} p⃗` is the hole: the former leaf at
  the parameters (`formerLeaf_appParams`);
* **the constructor type's value** (`ofStored_ctorType_eval`) for the read datum
  (`BlockDataS.ofStored`), hence **the leaves' type laws**: a constructor's leaf lies in its
  stored type (`ofStored_ctorLeaf_mem`, the tagged injection in the carrier's fibre:
  `carrier_inj_mem`, from the clause's accessibility and fields obligations only), a former's
  leaf in its stored type (`formerLeaf_mem`);
* **a structure-like member's constructor telescope** (`ofStored_ctorTele`, the `CtorTeleS` of
  `StructFamS.ofBlock`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
open ConLeche (Env Expr Name Level BVarIdx instPisWith nestPhs σ₀ ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The crest valuation -/

theorem crestVal_lt {ps hs : List V} {l : Nat} (hl : l < ps.length) :
    crestVal ps hs l = ps.getD l empty := by
  simp only [crestVal, List.getD_eq_getElem?_getD, List.getElem?_append_left hl]

theorem crestVal_ge {ps hs : List V} {l : Nat} (hl : ps.length ≤ l) :
    crestVal ps hs l = hs.getD (l - ps.length) empty := by
  simp only [crestVal, List.getD_eq_getElem?_getD, List.getElem?_append_right hl]

theorem range_map_crestVal {ps hs : List V} {n : Nat} (hn : ps.length = n) :
    (List.range n).map (crestVal ps hs) = ps := by
  apply List.ext_getElem (by simp [hn])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [crestVal_lt h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- The put-back substitution of `Verify/Inductives/HoleBack`: the parameter variables to
themselves, hole `n + m` to member `m` at the levels `us` applied to the parameters. -/
@[expose] def holeBack (names : List Name) (us : List Level) (n : Nat) : Nat → Expr :=
  fun i => if i < n then .fvar i (.sort .zero)
    else Expr.mkAppN (.const (names.getD (i - n) .anonymous) us) (nestPhs n)

theorem holeBack_closed (names : List Name) (us : List Level) (n : Nat) (i : Nat) :
    (holeBack names us n i).looseBVarsBounded 0 = true := by
  unfold holeBack
  split
  · rfl
  · have : ∀ (as : List Expr) (f : Expr), f.looseBVarsBounded 0 = true →
        (∀ a ∈ as, a.looseBVarsBounded 0 = true) → (Expr.mkAppN f as).looseBVarsBounded 0 = true := by
      intro as
      induction as with
      | nil => intro f hf _; exact hf
      | cons a as ih =>
        intro f hf ha
        exact ih (.app f a) (by simp [Expr.looseBVarsBounded, hf, ha a List.mem_cons_self])
          fun x hx => ha x (List.mem_cons_of_mem _ hx)
    refine this _ _ rfl fun a ha => ?_
    simp only [nestPhs, List.mem_map, List.mem_range] at ha
    obtain ⟨i, -, rfl⟩ := ha
    rfl

/-- **Filling the holes back in undoes the crest**, up to erasure. -/
theorem holeBack_erasedEq {names : List Name} {us : List Level} {n b D : Nat} {cty A0 : Expr}
    (hb : n + names.length ≤ b)
    (hfv : cty.hasFvar = false) (h0 : instPisWith (nestPhs n) cty = some A0) :
    Expr.ErasedEq (Expr.substFvars b D (holeBack names us n)
      (A0.replaceApps (ConLeche.nestCanonSub names us n) 0 n)) A0 := by
  refine ConLeche.Expr.substFvars_replaceApps_erasedEq hb
    (fun i hi => ⟨.sort .zero, by simp [holeBack, hi]⟩) (fun m hm args hlen hargs => ?_) A0
    (wscoped_instPisWith_phs hfv h0).fvarsBelow
  have hs : holeBack names us n (n + m) =
      Expr.mkAppN (.const (names.getD m .anonymous) us) (nestPhs n) := by
    show (if n + m < n then _ else _) = _
    simp only [show ¬ (n + m < n) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [hs]
  refine erasedEq_mkAppN (Expr.ErasedEq.rfl _) (by rw [nestPhs_length, hlen])
    fun i a b ha hb => ?_
  have hi : i < n := by
    have := (List.getElem?_eq_some_iff.mp ha).1; rwa [nestPhs_length] at this
  rw [nestPhs_getElem? hi] at ha
  obtain rfl := Option.some.inj ha
  obtain ⟨ty, rfl⟩ := hargs i b hb
  show i = i
  rfl

namespace BlockDataS

variable {d : BlockDataS V}

/-- **A former leaf at fitting parameters is the hole value at the carrier.** -/
theorem formerLeaf_appParams (hloc : d.LvLocal) {mm : Nat} {ψ : Name → Nat} {ps : List V}
    (hp : FitsS (d.params ψ) ps) :
    appList (d.formerLeaf mm (d.lps.map ψ)) ps = d.toLfp.holeVal ψ ps (d.toLfp.carrier ψ ps) mm := by
  obtain ⟨hw, hpa, -, hid, hu, hf, hr⟩ := hloc.at ψ
  unfold formerLeaf
  simp only
  rw [hpa, appList_lamTele _ hp]
  show lamTele (d.ids mm _ ps) _ = lamTele (d.ids mm ψ ps) _
  rw [hid mm, carrier_congr hw hid hu hf hr, hu mm]
  rfl

/-- The block's own levels, read. -/
theorem lv_params (ψ : Name → Nat) (lps : List Name) :
    (lps.map Level.param).map (Level.eval ψ) = lps.map ψ := by
  rw [List.map_map]; rfl

/-- **The put-back substitution's valuation is the crest valuation** at the carrier's holes, at
a model whose block names are the former leaves. -/
theorem holeBack_val (hloc : d.LvLocal) (hk : d.names.length = d.k) {M : Name → List Nat → V}
    {ψ : Name → Nat}
    (hM : ∀ mm, mm < d.k → M (d.names.getD mm .anonymous) (d.lps.map ψ) =
      d.formerLeaf mm (d.lps.map ψ))
    {ps : List V} (hp : FitsS (d.params ψ) ps) :
    let σc := crestVal ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps))
    substFvarsVal M ψ (d.nP + d.names.length) (d.nP + d.names.length)
      (holeBack d.names (d.lps.map .param) d.nP) σc = σc := by
  intro σc
  have hlen : ps.length = d.nP := hp.length_eq
  funext l
  unfold substFvarsVal
  split
  · next hl =>
    unfold holeBack
    split
    · rfl
    · next hlP =>
      rw [eval_mkAppN_appList, eval_const, nestPhs_map_eval, range_map_crestVal hlen, lv_params,
        hM _ (by omega), formerLeaf_appParams hloc hp]
      show _ = crestVal ps _ l
      rw [crestVal_ge (by omega), hlen, LfpDatumS.holes_getD (by show l - d.nP < d.k; omega)]
  · congr 1; omega

/-- **The override law, read** (see the module docstring). -/
theorem override_eval (hloc : d.LvLocal) (hk : d.names.length = d.k) {M : Name → List Nat → V}
    {ψ : Name → Nat}
    (hM : ∀ mm, mm < d.k → M (d.names.getD mm .anonymous) (d.lps.map ψ) =
      d.formerLeaf mm (d.lps.map ψ))
    {cty A : Expr} (hfv : cty.hasFvar = false) (hs : (cty.stripPis d.nP).isSome = true)
    (hA : ConLeche.nestCanonCrest d.names (d.lps.map .param) d.nP cty = some A)
    {ps : List V} (hp : FitsS (d.params ψ) ps) (ρ : BVarIdx → V) :
    eval M ψ σ₀ (pushList ps ρ) (piBody d.nP cty) =
      eval M ψ (crestVal ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps))) ρ A := by
  obtain ⟨A0, h0, rfl⟩ := Option.map_eq_some_iff.mp hA
  have hlen : ps.length = d.nP := hp.length_eq
  have hbf : (piBody d.nP cty).hasFvar = false :=
    ConLeche.Expr.not_hasFvar_of_fvarsBelow_zero (RulesS.fvarsBelow_piBody d.nP
      (Expr.WScoped.of_not_hasFvar (d := 0) hfv).fvarsBelow)
  rw [← holeBack_val hloc hk hM hp,
    ← eval_substFvars (fun i _ => holeBack_closed _ _ _ i),
    eval_erasedEq _ _ ρ (holeBack_erasedEq (us := d.lps.map .param) (Nat.le_refl _) hfv h0), eval_instPisWith_phs hs h0,
    range_map_crestVal hlen, eval_fvar_irrel hbf]

/-- **The override law at the telescope** of the type's next `n` binders. -/
theorem override_tele (hloc : d.LvLocal) (hk : d.names.length = d.k) {M : Name → List Nat → V}
    {ψ : Name → Nat}
    (hM : ∀ mm, mm < d.k → M (d.names.getD mm .anonymous) (d.lps.map ψ) =
      d.formerLeaf mm (d.lps.map ψ))
    {cty A : Expr} (hfv : cty.hasFvar = false) {n : Nat}
    (hs : (cty.stripPis (d.nP + n)).isSome = true)
    (hA : ConLeche.nestCanonCrest d.names (d.lps.map .param) d.nP cty = some A)
    (hsA : (A.stripPis n).isSome = true) {ps : List V} (hp : FitsS (d.params ψ) ps) :
    evalTele M ψ σ₀ n (pushList ps ρ₀) (piBody d.nP cty) =
      evalTele M ψ (crestVal ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps))) n ρ₀ A := by
  obtain ⟨A0, h0, rfl⟩ := Option.map_eq_some_iff.mp hA
  have hlen : ps.length = d.nP := hp.length_eq
  have hbf : (piBody d.nP cty).hasFvar = false :=
    ConLeche.Expr.not_hasFvar_of_fvarsBelow_zero (RulesS.fvarsBelow_piBody d.nP
      (Expr.WScoped.of_not_hasFvar (d := 0) hfv).fvarsBelow)
  have hargs : ∀ a ∈ nestPhs d.nP, a.looseBVarsBounded 0 = true := by
    intro a ha
    simp only [nestPhs, List.mem_map, List.mem_range] at ha
    obtain ⟨i, -, rfl⟩ := ha
    rfl
  rw [← holeBack_val hloc hk hM hp,
    ← evalTele_substFvars (fun i _ => holeBack_closed _ _ _ i) n ρ₀ hsA,
    evalTele_erasedEq n ρ₀ (holeBack_erasedEq (us := d.lps.map .param) (Nat.le_refl _) hfv h0),
    evalTele_instPisWith n (nestPhs d.nP) ρ₀ hargs (by rw [nestPhs_length]; exact hs) h0,
    nestPhs_map_eval, range_map_crestVal hlen, nestPhs_length,
    RulesS.evalTele_fvar_irrel _ _ n _ hbf]

/-! ## The clause's core, model-free -/

/-- **A hole fit at the carrier is a member**, from the clause's accessibility and fields
obligations alone (`LfpClauseS.inj_mem` without the leaves). -/
theorem carrier_inj_mem
    (hfitAcc : ∀ (ψ : Name → Nat) (ps : List V), FitsS (d.params ψ) ps →
      ∃ A, (d.w ψ ≠ 0 → A ∈ˢ (tg (d.w ψ) : V)) ∧ d.toLfp.FitAcc ψ ps A)
    (hfieldsOk : ∀ (ψ : Name → Nat) (ps : List V), FitsS (d.params ψ) ps → d.w ψ ≠ 0 →
      ∀ X, InTupleSpace (d.w ψ) d.k (d.toLfp.idx ψ ps) X → ∀ c, c < d.k → ∀ j, j < d.nctors c →
        TeleIn (d.w ψ) (d.fields ψ c j ps (d.toLfp.holes ψ ps X)))
    {ψ : Name → Nat} {ps : List V} (hp : FitsS (d.params ψ) ps) {c : Nat} (hc : c < d.k)
    {t : V} (ht : t ∈ˢ d.toLfp.idx ψ ps c) {j : Nat} {fs : List V}
    (hf : d.toLfp.HFits ψ ps (d.toLfp.carrier ψ ps) t c j fs) :
    blockInj (d.w ψ) j fs ∈ˢ SetTheory.app (d.toLfp.carrier ψ ps c) t := by
  have hmaps : MapsTuple (d.w ψ) d.k (d.toLfp.idx ψ ps) (d.toLfp.Φ ψ ps) :=
    LfpDatumS.holeOp_maps (D := d.pre) (hfieldsOk ψ ps hp)
  have hfib : ∀ X, InTupleSpace (d.w ψ) d.toLfp.N (d.toLfp.idx ψ ps) X → ∀ c, c < d.toLfp.N →
      ∀ t, t ∈ˢ d.toLfp.idx ψ ps c → ∀ x,
        x ∈ˢ SetTheory.app (d.toLfp.Φ ψ ps X c) t ↔
          ∃ j fs, d.toLfp.HFits ψ ps X t c j fs ∧ x = d.toLfp.inj ψ c j fs :=
    fun X _ _ _ _ ht x => LfpDatumS.holeOp_fibre (D := d.pre) X ht x
  have hacc : AccW (d.w ψ) d.k (d.toLfp.idx ψ ps) (d.toLfp.Φ ψ ps) :=
    (hfitAcc ψ ps hp).elim fun A hA => ⟨A, hA.1, hA.2.accTuple hfib⟩
  have heq := lfpTuple_eq (hacc.closed hmaps) hacc.mono hmaps hc
  show blockInj (d.w ψ) j fs ∈ˢ SetTheory.app (lfpTuple (d.w ψ) d.k (d.toLfp.idx ψ ps)
    (d.toLfp.Φ ψ ps) c) t
  rw [← heq]
  exact (hfib _ (lfpTuple_mem _ _ _ _) c hc t ht _).mpr ⟨j, fs, hf, rfl⟩

/-- **A former leaf lies in its type's value**, the function space over a telescope with the
parameters' fits and the indices into the block's universe. -/
theorem formerLeaf_mem {mm : Nat} (hmm : mm < d.k) (vals : List Nat) {T : TeleS V d.nP}
    (hT : TeleEq T (d.params (Level.assign d.lps vals))) :
    d.formerLeaf mm vals ∈ˢ piTele T fun ps =>
      piTele (d.ids mm (Level.assign d.lps vals) ps) fun _ =>
        (univ (d.w (Level.assign d.lps vals)) : V) := by
  rw [piTele_congr_tele hT fun _ _ => rfl]
  unfold formerLeaf
  exact lamTele_mem _
    (fun ps _ => LfpDatumS.holeVal_mem (D := d.toLfp) (Nat.le_refl _)
      (lfpTuple_mem _ _ _ _).toU hmm)
    fun _ _ => IsTy_piTele _ fun _ _ => IsTy_univ _

end BlockDataS

/-! ## The read datum's constructors -/

variable {M₀ : Name → List Nat → V} {names lps : List Name} {k nP : Nat} {resSort : Level}
  {nIdx : Nat → Nat} {formerTy : Nat → Expr} {u : Nat → (Name → Nat) → Nat}
  {nctors : Nat → Nat} {ctorName : Nat → Nat → Name} {nF : Nat → Nat → Nat}
  {crest : Nat → Nat → Expr} {idxArgs : Nat → Nat → List Expr}

/-- **A stored constructor type's value at the real model** (see the module docstring): the
parameters, then the fields with holes at the carrier, into the carrier's fibre at the result
indices. -/
theorem ofStored_ctorType_eval {env₀ : Env} {M : Name → List Nat → V} (hM₀ : AgreeOn env₀ M₀ M)
    (hloc : (BlockDataS.ofStored (V := V) M₀ names lps k nP resSort nIdx formerTy u nctors
      ctorName nF crest idxArgs).LvLocal) (hk : names.length = k) {ψ : Name → Nat}
    (hM : ∀ mm, mm < k → M (names.getD mm .anonymous) (lps.map ψ) =
      (BlockDataS.ofStored (V := V) M₀ names lps k nP resSort nIdx formerTy u nctors ctorName nF
        crest idxArgs).formerLeaf mm (lps.map ψ))
    {c j : Nat} (hc : c < k) {cty : Expr} (hfv : cty.hasFvar = false)
    (hs : (cty.stripPis nP).isSome = true)
    (hA : ConLeche.nestCanonCrest names (lps.map .param) nP cty = some (crest c j))
    (hsA : ((crest c j).stripPis (nF c j)).isSome = true) {ty : Expr}
    (hbody : piBody (nF c j) (crest c j) = Expr.mkAppN (.fvar (nP + c) ty) (idxArgs c j))
    (hAr : (crest c j).constsResolve env₀ = true)
    (hargs : ∀ a ∈ idxArgs c j, a.constsResolve env₀ = true) :
    let d := BlockDataS.ofStored (V := V) M₀ names lps k nP resSort nIdx formerTy u nctors
      ctorName nF crest idxArgs
    TeleEq (teleS M ψ nP cty) (d.params ψ) →
    (∀ ps, FitsS (d.params ψ) ps → ∀ fs : List V,
      FitsS (d.fields ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps))) fs →
      FitsS (d.ids c ψ ps) (d.resIdx ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps)) fs)) →
    evalS M ψ cty = piTele (d.params ψ) fun ps =>
      piTele (d.fields ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps))) fun fs =>
        SetTheory.app (d.toLfp.carrier ψ ps c) (ptAt (d.u c ψ)
          (mkTower (d.resIdx ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps)) fs))) := by
  intro d hpe hres
  show eval M ψ σ₀ ρ₀ cty = _
  rw [eval_piTele nP ρ₀ hs]
  refine piTele_congr_tele hpe fun ps hps => ?_
  have hp := hpe.fitsS_iff.mp hps
  have ho : eval M ψ σ₀ (pushList ps ρ₀) (piBody nP cty) = _ :=
    BlockDataS.override_eval (d := d) hloc hk hM hfv hs hA hp ρ₀
  rw [ho, eval_piTele (nF c j) ρ₀ hsA]
  obtain ⟨hT, hb⟩ := ofStored_ctor_reads (names := names) (lps := lps) (k := k)
    (resSort := resSort) (nIdx := nIdx) (formerTy := formerTy) (u := u) (nctors := nctors)
    (ctorName := ctorName) (nP := nP) hM₀ hAr hargs hbody ψ ps
    (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps)) hp.length_eq
  refine piTele_congr_tele hT fun fs hfs => ?_
  rw [hb fs, LfpDatumS.holes_getD (D := d.toLfp) hc]
  exact LfpDatumS.holeVal_app (hres ps hp fs (hT.fitsS_iff.mp hfs))

/-- **A constructor leaf lies in its stored type** at the real model, given the type's value
(`ofStored_ctorType_eval`) and the clause's obligations it reads. -/
theorem ofStored_ctorLeaf_mem {d : BlockDataS V} {c j : Nat} (hc : c < d.k) (hj : j < d.nctors c)
    (hidxOk : ∀ (ψ : Name → Nat) (ps : List V), FitsS (d.params ψ) ps →
      ∀ c, c < d.k → TeleIn (d.u c ψ) (d.ids c ψ ps))
    (hfitAcc : ∀ (ψ : Name → Nat) (ps : List V), FitsS (d.params ψ) ps →
      ∃ A, (d.w ψ ≠ 0 → A ∈ˢ (tg (d.w ψ) : V)) ∧ d.toLfp.FitAcc ψ ps A)
    (hresIdxFit : ∀ (ψ : Name → Nat) (ps : List V), FitsS (d.params ψ) ps →
      ∀ c, c < d.k → ∀ j, j < d.nctors c → ∀ fs : List V,
        FitsS (d.fields ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps))) fs →
        FitsS (d.ids c ψ ps) (d.resIdx ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps)) fs))
    (hfieldsOk : ∀ (ψ : Name → Nat) (ps : List V), FitsS (d.params ψ) ps → d.w ψ ≠ 0 →
      ∀ X, InTupleSpace (d.w ψ) d.k (d.toLfp.idx ψ ps) X → ∀ c, c < d.k → ∀ j, j < d.nctors c →
        TeleIn (d.w ψ) (d.fields ψ c j ps (d.toLfp.holes ψ ps X)))
    (vals : List Nat) :
    let ψ := Level.assign d.lps vals
    d.ctorLeaf c j vals ∈ˢ piTele (d.params ψ) fun ps =>
      piTele (d.fields ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps))) fun fs =>
        SetTheory.app (d.toLfp.carrier ψ ps c) (ptAt (d.u c ψ)
          (mkTower (d.resIdx ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps)) fs))) := by
  intro ψ
  have hcN : c < d.toLfp.N := hc
  have hIsTy : ∀ ps fs, FitsS (d.params ψ) ps →
      FitsS (d.fields ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps))) fs →
      IsTy (SetTheory.app (d.toLfp.carrier ψ ps c) (ptAt (d.u c ψ)
        (mkTower (d.resIdx ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps)) fs)))) :=
    fun ps fs hp hf => IsTy_of_mem_strictU (famSpace_app (lfpTuple_mem _ _ _ _ c hcN)
      (ptAt_mkTower_mem (hresIdxFit ψ ps hp c hc j hj fs hf)))
  unfold BlockDataS.ctorLeaf
  refine lamTele_mem _ (fun ps hp => lamTele_mem _ (fun fs hf => ?_) (hIsTy ps · hp))
    fun ps hp => IsTy_piTele _ fun fs hf => hIsTy ps fs hp hf
  have hr := hresIdxFit ψ ps hp c hc j hj fs hf
  refine BlockDataS.carrier_inj_mem hfitAcc hfieldsOk hp hc (ptAt_mkTower_mem hr)
    ⟨hj, hf, hr.length_eq, fun l hl => ?_⟩
  have h1 := projS_ptAt_mkTower (hidxOk ψ ps hp c hc) hr hl
  refine Eq.trans ?_ h1.symm
  have hl' : l < (d.resIdx ψ c j ps (d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps)) fs).length := by
    rw [hr.length_eq]; exact hl
  show (d.resIdx ψ c j ps _ fs).getD l empty = _
  erw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl']
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl']

/-- **A structure-like member's constructor telescope** at the real model (`CtorTeleS` of
`StructFamS.ofBlock`): a spine of the constructor's arity fits its stored type exactly where its
parameters fit the block's and its fields the fields with holes at the carrier. -/
theorem ofStored_ctorTele {env₀ : Env} {M : Name → List Nat → V} (hM₀ : AgreeOn env₀ M₀ M)
    (hloc : (BlockDataS.ofStored (V := V) M₀ names lps k nP resSort nIdx formerTy u nctors
      ctorName nF crest idxArgs).LvLocal) (hk : names.length = k) {ψ : Name → Nat}
    (hM : ∀ mm, mm < k → M (names.getD mm .anonymous) (lps.map ψ) =
      (BlockDataS.ofStored (V := V) M₀ names lps k nP resSort nIdx formerTy u nctors ctorName nF
        crest idxArgs).formerLeaf mm (lps.map ψ))
    {c j : Nat} {cty : Expr} (hfv : cty.hasFvar = false)
    (hs : (cty.stripPis (nP + nF c j)).isSome = true)
    (hA : ConLeche.nestCanonCrest names (lps.map .param) nP cty = some (crest c j))
    (hsA : ((crest c j).stripPis (nF c j)).isSome = true)
    (hAr : (crest c j).constsResolve env₀ = true) :
    let d := BlockDataS.ofStored (V := V) M₀ names lps k nP resSort nIdx formerTy u nctors
      ctorName nF crest idxArgs
    TeleEq (teleS M ψ nP cty) (d.params ψ) →
    ∀ ys : List V, ys.length = nP + nF c j →
      (FitsS (teleS M ψ ys.length cty) ys ↔
        FitsS (d.params ψ) (ys.take nP) ∧
          FitsS (d.fields ψ c j (ys.take nP)
            (d.toLfp.holes ψ (ys.take nP) (d.toLfp.carrier ψ (ys.take nP)))) (ys.drop nP)) := by
  intro d hpe ys hlen
  have hsP : (cty.stripPis nP).isSome = true := (stripPis_add_isSome nP (nF c j) hs).1
  rw [hlen, ← List.take_append_drop nP ys, teleS,
    fitsS_evalTele_add nP (nF c j) hsP (by simp [hlen]), List.take_append_drop]
  rw [show FitsS (evalTele M ψ σ₀ nP ρ₀ cty) (ys.take nP) ↔ FitsS (d.params ψ) (ys.take nP)
    from hpe.fitsS_iff]
  refine and_congr_right fun hp => ?_
  have ho : evalTele M ψ σ₀ (nF c j) (pushList (ys.take nP) ρ₀) (piBody nP cty) = _ :=
    BlockDataS.override_tele (d := d) hloc hk hM hfv hs hA hsA hp
  rw [ho, ← evalTele_congr_M hM₀ _ _ hAr]
  exact Iff.rfl

end ConLeche.Model
