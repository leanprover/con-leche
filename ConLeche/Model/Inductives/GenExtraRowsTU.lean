module

public import ConLeche.Model.Inductives.GenRuleDec
public import ConLeche.Model.Inductives.GenExtraRows
import ConLeche.Semantics.EvalGen

public section

/-!
# The constructor-injection row and the class rows (T), (U), K (task NOTERM, L5 Gen bulk F16)

The rows of the rule decoding (`GenRuleDec.lean`) and of the ι case split (`GenRecExtra.lean`)
that read a fired constructor spine at its class:

* `GenCtorFit` — the fired constructor spine's reading at its class (the rule's constructor
  is the class's `j`-th, read in the constructors' model at the class's levels, its parameters
  fitting the class's and its fields the class's field telescope at the carrier);
  `genCtorInj_of` — F13's `GenCtorInj` from it (the clause's `ctor` law at a hole fit built
  from `resIdxFit`);
* `genDeclTele_of` — F13's `GenDeclTele` from the declared telescope's `TeleEq` with the
  class's fields (`declared_reads` through `genCls_declared_member`/`genCls_declared_out`);
* `genExtraTS_of` — (T) from the class rows: the fired application, no point, is the injection of
  a hole fit at the class's parameters (`carrier_case`), which `mkInj` identifies with the
  rule's constructor at the fields, so the class's own spine at the comparand levels gives the
  same application (`GenCtorBack`: the constructor's own fit at the class's parameters);
* `genKWit_of` — the K witness from the K target's class shape (`GenKShapeS`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq towerSet mkTower ptAt projS ptAt_mkTower_mem
  ptAt_pos ptAt_zero projS_pt projS_mkTower)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ClassGen ClassRead ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

section Inj

variable {Mc : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}
  {Gm : (Name → Nat) → GenFam V Mc K nT}

/-- **A hole fit at the carrier from a fit of the fields** (`fit_of_fields` at any parameters):
fields fitting component `m`'s constructor `j`'s field telescope at the carrier's holes hole-fit
it at the tuple of their result indices, an index of the component. -/
theorem LfpClause.hfits_of_fields {D : LfpDatum V} (hcl : LfpClause Mc D) {ψ : Name → Nat}
    {ps : List V} (hp : FitsS (D.params ψ) ps) {m j : Nat} (hm : m < D.N) (hj : j < D.nctors m)
    {fs : List V} (hfs : FitsS (D.fields ψ m j ps (D.holes ψ ps (D.carrier ψ ps))) fs) :
    D.HFits ψ ps (D.carrier ψ ps)
        (ptAt (D.u m ψ) (mkTower (D.resIdx ψ m j ps (D.holes ψ ps (D.carrier ψ ps)) fs))) m j fs ∧
      ptAt (D.u m ψ) (mkTower (D.resIdx ψ m j ps (D.holes ψ ps (D.carrier ψ ps)) fs))
        ∈ˢ D.idx ψ ps m := by
  have hri := hcl.resIdxFit ψ ps hp m hm j hj fs hfs
  refine ⟨⟨hj, hfs, hri.length_eq, fun l hl' => ?_⟩, ptAt_mkTower_mem hri⟩
  have hlen := hri.length_eq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  by_cases hu : D.u m ψ = 0
  · have h0 : TeleIn 0 (D.ids m ψ ps) := by
      have := hcl.idxOk ψ ps hp m hm; rw [← hu]; exact this
    rw [hu, ptAt_zero, projS_pt]
    exact TgtCls.eq_pt_of_fitsS_teleIn_zero h0 hri _ (List.getElem_mem _)
  · rw [ptAt_pos hu, projS_mkTower]

/-- **The fired constructor spine read at its class**: the rule's constructor is the class's
`j`-th constructor, the recursors' model reads it as the constructors' model at the class's
levels, its parameters (the spine's first `cnP` values) fit the class's parameter telescope and
its fields the class's field telescope at the carrier there.  The constructor's own reading at
its class (`ctor_reads_carrier` at its own parameters, and the level row `GenLv`); the block
install's. -/
@[expose] def GenCtorFit (M' : Name → List Nat → V) (env₃ : Env) (g : ClassGen) (rd : ClassRead)
    (Gm : (Name → Nat) → GenFam V Mc K nT) (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat)
    (rl : RecRule) (c : Nat) : Prop :=
  RuleSpine env₃ M' φ cv mI rP rl fun us usj _ ys cnP =>
    ∀ j, (g.ctors.getD (genClsOf rd c) [])[j]? = some (genCtorAt g rd c j) →
      RecRule.ctor rl = (genCtorAt g rd c j).cv.name →
      j < (Gm (Level.assign cv.levelParams (lv φ us))).C.nCt c ∧
      M' (RecRule.ctor rl) (lv φ usj) =
        Mc (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).ctorName
            ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j)
          (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps.map
            ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)) ∧
      FitsS (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).params
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)) (ys.take cnP) ∧
      FitsS (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).fields
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j (ys.take cnP)
          (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).holes
            ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c) (ys.take cnP)
            (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).carrier
              ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c) (ys.take cnP))))
        (ys.drop cnP)

/-- **F13's `GenCtorInj` from the constructor's reading**: the clause's `ctor` law at the
hole fit the fields make at the carrier (`hfits_of_fields`). -/
theorem genCtorInj_of {M' : Name → List Nat → V} {env₃ : Env} {g : ClassGen} {rd : ClassRead}
    {φ : Name → Nat} {cv : ConstantVal} {mI rP : Nat} {rl : RecRule} {c : Nat} (hc : c < K)
    (h : GenCtorFit M' env₃ g rd Gm φ cv mI rP rl c) :
    GenCtorInj M' env₃ g rd Gm φ cv mI rP rl c := by
  intro us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp hpin hfit hfitj j hxj hnm
  obtain ⟨hj, hM, hp, hfs⟩ :=
    h us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp hpin hfit hfitj j hxj hnm
  have hok := (Gm (Level.assign cv.levelParams (lv φ us))).ok
  have hcl := hok.cl c hc
  obtain ⟨hhf, hti⟩ := hcl.hfits_of_fields hp (hok.lt_N hc) hj hfs
  refine ⟨hj, hfs.length_eq, ?_⟩
  have hct := hcl.ctor _ (hok.lt_N hc) j _ _ _ _ hp hti hhf
  have hys : appList (Mc (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).ctorName
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j)
        (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps.map
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c))) ys =
      appList (Mc (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).ctorName
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j)
        (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps.map
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c))) (ys.take cnP ++ ys.drop cnP) := by
    rw [List.take_append_drop]
  rw [ctorApp, hM, hys, hct]; rfl

end Inj

/-! ## The declared telescope -/

section Decl

variable {Mc : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}
  {Gm : (Name → Nat) → GenFam V Mc K nT}

/-- **F13's `GenDeclTele` from the declared telescope's reading**: where the declared field
telescope at the prefix is `TeleEq` to the class's field telescope at the carrier (F4's
`genCls_declared_member`/`genCls_declared_out`, moved to the recursors' model by
`evalTele_congr_M`), fields fitting one fit the other. -/
theorem genDeclTele_of {M' : Name → List Nat → V} {g : ClassGen} {rd : ClassRead} {rP c : Nat}
    (hTE : ∀ (ψ : Name → Nat) (pre : List V) (j : Nat),
      (g.ctors.getD (genClsOf rd c) [])[j]? = some (genCtorAt g rd c j) →
      (Gm ψ).C.Live pre c → pre.length = rP →
      ∃ h : ((Gm ψ).C.D c).nF ((Gm ψ).C.m c) j = (genCtorAt g rd c j).nF,
        TeleEq (h ▸ ((Gm ψ).C.D c).fields ((Gm ψ).C.ψ c) ((Gm ψ).C.m c) j ((Gm ψ).C.ps c pre)
            (((Gm ψ).C.D c).holes ((Gm ψ).C.ψ c) ((Gm ψ).C.ps c pre)
              (((Gm ψ).C.D c).carrier ((Gm ψ).C.ψ c) ((Gm ψ).C.ps c pre))))
          (evalTele M' ψ (setFs σ₀ 0 pre) (genCtorAt g rd c j).nF ρ₀ (genCtorAt g rd c j).tyD)) :
    GenDeclTele M' g rd Gm rP c := by
  intro ψ pre j hxj _ hl hpl fs hfs
  obtain ⟨h, hT⟩ := hTE ψ pre j hxj hl hpl
  refine hT.fitsS_iff.mp ((FitsS_of_heq h (by first | exact eqRec_heq _ _ | exact cast_heq _ _ | simp) fs).mp hfs)

end Decl

/-! ## (T) -/

section T

variable {Mc : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}
  {Gm : (Name → Nat) → GenFam V Mc K nT}

/-- **The rule's constructor, read at any levels and at its class's frame**: the rule's
constructor is component `m`'s `j`-th constructor of the class's datum `D` (`hD`), and
(a) any fitting application of it at levels `usj` is the injection at the assignment of
`usj`'s values of its fields, its parameters fitting there (the constructor's reading at its
own parameters, `ctor_reads_carrier`, and the clause's `ctor`); (b) at the class's frame
`ps` (the class's parameters at a live prefix) and the comparand levels, fields fitting the
class's field telescope at the carrier make a fitting, spine-ok constructor spine `ps ++ fs`
(LfpCtorReadsS's parameter clause and `ctor_reads_carrier`). -/
@[expose] def GenCtorBack (M' : Name → List Nat → V) (env₃ : Env)
    (Gm : (Name → Nat) → GenFam V Mc K nT) (φ : Name → Nat) (cv : ConstantVal) (rP : Nat)
    (rl : RecRule) (c : Nat) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env₃.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
  ∃ j, j < (Gm (Level.assign cv.levelParams (lv φ us))).C.nCt c ∧
    (∀ usj : List Level, usj.length = cvj.levelParams.length → ∀ ys : List V,
      ys.length = cnP + RecRule.nfields rl →
      FitsS (teleS M' φ ys.length (cvj.type.instantiateLevelParams cvj.levelParams usj)) ys →
      SpineOk (M' (RecRule.ctor rl) (lv φ usj)) ys →
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).w
          (Level.assign ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps (lv φ usj)) ≠ 0 ∧
      (ys.drop cnP).length = ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nF
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j ∧
      ctorApp M' φ rl usj ys =
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).inj
          (Level.assign ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps (lv φ usj))
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j (ys.drop cnP)) ∧
    ∀ pre : List V, (Gm (Level.assign cv.levelParams (lv φ us))).C.Live pre c →
    ∀ fs : List V,
      FitsS (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).fields
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c pre)
          (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).holes
            ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)
            ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c pre)
            (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).carrier
              ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)
              ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c pre)))) fs →
      ∃ usj' : List Level, usj'.length = cvj.levelParams.length ∧
        Level.substFn φ cvj.levelParams usj' =
          Level.substFn φ cvj.levelParams (cmpLevels rl cnP cv cvj rP us) ∧
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c pre).length = cnP ∧
        let ys' := (Gm (Level.assign cv.levelParams (lv φ us))).C.ps c pre ++ fs
        FitsS (teleS M' φ ys'.length (cvj.type.instantiateLevelParams cvj.levelParams usj')) ys' ∧
        SpineOk (M' (RecRule.ctor rl) (lv φ usj')) ys' ∧
        ctorApp M' φ rl usj' ys' =
          (Gm (Level.assign cv.levelParams (lv φ us))).C.injX c j fs

/-- **(T) from the class's rows**: a fitting constructor application landing as the major of a
fitting recursor spine, no point, at a family never `Prop` (`GenNZ`: the class's width is
nonzero), is the injection of a hole fit at the class's parameters (`carrier_case`), which
`mkInj` (both widths nonzero, `injFrame`) identifies with the rule's constructor at the spine's
fields; the class's own spine at the comparand levels (`GenCtorBack` (b)) has the same value. -/
theorem genExtraTS_of {M' : Name → List Nat → V} {env₃ : Env} (hS : ∀ ψ, (Gm ψ).Split)
    {φ : Name → Nat} {cv : ConstantVal} {mI rP c : Nat} {rl : RecRule} (hc : c < K)
    (hsp : GenSpine M' Gm φ cv mI rP c) (hnz : GenNZ env₃ M' Gm φ cv mI rP rl c)
    (hb : GenCtorBack M' env₃ Gm φ cv rP rl c) :
    GenExtraT env₃ M' φ cv mI rP rl := by
  intro us hus cvj cnP cnF iT hfj hnzj usj husj xs ys hxl hyl hfit hfitj hspj hne
  obtain ⟨j, hj, hown, hback⟩ := hb us hus cvj cnP cnF iT hfj
  obtain ⟨hwj, hfl, happ⟩ := hown usj husj ys hyl hfitj hspj
  have hw := hnz us hus cvj cnP cnF iT hfj hnzj xs _ hxl hfit
  obtain ⟨hl, -, hti, hx⟩ := genMajor_of_split hS hc hsp hus hfit
  have hok := (Gm (Level.assign cv.levelParams (lv φ us))).ok
  have hcl := hok.cl c hc
  obtain ⟨j', fs', hf', heq⟩ :=
    hcl.carrier_case hl.2 (hok.lt_N hc) (TgtCls.idx_of_mem_Is hti) hx
  -- the two injections at one assignment
  rw [happ, hcl.injFrame _ _ hwj hw] at heq
  obtain ⟨rfl, hfs⟩ := hcl.mkInj _ hw _ (hok.lt_N hc) j (ys.drop cnP) j' fs' hj hf'.1 hfl
    hf'.2.1.length_eq heq
  rw [← hfs] at hf'
  obtain ⟨usj', hl', hsub', hpl, hfit', hsp', happ'⟩ := hback (xs.take rP) hl _ hf'.2.1
  have hlen : ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c (xs.take rP) ++
      ys.drop cnP).length = ys.length := by
    rw [List.length_append, hpl, List.length_drop, hyl]; omega
  refine ⟨usj', _, hl', hsub', hlen, ?_, hfit', hsp', ?_⟩
  · rw [List.drop_left' hpl]
  · rw [happ', happ, hcl.injFrame _ _ hwj hw]; rfl

end T

end ConLeche.Model
