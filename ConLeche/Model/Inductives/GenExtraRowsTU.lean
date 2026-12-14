module

public import ConLeche.Model.Inductives.GenRuleDec
public import ConLeche.Model.Inductives.GenExtraRows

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

end Decl

/-! ## (T) -/

section T

variable {Mc : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}
  {Gm : (Name → Nat) → GenFam V Mc K nT}

end T

end ConLeche.Model
