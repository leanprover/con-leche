module

public import ConLeche.Model.Inductives.BlockRep

public section

/-!
# A uniform block's leaves as tagged sums, on values (task NOTERM, L5 Sum)

The value half of `Model/Inductives/SumKit.lean` and `Semantics/Tower/SumTower.lean`: the
constructor list over an indexed family, whose carrier fibre is the tagged sum of the
constructors' tuple towers (`sumBodyAV`, `caseAVAt`, `sumMkAV`, the fibre fold `hfold` that
`stageCtorGen`/`ctorsLoopAt` consume).  On values the fibre is the block's hole operator
(`LfpDatum.holeOp`, `sumSet`/`towerSetQ`), and what the old kit proved by reading the spelled
leaves is read off the set leaves of `BlockRep.lean` at the level values `vals` directly (no
level locality needed, `ψ = Level.assign lps vals`):

* **the former applied off a fit is junk** (`formerLeaf_fit`): a nonempty value that is not the
  point sits at a parameter fit;
* **the former's fold** (`formerLeaf_mem_iff`): at fitting parameters and indices its members
  are the tagged injections `blockInj w j fs` of the hole fits at the carrier (the old `hfold`
  with `sumSet_elim`/`sumFibre`, both directions);
* **the constructor's fold** (`ctorLeaf_app'`, the old `sumMkAV_fold`) and **its squash**
  (`ctorLeaf_zero`, `sumMkAV_zero`: at `Prop` the leaf is the point).
-/

namespace ConLeche.Model
open ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
open ConLeche (Name Level)

universe w

variable {V : Type w} [SetTheory V]

namespace BlockData

variable {d : BlockData V}

/-- **The former applied off a parameter fit is junk.** -/
theorem formerLeaf_fit {mm : Nat} {vals : List Nat} {ts : List V} {x : V}
    (hlen : ts.length = d.nP) (hne : appList (d.formerLeaf mm vals) ts ≠ pt)
    (hx : x ∈ˢ appList (d.formerLeaf mm vals) ts) :
    FitsS (d.params (Level.assign d.lps vals)) ts := by
  unfold formerLeaf formerLeafAt at hne hx
  rcases appList_lamTele_full (d.params _) _ (vs := ts) hlen with ⟨hf, -⟩ | ⟨-, he | he⟩
  · exact hf
  · rw [he] at hx; exact absurd hx (not_mem_empty _)
  · exact absurd he hne

/-- **The former's fold**: at fitting parameters and indices, the members of the former's
value are the injections of the hole fits at the carrier. -/
theorem formerLeaf_mem_iff {M : Name → List Nat → V} (hcl : LfpClause M d.toLfp) {mm : Nat}
    (hmm : mm < d.k) (vals : List Nat) {ps is : List V}
    (hp : FitsS (d.params (Level.assign d.lps vals)) ps)
    (hi : FitsS (d.ids mm (Level.assign d.lps vals) ps) is) (x : V) :
    x ∈ˢ appList (d.formerLeaf mm vals) (ps ++ is) ↔
      ∃ j fs, d.toLfp.HFits (Level.assign d.lps vals) ps
          (d.toLfp.carrier (Level.assign d.lps vals) ps)
          (ptAt (d.u mm (Level.assign d.lps vals)) (mkTower is)) mm j fs ∧
        x = blockInj (d.w (Level.assign d.lps vals)) j fs := by
  unfold formerLeaf formerLeafAt
  generalize Level.assign d.lps vals = ψ at hp hi ⊢
  have hc : mm < d.toLfp.N := hmm
  have ht : ptAt (d.u mm ψ) (mkTower is) ∈ˢ d.toLfp.idx ψ ps mm := ptAt_mkTower_mem hi
  rw [appList_append, appList_lamTele _ hp, appList_lamTele _ hi]
  exact ⟨fun hx => hcl.carrier_case hp hc ht hx,
    fun ⟨j, fs, hf, hx⟩ => hx ▸ hcl.inj_mem hp hc ht hf⟩

/-- **The constructor's fold**: at fitting parameters and fields with holes at the carrier, the
constructor's value is its tagged injection. -/
theorem ctorLeaf_app' {c j : Nat} {vals : List Nat} {ps fs : List V}
    (hp : FitsS (d.params (Level.assign d.lps vals)) ps)
    (hf : FitsS (d.fields (Level.assign d.lps vals) c j ps
      (d.toLfp.holes (Level.assign d.lps vals) ps (d.toLfp.carrier (Level.assign d.lps vals) ps)))
      fs) :
    appList (d.ctorLeaf c j vals) (ps ++ fs) = blockInj (d.w (Level.assign d.lps vals)) j fs := by
  unfold ctorLeaf ctorLeafAt
  rw [appList_append, appList_lamTele _ hp]
  exact appList_lamTele _ hf

/-- **At `Prop` a constructor's leaf is the point.** -/
theorem ctorLeaf_zero {c j : Nat} {vals : List Nat} (hw : d.w (Level.assign d.lps vals) = 0) :
    d.ctorLeaf c j vals = (pt : V) := by
  unfold ctorLeaf ctorLeafAt
  exact lamTele_eq_pt_of _ fun _ _ => lamTele_eq_pt_of _ fun fs _ => by
    rw [hw]; exact blockInj_zero j fs

end BlockData

end ConLeche.Model
