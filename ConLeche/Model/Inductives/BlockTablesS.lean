module

public import ConLeche.Model.Inductives.BlockInstallS
import ConLeche.Model.Inductives.BlockEvalKitS
public import ConLeche.Model.Inductives.StructBodyS
import ConLeche.Model.RulesS.OpenKit
import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Verify.Inductives.NfMemberFree
import ConLeche.Verify.PropWhen
import ConLeche.Verify.LooseBVar
import ConLeche.SetModel.IdxTuple
import ConLeche.SetModel.PiTeleSort
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# The projection tables of a block's structure-like members (task NOTERM, L5 Block install,
sub-lane T)

`Model/Inductives/BlockStageTables.lean` and the `stageFixTable` part of
`Model/Inductives/FixKit.lean` on values: every table `blockTables p₁ p₁.members = some Q`
reads off a structure-like member (one constructor, no index) extends the tower projection law
(`TowerOkS`) at every model agreeing with the real model at the constructors' environment, through
`TowerOkS.pushTable`, `towerTableLawS_of`, `towerEntryLawS_of` and `StructFamS.ofBlock`
(`StructTowerS.lean`):

* **the constructor's telescope** (`CtorTeleS`) is `ofStored_ctorTele` (the override law) at the
  use's level values (`teleS_instLevels_assign`);
* **the typing law's body above `Prop`** is `structEntry_hpos`;
* **at `Prop`, under the use's guard** (`structEntry_hzero`): the guard says every field the
  projected one's type reads is a proof (`TowerGuardAtS`: a sort not literally `Prop` bounds the
  fields by the block's, `hfieldsZ`; otherwise the rows of the official `infer_proj` put the
  read fields in `Prop`), so the body at the point reads as at the fields of any fit — the
  fields it does not read (`structUsedLater`) are not read (`eval_congr_loose`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal IndCaps BlockShape MemberShape
  ProjTable ProjEntry σ₀ ρ₀ pureOps)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Telescopes at a use's levels -/

/-- **A stored telescope at a use's levels** is the telescope at the positional assignment. -/
theorem teleS_instLevels_assign {M : Name → List Nat → V} {φ : Name → Nat} {ps : List Name}
    {us : List Level} (hlen : us.length = ps.length) {e : Expr}
    (hps : e.allLevelParamsDefined ps = true) (n : Nat) :
    teleS M φ n (e.instantiateLevelParams ps us) = teleS M (Level.assign ps (lv φ us)) n e := by
  unfold teleS
  rw [evalTele_instLevels]
  exact evalTele_congr_φ (fun p hp => (assign_map_eval φ ps us hlen p hp).symm) n ρ₀ hps

theorem array_getD_toList (a : Array Expr) (i : Nat) (d : Expr) :
    a.getD i d = a.toList.getD i d := by
  simp only [Array.getD, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  split
  · next h => rw [Array.getElem?_eq_getElem h]; rfl
  · next h => rw [Array.getElem?_eq_none (by omega)]; rfl

theorem preFields_pt (i : Nat) : preFields i (pt : V) = List.replicate i pt := by
  apply List.ext_getElem (by simp [preFields_length])
  intro j h1 h2
  simp [preFields, field_pt]

/-! ## The typing law at `Prop` -/

/-- **The typing law's body at `Prop`** (`StructFamS.typing`'s `hzero`): at a fit whose fields
the projected field's type reads are the point, the body at the point is a graded type holding
it. -/
theorem structEntry_hzero {M : Name → List Nat → V} {φ : Name → Nat} (F : StructFamS V)
    {T : Name} {cty : Expr} {lps : List Name} {us : List Level} {bodies : Array Expr}
    (hb : ConLeche.structProjBodies T F.nP F.nF cty = some bodies)
    (hcl : cty.looseBVarsBounded 0 = true) (hsc : (cty.stripPis (F.nP + F.nF)).isSome = true)
    (hC : CtorTeleS F M φ (cty.instantiateLevelParams lps us))
    (hwd : WellDenoted M φ σ₀ ρ₀ (cty.instantiateLevelParams lps us)) {i : Nat} (hi : i < F.nF)
    (ts fs : List V) (hp : FitsS F.pars ts) (hfs : FitsS (F.fields ts) fs)
    (hpt : ∀ j, j ≤ i → (j = i ∨ ConLeche.structUsedLater cty F.nP j = true) →
      fs.getD j pt = pt) :
    WellDenotedTy M φ σ₀ (pushList (ts ++ [pt]) ρ₀)
        ((bodies.toList.getD i default).instantiateLevelParams lps us) ∧
      (pt : V) ∈ˢ eval M φ σ₀ (pushList (ts ++ [pt]) ρ₀)
        ((bodies.toList.getD i default).instantiateLevelParams lps us) := by
  have hts : ts.length = F.nP := hp.length_eq
  have hlf : fs.length = F.nF := hfs.length_eq
  have hfit := (hC (ts ++ fs) (by simp [hts, hlf])).mpr (by
    rw [List.take_left' hts, List.drop_left' hts]; exact ⟨hp, hfs⟩)
  rw [show (ts ++ fs).length = F.nP + F.nF by simp [hts, hlf], teleS, evalTele_instLevels] at hfit
  rw [WD_instLevels] at hwd
  obtain ⟨hev, hwdiff⟩ := eval_structProjBody (M := M) (φ := Level.substFn φ lps us) (σ := σ₀) hb
    hcl hi hts (pt : V)
  obtain ⟨⟨hd, hty⟩, hm⟩ := evalTele_fit_dom (F.nP + F.nF) hwd hfit (F.nP + i) (by omega)
  have htake : (ts ++ fs).take (F.nP + i) = ts ++ fs.take i := by
    rw [List.take_append, hts, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  rw [htake] at hd hty hm
  -- the body at the point reads as at the fit's fields
  have hcongr : ∀ b, (piDom (F.nP + i) cty).hasLooseBVar b = true →
      pushList (ts ++ fs.take i) ρ₀ b = pushList (ts ++ preFields i (pt : V)) ρ₀ b := by
    intro b hb'
    rw [pushList_append, pushList_append]
    by_cases hbi : b < i
    · have hl1 : (fs.take i).length = i := by simp [hlf]; omega
      have hl2 : (preFields i (pt : V)).length = i := preFields_length i pt
      rw [pushList_lt _ _ b (by omega), pushList_lt _ _ b (by omega), preFields_pt]
      have hj : i - 1 - b < i := by omega
      have hr1 : (fs.take i).reverse.getD b empty = fs.getD (i - 1 - b) pt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega), hl1,
          List.getElem?_take_of_lt hj, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i - 1 - b < fs.length by omega)]
        rfl
      rw [hr1, List.reverse_replicate]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, show b < i from hbi,
        ↓reduceIte, Option.getD_some]
      by_cases hu : ConLeche.structUsedLater cty F.nP (i - 1 - b) = true
      · rw [← List.getD_eq_getElem?_getD, hpt _ (by omega) (Or.inr hu)]
      · exfalso
        -- the rest after the field does not read it
        have hsome : (cty.stripPis (F.nP + (i - 1 - b) + 1)).isSome = true :=
          RulesS.stripPis_mono hsc (by omega)
        obtain ⟨⟨bs, rest⟩, hst⟩ := Option.isSome_iff_exists.mp hsome
        have hrest : rest.hasLooseBVar 0 = false := by
          unfold ConLeche.structUsedLater at hu
          rw [hst] at hu
          have hu' : rest.hasLooseBVarB 0 = false := by simpa using hu
          rwa [ConLeche.Expr.hasLooseBVarB_eq] at hu'
        have hrb : rest = piBody (F.nP + (i - 1 - b) + 1) cty := stripPis_snd_eq_piBody _ hst
        have hsr : (rest.stripPis (b + 1)).isSome = true := by
          rw [hrb]
          exact (stripPis_add_isSome (F.nP + (i - 1 - b) + 1) (b + 1)
            (RulesS.stripPis_mono hsc (by omega))).2
        have h0 := piDom_hasLooseBVar b hsr hrest
        rw [Nat.zero_add, hrb, piDom_piBody,
          show F.nP + (i - 1 - b) + 1 + b = F.nP + i by omega] at h0
        rw [h0] at hb'; exact nomatch hb'
    · have hl1 : (fs.take i).length = i := by rw [List.length_take]; omega
      rw [pushList_ge _ _ b (by omega), pushList_ge _ _ b (by rw [preFields_length]; omega), hl1,
        preFields_length]
  have hd' := (WD_congr_loose _ hcongr).mp hd
  have he' := eval_congr_loose (M := M) (φ := Level.substFn φ lps us) (σ := σ₀) _ hcongr
  have hfi : (ts ++ fs).getD (F.nP + i) empty = (pt : V) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hts,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    have := hpt i (Nat.le_refl _) (Or.inl rfl)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this ⊢
    exact this
  rw [hfi] at hm
  rw [WellDenotedTy, WD_instLevels, eval_instLevels]
  refine ⟨⟨(hwdiff fun j _ => FieldOk_pt _).mpr hd', by rw [hev, ← he']; exact hty⟩, ?_⟩
  rw [hev, ← he']; exact hm

end ConLeche.Model
