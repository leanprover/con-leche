module

public import ConLeche.Model.Inductives.GenFitRun
public import ConLeche.Model.Inductives.GenRuleRowsRun
public import ConLeche.Model.Inductives.GenExtraRun
import ConLeche.Model.Env.CanonCrestS
import ConLeche.Model.Inductives.GenRecPins
import ConLeche.Verify.Inductives.TargetAuxFire

public section

/-!
# The fit and extra rows of the generated stage at the run (task NOTERM, Gen bulk phase 3, H7)

The `GenRuleInS` fields `fit2`, `extraT`, `extraU` (`GenFitRun.lean`'s generic rows at the run's
family `genGmS` and recursors' model `genRecMS`), with the two parameter rows they take:

* `genRun_clsPars` — the class's parameters at a prefix spine: as many as the datum's, the
  prefix's leading values at a member class (the plain firing), the pins read at the prefix at an
  outside class (`.nested`, `eval_abstractPrefix`);
* `genRun_parsRead` (`GenParsReadS`) and `genRun_parsCond` (`GenParsCondS`) from it;
* `genRun_fit2`, `genRun_extraT`, `genRun_extraU`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule TargetMajor BlockShape
  ClassGen ClassCtor ClassRead GenRecRun NestState consBlockRecsT recLps mkFEnv generatedRules
  ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]
variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-! ## 1. The class's parameters at a prefix spine -/

/-- **The class's parameters at a prefix spine `zs`** (of the rule prefix's length), at the
recursor's level assignment: as many as the datum's; at a plain rule the prefix's leading
values; at a nested rule its pins read at the prefix. -/
theorem genRun_clsPars
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hS : ∀ ψ, (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).Split}
    (hg : ConLeche.ClassGenScoped R.g)
    (hL : GenBlockLinkS mC R.g R.rd out.length DB)
    (hO : GenOutLinkS mC R.g R.rd out.length DB Dc mc cvc) (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) {us : List Level} (hus : us.length = cv.levelParams.length)
    {zs : List V} (hzl : zs.length = rP) :
    ((genClsS mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).ps
        ((out.map (·.1.name)).idxOf n) zs).length =
      ((genClsS mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).D
        ((out.map (·.1.name)).idxOf n)).nP ∧
    (RecRule.fire rl = .plain → ∀ i, i <
        ((genClsS mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).D
          ((out.map (·.1.name)).idxOf n)).nP →
      ((genClsS mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).ps
        ((out.map (·.1.name)).idxOf n) zs).getD i empty = zs.getD i empty ∧ i < rP) ∧
    (∀ lvls pins, RecRule.fire rl = .nested lvls pins → ∀ i, i <
        ((genClsS mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).D
          ((out.map (·.1.name)).idxOf n)).nP →
      ((genClsS mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).ps
        ((out.map (·.1.name)).idxOf n) zs).getD i empty =
      pinVal (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC)
        hS out pp) φ cv us pins i zs) ∧
    (RecRule.fire rl = .plain ∨ ∃ lvls pins, RecRule.fire rl = .nested lvls pins) := by
  obtain ⟨c, t, gty, hc, ht, hidx, -, hci, -, hM0, -⟩ := R.new_find hf hn
  obtain ⟨rfl, -, rfl, -, rfl⟩ : t.1 = cv ∧ pp.majorIdxAt c = mI ∧ pp.rulePrefixAt c = rP ∧
      recKExpected pp t.2.1 = isK ∧ generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 = rules := by
    injection hci with h1 h2 h3 h4 h5; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  rw [hidx]
  have hmaj : t.2.1 = genCi R.g R.rd c := hM0
  have hsp := genSpineS_of R hg (fun c _ => rfl) (hS := hS) φ hn hf
  rw [hidx] at hsp
  have hrPe : pp.rulePrefixAt c = R.g.pre.length := (hsp.2 us hus).1
  have hag : AgreeOn envC mC.M
      (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS out pp) :=
    agreeOn_recConsM (genRun_names_fresh R)
  have hRd := genClsReadS_run (ψ := Level.assign t.1.levelParams (lv φ us)) hg hL hO hc
  have hlenE : ((genClsS mC.M (Level.assign t.1.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).ps
      c zs).length = ((genClsS mC.M (Level.assign t.1.levelParams (lv φ us)) R.g R.rd DB Dc mc
        cvc).D c).nP := by
    rw [hRd.ps_eq zs (by rw [hzl, hrPe]), List.length_map, hRd.hlen]
  obtain ⟨i0, ctor, -, -, -, -, -, -, -, -, -, -, hfire, -⟩ := R.rule_at ht hrl
  rw [hmaj] at hfire
  refine ⟨hlenE, fun hpl i hi => ?_, fun lvls pins hnst i hi => ?_, ?_⟩
  rotate_left 2
  · cases hm : (genCi R.g R.rd c).member with
    | none => rw [hfire, hm]; exact Or.inr ⟨_, _, rfl⟩
    | some _ => rw [hfire, hm]; exact Or.inl rfl
  · cases hm : (genCi R.g R.rd c).member with
    | none =>
      rw [hfire, hm] at hpl
      simp [ConLeche.auxRuleFire] at hpl
    | some tm =>
      have hs : (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true := by
        simp only [genCi] at hm; rw [hm]; rfl
      obtain ⟨-, -, -, h4⟩ := genClsS_member (M := mC.M)
        (ψ := Level.assign t.1.levelParams (lv φ us)) (DB := DB) (Dc := Dc) (mc := mc)
        (cvc := cvc) hs
      have hi' := hi
      rw [← hlenE, h4] at hi'
      have hiz : i < zs.length := by simp at hi'; omega
      refine ⟨?_, by rw [← hzl]; exact hiz⟩
      rw [h4, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
        ite_eq_left_iff.mpr (fun h => absurd (by simp at hi'; omega) h)]
  · cases hm : (genCi R.g R.rd c).member with
    | some tm =>
      rw [hfire, hm] at hnst
      exact nomatch hnst
    | none =>
      obtain ⟨-, -, -, h4⟩ := genClsS_out (M := mC.M) (ψ := Level.assign t.1.levelParams (lv φ us))
        (DB := DB) (Dc := Dc) (mc := mc) (cvc := cvc) (g := R.g) (rd := R.rd) (c := c) hm
      have hnst' := hnst
      rw [hfire, hm] at hnst'
      simp only [ConLeche.auxRuleFire, ConLeche.RecRuleFire.nested.injEq] at hnst'
      obtain ⟨-, rfl⟩ := hnst'
      have hmt : t.2.1.member = none := by rw [hmaj]; exact hm
      obtain ⟨-, -, hpins, -⟩ := R.nestedRead ht hmt
      rw [hmaj] at hpins
      have hkd : i < (genCi R.g R.rd c).ds.length := by rw [hRd.hlen]; exact hi
      have hdk : (genCi R.g R.rd c).ds[i] ∈ (R.g.cls.getD (genClsOf R.rd c) default).ds :=
        List.getElem_mem _
      have hsc := hg.ds (genClsOf R.rd c) _ hdk
      have hpinE : ((genCi R.g R.rd c).ds.map (Expr.abstractPrefix (pp.rulePrefixAt c) 0)).getD i
          default = Expr.abstractPrefix (pp.rulePrefixAt c) 0 (genCi R.g R.rd c).ds[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hkd]; rfl
      obtain ⟨-, hpl1, hres1, -⟩ := hpins _ (List.mem_map_of_mem hdk)
      rw [h4, pinVal, hpinE, eval_instLevels_assign hus hpl1, ← eval_congr_M hag _ hres1,
        pushList_eq_instEList, eval_abstractPrefix _ 0 σ₀ ρ₀ _ hzl hsc.2
          (Expr.fvarsBelow_mono (by rw [hrPe]; exact (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1 ▸ Nat.le_add_right _ _)
            (Expr.WScoped.fvarsBelow hsc.1)),
        ← prefixVal_eq_setFs, List.getD_eq_getElem?_getD, List.getElem?_map,
        show (R.g.cls.getD (genClsOf R.rd c) default).ds[i]? = some (genCi R.g R.rd c).ds[i] from
          List.getElem?_eq_getElem hkd]
      rfl

omit [SetTheory V] in
/-- Two lists of one length agreeing at every position (read with a default) are equal. -/
theorem list_eq_of_getD {l₁ l₂ : List V} {d : V} (hl : l₁.length = l₂.length)
    (h : ∀ i, i < l₁.length → l₁.getD i d = l₂.getD i d) : l₁ = l₂ := by
  refine List.ext_getElem hl fun i h1 h2 => ?_
  have := h i h1
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this

/-! ## 2. The two parameter rows -/

/-- **`GenParsReadS` at the run**: the rule's parameters read at a fitting prefix are the
class's there. -/
theorem genRun_parsRead
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hS : ∀ ψ, (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).Split}
    (hg : ConLeche.ClassGenScoped R.g)
    (hL : GenBlockLinkS mC R.g R.rd out.length DB)
    (hO : GenOutLinkS mC R.g R.rd out.length DB Dc mc cvc) (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    GenParsReadS mC (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc
        hC) hS out pp) (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) φ cv rP rl
      ((out.map (·.1.name)).idxOf n) := by
  intro us hus cnP xs ps hcnP hxl _ hpr
  obtain ⟨hlen, hpl, hns, hfr⟩ := genRun_clsPars R mC hC (hS := hS) hg hL hO φ hn hf hrl hus hxl
  have hGC : (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC
      (Level.assign cv.levelParams (lv φ us))).C =
      genClsS mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc := rfl
  rw [hGC] at hcnP ⊢
  obtain ⟨hpsl, hpi⟩ := hpr
  refine list_eq_of_getD (d := empty) (by rw [hlen, hpsl, hcnP]) fun i hi => ?_
  rw [hlen] at hi
  have hpi' := hpi i (by rw [hcnP]; exact hi)
  rcases hfr with hp | ⟨lvls, pins, hp⟩
  · rw [hp] at hpi'
    rw [(hpl hp i hi).1]; exact hpi'.symm
  · rw [hp] at hpi'
    rw [hns lvls pins hp i hi]; exact hpi'.symm

/-- **`GenParsCondS` at the run**: (U)'s conditional comparisons make the fired parameters the
class's at the prefix wherever neither is the point. -/
theorem genRun_parsCond
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hS : ∀ ψ, (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).Split}
    (hg : ConLeche.ClassGenScoped R.g)
    (hL : GenBlockLinkS mC R.g R.rd out.length DB)
    (hO : GenOutLinkS mC R.g R.rd out.length DB Dc mc cvc) (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    GenParsCondS mC (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc
        hC) hS out pp) (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) φ cv mI
      rP rl ((out.map (·.1.name)).idxOf n) := by
  intro us hus cnP usj xs ys hcnP hxl hplain hnested hpt i hi h1 h2
  have hsp := genSpineS_of R hg (fun c _ => rfl) (hS := hS) φ hn hf
  have hrPmI : rP ≤ mI := by
    rw [hsp.1, (hsp.2 us hus).1]; exact Nat.le_add_right _ _
  have hzl : (xs.take rP).length = rP := by rw [List.length_take, hxl]; omega
  obtain ⟨hlen, hpl, hns, hfr⟩ :=
    genRun_clsPars R mC hC (hS := hS) hg hL hO φ hn hf hrl hus hzl
  have hGC : (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC
      (Level.assign cv.levelParams (lv φ us))).C =
      genClsS mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc := rfl
  rw [hGC] at hcnP h2 ⊢
  have hiN : i < ((genClsS mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc
      cvc).D ((out.map (·.1.name)).idxOf n)).nP := by rw [← hcnP]; exact hi
  have hiP : i < ((genClsS mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc
      cvc).ps ((out.map (·.1.name)).idxOf n) (xs.take rP)).length := by rw [hlen]; exact hiN
  -- both sides read in range
  have hiy : i < ys.length := by
    rcases Nat.lt_or_ge i ys.length with h | hge
    · exact h
    · exfalso; apply h1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
  have hyE : (ys.take cnP).getD i pt = ys.getD i empty := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left_iff.mpr (fun h => absurd hi h),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiy]; rfl
  have hcE : ((genClsS mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).ps
      ((out.map (·.1.name)).idxOf n) (xs.take rP)).getD i pt =
      ((genClsS mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).ps
      ((out.map (·.1.name)).idxOf n) (xs.take rP)).getD i empty := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiP, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hiP]; rfl
  rw [hyE] at h1 ⊢
  rw [hcE] at h2 ⊢
  rcases hfr with hp | ⟨lvls, pins, hp⟩
  · obtain ⟨hv, hir⟩ := hpl hp i hiN
    have hix : i < xs.length := by omega
    have hxE : (xs.take rP).getD i empty = xs.getD i empty := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left_iff.mpr (fun h => absurd hir h)]; rfl
    rw [hv, hxE] at h2 ⊢
    exact hplain hp hpt i hi (by omega) h1 h2
  · rw [hns lvls pins hp i hiN] at h2 ⊢
    exact hnested lvls pins hp hpt i hi h1 h2

/-! ## 3. The fit and extra rows at the run -/

/-- **`GenRuleInS.fit2` at the run** (`genFit2_of`). -/
theorem genRun_fit2
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    (hS : ∀ ψ, (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).Split)
    (hg : ConLeche.ClassGenScoped R.g)
    (hL : GenBlockLinkS mC R.g R.rd out.length DB) (hM : GenMemCtorsS envC R.g R.rd out.length DB)
    (hO : GenOutLinkS mC R.g R.rd out.length DB Dc mc cvc)
    (hown : ∀ ψ c, c < out.length → LfpOwn envC ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (hsub : GenLpsSubS pp DB) (hres : ∀ D ∈ mC.lfpBlocks, LfpResIdxS envC mC.M D)
    (hpb : ∀ ψ c, c < out.length →
      LfpCtorParsBackS envC mC.M ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    GenFit2DecLS (consBlockRecsT pp 0 out envC)
      (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS out pp)
      (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) φ cv mI rP rl
      ((out.map (·.1.name)).idxOf n) := by
  have hc : (out.map (·.1.name)).idxOf n < out.length := (genRun_new_rows R hf hn).2.1
  have hag : AgreeOn envC mC.M
      (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS out pp) :=
    agreeOn_recConsM (genRun_names_fresh R)
  have hext := envExtS_genRec R mC.wf
  have hRd := fun ψ => genClsReadS_run (ψ := ψ) hg hL hO hc
  have hsp := genSpineS_of R hg (fun c _ => rfl) (hS := hS) φ hn hf
  refine genFit2_of mC hag hext hc (genRun_ctorId R mC hC hL hM hO hn hf hrl)
    (genRun_levels R mC hO hn hf hrl) (genRun_lvAt R mC hC hL hM hO hown hsub φ hn hf hrl)
    (fun ψ => (hRd ψ).hD) (fun ψ => (hown ψ _ hc).ctorConcl) (fun ψ => hpb ψ _ hc)
    (fun ψ => hres _ (hRd ψ).hD)
    (fun _ _ => trivial) (fun ψ => ?_) (genRun_parsRead R mC hC (hS := hS) hg hL hO φ hn hf hrl)
  have hsu := hsp.2 (cv.levelParams.map fun _ => .zero) (by simp)
  rw [hsp.1, hsu.1]
  show ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D _).nIdx ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).m _)
    = genNT R.g R.rd _ - R.g.pre.length
  rw [← (hRd ψ).hidx, genNT, genNIdx]; simp [genCi]

/-- **`GenRuleInS.extraT` at the run** (`genExtraT_of`). -/
theorem genRun_extraT (hwf : ConLeche.EnvWF (consBlockRecsT pp 0 out envC))
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    (hS : ∀ ψ, (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).Split)
    (hg : ConLeche.ClassGenScoped R.g)
    (hL : GenBlockLinkS mC R.g R.rd out.length DB) (hM : GenMemCtorsS envC R.g R.rd out.length DB)
    (hO : GenOutLinkS mC R.g R.rd out.length DB Dc mc cvc)
    (hown : ∀ ψ c, c < out.length → LfpOwn envC ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (hsub : GenLpsSubS pp DB) (hres : ∀ D ∈ mC.lfpBlocks, LfpResIdxS envC mC.M D)
    (hpb : ∀ ψ c, c < out.length →
      LfpCtorParsBackS envC mC.M ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    GenExtraTS (consBlockRecsT pp 0 out envC)
      (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS out pp)
      φ cv mI rP rl := by
  have hc : (out.map (·.1.name)).idxOf n < out.length := (genRun_new_rows R hf hn).2.1
  have hag : AgreeOn envC mC.M
      (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS out pp) :=
    agreeOn_recConsM (genRun_names_fresh R)
  have hext := envExtS_genRec R mC.wf
  have hRd := fun ψ => genClsReadS_run (ψ := ψ) hg hL hO hc
  have hsp := genSpineS_of R hg (fun c _ => rfl) (hS := hS) φ hn hf
  have hLv := genLv_of (genRun_levels R mC hO hn hf hrl)
    (genRun_lvAt R mC hC hL hM hO hown hsub φ hn hf hrl)
  have hnz := genNZS_of hwf hS hc hsp (genRun_ctorId R mC hC hL hM hO hn hf hrl)
    (fun ψ => (LfpOkS.transport mC.wf hag (fun n ci hf _ => hext.find n ci hf)
      (mC.lfp_ok _ (hRd ψ).hD)).2.2.1) hLv.2
  exact genExtraT_of mC hag hext hS hc hsp hnz (genRun_ctorId R mC hC hL hM hO hn hf hrl)
    (genRun_levels R mC hO hn hf hrl) (genRun_lvAt R mC hC hL hM hO hown hsub φ hn hf hrl)
    (fun ψ => (hRd ψ).hD) (fun ψ => (hown ψ _ hc).ctorConcl) (fun ψ => hpb ψ _ hc)
    (fun ψ => hres _ (hRd ψ).hD)

/-- **`GenRuleInS.extraU` at the run** (`genExtraU_of`). -/
theorem genRun_extraU
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    (hS : ∀ ψ, (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).Split)
    (hg : ConLeche.ClassGenScoped R.g)
    (hL : GenBlockLinkS mC R.g R.rd out.length DB) (hM : GenMemCtorsS envC R.g R.rd out.length DB)
    (hO : GenOutLinkS mC R.g R.rd out.length DB Dc mc cvc)
    (hown : ∀ ψ c, c < out.length → LfpOwn envC ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (hsub : GenLpsSubS pp DB) (hres : ∀ D ∈ mC.lfpBlocks, LfpResIdxS envC mC.M D)
    (hpb : ∀ ψ c, c < out.length →
      LfpCtorParsBackS envC mC.M ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    GenExtraUS (consBlockRecsT pp 0 out envC)
      (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS out pp)
      φ cv mI rP rl := by
  have hc : (out.map (·.1.name)).idxOf n < out.length := (genRun_new_rows R hf hn).2.1
  have hag : AgreeOn envC mC.M
      (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS out pp) :=
    agreeOn_recConsM (genRun_names_fresh R)
  have hext := envExtS_genRec R mC.wf
  have hRd := fun ψ => genClsReadS_run (ψ := ψ) hg hL hO hc
  have hsp := genSpineS_of R hg (fun c _ => rfl) (hS := hS) φ hn hf
  exact genExtraU_of mC hag hext hS hc hsp (genRun_ctorId R mC hC hL hM hO hn hf hrl)
    (genRun_levels R mC hO hn hf hrl) (genRun_lvAt R mC hC hL hM hO hown hsub φ hn hf hrl)
    (fun ψ => (hRd ψ).hD) (fun ψ => (hown ψ _ hc).ctorConcl) (fun ψ => hpb ψ _ hc)
    (fun ψ => hres _ (hRd ψ).hD) (genRun_parsCond R mC hC (hS := hS) hg hL hO φ hn hf hrl)

end ConLeche.Model
