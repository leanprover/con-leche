module

public import ConLeche.Model.Inductives.GenFitRun
public import ConLeche.Model.Inductives.GenRuleRowsRun
public import ConLeche.Model.Inductives.GenExtraRun
import ConLeche.Model.Env.CanonCrest
import ConLeche.Model.Inductives.BlockRead
import ConLeche.Model.Inductives.GenRecPins
import ConLeche.Verify.Inductives.TargetAuxFire

public section

/-!
# The fit and extra rows of the generated stage at the run (task NOTERM, Gen bulk phase 3, H7)

The `GenRuleIn` fields `fit2`, `extraT`, `extraU` (`GenFitRun.lean`'s generic rows at the run's
family `genGm` and recursors' model `genRecMS`), with the two parameter rows they take:

* `genRun_clsPars` — the class's parameters at a prefix spine: as many as the datum's, the
  prefix's leading values at a member class (the plain firing), the pins read at the prefix at an
  outside class (`.nested`, `eval_abstractPrefix`);
* `genRun_parsRead` (`GenParsRead`) and `genRun_parsCond` (`GenParsCond`) from it;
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
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    {hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).Split}
    (hg : ConLeche.ClassGenScoped R.g)
    (hL : GenBlockLink mC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc) (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) {us : List Level} (hus : us.length = cv.levelParams.length)
    {zs : List V} (hzl : zs.length = rP) :
    ((genCls mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).ps
        ((out.map (·.1.name)).idxOf n) zs).length =
      ((genCls mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).D
        ((out.map (·.1.name)).idxOf n)).nP ∧
    (RecRule.fire rl = .plain → ∀ i, i <
        ((genCls mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).D
          ((out.map (·.1.name)).idxOf n)).nP →
      ((genCls mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).ps
        ((out.map (·.1.name)).idxOf n) zs).getD i empty = zs.getD i empty ∧ i < rP) ∧
    (∀ lvls pins, RecRule.fire rl = .nested lvls pins → ∀ i, i <
        ((genCls mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).D
          ((out.map (·.1.name)).idxOf n)).nP →
      ((genCls mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).ps
        ((out.map (·.1.name)).idxOf n) zs).getD i empty =
      pinVal (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef)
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
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS out
        pp) :=
    agreeOn_recConsM (genRun_names_fresh R)
  have hRd := genClsReadS_run (ψ := Level.assign t.1.levelParams (lv φ us)) hg hL hO hc
  have hlenE : ((genCls mC.M (Level.assign t.1.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).ps
      c zs).length = ((genCls mC.M (Level.assign t.1.levelParams (lv φ us)) R.g R.rd DB Dc mc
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

/-- The recorded converse parameter clause (`LfpCtorPars`, in `LfpOk`) gives the form the rows
take (`LfpCtorParsBack`, with the parameter binders shown). -/
theorem lfpCtorParsBackS_of {env : Env} {M : Name → List Nat → V} {D : LfpDatum V}
    (h : LfpCtorPars env M D) : LfpCtorParsBack env M D :=
  fun c hc j hj cv iT hf ψ ps _ hp => h c hc j hj cv iT hf ψ ps hp

/-! ## 2. The two parameter rows -/

/-- **`GenParsRead` at the run**: the rule's parameters read at a fitting prefix are the
class's there. -/
theorem genRun_parsRead
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    {hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).Split}
    (hg : ConLeche.ClassGenScoped R.g)
    (hL : GenBlockLink mC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc) (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    GenParsRead mC (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc
        hC hCdef) hS out pp)
      (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) φ cv rP rl
      ((out.map (·.1.name)).idxOf n) := by
  intro us hus cnP xs ps hcnP hxl _ hpr
  obtain ⟨hlen, hpl, hns, hfr⟩ := genRun_clsPars R mC hC (hS := hS) hg hL hO φ hn hf hrl hus hxl
  have hGC : (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef
      (Level.assign cv.levelParams (lv φ us))).C =
      genCls mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc := rfl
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

/-- **`GenParsCond` at the run**: (U)'s conditional comparisons make the fired parameters the
class's at the prefix wherever neither is the point. -/
theorem genRun_parsCond
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    {hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).Split}
    (hg : ConLeche.ClassGenScoped R.g)
    (hL : GenBlockLink mC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc) (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    GenParsCond mC (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc
        hC hCdef) hS out pp)
      (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) φ cv mI
      rP rl ((out.map (·.1.name)).idxOf n) := by
  intro us hus cnP usj xs ys hcnP hxl hplain hnested hpt i hi h1 h2
  have hsp := genSpineS_of R hg (fun c _ => rfl) (hS := hS) φ hn hf
  have hrPmI : rP ≤ mI := by
    rw [hsp.1, (hsp.2 us hus).1]; exact Nat.le_add_right _ _
  have hzl : (xs.take rP).length = rP := by rw [List.length_take, hxl]; omega
  obtain ⟨hlen, hpl, hns, hfr⟩ :=
    genRun_clsPars R mC hC (hS := hS) hg hL hO φ hn hf hrl hus hzl
  have hGC : (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef
      (Level.assign cv.levelParams (lv φ us))).C =
      genCls mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc := rfl
  rw [hGC] at hcnP h2 ⊢
  have hiN : i < ((genCls mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc
      cvc).D ((out.map (·.1.name)).idxOf n)).nP := by rw [← hcnP]; exact hi
  have hiP : i < ((genCls mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc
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
  have hcE : ((genCls mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).ps
      ((out.map (·.1.name)).idxOf n) (xs.take rP)).getD i pt =
      ((genCls mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).ps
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

/-- **`GenRuleIn.fit2` at the run** (`genFit2_of`). -/
theorem genRun_fit2
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    (hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).Split)
    (hg : ConLeche.ClassGenScoped R.g)
    (hL : GenBlockLink mC R.g R.rd out.length DB) (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hown : ∀ ψ c, c < out.length → LfpOwn envC ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (hsub : GenLpsSub pp DB)
    (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    GenFit2DecL (consBlockRecsT pp 0 out envC)
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS out
        pp)
      (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) φ cv mI rP rl
      ((out.map (·.1.name)).idxOf n) := by
  have hc : (out.map (·.1.name)).idxOf n < out.length := (genRun_new_rows R hf hn).2.1
  have hag : AgreeOn envC mC.M
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS out
        pp) :=
    agreeOn_recConsM (genRun_names_fresh R)
  have hext := envExtS_genRec R mC.wf
  have hRd := fun ψ => genClsReadS_run (ψ := ψ) hg hL hO hc
  have hsp := genSpineS_of R hg (fun c _ => rfl) (hS := hS) φ hn hf
  refine genFit2_of mC hag hext hc (genRun_ctorId R mC hC hL hM hO hn hf hrl)
    (genRun_levels R mC hO hn hf hrl) (genRun_lvAt R mC hC (hCdef := hCdef) hL hM hO hown hsub φ
      hn hf hrl)
    (fun ψ => (hRd ψ).hD) (fun ψ => (hown ψ _ hc).ctorConcl) (fun ψ => lfpCtorParsBackS_of ((mC.lfp_ok _ (hRd ψ).hD).2.2.2.2.2.1))
    (fun ψ => (mC.lfp_ok _ (hRd ψ).hD).2.2.2.2.2.2)
    (fun _ _ => trivial) (fun ψ => ?_) (genRun_parsRead R mC hC (hS := hS) hg hL hO φ hn hf hrl)
  have hsu := hsp.2 (cv.levelParams.map fun _ => .zero) (by simp)
  rw [hsp.1, hsu.1]
  show ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D _).nIdx ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m _)
    = genNT R.g R.rd _ - R.g.pre.length
  rw [← (hRd ψ).hidx, genNT, genNIdx]; simp [genCi]

/-- **`GenRuleIn.extraT` at the run** (`genExtraT_of`). -/
theorem genRun_extraT (hwf : ConLeche.EnvWF (consBlockRecsT pp 0 out envC))
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    (hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).Split)
    (hg : ConLeche.ClassGenScoped R.g)
    (hL : GenBlockLink mC R.g R.rd out.length DB) (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hown : ∀ ψ c, c < out.length → LfpOwn envC ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (hsub : GenLpsSub pp DB)
    (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    GenExtraT (consBlockRecsT pp 0 out envC)
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS out
        pp)
      φ cv mI rP rl := by
  have hc : (out.map (·.1.name)).idxOf n < out.length := (genRun_new_rows R hf hn).2.1
  have hag : AgreeOn envC mC.M
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS out
        pp) :=
    agreeOn_recConsM (genRun_names_fresh R)
  have hext := envExtS_genRec R mC.wf
  have hRd := fun ψ => genClsReadS_run (ψ := ψ) hg hL hO hc
  have hsp := genSpineS_of R hg (fun c _ => rfl) (hS := hS) φ hn hf
  have hLv := genLv_of (genRun_levels R mC hO hn hf hrl)
    (genRun_lvAt R mC hC (hCdef := hCdef) hL hM hO hown hsub φ hn hf hrl)
  have hnz := genNZS_of hwf hS hc hsp (genRun_ctorId R mC hC hL hM hO hn hf hrl)
    (fun ψ => (LfpOk.transport mC.wf hag (fun n ci hf _ => hext.find n ci hf)
      (mC.lfp_ok _ (hRd ψ).hD)).2.2.1) hLv.2
  exact genExtraT_of mC hag hext hS hc hsp hnz (genRun_ctorId R mC hC hL hM hO hn hf hrl)
    (genRun_levels R mC hO hn hf hrl)
    (genRun_lvAt R mC hC (hCdef := hCdef) hL hM hO hown hsub φ hn hf hrl)
    (fun ψ => (hRd ψ).hD) (fun ψ => (hown ψ _ hc).ctorConcl) (fun ψ => lfpCtorParsBackS_of ((mC.lfp_ok _ (hRd ψ).hD).2.2.2.2.2.1))
    (fun ψ => (mC.lfp_ok _ (hRd ψ).hD).2.2.2.2.2.2)

/-- **`GenRuleIn.extraU` at the run** (`genExtraU_of`). -/
theorem genRun_extraU
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    (hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).Split)
    (hg : ConLeche.ClassGenScoped R.g)
    (hL : GenBlockLink mC R.g R.rd out.length DB) (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hown : ∀ ψ c, c < out.length → LfpOwn envC ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (hsub : GenLpsSub pp DB)
    (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    GenExtraU (consBlockRecsT pp 0 out envC)
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS out
        pp)
      φ cv mI rP rl := by
  have hc : (out.map (·.1.name)).idxOf n < out.length := (genRun_new_rows R hf hn).2.1
  have hag : AgreeOn envC mC.M
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS out
        pp) :=
    agreeOn_recConsM (genRun_names_fresh R)
  have hext := envExtS_genRec R mC.wf
  have hRd := fun ψ => genClsReadS_run (ψ := ψ) hg hL hO hc
  have hsp := genSpineS_of R hg (fun c _ => rfl) (hS := hS) φ hn hf
  exact genExtraU_of mC hag hext hS hc hsp (genRun_ctorId R mC hC hL hM hO hn hf hrl)
    (genRun_levels R mC hO hn hf hrl)
    (genRun_lvAt R mC hC (hCdef := hCdef) hL hM hO hown hsub φ hn hf hrl)
    (fun ψ => (hRd ψ).hD) (fun ψ => (hown ψ _ hc).ctorConcl) (fun ψ => lfpCtorParsBackS_of ((mC.lfp_ok _ (hRd ψ).hD).2.2.2.2.2.1))
    (fun ψ => (mC.lfp_ok _ (hRd ψ).hD).2.2.2.2.2.2) (genRun_parsCond R mC hC (hS := hS) hg hL hO φ hn hf hrl)

/-! ## 4. The parameters' fit (`fit1`) -/

section Fit1

variable {envC env : Env} (mC : EnvModel V envC) {M' : Name → List Nat → V} {K : Nat}
  {nT : Nat → Nat} {Gm : (Name → Nat) → GenFam V mC.M K nT}

/-- **`GenFit1` from the class's liveness at a fitting prefix**: the rule's parameters are the
class's at the prefix (`GenParsRead`), which fit the datum's parameters there (`hlive`), hence
the constructor's parameter binders (`ctorPars_forward`). -/
theorem genFit1_of (hag : AgreeOn envC mC.M M') (hext : EnvExtS envC env)
    {φ : Name → Nat} {cv : ConstantVal} {rP c : Nat} {rl : RecRule}
    (hid : GenCtorId env Gm rl c) (hlev : RecRuleLevels env rl)
    (hlvAt : GenLvAt env Gm φ cv rP rl c)
    (hD : ∀ ψ, (Gm ψ).C.D c ∈ mC.lfpBlocks) (hcc : ∀ ψ, CtorConcl envC ((Gm ψ).C.D c))
    (hps : GenParsRead mC M' Gm φ cv rP rl c)
    (hlive : ∀ us : List Level, us.length = cv.levelParams.length → ∀ xs : List V,
      xs.length = rP →
      FitsS (teleS M' φ rP (cv.type.instantiateLevelParams cv.levelParams us)) xs →
      FitsS (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).params
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c))
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c xs)) :
    GenFit1 env M' φ cv rP rl := by
  intro us hus cvj cnP cnF iT hfj usj husj hsub xs ps hxl hxs hpr
  obtain ⟨j, hj, hname, -, -, hm⟩ := hid (Level.assign cv.levelParams (lv φ us))
  obtain ⟨-, -, -, ⟨-, hrdC⟩, -⟩ := mC.lfp_ok _ (hD (Level.assign cv.levelParams (lv φ us)))
  obtain ⟨cv₁, iT₁, hf₁, -, -, -⟩ := hrdC _ hm j hj
  have hfE := hext.find _ _ hf₁
  rw [← hname, hfj] at hfE
  obtain ⟨h1, h2, h3, h4⟩ : cvj = cv₁ ∧ cnP = _ ∧ cnF = _ ∧ iT = iT₁ := by
    injection hfE with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  subst h1 h2 h3 h4
  have hlvj := (genLv_of hlev hlvAt).1 us hus _ _ _ _ hfj usj husj hsub
  have hpsE := hps us hus _ xs ps rfl hxl hxs hpr
  have hp := hlive us hus xs hxl hxs
  rw [hpsE] at hp
  obtain ⟨cv2, nPc, nF, iT2, hf2, bs, args, hstrip, -⟩ := hcc _ _ hm j hj
  rw [hf₁] at hf2
  obtain ⟨h1, h2, -, -⟩ : cv2 = cvj ∧ nPc = _ ∧ nF = _ ∧ iT2 = iT := by
    injection hf2 with h; injection h with h1 h2 h3 h4
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
  subst h1 h2
  have hsP := (stripPis_add_isSome _ _ (e := cv2.type) (by rw [hstrip]; rfl)).1
  have hfw := ctorPars_forward mC (hD _) hm hj hf₁ hsP husj hlvj hp
  have hTV : (cv2.type.instantiateLevelParams cv2.levelParams usj).constsResolve envC = true := by
    have := constsResolve_storedType mC.wf hf₁ usj
    simpa [ConstantInfo.toConstantVal] using this
  have hpl := hpr.1
  simp only [teleS] at hfw ⊢
  rw [hpl, ← evalTele_congr_M hag _ ρ₀ hTV]
  exact hfw

end Fit1

/-- **Every member class is live at every fitting prefix** (the classes' parameters fit their
data's there; no field and no major needed) — the premise `genRun_fit1` takes: the prefix's
first `nP` binders are the canonical parameters, which open the first member's telescope, the
datum's parameter telescope by its `LfpReads` (the block install's link).  An outside class's
rule goes by the stored type's inference instead (`genRun_fit1_out`, `GenOutFit1.lean`). -/
@[expose] def GenParamsLive (mC : EnvModel V envC) (g : ClassGen) (rd : ClassRead) (K : Nat)
    (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat) (cvc : Nat → ConstantVal) :
    Prop :=
  ∀ (ψ : Name → Nat) (xs : List V), FitsS (openTele mC.M ψ ρ₀ σ₀ 0 g.pre) xs →
    ∀ c, c < K → (genCi g rd c).member.isSome = true → FitsS (((genCls mC.M ψ g rd DB Dc mc cvc).D c).params
      ((genCls mC.M ψ g rd DB Dc mc cvc).ψ c)) ((genCls mC.M ψ g rd DB Dc mc cvc).ps c xs)

/-- **A fitting rule prefix of a new recursor is a fitting generator prefix** (at the
recursor's level assignment and the constructors' model). -/
theorem genRun_prefixFit
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    {hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).Split}
    (hg : ConLeche.ClassGenScoped R.g) (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {us : List Level} (hus : us.length = cv.levelParams.length) {xs : List V}
    (hxs : FitsS (teleS (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc
      cvc hC hCdef) hS out pp) φ rP (cv.type.instantiateLevelParams cv.levelParams us)) xs) :
    FitsS (openTele mC.M (Level.assign cv.levelParams (lv φ us)) ρ₀ σ₀ 0 R.g.pre) xs := by
  obtain ⟨hmem, hlt, -, -, t, hget, hcv, hok, hgen⟩ := genRun_new_rows R hf hn
  have hgt : out.getD ((out.map (·.1.name)).idxOf n) default = t := by
    rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
  have hcvt : cv = t.1 := hcv
  have hty : cv.type = genRunTys out ((out.map (·.1.name)).idxOf n) := by rw [genRunTys, hgt, hcvt]
  have hT : ConLeche.classGenRecTy R.g (genClsOf R.rd ((out.map (·.1.name)).idxOf n)) = some (genRunTys out ((out.map (·.1.name)).idxOf n)) := by
    rw [genRunTys, hgt]; exact hgen
  have hag : AgreeOn envC mC.M
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS out
        pp) :=
    agreeOn_recConsM (genRun_names_fresh R)
  have hok' := ConLeche.classConstOk_inv hok
  have hres : (genRunTys out ((out.map (·.1.name)).idxOf n)).constsResolve envC = true := by
    rw [← hty, hcvt]; exact hok'.2.2.2.2.2.1
  have hlps : (genRunTys out ((out.map (·.1.name)).idxOf n)).allLevelParamsDefined cv.levelParams = true := by
    rw [← hty, hcvt]; exact hok'.2.2.2.2.1
  have hsp := genSpineS_of R hg (fun c _ => rfl) (hS := hS) φ hn hf
  have hrP : rP = R.g.pre.length := (hsp.2 us hus).1
  obtain ⟨s', hs', -⟩ := genRun_motive R (c := ((out.map (·.1.name)).idxOf n)) (by simpa [ConLeche.tgtRs] using hlt)
  have hmot := (genMot_of hg hs').1
  unfold teleS at hxs
  rw [hty, evalTele_instLevels_assign hus _ ρ₀ hlps, ← evalTele_congr_M hag _ ρ₀ hres] at hxs
  obtain ⟨ifs, maj, -, -, hTe, -, -⟩ := ConLeche.classGenRecTy_spec hg hT
  obtain ⟨ifs', maj', hmaj, -, -, -, -⟩ := evalTele_classGenRecTy (M := mC.M)
    (φ := Level.assign cv.levelParams (lv φ us)) hg hT hmot σ₀ ρ₀
  have hmaj2 := (ConLeche.classGenRecTy_spec hg hT)
  obtain ⟨ifs2, maj2, hmaj2', -, hTe2, -, -⟩ := hmaj2
  rw [hmaj] at hmaj2'
  obtain ⟨rfl, rfl⟩ : ifs' = ifs2 ∧ maj' = maj2 := by
    injection hmaj2' with h; injection h with h1 h2; exact ⟨h1, h2⟩
  have hok2 := closeOk_classGenRecTy hg hmaj hmot
  have e := evalTele_closeTelescope_prefix (M := mC.M) (φ := Level.assign cv.levelParams (lv φ us))
    ρ₀ (σ := σ₀) (bs := R.g.pre) (cs := ifs'.map R.g.binder ++ [maj']) (by
      rw [← List.append_assoc]; exact hok2)
  rw [hrP, hTe2, List.append_assoc, e] at hxs
  exact hxs

/-- **`GenRuleIn.fit1` at the run, at a member class** (`genFit1_of`, the member classes live at
every fitting prefix: `GenParamsLive`). -/
theorem genRun_fit1
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    (hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).Split)
    (hg : ConLeche.ClassGenScoped R.g)
    (hL : GenBlockLink mC R.g R.rd out.length DB) (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hown : ∀ ψ c, c < out.length → LfpOwn envC ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (hsub : GenLpsSub pp DB)
    (hlive : GenParamsLive mC R.g R.rd out.length DB Dc mc cvc)
    (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules)
    (hmem : (genCi R.g R.rd ((out.map (·.1.name)).idxOf n)).member.isSome = true) :
    GenFit1 (consBlockRecsT pp 0 out envC)
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS out
        pp)
      φ cv rP rl := by
  have hc : (out.map (·.1.name)).idxOf n < out.length := (genRun_new_rows R hf hn).2.1
  have hag : AgreeOn envC mC.M
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS out
        pp) :=
    agreeOn_recConsM (genRun_names_fresh R)
  have hext := envExtS_genRec R mC.wf
  have hRd := fun ψ => genClsReadS_run (ψ := ψ) hg hL hO hc
  refine genFit1_of mC hag hext (genRun_ctorId R mC hC hL hM hO hn hf hrl)
    (genRun_levels R mC hO hn hf hrl)
    (genRun_lvAt R mC hC (hCdef := hCdef) hL hM hO hown hsub φ hn hf hrl)
    (fun ψ => (hRd ψ).hD) (fun ψ => (hown ψ _ hc).ctorConcl)
    (genRun_parsRead R mC hC (hS := hS) hg hL hO φ hn hf hrl) fun us hus xs _ hxs =>
      hlive _ xs (genRun_prefixFit R mC hC (hS := hS) hg φ hn hf hus hxs) _ hc hmem

/-! ## 5. The K witness (`kwit`) -/

section KWit

variable {envC env : Env} (mC : EnvModel V envC) {M' : Name → List Nat → V} {K : Nat}
  {nT : Nat → Nat} {Gm : (Name → Nat) → GenFam V mC.M K nT}

/-- **The fired parameters agree with the class's at the prefix** (`ParamsAgree` at the class's
own parameter spine). -/
@[expose] def GenParsAgree (M' : Name → List Nat → V) (Gm : (Name → Nat) → GenFam V mC.M K nT)
    (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) (c : Nat) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length → ∀ (cnP : Nat) (usj : List Level)
    (xs : List V), cnP = ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP →
    xs.length = mI →
    ParamsAgree M' φ cv us rl usj xs
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c (xs.take rP)) cnP mI rP

/-- **The K witness from the class's one fieldless constructor**: at a class whose datum member
has at most one constructor, without fields (`hK`), a fitting recursor spine's major is (the
class's carrier's case analysis, `carrier_case`) the injection of that constructor at no fields,
which the class's own constructor spine at the comparand levels (`ctorSpine_forward`) computes;
its stored conclusion's index arguments are the recursor's indices (`ctorSpine_class` +
`LfpResIdx`, the decoding's tuple read back by `eq_of_projS_tupOf`). -/
theorem genKWit_of (hag : AgreeOn envC mC.M M') (hext : EnvExtS envC env)
    (hS : ∀ ψ, (Gm ψ).Split) {φ : Name → Nat} {cv : ConstantVal} {mI rP c : Nat}
    {rl : RecRule} (hc : c < K) (hsp : GenSpine M' Gm φ cv mI rP c)
    (hid : GenCtorId env Gm rl c) (hlev : RecRuleLevels env rl)
    (hlvAt : GenLvAt env Gm φ cv rP rl c)
    (hD : ∀ ψ, (Gm ψ).C.D c ∈ mC.lfpBlocks) (hcc : ∀ ψ, CtorConcl envC ((Gm ψ).C.D c))
    (hpb : ∀ ψ, LfpCtorParsBack envC mC.M ((Gm ψ).C.D c))
    (hres : ∀ ψ, LfpResIdx envC mC.M ((Gm ψ).C.D c))
    (hnI : ∀ ψ, ((Gm ψ).C.D c).nIdx ((Gm ψ).C.m c) = mI - rP)
    (hK : ∀ ψ, ((Gm ψ).C.D c).nctors ((Gm ψ).C.m c) ≤ 1 ∧
      ∀ j, j < ((Gm ψ).C.D c).nctors ((Gm ψ).C.m c) → ((Gm ψ).C.D c).nF ((Gm ψ).C.m c) j = 0)
    (hpa : GenParsAgree mC M' Gm φ cv mI rP rl c) :
    GenKWit env M' φ cv mI rP rl := by
  intro us hus xs a hxl hfit
  obtain ⟨hl, his, hti, ha⟩ := genMajor_of_split hS hc hsp hus hfit
  generalize hψ : Level.assign cv.levelParams (lv φ us) = ψ at hl his hti ha
  obtain ⟨j, hj, hname, hnf, -, hm⟩ := hid ψ
  obtain ⟨hcl0, -, -, ⟨-, hrdC⟩, -⟩ := mC.lfp_ok _ (hD ψ)
  obtain ⟨cv₁, iT₁, hf₁, -, -, -⟩ := hrdC _ hm j hj
  have hfj := hext.find _ _ hf₁
  rw [← hname] at hfj
  -- the comparand levels
  have hcl := (Gm ψ).ok.cl c hc
  have hlenU : (cmpLevels rl ((Gm ψ).C.D c).nP cv cv₁ rP us).length = cv₁.levelParams.length := by
    rw [cmpLevels, ConLeche.recFireComparands_fst_length]; exact hlev _ _ _ _ hfj
  have hlv := (genLv_of hlev hlvAt).1 us hus _ _ _ _ hfj _ hlenU rfl
  rw [hψ] at hlv
  obtain ⟨hlpsj, hndj, -⟩ := hlvAt us hus _ _ _ _ hfj
  rw [hψ] at hlpsj
  have hnd : ((Gm ψ).C.D c).lps.Nodup := by rw [← hlpsj]; exact hndj
  -- the major's case analysis
  have hp : FitsS (((Gm ψ).C.D c).params ((Gm ψ).C.ψ c)) ((Gm ψ).C.ps c (xs.take rP)) := hl.2
  obtain ⟨j', fs', hHF, rfl⟩ := hcl.carrier_case hp ((Gm ψ).ok.lt_N hc)
    (TgtCls.idx_of_mem_Is hti) ha
  have hjj : j' = j := by
    have h1 : j < ((Gm ψ).C.D c).nctors ((Gm ψ).C.m c) := hj
    have h2 := hHF.1
    have h3 := (hK ψ).1
    omega
  rw [hjj] at hHF
  obtain ⟨-, hfs, hrl, hrp⟩ := hHF
  have hnF0 := (hK ψ).2 j hj
  have hfs0 : fs' = [] := List.eq_nil_of_length_eq_zero (by rw [hfs.length_eq, hnF0])
  -- the constructor's spine at the class's parameters
  obtain ⟨hfitM, hspM, hval⟩ := ctorSpine_forward mC (hD ψ) hm hj hf₁ (hcc ψ) hlenU hlv hp hfs
  have hTV : (cv₁.type.instantiateLevelParams cv₁.levelParams
      (cmpLevels rl ((Gm ψ).C.D c).nP cv cv₁ rP us)).constsResolve envC = true := by
    have := constsResolve_storedType mC.wf hf₁ (cmpLevels rl ((Gm ψ).C.D c).nP cv cv₁ rP us)
    simpa [ConstantInfo.toConstantVal] using this
  have hcs : (envC.find? (((Gm ψ).C.D c).ctorName ((Gm ψ).C.m c) j)).isSome = true := by
    rw [hf₁]; rfl
  have hMc : M' (RecRule.ctor rl) = mC.M (((Gm ψ).C.D c).ctorName ((Gm ψ).C.m c) j) := by
    rw [hname]; exact (hag _ hcs).symm
  have hpl : ((Gm ψ).C.ps c (xs.take rP)).length = ((Gm ψ).C.D c).nP := hp.length_eq
  have hfl : fs'.length = ((Gm ψ).C.D c).nF ((Gm ψ).C.m c) j := hfs.length_eq
  refine ⟨cv₁, _, _, iT₁, cmpLevels rl ((Gm ψ).C.D c).nP cv cv₁ rP us,
    (Gm ψ).C.ps c (xs.take rP) ++ fs', hfj, ?_, ?_, hlenU, rfl, ?_, fun _ => ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, hpl, hfl, hnf _ _ _ _ hfj]
  · rw [List.drop_left' hpl]; exact hfs0
  · show SpineOk (M' (RecRule.ctor rl) _) _
    rw [hMc]; exact hspM
  · -- the index pin
    have hfit' : FitsS (teleS mC.M φ ((Gm ψ).C.ps c (xs.take rP) ++ fs').length
        (cv₁.type.instantiateLevelParams cv₁.levelParams
          (cmpLevels rl ((Gm ψ).C.D c).nP cv cv₁ rP us))) ((Gm ψ).C.ps c (xs.take rP) ++ fs') :=
      hfitM
    obtain ⟨-, -, -, args, hpbody, hal, hargs⟩ := ctorSpine_class mC (hD ψ) hm hj hf₁ (hcc ψ)
      (hpb ψ) (hres ψ) hnd hlenU hlv (by rw [List.length_append, hpl, hfl]) hfit'
    simp only [List.take_left' hpl, List.drop_left' hpl] at hargs
    have hri := hcl.resIdxFit _ _ hp _ ((Gm ψ).ok.lt_N hc) j hj fs' hfs
    have hrE := TgtCls.eq_of_projS_tupOf (Gm ψ).ok hc hl his hri hrp
    refine ((iotaIndexPinS_iff hag hTV _ _ _ _ _ _).1).mp
      ⟨.const (((Gm ψ).C.D c).member ((Gm ψ).C.m c))
        (cmpLevels rl ((Gm ψ).C.D c).nP cv cv₁ rP us), args, hpbody, Or.inr ?_, fun i hi => ?_⟩
    · rw [hal, hnI ψ]
    · have hx : xs.getD (rP + i) empty = (xs.drop rP).getD i empty := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [hx, ← hrE, ← hargs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_drop]
      have hia : ((Gm ψ).C.D c).nP + i < args.length := by
        rw [hal, hnI ψ]; omega
      rw [List.getElem?_eq_getElem hia]; rfl
  · simp only [teleS] at hfitM ⊢
    rw [← evalTele_congr_M hag _ ρ₀ hTV]; exact hfitM
  · have := hpa us hus _ (cmpLevels rl ((Gm ψ).C.D c).nP cv cv₁ rP us) xs (by rw [hψ]) hxl
    rw [hψ] at this
    rw [hfs0, List.append_nil]; exact this
  · show appList (M' (RecRule.ctor rl) _) _ = _
    rw [hMc, hval, hjj]

end KWit

/-! ## 6. The K witness at the run -/

/-- **`GenParsAgree` at the run** (`genRun_clsPars`): the class's parameters at the prefix are
the prefix's leading values (a plain rule) or the pins at the prefix (a nested rule). -/
theorem genRun_parsAgree
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    {hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).Split}
    (hg : ConLeche.ClassGenScoped R.g)
    (hL : GenBlockLink mC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc) (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    GenParsAgree mC (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc
        hC hCdef) hS out pp)
      (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) φ cv mI
      rP rl ((out.map (·.1.name)).idxOf n) := by
  intro us hus cnP usj xs hcnP hxl
  have hsp := genSpineS_of R hg (fun c _ => rfl) (hS := hS) φ hn hf
  have hrPmI : rP ≤ mI := by
    rw [hsp.1, (hsp.2 us hus).1]; exact Nat.le_add_right _ _
  have hzl : (xs.take rP).length = rP := by rw [List.length_take, hxl]; omega
  obtain ⟨-, hpl, hns, -⟩ := genRun_clsPars R mC hC (hS := hS) hg hL hO φ hn hf hrl hus hzl
  have hGC : (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef
      (Level.assign cv.levelParams (lv φ us))).C =
      genCls mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc := rfl
  rw [hGC] at hcnP ⊢
  refine ⟨fun hp _ i hi _ _ _ => ?_, fun lvls pins hp _ i hi _ _ => ?_⟩
  · obtain ⟨hv, hir⟩ := hpl hp i (by rw [← hcnP]; exact hi)
    rw [hv, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
      ite_eq_left_iff.mpr (fun h => absurd hir h)]
  · exact hns lvls pins hp i (by rw [← hcnP]; exact hi)

/-- **`GenRuleIn.kwit` at the run** (`genKWit_of`): a K target's class is a member with one
fieldless constructor (`recKExpected`, the member's constructors `GenMemCtors`). -/
theorem genRun_kwit
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    (hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).Split)
    (hg : ConLeche.ClassGenScoped R.g)
    (hL : GenBlockLink mC R.g R.rd out.length DB) (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hown : ∀ ψ c, c < out.length → LfpOwn envC ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (hsub : GenLpsSub pp DB)
    (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    isK = true → RecRule.nfields rl = 0 ∧
      GenKWit (consBlockRecsT pp 0 out envC)
        (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS
          out pp) φ cv mI rP rl := by
  intro hK
  have hc : (out.map (·.1.name)).idxOf n < out.length := (genRun_new_rows R hf hn).2.1
  have hag : AgreeOn envC mC.M
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS out
        pp) :=
    agreeOn_recConsM (genRun_names_fresh R)
  have hext := envExtS_genRec R mC.wf
  have hRd := fun ψ => genClsReadS_run (ψ := ψ) hg hL hO hc
  -- the K target: a member class with one fieldless constructor
  obtain ⟨c, t, gty, -, ht, hidx, -, hci, -, hM0, -⟩ := R.new_find hf hn
  obtain ⟨rfl, -, rfl, rfl, rfl⟩ : t.1 = cv ∧ pp.majorIdxAt c = mI ∧ pp.rulePrefixAt c = rP ∧
      recKExpected pp t.2.1 = isK ∧ generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 = rules := by
    injection hci with h1 h2 h3 h4 h5; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  have hmaj : t.2.1 = genCi R.g R.rd c := hM0
  obtain ⟨tm, hm⟩ : ∃ tm, (genCi R.g R.rd c).member = some tm := by
    rw [← hmaj]
    unfold recKExpected at hK
    match hmm : t.2.1.member, hK with
    | some tm, _ => exact ⟨tm, rfl⟩
  rw [hmaj] at hK
  obtain ⟨c0, hcs, hc0⟩ := ConLeche.recKExpected_member hm hK
  obtain ⟨i, ctor, -, -, hctor, -, -, -, -, -, hnf, -⟩ := R.rule_at ht hrl
  rw [hmaj, hcs] at hctor
  have hi0 : i = 0 ∧ ctor = c0 := by
    cases i with
    | zero => exact ⟨rfl, by simpa using hctor.symm⟩
    | succ i => simp at hctor
  obtain ⟨rfl, hcc0⟩ := hi0
  rw [hcc0] at hnf
  refine ⟨by rw [hnf, hc0], ?_⟩
  have hK' : ∀ ψ, ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D ((out.map (·.1.name)).idxOf n)).nctors
        ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m ((out.map (·.1.name)).idxOf n)) ≤ 1 ∧
      ∀ j, j < ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D ((out.map (·.1.name)).idxOf n)).nctors
        ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m ((out.map (·.1.name)).idxOf n)) →
      ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D ((out.map (·.1.name)).idxOf n)).nF
        ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m ((out.map (·.1.name)).idxOf n)) j = 0 := by
    intro ψ
    rw [hidx] at hc ⊢
    have hs : (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true := by
      simp only [genCi] at hm; rw [hm]; rfl
    obtain ⟨h1, -, h3, -⟩ := genClsS_member (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
      (mc := mc) (cvc := cvc) hs
    have hmt : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c = tm := by
      rw [h3]; simp only [genCi] at hm; rw [hm]; rfl
    obtain ⟨hnct, -⟩ := hM c hc tm hm
    obtain ⟨-, -, -, -, hnF, -⟩ := genRun_ctor_cls R mC hL hM hO ψ hc
      (show (genCi R.g R.rd c).ctors[0]? = some c0 by rw [hcs]; rfl)
    refine ⟨by rw [h1, hmt, hnct, hcs]; simp, fun j hj => ?_⟩
    have hj0 : j = 0 := by rw [h1, hmt, hnct, hcs] at hj; simpa using hj
    subst hj0
    rw [← hnF, hc0]
  have hsp := genSpineS_of R hg (fun c _ => rfl) (hS := hS) φ hn hf
  refine genKWit_of mC hag hext hS hc hsp (genRun_ctorId R mC hC hL hM hO hn hf hrl)
    (genRun_levels R mC hO hn hf hrl)
    (genRun_lvAt R mC hC (hCdef := hCdef) hL hM hO hown hsub φ hn hf hrl)
    (fun ψ => (hRd ψ).hD) (fun ψ => (hown ψ _ hc).ctorConcl)
    (fun ψ => lfpCtorParsBackS_of ((mC.lfp_ok _ (hRd ψ).hD).2.2.2.2.2.1))
    (fun ψ => (mC.lfp_ok _ (hRd ψ).hD).2.2.2.2.2.2) (fun ψ => ?_) hK'
    (genRun_parsAgree R mC hC (hS := hS) hg hL hO φ hn hf hrl)
  have hsu := hsp.2 (List.map (fun _ => Level.zero) _) (List.length_map _)
  rw [hsp.1, hsu.1]
  show ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D _).nIdx ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m _)
    = genNT R.g R.rd _ - R.g.pre.length
  rw [← (hRd ψ).hidx, genNT, genNIdx]; simp [genCi]

end ConLeche.Model
