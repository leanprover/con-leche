module

public import ConLeche.Model.Inductives.GenRunRowsMF
public import ConLeche.Model.Inductives.GenLevelRow
public import ConLeche.Model.Inductives.GenRuleWire
import ConLeche.Model.Env.CanonCrest
import ConLeche.Model.Inductives.GenFitRun
import ConLeche.Model.Inductives.GenClsData
import ConLeche.Model.Inductives.GenRecTyping
import ConLeche.Verify.Level
import ConLeche.Verify.Inductives.TargetAuxFire

public section

/-!
# The per-rule rows of the generated stage, from the run (task NOTERM, wave B, L5 Gen bulk
phase 3, H1)

The decoding at a fired rule uses the run and the block install's records:

* `GenLpsSub` — the block install's link fact: the block datum's level parameters are among
  the recursors' (`recLps`);
* `genRun_lvAt` — the rule's level row (`GenLvAt`): at a member class the plain firing's
  comparand levels are the substituted parameters, at an outside class the major's levels at
  the recursor's (`auxRuleFire`, `NestedRead`'s `allParamsDefined`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule TargetMajor BlockShape
  ClassGen ClassCtor ClassRead GenRecRun NestState consBlockRecsT recLps mkFEnv generatedRules)

universe w

variable {V : Type w} [SetTheory V]
variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **The block datum's level parameters are the recursors'** (the block install's link fact,
for `GenBlockLink`): every level parameter of the block's datum is a level parameter of the
generated recursors (`recLps`: the block's, and the elimination universe at a large
eliminator). -/
@[expose] def GenLpsSub (pp : BlockShape) (DB : LfpDatum V) : Prop :=
  ∀ p ∈ DB.lps, p ∈ recLps pp

omit [SetTheory V] in
/-- Evaluating a substitution at the recursor's parameters is evaluating at their positional
assignment, for a level naming only those parameters. -/
theorem eval_subst_assign (φ : Name → Nat) {ks : List Name} {us : List Level}
    (hl : us.length = ks.length) {l : Level} (hd : l.allParamsDefined ks = true) :
    Level.eval φ (Level.subst ks us l) = Level.eval (Level.assign ks (lv φ us)) l := by
  rw [Level.eval_subst]
  exact Level.eval_ext hd fun p hp => (assign_map_eval φ ks us hl p hp).symm

/-- **`GenRuleIn.lvAt`**: the rule's constructor has its class datum's (distinct) level
parameters, and the comparand levels read as the class's level assignment there — at a member
class the plain firing's comparands are the recursor's parameters substituted (the datum's level
parameters among the recursors', `GenLpsSub`), at an outside class the major's levels at the
recursor's use (`auxRuleFire`; the levels name only the recursor's parameters, `NestedRead`). -/
theorem genRun_lvAt
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    (hL : GenBlockLink mC R.g R.rd out.length DB) (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hown : ∀ ψ c, c < out.length → LfpOwn envC ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (hsub : GenLpsSub pp DB) (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    GenLvAt (consBlockRecsT pp 0 out envC)
      (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) φ cv rP rl
      ((out.map (·.1.name)).idxOf n) := by
  obtain ⟨c, t, gty, hc, ht, hidx, -, hci, hlpsT, hM0, -⟩ := R.new_find hf hn
  obtain ⟨rfl, -, rfl, -, rfl⟩ : t.1 = cv ∧ pp.majorIdxAt c = mI ∧ pp.rulePrefixAt c = rP ∧
      recKExpected pp t.2.1 = isK ∧ generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 = rules := by
    injection hci with h1 h2 h3 h4 h5; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  rw [hidx]
  have hmaj : t.2.1 = genCi R.g R.rd c := hM0
  obtain ⟨i, ctor, -, -, hctor, -, -, -, -, hrc, -, -, hfire, -⟩ := R.rule_at ht hrl
  rw [hmaj] at hctor hfire
  have hext := envExtS_genRec R mC.wf
  intro us hus cvj cnP cnF iT hfj
  change cvj.levelParams = ((genCls mC.M _ R.g R.rd DB Dc mc cvc).D c).lps ∧
    cvj.levelParams.Nodup ∧
    lv φ (cmpLevels rl cnP t.1 cvj (pp.rulePrefixAt c) us) =
      ((genCls mC.M _ R.g R.rd DB Dc mc cvc).D c).lps.map
        ((genCls mC.M _ R.g R.rd DB Dc mc cvc).ψ c)
  cases hm : (genCi R.g R.rd c).member with
  | some tm =>
    have hs : (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true := by
      simp only [genCi] at hm; rw [hm]; rfl
    obtain ⟨h1, h2, h3, -⟩ := genClsS_member (M := mC.M)
      (ψ := Level.assign t.1.levelParams (lv φ us)) (DB := DB) (Dc := Dc) (mc := mc) (cvc := cvc) hs
    have ht' : ((R.g.cls.getD (genClsOf R.rd c) default).member).getD 0 = tm := by
      simp only [genCi] at hm; rw [hm]; rfl
    rw [h1, h2]
    -- the constructor is the datum's `tm`-th member's `i`-th, at the datum's level parameters
    obtain ⟨hnct, hall⟩ := hM c hc tm hm
    obtain ⟨hname, nP0, iT0, hfC⟩ := hall i ctor hctor
    have htm : tm < DB.k := (hL.mem c hc tm hm).1
    have hi : i < DB.nctors tm := by rw [hnct]; exact (List.getElem?_eq_some_iff.mp hctor).1
    rw [hrc, hext.find _ _ hfC] at hfj
    obtain rfl : ctor.1 = cvj := by injection hfj with h; injection h
    obtain ⟨-, hrdC⟩ := (mC.lfp_ok DB hL.hD).2.2.2.1
    obtain ⟨cv', iT', hf', -, hlp', -⟩ := hrdC tm htm i hi
    rw [hname, hfC] at hf'
    obtain rfl : ctor.1 = cv' := by injection hf' with h; injection h
    have hown' := hown (Level.assign t.1.levelParams (lv φ us)) c hc
    rw [h1] at hown'
    refine ⟨hlp', hlp' ▸ lfpOwn_lps_nodup hL.hD hown' htm, ?_⟩
    have hpl : RecRule.fire rl = .plain := by rw [hfire, hm]
    simp only [cmpLevels, ConLeche.recFireComparands, hpl, lv, List.map_map, hlp']
    refine List.map_congr_left fun p hp => ?_
    simp only [Function.comp]
    rw [Level.eval_subst]
    show Level.substFn φ t.1.levelParams us p = _
    have hpk : p ∈ t.1.levelParams := by rw [hlpsT]; exact hsub p hp
    exact (assign_map_eval φ _ us hus p hpk).symm
  | none =>
    obtain ⟨h1, h2, -, -⟩ := genClsS_out (M := mC.M) (ψ := Level.assign t.1.levelParams (lv φ us))
      (DB := DB) (Dc := Dc) (mc := mc) (cvc := cvc) (g := R.g) (rd := R.rd) (c := c) hm
    rw [h1, h2]
    obtain ⟨-, -, ⟨iT3, hf3⟩, hlpc, hul⟩ := genRun_out_ctor R mC hO hc hm hctor
    rw [hrc, hf3] at hfj
    obtain rfl : ctor.1 = cvj := by injection hfj with h; injection h
    obtain ⟨hrec, -⟩ := hO c hc hm
    obtain ⟨-, -, -, -, hlpC, hlpI⟩ := hrec.ctor_at hctor
    refine ⟨hlpC, hlpC ▸ hlpI ▸ hrec.hnd, ?_⟩
    have hnst : RecRule.fire rl = auxRuleFire (genCi R.g R.rd c) (pp.rulePrefixAt c) := by
      rw [hfire, hm]
    have hmt : t.2.1.member = none := by rw [hmaj]; exact hm
    obtain ⟨-, hlvd, -⟩ := R.nestedRead ht hmt
    rw [hmaj] at hlvd
    simp only [cmpLevels, ConLeche.recFireComparands, hnst, ConLeche.auxRuleFire, lv,
      List.map_map]
    rw [← hlpI, map_assign_self hrec.hnd (by rw [List.length_map]; exact hul)]
    refine List.map_congr_left fun l hl => ?_
    exact eval_subst_assign φ hus (hlvd l hl)

/-! ## A fired constructor at its class -/

/-- **The fired constructor spine read at its class**: the rule's constructor is the class's
`j`-th constructor, the recursors' model reads it as the constructors' model at the class's
levels, its parameters (the spine's first `cnP` values) fit the class's parameter telescope and
its fields the class's field telescope at the carrier there.  The constructor's own reading at
its class (`ctor_reads_carrier` at its own parameters, and the level row `GenLv`); the block
install's. -/
@[expose] def GenCtorFit (M' : Name → List Nat → V) (env₃ : Env) (g : ClassGen) (rd : ClassRead)
    {Mc : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}
    (Gm : (Name → Nat) → GenFam V Mc K nT) (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat)
    (rl : RecRule) (c : Nat) : Prop :=
  RuleSpine env₃ M' φ cv mI rP rl fun us usj xs ys cnP =>
    let C := (Gm (Level.assign cv.levelParams (lv φ us))).C
    let ps := ys.take cnP
    let fs := ys.drop cnP
    ∀ j, (g.ctors.getD (genClsOf rd c) [])[j]? = some (genCtorAt g rd c j) →
      RecRule.ctor rl = (genCtorAt g rd c j).cv.name →
      j < C.nCt c ∧
      ctorApp M' φ rl usj ys = C.injX c j fs ∧
      FitsS ((C.D c).fields (C.ψ c) (C.m c) j ps
        ((C.D c).holes (C.ψ c) ps ((C.D c).carrier (C.ψ c) ps))) fs ∧
      (ctorApp M' φ rl usj ys = pt → (C.D c).nIdx (C.m c) = mI - rP →
        (C.D c).resIdx (C.ψ c) (C.m c) j ps
          ((C.D c).holes (C.ψ c) ps ((C.D c).carrier (C.ψ c) ps)) fs = xs.drop rP)

/-- The rule's constructor at a run: the class's `j`-th generator constructor, with its index
`j` the stored rule's (the classes' constructor names distinct). -/
theorem genRun_rule_ctor
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (hnames : GenCtorNames R.g) {c : Nat} {t : ConstantVal × TargetMajor × List Expr}
    (ht : out[c]? = some t) {rl : RecRule}
    (hrl : rl ∈ generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2) {j : Nat}
    (hxj : (R.g.ctors.getD (genClsOf R.rd c) [])[j]? = some (genCtorAt R.g R.rd c j))
    (hnm : RecRule.ctor rl = (genCtorAt R.g R.rd c j).cv.name) :
    ∃ ctor : ConstantVal × Nat, t.2.1.ctors[j]? = some ctor ∧
      (genCtorAt R.g R.rd c j).cv = ctor.1 ∧ (genCtorAt R.g R.rd c j).nF = ctor.2 ∧
      RecRule.ctor rl = ctor.1.name ∧ RecRule.nfields rl = ctor.2 ∧
      RecRule.fire rl = (match t.2.1.member with
        | none => ConLeche.auxRuleFire t.2.1 (pp.rulePrefixAt c)
        | some _ => .plain) := by
  obtain ⟨i, ctor, x, -, hctor, -, hx, hxcv, hxnF, hrc, hrn, -, hfire, -⟩ := R.rule_at ht hrl
  have hji : genCtorAt R.g R.rd c j = x := by
    have hmj := List.mem_of_getElem? hxj
    have hmi := List.mem_of_getElem? hx
    exact inj_of_nodup_map (hnames (genClsOf R.rd c)) hmj hmi
      (by rw [← hnm, hrc, hxcv])
  have hj : j = i := by
    have h1 : (R.g.ctors.getD (genClsOf R.rd c) [])[j]? = some x := by rw [hxj, hji]
    have hl1 := (List.getElem?_eq_some_iff.mp h1).1
    have e1 : ((R.g.ctors.getD (genClsOf R.rd c) []).map (·.cv.name))[j]? = some x.cv.name := by
      rw [List.getElem?_map, h1]; rfl
    have e2 : ((R.g.ctors.getD (genClsOf R.rd c) []).map (·.cv.name))[i]? = some x.cv.name := by
      rw [List.getElem?_map, show R.g.ctors.getD (genClsOf R.rd c) [] =
        R.g.ctors.getD (R.rd.recCls.getD c 0) [] from rfl, hx]; rfl
    exact (List.Nodup.getElem?_inj (by simpa using hl1) (hnames (genClsOf R.rd c))).mp
      (e1.trans e2.symm)
  subst hj
  rw [hji]
  exact ⟨ctor, hctor, hxcv, hxnF, hrc, hrn, hfire⟩

/-- **`GenRuleIn.ctorFit`**: the fired constructor spine read at its class — the rule's
constructor is the class's `j`-th, the recursors' model reads it as the constructors' model at
the class's levels (`genRun_lvAt`), its parameters fit the class's parameter telescope (the
block install's parameter back-fit `LfpCtorParsBack`) and its fields the class's field telescope
at the carrier (`ctor_reads_carrier` at those parameters). -/
theorem genRun_ctorFit
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).Split}
    (hL : GenBlockLink mC R.g R.rd out.length DB) (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hown : ∀ ψ c, c < out.length → LfpOwn envC ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (hsub : GenLpsSub pp DB) (hnames : GenCtorNames R.g)
    (hpb : ∀ ψ c, c < out.length →
      LfpCtorParsBack envC mC.M ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    GenCtorFit (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS
        out pp) (consBlockRecsT pp 0 out envC) R.g R.rd
      (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) φ cv mI rP rl
      ((out.map (·.1.name)).idxOf n) := by
  have hLv := (genLv_of (genRun_levels R mC hO hn hf hrl)
    (genRun_lvAt R mC hC hL hM hO hown hsub φ hn hf hrl)).1
  obtain ⟨c, t, gty, hc, ht, hidx, -, hci, -, hM0, -⟩ := R.new_find hf hn
  obtain ⟨rfl, -, rfl, -, rfl⟩ : t.1 = cv ∧ pp.majorIdxAt c = mI ∧ pp.rulePrefixAt c = rP ∧
      recKExpected pp t.2.1 = isK ∧ generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 = rules := by
    injection hci with h1 h2 h3 h4 h5; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  rw [hidx] at hLv ⊢
  have hmaj : t.2.1 = genCi R.g R.rd c := hM0
  have hext := envExtS_genRec R mC.wf
  have hag : AgreeOn envC mC.M
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS out pp) :=
    agreeOn_recConsM (genRun_names_fresh R)
  intro us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsubst hsp hpin hfit hfitj C₀ ps fs j hxj hnm
  obtain ⟨ctor, hctor, -, -, hrc, hrn, -⟩ := genRun_rule_ctor R hnames ht hrl hxj hnm
  rw [hmaj] at hctor
  obtain ⟨hD, hmk, hi, hname, hnF, iT0, hfC⟩ :=
    genRun_ctor_cls R mC hL hM hO (Level.assign t.1.levelParams (lv φ us)) hc hctor
  rw [hrc, hext.find _ _ hfC] at hfj
  obtain ⟨rfl, rfl, rfl, -⟩ : ctor.1 = cvj ∧ _ = cnP ∧ _ = cnF ∧ iT0 = iT := by
    injection hfj with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  have hlv := hLv us hus ctor.1 _ _ iT0 (by rw [hrc]; exact hext.find _ _ hfC) usj husj hsubst
  have hGC : (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC
      (Level.assign t.1.levelParams (lv φ us))).C =
      genCls mC.M (Level.assign t.1.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc := rfl
  dsimp only [C₀, ps, fs]
  rw [hGC] at hlv ⊢
  have hpbC := hpb (Level.assign t.1.levelParams (lv φ us)) c hc
  have ho := hown (Level.assign t.1.levelParams (lv φ us)) c hc
  generalize genCls mC.M (Level.assign t.1.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc = C
    at hD hmk hi hname hnF hfC hlv hyl hfitj hpbC ho hpin ⊢
  -- the stored constructor's well-formedness
  have hyl' : ys.length = (C.D c).nP + (C.D c).nF (C.m c) j := by rw [hyl, hrn, hnF]
  have hfC' : envC.find? ((C.D c).ctorName (C.m c) j) = some (.ctorInfo ctor.1 (C.D c).nP
      ((C.D c).nF (C.m c) j) iT0) := by rw [hname]; exact hfC
  -- the constructor's telescope at the recursors' model is the class's
  have hTV : (ctor.1.type.instantiateLevelParams ctor.1.levelParams usj).constsResolve envC = true := by
    simpa [ConstantInfo.toConstantVal] using constsResolve_storedType mC.wf hfC usj
  simp only [teleS] at hfitj
  rw [← evalTele_congr_M hag _ ρ₀ hTV] at hfitj
  have ⟨hp, hfs, _, args, hb, ha, he⟩ :=
    ctorSpine_class mC hD hmk hi hfC' ho.ctorConcl hpbC (mC.lfp_ok _ hD).2.2.2.2.2.2
      (lfpOwn_lps_nodup hD ho hmk) husj hlv hyl' hfitj
  refine ⟨hi, ?_, hfs, ?_⟩
  · have hcl := (mC.lfp_ok _ hD).1
    have hm := Nat.lt_of_lt_of_le hmk hcl.kN
    have ⟨hhf, hti⟩ := TgtCls.hfits_of_fields hcl hp hm hi hfs
    have hct := hcl.ctor _ hm j _ _ _ _ hp hti hhf
    rw [List.take_append_drop] at hct
    rw [ctorApp, hrc, ← hag _ (by rw [hfC]; rfl), ← hname, hlv]
    exact hct
  · intro hpt hnI
    have hpin' := ((iotaIndexPinS_iff hag hTV _ _ _ _ _ _).1).mpr (hpin hpt)
    exact pinned_indices hpin' hb (by rw [ha, hnI]) (by rw [hxl]) he

/-! ## The fired fields at the recursor's prefix -/

/-- **Reading a term abstracted over the prefix** (`Expr.abstractPrefix`, the pins' form) is
reading it at the prefix's free-variable valuation (`eval_abstract1F` along the prefix). -/
theorem eval_abstractPrefix {M : Name → List Nat → V} {φ : Name → Nat} :
    ∀ (k c : Nat) {e : Expr} (σ : Nat → V) (ρ : BVarIdx → V) (zs : List V), zs.length = k →
      e.looseBVarsBounded c = true → Expr.fvarsBelow k e →
      eval M φ σ (instEList c zs.reverse ρ) (Expr.abstractPrefix k c e) =
        eval M φ (setFs σ 0 zs) ρ e
  | 0, c, e, σ, ρ, zs, hl, _, _ => by
    rw [List.length_eq_zero_iff.mp hl]
    simp [Expr.abstractPrefix, instEList_nil]
  | k + 1, c, e, σ, ρ, zs, hl, hb, hf => by
    obtain ⟨zs', z, rfl⟩ : ∃ zs' z, zs = zs' ++ [z] := by
      rcases List.eq_nil_or_concat zs with h | ⟨zs', z, h⟩
      · subst h; exact absurd hl (by simp)
      · exact ⟨zs', z, by rw [h, List.concat_eq_append]⟩
    have hl' : zs'.length = k := by simpa using hl
    rw [Expr.abstractPrefix, List.reverse_append, List.reverse_singleton, List.singleton_append,
      ← instEList_cons,
      eval_abstractPrefix k (c + 1) σ (instE c z ρ) zs' hl'
        (looseBVarsBounded_abstract1 e c hb) (fvarsBelow_abstract1_last hf),
      setFs_append, hl', Nat.zero_add, setFs_cons, setFs_nil]
    exact eval_abstract1F z hb hf

/-- **The fired fields at the recursor's indices**: injectivity at positive width,
parameter agreement and the index pin at width zero. -/
theorem genRuleDec_of {env : Env} {M Mc : Name → List Nat → V}
    {K : Nat} {nT : Nat → Nat} {Gm : (Name → Nat) → GenFam V Mc K nT}
    {g : ClassGen} {rd : ClassRead} {φ : Name → Nat} {cv : ConstantVal}
    {mI rP c : Nat} {rl : RecRule} (hS : ∀ ψ, (Gm ψ).Split) (hc : c < K)
    (hsp : GenSpine M Gm φ cv mI rP c)
    (hfitC : GenCtorFit M env g rd Gm φ cv mI rP rl c)
    (htele : GenDeclTele M g rd Gm rP c) (hU : GenExtraU env M Gm φ cv mI rP rl c) :
    GenRuleDec M Mc env g rd Gm φ cv mI rP rl c := by
  intro us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsubst hsp' hpin hfit hfitj hpa j hxj hnm
  have ⟨hj, hci, hfsC, hidx⟩ :=
    hfitC us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsubst hsp' hpin hfit hfitj j hxj hnm
  have ⟨hl, his, hti, hx⟩ := genMajor_of_split hS hc hsp hus hfit
  let G := Gm (Level.assign cv.levelParams (lv φ us))
  have hok := G.ok
  have hcl := hok.cl _ hc
  have hpl : (xs.take rP).length = rP := by
    rw [List.length_take, hxl, Nat.min_eq_left]
    rw [hsp.1, (hsp.2 us hus).1]
    exact G.hrP _ hc
  refine ⟨hj, hci, ?_⟩
  suffices hfin : G.C.fit (xs.take rP) c (G.C.tupOf c (xs.drop rP)) j (ys.drop cnP) from
    ⟨hfin, htele _ (xs.take rP) j hxj hj hl hpl _ hfin.2.1⟩
  have hlen := hfsC.length_eq
  by_cases hw0 : (G.C.D c).w (G.C.ψ c) = 0
  case neg =>
    rw [hci] at hx
    obtain ⟨j', fs', hf', heq⟩ :=
      hcl.carrier_case hl.2 (hok.lt_N hc) (TgtCls.idx_of_mem_Is hti) hx
    obtain ⟨rfl, rfl⟩ := hcl.mkInj _ hw0 _ (hok.lt_N hc) j (ys.drop cnP) j' fs' hj hf'.1 hlen
      hf'.2.1.length_eq heq
    exact hf'
  · -- at width `0` the constructor application is the point; the parameters agree
    have hpt : ctorApp M φ rl usj ys = pt := hci.trans (hcl.mkZero _ hw0 _ _ _)
    have hpeq := (hU us hus cvj cnP cnF iT hfj usj husj hsubst xs ys hxl hyl hfit hfitj hpa hpt).1
    have hnI := his.length_eq
    rw [List.length_drop, hxl] at hnI
    have he := hidx hpt hnI.symm
    rw [hpeq] at he hfsC
    have hf := (TgtCls.fit_of_fields hok hc hl hj hfsC).1
    rw [he] at hf
    exact hf

end ConLeche.Model
