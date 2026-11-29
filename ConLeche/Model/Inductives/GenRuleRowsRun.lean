module

public import ConLeche.Model.Inductives.GenRunRowsMF
public import ConLeche.Model.Inductives.GenLevelRow
public import ConLeche.Model.Inductives.GenRuleWire
import ConLeche.Model.Env.CanonCrestS
import ConLeche.Model.Inductives.BlockReadS
import ConLeche.Model.RulesS.IotaSound
import ConLeche.Verify.Level
import ConLeche.Verify.Inductives.TargetAuxFire

public section

/-!
# The per-rule rows of the generated stage, from the run (task NOTERM, wave B, L5 Gen bulk
phase 3, H1)

The `GenRuleInS` fields (`GenRecStageRun.lean`) the decoding side asks, each as a theorem
`genRun_<field>` whose conclusion is exactly the field's type at the run, its premises the run,
the stage's inputs and the block install's records:

* `GenLpsSubS` — the block install's link fact: the block datum's level parameters are among
  the recursors' (`recLps`);
* `genRun_lvAt` — the rule's level row (`GenLvAtS`): at a member class the plain firing's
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
for `GenBlockLinkS`): every level parameter of the block's datum is a level parameter of the
generated recursors (`recLps`: the block's, and the elimination universe at a large
eliminator). -/
@[expose] def GenLpsSubS (pp : BlockShape) (DB : LfpDatumS V) : Prop :=
  ∀ p ∈ DB.lps, p ∈ recLps pp

omit [SetTheory V] in
/-- Evaluating a substitution at the recursor's parameters is evaluating at their positional
assignment, for a level naming only those parameters. -/
theorem eval_subst_assign (φ : Name → Nat) {ks : List Name} {us : List Level}
    (hl : us.length = ks.length) {l : Level} (hd : l.allParamsDefined ks = true) :
    Level.eval φ (Level.subst ks us l) = Level.eval (Level.assign ks (lv φ us)) l := by
  rw [Level.eval_subst]
  exact Level.eval_ext hd fun p hp => (assign_map_eval φ ks us hl p hp).symm

/-- **`GenRuleInS.lvAt`**: the rule's constructor has its class datum's (distinct) level
parameters, and the comparand levels read as the class's level assignment there — at a member
class the plain firing's comparands are the recursor's parameters substituted (the datum's level
parameters among the recursors', `GenLpsSubS`), at an outside class the major's levels at the
recursor's use (`auxRuleFire`; the levels name only the recursor's parameters, `NestedRead`). -/
theorem genRun_lvAt
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    (hL : GenBlockLinkS mC R.g R.rd out.length DB) (hM : GenMemCtorsS envC R.g R.rd out.length DB)
    (hO : GenOutLinkS mC R.g R.rd out.length DB Dc mc cvc)
    (hown : ∀ ψ c, c < out.length → LfpOwn envC ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (hsub : GenLpsSubS pp DB) (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    GenLvAtS (consBlockRecsT pp 0 out envC)
      (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) φ cv rP rl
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
  change cvj.levelParams = ((genClsS mC.M _ R.g R.rd DB Dc mc cvc).D c).lps ∧
    cvj.levelParams.Nodup ∧
    lv φ (cmpLevels rl cnP t.1 cvj (pp.rulePrefixAt c) us) =
      ((genClsS mC.M _ R.g R.rd DB Dc mc cvc).D c).lps.map
        ((genClsS mC.M _ R.g R.rd DB Dc mc cvc).ψ c)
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

/-- A fit of a telescope's first `n + k` binders, past its first `k`, fits the rest at the
first `k` values. -/
theorem fitsS_evalTele_drop {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} :
    ∀ (k n : Nat) (ρ : BVarIdx → V) {e : Expr} {xs : List V},
      FitsS (evalTele M φ σ (n + k) ρ e) xs →
      FitsS (evalTele M φ σ n (pushList (xs.take k) ρ) (piBody k e)) (xs.drop k)
  | 0, _, _, _, _, h => h
  | _ + 1, _, _, .forallE _ _, [], h => nomatch h
  | k + 1, n, ρ, .forallE _ _, x :: xs, h => fitsS_evalTele_drop k n (push x ρ) h.2
  | _ + 1, _, _, .bvar _, xs, h | _ + 1, _, _, .fvar _ _, xs, h
  | _ + 1, _, _, .sort _, xs, h | _ + 1, _, _, .const _ _, xs, h
  | _ + 1, _, _, .app _ _, xs, h | _ + 1, _, _, .lam _ _, xs, h
  | _ + 1, _, _, .letE _ _ _, xs, h | _ + 1, _, _, .lit _, xs, h
  | _ + 1, _, _, .proj _ _ _, xs, h => by
    cases xs with
    | nil => exact nomatch h
    | cons x xs => exact absurd h.1 (not_mem_empty x)

/-- **A class's `i`-th constructor, at its datum** (member or outside class alike): below the
datum's constructor count, the datum's constructor name, stored at the datum's parameter and
field counts, the datum recorded and the component a member. -/
theorem genRun_ctor_cls
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hL : GenBlockLinkS mC R.g R.rd out.length DB) (hM : GenMemCtorsS envC R.g R.rd out.length DB)
    (hO : GenOutLinkS mC R.g R.rd out.length DB Dc mc cvc) (ψ : Name → Nat) {c : Nat}
    (hc : c < out.length) {i : Nat} {ctor : ConstantVal × Nat}
    (hctor : (genCi R.g R.rd c).ctors[i]? = some ctor) :
    (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c ∈ mC.lfpBlocks ∧
    (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).m c < ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c).k ∧
    i < ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c).nctors
      ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).m c) ∧
    ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c).ctorName
      ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).m c) i = ctor.1.name ∧
    ctor.2 = ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c).nF
      ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).m c) i ∧
    ∃ iT, envC.find? ctor.1.name = some (.ctorInfo ctor.1
      ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP
      (((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c).nF
        ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).m c) i) iT) := by
  cases hm : (genCi R.g R.rd c).member with
  | some tm =>
    have hs : (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true := by
      simp only [genCi] at hm; rw [hm]; rfl
    obtain ⟨h1, -, h3, -⟩ := genClsS_member (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
      (mc := mc) (cvc := cvc) hs
    have ht' : ((R.g.cls.getD (genClsOf R.rd c) default).member).getD 0 = tm := by
      simp only [genCi] at hm; rw [hm]; rfl
    rw [h1, h3, ht']
    obtain ⟨hnct, hall⟩ := hM c hc tm hm
    obtain ⟨hname, nP0, iT0, hfC⟩ := hall i ctor hctor
    have htm : tm < DB.k := (hL.mem c hc tm hm).1
    have hi : i < DB.nctors tm := by rw [hnct]; exact (List.getElem?_eq_some_iff.mp hctor).1
    obtain ⟨-, hrdC⟩ := (mC.lfp_ok DB hL.hD).2.2.2.1
    obtain ⟨cv', iT', hf', -⟩ := hrdC tm htm i hi
    rw [hname, hfC] at hf'
    obtain ⟨rfl, rfl, h3, rfl⟩ : ctor.1 = cv' ∧ nP0 = DB.nP ∧ ctor.2 = DB.nF tm i ∧ iT0 = iT' := by
      injection hf' with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    rw [h3] at hfC
    exact ⟨hL.hD, htm, hi, hname, h3, iT0, hfC⟩
  | none =>
    obtain ⟨h1, -, h3, -⟩ := genClsS_out (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
      (mc := mc) (cvc := cvc) (g := R.g) (rd := R.rd) (c := c) hm
    rw [h1, h3]
    obtain ⟨hrec, -⟩ := hO c hc hm
    obtain ⟨hi, ⟨iT, hfc⟩, hnPc, hnF, -, -⟩ := hrec.ctor_at hctor
    have hname : (Dc c).ctorName (mc c) i = ctor.1.name := (ConLeche.Env.find?_name hfc).symm
    rw [hname, hnPc, hnF] at hfc
    exact ⟨hrec.hD, hrec.hmm, hi, hname, hnF, iT, hfc⟩

/-- The rule's constructor at a run: the class's `j`-th generator constructor, with its index
`j` the stored rule's (the classes' constructor names distinct). -/
theorem genRun_rule_ctor
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (hnames : GenCtorNamesS R.g) {c : Nat} {t : ConstantVal × TargetMajor × List Expr}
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

/-- **`GenRuleInS.ctorFit`**: the fired constructor spine read at its class — the rule's
constructor is the class's `j`-th, the recursors' model reads it as the constructors' model at
the class's levels (`genRun_lvAt`), its parameters fit the class's parameter telescope (the
block install's parameter back-fit `LfpCtorParsBackS`) and its fields the class's field telescope
at the carrier (`ctor_reads_carrier` at those parameters). -/
theorem genRun_ctorFit
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hS : ∀ ψ, (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).Split}
    (hL : GenBlockLinkS mC R.g R.rd out.length DB) (hM : GenMemCtorsS envC R.g R.rd out.length DB)
    (hO : GenOutLinkS mC R.g R.rd out.length DB Dc mc cvc)
    (hown : ∀ ψ c, c < out.length → LfpOwn envC ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (hsub : GenLpsSubS pp DB) (hnames : GenCtorNamesS R.g)
    (hpb : ∀ ψ c, c < out.length →
      LfpCtorParsBackS envC mC.M ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    GenCtorFitS (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS
        out pp) (consBlockRecsT pp 0 out envC) R.g R.rd
      (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) φ cv mI rP rl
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
      (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS out pp) :=
    agreeOn_recConsM (genRun_names_fresh R)
  intro us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsubst hsp hpin hfit hfitj j hxj hnm
  obtain ⟨ctor, hctor, -, -, hrc, hrn, -⟩ := genRun_rule_ctor R hnames ht hrl hxj hnm
  rw [hmaj] at hctor
  obtain ⟨hD, hmk, hi, hname, hnF, iT0, hfC⟩ :=
    genRun_ctor_cls R mC hL hM hO (Level.assign t.1.levelParams (lv φ us)) hc hctor
  rw [hrc, hext.find _ _ hfC] at hfj
  obtain ⟨rfl, rfl, rfl, -⟩ : ctor.1 = cvj ∧ _ = cnP ∧ _ = cnF ∧ iT0 = iT := by
    injection hfj with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  have hlv := hLv us hus ctor.1 _ _ iT0 (by rw [hrc]; exact hext.find _ _ hfC) usj husj hsubst
  obtain ⟨hlps, -, -⟩ := genRun_lvAt R mC hC hL hM hO hown hsub φ hn hf hrl us hus ctor.1 _ _ iT0
    (by rw [hrc]; exact hext.find _ _ hfC)
  rw [hidx] at hlps
  have hGC : (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC
      (Level.assign t.1.levelParams (lv φ us))).C =
      genClsS mC.M (Level.assign t.1.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc := rfl
  rw [hGC] at hlv hlps ⊢
  have hpbC := hpb (Level.assign t.1.levelParams (lv φ us)) c hc
  generalize genClsS mC.M (Level.assign t.1.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc = C
    at hD hmk hi hname hnF hfC hlv hlps hyl hfitj hpbC ⊢
  -- the stored constructor's well-formedness
  obtain ⟨-, hlpd0, hcr0, -⟩ := mC.wf.consts _ (ConLeche.Env.find?_mem hfC)
  have hlpd : ctor.1.type.allLevelParamsDefined ctor.1.levelParams = true := hlpd0
  have hcr : ctor.1.type.constsResolve envC = true := hcr0
  have hnotin : RecRule.ctor rl ∉ out.map (·.1.name) := fun hmem => by
    have := genRun_names_fresh R _ hmem
    rw [hrc, hfC] at this; exact nomatch this
  -- the constructor's telescope at the recursors' model is the class's
  have hconv : ∀ k, evalTele (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc
        mc cvc hC) hS out pp) φ σ₀ k ρ₀ (ctor.1.type.instantiateLevelParams ctor.1.levelParams usj)
      = evalTele mC.M (C.ψ c) σ₀ k ρ₀ ctor.1.type := by
    intro k
    rw [evalTele_instLevels_assign husj k ρ₀ hlpd,
      ← evalTele_congr_M hag k ρ₀ hcr]
    refine evalTele_congr_φ (ps := ctor.1.levelParams) (fun p hp => ?_) k ρ₀ hlpd
    have hp' : p ∈ (C.D c).lps := by rw [← hlps]; exact hp
    show Level.assign ctor.1.levelParams (lv φ usj) p = _
    rw [hlv, hlps]
    exact assign_map_of_mem _ hp'
  have hyl' : ys.length = (C.D c).nP + (C.D c).nF (C.m c) j := by rw [hyl, hrn, hnF]
  have hF : FitsS (evalTele mC.M (C.ψ c) σ₀ ((C.D c).nP + (C.D c).nF (C.m c) j) ρ₀ ctor.1.type)
      ys := by
    rw [← hyl', ← hconv]; exact hfitj
  have hfC' : envC.find? ((C.D c).ctorName (C.m c) j) = some (.ctorInfo ctor.1 (C.D c).nP
      ((C.D c).nF (C.m c) j) iT0) := by rw [hname]; exact hfC
  have hs : (ctor.1.type.stripPis ((C.D c).nP + (C.D c).nF (C.m c) j)).isSome = true := by
    obtain ⟨cv', nPc, nF', iT', hf', bs, es, hstrip⟩ :=
      (mC.lfp_ok _ hD).2.2.2.2.2 (C.m c) hmk j hi
    rw [hfC'] at hf'
    obtain ⟨rfl, rfl, rfl, -⟩ : ctor.1 = cv' ∧ (C.D c).nP = nPc ∧ (C.D c).nF (C.m c) j = nF' ∧
        iT0 = iT' := by
      injection hf' with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    rw [hstrip]; rfl
  have hp : FitsS ((C.D c).params (C.ψ c)) (ys.take (C.D c).nP) :=
    hpbC (C.m c) hmk j hi ctor.1 iT0 hfC' (C.ψ c) _ (stripPis_add_isSome _ _ hs).1
      (RulesS.fitsS_evalTele_take _ _ ρ₀ (Nat.le_add_right _ _) hF)
  refine ⟨hi, ?_, hp, ?_⟩
  · rw [genRecMS, genRecM, recConsM_of_notin hnotin, hrc, ← hname, hlv]
  · exact (ctor_reads_carrier mC hD hmk hi hfC' hs hp σ₀).1.fitsS_iff.mp
      (fitsS_evalTele_drop _ _ ρ₀ (by rw [Nat.add_comm]; exact hF))

end ConLeche.Model
