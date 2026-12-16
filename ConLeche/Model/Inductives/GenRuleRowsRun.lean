module

public import ConLeche.Model.Inductives.GenRunRowsMF
public import ConLeche.Model.Inductives.GenLevelRow
import ConLeche.Model.Inductives.GenRuleWire
import ConLeche.Model.Env.CanonCrest
import ConLeche.Model.Inductives.BlockRead
import ConLeche.Model.Rules.IotaSound
public import ConLeche.Model.Inductives.GenRuleWdRun
import ConLeche.Verify.Level
import ConLeche.Verify.Inductives.TargetAuxFire

public section

/-!
# The per-rule rows of the generated stage, from the run (task NOTERM, wave B, L5 Gen bulk
phase 3, H1)

The `GenRuleIn` fields (`GenRecStageRun.lean`) the decoding side asks, each as a theorem
`genRun_<field>` whose conclusion is exactly the field's type at the run, its premises the run,
the stage's inputs and the block install's records:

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
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    (hL : GenBlockLink mC R.g R.rd out.length DB) (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hown : ∀ ψ c, c < out.length → LfpOwn envC ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (hsub : GenLpsSub pp DB) (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    GenLvAt (consBlockRecsT pp 0 out envC)
      (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) φ cv rP rl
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
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hL : GenBlockLink mC R.g R.rd out.length DB) (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc) (ψ : Name → Nat) {c : Nat}
    (hc : c < out.length) {i : Nat} {ctor : ConstantVal × Nat}
    (hctor : (genCi R.g R.rd c).ctors[i]? = some ctor) :
    (genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c ∈ mC.lfpBlocks ∧
    (genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c < ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).k ∧
    i < ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nctors
      ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) ∧
    ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).ctorName
      ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) i = ctor.1.name ∧
    ctor.2 = ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nF
      ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) i ∧
    ∃ iT, envC.find? ctor.1.name = some (.ctorInfo ctor.1
      ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nP
      (((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).nF
        ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) i) iT) := by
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
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    {hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).Split}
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
    GenCtorFit (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC
        hCdef) hS out pp) (consBlockRecsT pp 0 out envC) R.g R.rd
      (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) φ cv mI rP rl
      ((out.map (·.1.name)).idxOf n) := by
  have hLv := (genLv_of (genRun_levels R mC hO hn hf hrl)
    (genRun_lvAt R mC hC (hCdef := hCdef) hL hM hO hown hsub φ hn hf hrl)).1
  obtain ⟨c, t, gty, hc, ht, hidx, -, hci, -, hM0, -⟩ := R.new_find hf hn
  obtain ⟨rfl, -, rfl, -, rfl⟩ : t.1 = cv ∧ pp.majorIdxAt c = mI ∧ pp.rulePrefixAt c = rP ∧
      recKExpected pp t.2.1 = isK ∧ generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 = rules := by
    injection hci with h1 h2 h3 h4 h5; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  rw [hidx] at hLv ⊢
  have hmaj : t.2.1 = genCi R.g R.rd c := hM0
  have hext := envExtS_genRec R mC.wf
  have hag : AgreeOn envC mC.M
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS out
        pp) :=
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
  obtain ⟨hlps, -, -⟩ := genRun_lvAt R mC hC (hCdef := hCdef) hL hM hO hown hsub φ hn hf hrl us
    hus ctor.1 _ _ iT0 (by rw [hrc]; exact hext.find _ _ hfC)
  rw [hidx] at hlps
  have hGC : (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef
      (Level.assign t.1.levelParams (lv φ us))).C =
      genCls mC.M (Level.assign t.1.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc := rfl
  rw [hGC] at hlv hlps ⊢
  have hpbC := hpb (Level.assign t.1.levelParams (lv φ us)) c hc
  generalize genCls mC.M (Level.assign t.1.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc = C
    at hD hmk hi hname hnF hfC hlv hlps hyl hfitj hpbC ⊢
  -- the stored constructor's well-formedness
  obtain ⟨-, hlpd0, hcr0, -⟩ := mC.wf.consts _ (ConLeche.Env.find?_mem hfC)
  have hlpd : ctor.1.type.allLevelParamsDefined ctor.1.levelParams = true := hlpd0
  have hcr : ctor.1.type.constsResolve envC = true := hcr0
  have hnotin : RecRule.ctor rl ∉ out.map (·.1.name) := fun hmem => by
    have := genRun_names_fresh R _ hmem
    rw [hrc, hfC] at this; exact nomatch this
  -- the constructor's telescope at the recursors' model is the class's
  have hconv : ∀ k, evalTele (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc
        mc cvc hC hCdef) hS out pp) φ σ₀ k ρ₀
        (ctor.1.type.instantiateLevelParams ctor.1.levelParams usj)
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
      (mC.lfp_ok _ hD).2.2.2.2.1.2 (C.m c) hmk j hi
    rw [hfC'] at hf'
    obtain ⟨rfl, rfl, rfl, -⟩ : ctor.1 = cv' ∧ (C.D c).nP = nPc ∧ (C.D c).nF (C.m c) j = nF' ∧
        iT0 = iT' := by
      injection hf' with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    rw [hstrip]; rfl
  have hp : FitsS ((C.D c).params (C.ψ c)) (ys.take (C.D c).nP) :=
    hpbC (C.m c) hmk j hi ctor.1 iT0 hfC' (C.ψ c) _ (stripPis_add_isSome _ _ hs).1
      (Rules.fitsS_evalTele_take _ _ ρ₀ (Nat.le_add_right _ _) hF)
  refine ⟨hi, ?_, hp, ?_⟩
  · rw [genRecMS, genRecM, recConsM_of_notin hnotin, hrc, ← hname, hlv]
  · exact (ctor_reads_carrier mC hD hmk hi hfC' hs hp σ₀).1.fitsS_iff.mp
      (fitsS_evalTele_drop _ _ ρ₀ (by rw [Nat.add_comm]; exact hF))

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

/-- **The fired constructor's parameters are the class's at the prefix where the constructor
application is the point and the parameters agree off the point** (`ParamsAgree`): both lists
fit the constructor's parameter telescope (the fired one through its class fit, the class's by
`LfpCtorReads`'s forward clause), a telescope of types (the constructor's type graded,
`const_ty`), so `FitsS.eq_of_cond_getD`; at a `.plain` firing the class's parameters are the
prefix's leading values, at a `.nested` one the pins read at the prefix (`eval_abstractPrefix`). -/
theorem genRun_params_eq
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    {hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).Split}
    (hg : ConLeche.ClassGenScoped R.g)
    (hL : GenBlockLink mC R.g R.rd out.length DB) (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    (hown : ∀ ψ c, c < out.length → LfpOwn envC ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c))
    (hsub : GenLpsSub pp DB)
    (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) {us : List Level} (hus : us.length = cv.levelParams.length)
    {cvj : ConstantVal} {cnP cnF : Nat} {iT : Name}
    (hfj : (consBlockRecsT pp 0 out envC).find? (RecRule.ctor rl) =
      some (.ctorInfo cvj cnP cnF iT))
    {usj : List Level} {xs ys : List V} (hxl : xs.length = mI)
    (hpt : ctorApp (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc
        hC hCdef) hS out pp) φ rl usj ys = pt)
    (hpa : ParamsAgree (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc
        cvc hC hCdef) hS out pp) φ cv us rl usj xs ys cnP mI rP)
    (hp1 : FitsS (((genCls mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).D
        ((out.map (·.1.name)).idxOf n)).params
      ((genCls mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).ψ
        ((out.map (·.1.name)).idxOf n))) (ys.take cnP))
    (hp2 : FitsS (((genCls mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).D
        ((out.map (·.1.name)).idxOf n)).params
      ((genCls mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).ψ
        ((out.map (·.1.name)).idxOf n)))
      ((genCls mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).ps
        ((out.map (·.1.name)).idxOf n) (xs.take rP))) :
    ys.take cnP = (genCls mC.M (Level.assign cv.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).ps
      ((out.map (·.1.name)).idxOf n) (xs.take rP) := by
  have hlvRow := genRun_lvAt R mC hC (hCdef := hCdef) hL hM hO hown hsub φ hn hf hrl us hus cvj cnP
    cnF iT hfj
  have hsp := genSpineS_of R hg (fun c _ => rfl) (hS := hS) φ hn hf
  obtain ⟨c, t, gty, hc, ht, hidx, -, hci, hlpsT, hM0, -⟩ := R.new_find hf hn
  obtain ⟨rfl, rfl, rfl, -, rfl⟩ : t.1 = cv ∧ pp.majorIdxAt c = mI ∧ pp.rulePrefixAt c = rP ∧
      recKExpected pp t.2.1 = isK ∧ generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 = rules := by
    injection hci with h1 h2 h3 h4 h5; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  rw [hidx] at hp1 hp2 hlvRow hsp ⊢
  have hmaj : t.2.1 = genCi R.g R.rd c := hM0
  have hext := envExtS_genRec R mC.wf
  have hag : AgreeOn envC mC.M
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS out
        pp) :=
    agreeOn_recConsM (genRun_names_fresh R)
  obtain ⟨i, ctor, -, -, hctor, -, -, -, -, hrc, -, -, hfire, -⟩ := R.rule_at ht hrl
  rw [hmaj] at hctor hfire
  obtain ⟨hD, hmk, hi, hname, -, iT0, hfC⟩ :=
    genRun_ctor_cls R mC hL hM hO (Level.assign t.1.levelParams (lv φ us)) hc hctor
  rw [hrc, hext.find _ _ hfC] at hfj
  obtain ⟨rfl, rfl, rfl, -⟩ : ctor.1 = cvj ∧ _ = cnP ∧ _ = cnF ∧ iT0 = iT := by
    injection hfj with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  obtain ⟨hlps, -, -⟩ := hlvRow
  have hGC : (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef
      (Level.assign t.1.levelParams (lv φ us))).C =
      genCls mC.M (Level.assign t.1.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc := rfl
  rw [hGC] at hlps
  have hrPe : pp.rulePrefixAt c = R.g.pre.length := by
    have := (hsp.2 us hus).1; exact this
  have hpl : (xs.take (pp.rulePrefixAt c)).length = pp.rulePrefixAt c := by
    rw [List.length_take, hxl, Nat.min_eq_left]
    have h1 := hsp.1
    rw [h1, genNT, hrPe]; exact Nat.le_add_right _ _
  -- positionwise, the fired parameters are the class's where neither is the point
  have hP : ∀ k (hk : k < ((genCls mC.M (Level.assign t.1.levelParams (lv φ us)) R.g R.rd DB Dc
        mc cvc).ps c (xs.take (pp.rulePrefixAt c))).length),
      k < ((genCls mC.M (Level.assign t.1.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).D c).nP →
      ys.getD k empty ≠ pt →
      ((genCls mC.M (Level.assign t.1.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc).ps c
        (xs.take (pp.rulePrefixAt c)))[k] ≠ pt →
      ys.getD k empty = ((genCls mC.M (Level.assign t.1.levelParams (lv φ us)) R.g R.rd DB Dc
        mc cvc).ps c (xs.take (pp.rulePrefixAt c)))[k] := by
    intro k hk hkn h1 h2
    cases hm : (genCi R.g R.rd c).member with
    | some tm =>
      have hs : (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true := by
        simp only [genCi] at hm; rw [hm]; rfl
      obtain ⟨-, -, -, h4⟩ := genClsS_member (M := mC.M)
        (ψ := Level.assign t.1.levelParams (lv φ us)) (DB := DB) (Dc := Dc) (mc := mc)
        (cvc := cvc) hs
      have hpl' : RecRule.fire rl = .plain := by rw [hfire, hm]
      simp only [h4] at hk h2 ⊢
      have hkx : k < xs.length := by simp at hk; omega
      have hkm : k < pp.majorIdxAt c := by rw [← hxl]; exact hkx
      have hx2 : xs.getD k empty ≠ pt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkx, Option.getD_some]
        simpa [List.getElem_take] using h2
      have := hpa.1 hpl' hpt k hkn hkm h1 hx2
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkx, Option.getD_some]
      simp [List.getElem_take]
    | none =>
      obtain ⟨-, -, -, h4⟩ := genClsS_out (M := mC.M) (ψ := Level.assign t.1.levelParams (lv φ us))
        (DB := DB) (Dc := Dc) (mc := mc) (cvc := cvc) (g := R.g) (rd := R.rd) (c := c) hm
      have hnst : RecRule.fire rl = ConLeche.auxRuleFire (genCi R.g R.rd c) (pp.rulePrefixAt c) := by
        rw [hfire, hm]
      have hmt : t.2.1.member = none := by rw [hmaj]; exact hm
      obtain ⟨-, -, hpins, -⟩ := R.nestedRead ht hmt
      rw [hmaj] at hpins
      simp only [h4, List.length_map] at hk h2 ⊢
      have hkd : k < (genCi R.g R.rd c).ds.length := hk
      have hdk : (genCi R.g R.rd c).ds[k] ∈ (R.g.cls.getD (genClsOf R.rd c) default).ds :=
        List.getElem_mem _
      have hsc := hg.ds (genClsOf R.rd c) _ hdk
      have hpinE : ((genCi R.g R.rd c).ds.map (Expr.abstractPrefix (pp.rulePrefixAt c) 0)).getD k
          default = Expr.abstractPrefix (pp.rulePrefixAt c) 0 (genCi R.g R.rd c).ds[k] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hkd]; rfl
      obtain ⟨-, hpl1, hres1, -⟩ := hpins _ (List.mem_map_of_mem hdk)
      have hval : pinVal (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc
            cvc hC hCdef) hS out pp) φ t.1 us
            ((genCi R.g R.rd c).ds.map (Expr.abstractPrefix (pp.rulePrefixAt c) 0)) k
            (xs.take (pp.rulePrefixAt c)) =
          eval mC.M (Level.assign t.1.levelParams (lv φ us)) (prefixVal (xs.take (pp.rulePrefixAt c)))
            ρ₀ (genCi R.g R.rd c).ds[k] := by
        rw [pinVal, hpinE, eval_instLevels_assign hus hpl1, ← eval_congr_M hag _ hres1,
          pushList_eq_instEList, eval_abstractPrefix _ 0 σ₀ ρ₀ _ hpl hsc.2
            (Expr.fvarsBelow_mono (by rw [hrPe]; exact (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1 ▸ Nat.le_add_right _ _)
              (Expr.WScoped.fvarsBelow hsc.1)),
          prefixVal_eq_setFs]
      have := hpa.2 _ _ hnst hpt k hkn h1 (by rw [hval]; rw [List.getElem_map] at h2; exact h2)
      rw [this, hval]
      exact (List.getElem_map ..).symm
  generalize genCls mC.M (Level.assign t.1.levelParams (lv φ us)) R.g R.rd DB Dc mc cvc = C
    at hD hmk hi hname hfC hlps hp1 hp2 hP ⊢
  -- the constructor's parameter telescope, a telescope of types both lists fit
  have hfC' : envC.find? ((C.D c).ctorName (C.m c) i) = some (.ctorInfo ctor.1 (C.D c).nP
      ((C.D c).nF (C.m c) i) iT0) := by rw [hname]; exact hfC
  obtain ⟨-, hlpd0, -, -⟩ := mC.wf.consts _ (ConLeche.Env.find?_mem hfC)
  have hlpd : ctor.1.type.allLevelParamsDefined ctor.1.levelParams = true := hlpd0
  obtain ⟨-, hrdC⟩ := (mC.lfp_ok _ hD).2.2.2.1
  obtain ⟨cv', iT', hf', -, -, hfwd, -⟩ := hrdC (C.m c) hmk i hi
  rw [hfC'] at hf'
  obtain rfl : ctor.1 = cv' := by injection hf' with h; injection h
  have hs : (ctor.1.type.stripPis ((C.D c).nP + (C.D c).nF (C.m c) i)).isSome = true := by
    obtain ⟨cv'', nPc, nF', iT'', hf'', bs, es, hstrip⟩ :=
      (mC.lfp_ok _ hD).2.2.2.2.1.2 (C.m c) hmk i hi
    rw [hfC'] at hf''
    obtain ⟨rfl, rfl, rfl, -⟩ : ctor.1 = cv'' ∧ (C.D c).nP = nPc ∧ (C.D c).nF (C.m c) i = nF' ∧
        iT0 = iT'' := by
      injection hf'' with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    rw [hstrip]; rfl
  have hsP := (stripPis_add_isSome _ _ hs).1
  have hT1 := hfwd (C.ψ c) _ hp1 hsP
  have hT2 := hfwd (C.ψ c) _ hp2 hsP
  have hTT : TeleTy (teleS mC.M (C.ψ c) (C.D c).nP ctor.1.type) := by
    have hct := (mC.const_ty _ _ hfC' ((C.D c).lps.map (C.ψ c))
      (by show _ = ctor.1.levelParams.length; rw [hlps]; simp)).1.1
    simp only [ConstantInfo.toConstantVal] at hct
    rw [hlps] at hct hlpd
    exact teleTy_of_WD _ hsP ((WD_congr_φ (ps := (C.D c).lps) (φ' := C.ψ c)
      (fun p hp => assign_map_of_mem _ hp) ρ₀ hlpd).mp hct)
  have hlen1 := hT1.length_eq
  have hlen2 := hT2.length_eq
  refine FitsS.eq_of_cond_getD hTT hT1 hT2 fun k hk h1 h2 => ?_
  have hk1 : k < (ys.take (C.D c).nP).length := by omega
  have hk2 : k < (C.ps c (xs.take (pp.rulePrefixAt c))).length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some] at h1 ⊢
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some] at h2 ⊢
  have hky : k < ys.length := by simp at hk1; omega
  have hyk : (ys.take (C.D c).nP)[k] = ys.getD k empty := by
    rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hky,
      Option.getD_some]
  rw [hyk] at h1 ⊢
  exact hP k hk2 (by simpa using hk) h1 h2

/-- **`GenRuleIn.fields`**: where the fired parameters agree with the recursor's off the point,
the fired fields fit the rule's declared fields at the recursor's prefix — at a nonzero width
the major's decoding (`carrier_case`, `mkInj`), at width `0` the parameters' equality
(`FitsS.eq_of_cond` on the constructor's parameter telescope, both parameter lists fitting it:
the fired one by the spine, the class's by `LfpCtorReads`'s forward clause) — then the
declared telescope (`GenDeclTele`). -/
theorem genRun_fields
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    {hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).Split}
    (hg : ConLeche.ClassGenScoped R.g)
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
    {rl : RecRule} (hrl : rl ∈ rules)
    (htele : GenDeclTele (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc
        mc cvc hC hCdef) hS out pp) R.g R.rd (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc
        mc cvc hC hCdef) rP ((out.map (·.1.name)).idxOf n)) :
    GenFieldsFit (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC
        hCdef) hS out pp) (consBlockRecsT pp 0 out envC) R.g R.rd φ cv mI rP rl
      ((out.map (·.1.name)).idxOf n) := by
  have hfitC := genRun_ctorFit R mC hC (hCdef := hCdef) (hS := hS) hL hM hO hown hsub hnames hpb φ
    hn hf hrl
  have hsp := genSpineS_of R hg (fun c _ => rfl) (hS := hS) φ hn hf
  have hc : (out.map (·.1.name)).idxOf n < out.length := (genRun_new_rows R hf hn).2.1
  have hag : AgreeOn envC mC.M
      (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef) hS out
        pp) :=
    agreeOn_recConsM (genRun_names_fresh R)
  have hext := envExtS_genRec R mC.wf
  intro us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsubst hsp' hpin hfit hfitj hpa j hxj hnm
  obtain ⟨hj, hMc, hpC, hfsC⟩ :=
    hfitC us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsubst hsp' hpin hfit hfitj j hxj hnm
  obtain ⟨hl, his, hti, hx⟩ := genMajor_of_split hS hc hsp hus hfit
  have hok := (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef
    (Level.assign cv.levelParams (lv φ us))).ok
  have hcl := hok.cl _ hc
  have hpl : (xs.take rP).length = rP := by
    rw [List.length_take, hxl, Nat.min_eq_left]
    rw [hsp.1, (hsp.2 us hus).1]
    exact (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef
      (Level.assign cv.levelParams (lv φ us))).hrP _ hc
  refine htele _ (xs.take rP) j hxj hj hl hpl _ ?_
  have hinj := genCtorInj_of hc hfitC
  obtain ⟨-, hlen, hci⟩ :=
    hinj us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsubst hsp' hpin hfit hfitj j hxj hnm
  by_cases hw0 : ((genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef
      (Level.assign cv.levelParams (lv φ us))).C.D ((out.map (·.1.name)).idxOf n)).w
      ((genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef
        (Level.assign cv.levelParams (lv φ us))).C.ψ ((out.map (·.1.name)).idxOf n)) = 0
  case neg =>
    rw [hci] at hx
    obtain ⟨j', fs', hf', heq⟩ :=
      hcl.carrier_case hl.2 (hok.lt_N hc) (TgtCls.idx_of_mem_Is hti) hx
    obtain ⟨rfl, rfl⟩ := hcl.mkInj _ hw0 _ (hok.lt_N hc) j (ys.drop cnP) j' fs' hj hf'.1 hlen
      hf'.2.1.length_eq heq
    exact hf'.2.1
  · -- at width `0` the constructor application is the point; the parameters agree
    have hpt : ctorApp (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc
        cvc hC hCdef) hS out pp) φ rl usj ys = pt := by
      rw [hci]; exact hcl.mkZero _ hw0 _ _ _
    have hpeq : ys.take cnP = (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC
        hCdef (Level.assign cv.levelParams (lv φ us))).C.ps ((out.map (·.1.name)).idxOf n)
        (xs.take rP) := by
      exact genRun_params_eq R mC hC (hCdef := hCdef) hg hL hM hO hown hsub φ hn hf hrl hus hfj hxl
        hpt hpa hpC hl.2
    rw [← hpeq]
    exact hfsC

end ConLeche.Model
