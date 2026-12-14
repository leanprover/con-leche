module

public import ConLeche.Model.Inductives.GenSplitRun
import ConLeche.Model.Inductives.GenRunRows
public import ConLeche.Verify.Inductives.GenRunFacts
import ConLeche.Model.Env.CanonCrest
import ConLeche.Verify.Level
public import ConLeche.Model.Inductives.GenRecExtra

public section

/-!
# The model-free rows of the generated stage, at a run (Gen bulk phase 2, sub-lane G1)

The rows of `GenStageInputs`/`GenRuleIn` (`GenRecStageRun.lean`) that read only the run and
the class records, each stated with the field's own type:

* `genCtorNamesS_of` — `GenStageInputs.names` from the class majors' constructor names being
  distinct (`GenMajNames`);
* `genRun_nCtS` — `GenStageInputs.nCt`, from the member constructors' link (`GenMemCtors`)
  and the outside records (`GenOutLink`);
* `genRun_levels` — `GenRuleIn.levels`, from the outside records;
* `genRun_ctorId` — `GenRuleIn.ctorId`, from the member constructors' link and the outside
  records.

`GenMajNames` and `GenMemCtors` are the block install's (the member constructors are the
block's, stored by `consBlockCtors`; an outside major's are its inductive's).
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

/-- **The class majors' constructor names are distinct** (model-free; the block install: a
member's constructors are the block's, declared at distinct names; an outside major's are its
inductive's). -/
@[expose] def GenMajNames (g : ClassGen) : Prop :=
  ∀ cls, ((g.cls.getD cls default).ctors.map (·.1.name)).Nodup

/-- **A member class's constructors are the block datum's** (the block install): below the
class's constructor count, the datum's `i`-th constructor name is the major's `i`-th, stored at
its field count; the datum has the major's constructor count. -/
@[expose] def GenMemCtors (envC : Env) (g : ClassGen) (rd : ClassRead) (K : Nat)
    (DB : LfpDatum V) : Prop :=
  ∀ c, c < K → ∀ t, (genCi g rd c).member = some t →
    DB.nctors t = (genCi g rd c).ctors.length ∧
    ∀ i ctor, (genCi g rd c).ctors[i]? = some ctor →
      DB.ctorName t i = ctor.1.name ∧
      ∃ nP iT, envC.find? ctor.1.name = some (.ctorInfo ctor.1 nP ctor.2 iT)

/-- **`GenStageInputs.names`** from the majors' distinct constructor names. -/
theorem genCtorNamesS_of
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (h : GenMajNames R.g) : GenCtorNames R.g :=
  fun cls => R.ctor_names_nodup (h cls)

/-- **`GenStageInputs.nCt`**: a class's constructor count (its datum's) is the generator's. -/
theorem genRun_nCtS
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc) :
    ∀ ψ c, c < out.length → ∀ j, j < (genCls mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      j < (R.g.ctors.getD (genClsOf R.rd c) []).length := by
  intro ψ c hc j hj
  rw [R.ctors_length]
  change j < (genCi R.g R.rd c).ctors.length
  simp only [TgtCls.nCt] at hj
  cases hm : (genCi R.g R.rd c).member with
  | some t =>
    have hs : (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true := by
      simp only [genCi] at hm; rw [hm]; rfl
    obtain ⟨h1, -, h3, -⟩ := genClsS_member (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
      (mc := mc) (cvc := cvc) hs
    rw [h1, h3] at hj
    have ht : ((R.g.cls.getD (genClsOf R.rd c) default).member).getD 0 = t := by
      simp only [genCi] at hm; rw [hm]; rfl
    rw [ht, (hM c hc t hm).1] at hj
    exact hj
  | none =>
    obtain ⟨h1, -, h3, -⟩ := genClsS_out (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
      (mc := mc) (cvc := cvc) (g := R.g) (rd := R.rd) (c := c) hm
    rw [h1, h3] at hj
    rw [(hO c hc hm).1.hlen]
    exact hj

/-- **A new recursor's data**: its family position, its stored entry, its rules the class's
generated ones, its major the generator's class. -/
theorem genRun_rule_mem
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    ∃ t, (out.map (·.1.name)).idxOf n < out.length ∧
      out[(out.map (·.1.name)).idxOf n]? = some t ∧
      rl ∈ generatedRules (pp.rulePrefixAt ((out.map (·.1.name)).idxOf n)) t.2.1 t.2.2 ∧
      t.2.1 = genCi R.g R.rd ((out.map (·.1.name)).idxOf n) := by
  obtain ⟨c, t, gty, hc, ht, hidx, -, hci, -, hmaj, -⟩ := R.new_find hf hn
  injection hci with _ _ _ _ hrules
  subst hidx
  exact ⟨t, hc, ht, hrules ▸ hrl, hmaj⟩

/-- **An outside major's constructor, at the post-recursor environment**: the rule's
constructor is stored there as the record's, at the record's level parameters. -/
theorem genRun_out_ctor
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    {c : Nat} (hc : c < out.length) (hm : (genCi R.g R.rd c).member = none)
    {i : Nat} {ctor : ConstantVal × Nat} (hctor : (genCi R.g R.rd c).ctors[i]? = some ctor) :
    i < (Dc c).nctors (mc c) ∧ (Dc c).ctorName (mc c) i = ctor.1.name ∧
      (∃ iT, (consBlockRecsT pp 0 out envC).find? ctor.1.name =
        some (.ctorInfo ctor.1 (genCi R.g R.rd c).nPc ctor.2 iT)) ∧
      ctor.1.levelParams = (cvc c).levelParams ∧
      (genCi R.g R.rd c).lvls.length = (cvc c).levelParams.length := by
  obtain ⟨hrec, hul, -⟩ := hO c hc hm
  obtain ⟨hi, ⟨iT, hfC⟩, -, -, hlpC, hlpI⟩ := hrec.ctor_at hctor
  have hname : (Dc c).ctorName (mc c) i = ctor.1.name := by
    have := ConLeche.Env.find?_name hfC
    exact this.symm
  refine ⟨hi, hname, ⟨iT, ?_⟩, by rw [hlpC, hlpI], hul⟩
  rw [← hname]
  exact (envExtS_genRec R mC.wf).find _ _ hfC

/-- **`GenRuleIn.levels`**: a new rule's constructor takes the rule's levels (plain at a member
major, the major's levels at an outside one). -/
theorem genRun_levels
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) : RecRuleLevels (consBlockRecsT pp 0 out envC) rl := by
  obtain ⟨t, hc, ht, hrl', hmaj⟩ := genRun_rule_mem R hn hf hrl
  intro cvj cnP cnF iT hfj
  refine ConLeche.recFireLevelCount_generated hrl' fun hm => ?_
  obtain ⟨i, ctor, -, -, hctor, -, -, -, -, hrc, -⟩ := R.rule_at ht hrl'
  rw [hmaj] at hctor hm ⊢
  obtain ⟨-, -, ⟨iT', hf3⟩, hlp, hul⟩ := genRun_out_ctor R mC hO hc hm hctor
  rw [hrc, hf3] at hfj
  obtain rfl : ctor.1 = cvj := by
    injection hfj with h; injection h
  rw [hul, hlp]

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

/-- **`GenRuleIn.ctorId`**: the rule's constructor is its class's `j`-th, its field count the
stored one, the class's datum's capability records at the post-recursor environment. -/
theorem genRun_ctorId
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    (hL : GenBlockLink mC R.g R.rd out.length DB) (hM : GenMemCtors envC R.g R.rd out.length DB)
    (hO : GenOutLink mC R.g R.rd out.length DB Dc mc cvc)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    GenCtorId (consBlockRecsT pp 0 out envC)
      (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) rl
      ((out.map (·.1.name)).idxOf n) := by
  obtain ⟨t, hc, ht, hrl', hmaj⟩ := genRun_rule_mem R hn hf hrl
  obtain ⟨i, ctor, -, -, hctor, -, -, -, -, hrc, hrn, -⟩ := R.rule_at ht hrl'
  rw [hmaj] at hctor
  generalize (out.map (·.1.name)).idxOf n = c at hc ht hrl' hmaj hctor ⊢
  have hext := envExtS_genRec R mC.wf
  have hcaps : ∀ D, D ∈ mC.lfpBlocks → LfpCaps (consBlockRecsT pp 0 out envC) D := fun D hD =>
    (LfpOk.transport mC.wf (M' := mC.M) (fun _ _ => rfl)
      (fun n ci hf _ => hext.find n ci hf) (mC.lfp_ok D hD)).2.2.2.2.1
  intro ψ
  have ⟨hD, hm, hi, hname, hnF, iT, hfc⟩ := genRun_ctor_cls R mC hL hM hO ψ hc hctor
  refine ⟨i, hi, hrc.trans hname.symm, ?_, hcaps _ hD, hm⟩
  intro cvj cnP cnF iT' hfj
  rw [hrc, hext.find _ _ hfc] at hfj
  exact hrn.trans (hnF.trans (ConstantInfo.ctorInfo.inj (Option.some.inj hfj)).2.2.1)

end ConLeche.Model
