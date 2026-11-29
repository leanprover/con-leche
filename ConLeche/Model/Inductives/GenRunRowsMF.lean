module

public import ConLeche.Model.Inductives.GenRecFinal
public import ConLeche.Model.Inductives.GenSplitRun
public import ConLeche.Model.Inductives.GenExtraRowsTU
public import ConLeche.Model.Inductives.GenRunRows
import ConLeche.Model.Inductives.GenRecPreRun
public import ConLeche.Verify.Inductives.GenRunFacts
import ConLeche.Model.Env.CanonCrestS
import ConLeche.Model.Inductives.GenRecStage
import ConLeche.Verify.Level

public section

/-!
# The model-free rows of the generated stage, at a run (Gen bulk phase 2, sub-lane G1)

The rows of `GenStageInputsS`/`GenRuleInS` (`GenRecStageRun.lean`) that read only the run and
the class records, each stated with the field's own type:

* `genCtorNamesS_of` — `GenStageInputsS.names` from the class majors' constructor names being
  distinct (`GenMajNamesS`);
* `genRun_nCtS` — `GenStageInputsS.nCt`, from the member constructors' link (`GenMemCtorsS`)
  and the outside records (`GenOutLinkS`);
* `genRun_levels` — `GenRuleInS.levels`, from the outside records;
* `genRun_ctorId` — `GenRuleInS.ctorId`, from the member constructors' link and the outside
  records;
* `genRun_motLev` — `GenRuleInS.motLev`, from the stored type's own inference (its conclusion
  infers to `Sort elim`, `classGenRecTy_conclSort_plain`, and to the `motiveLevel?` sort,
  `storedMotive_sort`).

`GenMajNamesS` and `GenMemCtorsS` are the block install's (the member constructors are the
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
@[expose] def GenMajNamesS (g : ClassGen) : Prop :=
  ∀ cls, ((g.cls.getD cls default).ctors.map (·.1.name)).Nodup

/-- **A member class's constructors are the block datum's** (the block install): below the
class's constructor count, the datum's `i`-th constructor name is the major's `i`-th, stored at
its field count; the datum has the major's constructor count. -/
@[expose] def GenMemCtorsS (envC : Env) (g : ClassGen) (rd : ClassRead) (K : Nat)
    (DB : LfpDatumS V) : Prop :=
  ∀ c, c < K → ∀ t, (genCi g rd c).member = some t →
    DB.nctors t = (genCi g rd c).ctors.length ∧
    ∀ i ctor, (genCi g rd c).ctors[i]? = some ctor →
      DB.ctorName t i = ctor.1.name ∧
      ∃ nP iT, envC.find? ctor.1.name = some (.ctorInfo ctor.1 nP ctor.2 iT)

/-- **`GenStageInputsS.names`** from the majors' distinct constructor names. -/
theorem genCtorNamesS_of
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (h : GenMajNamesS R.g) : GenCtorNamesS R.g :=
  fun cls => R.ctor_names_nodup (h cls)

/-- **`GenStageInputsS.nCt`**: a class's constructor count (its datum's) is the generator's. -/
theorem genRun_nCtS
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} (hM : GenMemCtorsS envC R.g R.rd out.length DB)
    (hO : GenOutLinkS mC R.g R.rd out.length DB Dc mc cvc) :
    ∀ ψ c, c < out.length → ∀ j, j < (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).nCt c →
      j < (R.g.ctors.getD (genClsOf R.rd c) []).length := by
  intro ψ c hc j hj
  rw [R.ctors_length]
  change j < (genCi R.g R.rd c).ctors.length
  simp only [TgtClsS.nCt] at hj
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
    (mC : EnvModelS V envC) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} (hO : GenOutLinkS mC R.g R.rd out.length DB Dc mc cvc)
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

/-- **`GenRuleInS.levels`**: a new rule's constructor takes the rule's levels (plain at a member
major, the major's levels at an outside one). -/
theorem genRun_levels
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} (hO : GenOutLinkS mC R.g R.rd out.length DB Dc mc cvc)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) : RecRuleLevelsS (consBlockRecsT pp 0 out envC) rl := by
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

/-- **`GenRuleInS.ctorId`**: the rule's constructor is its class's `j`-th, its field count the
stored one, the class's datum's capability records at the post-recursor environment. -/
theorem genRun_ctorId
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    (hL : GenBlockLinkS mC R.g R.rd out.length DB) (hM : GenMemCtorsS envC R.g R.rd out.length DB)
    (hO : GenOutLinkS mC R.g R.rd out.length DB Dc mc cvc)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    GenCtorIdS (consBlockRecsT pp 0 out envC)
      (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) rl
      ((out.map (·.1.name)).idxOf n) := by
  obtain ⟨t, hc, ht, hrl', hmaj⟩ := genRun_rule_mem R hn hf hrl
  obtain ⟨i, ctor, -, -, hctor, -, -, -, -, hrc, hrn, -⟩ := R.rule_at ht hrl'
  rw [hmaj] at hctor
  generalize (out.map (·.1.name)).idxOf n = c at hc ht hrl' hmaj hctor ⊢
  have hext := envExtS_genRec R mC.wf
  have hcaps : ∀ D, D ∈ mC.lfpBlocks → LfpCapsS (consBlockRecsT pp 0 out envC) D := fun D hD =>
    (LfpOkS.transport mC.wf (M' := mC.M) (fun _ _ => rfl)
      (fun n ci hf _ => hext.find n ci hf) (mC.lfp_ok D hD)).2.2.2.2.1
  intro ψ
  change ∃ j, j < (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).nCt c ∧
    RecRule.ctor rl = ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c).ctorName
      ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).m c) j ∧
    (∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
      (consBlockRecsT pp 0 out envC).find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
        RecRule.nfields rl = cnF) ∧
    LfpCapsS (consBlockRecsT pp 0 out envC) ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c) ∧
    (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).m c < ((genClsS mC.M ψ R.g R.rd DB Dc mc cvc).D c).k
  simp only [TgtClsS.nCt]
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
    obtain ⟨hname, nP, iT, hfC⟩ := hall i ctor hctor
    have hi : i < DB.nctors tm := by rw [hnct]; exact (List.getElem?_eq_some_iff.mp hctor).1
    refine ⟨i, hi, by rw [hrc, hname], fun cvj cnP cnF iT' hfj => ?_, hcaps _ hL.hD,
      (hL.mem c hc tm hm).1⟩
    rw [hrc, hext.find _ _ hfC] at hfj
    injection hfj with h; injection h with _ _ h3
    rw [hrn, h3]
  | none =>
    obtain ⟨h1, -, h3, -⟩ := genClsS_out (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
      (mc := mc) (cvc := cvc) (g := R.g) (rd := R.rd) (c := c) hm
    rw [h1, h3]
    obtain ⟨hi, hname, ⟨iT, hf3⟩, -, -⟩ := genRun_out_ctor R mC hO hc hm hctor
    obtain ⟨hrec, -⟩ := hO c hc hm
    refine ⟨i, hi, by rw [hrc, hname], fun cvj cnP cnF iT' hfj => ?_, hcaps _ hrec.hD,
      hrec.hmm⟩
    rw [hrc, hf3] at hfj
    injection hfj with h; injection h with _ _ h3
    rw [hrn, h3]

/-- **`GenRuleInS.motLev`**: the stored type's motive level, at any use, evaluates to the
family's motive universe (the generator's elimination level at the recursor's assignment). -/
theorem genRun_motLev
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (hg : ConLeche.ClassGenScoped R.g) (mC : EnvModelS V envC) {DB : LfpDatumS V}
    {Dc : Nat → LfpDatumS V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length) (φ : Name → Nat)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules)) :
    GenMotLevS (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) φ cv mI rP := by
  intro us hus pre idx rest body u h1 h2 h3
  obtain ⟨c, t, gty, hc, ht, -, -, hci, hlps, -, hgty, hty, hok⟩ := R.new_find hf hn
  injection hci with hcv hmI' hrP'
  subst hcv hmI' hrP'
  obtain ⟨pre0, idx0, rest0, body0, u0, g1, g2, g3, rfl⟩ :=
    ConLeche.motiveLevel?_instLevels _ _ h1 h2 h3
  obtain ⟨hrP, hmI⟩ := R.prefix_eq hg hc
  obtain ⟨-, -, -, hfv, -, -, S, -, hinf, -⟩ := ConLeche.classConstOk_inv hok
  have hcl : R.rd.recCls.length = out.length := by
    rw [genRun_recCls_length R, R.out_length]
  obtain ⟨s, hs⟩ := ConLeche.classRead_recCls_motive R.hrd (R.rd.recCls.getD c 0) (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _)
  rw [hty] at hfv hinf g1
  obtain ⟨fvs, o, hop, hinfo, -⟩ := classGenRecTy_conclSort_plain (envK := envC) hg (s := s) hs
    hgty hfv hinf
  rw [← hmI] at hop hinfo
  obtain ⟨hinfu, -⟩ := ConLeche.storedMotive_sort hinf hop (by omega) g1 g2 g3
  rw [hinfo] at hinfu
  have hu0 : u0 = R.g.elim := by
    injection hinfu with h; injection h with h; exact h.symm
  subst hu0
  show Level.eval φ (Level.subst t.1.levelParams us R.g.elim) =
    Level.eval (Level.assign t.1.levelParams (lv φ us)) R.g.elim
  rw [ConLeche.Level.eval_subst]
  change Level.eval _ (ConLeche.structElimLevel pp.elim pp.large) =
    Level.eval _ (ConLeche.structElimLevel pp.elim pp.large)
  unfold ConLeche.structElimLevel
  cases hl : pp.large with
  | false => rfl
  | true =>
    simp only [ite_true, Level.eval]
    refine (ConLeche.Sem.assign_map_eval φ t.1.levelParams us hus pp.elim ?_).symm
    rw [hlps, recLps, hl]; exact List.mem_cons_self

end ConLeche.Model
