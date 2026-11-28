module

public import ConLeche.Model.Inductives.GenExtraRowsTU
public import ConLeche.Model.Inductives.GenClsSem
public import ConLeche.Model.Inductives.GenSplitRun
public import ConLeche.Model.Cover

public section

/-!
# The decoding row at every width, and the block install's two missing records
(task NOTERM, wave B, L5 Gen bulk phase 2, G2)

The decoding row `GenRuleDecS` (`GenRecRules.lean`) at a `Prop` class under a large eliminator
(class width `0`, motive universe `ℓ ≠ 0`) — the mechanical port of the old
`blockRuleDeclaredFit_sq` (`BlockRuleFit.lean`, deleted): the subsingleton criterion under the
counting guard, NOT a change of `RecRuleLawS`.

* `LfpPropFieldsS` — the old `BlockCtorFacts.srcProp` (`blockCtorFieldProp`/`srcVals_of_fit`) on
  values: at a `Prop`-valued block a constructor's fields are determined by its result indices,
  at ANY two parameter frames and hole tuples (every field is a truth value, the point, or a
  source of an index argument — the large-elimination criterion the block's check enforces);
* `GenPropCaseS` — at width `0` under a large eliminator, the class has at most one constructor
  (the counting guard, the old `genCount`) and the fired constructor's result indices at its OWN
  parameter frame are the recursor's indices (the ι rule's index pin `IotaIndexPinS` at the
  point, with `LfpResIdxS`: the old `blockRuleIdxPin_run`/`hpinW`);
* `GenWidthLS` — the width row reduced to the motive universe: `ℓ ≠ 0`, or the `ℓ = 0` route;
* `genRuleDecS_all` — `GenRuleDecS` at every width from `GenCtorFitS` (the fired constructor
  read at its class, `GenExtraRowsTU.lean`), `GenDeclTeleS`, `GenWidthLS`, and, at width `0`,
  `GenPropCaseS` and `LfpPropFieldsS`: the fired major lies in the carrier at the prefix and the
  recursor's index tuple (the split), decodes there (`carrier_case`), the decoding is the rule's
  constructor (at most one) at fields with the same result indices, hence the same fields.

The two block-install records the lane still takes (`LfpResIdxS`, `LfpCtorParsBackS`) are stated
here exactly, for `LfpCtorReadsS` to carry.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq projS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ClassGen ClassRead ClassGenScoped ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The block install's records -/

/-- **A recorded constructor's result indices are its stored type's conclusion arguments**
(the block install's record; `GenResIdxS`, `GenClsSem.lean`): past the `nP` parameters and the
`nF` fields the stored type is the member applied, and its arguments past the parameters, read
at the parameters and the fields, are the clause's `resIdx` at the carrier's holes. -/
@[expose] def LfpResIdxS {env : Env} (m : EnvModelS V env) (D : LfpDatumS V) : Prop :=
  GenResIdxS m D

/-- **A recorded constructor's parameter binders fit only at the block's parameters** (the
converse of `LfpCtorReadsS`'s parameter clause): a spine fitting the stored constructor type's
first `nP` binders fits the block's parameter telescope. -/
@[expose] def LfpCtorParsBackS (env : Env) (M : Name → List Nat → V) (D : LfpDatumS V) : Prop :=
  ∀ c, c < D.k → ∀ j, j < D.nctors c → ∀ (cv : ConstantVal) (iT : Name),
    env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT) →
    ∀ (ψ : Name → Nat) (ps : List V), (cv.type.stripPis D.nP).isSome = true →
      FitsS (teleS M ψ D.nP cv.type) ps → FitsS (D.params ψ) ps

/-- **At a `Prop`-valued block a constructor's fields are determined by its result indices**
(the old `BlockCtorFacts.srcProp`, the block's large-elimination criterion, on values): two
field spines, at any two parameter frames and hole tuples, with equal result indices, are equal.
-/
@[expose] def LfpPropFieldsS (D : LfpDatumS V) : Prop :=
  ∀ (ψ : Name → Nat), D.w ψ = 0 → ∀ m, m < D.N → ∀ j, j < D.nctors m →
  ∀ (ps ps' : List V) (X X' : Nat → V) (fs fs' : List V),
    FitsS (D.params ψ) ps → FitsS (D.params ψ) ps' →
    FitsS (D.fields ψ m j ps (D.holes ψ ps X)) fs →
    FitsS (D.fields ψ m j ps' (D.holes ψ ps' X')) fs' →
    D.resIdx ψ m j ps (D.holes ψ ps X) fs = D.resIdx ψ m j ps' (D.holes ψ ps' X') fs' →
    fs = fs'

/-! ## 2. The decoding row at every width -/

section Dec

variable {Mc : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}
  {Gm : (Name → Nat) → GenFamS V Mc K nT}

/-- **The width row, by the motive universe**: a large eliminator, or the `ℓ = 0` route (the
right-hand side in the recursor's body). -/
@[expose] def GenWidthLS (M' : Name → List Nat → V) (env₃ : Env)
    (Gm : (Name → Nat) → GenFamS V Mc K nT) (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat)
    (rl : RecRule) (c : Nat) : Prop :=
  RuleSpineS env₃ M' φ cv mI rP rl fun us usj xs ys cnP =>
    (Gm (Level.assign cv.levelParams (lv φ us))).ℓ ≠ 0 ∨
      ((Gm (Level.assign cv.levelParams (lv φ us))).ℓ = 0 ∧
        appList (evalS M' φ ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us))
            (xs.take rP ++ ys.drop cnP) ∈ˢ
          (Gm (Level.assign cv.levelParams (lv φ us))).B c
            (xs.take rP ++ xs.drop rP ++ [ctorApp M' φ rl usj ys]))

/-- **The `Prop` class under a large eliminator** (the old counting guard `genCount` and index
pin `hpinW`): at class width `0` and `ℓ ≠ 0` the class has at most one constructor, and the
fired constructor's result indices at its own parameter frame are the recursor's indices. -/
@[expose] def GenPropCaseS (M' : Name → List Nat → V) (env₃ : Env) (g : ClassGen)
    (rd : ClassRead) (Gm : (Name → Nat) → GenFamS V Mc K nT) (φ : Name → Nat) (cv : ConstantVal)
    (mI rP : Nat) (rl : RecRule) (c : Nat) : Prop :=
  RuleSpineS env₃ M' φ cv mI rP rl fun us _ xs ys cnP =>
    let G := Gm (Level.assign cv.levelParams (lv φ us))
    (G.C.D c).w (G.C.ψ c) = 0 → G.ℓ ≠ 0 →
    ∀ j, (g.ctors.getD (genClsOf rd c) [])[j]? = some (genCtorAt g rd c j) →
      RecRule.ctor rl = (genCtorAt g rd c j).cv.name →
      G.C.nCt c ≤ 1 ∧
      (G.C.D c).resIdx (G.C.ψ c) (G.C.m c) j (ys.take cnP)
          ((G.C.D c).holes (G.C.ψ c) (ys.take cnP) ((G.C.D c).carrier (G.C.ψ c) (ys.take cnP)))
          (ys.drop cnP) = xs.drop rP

/-- **`GenRuleDecS` at every width** (the old `blockRuleDeclaredFit_any`): injectivity at a
nonzero width, the subsingleton criterion at width `0` under a large eliminator, the `ℓ = 0`
route otherwise. -/
theorem genRuleDecS_all {M' : Name → List Nat → V} {env₃ : Env} {g : ClassGen} {rd : ClassRead}
    (hS : ∀ ψ, (Gm ψ).Split) {φ : Name → Nat} {cv : ConstantVal} {mI rP : Nat} {rl : RecRule}
    {c : Nat} (hc : c < K) (hsp : GenSpineS M' Gm φ cv mI rP c)
    (hfitC : GenCtorFitS M' env₃ g rd Gm φ cv mI rP rl c)
    (htele : GenDeclTeleS M' g rd Gm rP c)
    (hw : GenWidthLS M' env₃ Gm φ cv mI rP rl c)
    (hprop : GenPropCaseS M' env₃ g rd Gm φ cv mI rP rl c)
    (hpf : ∀ ψ, LfpPropFieldsS ((Gm ψ).C.D c)) :
    GenRuleDecS M' Mc env₃ g rd Gm φ cv mI rP rl c := by
  intro us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp' hpin hfit hfitj j hxj hnm
  rcases hw us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp' hpin hfit hfitj with
    hℓ | hprop0
  case inr => exact Or.inr hprop0
  refine Or.inl ?_
  have hinj := genCtorInj_of hc hfitC
  obtain ⟨hj, hlen, hci⟩ :=
    hinj us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp' hpin hfit hfitj j hxj hnm
  obtain ⟨-, -, hpC, hfsC⟩ :=
    hfitC us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp' hpin hfit hfitj j hxj hnm
  obtain ⟨hl, his, hti, hx⟩ := genMajor_of_split hS hc hsp hus hfit
  have hok := (Gm (Level.assign cv.levelParams (lv φ us))).ok
  have hcl := hok.cl c hc
  rw [hci] at hx
  obtain ⟨j', fs', hf', heq⟩ :=
    hcl.carrier_case hl.2 (hok.lt_N hc) (TgtClsS.idx_of_mem_Is hti) hx
  have hpl : (xs.take rP).length = rP := by
    rw [List.length_take, hxl, Nat.min_eq_left]
    have hmI := hsp.1
    have hrP := ((hsp.2 us hus).1)
    have := (Gm (Level.assign cv.levelParams (lv φ us))).hrP c hc
    omega
  have hfin : (Gm (Level.assign cv.levelParams (lv φ us))).C.fit (xs.take rP) c
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.tupOf c (xs.drop rP)) j (ys.drop cnP) := by
    by_cases hw0 : ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).w
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c) = 0
    · -- the subsingleton criterion: one constructor, fields fixed by the result indices
      obtain ⟨hct, hres⟩ :=
        hprop us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp' hpin hfit hfitj hw0 hℓ
          j hxj hnm
      have hj' : j' = j := by
        have h1 : j' < (Gm (Level.assign cv.levelParams (lv φ us))).C.nCt c := hf'.1
        have h2 : j < (Gm (Level.assign cv.levelParams (lv φ us))).C.nCt c := hj
        omega
      subst hj'
      have hri' := hcl.resIdxFit _ _ hl.2 _ (hok.lt_N hc) j' hf'.1 fs' hf'.2.1
      have hre : ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).resIdx
            ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)
            ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j'
            ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c (xs.take rP))
            (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).holes
              ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)
              ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c (xs.take rP))
              (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).carrier
                ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)
                ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c (xs.take rP)))) fs'
          = xs.drop rP :=
        TgtClsS.eq_of_projS_tupOf hok hc hl his hri' fun l hl' => hf'.2.2.2 l hl'
      have hfe := hpf _ _ hw0 _ (hok.lt_N hc) j' hf'.1 _ _ _ _ _ _ hpC hl.2 hfsC hf'.2.1
        (hres.trans hre.symm)
      rw [hfe]
      exact hf'
    · obtain ⟨rfl, rfl⟩ := hcl.mkInj _ hw0 _ (hok.lt_N hc) j (ys.drop cnP) j' fs' hj hf'.1 hlen
        hf'.2.1.length_eq heq
      exact hf'
  refine ⟨hj, hci, hfin, ?_⟩
  exact htele _ (xs.take rP) j hxj hj hl hpl _ hfin.2.1

end Dec

/-! ## 3. The declared telescope from the declared readings -/

/-- `evalTele` reads alike in two models agreeing on `env` at a telescope resolving there, the
free variables' annotations forgotten (`eval_congr_M_rnf`). -/
theorem evalTele_congr_M_rnf {env : Env} {M M' : Name → List Nat → V} {φ : Name → Nat}
    (hM : AgreeOn env M M') {σ : Nat → V} :
    ∀ (n : Nat) (ρ : BVarIdx → V) {e : Expr}, RNF env e →
      evalTele M φ σ n ρ e = evalTele M' φ σ n ρ e
  | 0, _, _, _ => rfl
  | n + 1, ρ, .forallE A B, h => by
    have hA : RNF env A := by
      simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h ⊢
      exact h.1
    have hB : RNF env B := by
      simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h ⊢
      exact h.2
    simp only [evalTele]
    rw [eval_congr_M_rnf hM _ hA]
    congr 1; funext a
    exact evalTele_congr_M_rnf hM n (push a ρ) hB
  | n + 1, ρ, .bvar _, _ | n + 1, ρ, .fvar _ _, _ | n + 1, ρ, .sort _, _
  | n + 1, ρ, .const _ _, _ | n + 1, ρ, .app _ _, _ | n + 1, ρ, .lam _ _, _
  | n + 1, ρ, .letE _ _ _, _ | n + 1, ρ, .lit _, _ | n + 1, ρ, .proj _ _ _, _ => by
    simp only [evalTele]
    congr 1; funext _
    exact evalTele_congr_M_rnf hM n ρ (e := .bvar 0) rfl

/-- **`GenDeclTeleS` from the declared readings** (`GenDeclS.fit_iff`, `GenSplitRun.lean`, at the
constructors' model) moved to any model agreeing with it on `env`, the declared types resolving
there (`RNF`). -/
theorem genDeclTele_of_decl {env : Env} {m : EnvModelS V env} {K : Nat} {nT : Nat → Nat}
    {Gm : (Name → Nat) → GenFamS V m.M K nT} {M' : Name → List Nat → V} {g : ClassGen}
    {rd : ClassRead} {c : Nat} (hag : AgreeOn env m.M M')
    (hdecl : ∀ ψ j, j < (Gm ψ).C.nCt c → GenDeclS m ψ g rd (Gm ψ).C c j)
    (hrnf : ∀ j, j < (g.ctors.getD (genClsOf rd c) []).length →
      RNF env (genCtorAt g rd c j).tyD) :
    GenDeclTeleS M' g rd Gm g.pre.length c := by
  intro ψ pre j hxj hj hl hpl fs hfs
  have hjl : j < (g.ctors.getD (genClsOf rd c) []).length :=
    (List.getElem?_eq_some_iff.mp hxj).1
  rw [← evalTele_congr_M_rnf hag _ _ (hrnf j hjl)]
  exact ((hdecl ψ j hj).fit_iff pre hpl hl fs).mpr hfs

/-! ## 4. The rule's levels row at a run -/

omit [SetTheory V] in
/-- **`RecRuleLevelsS` at a new rule of a run**: a member rule fires `.plain`; an outside rule
fires `.nested` at its major's levels, whose count is the constructor's level count
(`hout`, the outside class's record). -/
theorem genRuleLevels_of {envI envC : Env} {pp : ConLeche.BlockShape} {nb : Bool}
    {pos : ConLeche.NestState} {block : List ConstantInfo}
    {out : List (ConstantVal × ConLeche.TargetMajor × List Expr)}
    (R : ConLeche.GenRecRun .verified (ConLeche.mkFEnv envI) envI (ConLeche.mkFEnv envC) pp nb
      pos block out)
    {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : envC.find? n = none)
    (hf : (ConLeche.consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules)
    (hout : (R.g.cls.getD (R.rd.recCls.getD ((out.map (·.1.name)).idxOf n) 0) default).member =
        none → ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
      (ConLeche.consBlockRecsT pp 0 out envC).find? (RecRule.ctor rl) =
        some (.ctorInfo cvj cnP cnF iT) →
      (R.g.cls.getD (R.rd.recCls.getD ((out.map (·.1.name)).idxOf n) 0) default).lvls.length =
        cvj.levelParams.length) :
    RecRuleLevelsS (ConLeche.consBlockRecsT pp 0 out envC) rl := by
  obtain ⟨c, t, gty, -, ht, hidx, -, hci, -, hM, -⟩ := R.new_find hf hn
  have hrules : rules = ConLeche.generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 := by
    injection hci
  subst hrules
  obtain ⟨i, ctor, x, gen, -, -, -, -, -, -, -, -, hfire, -⟩ := R.rule_at ht hrl
  cases hm : t.2.1.member with
  | some _ =>
    rw [hm] at hfire
    exact recRuleLevelsS_plain hfire
  | none =>
    rw [hm] at hfire
    refine recRuleLevelsS_nested hfire fun cvj cnP cnF iT hfc => ?_
    rw [hidx] at hout
    rw [← hM] at hout
    exact hout hm cvj cnP cnF iT hfc

/-! ## 5. A run's class readings, and the class datum's levels -/

/-- **Every class of a run is read** (`GenClsReadS`): a member class from the block's link, an
outside class from its record (the case split of `genFamOf_split_run`). -/
theorem genClsReadS_run {envC : Env} {mC : EnvModelS V envC} {g : ClassGen} {rd : ClassRead}
    {K : Nat} {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} (hg : ClassGenScoped g) (hL : GenBlockLinkS mC g rd K DB)
    (hO : GenOutLinkS mC g rd K DB Dc mc cvc) (ψ : Name → Nat) {c : Nat} (hc : c < K) :
    GenClsReadS mC ψ g rd (genClsS mC.M ψ g rd DB Dc mc cvc) c := by
  cases hm : (genCi g rd c).member with
  | some t => exact genClsReadS_member hg hL hc hm
  | none =>
    obtain ⟨hrec, hul, hlen, hix, hids⟩ := hO c hc hm
    exact genClsReadS_out hm hrec hul hlen hix (hids ψ)

/-- **An owned recorded block's level parameters are distinct** (`LfpOwn.lvlNodup` at a member,
whose stored levels are the block's by `LfpReadsS`). -/
theorem lfpOwn_lps_nodup {env : Env} {m : EnvModelS V env} {D : LfpDatumS V}
    (hD : D ∈ m.lfpBlocks) (hown : LfpOwn env D) {mm : Nat} (hmm : mm < D.k) : D.lps.Nodup := by
  obtain ⟨cv, caps, hf, hnd⟩ := hown.lvlNodup mm hmm
  obtain ⟨cv', caps', hf', hl', -⟩ := (m.lfp_ok D hD).2.2.1 mm hmm
  rw [hf] at hf'
  obtain rfl : cv = cv' := by injection hf' with h; injection h
  rw [← hl']; exact hnd

end ConLeche.Model
