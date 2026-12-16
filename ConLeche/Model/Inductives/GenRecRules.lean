module

public import ConLeche.Model.Inductives.GenRecTyping
public import ConLeche.Model.Inductives.GenTypeRows
import ConLeche.Model.Inductives.GenRuleVal
public import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Model.Inductives.GenCallKit
import ConLeche.Model.Inductives.CtorCrest

public section

/-!
# The generated recursors' RULES on values (task NOTERM, wave B, L5 Gen bulk)

The rule side of the generated recursor stage: `GenRuleRows` (`GenRecLaw.lean`) at every
stored rule of a new recursor, the `rules` row of `GenRows` (`GenRecFinal.lean`).  The old file
read the stored rule as a λ-tower (`denote_openLamsM`, `genRuleTower`); here a stored rule is the
generated one (`GenRecRun.rule_at`), and its value at a fitting spine is the minor premise's slot
applied to the fields and the `ih` λs at the recursor leaves (`appList_classGenRule`, F1).

* `RuleSpine` — the binders and fit premises of `RecRuleLaw`'s ι conjunct (a use of the
  recursor, a use of the rule's constructor, the two spines fitting), with a conclusion `P`;
* `genRecMS`, `genGm` — the recursors' model and the family of a run (the backbone's
  `genRecM`/`genFamOf` at the run's names, positions and level parameters);
* `classRecOf_name`, `classRecOf_idx` — the generated rule calls, at class `t`, the recursor at
  family position `genRecIdx rd t` (model-free);
* `genRuleRowsS_of` — `GenRuleRows` from the run and four named rows:
  - `GenRuleDec` — the decoding at the rule frame (the constructor application is the class's
    injection of constructor `j`, the fields a decoding fit at the recursor's indices and a fit
    of the declared field telescope), or at motive universe `0` the right-hand side in the
    recursor's body: the old `genRows3_mem`/`genRows3_out`, `genRuleRaZ` (`GenRuleDec.lean`);
  - `GenRuleIhd` — the `ih` data reads alike at the recursors' and the constructors' model (the
    `ih` pieces name no recursor: `GenRuleFree`; lane: this file's successor);
  - `GenRuleCall` — every `ih` call fits its callee's telescope (`GenRuleRows`'s `hih`; lane F7,
    `hcall`);
  - `GenRuleOk` — the stored right-hand side's application clauses at `pre ++ fs` (lane F6, the
    rule's grading).
  The leaf equation, the shared prefix, the recursor spine's fit of the family's telescope and the
  right-hand-side row are proved here.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule TargetMajor BlockShape
  ClassGen ClassCtor ClassRead FEnv GenRecRun ClassGenScoped NestState ρ₀ σ₀ consBlockRecsT
  recLps mkFEnv)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The spine binders of a rule's ι conjunct -/

/-- **The binders and fit premises of `RecRuleLaw`'s ι conjunct** at the recursor `cv` (rule
prefix `rP`, major position `mI`) and its rule `rl`, with conclusion `P us usj xs ys cnP`. -/
@[expose] def RuleSpine (env : Env) (M : Name → List Nat → V) (φ : Name → Nat)
    (cv : ConstantVal) (mI rP : Nat) (rl : RecRule)
    (P : List Level → List Level → List V → List V → Nat → Prop) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
  ∀ (usj : List Level) (xs ys : List V),
    xs.length = mI → ys.length = cnP + RecRule.nfields rl →
    usj.length = cvj.levelParams.length →
    Level.substFn φ cvj.levelParams usj = Level.substFn φ cvj.levelParams
      (cmpLevels rl cnP cv cvj rP us) →
    SpineOk (M (RecRule.ctor rl) (lv φ usj)) ys →
    (ctorApp M φ rl usj ys = pt →
      IotaIndexPin M φ (cvj.type.instantiateLevelParams cvj.levelParams usj) ys.length ys cnP
        mI rP xs) →
    FitsS (teleS M φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us))
      (xs ++ [ctorApp M φ rl usj ys]) →
    FitsS (teleS M φ ys.length (cvj.type.instantiateLevelParams cvj.levelParams usj)) ys →
    P us usj xs ys cnP

/-! ## 2. The family and the recursors' model of a run -/

section Run

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **The family of a run** (`genFamOf` at the run's class data). -/
@[expose] noncomputable def genGm (Mc : Name → List Nat → V) (g : ClassGen) (rd : ClassRead)
    (K : Nat) (tys : Nat → Expr) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (hC : ∀ ψ, (genCls Mc ψ g rd DB Dc mc cvc).Ok Mc K)
    (hCdef : ∀ ψ, (genCls Mc ψ g rd DB Dc mc cvc).Def g.pre.length K)
    (ψ : Name → Nat) : GenFam V Mc K (genNT g rd) :=
  genFamOf Mc g rd K tys ψ (genCls Mc ψ g rd DB Dc mc cvc) (hC ψ) (hCdef ψ)

/-- **The recursors' model of a run** (`genRecM` at the run's names, positions and level
parameters). -/
@[expose] noncomputable def genRecMS (Mc : Name → List Nat → V) {K : Nat} {nT : Nat → Nat}
    (Gm : (Name → Nat) → GenFam V Mc K nT) (hS : ∀ ψ, (Gm ψ).Split)
    (out : List (ConstantVal × TargetMajor × List Expr)) (pp : BlockShape) :
    Name → List Nat → V :=
  genRecM Mc (out.map (·.1.name)) (recLps pp) (fun n => (out.map (·.1.name)).idxOf n)
    fun ψ => (Gm ψ).fam (hS ψ)

/-! ### The callees of the generated rules (model-free) -/

omit [SetTheory V] in
/-- At equal lengths, the recursor a generated rule calls at class `t` is the generated constant
at `genRecIdx rd t`. -/
theorem classRecOf_name {rd : ClassRead} {cvGs : List ConstantVal} {t : Nat} {r : Name}
    (hlen : cvGs.length = rd.recCls.length) (h : ConLeche.classRecOf rd.recCls cvGs t = some r) :
    r = (cvGs.getD (genRecIdx rd t) default).name := by
  unfold ConLeche.classRecOf at h
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [hlen] at hk
  simp only [genRecIdx, hk, Option.getD_some]

omit [SetTheory V] in
/-- **The callee's family position**: a generated rule's callee at class `t` is recursor
`genRecIdx rd t` of the stored family. -/
theorem classRecOf_idx (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    {t : Nat} {r : Name} (h : ConLeche.classRecOf R.rd.recCls R.cvGs t = some r) :
    r ∈ out.map (·.1.name) ∧ (out.map (·.1.name)).idxOf r = genRecIdx R.rd t := by
  have hrc := genRun_recCls_length R
  have hlo := R.out_length
  have hlG : R.cvGs.length = R.rd.recCls.length := by
    rw [hrc, (genRun_lengths R).2]
  obtain ⟨-, hlt⟩ := genRecIdx_spec h (by omega)
  have hre := classRecOf_name hlG h
  have hc : genRecIdx R.rd t < out.length := by omega
  obtain ⟨rc, cls, gty, rhss, -, -, hG, ho, -⟩ := R.out_at hc
  have hget : (out.map (·.1.name))[genRecIdx R.rd t]? = some r := by
    rw [List.getElem?_map, ho, hre]
    simp [List.getD_eq_getElem?_getD, hG]
  obtain ⟨hcl', hgc⟩ := List.getElem?_eq_some_iff.mp hget
  refine ⟨hgc ▸ List.getElem_mem hcl', ?_⟩
  rw [← hgc]
  exact List.Nodup.idxOf_getElem R.names_nodup _ hcl'

end Run

/-! ## 3. The rows of one rule -/

section Rows

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **The decoding at the rule frame** (the old `genRows3_mem`/`genRows3_out`): at a use of the
rule with fitting spines and its constructor the class's `j`-th, either the constructor
application is the class's injection of constructor `j` (below the class's constructor count)
at the fields, the fields are a decoding fit at the recursor's index tuple and fit the declared
field telescope (`x.tyD`) at the prefix; or the motive universe is `0` and the right-hand side
lies in the recursor's body at the spine (`GenRuleRows`'s `Prop` route). -/
@[expose] def GenRuleDec (M' Mc : Name → List Nat → V) (env₃ : Env) (g : ClassGen)
    (rd : ClassRead) {K : Nat} {nT : Nat → Nat} (Gm : (Name → Nat) → GenFam V Mc K nT)
    (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) (c : Nat) : Prop :=
  RuleSpine env₃ M' φ cv mI rP rl fun us usj xs ys cnP =>
    ∀ j, (g.ctors.getD (genClsOf rd c) [])[j]? = some (genCtorAt g rd c j) →
      RecRule.ctor rl = (genCtorAt g rd c j).cv.name →
      (j < (Gm (Level.assign cv.levelParams (lv φ us))).C.nCt c ∧
        ctorApp M' φ rl usj ys =
          (Gm (Level.assign cv.levelParams (lv φ us))).C.injX c j (ys.drop cnP) ∧
        (Gm (Level.assign cv.levelParams (lv φ us))).C.fit (xs.take rP) c
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.tupOf c (xs.drop rP)) j (ys.drop cnP) ∧
        FitsS (evalTele M' (Level.assign cv.levelParams (lv φ us)) (setFs σ₀ 0 (xs.take rP))
          (genCtorAt g rd c j).nF ρ₀ (genCtorAt g rd c j).tyD) (ys.drop cnP)) ∨
      ((Gm (Level.assign cv.levelParams (lv φ us))).ℓ = 0 ∧
        (ParamsAgree M' φ cv us rl usj xs ys cnP mI rP →
          appList (evalS M' φ ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us))
            (xs.take rP ++ ys.drop cnP) ∈ˢ
          (Gm (Level.assign cv.levelParams (lv φ us))).B c
            (xs.take rP ++ xs.drop rP ++ [ctorApp M' φ rl usj ys])))

/-- **The `ih` data reads alike** at the recursors' model and the constructors' (the `ih`
pieces name no recursor, `GenRuleFree`). -/
@[expose] def GenRuleIhd (M' Mc : Name → List Nat → V) (env₃ : Env) (g : ClassGen)
    (rd : ClassRead) (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) (c : Nat) :
    Prop :=
  RuleSpine env₃ M' φ cv mI rP rl fun us _ xs ys cnP => ∀ j,
    genIhd M' (Level.assign cv.levelParams (lv φ us)) g rd (xs.take rP) c j (ys.drop cnP) =
      genIhd Mc (Level.assign cv.levelParams (lv φ us)) g rd (xs.take rP) c j (ys.drop cnP)

/-- **Every `ih` call of the decoding fits its callee's telescope** (`GenRuleRows`'s `hih`):
at the constructor `j` decoding the major at the recursor's indices. -/
@[expose] def GenRuleCall (M' Mc : Name → List Nat → V) (env₃ : Env) {K : Nat} {nT : Nat → Nat}
    (Gm : (Name → Nat) → GenFam V Mc K nT) (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat)
    (rl : RecRule) (c : Nat) : Prop :=
  RuleSpine env₃ M' φ cv mI rP rl fun us _ xs ys cnP => ∀ j,
    j < (Gm (Level.assign cv.levelParams (lv φ us))).C.nCt c →
    (Gm (Level.assign cv.levelParams (lv φ us))).C.tupOf c (xs.drop rP) ∈ˢ
      (Gm (Level.assign cv.levelParams (lv φ us))).C.Is (xs.take rP) c →
    (Gm (Level.assign cv.levelParams (lv φ us))).C.fit (xs.take rP) c
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.tupOf c (xs.drop rP)) j (ys.drop cnP) →
    ∀ q ∈ (Gm (Level.assign cv.levelParams (lv φ us))).ihd (xs.take rP) c j (ys.drop cnP),
      q.t < K ∧ ∀ bs, FitsS q.tele bs →
        FitsS ((Gm (Level.assign cv.levelParams (lv φ us))).T q.t)
          (xs.take rP ++ q.is bs ++ [q.x bs])

/-- **The stored right-hand side's application clauses** at the prefix and the fields. -/
@[expose] def GenRuleOk (M' : Name → List Nat → V) (env₃ : Env) (φ : Name → Nat)
    (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) : Prop :=
  RuleSpine env₃ M' φ cv mI rP rl fun us usj xs ys cnP =>
    ParamsAgree M' φ cv us rl usj xs ys cnP mI rP →
    SpineOk (evalS M' φ ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us))
      (xs.take rP ++ ys.drop cnP)

/-- **`GenRuleRows` at a new rule, from the run and the four named rows** (see the module
docstring): the leaf equation (`genRecM_leaf`), the shared prefix (`GenRecRun.prefix_eq`), the
recursor spine's fit of the family's telescope (`genTypeRows`), the constructor's value in the
recursors' model (it is stored before the cons), and the right-hand-side row
(`appList_classGenRule` at the recursor leaves, `classRecOf_idx`). -/
theorem genRuleRowsS_of {Mc : Name → List Nat → V} {envC : Env}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (hg : ClassGenScoped R.g) {tys : Nat → Expr}
    (htys : ∀ c, c < out.length → tys c = (out.getD c default).1.type)
    {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : ∀ ψ, (genCls Mc ψ R.g R.rd DB Dc mc cvc).Ok Mc out.length}
    {hCdef : ∀ ψ, (genCls Mc ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    {hS : ∀ ψ, (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef ψ).Split}
    (φ : Name → Nat) {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules)
    (hdec : GenRuleDec (genRecMS Mc (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef) hS out pp)
      Mc (consBlockRecsT pp 0 out envC) R.g R.rd (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef)
      φ cv mI rP rl ((out.map (·.1.name)).idxOf n))
    (hihd : GenRuleIhd (genRecMS Mc (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef) hS out pp)
      Mc (consBlockRecsT pp 0 out envC) R.g R.rd φ cv mI rP rl ((out.map (·.1.name)).idxOf n))
    (hih : GenRuleCall (genRecMS Mc (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef) hS out pp)
      Mc (consBlockRecsT pp 0 out envC) (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef)
      φ cv mI rP rl ((out.map (·.1.name)).idxOf n))
    (hok : GenRuleOk (genRecMS Mc (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef) hS out pp)
      (consBlockRecsT pp 0 out envC) φ cv mI rP rl) :
    GenRuleRows (consBlockRecsT pp 0 out envC)
      (genRecMS Mc (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef) hS out pp) Mc φ n cv mI
      rP rl (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef) hS
      ((out.map (·.1.name)).idxOf n) := by
  -- the run at the recursor
  obtain ⟨c, t, gty, hc, ht, hidx, htn, hci, hlps, -, hgty, hty, hok0⟩ := R.new_find hf hn
  obtain ⟨rfl, rfl, rfl, -, rfl⟩ : t.1 = cv ∧ pp.majorIdxAt c = mI ∧ pp.rulePrefixAt c = rP ∧
      recKExpected pp t.2.1 = isK ∧ generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 = rules := by
    injection hci with h1 h2 h3 h4 h5; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  rw [hidx] at hdec hihd hih ⊢
  obtain ⟨i, ctor, x, gen, -, -, hxi, hxcv, hxnF, hrc, -, hrr, -, hgen, -, ⟨RR⟩⟩ :=
    R.rule_at ht hrl
  obtain ⟨hrP, hmI⟩ := R.prefix_eq hg hc
  obtain ⟨-, hnodup, -, -, hlpd, hres, -⟩ := ConLeche.classConstOk_inv hok0
  have hxe : genCtorAt R.g R.rd c i = x := by
    show (R.g.ctors.getD (R.rd.recCls.getD c 0) []).getD i default = x
    rw [List.getD_eq_getElem?_getD, hxi]; rfl
  have hnd : t.1.levelParams.Nodup := ConLeche.nodup_of_nameNodup hnodup
  have hmem : n ∈ out.map (·.1.name) := List.mem_map.mpr ⟨t, List.mem_of_getElem? ht, htn⟩
  have hfresh := genRun_names_fresh R
  have hag : AgreeOn envC Mc (genRecMS Mc (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef) hS
      out pp) := agreeOn_recConsM hfresh
  have htc : tys c = t.1.type := by rw [htys c hc, List.getD_eq_getElem?_getD, ht]; rfl
  have hgty' : ConLeche.classGenRecTy R.g (genClsOf R.rd c) = some (tys c) := by
    rw [htc, hty]; exact hgty
  obtain ⟨s, hs, hsl⟩ := genRun_motive R (c := c) (by simpa [ConLeche.tgtRs] using hc)
  have hpl := genRun_pre_length R hg
  have hmot : genMotPos R.g (genClsOf R.rd c) < R.g.pre.length := by
    show R.g.nP + (ConLeche.ClassRead.motiveSlot ⟨R.rd.slots, []⟩ (genClsOf R.rd c)).getD 0 < R.pre.length
    rw [hs, hpl]; exact Nat.add_lt_add_left hsl _
  have hresT : (tys c).constsResolve envC = true := by rw [htc]; exact hres
  obtain ⟨-, hTE, -⟩ := genTypeRows (hS := hS) hag hg hgty' hmot hresT
  intro us hus ψ TV rhs G
  refine ⟨?_, hrP, ?_⟩
  · show genRecM Mc (out.map (·.1.name)) (recLps pp) (fun n => (out.map (·.1.name)).idxOf n)
      (fun ψ => (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef ψ).fam (hS ψ)) n (lv φ us) = _
    rw [genRecM_leaf hmem, hidx, ← hlps]
  intro cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub TVj hsp hpin hfit hfitj pre fs
  have hxi' : (R.g.ctors.getD (genClsOf R.rd c) [])[i]? = some (genCtorAt R.g R.rd c i) := by
    rw [hxe]; exact hxi
  have hnm : RecRule.ctor rl = (genCtorAt R.g R.rd c i).cv.name := by rw [hxe, hxcv, hrc]
  have hdec' :=
    hdec us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp hpin hfit hfitj i hxi' hnm
  have hihd' := hihd us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp hpin hfit hfitj i
  have hok' := hok us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp hpin hfit hfitj
  -- the recursor spine at the stored type, at the level assignment
  have hfit' : FitsS (evalTele (genRecMS Mc (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef)
      hS out pp) ψ σ₀ (genNT R.g R.rd c + 1) ρ₀ (tys c)) (xs ++ [ctorApp (genRecMS Mc
      (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef) hS out pp) φ rl usj ys]) := by
    have h := hfit
    simp only [teleS] at h
    rw [evalTele_instLevels_assign hus _ ρ₀ hlpd, hmI] at h
    rw [htc]; exact h
  have hpre : xs.take (pp.rulePrefixAt c) ++ xs.drop (pp.rulePrefixAt c) = xs :=
    List.take_append_drop _ _
  have hpreL : (xs.take (pp.rulePrefixAt c)).length = R.g.pre.length := by
    rw [List.length_take, hxl, hmI, hrP]; omega
  have hfitT : FitsS (G.T c) (pre ++ xs.drop (pp.rulePrefixAt c) ++ [ctorApp
      (genRecMS Mc (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef) hS out pp) φ rl usj ys]) := by
    show FitsS ((G.fam (hS ψ)).T c) _
    rw [hpre]
    exact ((hTE ψ).fitsS_iff).mpr hfit'
  refine ⟨hfitT, ?_, hok'⟩
  rcases hdec' with ⟨hj, hci, hfitD, hfF⟩ | hprop
  case inr => exact Or.inr hprop
  have hIs : G.C.tupOf c (xs.drop (pp.rulePrefixAt c)) ∈ˢ G.C.Is pre c := by
    obtain ⟨-, hl, hids, -⟩ := hS ψ c hc _ _ hfitT
    have hrPG : G.rP = pre.length := hpreL.symm
    rw [hrPG, List.take_left' rfl] at hl
    rw [hrPG, List.take_left' rfl, List.drop_left' rfl] at hids
    exact TgtCls.tupOf_mem_Is hl hids
  have hih' := hih us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp hpin hfit hfitj i
    hj hIs hfitD
  refine Or.inl ⟨i, hj, hci, hfitD, hih', ?_⟩
  · -- the right-hand side row
    have hrhs : evalS (genRecMS Mc (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef) hS out pp)
        φ rhs = eval (genRecMS Mc (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef) hS out pp)
          ψ σ₀ ρ₀ gen := by
      show eval _ φ σ₀ ρ₀ ((RecRule.rhs rl).instantiateLevelParams t.1.levelParams us) = _
      rw [hrr]
      exact eval_instLevels_assign hus RR.hlp ρ₀
    -- the prefix fits the shared prefix
    obtain ⟨ifs, maj, -, hifl, -, hheq, -⟩ := evalTele_classGenRecTy
      (M := genRecMS Mc (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef) hS out pp) (φ := ψ)
      hg hgty' hmot σ₀ ρ₀
    have hfo := (FitsS_of_heq (by simp [hifl]; omega) hheq _).mp hfit'
    rw [List.append_assoc, ← hpre, List.append_assoc] at hfo
    have hxs := ((FitsS_openTele_append ρ₀ R.g.pre _ σ₀ 0 hpreL).mp hfo).1
    have hxm : genCtorAt R.g R.rd c i ∈ R.g.ctors.getD (genClsOf R.rd c) [] :=
      List.mem_of_getElem? hxi'
    have hgen : ConLeche.classGenRule R.g (ConLeche.classRecOf R.rd.recCls R.cvGs)
        (t.1.levelParams.map .param) (genClsOf R.rd c) (genCtorAt R.g R.rd c i) = some gen := by
      rw [hxe]; exact hgen
    have hN : ∀ t' r, ConLeche.classRecOf R.rd.recCls R.cvGs t' = some r →
        genRecMS Mc (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef) hS out pp r
            ((t.1.levelParams.map Level.param).map (Level.eval ψ)) =
          (G.fam (hS ψ)).leaf (genRecIdx R.rd t') := by
      intro t' r hr
      obtain ⟨hrm, hri⟩ := classRecOf_idx R hr
      show genRecM Mc (out.map (·.1.name)) (recLps pp) (fun n => (out.map (·.1.name)).idxOf n)
        (fun ψ => (genGm Mc R.g R.rd out.length tys DB Dc mc cvc hC hCdef ψ).fam (hS ψ)) r _ = _
      rw [genRecM_leaf hrm, hri, ← hlps, List.map_map]
      have hv : (t.1.levelParams.map (Level.eval ψ ∘ Level.param)) = lv φ us := by
        show t.1.levelParams.map (fun p => ψ p) = _
        exact map_assign_self hnd (by simpa [lv] using hus)
      rw [hv]
    rw [hrhs, appList_classGenRule hg hxm hgen _ hN hxs hfF, hihd']
    rfl

end Rows

end ConLeche.Model
