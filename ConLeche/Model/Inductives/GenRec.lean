module

public import ConLeche.Model.Env.EnvModel
public import ConLeche.SetModel.RecFam

public section

/-!
# The generated recursor stage on values (task NOTERM, wave B, L5 Gen)

The recursors' stage of the uniform block install, with set-valued leaves.  The old stage
(`GenRecFinal.genRecStage` over `BlockRecData.blockRecStaged_dataR`,
`BlockRecAssembly.blockRecStaged_runR`) installs a Term leaf per recursor — the projection of a
Σ'-chain CHOICE of a tuple satisfying the spelled ι equations (`blockRecAV`) — and proves the
family premise `BlockRecPre` (types formed, equations truth values and graded, a candidate
tuple: `genRecPre_hCand` through the graph producer `graphRecPre_coreR`).  Here the leaf IS the
graph producer's candidate: recursor `c`'s value is `RecFam.leaf` (`SetModel/RecFam.lean`,
the kit's recursor over the recursor type's value telescope, `recTele`).  So:

* there is no equation list (`iotaEqsAV`, `blockRecEqs`, `heqB`, `heqP`, `hEq`), no chain
  frame (`chainFrame`, `liftEsK`, `interp_Rb_chain`), no leaf closedness or parameter footprint
  (`BlockRecLeafOk.closed`/`par`/`wd`);
* the stage's obligation is `BlockRecStaged`: a model at the recursors' environment agreeing
  with the old one on its names (the old third clause, `denote` stability, is `eval_congr_M`);
* the generic stage is `blockRecStagedS_of`: the old constants' laws cross by `AgreeOn`, each
  new constant is a recursor whose type law is given (`recLeaf_const_ty` from the leaf), and
  the value laws and block records at the new model are given (deviation 2 of wave A: the
  transports are the installs');
* a rule's ι equation (`RecRuleLaw`'s third conjunct) is `recLeaf_iota_rule`: the rule's
  spine decodes in the kit and the stored right-hand side computes the kit's step
  (`GenIotaRows`, the rows the run-reading lanes discharge).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory (GraphRecKit tagged)
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The recursors' model -/

/-- **The model after the recursors' cons**: the recursors' leaves `L` at their names, the
old model elsewhere. -/
@[expose] noncomputable def recConsM (M : Name → List Nat → V) (names : List Name)
    (L : Name → List Nat → V) : Name → List Nat → V :=
  open Classical in fun n => if n ∈ names then L n else M n

omit [SetTheory V] in
theorem recConsM_of_notin {M : Name → List Nat → V} {names : List Name}
    {L : Name → List Nat → V} {n : Name} (h : n ∉ names) : recConsM M names L n = M n := by
  simp [recConsM, h]

omit [SetTheory V] in
theorem recConsM_of_mem {M : Name → List Nat → V} {names : List Name}
    {L : Name → List Nat → V} {n : Name} (h : n ∈ names) : recConsM M names L n = L n := by
  simp [recConsM, h]

omit [SetTheory V] in
/-- The new model agrees with the old on every name the old environment stores, the recursors'
names being fresh there. -/
theorem agreeOn_recConsM {env : Env} {M : Name → List Nat → V} {names : List Name}
    {L : Name → List Nat → V} (hfresh : ∀ n ∈ names, env.find? n = none) :
    AgreeOn env M (recConsM M names L) := by
  intro n hn
  refine (recConsM_of_notin fun hmem => ?_).symm
  rw [hfresh n hmem] at hn; exact nomatch hn

/-! ## 2. The stage's obligation and the generic stage -/

/-- **What the recursors' stage owes the tables' stage** (`BlockRecStagedAt` on values): a
model at the post-recursor environment agreeing with the pre-recursor model on its names, the
pre-recursor constants still found, the recorded blocks kept.  The old third clause (`denote`
stability on pre-recursor-bounded expressions) is `eval_congr_M` at the agreement. -/
@[expose] def BlockRecStaged (envC env₃ : Env) (mC : EnvModel V envC) : Prop :=
  ∃ m' : EnvModel V env₃, AgreeOn envC mC.M m'.M ∧
    (∀ (n : Name) (c : ConstantInfo), envC.find? n = some c → env₃.find? n = some c) ∧
    m'.lfpBlocks = mC.lfpBlocks

/-- **The generic recursors' stage** (`blockRecStaged_of` on values): the old constants' type,
definition and constructor-arity laws cross by the agreement (`eval_congr_M`, `WD_congr_M`, the
stored terms resolve in `envC`); every new constant is a recursor whose type law holds at the
new model; the value laws and the recorded blocks' clauses at the new model are given. -/
theorem blockRecStagedS_of {envC env₃ : Env} (mC : EnvModel V envC) (hwf : ConLeche.EnvWF env₃)
    (hfind : ∀ (n : Name) (c : ConstantInfo), envC.find? n = some c → env₃.find? n = some c)
    {M' : Name → List Nat → V} (hag : AgreeOn envC mC.M M')
    (hnew : ∀ n ci, env₃.find? n = some ci → envC.find? n = none →
      (∃ cv mI rP isK rules, ci = .recInfo cv mI rP isK rules) ∧
      ∀ vals : List Nat, vals.length = ci.toConstantVal.levelParams.length →
        WellDenotedTy M' (Level.assign ci.toConstantVal.levelParams vals) σ₀ ρ₀
            ci.toConstantVal.type ∧
          M' n vals ∈ˢ eval M' (Level.assign ci.toConstantVal.levelParams vals) σ₀ ρ₀
            ci.toConstantVal.type)
    (hlaws : EnvLaws V env₃ M') (hlfp : ∀ D ∈ mC.lfpBlocks, LfpOk env₃ M' D) :
    BlockRecStaged envC env₃ mC := by
  refine ⟨⟨hwf, M', ?_, ?_, ?_, hlaws, mC.lfpBlocks, hlfp⟩, hag, hfind, rfl⟩
  · intro n ci hf vals hlen
    cases hC : envC.find? n with
    | none => exact (hnew n ci hf hC).2 vals hlen
    | some ci' =>
      obtain rfl : ci' = ci := Option.some.inj ((hfind n ci' hC).symm.trans hf)
      obtain ⟨-, -, hcr, -, -⟩ := mC.wf.consts _ (ConLeche.Env.find?_mem hC)
      obtain ⟨⟨hwd, hty⟩, hmem⟩ := mC.const_ty n ci' hC vals hlen
      have hn : (envC.find? n).isSome = true := by rw [hC]; rfl
      refine ⟨⟨(WD_congr_M hag ρ₀ hcr).mp hwd, ?_⟩, ?_⟩
      · rw [← eval_congr_M hag ρ₀ hcr]; exact hty
      · rw [← eval_congr_M hag ρ₀ hcr, ← hag n hn]; exact hmem
  · intro n cv value hint hf vals
    cases hC : envC.find? n with
    | none =>
      obtain ⟨cv', mI, rP, isK, rules, h⟩ := (hnew n _ hf hC).1
      exact nomatch h
    | some ci' =>
      obtain rfl : ci' = .defnInfo cv value hint := Option.some.inj ((hfind n ci' hC).symm.trans hf)
      obtain ⟨-, -, -, -, hd, -⟩ := mC.wf.consts _ (ConLeche.Env.find?_mem hC)
      obtain ⟨-, -, hcr, -⟩ := hd cv value hint rfl
      obtain ⟨heq, hwd⟩ := mC.defn n cv value hint hC vals
      have hn : (envC.find? n).isSome = true := by rw [hC]; rfl
      exact ⟨by rw [← hag n hn, heq, eval_congr_M hag ρ₀ hcr], (WD_congr_M hag ρ₀ hcr).mp hwd⟩
  · intro n cv nP nF T hf vals hlen
    cases hC : envC.find? n with
    | none =>
      obtain ⟨cv', mI, rP, isK, rules, h⟩ := (hnew n _ hf hC).1
      exact nomatch h
    | some ci' =>
      obtain rfl : ci' = .ctorInfo cv nP nF T := Option.some.inj ((hfind n ci' hC).symm.trans hf)
      have hn : (envC.find? n).isSome = true := by rw [hC]; rfl
      rw [← hag n hn]
      exact mC.ctor_arity n cv nP nF T hC vals hlen

/-! ## 3. A recursor's type law at its leaf -/

/-- **`mem_type` of a recursor leaf** (`famCandG_mem` + `blockRecAV_facts`'s typing): where the
family's telescope is the stored type's value telescope and its body the type's body, the leaf
lies in the stored type's value. -/
theorem recLeaf_const_ty {ℓ K : Nat} {nT : Nat → Nat} (D : RecFam V ℓ K nT)
    {c : Nat} (hc : c < K) {M' : Name → List Nat → V} {φ : Name → Nat} {T : Expr}
    (hstrip : (T.stripPis (nT c + 1)).isSome = true)
    (hT : TeleEq (D.T c) (evalTele M' φ σ₀ (nT c + 1) ρ₀ T))
    (hB : ∀ as, FitsS (D.T c) as →
      D.B c as = eval M' φ σ₀ (pushList as ρ₀) (piBody (nT c + 1) T)) :
    D.leaf c ∈ˢ eval M' φ σ₀ ρ₀ T := by
  rw [eval_piTele (nT c + 1) ρ₀ hstrip,
    ← piTele_congr_tele (hT := D.hT_def c) (hB := D.hB_def c) hT hB]
  exact D.leaf_mem hc

/-! ## 4. A rule's ι equation at its leaf -/

/-- **The ι equation of a rule at the leaf** (`famCandG_hCand` + `blockRecAV_iota` at one rule):
where the rule's spine `xs ++ is ++ [x]` fits recursor `c`, its major decodes as the rule's
constructor `j` at the fields `fs`, and the right-hand side's value `Rv` at the prefix and the
fields is the kit's step there, the recursor at the rule's spine is the right-hand side at the
prefix and the fields. -/
theorem recLeaf_iota_rule {ℓ K : Nat} {nT : Nat → Nat}
    (D : RecFam V ℓ K nT) {c j : Nat} (hc : c < K)
    {xs is fs : List V} {x Rv : V} (hx : xs.length = D.rP c)
    (hfit : FitsS (D.T c) (xs ++ is ++ [x]))
    (hdec : (D.kit xs).Dec (tagged c (D.tupOf c is) x) (encFamDec c j fs))
    {hG : HasGraph ((D.kit xs).pred (encFamDec c j fs)) (fun v => (D.kit xs).recAt v)}
    (hrhs : appList Rv (xs ++ fs) =
      (D.kit xs).st (encFamDec c j fs)
        (graph (fun v => (D.kit xs).recAt v) ((D.kit xs).pred (encFamDec c j fs)) hG)) :
    appList (D.leaf c) (xs ++ is ++ [x]) = appList Rv (xs ++ fs) := by
  rw [D.leaf_iota hc hx hfit hdec (hG := hG), hrhs]

/-- **The rows of one stored rule's ι equation**, at a use of the recursor `n` (levels `us`)
and of its rule's constructor (levels `usj`), on values: wherever `RecRuleLaw`'s fit premises
hold, the recursor's value is family `F`'s leaf `c` at the use's level assignment, the
recursor spine fits the family's telescope, cut at the family's prefix `rP`, its major (the
constructor application) decodes as the rule's constructor at the constructor spine's fields,
and the stored right-hand side computes the kit's step there, with its application clauses. -/
@[expose] def GenIotaRows (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) (n : Name)
    (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) {ℓ : (Name → Nat) → Nat} {K : Nat}
    {nT : Nat → Nat} (F : (ψ : Name → Nat) → RecFam V (ℓ ψ) K nT)
    (c : Nat) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
    let ψ := Level.assign cv.levelParams (lv φ us)
    let TV := cv.type.instantiateLevelParams cv.levelParams us
    let rhs := (RecRule.rhs rl).instantiateLevelParams cv.levelParams us
    M n (lv φ us) = (F ψ).leaf c ∧
    ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
      env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
    ∀ (usj : List Level) (xs ys : List V),
      xs.length = mI → ys.length = cnP + RecRule.nfields rl →
      usj.length = cvj.levelParams.length →
      Level.substFn φ cvj.levelParams usj = Level.substFn φ cvj.levelParams
        (cmpLevels rl cnP cv cvj rP us) →
      let TVj := cvj.type.instantiateLevelParams cvj.levelParams usj
      SpineOk (M (RecRule.ctor rl) (lv φ usj)) ys →
      (ctorApp M φ rl usj ys = pt → IotaIndexPin M φ TVj ys.length ys cnP mI rP xs) →
      FitsS (teleS M φ (mI + 1) TV) (xs ++ [ctorApp M φ rl usj ys]) →
      FitsS (teleS M φ ys.length TVj) ys →
      (xs.take rP).length = (F ψ).rP c ∧
      FitsS ((F ψ).T c) (xs.take rP ++ xs.drop rP ++ [ctorApp M φ rl usj ys]) ∧
      (∃ j, ((F ψ).kit (xs.take rP)).Dec
        (tagged c ((F ψ).tupOf c (xs.drop rP)) (ctorApp M φ rl usj ys))
        (encFamDec c j (ys.drop cnP)) ∧
        ∃ hG : HasGraph (((F ψ).kit (xs.take rP)).pred (encFamDec c j (ys.drop cnP)))
            (fun v => ((F ψ).kit (xs.take rP)).recAt v),
        appList (evalS M φ rhs) (xs.take rP ++ ys.drop cnP) =
          ((F ψ).kit (xs.take rP)).st (encFamDec c j (ys.drop cnP))
            (graph (fun v => ((F ψ).kit (xs.take rP)).recAt v)
              (((F ψ).kit (xs.take rP)).pred (encFamDec c j (ys.drop cnP))) hG)) ∧
      SpineOk (evalS M φ rhs) (xs.take rP ++ ys.drop cnP)

/-- **A rule's ι equation, from its rows** — `RecRuleLaw`'s third conjunct at the leaf (the
old `blockRecHnew_of`/`blockRuleRhsOk_base` route through `blockRecAV_iota`). -/
theorem recRuleIota_of_rows {env : Env} {M : Name → List Nat → V} {φ : Name → Nat} {n : Name}
    {cv : ConstantVal} {mI rP : Nat} {rl : RecRule} {ℓ : (Name → Nat) → Nat} {K : Nat}
    {nT : Nat → Nat} {F : (ψ : Name → Nat) → RecFam V (ℓ ψ) K nT}
    {c : Nat} (hc : c < K) (h : GenIotaRows env M φ n cv mI rP rl F c) :
    ∀ us : List Level, us.length = cv.levelParams.length →
    let TV := cv.type.instantiateLevelParams cv.levelParams us
    let rhs := (RecRule.rhs rl).instantiateLevelParams cv.levelParams us
    ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
      env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
    ∀ (usj : List Level) (xs ys : List V),
      xs.length = mI → ys.length = cnP + RecRule.nfields rl →
      usj.length = cvj.levelParams.length →
      Level.substFn φ cvj.levelParams usj = Level.substFn φ cvj.levelParams
        (cmpLevels rl cnP cv cvj rP us) →
      let TVj := cvj.type.instantiateLevelParams cvj.levelParams usj
      SpineOk (M (RecRule.ctor rl) (lv φ usj)) ys →
      (ctorApp M φ rl usj ys = pt → IotaIndexPin M φ TVj ys.length ys cnP mI rP xs) →
      FitsS (teleS M φ (mI + 1) TV) (xs ++ [ctorApp M φ rl usj ys]) →
      FitsS (teleS M φ ys.length TVj) ys →
      appList (M n (lv φ us)) (xs ++ [ctorApp M φ rl usj ys]) =
          appList (evalS M φ rhs) (xs.take rP ++ ys.drop cnP) ∧
        SpineOk (evalS M φ rhs) (xs.take rP ++ ys.drop cnP) := by
  intro us hus _ _ cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub _ hsp hpin hfit hfitj
  obtain ⟨hleaf, hrows⟩ := h us hus
  obtain ⟨hx, hfitF, ⟨j, hdec, hG, hrhs⟩, hok⟩ :=
    hrows cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp hpin hfit hfitj
  refine ⟨?_, hok⟩
  have hsplit : xs ++ [ctorApp M φ rl usj ys] = xs.take rP ++ xs.drop rP ++ [ctorApp M φ rl usj ys] := by
    rw [List.take_append_drop]
  rw [hleaf, hsplit]
  exact recLeaf_iota_rule _ hc hx hfitF hdec (hG := hG) hrhs

end ConLeche.Model
