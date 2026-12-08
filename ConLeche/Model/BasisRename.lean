module

public import ConLeche.Model.Env.EnvModel
public import ConLeche.Verify.PinRenKit
import ConLeche.Model.RecRulesCons

public section

/-!
# The model across different copies of the pins, on values (task NOTERM, L4; port of
`Model/BasisRename.lean`)

`EnvModel.rename` carries the model from one environment to another that differs only in
the level-parameter names of its pinned constants (`RenEnv`).  The model is positional
(`M : Name → List Nat → V`), so it is **the same model**: a copy of a pin at other names reads
its level values at the same positions.  What moves is only the environment:

* a stored type at the new names is the old one renamed (`PinCopy.type_eq`), so it reads alike
  at the same level values (`eval_constRen`: `eval_instLevels_assign` at the renaming, whose
  values are the positions');
* every law reads the environment only at its lookups; the unreserved ones are unchanged
  (`RenEnv.find_nonres`), the reserved ones are copies (`ConstRen`);
* a stored recursor's rules: the renamed rule reads the renamed comparands
  (`RuleRen`, `recRuleLawS_ren`), as before.

There is no leaf valuation to rename (`renAcval`, `renTr`, `denote_ren` go).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.Verify
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule IndCaps ρ₀ σ₀
  reservedBasisNames pinnedInfo)

universe w

variable {V : Type w} [SetTheory V]

/-! ## A stored type across the renaming -/

/-- The positional assignment reads its own parameters back. -/
theorem assign_map_param : ∀ {ps : List Name}, ps.Nodup → ∀ {vals : List Nat},
    vals.length = ps.length → (ps.map Level.param).map (Level.eval (Level.assign ps vals)) = vals
  | [], _, [], _ => rfl
  | p :: ps, hnd, v :: vs, hl => by
    obtain ⟨hp, hnt⟩ := List.nodup_cons.mp hnd
    have ih := assign_map_param hnt (vals := vs) (Nat.succ.inj hl)
    rw [List.map_map] at ih ⊢
    simp only [List.map_cons]
    congr 1
    · show Level.assign (p :: ps) (v :: vs) p = v
      simp [Level.assign]
    · refine Eq.trans (List.map_congr_left fun q hq => ?_) ih
      show Level.assign (p :: ps) (v :: vs) q = Level.assign ps vs q
      simp only [Level.assign]
      rw [ite_eq_right fun he => by subst he; exact hp hq]
  | [], _, _ :: _, hl => nomatch hl

/-- **One constant's type, on both sides**: the same value and grading at the same level
values. -/
theorem eval_constRen {M : Name → List Nat → V} {c c' : ConstantInfo} (hr : ConstRen c c')
    (hdef : c.toConstantVal.type.allLevelParamsDefined c.toConstantVal.levelParams = true)
    {vals : List Nat} (hl : vals.length = c'.toConstantVal.levelParams.length)
    (σ : Nat → V) (ρ : Nat → V) :
    eval M (Level.assign c'.toConstantVal.levelParams vals) σ ρ c'.toConstantVal.type
        = eval M (Level.assign c.toConstantVal.levelParams vals) σ ρ c.toConstantVal.type ∧
      (WellDenoted M (Level.assign c'.toConstantVal.levelParams vals) σ ρ c'.toConstantVal.type
        ↔ WellDenoted M (Level.assign c.toConstantVal.levelParams vals) σ ρ
            c.toConstantVal.type) := by
  rcases hr with rfl | ⟨hres, b, h3, h4⟩
  · exact ⟨rfl, Iff.rfl⟩
  · have hlen : (c'.toConstantVal.levelParams.map Level.param).length
        = c.toConstantVal.levelParams.length := by
      rw [List.length_map, h3.2.2, h4.2.2]
    rw [PinCopy.type_eq h3 h4 (pinnedInfoAt_wf b hres).1, eval_instLevels_assign hlen hdef,
      WD_instLevels_assign hlen hdef, assign_map_param h4.2.1 hl]
    exact ⟨rfl, Iff.rfl⟩

/-! ## One rule's law across the renaming -/

section Law

variable {env env' : Env} {M : Name → List Nat → V} {φ : Name → Nat}
  {n : Name} {cv cv' : ConstantVal} {mI rP : Nat} {isK : Bool} {rl rl' : RecRule}

/-- The family a constructor concludes in, where its lookup agrees. -/
theorem famNZS_congr {cvj : ConstantVal} {us : List Level}
    (hfam : ctorTypeFamily env'.find? cvj = ctorTypeFamily env.find? cvj) :
    FamNZ env' M φ cvj us ↔ FamNZ env M φ cvj us := by
  unfold FamNZ; rw [hfam]

/-- What one rule's law reads, on both sides (the model is the same). -/
structure RuleRen (env env' : Env) (M : Name → List Nat → V) (φ : Name → Nat)
    (cv cv' : ConstantVal) (rP : Nat) (isK : Bool) (rl rl' : RecRule) : Prop where
  hlen : cv'.levelParams.length = cv.levelParams.length
  hty : ∀ us : List Level, us.length = cv.levelParams.length →
    cv'.type.instantiateLevelParams cv'.levelParams us
      = cv.type.instantiateLevelParams cv.levelParams us
  hrhs : ∀ us : List Level, us.length = cv.levelParams.length →
    (RecRule.rhs rl').instantiateLevelParams cv'.levelParams us
      = (RecRule.rhs rl).instantiateLevelParams cv.levelParams us
  hctor : RecRule.ctor rl' = RecRule.ctor rl
  hnf : RecRule.nfields rl' = RecRule.nfields rl
  hfire : ∀ lvls pins, RecRule.fire rl' = .nested lvls pins ↔ RecRule.fire rl = .nested lvls pins
  hplain : RecRule.fire rl' = .plain ↔ RecRule.fire rl = .plain
  hnest : ∀ lvls pins, RecRule.fire rl = .nested lvls pins → cv' = cv
  hcj : ∀ cvj' cnP cnF iT, env'.find? (RecRule.ctor rl) = some (.ctorInfo cvj' cnP cnF iT) →
    ∃ cvj, env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) ∧
      cvj'.levelParams.length = cvj.levelParams.length ∧
      (∀ usj : List Level, usj.length = cvj.levelParams.length →
        cvj'.type.instantiateLevelParams cvj'.levelParams usj
          = cvj.type.instantiateLevelParams cvj.levelParams usj) ∧
      (cvj'.type.stripPis (cnP + RecRule.nfields rl)).isSome
        = (cvj.type.stripPis (cnP + RecRule.nfields rl)).isSome ∧
      (∀ us : List Level, us.length = cv.levelParams.length →
        cmpLevels rl' cnP cv' cvj' rP us = cmpLevels rl cnP cv cvj rP us) ∧
      (∀ us : List Level, us.length = cv.levelParams.length → ∀ a : List Level,
        a.length = cvj.levelParams.length →
        (Level.substFn φ cvj'.levelParams a = Level.substFn φ cvj'.levelParams
            (cmpLevels rl cnP cv cvj rP us) ↔
          Level.substFn φ cvj.levelParams a = Level.substFn φ cvj.levelParams
            (cmpLevels rl cnP cv cvj rP us))) ∧
      (isK = false → ∀ us : List Level, FamNZ env' M φ cvj' us ↔ FamNZ env M φ cvj us)

theorem ruleParamsReadS_ren (r : RuleRen env env' M φ cv cv' rP isK rl rl') {cnP : Nat}
    {us : List Level} {xs ps : List V} (h : RuleParamsRead M φ cv' cnP us rl' xs ps) :
    RuleParamsRead M φ cv cnP us rl xs ps := by
  obtain ⟨hl, hi⟩ := h
  refine ⟨hl, fun i hi' => ?_⟩
  have h1 := hi i hi'
  split
  · next lvls pins hf =>
    rw [(r.hfire lvls pins).mpr hf] at h1
    rw [← r.hnest lvls pins hf]; exact h1
  · next hnn =>
    split at h1
    · next lvls pins hf' => exact absurd ((r.hfire lvls pins).mp hf') (hnn lvls pins)
    · exact h1

theorem recRuleExtraS_ren (r : RuleRen env env' M φ cv cv' rP isK rl rl')
    (hX : RecRuleExtra env M φ n cv mI rP isK rl) : RecRuleExtra env' M φ n cv' mI rP isK rl' := by
  intro us hus
  have hus0 : us.length = cv.levelParams.length := hus.trans r.hlen
  obtain ⟨hK, hC⟩ := hX us hus0
  dsimp only
  rw [r.hty us hus0, r.hrhs us hus0]
  refine ⟨fun hk => ?_, fun cvj' cnP cnF iT hfc => ?_⟩
  · obtain ⟨hnf, hK'⟩ := hK hk
    exact ⟨by rw [r.hnf]; exact hnf, hK'⟩
  · rw [r.hctor] at hfc
    obtain ⟨cvj, hfcj, hlj, htj, hsp, hcmp, hsub, hfam⟩ := r.hcj cvj' cnP cnF iT hfc
    obtain ⟨har, hrest⟩ := hC cvj cnP cnF iT hfcj
    rw [hcmp us hus0, r.hnf]
    simp only [ctorApp, r.hctor]
    refine ⟨by rw [hsp]; exact har, fun hk => ?_⟩
    obtain ⟨hS, hT, hPU⟩ := hrest hk
    refine ⟨fun hne => hS ((hfam hk _).mp hne), fun hne usj hlj' => ?_, fun usj hlj' hsj => ?_⟩
    · have hlj0 := hlj'.trans hlj
      rw [htj usj hlj0]
      intro xs ys hxs hys hfR hfC hsp' hnept
      obtain ⟨usj₂, ys₂, h1, h2, h3, h4, h5, h6, h7⟩ :=
        hT ((hfam hk _).mp hne) usj hlj0 xs ys hxs hys hfR hfC hsp' hnept
      exact ⟨usj₂, ys₂, h1.trans hlj.symm, (hsub us hus0 usj₂ h1).mpr h2, h3, h4,
        by rw [htj usj₂ h1]; exact h5, h6, h7⟩
    · have hlj0 := hlj'.trans hlj
      obtain ⟨hP, hU⟩ := hPU usj hlj0 ((hsub us hus0 usj hlj0).mp hsj)
      rw [htj usj hlj0]
      refine ⟨hP, fun xs ys hxs hys hfR hfC hsp hA hB hD =>
        hU xs ys hxs hys hfR hfC hsp (fun hp => hA (r.hplain.mpr hp)) ?_ hD⟩
      intro lvls pins hfire
      have hcv := r.hnest lvls pins hfire
      subst hcv
      exact hB lvls pins ((r.hfire lvls pins).mpr hfire)

theorem recRuleFitS_ren (r : RuleRen env env' M φ cv cv' rP isK rl rl')
    (hF : RecRuleFit env M φ cv mI rP rl) : RecRuleFit env' M φ cv' mI rP rl' := by
  refine ⟨fun cvj' cnP cnF iT hfc => ?_, ?_⟩
  · rw [r.hctor] at hfc
    obtain ⟨cvj, hfcj, hlj, -, -, hcmp, -, -⟩ := r.hcj cvj' cnP cnF iT hfc
    have hc := congrArg List.length (hcmp (cv.levelParams.map .param) (by simp))
    simp only [cmpLevels, ConLeche.recFireComparands_fst_length] at hc
    rw [hc, hF.1 cvj cnP cnF iT hfcj, hlj]
  intro us hus
  dsimp only
  intro cvj' cnP cnF iT hfc usj hlj' hsj
  have hus0 : us.length = cv.levelParams.length := hus.trans r.hlen
  rw [r.hctor] at hfc
  obtain ⟨cvj, hfcj, hlj, htj, -, hcmp, hsub, -⟩ := r.hcj cvj' cnP cnF iT hfc
  have hlj0 : usj.length = cvj.levelParams.length := hlj'.trans hlj
  have hsj' := (hsub us hus0 usj hlj0).mp (by rw [← hcmp us hus0]; exact hsj)
  rw [r.hty us hus0, htj usj hlj0]
  intro xs ps hxl hxw hps
  obtain ⟨h1, h2⟩ := (hF.2 us hus0 cvj cnP cnF iT hfcj usj hlj0 hsj') xs ps hxl hxw
    (ruleParamsReadS_ren r hps)
  refine ⟨fun fs hfl => h1 fs (by rw [← r.hnf]; exact hfl), fun fs is hfl => ?_⟩
  rw [r.hnf] at hfl
  have := h2 fs is hfl
  simpa only [ctorApp, r.hctor] using this

/-- The parameter agreement of a renamed rule is the original's. -/
theorem paramsAgreeS_ren (r : RuleRen env env' M φ cv cv' rP isK rl rl') {us usj : List Level}
    {xs ys : List V} {cnP mI : Nat}
    (h : ParamsAgree M φ cv' us rl' usj xs ys cnP mI rP) :
    ParamsAgree M φ cv us rl usj xs ys cnP mI rP := by
  unfold ParamsAgree at h ⊢
  simp only [ctorApp, r.hctor] at h ⊢
  refine ⟨fun hp => h.1 (r.hplain.mpr hp), fun lvls pins hfire => ?_⟩
  have hcv := r.hnest lvls pins hfire
  subst hcv
  exact h.2 lvls pins ((r.hfire lvls pins).mpr hfire)

theorem recRuleLawS_ren (r : RuleRen env env' M φ cv cv' rP isK rl rl')
    (hL : RecRuleLaw env M φ n cv mI rP isK rl) : RecRuleLaw env' M φ n cv' mI rP isK rl' := by
  obtain ⟨hle, hmain, hX, hF⟩ := hL
  refine ⟨hle, fun us hus => ?_, recRuleExtraS_ren r hX, recRuleFitS_ren r hF⟩
  have hus0 : us.length = cv.levelParams.length := hus.trans r.hlen
  obtain ⟨hok, hpins, hlaw⟩ := hmain us hus0
  dsimp only
  rw [r.hrhs us hus0, r.hty us hus0]
  refine ⟨hok, fun lvls pins hfire => ?_, fun cvj' cnP cnF iT hfc => ?_⟩
  · replace hfire := (r.hfire lvls pins).mp hfire
    have hcv := r.hnest lvls pins hfire
    subst hcv
    exact hpins lvls pins hfire
  · rw [r.hctor] at hfc
    obtain ⟨cvj, hfcj, hlj, htj, -, hcmp, hsub, -⟩ := r.hcj cvj' cnP cnF iT hfc
    intro usj xs ys hxs hys hlj' hsj
    have hlj0 : usj.length = cvj.levelParams.length := hlj'.trans hlj
    have hsj' := (hsub us hus0 usj hlj0).mp (by rw [← hcmp us hus0]; exact hsj)
    rw [htj usj hlj0]
    rw [r.hnf] at hys
    intro hsp hpin hfR hfC hpa
    simpa only [ctorApp, r.hctor] using hlaw cvj cnP cnF iT hfcj usj xs ys hxs hys hlj0 hsj'
      (by simpa only [ctorApp, r.hctor] using hsp) (by simpa only [ctorApp, r.hctor] using hpin)
      (by simpa only [ctorApp, r.hctor] using hfR) (by simpa only [ctorApp, r.hctor] using hfC)
      (paramsAgreeS_ren r hpa)

end Law

/-! ## The model across the renaming -/

section Core

variable {env env' : Env}

/-- **The transport**: a model of `env` is one of `env'`, the same `M`, given what the
renaming leaves stable and the recorded blocks' clauses at the new side. -/
theorem EnvModel.rename (m : EnvModel V env) (h : RenEnv env env') (hwf : EnvWF env')
    (hlink : ∀ n ci, env'.find? n = some ci → reservedBasisNames.contains n = true →
      PinLinked env' n ci)
    (hstable : ∀ n cv mI rP isK rules,
      env'.find? n = some (.recInfo cv mI rP isK rules) →
      (reservedBasisNames.contains n = false ∨ isK = false) →
      ∀ r ∈ rules, env'.find? (RecRule.ctor r) = env.find? (RecRule.ctor r) ∧
        ∀ cvj a b iT, env.find? (RecRule.ctor r) = some (.ctorInfo cvj a b iT) →
          ctorTypeFamily env'.find? cvj = ctorTypeFamily env.find? cvj)
    (blocks : List (LfpDatum V)) (hlfp : ∀ D ∈ blocks, LfpOk env' m.M D) :
    ∃ m' : EnvModel V env', m'.M = m.M ∧ m'.lfpBlocks = blocks := by
  -- a stored recursor's rules
  have hrec : RecRules env' m.M := by
    intro φ n cv' mI rP isK rules' hf' rl' hrl'
    rcases h.find n with ⟨-, h2⟩ | ⟨c, c', h1, h2, hr⟩
    · rw [h2] at hf'; exact nomatch hf'
    · rw [h2] at hf'
      obtain rfl := Option.some.inj hf'
      have hnmc : c.name = n := by simpa using ConLeche.Env.find?_name h1
      by_cases hrsv : reservedBasisNames.contains n = true
      · have hrs : reservedBasisNames.contains c.name = true := hnmc ▸ hrsv
        obtain ⟨bf, h3n, -, hlk, -⟩ := m.laws.basis_pinned n c h1 hrsv
        have h3 : PinCopy c (pinnedInfoAt bf c.name) := by rw [hnmc]; exact h3n
        have h4 : PinCopy (.recInfo cv' mI rP isK rules') (pinnedInfoAt bf c.name) := by
          obtain ⟨c'', h2', hc''⟩ := h.pinCopy h1 h3n
          rw [h2] at h2'
          obtain rfl := Option.some.inj h2'
          rw [hnmc]; exact hc''
        cases c with
        | recInfo cv mI0 rP0 isK0 rules =>
          obtain ⟨cv₂, rules₂, he, hrl⟩ := h3.recr h4 (pinnedInfoAt_wf bf hrs).2
          injection he with e0 e1 e2 e3 e4
          subst e0; subst e1; subst e2; subst e3; subst e4
          obtain ⟨rl, hrl0, hct, hnf, hfr, hrhs⟩ := hrl rl' hrl'
          refine recRuleLawS_ren ?_ (m.laws.rec_rules φ n cv mI rP isK rules h1 rl hrl0)
          have hrpair : ConstRen (.recInfo cv mI rP isK rules) (.recInfo cv' mI rP isK rules') :=
            .inr ⟨hrs, bf, h3, h4⟩
          have hlen : cv'.levelParams.length = cv.levelParams.length := hrpair.len
          have hwfr := (m.wf.consts _ (ConLeche.Env.find?_mem h1)).2.2.2.2.2 cv mI rP isK rules
            rfl rl hrl0
          have hnd' : cv'.levelParams.Nodup := h4.2.1
          have hlk' := hlink n _ h2 hrsv
          have hnone : ∀ lvls pins, RecRule.fire rl = .nested lvls pins → False := by
            intro lvls pins hn
            rcases hfr with ⟨-, h₁⟩ | ⟨ls, h₁, -⟩ <;> · rw [h₁] at hn; exact nomatch hn
          have hnone' : ∀ lvls pins, RecRule.fire rl' = .nested lvls pins → False := by
            intro lvls pins hn
            rcases hfr with ⟨h₁, -⟩ | ⟨ls, -, h₁, -⟩ <;> · rw [h₁] at hn; exact nomatch hn
          refine ⟨hlen, fun us hus => hrpair.inst hus, fun us hus => ?_,
            hct, hnf, fun lvls pins => ⟨fun h => (hnone' _ _ h).elim, fun h => (hnone _ _ h).elim⟩,
            (by
              rcases hfr with ⟨h₁, h₂⟩ | ⟨ls, h₂, h₁, -⟩
              · exact ⟨fun _ => h₂, fun _ => h₁⟩
              · rw [h₁, h₂]; exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩),
            fun lvls pins hn => (hnone _ _ hn).elim, fun cvj' cnP cnF iT hfc => ?_⟩
          · rw [hrhs]
            exact inst_ren hnd' hlen.symm (hus.trans hlen.symm) _ hwfr.2.1
          · rcases h.find (RecRule.ctor rl) with ⟨-, g2⟩ | ⟨cj, cj', g1, g2, hrj⟩
            · rw [g2] at hfc; exact nomatch hfc
            · rw [g2] at hfc
              obtain rfl := Option.some.inj hfc
              obtain ⟨cvj, rfl⟩ := hrj.symm.ctor
              have hlj : cvj'.levelParams.length = cvj.levelParams.length := hrj.len
              have hsp : (cvj'.type.stripPis (cnP + RecRule.nfields rl)).isSome
                  = (cvj.type.stripPis (cnP + RecRule.nfields rl)).isSome := by
                rcases hrj with he | ⟨hr2, bj, h5, h6⟩
                · injection he with e5 _ _
                  rw [e5]
                · have t1 : cvj'.type = _ := PinCopy.type_eq h5 h6 (pinnedInfoAt_wf bj hr2).1
                  have t2 : cvj.type = _ := PinCopy.type_eq h6 h5 (pinnedInfoAt_wf bj hr2).1
                  apply Bool.eq_iff_iff.mpr
                  constructor
                  · intro hx
                    rw [t2]
                    exact ConLeche.Expr.stripPis_instantiateLevelParams_isSome _ _ _ hx
                  · intro hx
                    rw [t1]
                    exact ConLeche.Expr.stripPis_instantiateLevelParams_isSome _ _ _ hx
              have hnmj : (ConstantInfo.ctorInfo cvj cnP cnF iT).name = RecRule.ctor rl := by
                simpa using ConLeche.Env.find?_name g1
              refine ⟨cvj, g1, hlj, fun usj hl => hrj.inst hl, hsp, fun us hus => ?_,
                fun us _ a ha => ?_, fun hk us => ?_⟩
              · unfold cmpLevels
                rcases hfr with ⟨hp', hp⟩ | ⟨ls, hp, hp', hdefs, -⟩
                · have A := hlk' cv' mI rP isK rules' rfl rl' hrl' hp' cvj' cnP cnF iT (hct ▸ g2) us
                    (hus.trans hlen.symm)
                  have B := hlk cv mI rP isK rules rfl rl hrl0 hp cvj cnP cnF iT g1 us hus
                  rw [hct] at A
                  simp only [ConLeche.recFireComparands, hp, hp']
                  exact A.trans B.symm
                · simp only [ConLeche.recFireComparands, hp, hp', List.map_map]
                  refine List.map_congr_left fun l hl₀ => ?_
                  exact level_subst_ren hnd' hlen.symm (hus.trans hlen.symm) l (hdefs l hl₀)
              · rcases hrj with he | ⟨hr2, bj, h5, h6⟩
                · injection he with e5 _ _
                  rw [e5]
                · have nd : cvj.levelParams.Nodup := h5.2.1
                  have nd' : cvj'.levelParams.Nodup := h6.2.1
                  have hcL : (cmpLevels rl cnP cv cvj rP us).length = cvj.levelParams.length := by
                    unfold cmpLevels
                    rcases hfr with ⟨-, hp⟩ | ⟨ls, hp, -, -, hll⟩
                    · simp [ConLeche.recFireComparands, hp]
                    · have hl5 : cvj.levelParams.length
                          = (pinnedInfo (RecRule.ctor rl)).toConstantVal.levelParams.length := by
                        have := h5.2.2
                        rw [hnmj, pinnedInfoAt_lps] at this
                        exact this
                      simp [ConLeche.recFireComparands, hp, hll, hl5]
                  constructor
                  · intro hx
                    exact substFn_pos nd' nd hlj (ha.trans hlj.symm)
                      (hcL.trans hlj.symm) (fun q _ => congrFun hx q)
                  · intro hx
                    exact substFn_pos nd nd' hlj.symm ha hcL (fun q _ => congrFun hx q)
              · have hst := hstable n cv' mI rP isK rules' h2 (.inr hk) rl' hrl'
                rw [hct] at hst
                have heq : some (ConstantInfo.ctorInfo cvj' cnP cnF iT)
                    = some (ConstantInfo.ctorInfo cvj cnP cnF iT) := by
                  rw [← g2, ← g1]; exact hst.1
                have hcvj : cvj' = cvj := by
                  injection heq with heq'
                  injection heq'
                rw [hcvj]
                exact famNZS_congr (hst.2 cvj cnP cnF iT g1)
        | _ => exact nomatch h3.kind.trans h4.kind.symm
      · have hrsf : reservedBasisNames.contains n = false := by simpa using hrsv
        have he : ConstantInfo.recInfo cv' mI rP isK rules' = c := by
          rcases hr with rfl | ⟨hx, -⟩
          · rfl
          · rw [hnmc, hrsf] at hx; exact nomatch hx
        subst he
        refine recRuleLawS_ren ?_ (m.laws.rec_rules φ n cv' mI rP isK rules' h1 rl' hrl')
        have hst := hstable n cv' mI rP isK rules' h2 (.inl hrsf) rl' hrl'
        refine ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl,
          fun _ _ => Iff.rfl, Iff.rfl, fun _ _ _ => rfl, fun cvj' cnP cnF iT hfc => ?_⟩
        have hfc0 := hst.1 ▸ hfc
        exact ⟨cvj', hfc0, rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl,
          fun _ _ => famNZS_congr (hst.2 cvj' cnP cnF iT hfc0)⟩
  have hnres : ∀ {c : Name}, c ∈ ConLeche.natOpNames ++ ConLeche.natDivModNames →
      env'.find? c = env.find? c := fun hc => h.find_nonres (natOpNames_nonres _ hc)
  refine ⟨{ wf := hwf, M := m.M, lfpBlocks := blocks, lfp_ok := hlfp,
            const_ty := ?_, defn := ?_, ctor_arity := ?_, laws := ?_ }, rfl, rfl⟩
  · -- the types: a copy's type reads as its pin's
    intro n ci' hf' vals hl
    rcases h.find n with ⟨-, h2⟩ | ⟨c, c', h1, h2, hr⟩
    · rw [h2] at hf'; exact nomatch hf'
    · rw [h2] at hf'
      obtain rfl := Option.some.inj hf'
      have hdef := (m.wf.consts _ (ConLeche.Env.find?_mem h1)).2.1
      obtain ⟨he, hw⟩ := eval_constRen (M := m.M) hr hdef hl σ₀ ρ₀
      obtain ⟨⟨hwd, hty⟩, hmem⟩ := m.const_ty n c h1 vals (hl.trans hr.len)
      exact ⟨⟨hw.mpr hwd, by rw [he]; exact hty⟩, by rw [he]; exact hmem⟩
  · -- the definitions: no pin is one
    intro n cv v hint hf' vals
    rcases h.find n with ⟨-, h2⟩ | ⟨c, c', h1, h2, hr⟩
    · rw [h2] at hf'; exact nomatch hf'
    · rw [h2] at hf'
      obtain rfl := Option.some.inj hf'
      rcases hr with rfl | ⟨hrs, b, -, h4⟩
      · exact m.defn n cv v hint h1 vals
      · exact absurd rfl (h4.not_defn (pinnedInfoAt_wf b hrs).2 cv v hint)
  · -- the constructors' arity: a copy of a constructor is a constructor of the same arity
    intro n cv' nP nF T hf' vals hl
    rcases h.find n with ⟨-, h2⟩ | ⟨c, c', h1, h2, hr⟩
    · rw [h2] at hf'; exact nomatch hf'
    · rw [h2] at hf'
      obtain rfl := Option.some.inj hf'
      have hlen := hr.len
      rcases hr with rfl | ⟨-, _, h3, h4⟩
      · exact m.ctor_arity n cv' nP nF T h1 vals hl
      · obtain ⟨cvc, rfl⟩ := PinCopy.ctor h4 h3
        exact m.ctor_arity n cvc nP nF T h1 vals fun he => hl (he.trans hlen.symm)
  · exact
    { proj_ok := ProjOkT.ren m.laws.proj_ok h
      rec_ctors := ConLeche.Verify.RecCtorsStored.ren m.laws.rec_ctors h
      nat_heads := fun hg => m.laws.nat_heads (h.natLit ▸ hg)
      nat_ops := by
        intro c hc ci hf
        have hc2 : c ∈ ConLeche.natOpNames ++ ConLeche.natDivModNames := List.mem_append_left _ hc
        rw [hnres hc2] at hf
        obtain ⟨hgu, hpin, hlaw⟩ := m.laws.nat_ops c hc ci hf
        exact ⟨by rw [natOpGuard_ren h hc2]; exact hgu, natOpDepsOk_ren h hc2 hpin, hlaw⟩
      div_mod := by
        intro c hc ci hf
        have hc2 : c ∈ ConLeche.natOpNames ++ ConLeche.natDivModNames :=
          List.mem_append_right _ hc
        rw [hnres hc2] at hf
        obtain ⟨hgu, hpin, hlaw⟩ := m.laws.div_mod c hc ci hf
        exact ⟨by rw [natOpGuard_ren h hc2]; exact hgu, natOpDepsOk_ren h hc2 hpin, hlaw⟩
      byte_ops := by
        intro c hc ci hf
        have hnr : env'.find? c = env.find? c := h.find_nonres (byteOpNames_nonres _ hc)
        rw [hnr] at hf
        obtain ⟨hgu, hst, hlaw⟩ := m.laws.byte_ops c hc ci hf
        refine ⟨fun n hn => ?_, by rw [byteOpPinnedOk_congr (E := env) (E' := env') (by rw [hnr])]; exact hst, hlaw⟩
        have hs := hgu n hn
        rcases h.find n with ⟨h1, -⟩ | ⟨c1, c1', -, h2, -⟩
        · rw [h1] at hs; exact nomatch hs
        · rw [h2]; rfl
      str_law := strLawS_of_lookups h.isSome (h.findProj _ _)
        (fun ci hf _ => by rw [h.find_nonres (by decide)]; exact hf) m.laws.str_law
      str_of_list := strOfListLawS_move
        (fun h' => by rw [h.find_nonres (by decide)] at h'; exact h')
        (fun n hn => by rw [h.isSome]; exact hn) (fun _ _ => rfl) m.laws.str_of_list
      char_of_nat := charOfNatLawS_move
        (fun h' => by rw [h.find_nonres (by decide)] at h'; exact h')
        (fun n hn => by rw [h.isSome]; exact hn) (fun _ _ => rfl) m.laws.char_of_nat
      eq_law := by
        intro ci p' hf' hp' u A a b hA ha hb
        rcases h.find ConLeche.eqName with ⟨-, h2⟩ | ⟨c, c', h1, h2, hr⟩
        · rw [h2] at hf'; exact nomatch hf'
        · have hcopy := m.laws.basis_pinned.copy h1 (by decide) (by decide) (by decide)
          have hl1 : c.toConstantVal.levelParams.length = 1 := hcopy.2.2
          obtain ⟨p, hp⟩ : ∃ p, c.toConstantVal.levelParams = [p] := by
            match hq : c.toConstantVal.levelParams, hl1 with
            | [p], _ => exact ⟨p, rfl⟩
          exact m.laws.eq_law c p h1 hp u A a b hA ha hb
      rec_rules := hrec
      reduce_ops := by
        intro c hc cv hf hpin
        have hres : reservedBasisNames.contains c = false :=
          (by decide : ∀ c ∈ ConLeche.reduceOpNames, reservedBasisNames.contains c = false) c hc
        rw [h.find_nonres hres] at hf
        obtain ⟨hs, hlaw⟩ := m.laws.reduce_ops c hc cv hf hpin
        exact ⟨by rw [h.isSome]; exact hs, hlaw⟩
      tower_ok := by
        intro φ
        refine ⟨fun T tbl hf => ?_, fun T i entry hf => ?_⟩
        · rw [h.findTable] at hf
          obtain ⟨hr1, -, hr3, -⟩ := m.laws.proj_ok T tbl hf
          have hTr : reservedBasisNames.contains T = false :=
            (ConLeche.Env.findTable?_mem hf).2.1 ▸ hr1
          have hlaw := (m.laws.tower_ok φ).table T tbl hf
          unfold TowerTableLaw TowerEtaLaw EtaCoherent at hlaw ⊢
          rw [h.find_nonres hTr, h.find_nonres hr3]
          exact hlaw
        · rw [h.findProj] at hf
          obtain ⟨hr1, -, hr3, -⟩ := m.laws.proj_ok.towerHead hf
          have hlaw := (m.laws.tower_ok φ).entry T i entry hf
          have hTr : reservedBasisNames.contains T = false := hlaw.1 ▸ hr1
          unfold TowerEntryLaw TowerGuardAt at hlaw ⊢
          rw [h.find_nonres hTr, h.find_nonres hr3, h.find_nonres hr1]
          exact hlaw
      basis_pinned := by
        intro n ci' hf' hres
        rcases h.find n with ⟨-, h2⟩ | ⟨c, c', h1, h2, hr⟩
        · rw [h2] at hf'; exact nomatch hf'
        · rw [h2] at hf'
          obtain rfl := Option.some.inj hf'
          obtain ⟨b, hcp, hqf, -, hval⟩ := m.laws.basis_pinned n c h1 hres
          refine ⟨b, ?_, fun hm => ?_, hlink n c' h2 hres,
            fun vals x hl hp => hval vals x (hl.trans hr.len) hp⟩
          · obtain ⟨c'', h2', hc''⟩ := h.pinCopy h1 hcp
            rw [h2] at h2'
            obtain rfl := Option.some.inj h2'
            exact hc''
          · obtain ⟨ciQ, hfQ, hcQ⟩ := hqf hm
            exact h.pinCopy hfQ hcQ }

end Core

end ConLeche.Model
