module

public import ConLeche.Model.Inductives.GenRecExtra
public import ConLeche.Model.Inductives.GenRecFit
public import ConLeche.Model.RecRulesConsS
import ConLeche.Model.Env.CanonCrestS
import ConLeche.Model.Inductives.GenClsSem

public section

/-!
# The class rows of the ι case split, on values (task NOTERM, L5 Gen bulk, F12)

Discharges named class premises of `genRecRuleExtraS` / `genRecRuleFitS`
(`GenRecExtra.lean`, `GenRecFit.lean`):

* `WDTy_piBody_of_fit` — a graded type stays graded past a fitting spine of its binders;
* `recRuleLevelsS_plain` / `recRuleLevelsS_nested` — `RecRuleLevelsS` at a plain rule, and at a
  `.nested` rule from the levels' count (`recFireLevelCount`);
* `ctorApp_pt_of_w0` — at a `Prop`-valued block, every fitting constructor application is the
  point: the constructor's type concludes in its member (`LfpOwn.ctorConcl`), whose stored type
  is a tower over `univ (D.w ψ)` (`LfpReadsS`), so the conclusion is a truth value;
* `genExtraPS_of` — (P) (`GenExtraPS`): where the recursor's major domain holds the point, the
  class is `Prop`-valued (`genExtra_S_core`, the family's split), so `ctorApp_pt_of_w0` applies;
  its premises: `GenCtorIdS` (the rule's constructor is the class's `j`-th), the class datum
  recorded (`∈ mC.lfpBlocks`, giving `LfpReadsS`/`LfpCtorReadsS`), `CtorConclS` (the datum's
  constructors conclude in their member, `LfpOwn.ctorConcl`), `GenLvS` (the constructor's levels
  at a fired spine are the class's — the rule decoding's level row) and the datum's level
  parameters distinct.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche.SetTheory (eq_pt_of_mem_univZero univ_zero)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. Generic kit -/

/-- **A graded type stays graded past a fitting spine of its binders.** -/
theorem WDTy_piBody_of_fit {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} :
    ∀ (n : Nat) (ρ : ConLeche.BVarIdx → V) (e : Expr) (as : List V),
      WellDenotedTy M φ σ ρ e → FitsS (evalTele M φ σ n ρ e) as →
      WellDenotedTy M φ σ (pushList as ρ) (piBody n e)
  | 0, ρ, e, as, h, hf => by
    cases as with
    | nil => exact h
    | cons _ _ => have := hf.length_eq; simp at this
  | n + 1, ρ, e, as, h, hf => by
    cases as with
    | nil => have := hf.length_eq; simp at this
    | cons a as =>
      by_cases he : ∃ A B, e = .forallE A B
      · obtain ⟨A, B, rfl⟩ := he
        obtain ⟨-, hB⟩ := WD_forallE_hoist h.1
        exact WDTy_piBody_of_fit n (push a ρ) B as (hB a hf.1) hf.2
      · have : evalTele M φ σ (n + 1) ρ e = .cons empty fun _ => evalTele M φ σ n ρ (.bvar 0) := by
          cases e <;> first | rfl | exact absurd ⟨_, _, rfl⟩ he
        rw [this] at hf
        exact absurd hf.1 (not_mem_empty _)

omit [SetTheory V] in
/-- The body past the binders `stripPis` strips. -/
theorem piBody_of_stripPis : ∀ (n : Nat) (e : Expr) {bs : List Expr} {b : Expr},
    e.stripPis n = some (bs, b) → piBody n e = b
  | 0, e, bs, b, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; rfl
  | n + 1, e, bs, b, h => by
    by_cases he : ∃ A B, e = .forallE A B
    · obtain ⟨A, B, rfl⟩ := he
      simp only [Expr.stripPis] at h
      cases hB : B.stripPis n with
      | none => rw [hB] at h; exact nomatch h
      | some p =>
        rw [hB] at h
        simp only [Option.map_some, Option.some.injEq] at h
        obtain ⟨bs', b'⟩ := p
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact piBody_of_stripPis n B hB
    · cases e <;> first | exact absurd ⟨_, _, rfl⟩ he | simp [Expr.stripPis] at h

omit [SetTheory V] in
/-- The parameters as levels, instantiated at the parameters, are the levels. -/
theorem map_param_subst' : ∀ {lps : List Name} {us : List Level}, lps.Nodup →
    us.length = lps.length → (lps.map Level.param).map (Level.subst lps us) = us
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | k :: ks, v :: vs, hnd, hlen => by
    have hk : k ∉ ks := (List.nodup_cons.mp hnd).1
    have hrest := map_param_subst' (lps := ks) (us := vs) (List.nodup_cons.mp hnd).2
      (by simpa using hlen)
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨by simp [Level.subst, Level.subst.go], ?_⟩
    have hcongr : (ks.map Level.param).map (Level.subst (k :: ks) (v :: vs))
        = (ks.map Level.param).map (Level.subst ks vs) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro n hn
      have hne : k ≠ n := fun h => hk (h ▸ hn)
      simp [Level.subst, Level.subst.go, hne]
    rw [hcongr, hrest]

/-! ## 2. The levels row -/

/-- `RecRuleLevelsS` at a plain rule. -/
theorem recRuleLevelsS_plain {env : Env} {rl : RecRule} (h : RecRule.fire rl = .plain) :
    RecRuleLevelsS env rl := by
  intro cvj cnP cnF iT _
  simp [ConLeche.recFireLevelCount, h]

/-- `RecRuleLevelsS` at a `.nested` rule, from the levels' count. -/
theorem recRuleLevelsS_nested {env : Env} {rl : RecRule} {lvls : List Level} {pins : List Expr}
    (h : RecRule.fire rl = .nested lvls pins)
    (hl : ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
      env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
      lvls.length = cvj.levelParams.length) :
    RecRuleLevelsS env rl := by
  intro cvj cnP cnF iT hf
  simp only [ConLeche.recFireLevelCount, h]
  exact hl cvj cnP cnF iT hf

/-! ## 3. (P): a `Prop` block's constructor applications are the point -/

/-- **At a `Prop`-valued block every fitting constructor application is the point**: the
constructor's type concludes in its member (`LfpOwn.ctorConcl`'s shape) at the constructor's
levels, whose stored type is a tower over `univ (D.w ψ)` (`LfpReadsS`); at `D.w ψ = 0` the
conclusion is a truth value, so its element is the point. -/
theorem ctorApp_pt_of_w0 {env : Env} (m : EnvModelS V env) {D : LfpDatumS V}
    (hrd : LfpReadsS env m.M D) {mm j : Nat} (hmm : mm < D.k) {cv : ConstantVal}
    {nPc nF : Nat} {iT : Name}
    (hf : env.find? (D.ctorName mm j) = some (.ctorInfo cv nPc nF iT)) {bs args : List Expr}
    (hstrip : cv.type.stripPis (nPc + nF) =
      some (bs, Expr.mkAppN (.const (D.member mm) (cv.levelParams.map .param)) args))
    (hlen : args.length = nPc + D.nIdx mm) (hnP : nPc = D.nP)
    (hnd : cv.levelParams.Nodup) (hlps : cv.levelParams = D.lps) (φ : Name → Nat) {usj : List Level}
    (husj : usj.length = cv.levelParams.length)
    (hw : D.w (Level.assign D.lps (lv φ usj)) = 0) {ys : List V} (hyl : ys.length = nPc + nF)
    (hfit : FitsS (teleS m.M φ ys.length (cv.type.instantiateLevelParams cv.levelParams usj))
      ys) :
    appList (m.M (D.ctorName mm j) (lv φ usj)) ys = pt := by
  have hct := m.const_at hf husj φ σ₀ ρ₀
  simp only [ConstantInfo.toConstantVal] at hct
  obtain ⟨hwdT, hmemC⟩ := hct
  rw [eval_const] at hmemC
  have hs : ((cv.type.instantiateLevelParams cv.levelParams usj).stripPis
      (nPc + nF)).isSome = true :=
    stripPis_instLevels _ _ _ (by rw [hstrip]; rfl)
  rw [eval_piTele _ ρ₀ hs] at hmemC
  rw [hyl] at hfit
  have hin := appList_mem _ hmemC hfit
  have hwdB := WDTy_piBody_of_fit (nPc + nF) ρ₀ _ ys hwdT hfit
  have hbody : piBody (nPc + nF) (cv.type.instantiateLevelParams cv.levelParams usj) =
      Expr.mkAppN (.const (D.member mm) usj)
        (args.map fun x => x.instantiateLevelParams cv.levelParams usj) := by
    rw [piBody_instLevels, piBody_of_stripPis _ _ hstrip,
      ConLeche.instantiateLevelParams_mkAppN]
    simp only [Expr.instantiateLevelParams]
    rw [map_param_subst' hnd husj]
  rw [hbody] at hin hwdB
  rw [eval_mkAppN_appList, eval_const] at hin
  obtain ⟨hwdA, hty⟩ := hwdB
  rw [eval_mkAppN_appList, eval_const] at hty
  rw [WD_mkAppN_iff] at hwdA
  obtain ⟨-, -, hsp⟩ := hwdA
  simp only [eval_const] at hsp
  -- the member's type
  obtain ⟨cvI, caps, hfI, hlI, -, -, hval, -⟩ := hrd mm hmm
  have hvl : (lv φ usj).length = cvI.levelParams.length := by
    rw [hlI, ← hlps]; simp [lv, husj]
  obtain ⟨-, hmemI⟩ := m.const_ty _ _ hfI (lv φ usj) hvl
  simp only [ConstantInfo.toConstantVal] at hmemI
  have hev := hval (Level.assign D.lps (lv φ usj))
  simp only [evalS] at hev
  rw [hlI, hev, hw] at hmemI
  -- split the arguments at the parameters
  obtain ⟨avs, havs⟩ : ∃ avs, avs = (args.map fun x =>
      x.instantiateLevelParams cv.levelParams usj).map (eval m.M φ σ₀ (pushList ys ρ₀)) :=
    ⟨_, rfl⟩
  rw [← havs] at hin hty hsp
  have hal : avs.length = D.nP + D.nIdx mm := by simp [havs, hlen, hnP]
  have hsplit : avs = avs.take D.nP ++ avs.drop D.nP := (List.take_append_drop _ _).symm
  rw [hsplit, appList_append] at hin hty
  rw [hsplit, SpineOk_append] at hsp
  have hne2 : appList (appList (m.M (D.member mm) (lv φ usj)) (avs.take D.nP)) (avs.drop D.nP) ≠ pt := hty.ne_pt
  have hne1 : appList (m.M (D.member mm) (lv φ usj)) (avs.take D.nP) ≠ pt := fun h => hne2 (by rw [h, appList_pt])
  have hfit1 := fitsS_of_spineOk hmemI hsp.1 hne1 (by simp [hal])
  have hm1 := appList_mem _ hmemI hfit1
  have hfit2 := fitsS_of_spineOk hm1 hsp.2 hne2 (by simp [hal])
  have hm2 := appList_mem _ hm1 hfit2
  rw [univ_zero] at hm2
  exact eq_pt_of_mem_univZero hm2 hin

/-- **The constructor's levels are its class's** at a fired spine (the comparand levels' value,
`cmpLevels`: the recursor's at a member class, the major's at an outside one) — the shape the
rule decoding (`GenRuleDecS`) states. -/
@[expose] def GenLvS {Mc : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}
    (env : Env) (Gm : (Name → Nat) → GenFamS V Mc K nT) (φ : Name → Nat) (cv : ConstantVal)
    (rP : Nat) (rl : RecRule) (c : Nat) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
  ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
  ∀ usj : List Level, usj.length = cvj.levelParams.length →
    Level.substFn φ cvj.levelParams usj =
      Level.substFn φ cvj.levelParams (cmpLevels rl cnP cv cvj rP us) →
    lv φ usj = ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps.map
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)

/-- **A class datum's constructors conclude in their member** (`LfpOwn.ctorConcl`, the
block install's coverage). -/
@[expose] def CtorConclS (env : Env) (D : LfpDatumS V) : Prop :=
  ∀ c, c < D.k → ∀ j, j < D.nctors c → ∃ cv nPc nF iT,
    env.find? (D.ctorName c j) = some (.ctorInfo cv nPc nF iT) ∧
    ∃ bs args, cv.type.stripPis (nPc + nF)
        = some (bs, Expr.mkAppN (.const (D.member c) (cv.levelParams.map .param)) args) ∧
      args.length = nPc + D.nIdx c

/-- **(P) at the generated recursors** (`GenExtraPS`): where the recursor's major domain holds
the point, the class is `Prop`-valued (the family's split and `genExtra_S_core`), so every
fitting application of the rule's constructor — the class's `j`-th, at the class's levels —
is the point (`ctorApp_pt_of_w0` at the constructors' model, the recursors' model agreeing). -/
theorem genExtraPS_of {envC env : Env} (mC : EnvModelS V envC) {M' : Name → List Nat → V}
    (hag : AgreeOn envC mC.M M') (hext : EnvExtS envC env) {K : Nat} {nT : Nat → Nat}
    {Gm : (Name → Nat) → GenFamS V mC.M K nT} (hS : ∀ ψ, (Gm ψ).Split) {φ : Name → Nat}
    {cv : ConstantVal} {mI rP c : Nat} {rl : RecRule} (hc : c < K)
    (hsp : GenSpineS M' Gm φ cv mI rP c) (hid : GenCtorIdS env Gm rl c)
    (hD : ∀ ψ, (Gm ψ).C.D c ∈ mC.lfpBlocks) (hcc : ∀ ψ, CtorConclS envC ((Gm ψ).C.D c))
    (hlv : GenLvS env Gm φ cv rP rl c) (hnd : ∀ ψ, ((Gm ψ).C.D c).lps.Nodup) :
    GenExtraPS env M' φ cv mI rP rl := by
  intro us hus cvj cnP cnF iT hfj usj husj hsub xs a hxl hfit ha ys hfitj hyl _
  obtain ⟨-, -, ht, hamem⟩ := genMajor_of_split hS hc hsp hus hfit
  -- the class is `Prop`-valued
  have hw0 : ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).w
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c) = 0 := by
    refine Decidable.byContradiction fun hw => ?_
    exact genExtra_S_core (Gm _).ok hc ht hamem hw ha
  obtain ⟨j, hj, hname, hnf, -, hmk⟩ := hid (Level.assign cv.levelParams (lv φ us))
  -- the record of the class's datum at the constructors' environment
  obtain ⟨-, -, hrd, ⟨-, hrdC⟩, -⟩ := mC.lfp_ok _ (hD (Level.assign cv.levelParams (lv φ us)))
  obtain ⟨cv₁, iT₁, hf₁, -, hlps₁, -⟩ := hrdC _ hmk j hj
  obtain ⟨cv₂, nPc, nF, iT₂, hf₂, bs, args, hstrip, hlen⟩ :=
    hcc (Level.assign cv.levelParams (lv φ us)) _ hmk j hj
  rw [hf₁] at hf₂
  obtain ⟨rfl, rfl, rfl, rfl⟩ : cv₁ = cv₂ ∧ _ = nPc ∧ _ = nF ∧ iT₁ = iT₂ := by
    injection hf₂ with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  have hfC := hext.find _ _ hf₁
  rw [← hname, hfj] at hfC
  injection hfC with hfC; injection hfC with h1 h2 h3 h4
  subst h1 h2 h3 h4
  -- the level values
  have hlvj := hlv us hus cvj _ _ iT hfj usj husj hsub
  obtain ⟨cvI, caps, -, hlI, -, -, -, hwc⟩ := hrd _ hmk
  have hw : ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).w
      (Level.assign ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps (lv φ usj)) = 0 := by
    rw [← hw0]
    refine hwc _ _ fun q hq => ?_
    rw [hlI] at hq
    rw [hlvj]
    exact assign_map_self _ _ q hq
  -- the model-free facts of the constructor
  have hres : (cvj.type.instantiateLevelParams cvj.levelParams usj).constsResolve envC = true := by
    have := constsResolve_storedType mC.wf hf₁ usj
    simpa [ConstantInfo.toConstantVal] using this
  -- the transport to the constructors' model
  have hcs : (envC.find? (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).ctorName
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j)).isSome = true := by rw [hf₁]; rfl
  simp only [teleS] at hfitj
  rw [← evalTele_congr_M hag _ ρ₀ hres] at hfitj
  show appList (M' (RecRule.ctor rl) (lv φ usj)) ys = pt
  rw [hname, ← hag _ hcs]
  have hnfj := hnf _ _ _ _ hfj
  refine ctorApp_pt_of_w0 mC hrd hmk hf₁ hstrip hlen rfl (by rw [hlps₁]; exact hnd _) hlps₁ φ
    husj hw (by rw [hyl, hnfj]) hfitj

end ConLeche.Model
