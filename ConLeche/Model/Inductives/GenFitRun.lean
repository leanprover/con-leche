module

public import ConLeche.Model.Inductives.GenRecStageRun
import ConLeche.Model.Env.CanonCrestS
import ConLeche.Model.Inductives.BlockReadS
import ConLeche.Semantics.EvalLift

public section

/-!
# A fitting constructor spine read at its class, and the fit rows (task NOTERM, Gen bulk H5)

* `fitsS_evalTele_split` — a fit of an `(a + b)`-fold telescope splits at `a`;
* `ctorSpine_class` — the core: a fitting spine `ys` of a recorded constructor at levels
  `usj` (whose values are the class's assignment `ψ` on the datum's level parameters) has its
  parameters fitting the datum's (`LfpCtorParsBackS`), its fields fitting the clause's fields
  at the carrier (`ctor_reads_carrier`), lies in the member at its parameters and the result
  indices, and its stored conclusion's index arguments read as those result indices
  (`LfpResIdxS`);
* `genFit2_of` — `GenFit2DecLS` (the decoding's converse: the class live, the indices pinned
  fit the class's index telescope, the application in the class's former).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. Splitting a telescope fit -/

theorem fitsS_evalTele_split {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} :
    ∀ (a b : Nat) {e : Expr} (ρ : Nat → V) (as : List V), (e.stripPis a).isSome = true →
      FitsS (evalTele M φ σ (a + b) ρ e) as →
      FitsS (evalTele M φ σ a ρ e) (as.take a) ∧
        FitsS (evalTele M φ σ b (pushList (as.take a) ρ) (piBody a e)) (as.drop a)
  | 0, b, e, ρ, as, _, h => by
    rw [Nat.zero_add] at h
    refine ⟨?_, ?_⟩
    · rw [List.take_zero]; exact trivial
    · rw [List.take_zero, List.drop_zero]; exact h
  | a + 1, b, .forallE A B, ρ, as, hs, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega] at h
    cases as with
    | nil => simp [evalTele, FitsS] at h
    | cons x xs =>
      simp only [evalTele, FitsS] at h
      have hs' : (B.stripPis a).isSome = true := by
        simpa [ConLeche.Expr.stripPis] using hs
      obtain ⟨h1, h2⟩ := fitsS_evalTele_split a b (push x ρ) xs hs' h.2
      exact ⟨⟨h.1, h1⟩, by simpa [pushList, piBody] using h2⟩
  | _ + 1, _, .bvar _, _, _, hs, _ | _ + 1, _, .fvar _ _, _, _, hs, _
  | _ + 1, _, .sort _, _, _, hs, _ | _ + 1, _, .const _ _, _, _, hs, _
  | _ + 1, _, .app _ _, _, _, hs, _ | _ + 1, _, .lam _ _, _, _, hs, _
  | _ + 1, _, .letE _ _ _, _, _, hs, _ | _ + 1, _, .lit _, _, _, hs, _
  | _ + 1, _, .proj _ _ _, _, _, hs, _ => by simp [ConLeche.Expr.stripPis] at hs

/-- **Two fits join to a fit of the longer telescope** (`fitsS_evalTele_split`'s converse). -/
theorem fitsS_evalTele_join {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} :
    ∀ (a b : Nat) {e : Expr} (ρ : Nat → V) (as bs : List V), (e.stripPis a).isSome = true →
      as.length = a → FitsS (evalTele M φ σ a ρ e) as →
      FitsS (evalTele M φ σ b (pushList as ρ) (piBody a e)) bs →
      FitsS (evalTele M φ σ (a + b) ρ e) (as ++ bs)
  | 0, b, e, ρ, as, bs, _, hl, _, h => by
    obtain rfl := List.length_eq_zero_iff.mp hl
    rw [Nat.zero_add, List.nil_append]; exact h
  | a + 1, b, .forallE A B, ρ, x :: xs, bs, hs, hl, h1, h2 => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [evalTele, FitsS, List.cons_append] at h1 ⊢
    have hs' : (B.stripPis a).isSome = true := by
      simpa [ConLeche.Expr.stripPis] using hs
    exact ⟨h1.1, fitsS_evalTele_join a b (push x ρ) xs bs hs' (by simpa using hl) h1.2
      (by simpa [pushList, piBody] using h2)⟩
  | _ + 1, _, .forallE _ _, _, [], _, _, hl, _, _ => by simp at hl
  | _ + 1, _, .bvar _, _, _, _, hs, _, _, _ | _ + 1, _, .fvar _ _, _, _, _, hs, _, _, _
  | _ + 1, _, .sort _, _, _, _, hs, _, _, _ | _ + 1, _, .const _ _, _, _, _, hs, _, _, _
  | _ + 1, _, .app _ _, _, _, _, hs, _, _, _ | _ + 1, _, .lam _ _, _, _, _, hs, _, _, _
  | _ + 1, _, .letE _ _ _, _, _, _, hs, _, _, _ | _ + 1, _, .lit _, _, _, _, hs, _, _, _
  | _ + 1, _, .proj _ _ _, _, _, _, hs, _, _, _ => by simp [ConLeche.Expr.stripPis] at hs

/-! ## 2. A constructor spine read at its class -/

/-- **A fitting spine of a recorded constructor, read at its class** (the core of the fit
rows): at levels `usj` whose values are the assignment `ψ` on the datum's level parameters, the
spine's parameters fit the datum's (`LfpCtorParsBackS`), its fields the clause's fields at the
carrier (`ctor_reads_carrier`), the application lies in the member at the parameters and the
result indices, and the stored conclusion's index arguments read as the result indices
(`LfpResIdxS`). -/
theorem ctorSpine_class {env : Env} (m : EnvModelS V env) {D : LfpDatumS V}
    (hD : D ∈ m.lfpBlocks) {c j : Nat} (hc : c < D.k) (hj : j < D.nctors c)
    {cv : ConstantVal} {iT : Name}
    (hf : env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT))
    (hcc : CtorConclS env D) (hpb : LfpCtorParsBackS env m.M D) (hres : LfpResIdxS env m.M D)
    (hnd : D.lps.Nodup) {φ ψ : Name → Nat} {usj : List Level}
    (husj : usj.length = cv.levelParams.length) (hlv : lv φ usj = D.lps.map ψ) {ys : List V}
    (hyl : ys.length = D.nP + D.nF c j)
    (hfit : FitsS (teleS m.M φ ys.length (cv.type.instantiateLevelParams cv.levelParams usj)) ys) :
    FitsS (D.params ψ) (ys.take D.nP) ∧
    FitsS (D.fields ψ c j (ys.take D.nP) (D.holes ψ (ys.take D.nP) (D.carrier ψ (ys.take D.nP))))
      (ys.drop D.nP) ∧
    appList (m.M (D.ctorName c j) (lv φ usj)) ys ∈ˢ
      appList (m.M (D.member c) (D.lps.map ψ)) (ys.take D.nP ++
        D.resIdx ψ c j (ys.take D.nP) (D.holes ψ (ys.take D.nP) (D.carrier ψ (ys.take D.nP)))
          (ys.drop D.nP)) ∧
    ∃ args : List Expr,
      piBody ys.length (cv.type.instantiateLevelParams cv.levelParams usj) =
        Expr.mkAppN (.const (D.member c) usj) args ∧ args.length = D.nP + D.nIdx c ∧
      (args.drop D.nP).map (eval m.M φ σ₀ (pushList ys ρ₀)) =
        D.resIdx ψ c j (ys.take D.nP) (D.holes ψ (ys.take D.nP) (D.carrier ψ (ys.take D.nP)))
          (ys.drop D.nP) := by
  obtain ⟨-, -, -, ⟨-, hrdC⟩, -⟩ := m.lfp_ok D hD
  obtain ⟨cv', iT', hf', -, hlps, -⟩ := hrdC c hc j hj
  rw [hf] at hf'
  obtain hcv : cv' = cv := by injection hf' with h; injection h with h1; exact h1.symm
  subst cv'
  obtain ⟨cv2, nPc, nF, iT2, hf2, bs, args, hstrip, hlen⟩ := hcc c hc j hj
  rw [hf] at hf2
  obtain ⟨h1, h2, h3, h4⟩ : cv2 = cv ∧ nPc = D.nP ∧ nF = D.nF c j ∧ iT2 = iT := by
    injection hf2 with h; injection h with h1 h2 h3 h4
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
  subst cv2 nPc nF iT2
  have hdef : cv.type.allLevelParamsDefined cv.levelParams = true := by
    have := (m.wf.consts _ (ConLeche.Env.find?_mem hf)).2.1
    simpa [ConstantInfo.toConstantVal] using this
  have hs : (cv.type.stripPis (D.nP + D.nF c j)).isSome = true := by rw [hstrip]; rfl
  have hsP := (stripPis_add_isSome _ _ hs).1
  have hag : ∀ q ∈ cv.levelParams, Level.assign cv.levelParams (usj.map (Level.eval φ)) q = ψ q := by
    intro q hq
    have : usj.map (Level.eval φ) = D.lps.map ψ := hlv
    rw [this, hlps]; rw [hlps] at hq
    exact assign_map_self ψ D.lps q hq
  have hfit0 := hfit
  simp only [teleS] at hfit
  rw [evalTele_instLevels_assign husj _ ρ₀ hdef, evalTele_congr_φ hag _ ρ₀ hdef, hyl] at hfit
  obtain ⟨h1, h2⟩ := fitsS_evalTele_split D.nP (D.nF c j) ρ₀ ys hsP hfit
  have hp : FitsS (D.params ψ) (ys.take D.nP) := hpb c hc j hj cv iT hf ψ _ hsP h1
  obtain ⟨hT, hB⟩ := ctor_reads_carrier m hD hc hj hf hs hp σ₀
  have hfs := hT.fitsS_iff.mp h2
  refine ⟨hp, hfs, ?_, ?_⟩
  · -- the application in the stored type's body
    have hct := m.const_at hf husj φ σ₀ ρ₀
    simp only [ConstantInfo.toConstantVal] at hct
    obtain ⟨-, hmem⟩ := hct
    rw [eval_const] at hmem
    have hsT : ((cv.type.instantiateLevelParams cv.levelParams usj).stripPis ys.length).isSome =
        true := stripPis_instLevels _ _ _ (by rw [hyl]; exact hs)
    rw [eval_piTele _ ρ₀ hsT] at hmem
    have hin := appList_mem _ hmem hfit0
    have hbody : eval m.M φ σ₀ (pushList ys ρ₀)
        (piBody ys.length (cv.type.instantiateLevelParams cv.levelParams usj)) =
        eval m.M ψ σ₀ (pushList (ys.drop D.nP) (pushList (ys.take D.nP) ρ₀))
          (piBody (D.nF c j) (piBody D.nP cv.type)) := by
      rw [piBody_instLevels, eval_instLevels_assign husj
        (piBody_allLevelParamsDefined _ hdef), eval_congr_φ hag _
        (piBody_allLevelParamsDefined _ hdef), hyl, piBody_add, ← pushList_append,
        List.take_append_drop]
    rw [hbody, hB _ hfs] at hin
    exact hin
  · -- the conclusion's index arguments
    have hpb' : piBody (D.nF c j) (piBody D.nP cv.type) =
        Expr.mkAppN (.const (D.member c) (cv.levelParams.map .param)) args := by
      rw [← piBody_add, piBody_of_stripPis _ _ hstrip]
    have hcvnd : cv.levelParams.Nodup := by rw [hlps]; exact hnd
    refine ⟨args.map fun x => x.instantiateLevelParams cv.levelParams usj, ?_, by
      rw [List.length_map, hlen], ?_⟩
    · rw [piBody_instLevels, hyl, piBody_add, hpb', ConLeche.instantiateLevelParams_mkAppN]
      simp only [Expr.instantiateLevelParams]
      rw [map_param_subst' hcvnd husj]
    · have hr := hres c hc j hj cv iT hf ψ (ys.take D.nP) (ys.drop D.nP) hp hfs σ₀
      rw [hpb', ConLeche.Expr.getAppArgs_mkAppN] at hr
      simp only [Expr.getAppArgs, List.nil_append] at hr
      rw [← hr, ← List.map_drop, List.map_map]
      refine List.map_congr_left fun a ha => ?_
      have haD : a.allLevelParamsDefined cv.levelParams = true := by
        have hA := piBody_allLevelParamsDefined (D.nF c j) (piBody_allLevelParamsDefined D.nP hdef)
        rw [hpb'] at hA
        refine alpd_getAppArgs _ hA a ?_
        rw [ConLeche.Expr.getAppArgs_mkAppN]
        simp only [Expr.getAppArgs, List.nil_append]
        exact List.mem_of_mem_drop ha
      simp only [Function.comp]
      rw [eval_instLevels_assign husj haD, eval_congr_φ hag _ haD, ← pushList_append,
        List.take_append_drop]

/-- **A constructor spine at its class's frame** (`ctorSpine_class`'s converse): at fitting
parameters and fields fitting the clause's fields at the carrier, the spine fits the stored
type at levels `usj` (valued as `ψ` on the datum's level parameters), is spine-ok, and reads as
the injection. -/
theorem ctorSpine_forward {env : Env} (m : EnvModelS V env) {D : LfpDatumS V}
    (hD : D ∈ m.lfpBlocks) {c j : Nat} (hc : c < D.k) (hj : j < D.nctors c)
    {cv : ConstantVal} {iT : Name}
    (hf : env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT))
    (hcc : CtorConclS env D) {φ ψ : Name → Nat} {usj : List Level}
    (husj : usj.length = cv.levelParams.length) (hlv : lv φ usj = D.lps.map ψ) {ps fs : List V}
    (hp : FitsS (D.params ψ) ps)
    (hfs : FitsS (D.fields ψ c j ps (D.holes ψ ps (D.carrier ψ ps))) fs) :
    FitsS (teleS m.M φ (ps ++ fs).length (cv.type.instantiateLevelParams cv.levelParams usj))
      (ps ++ fs) ∧
    SpineOk (m.M (D.ctorName c j) (lv φ usj)) (ps ++ fs) ∧
    appList (m.M (D.ctorName c j) (lv φ usj)) (ps ++ fs) = D.inj ψ c j fs := by
  obtain ⟨hcl, -, -, ⟨-, hrdC⟩, -⟩ := m.lfp_ok D hD
  obtain ⟨cv', iT', hf', -, hlps, hpf, -⟩ := hrdC c hc j hj
  rw [hf] at hf'
  obtain hcv : cv' = cv := by injection hf' with h; injection h with h1; exact h1.symm
  subst cv'
  obtain ⟨cv2, nPc, nF, iT2, hf2, bs, args, hstrip, hlen⟩ := hcc c hc j hj
  rw [hf] at hf2
  obtain ⟨h1, h2, h3, h4⟩ : cv2 = cv ∧ nPc = D.nP ∧ nF = D.nF c j ∧ iT2 = iT := by
    injection hf2 with h; injection h with h1 h2 h3 h4
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
  subst cv2 nPc nF iT2
  have hdef : cv.type.allLevelParamsDefined cv.levelParams = true := by
    have := (m.wf.consts _ (ConLeche.Env.find?_mem hf)).2.1
    simpa [ConstantInfo.toConstantVal] using this
  have hs : (cv.type.stripPis (D.nP + D.nF c j)).isSome = true := by rw [hstrip]; rfl
  have hsP := (stripPis_add_isSome _ _ hs).1
  have hag : ∀ q ∈ cv.levelParams, Level.assign cv.levelParams (usj.map (Level.eval φ)) q = ψ q := by
    intro q hq
    have : usj.map (Level.eval φ) = D.lps.map ψ := hlv
    rw [this, hlps]; rw [hlps] at hq
    exact assign_map_self ψ D.lps q hq
  obtain ⟨hT, -⟩ := ctor_reads_carrier m hD hc hj hf hs hp σ₀
  have hpl : ps.length = D.nP := hp.length_eq
  have hfl : fs.length = D.nF c j := by
    have := hfs.length_eq; exact this
  have hfit : FitsS (teleS m.M φ (ps ++ fs).length
      (cv.type.instantiateLevelParams cv.levelParams usj)) (ps ++ fs) := by
    simp only [teleS]
    rw [evalTele_instLevels_assign husj _ ρ₀ hdef, evalTele_congr_φ hag _ ρ₀ hdef,
      List.length_append, hpl, hfl]
    exact fitsS_evalTele_join _ _ ρ₀ ps fs hsP hpl (hpf ψ ps hp hsP) (hT.fitsS_iff.mpr hfs)
  have hct := m.const_at hf husj φ σ₀ ρ₀
  simp only [ConstantInfo.toConstantVal] at hct
  obtain ⟨hwd, hmem⟩ := hct
  rw [eval_const] at hmem
  have hsT : ((cv.type.instantiateLevelParams cv.levelParams usj).stripPis
      (ps ++ fs).length).isSome = true :=
    stripPis_instLevels _ _ _ (by rw [List.length_append, hpl, hfl]; exact hs)
  rw [eval_piTele _ ρ₀ hsT] at hmem
  refine ⟨hfit, spineOk_of_mem _ hmem (teleTy_of_WD _ hsT hwd.1) hfit, ?_⟩
  obtain ⟨hhf, hti⟩ := hcl.hfits_of_fields hp (Nat.lt_of_lt_of_le hc hcl.kN) hj hfs
  have hct' := hcl.ctor _ (Nat.lt_of_lt_of_le hc hcl.kN) j _ _ _ _ hp hti hhf
  rw [show lv φ usj = D.lps.map ψ from hlv]
  exact hct'

/-! ## 3. The decoding's converse (`GenFit2DecLS`) -/

section Fit2

variable {envC env : Env} (mC : EnvModelS V envC) {M' : Name → List Nat → V} {K : Nat}
  {nT : Nat → Nat} {Gm : (Name → Nat) → GenFamS V mC.M K nT}

/-- **The fired constructor's spine at its class's frame** (the parameters of `RuleParamsReadS`
are the class's at the prefix). -/
@[expose] def GenParsReadS (M' : Name → List Nat → V) (Gm : (Name → Nat) → GenFamS V mC.M K nT)
    (φ : Name → Nat) (cv : ConstantVal) (rP : Nat) (rl : RecRule) (c : Nat) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length → ∀ (cnP : Nat) (xs ps : List V),
    cnP = ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP → xs.length = rP →
    FitsS (teleS M' φ rP (cv.type.instantiateLevelParams cv.levelParams us)) xs →
    RuleParamsReadS M' φ cv cnP us rl xs ps →
    (Gm (Level.assign cv.levelParams (lv φ us))).C.ps c xs = ps

/-- **`GenFit2DecLS` from the constructor's reading at its class** (`ctorSpine_class`): the
fired spine's parameters are the class's at the prefix (`GenParsReadS`), fit the datum's
(`LfpCtorParsBackS`), the index pin and `LfpResIdxS` make the pinned indices the result
indices, which fit the class's index telescope (`resIdxFit`), and the application lies in the
member there. -/
theorem genFit2_of (hag : AgreeOn envC mC.M M') (hext : EnvExtS envC env)
    {φ : Name → Nat} {cv : ConstantVal} {mI rP c : Nat} {rl : RecRule} (hc : c < K)
    (hid : GenCtorIdS env Gm rl c) (hlev : RecRuleLevelsS env rl)
    (hlvAt : GenLvAtS env Gm φ cv rP rl c)
    (hD : ∀ ψ, (Gm ψ).C.D c ∈ mC.lfpBlocks) (hcc : ∀ ψ, CtorConclS envC ((Gm ψ).C.D c))
    (hpb : ∀ ψ, LfpCtorParsBackS envC mC.M ((Gm ψ).C.D c))
    (hres : ∀ ψ, LfpResIdxS envC mC.M ((Gm ψ).C.D c))
    (hG : ∀ ψ xs, (Gm ψ).C.G c xs)
    (hnI : ∀ ψ, ((Gm ψ).C.D c).nIdx ((Gm ψ).C.m c) = mI - rP)
    (hps : GenParsReadS mC M' Gm φ cv rP rl c) :
    GenFit2DecLS env M' Gm φ cv mI rP rl c := by
  intro us hus cvj cnP cnF iT hfj usj husj hsub xs ps hxl hxs hpr fs is hfl hil hfit hpin
  obtain ⟨j, hj, hname, hnf, -, hm⟩ := hid (Level.assign cv.levelParams (lv φ us))
  obtain ⟨-, -, -, ⟨-, hrdC⟩, -⟩ := mC.lfp_ok _ (hD (Level.assign cv.levelParams (lv φ us)))
  obtain ⟨cv₁, iT₁, hf₁, -, hlps₁, -⟩ := hrdC _ hm j hj
  have hfE := hext.find _ _ hf₁
  rw [← hname, hfj] at hfE
  obtain ⟨h1, h2, h3, h4⟩ : cvj = cv₁ ∧ cnP = _ ∧ cnF = _ ∧ iT = iT₁ := by
    injection hfE with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  subst h1 h2 h3 h4
  have hlvj := (genLv_of hlev hlvAt).1 us hus _ _ _ _ hfj usj husj hsub
  obtain ⟨hlpsj, hndj, -⟩ := hlvAt us hus _ _ _ _ hfj
  have hnd : ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps.Nodup := by
    rw [← hlpsj]; exact hndj
  have hpl : ps.length = ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP := hpr.1
  have hfl' := hnf _ _ _ _ hfj
  have hyl : (ps ++ fs).length = ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP +
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nF
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j := by
    rw [List.length_append, hpl, hfl, hfl']
  have hTV : (cvj.type.instantiateLevelParams cvj.levelParams usj).constsResolve envC = true := by
    have := constsResolve_storedType mC.wf hf₁ usj
    simpa [ConstantInfo.toConstantVal] using this
  have hfit' := hfit
  simp only [teleS] at hfit'
  rw [← evalTele_congr_M hag _ ρ₀ hTV] at hfit'
  obtain ⟨hp, hfs, hin, args, hpbody, hal, hargs⟩ :=
    ctorSpine_class mC (hD _) hm hj hf₁ (hcc _) (hpb _) (hres _) hnd husj hlvj hyl hfit'
  simp only [List.take_left' hpl, List.drop_left' hpl] at hp hfs hin hargs
  -- the pinned indices are the result indices
  have hpin' := ((iotaIndexPinS_iff hag hTV _ _ _ _ _ _).1).mpr hpin
  obtain ⟨H, cargs, hHe, hor, hcp⟩ := hpin'
  have hcl := (Gm (Level.assign cv.levelParams (lv φ us))).ok.cl c hc
  have hri := hcl.resIdxFit _ _ hp _ ((Gm _).ok.lt_N hc) j hj fs hfs
  have hrl := hri.length_eq
  have hnIc := hnI (Level.assign cv.levelParams (lv φ us))
  have his : is = ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).resIdx
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j ps
      (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).holes
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c) ps
        (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).carrier
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c) ps)) fs := by
    apply List.ext_getElem (by rw [hil, hrl, hnIc])
    intro i hi1 hi2
    have hi : i < mI - rP := by rw [← hil]; exact hi1
    have hlen2 : cargs.length = ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP +
        (mI - rP) := by
      rcases hor with h | h
      · omega
      · rw [h]
    have hargsE : args = cargs := by
      have ha := congrArg Expr.getAppArgs (hHe.symm.trans hpbody)
      rw [ConLeche.Expr.getAppArgs_mkAppN, ConLeche.Expr.getAppArgs_mkAppN] at ha
      simp only [Expr.getAppArgs, List.nil_append] at ha
      have hl := congrArg List.length ha
      rw [List.length_append, hal, hlen2, hnIc] at hl
      have hH : H.getAppArgs = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hH, List.nil_append] at ha
      exact ha.symm
    have hq := hcp i hi
    rw [← hpl] at hq
    have hx : (xs ++ is).getD (rP + i) empty = is[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        show rP + i - xs.length = i by omega, List.getElem?_eq_getElem hi1, Option.getD_some]
    rw [hx] at hq
    rw [← hq]
    rw [List.getElem_of_eq hargs.symm hi2, List.getElem_map, List.getElem_drop, ← hargsE,
      List.getD_eq_getElem?_getD, hpl, List.getElem?_eq_getElem, Option.getD_some]
  have hpsE := hps us hus _ xs ps rfl hxl hxs hpr
  refine ⟨⟨hG _ _, by rw [hpsE]; exact hp⟩, ?_, ?_⟩
  · show FitsS (((Gm _).C.D c).ids ((Gm _).C.m c) ((Gm _).C.ψ c) ((Gm _).C.ps c xs)) is
    rw [hpsE, his]; exact hri
  · have hcs : (envC.find? (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).ctorName
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j)).isSome = true := by
      rw [hf₁]; rfl
    show appList (M' (RecRule.ctor rl) (lv φ usj)) (ps ++ fs) ∈ˢ _
    rw [hname, ← hag _ hcs, hpsE, his]
    exact hin

end Fit2

/-! ## 4. (T) (`GenExtraTS`) -/

section ExtraT

variable {envC env : Env} (mC : EnvModelS V envC) {M' : Name → List Nat → V} {K : Nat}
  {nT : Nat → Nat} {Gm : (Name → Nat) → GenFamS V mC.M K nT}

/-- **(T) from the constructor's readings**: a fitting, spine-ok constructor application, no
point, landing as the major of a fitting recursor spine at a family never `Prop` (`GenNZS`), is
(read at its own levels, `ctorSpine_class` + `ctorSpine_forward`; its width nonzero since it is
no point, `ctorApp_pt_of_w0`) the injection of its fields, which the major's decoding at the
class (`carrier_case`, `injFrame`, `mkInj`) makes the class's constructor `j` at the same
fields; the class's own spine at the comparand levels (`ctorSpine_forward`) has that value. -/
theorem genExtraT_of (hag : AgreeOn envC mC.M M') (hext : EnvExtS envC env)
    (hS : ∀ ψ, (Gm ψ).Split) {φ : Name → Nat} {cv : ConstantVal} {mI rP c : Nat}
    {rl : RecRule} (hc : c < K) (hsp : GenSpineS M' Gm φ cv mI rP c)
    (hnz : GenNZS env M' Gm φ cv mI rP rl c) (hid : GenCtorIdS env Gm rl c)
    (hlev : RecRuleLevelsS env rl) (hlvAt : GenLvAtS env Gm φ cv rP rl c)
    (hD : ∀ ψ, (Gm ψ).C.D c ∈ mC.lfpBlocks) (hcc : ∀ ψ, CtorConclS envC ((Gm ψ).C.D c))
    (hpb : ∀ ψ, LfpCtorParsBackS envC mC.M ((Gm ψ).C.D c))
    (hres : ∀ ψ, LfpResIdxS envC mC.M ((Gm ψ).C.D c)) :
    GenExtraTS env M' φ cv mI rP rl := by
  intro us hus cvj cnP cnF iT hfj hnzj usj husj xs ys hxl hyl hfit hfitj hspj hne
  obtain ⟨j, hj, hname, hnf, -, hm⟩ := hid (Level.assign cv.levelParams (lv φ us))
  obtain ⟨hcl0, -, hrd, ⟨-, hrdC⟩, -⟩ := mC.lfp_ok _ (hD (Level.assign cv.levelParams (lv φ us)))
  obtain ⟨cv₁, iT₁, hf₁, -, hlps₁, -⟩ := hrdC _ hm j hj
  have hfE := hext.find _ _ hf₁
  rw [← hname, hfj] at hfE
  obtain ⟨h1, h2, h3, h4⟩ : cvj = cv₁ ∧ cnP = _ ∧ cnF = _ ∧ iT = iT₁ := by
    injection hfE with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  subst h1 h2 h3 h4
  obtain ⟨hlpsj, hndj, hcmp⟩ := hlvAt us hus _ _ _ _ hfj
  have hnd : ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps.Nodup := by
    rw [← hlpsj]; exact hndj
  have hfl' := hnf _ _ _ _ hfj
  have hyl' : ys.length = ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP +
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nF
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j := by rw [hyl, hfl']
  have hTV : (cvj.type.instantiateLevelParams cvj.levelParams usj).constsResolve envC = true := by
    have := constsResolve_storedType mC.wf hf₁ usj
    simpa [ConstantInfo.toConstantVal] using this
  have hfitj' := hfitj
  simp only [teleS] at hfitj'
  rw [← evalTele_congr_M hag _ ρ₀ hTV] at hfitj'
  have hcs : (envC.find? (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).ctorName
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j)).isSome = true := by
    rw [hf₁]; rfl
  have hMc : M' (RecRule.ctor rl) = mC.M (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).ctorName
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j) := by rw [hname, ← hag _ hcs]
  -- the spine at its own levels
  have hlvj : lv φ usj = ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps.map
      (Level.assign ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps (lv φ usj)) :=
    (map_assign_self hnd (by simp [lv, husj, hlpsj])).symm
  obtain ⟨hp, hfs, -, -⟩ :=
    ctorSpine_class mC (hD _) hm hj hf₁ (hcc _) (hpb _) (hres _) hnd husj hlvj hyl' hfitj'
  obtain ⟨-, -, happ⟩ := ctorSpine_forward mC (hD _) hm hj hf₁ (hcc _) husj hlvj hp hfs
  rw [List.take_append_drop] at happ
  -- its width is nonzero
  obtain ⟨cv₂, nPc, nF, iT₂, hf₂, bs, args, hstrip, hlen⟩ := hcc _ _ hm j hj
  rw [hf₁] at hf₂
  obtain ⟨g1, g2, g3, g4⟩ : cv₂ = cvj ∧ nPc = _ ∧ nF = _ ∧ iT₂ = iT := by
    injection hf₂ with h; injection h with h1 h2 h3 h4
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
  subst cv₂ nPc nF iT₂
  have hne' : appList (mC.M (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).ctorName
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j) (lv φ usj)) ys ≠ pt := by
    rw [← hMc]; exact hne
  have hwj : ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).w
      (Level.assign ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps (lv φ usj)) ≠ 0 := by
    intro hw
    exact hne' (ctorApp_pt_of_w0 mC hrd hm hf₁ hstrip hlen rfl hndj hlps₁ φ husj
      hw hyl' hfitj')
  -- the major's decoding at the class
  have hw := hnz us hus cvj _ _ iT hfj hnzj xs _ hxl hfit
  obtain ⟨hl, -, hti, hx⟩ := genMajor_of_split hS hc hsp hus hfit
  have hok := (Gm (Level.assign cv.levelParams (lv φ us))).ok
  have hcl := hok.cl c hc
  obtain ⟨j', fs', hf', heq⟩ :=
    hcl.carrier_case hl.2 (hok.lt_N hc) (TgtClsS.idx_of_mem_Is hti) hx
  have hca : ctorApp M' φ rl usj ys = ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).inj
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j (ys.drop
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP) := by
    show appList (M' (RecRule.ctor rl) (lv φ usj)) ys = _
    rw [hMc, happ, hcl.injFrame _ _ hwj hw]
  rw [hca] at heq
  have hdl : (ys.drop ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP).length =
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nF
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j := by
    rw [List.length_drop, hyl']; omega
  obtain ⟨rfl, hfsE⟩ := hcl.mkInj _ hw _ (hok.lt_N hc) j _ j' fs' hj hf'.1 hdl
    hf'.2.1.length_eq heq
  rw [← hfsE] at hf'
  -- the class's own spine at the comparand levels
  have hcml : (cmpLevels rl ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP cv cvj rP
      us).length = cvj.levelParams.length := by
    rw [cmpLevels, ConLeche.recFireComparands_fst_length]
    exact hlev cvj _ _ iT hfj
  obtain ⟨hfit2, hsp2, happ2⟩ := ctorSpine_forward mC (hD _) hm hj hf₁ (hcc _) hcml hcmp hl.2
    hf'.2.1
  have hpl : ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c (xs.take rP)).length =
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP := hl.2.length_eq
  refine ⟨cmpLevels rl ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP cv cvj rP us,
    (Gm (Level.assign cv.levelParams (lv φ us))).C.ps c (xs.take rP) ++
      ys.drop ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP,
    hcml, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, hpl, hdl, hyl']
  · rw [List.drop_left' hpl]
  · simp only [teleS]
    rw [← evalTele_congr_M hag _ ρ₀ (by
      have := constsResolve_storedType mC.wf hf₁
        (cmpLevels rl ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP cv cvj rP us)
      simpa [ConstantInfo.toConstantVal] using this)]
    exact hfit2
  · rw [hMc]; exact hsp2
  · show appList (M' (RecRule.ctor rl) _) _ = ctorApp M' φ rl usj ys
    rw [hca, hMc, happ2]

end ExtraT

/-! ## 5. (U) (`GenExtraUS`) -/

/-- **The datum's parameters fit the constructor's parameter binders** at levels `usj` valued
as `ψ` on the datum's level parameters (`LfpCtorReadsS`'s parameter clause). -/
theorem ctorPars_forward {env : Env} (m : EnvModelS V env) {D : LfpDatumS V}
    (hD : D ∈ m.lfpBlocks) {c j : Nat} (hc : c < D.k) (hj : j < D.nctors c)
    {cv : ConstantVal} {iT : Name}
    (hf : env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT))
    (hsP : (cv.type.stripPis D.nP).isSome = true) {φ ψ : Name → Nat} {usj : List Level}
    (husj : usj.length = cv.levelParams.length) (hlv : lv φ usj = D.lps.map ψ) {ps : List V}
    (hp : FitsS (D.params ψ) ps) :
    FitsS (teleS m.M φ D.nP (cv.type.instantiateLevelParams cv.levelParams usj)) ps := by
  obtain ⟨-, -, -, ⟨-, hrdC⟩, -⟩ := m.lfp_ok D hD
  obtain ⟨cv', iT', hf', -, hlps, hpf, -⟩ := hrdC c hc j hj
  rw [hf] at hf'
  obtain hcv : cv' = cv := by injection hf' with h; injection h with h1; exact h1.symm
  subst cv'
  have hdef : cv.type.allLevelParamsDefined cv.levelParams = true := by
    have := (m.wf.consts _ (ConLeche.Env.find?_mem hf)).2.1
    simpa [ConstantInfo.toConstantVal] using this
  have hag : ∀ q ∈ cv.levelParams, Level.assign cv.levelParams (usj.map (Level.eval φ)) q = ψ q := by
    intro q hq
    have : usj.map (Level.eval φ) = D.lps.map ψ := hlv
    rw [this, hlps]; rw [hlps] at hq
    exact assign_map_self ψ D.lps q hq
  simp only [teleS]
  rw [evalTele_instLevels_assign husj _ ρ₀ hdef, evalTele_congr_φ hag _ ρ₀ hdef]
  exact hpf ψ ps hp hsP

section ExtraU

variable {envC env : Env} (mC : EnvModelS V envC) {M' : Name → List Nat → V} {K : Nat}
  {nT : Nat → Nat} {Gm : (Name → Nat) → GenFamS V mC.M K nT}

/-- **(U)'s parameter comparisons at the class**: where the constructor application is the
point, the fired spine's parameters and the class's at the prefix agree wherever neither is
the point (the plain rule's comparison with the prefix, the nested rule's with the pins, which
are the class's parameters at the prefix). -/
@[expose] def GenParsCondS (M' : Name → List Nat → V) (Gm : (Name → Nat) → GenFamS V mC.M K nT)
    (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) (c : Nat) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length → ∀ (cnP : Nat) (usj : List Level)
    (xs ys : List V), cnP = ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP →
    xs.length = mI →
    (RecRule.fire rl = .plain → ctorApp M' φ rl usj ys = pt →
      ∀ i, i < cnP → i < mI →
        ys.getD i empty ≠ pt → xs.getD i empty ≠ pt → ys.getD i empty = xs.getD i empty) →
    (∀ lvls pins, RecRule.fire rl = .nested lvls pins → ctorApp M' φ rl usj ys = pt →
      ∀ i, i < cnP →
        ys.getD i empty ≠ pt → pinVal M' φ cv us pins i (xs.take rP) ≠ pt →
        ys.getD i empty = pinVal M' φ cv us pins i (xs.take rP)) →
    ctorApp M' φ rl usj ys = pt →
    ∀ i, i < cnP → (ys.take cnP).getD i pt ≠ pt →
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c (xs.take rP)).getD i pt ≠ pt →
      (ys.take cnP).getD i pt =
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c (xs.take rP)).getD i pt

/-- **(U) from the constructor's readings**: at a point constructor application both the
fired spine's parameters and the class's at the prefix fit the constructor's parameter binders
(`ctorSpine_class`'s split, `ctorPars_forward`), so the conditional comparisons
(`GenParsCondS`) make them equal (`FitsS.eq_of_cond_getD`); then the result indices and the
recursor's indices both fit the class's index telescope there, and the conditional index pin
makes them equal: the pin holds exactly. -/
theorem genExtraU_of (hag : AgreeOn envC mC.M M') (hext : EnvExtS envC env)
    (hS : ∀ ψ, (Gm ψ).Split) {φ : Name → Nat} {cv : ConstantVal} {mI rP c : Nat}
    {rl : RecRule} (hc : c < K) (hsp : GenSpineS M' Gm φ cv mI rP c)
    (hid : GenCtorIdS env Gm rl c) (hlev : RecRuleLevelsS env rl)
    (hlvAt : GenLvAtS env Gm φ cv rP rl c)
    (hD : ∀ ψ, (Gm ψ).C.D c ∈ mC.lfpBlocks) (hcc : ∀ ψ, CtorConclS envC ((Gm ψ).C.D c))
    (hpb : ∀ ψ, LfpCtorParsBackS envC mC.M ((Gm ψ).C.D c))
    (hres : ∀ ψ, LfpResIdxS envC mC.M ((Gm ψ).C.D c))
    (hpc : GenParsCondS mC M' Gm φ cv mI rP rl c) :
    GenExtraUS env M' φ cv mI rP rl := by
  intro us hus cvj cnP cnF iT hfj usj husj hsub xs ys hxl hyl hfit hfitj hspj hplain hnested
    hpinC hpt
  obtain ⟨j, hj, hname, hnf, -, hm⟩ := hid (Level.assign cv.levelParams (lv φ us))
  obtain ⟨hcl0, -, -, ⟨-, hrdC⟩, -⟩ := mC.lfp_ok _ (hD (Level.assign cv.levelParams (lv φ us)))
  obtain ⟨cv₁, iT₁, hf₁, -, hlps₁, -⟩ := hrdC _ hm j hj
  have hfE := hext.find _ _ hf₁
  rw [← hname, hfj] at hfE
  obtain ⟨h1, h2, h3, h4⟩ : cvj = cv₁ ∧ cnP = _ ∧ cnF = _ ∧ iT = iT₁ := by
    injection hfE with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  subst h1 h2 h3 h4
  have hlvc := (genLv_of hlev hlvAt).1 us hus _ _ _ _ hfj usj husj hsub
  obtain ⟨hlpsj, hndj, -⟩ := hlvAt us hus _ _ _ _ hfj
  have hnd : ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).lps.Nodup := by
    rw [← hlpsj]; exact hndj
  have hfl' := hnf _ _ _ _ hfj
  have hyl' : ys.length = ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP +
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nF
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j := by rw [hyl, hfl']
  have hTV : (cvj.type.instantiateLevelParams cvj.levelParams usj).constsResolve envC = true := by
    have := constsResolve_storedType mC.wf hf₁ usj
    simpa [ConstantInfo.toConstantVal] using this
  have hfitj' := hfitj
  simp only [teleS] at hfitj'
  rw [← evalTele_congr_M hag _ ρ₀ hTV] at hfitj'
  obtain ⟨hp, hfs, -, args, hpbody, hal, hargs⟩ :=
    ctorSpine_class mC (hD _) hm hj hf₁ (hcc _) (hpb _) (hres _) hnd husj hlvc hyl' hfitj'
  obtain ⟨hl, his, -, -⟩ := genMajor_of_split hS hc hsp hus hfit
  -- the parameters are the class's at the prefix
  obtain ⟨cv₂, nPc, nF, iT₂, hf₂, bs, args₂, hstrip, -⟩ := hcc _ _ hm j hj
  rw [hf₁] at hf₂
  obtain ⟨g1, g2, g3, g4⟩ : cv₂ = cvj ∧ nPc = _ ∧ nF = _ ∧ iT₂ = iT := by
    injection hf₂ with h; injection h with h1 h2 h3 h4
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
  subst cv₂ nPc nF iT₂
  have hsP : (cvj.type.stripPis ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP).isSome =
      true := (stripPis_add_isSome _ _ (by rw [hstrip]; rfl)).1
  have hsPT : ((cvj.type.instantiateLevelParams cvj.levelParams usj).stripPis
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP).isSome = true :=
    stripPis_instLevels _ _ _ hsP
  have hct := mC.const_at hf₁ husj φ σ₀ ρ₀
  simp only [ConstantInfo.toConstantVal] at hct
  have hTT := teleTy_of_WD _ (σ := σ₀) (ρ := ρ₀) hsPT hct.1.1
  rw [hyl'] at hfitj'
  have hys1 := (fitsS_evalTele_split _ _ ρ₀ ys hsPT hfitj').1
  have hcp1 := ctorPars_forward mC (hD _) hm hj hf₁ hsP husj hlvc hl.2
  have hpsE : ys.take ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP =
      (Gm (Level.assign cv.levelParams (lv φ us))).C.ps c (xs.take rP) :=
    ConLeche.SetTheory.Tower.FitsS.eq_of_cond_getD hTT hys1 hcp1 fun i hi =>
      hpc us hus _ usj xs ys rfl hxl hplain hnested hpt i hi
  -- the result indices are the recursor's indices
  rw [hpsE] at hp hfs hargs
  have hok := (Gm (Level.assign cv.levelParams (lv φ us))).ok
  have hcl := hok.cl c hc
  have hri := hcl.resIdxFit _ _ hp _ (hok.lt_N hc) j hj _ hfs
  have hTI := (hcl.idxOk _ _ hp _ (hok.lt_N hc)).teleTy
  have hpinC' := ((iotaIndexPinS_iff hag hTV _ _ _ _ _ _).2).mpr (hpinC hpt)
  obtain ⟨H, cargs, hHe, hor, hcp⟩ := hpinC'
  have hnI : ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nIdx
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) = mI - rP := by
    have := his.length_eq
    rw [List.length_drop, hxl] at this
    exact this.symm
  have hrl := hri.length_eq
  have hval : ∀ (l : List V) (k : Nat) (h : k < l.length), l.getD k pt = l[k] := fun l k h => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  -- at an index position the argument reads as the result index
  have hR : ∀ i, i < mI - rP → (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).resIdx
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c (xs.take rP))
      (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).holes
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c (xs.take rP))
        (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).carrier
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c (xs.take rP))))
      (ys.drop ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP)).getD i pt =
      eval mC.M φ σ₀ (pushList ys ρ₀) (cargs.getD
        (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP + i) default) := by
    intro i hi
    have hor' : cargs.length = ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP +
        (mI - rP) := by
      rcases hor with h | h
      · omega
      · exact h
    have hargsE : args = cargs := by
      have ha := congrArg Expr.getAppArgs (hHe.symm.trans hpbody)
      rw [ConLeche.Expr.getAppArgs_mkAppN, ConLeche.Expr.getAppArgs_mkAppN] at ha
      simp only [Expr.getAppArgs, List.nil_append] at ha
      have hl := congrArg List.length ha
      rw [List.length_append, hal, hor', hnI] at hl
      have hH : H.getAppArgs = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hH, List.nil_append] at ha
      exact ha.symm
    have hiR : i < (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).resIdx
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c (xs.take rP))
      (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).holes
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c (xs.take rP))
        (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).carrier
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c (xs.take rP))))
      (ys.drop ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP)).length := by rw [hrl, hnI]; exact hi
    rw [hval _ _ hiR, List.getElem_of_eq hargs.symm hiR, List.getElem_map, List.getElem_drop,
      ← hargsE, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, Option.getD_some]
  have hX : ∀ i, i < mI - rP → (xs.drop rP).getD i pt = xs.getD (rP + i) empty := by
    intro i hi
    have hir : i < (xs.drop rP).length := by rw [List.length_drop, hxl]; omega
    rw [hval _ _ hir, List.getElem_drop, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem, Option.getD_some]
  have hidxE : ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).resIdx
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j
      ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c (xs.take rP))
      (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).holes
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c (xs.take rP))
        (((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).carrier
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c)
          ((Gm (Level.assign cv.levelParams (lv φ us))).C.ps c (xs.take rP))))
      (ys.drop ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP) = xs.drop rP := by
    refine ConLeche.SetTheory.Tower.FitsS.eq_of_cond_getD hTI hri his fun i hi h1 h2 => ?_
    have hi' : i < mI - rP := by rw [← hnI]; exact hi
    rw [hR i hi'] at h1 ⊢
    rw [hX i hi'] at h2 ⊢
    exact hcp i hi' h1 h2
  refine ((iotaIndexPinS_iff hag hTV _ _ _ _ _ _).1).mp ⟨H, cargs, hHe, hor, fun i hi => ?_⟩
  rw [← hR i hi, hidxE, hX i hi]

end ExtraU

end ConLeche.Model
