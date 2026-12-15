module

public import ConLeche.Model.Inductives.GenRecStageRun
public import ConLeche.Model.Inductives.GenLevelRow
public import ConLeche.Model.Inductives.GenRuleWire
import ConLeche.Model.Inductives.GenDeclRun
import ConLeche.Model.Inductives.StructBody
import ConLeche.Model.Inductives.ContFrameRead
import ConLeche.Model.RecRulesCons
import ConLeche.Model.Inductives.CtorCrest
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.InstLevels
import ConLeche.Model.Env.CanonCrest
import ConLeche.Model.Inductives.BlockRead
import ConLeche.Model.Inductives.BlockFormers
import ConLeche.Semantics.EvalLift

public section

/-!
# A fitting constructor spine read at its class, and the fit rows (task NOTERM, Gen bulk H5)

* `fitsS_evalTele_split` — a fit of an `(a + b)`-fold telescope splits at `a`;
* `ctorSpine_class` — the core: a fitting spine `ys` of a recorded constructor at levels
  `usj` (whose values are the class's assignment `ψ` on the datum's level parameters) has its
  parameters fitting the datum's (`LfpCtorPars`), its fields fitting the clause's fields
  at the carrier (`ctor_reads_carrier`), lies in the member at its parameters and the result
  indices, and its stored conclusion's index arguments read as those result indices
  (`LfpResIdx`);
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- **A class datum's constructors conclude in their member** (`LfpOwn.ctorConcl`, the
block install's coverage). -/
@[expose] def CtorConcl (env : Env) (D : LfpDatum V) : Prop :=
  ∀ c, c < D.k → ∀ j, j < D.nctors c → ∃ cv nPc nF iT,
    env.find? (D.ctorName c j) = some (.ctorInfo cv nPc nF iT) ∧
    ∃ bs args, cv.type.stripPis (nPc + nF)
        = some (bs, Expr.mkAppN (.const (D.member c) (cv.levelParams.map .param)) args) ∧
      args.length = nPc + D.nIdx c

/-! ## 1. Splitting a telescope fit -/

theorem fitsS_evalTele_split {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} :
    ∀ (a b : Nat) {e : Expr} (ρ : Nat → V) (as : List V), (e.stripPis a).isSome = true →
      FitsS (evalTele M φ σ (a + b) ρ e) as →
      FitsS (evalTele M φ σ a ρ e) (as.take a) ∧
        FitsS (evalTele M φ σ b (pushList (as.take a) ρ) (piBody a e)) (as.drop a) := by
  intro a b e ρ as hs h
  apply (fitsS_evalTele_add a b hs (by simp [h.length_eq])).mp
  rwa [List.take_append_drop]

private theorem ctorLevel_agree {ps qs : List Name} {φ ψ : Name → Nat} {us : List Level}
    (hp : ps = qs) (hu : lv φ us = qs.map ψ) :
    ∀ q ∈ ps, Level.assign ps (us.map (Level.eval φ)) q = ψ q := by
  subst qs
  change us.map (Level.eval φ) = _ at hu
  rw [hu]
  exact assign_map_self ψ ps

/-! ## 2. A constructor spine read at its class -/

/-- **A fitting spine of a recorded constructor, read at its class** (the core of the fit
rows): at levels `usj` whose values are the assignment `ψ` on the datum's level parameters, the
spine's parameters fit the datum's (`LfpCtorPars`), its fields the clause's fields at the
carrier (`ctor_reads_carrier`), the application lies in the member at the parameters and the
result indices, and the stored conclusion's index arguments read as the result indices
(`LfpResIdx`). -/
theorem ctorSpine_class {env : Env} (m : EnvModel V env) {D : LfpDatum V}
    (hD : D ∈ m.lfpBlocks) {c j : Nat} (hc : c < D.k) (hj : j < D.nctors c)
    {cv : ConstantVal} {iT : Name}
    (hf : env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT))
    (hcc : CtorConcl env D)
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
  have ⟨_, _, _, ⟨_, hrdC⟩, _, hpb, hres⟩ := m.lfp_ok D hD
  obtain ⟨cv', iT', hf', -, hlps, -⟩ := hrdC c hc j hj
  have hcv := (ConstantInfo.ctorInfo.inj (Option.some.inj (hf'.symm.trans hf))).1
  subst cv'
  have ⟨cv2, nPc, nF, iT2, hf2, bs, args, hstrip, hlen⟩ := hcc c hc j hj
  have ⟨h1, h2, h3, h4⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj (hf2.symm.trans hf))
  subst cv2 nPc nF iT2
  have hdef : cv.type.allLevelParamsDefined cv.levelParams = true := by
    have := (m.wf.consts _ (ConLeche.Env.find?_mem hf)).2.1
    simpa [ConstantInfo.toConstantVal] using this
  have hs : (cv.type.stripPis (D.nP + D.nF c j)).isSome = true := by rw [hstrip]; rfl
  have hsP := (stripPis_add_isSome _ _ hs).1
  have hag := ctorLevel_agree hlps hlv
  have hfit0 := hfit
  simp only [teleS] at hfit
  rw [evalTele_instLevels_assign husj _ ρ₀ hdef, evalTele_congr_φ hag _ ρ₀ hdef, hyl] at hfit
  obtain ⟨h1, h2⟩ := fitsS_evalTele_split D.nP (D.nF c j) ρ₀ ys hsP hfit
  have hp : FitsS (D.params ψ) (ys.take D.nP) := hpb c hc j hj cv iT hf ψ _ h1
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
      rw [← piBody_add, ← stripPis_snd_eq_piBody _ hstrip]
    have hcvnd : cv.levelParams.Nodup := by rw [hlps]; exact hnd
    refine ⟨args.map fun x => x.instantiateLevelParams cv.levelParams usj, ?_, by
      rw [List.length_map, hlen], ?_⟩
    · rw [piBody_instLevels, hyl, piBody_add, hpb', ConLeche.instantiateLevelParams_mkAppN]
      simp only [Expr.instantiateLevelParams]
      rw [map_param_subst hcvnd husj]
    · have hr := hres c hc j hj cv iT hf ψ (ys.take D.nP) (ys.drop D.nP) hp hfs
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
theorem ctorSpine_forward {env : Env} (m : EnvModel V env) {D : LfpDatum V}
    (hD : D ∈ m.lfpBlocks) {c j : Nat} (hc : c < D.k) (hj : j < D.nctors c)
    {cv : ConstantVal} {iT : Name}
    (hf : env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT))
    (hcc : CtorConcl env D) {φ ψ : Name → Nat} {usj : List Level}
    (husj : usj.length = cv.levelParams.length) (hlv : lv φ usj = D.lps.map ψ) {ps fs : List V}
    (hp : FitsS (D.params ψ) ps)
    (hfs : FitsS (D.fields ψ c j ps (D.holes ψ ps (D.carrier ψ ps))) fs) :
    FitsS (teleS m.M φ (ps ++ fs).length (cv.type.instantiateLevelParams cv.levelParams usj))
      (ps ++ fs) ∧
    SpineOk (m.M (D.ctorName c j) (lv φ usj)) (ps ++ fs) ∧
    appList (m.M (D.ctorName c j) (lv φ usj)) (ps ++ fs) = D.inj ψ c j fs := by
  obtain ⟨hcl, -, -, ⟨-, hrdC⟩, -⟩ := m.lfp_ok D hD
  obtain ⟨cv', iT', hf', -, hlps, hpf, -⟩ := hrdC c hc j hj
  have hcv := (ConstantInfo.ctorInfo.inj (Option.some.inj (hf'.symm.trans hf))).1
  subst cv'
  have ⟨cv2, nPc, nF, iT2, hf2, bs, args, hstrip, hlen⟩ := hcc c hc j hj
  have ⟨h1, h2, h3, h4⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj (hf2.symm.trans hf))
  subst cv2 nPc nF iT2
  have hdef : cv.type.allLevelParamsDefined cv.levelParams = true := by
    have := (m.wf.consts _ (ConLeche.Env.find?_mem hf)).2.1
    simpa [ConstantInfo.toConstantVal] using this
  have hs : (cv.type.stripPis (D.nP + D.nF c j)).isSome = true := by rw [hstrip]; rfl
  have hsP := (stripPis_add_isSome _ _ hs).1
  have hag := ctorLevel_agree hlps hlv
  obtain ⟨hT, -⟩ := ctor_reads_carrier m hD hc hj hf hs hp σ₀
  have hpl : ps.length = D.nP := hp.length_eq
  have hfl : fs.length = D.nF c j := by
    have := hfs.length_eq; exact this
  have hfit : FitsS (teleS m.M φ (ps ++ fs).length
      (cv.type.instantiateLevelParams cv.levelParams usj)) (ps ++ fs) := by
    simp only [teleS]
    rw [evalTele_instLevels_assign husj _ ρ₀ hdef, evalTele_congr_φ hag _ ρ₀ hdef,
      List.length_append, hpl, hfl]
    exact (fitsS_evalTele_add _ _ hsP hpl).mpr ⟨hpf ψ ps hp hsP, hT.fitsS_iff.mpr hfs⟩
  have hct := m.const_at hf husj φ σ₀ ρ₀
  simp only [ConstantInfo.toConstantVal] at hct
  obtain ⟨hwd, hmem⟩ := hct
  rw [eval_const] at hmem
  have hsT : ((cv.type.instantiateLevelParams cv.levelParams usj).stripPis
      (ps ++ fs).length).isSome = true :=
    stripPis_instLevels _ _ _ (by rw [List.length_append, hpl, hfl]; exact hs)
  rw [eval_piTele _ ρ₀ hsT] at hmem
  refine ⟨hfit, spineOk_of_mem _ hmem (teleTy_of_WD _ hsT hwd.1) hfit, ?_⟩
  have ⟨hhf, hti⟩ := TgtCls.hfits_of_fields hcl hp (Nat.lt_of_lt_of_le hc hcl.kN) hj hfs
  have hct' := hcl.ctor _ (Nat.lt_of_lt_of_le hc hcl.kN) j _ _ _ _ hp hti hhf
  rw [show lv φ usj = D.lps.map ψ from hlv]
  exact hct'

section Fit2

variable {envC env : Env} (mC : EnvModel V envC) {M' : Name → List Nat → V} {K : Nat}
  {nT : Nat → Nat} {Gm : (Name → Nat) → GenFam V mC.M K nT}

/-- **The fired constructor's spine at its class's frame** (the parameters of `RuleParamsRead`
are the class's at the prefix). -/
@[expose] def GenParsRead (M' : Name → List Nat → V) (Gm : (Name → Nat) → GenFam V mC.M K nT)
    (φ : Name → Nat) (cv : ConstantVal) (rP : Nat) (rl : RecRule) (c : Nat) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length → ∀ (cnP : Nat) (xs ps : List V),
    cnP = ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nP → xs.length = rP →
    FitsS (teleS M' φ rP (cv.type.instantiateLevelParams cv.levelParams us)) xs →
    RuleParamsRead M' φ cv cnP us rl xs ps →
    (Gm (Level.assign cv.levelParams (lv φ us))).C.ps c xs = ps

/-- Two application spines over a constant head and one other head, of one length, have equal
arguments. -/
theorem mkAppN_const_args {H : Expr} {n : Name} {us : List Level} {as bs : List Expr}
    (h : Expr.mkAppN H as = Expr.mkAppN (.const n us) bs) (hl : as.length = bs.length) :
    as = bs := by
  have h1 := congrArg Expr.getAppArgs h
  rw [ConLeche.Expr.getAppArgs_mkAppN, ConLeche.Expr.getAppArgs_mkAppN] at h1
  have h0 : (Expr.const n us).getAppArgs = [] := rfl
  rw [h0, List.nil_append] at h1
  have hlen := congrArg List.length h1
  rw [List.length_append] at hlen
  have hH : H.getAppArgs = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hH, List.nil_append] at h1
  exact h1

theorem pinned_indices {M : Name → List Nat → V} {φ : Name → Nat} {TC : Expr}
    {ys xs res : List V} {cnP mI rP : Nat} {n : Name} {us : List Level} {args : List Expr}
    (hpin : IotaIndexPin M φ TC ys.length ys cnP mI rP xs)
    (hb : piBody ys.length TC = Expr.mkAppN (.const n us) args)
    (ha : args.length = cnP + (mI - rP)) (hx : xs.length - rP = mI - rP)
    (he : (args.drop cnP).map (eval M φ σ₀ (pushList ys ρ₀)) = res) :
    res = xs.drop rP := by
  rw [← he]
  refine List.ext_getElem (by simp; omega) fun i hi hj => ?_
  have hi' : i < mI - rP := by simpa [hx] using hj
  have ⟨H, cs, hH, hor, hc⟩ := hpin
  have heq := mkAppN_const_args (hH.symm.trans hb) (by rcases hor with h | h <;> omega)
  have hv := hc i hi'
  rw [heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hv
  rw [List.getElem_map, List.getElem_drop, List.getElem_drop]
  exact hv

end Fit2

section ExtraT

variable {envC env : Env} (mC : EnvModel V envC) {M' : Name → List Nat → V} {K : Nat}
  {nT : Nat → Nat} {Gm : (Name → Nat) → GenFam V mC.M K nT}

theorem genRecRuleExtra (hag : AgreeOn envC mC.M M') (ext : EnvExtS envC env)
    (hS : ∀ ψ, (Gm ψ).Split) {φ : Name → Nat} {n : Name}
    {cv : ConstantVal} {mI rP c : Nat} {isK : Bool} {rl : RecRule} (hc : c < K)
    (hsp : GenSpine M' Gm φ cv mI rP c) (hι : GenIotaLaw env M' φ n cv mI rP rl)
    (hK : isK = true → RecRule.nfields rl = 0 ∧ GenKWit env M' φ cv mI rP rl)
    (hid : GenCtorId env Gm rl c) (hnz : GenNZ env M' Gm φ cv mI rP rl c)
    (hlev : RecRuleLevels env rl) (hlvAt : GenLvAt env Gm φ cv rP rl c)
    (hD : ∀ ψ, (Gm ψ).C.D c ∈ mC.lfpBlocks) (hcc : ∀ ψ, CtorConcl envC ((Gm ψ).C.D c)) :
    RecRuleExtra env M' φ n cv mI rP isK rl := by
  intro us hus
  refine ⟨fun hk => ⟨(hK hk).1, genExtra_K hι (hK hk).2 us hus⟩, ?_⟩
  intro cvj cnP cnF iT hfj
  let ψ := Level.assign cv.levelParams (lv φ us)
  let C := (Gm ψ).C
  let D := C.D c
  have ⟨j, hj, hname, hnf, _, hm⟩ := hid ψ
  have ⟨hcl, _, _, ⟨_, hread⟩, _⟩ := mC.lfp_ok _ (hD ψ)
  have ⟨cv', iT', hf', _, hlps, _⟩ := hread _ hm j hj
  have hfind := ext.find _ _ hf'
  rw [← hname] at hfind
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj (hfj.symm.trans hfind))
  have ⟨_, _, _, _, hf₂, _, _, hs, _⟩ := hcc ψ _ hm j hj
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj (hf'.symm.trans hf₂))
  have hnf' := hnf _ _ _ _ hfj
  have ⟨_, hndj, hcmp⟩ := hlvAt us hus _ _ _ _ hfj
  have hnd : D.lps.Nodup := hlps ▸ hndj
  have hMc : M' (RecRule.ctor rl) = mC.M (D.ctorName (C.m c) j) := by
    rw [hname, ← hag _ (by rw [hf']; rfl)]
  have htele (vs : List Level) (k : Nat) :
      teleS M' φ k (cvj.type.instantiateLevelParams cvj.levelParams vs) =
      teleS mC.M φ k (cvj.type.instantiateLevelParams cvj.levelParams vs) :=
    (evalTele_congr_M hag k ρ₀ (by
      simpa [ConstantInfo.toConstantVal] using constsResolve_storedType mC.wf hf' vs)).symm
  have hinj {usj : List Level} (husj : usj.length = cvj.levelParams.length)
      {ys : List V} (hyl : ys.length = D.nP + RecRule.nfields rl)
      (hfit : FitsS (teleS M' φ ys.length (cvj.type.instantiateLevelParams cvj.levelParams usj)) ys)
      {a : Name → Nat} (ha : lv φ usj = D.lps.map a) :
      ctorApp M' φ rl usj ys = D.inj a (C.m c) j (ys.drop D.nP) := by
    rw [htele] at hfit
    have ⟨hp, hfs, _⟩ := ctorSpine_class mC (hD ψ) hm hj hf' (hcc ψ) hnd husj ha
      (by rw [hyl, hnf']) hfit
    have ⟨hf, ht⟩ := TgtCls.hfits_of_fields hcl hp ((Gm ψ).ok.lt_N hc) hj hfs
    have hi := hcl.ctor _ ((Gm ψ).ok.lt_N hc) j _ _ _ _ hp ht hf
    rw [List.take_append_drop] at hi
    rw [ctorApp, hMc, ha]
    exact hi
  refine ⟨by rw [hnf', hs]; rfl, fun _ => ⟨fun hz => genExtra_S hS hc hsp hnz hus hfj hz,
    ?_, fun usj husj hsub => ⟨?_, ?_⟩⟩⟩
  · intro hz usj husj _ xs ys hxl hyl hfit hfitj _ hne
    have hw := hnz us hus _ _ _ _ hfj hz xs _ hxl hfit
    have ⟨hl, _, ht, hx⟩ := genMajor_of_split hS hc hsp hus hfit
    have ha : lv φ usj = D.lps.map (Level.assign D.lps (lv φ usj)) :=
      (map_assign_self hnd (by rw [← hlps]; simp [lv, husj])).symm
    have hi := hinj husj hyl hfitj ha
    have hw' : D.w (Level.assign D.lps (lv φ usj)) ≠ 0 :=
      fun h => hne (hi.trans (hcl.mkZero _ h _ _ _))
    rw [hcl.injFrame _ _ hw' hw] at hi
    have hn := (Gm ψ).ok.lt_N hc
    have ⟨j', fs', hf, he⟩ := hcl.carrier_case hl.2 hn (TgtCls.idx_of_mem_Is ht) hx
    have hfl : (ys.drop D.nP).length = D.nF (C.m c) j := by
      rw [List.length_drop, hyl, hnf', Nat.add_sub_cancel_left]
    obtain ⟨rfl, rfl⟩ := hcl.mkInj _ hw _ hn j _ j' fs' hj hf.1 hfl hf.2.1.length_eq (hi.symm.trans he)
    have hlen : (cmpLevels rl D.nP cv cvj rP us).length = cvj.levelParams.length := by
      rw [cmpLevels, ConLeche.recFireComparands_fst_length]
      exact hlev _ _ _ _ hfj
    have ⟨hft, hsp', he'⟩ := ctorSpine_forward mC (hD ψ) hm hj hf' (hcc ψ) hlen hcmp hl.2 hf.2.1
    have hpl : (C.ps c (xs.take rP)).length = D.nP := hl.2.length_eq
    refine ⟨_, C.ps c (xs.take rP) ++ ys.drop D.nP, hlen, rfl, ?_, List.drop_left' hpl, ?_, ?_, ?_⟩
    · rw [List.length_append, hpl, hfl, hyl, hnf']
    · rw [htele]; exact hft
    · rw [hMc]; exact hsp'
    · rw [ctorApp, hMc, he']; exact hi.symm
  · intro xs a hxl hfit hpt ys hfitj hyl _
    have ⟨_, _, ht, hx⟩ := genMajor_of_split hS hc hsp hus hfit
    have hw : D.w (C.ψ c) = 0 := Decidable.byContradiction fun h =>
      genExtra_S_core (Gm ψ).ok hc ht hx h hpt
    exact (hinj husj hyl hfitj ((genLv_of hlev hlvAt).1 us hus _ _ _ _ hfj usj husj hsub)).trans
      (hcl.mkZero _ hw _ _ _)
  · intro xs ys hxl hyl hfit hfitj hspj hplain hnested hpin
    exact (hι us hus _ _ _ _ hfj usj xs ys hxl hyl husj hsub hspj hpin
      hfit hfitj ⟨hplain, hnested⟩).1

end ExtraT

/-- **The datum's parameters fit the constructor's parameter binders** at levels `usj` valued
as `ψ` on the datum's level parameters (`LfpCtorReads`'s parameter clause). -/
theorem ctorPars_forward {env : Env} (m : EnvModel V env) {D : LfpDatum V}
    (hD : D ∈ m.lfpBlocks) {c j : Nat} (hc : c < D.k) (hj : j < D.nctors c)
    {cv : ConstantVal} {iT : Name}
    (hf : env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT))
    (hsP : (cv.type.stripPis D.nP).isSome = true) {φ ψ : Name → Nat} {usj : List Level}
    (husj : usj.length = cv.levelParams.length) (hlv : lv φ usj = D.lps.map ψ) {ps : List V}
    (hp : FitsS (D.params ψ) ps) :
    FitsS (teleS m.M φ D.nP (cv.type.instantiateLevelParams cv.levelParams usj)) ps := by
  obtain ⟨-, -, -, ⟨-, hrdC⟩, -⟩ := m.lfp_ok D hD
  obtain ⟨cv', iT', hf', -, hlps, hpf, -⟩ := hrdC c hc j hj
  have hcv := (ConstantInfo.ctorInfo.inj (Option.some.inj (hf'.symm.trans hf))).1
  subst cv'
  have hdef : cv.type.allLevelParamsDefined cv.levelParams = true := by
    have := (m.wf.consts _ (ConLeche.Env.find?_mem hf)).2.1
    simpa [ConstantInfo.toConstantVal] using this
  have hag := ctorLevel_agree hlps hlv
  simp only [teleS]
  rw [evalTele_instLevels_assign husj _ ρ₀ hdef, evalTele_congr_φ hag _ ρ₀ hdef]
  exact hpf ψ ps hp hsP

section ExtraU

variable {envC env : Env} (mC : EnvModel V envC) {M' : Name → List Nat → V} {K : Nat}
  {nT : Nat → Nat} {Gm : (Name → Nat) → GenFam V mC.M K nT}

/-- **(U)'s parameter comparisons at the class**: where the constructor application is the
point, the fired spine's parameters and the class's at the prefix agree wherever neither is
the point (the plain rule's comparison with the prefix, the nested rule's with the pins, which
are the class's parameters at the prefix). -/
@[expose] def GenParsCond (M' : Name → List Nat → V) (Gm : (Name → Nat) → GenFam V mC.M K nT)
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

theorem exact_indices {M : Name → List Nat → V} {φ : Name → Nat} {TC : Expr}
    {ys xs res : List V} {cnP mI rP n : Nat} {nm : Name} {us : List Level} {args : List Expr}
    {T : TeleS V n} (hT : TeleTy T) (hr : FitsS T res) (his : FitsS T (xs.drop rP))
    (hxl : xs.length = mI) (hpin : IotaIndexPinC M φ TC ys.length ys cnP mI rP xs)
    (hb : piBody ys.length TC = Expr.mkAppN (.const nm us) args)
    (ha : args.length = cnP + n)
    (he : (args.drop cnP).map (eval M φ σ₀ (pushList ys ρ₀)) = res) :
    res = xs.drop rP ∧ IotaIndexPin M φ TC ys.length ys cnP mI rP xs := by
  have hn := his.length_eq
  rw [List.length_drop, hxl] at hn
  have ⟨H, cs, hH, hor, hc⟩ := hpin
  have harg : ∀ i, i < n →
      eval M φ σ₀ (pushList ys ρ₀) (cs.getD (cnP + i) default) = res.getD i pt := by
    intro i hi
    have e := mkAppN_const_args (hH.symm.trans hb) (by rcases hor with h | h <;> omega)
    rw [e, ← he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
      Option.getD_some, List.getElem_map, List.getElem_drop]
  have hx : ∀ i, i < n → xs.getD (rP + i) empty = (xs.drop rP).getD i pt := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_drop]
  have eq := FitsS.eq_of_cond_getD hT hr his fun i hi => by
    rw [← harg i hi, ← hx i hi]
    exact hc i (by omega)
  refine ⟨eq, H, cs, hH, hor, fun i hi => ?_⟩
  rw [harg i (by omega), hx i (by omega), eq]

theorem ctorSpine_fired (hag : AgreeOn envC mC.M M') (ext : EnvExtS envC env)
    {C : TgtCls V} (hok : C.Ok mC.M K) {c j : Nat} (hc : c < K)
    (hD : C.D c ∈ mC.lfpBlocks) (ho : LfpOwn envC (C.D c)) (hj : j < C.nCt c)
    {φ : Name → Nat} {rl : RecRule} {mI rP cnP cnF : Nat} {cv : ConstantVal} {iT : Name}
    (hname : RecRule.ctor rl = (C.D c).ctorName (C.m c) j)
    (hnf : RecRule.nfields rl = (C.D c).nF (C.m c) j)
    (hf : env.find? (RecRule.ctor rl) = some (.ctorInfo cv cnP cnF iT))
    {usj : List Level} (husj : usj.length = cv.levelParams.length)
    (hlv : lv φ usj = (C.D c).lps.map (C.ψ c))
    {xs ys : List V} (hxl : xs.length = mI) (hyl : ys.length = cnP + RecRule.nfields rl)
    (hl : C.Live (xs.take rP) c) (his : FitsS (C.ids (xs.take rP) c) (xs.drop rP))
    (hx : ctorApp M' φ rl usj ys ∈ˢ app (C.Cr (xs.take rP) c) (C.tupOf c (xs.drop rP)))
    (hfit : FitsS (teleS M' φ ys.length (cv.type.instantiateLevelParams cv.levelParams usj)) ys)
    (hpc : cnP = (C.D c).nP → ctorApp M' φ rl usj ys = pt →
      ∀ i, i < cnP → (ys.take cnP).getD i pt ≠ pt → (C.ps c (xs.take rP)).getD i pt ≠ pt →
        (ys.take cnP).getD i pt = (C.ps c (xs.take rP)).getD i pt)
    (hpin : ctorApp M' φ rl usj ys = pt →
      IotaIndexPinC M' φ (cv.type.instantiateLevelParams cv.levelParams usj) ys.length ys cnP mI rP xs) :
    ctorApp M' φ rl usj ys = C.injX c j (ys.drop cnP) ∧
    C.fit (xs.take rP) c (C.tupOf c (xs.drop rP)) j (ys.drop cnP) ∧
    (ctorApp M' φ rl usj ys = pt →
      IotaIndexPin M' φ (cv.type.instantiateLevelParams cv.levelParams usj) ys.length ys cnP mI rP xs) := by
  have hm := hok.mem c hc
  have hn := hok.lt_N hc
  have ⟨hcl, _, _, ⟨_, hread⟩, _⟩ := mC.lfp_ok _ hD
  have ⟨cv', iT', hf', _⟩ := hread _ hm j hj
  rw [hname] at hf
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj
    (Option.some.inj (hf.symm.trans (ext.find _ _ hf')))
  rw [hnf] at hyl
  have hTV : (cv.type.instantiateLevelParams cv.levelParams usj).constsResolve envC = true := by
    simpa [ConstantInfo.toConstantVal] using constsResolve_storedType mC.wf hf' usj
  simp only [teleS] at hfit
  rw [← evalTele_congr_M hag _ ρ₀ hTV] at hfit
  have ⟨hp, hfs, _, args, hb, ha, he⟩ := ctorSpine_class mC hD hm hj hf' ho.ctorConcl
    (lfpOwn_lps_nodup hD ho hm) husj hlv hyl hfit
  have ⟨hhf, ht⟩ := TgtCls.hfits_of_fields hcl hp hn hj hfs
  have hci : ctorApp M' φ rl usj ys = C.injX c j (ys.drop (C.D c).nP) := by
    have h := hcl.ctor _ hn j _ _ _ _ hp ht hhf
    rw [List.take_append_drop] at h
    rw [ctorApp, hname, ← hag _ (by rw [hf']; rfl), hlv]
    exact h
  refine ⟨hci, ?_⟩
  by_cases hpt : ctorApp M' φ rl usj ys = pt
  · have ⟨_, _, _, _, hctor, bs, _, hstrip, _⟩ := ho.ctorConcl _ hm j hj
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj (hf'.symm.trans hctor))
    have hs := (stripPis_add_isSome _ _ (by rw [hstrip]; rfl)).1
    have hs' := stripPis_instLevels cv.levelParams usj _ hs
    have hct := mC.const_at hf' husj φ σ₀ ρ₀
    simp only [ConstantInfo.toConstantVal] at hct
    have ht := teleTy_of_WD _ (σ := σ₀) (ρ := ρ₀) hs' hct.1.1
    have hpe := FitsS.eq_of_cond_getD ht (ctorPars_forward mC hD hm hj hf' hs husj hlv hp)
      (ctorPars_forward mC hD hm hj hf' hs husj hlv hl.2) (hpc rfl hpt)
    rw [hpe] at hfs he
    have hpins := iotaIndexPinS_iff (φ := φ) hag hTV ys.length ys (C.D c).nP mI rP xs
    have ⟨hei, hpin'⟩ := exact_indices (hcl.idxOk _ _ hl.2 _ hn).teleTy
      (hcl.resIdxFit _ _ hl.2 _ hn j hj _ hfs) his hxl (hpins.2.mpr (hpin hpt)) hb ha he
    have h := (TgtCls.fit_of_fields hok hc hl hj hfs).1
    rw [hei] at h
    exact ⟨h, fun _ => hpins.1.mp hpin'⟩
  · have hw : (C.D c).w (C.ψ c) ≠ 0 := fun hw => hpt (hci.trans (hcl.mkZero _ hw _ _ _))
    rw [hci] at hx
    have ⟨j', fs', hf', heq⟩ := hcl.carrier_case hl.2 hn
      (TgtCls.idx_of_mem_Is (TgtCls.tupOf_mem_Is hl his)) hx
    obtain ⟨rfl, rfl⟩ := hcl.mkInj _ hw _ hn j _ j' fs' hj hf'.1 hfs.length_eq
      hf'.2.1.length_eq heq
    exact ⟨hf', fun h => (hpt h).elim⟩

end ExtraU

end ConLeche.Model
