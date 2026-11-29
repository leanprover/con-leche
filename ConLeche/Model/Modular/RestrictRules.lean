module

public import ConLeche.Model.Modular.RestrictBase
import ConLeche.Model.RecRulesConsS

public section

/-!
# A context's recursor rules and projection entries, read from their sources

The fourth part of `ctxModel` (`Model/Modular/Restrict.lean`): `RecRulesS` and `TowerOkS` at the
context.  A recursor and a structure are inductive kinds, so the context stores its source's
copy; what a rule's law reads (the recursor's type, the rule's right-hand side and nested pins,
the constructor, its type and its family) and what an entry's law reads (the structure, its
constructor and their types, the entry's body) is read alike from the source (`CtxRead.scope`,
`CtxRead.deep`), so each law is the source's, transported: the restriction twins
(`recRuleLawS_ag`, `towerEntryLawS_ag`, `towerTableLawS_ag`) of the extension transports of
`Model/RecRulesConsS.lean`, over the part `R` read alike in place of the prefix.
-/

namespace ConLeche.Model.Modular

open ConLeche ConLeche.Modular ConLeche.Model ConLeche.Verify ConLeche.Sem SetTheory
open ConLeche.SetModel
open ConLeche.SetTheory.Tower (TeleS FitsS)

universe w

/-! ## One rule's law across a restriction -/

section Law

variable {V : Type w} [SetTheory V] {env env' R : Env} {M M' : Name → List Nat → V}
  {φ : Name → Nat} {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rl : RecRule}

/-- **What one rule's law reads, alike on both sides** (the old `RuleAg`, on values): the two models
agree on `R`, where the recursor's type, the rule's right-hand side and pins and the constructor's
type resolve; the recursor's and the constructor's values agree; the constructor is stored alike;
and its family's `FamNZS` reads back. -/
structure RuleAgS (env env' R : Env) (M M' : Name → List Nat → V) (φ : Name → Nat) (n : Name)
    (cv : ConstantVal) (rl : RecRule) : Prop where
  agree : AgreeOn R M M'
  recM : M n = M' n
  ctorM : M (RecRule.ctor rl) = M' (RecRule.ctor rl)
  ty : cv.type.constsResolve R = true
  rhs : (RecRule.rhs rl).constsResolve R = true
  pins : ∀ lvls pins, RecRule.fire rl = .nested lvls pins → ∀ p ∈ pins, p.constsResolve R = true
  ctor : ∀ {cvj cnP cnF iT}, env'.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
    env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT)
  ctorTy : ∀ {cvj cnP cnF iT}, env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
    cvj.type.constsResolve R = true
  fam : ∀ {cvj cnP cnF iT}, env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
    ∀ {us}, FamNZS env' M' φ cvj us → FamNZS env M φ cvj us

/-- **One rule's fired ι contract across a restriction** (`recRuleLawS_ext`'s twin). -/
theorem recRuleLawS_ag (r : RuleAgS env env' R M M' φ n cv rl)
    (h : RecRuleLawS env M φ n cv mI rP isK rl) : RecRuleLawS env' M' φ n cv mI rP isK rl := by
  obtain ⟨hrP, hL, hX, hLv, hF⟩ := h
  have hM := r.agree
  have hMn := r.recM
  have hMc := r.ctorM
  have hTV : ∀ us, (cv.type.instantiateLevelParams cv.levelParams us).constsResolve R = true :=
    fun us => by rw [ConLeche.Expr.constsResolve_instantiateLevelParams]; exact r.ty
  have hrhs : ∀ us,
      ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us).constsResolve R = true :=
    fun us => by rw [ConLeche.Expr.constsResolve_instantiateLevelParams]; exact r.rhs
  have hpin : ∀ lvls pins, RecRule.fire rl = .nested lvls pins → ∀ i us,
      ((pins.getD i default).instantiateLevelParams cv.levelParams us).constsResolve R
        = true := by
    intro lvls pins hn i us
    rw [ConLeche.Expr.constsResolve_instantiateLevelParams]
    exact constsResolve_getD (r.pins lvls pins hn) i
  have htv : ∀ us k, teleS M φ k (cv.type.instantiateLevelParams cv.levelParams us) =
      teleS M' φ k (cv.type.instantiateLevelParams cv.levelParams us) :=
    fun us k => evalTele_congr_M hM _ _ (hTV us)
  have hev : ∀ us, evalS M φ ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us) =
      evalS M' φ ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us) :=
    fun us => eval_congr_M hM _ (hrhs us)
  have hpv : ∀ lvls pins, RecRule.fire rl = .nested lvls pins → ∀ us i zs,
      pinVal M φ cv us pins i zs = pinVal M' φ cv us pins i zs :=
    fun lvls pins hn us i zs => eval_congr_M hM _ (hpin lvls pins hn i us)
  have hTVj : ∀ {cvj cnP cnF iT}, env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
      ∀ usj, (cvj.type.instantiateLevelParams cvj.levelParams usj).constsResolve R = true :=
    fun hf usj => by rw [ConLeche.Expr.constsResolve_instantiateLevelParams]; exact r.ctorTy hf
  have hctor : ∀ {cvj cnP cnF iT}, env'.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
      env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) ∧
      ∀ usj k, teleS M φ k (cvj.type.instantiateLevelParams cvj.levelParams usj) =
        teleS M' φ k (cvj.type.instantiateLevelParams cvj.levelParams usj) :=
    fun hf' => ⟨r.ctor hf', fun usj k => evalTele_congr_M hM _ _ (hTVj (r.ctor hf') usj)⟩
  refine ⟨hrP, fun us hus => ?_, fun us hus => ?_, ?_, fun us hus => ?_⟩
  · -- the law
    obtain ⟨hwr, hpins, hlaw⟩ := hL us hus
    refine ⟨(WD_congr_M hM _ (hrhs us)).mp hwr, fun lvls pins hn i hi zs hzl hf => ?_,
      fun cvj cnP cnF iT hfc' usj xs ys hxl hyl hul hψ hsp hidx hf hfj hpa => ?_⟩
    · rw [← htv] at hf
      exact (WD_congr_M hM _ (hpin lvls pins hn i us)).mp (hpins lvls pins hn i hi zs hzl hf)
    · obtain ⟨hfc, htvj⟩ := hctor hfc'
      simp only [ctorApp] at hidx hf ⊢
      rw [← hMc] at hsp hidx hf ⊢
      rw [← htv] at hf
      rw [← htvj] at hfj
      rw [← hMn, ← hev]
      exact hlaw cvj cnP cnF iT hfc usj xs ys hxl hyl hul hψ hsp
        (fun h0 => ((iotaIndexPinS_iff hM (hTVj hfc usj) _ _ _ _ _ _).1).mpr (hidx h0)) hf hfj
        (by
          unfold ParamsAgreeS at hpa ⊢
          simp only [ctorApp] at hpa ⊢
          rw [← hMc] at hpa
          exact ⟨hpa.1, fun lvls pins hn h0 i hi hy hx => by
            rw [hpv lvls pins hn] at hx ⊢; exact hpa.2 lvls pins hn h0 i hi hy hx⟩)
  · -- the ι case split's facts
    obtain ⟨hK, hrest⟩ := hX us hus
    refine ⟨fun hk => ?_, fun cvj cnP cnF iT hfc' => ?_⟩
    · obtain ⟨h0, hk'⟩ := hK hk
      refine ⟨h0, fun xs a hl hf => ?_⟩
      rw [← htv] at hf
      rw [← hMn, ← hev]
      exact hk' xs a hl hf
    obtain ⟨hfc, htvj⟩ := hctor hfc'
    obtain ⟨hstrip, hNK⟩ := hrest cvj cnP cnF iT hfc
    refine ⟨hstrip, fun hk => ?_⟩
    obtain ⟨hS, hT, hPU⟩ := hNK hk
    refine ⟨fun hfam xs a hl hf => hS (r.fam hfc hfam) xs a hl
        (by rw [htv]; exact hf),
      fun hfam usj hu xs ys hxl hyl hf hfj hsp hne => ?_, fun usj hu hψ => ?_⟩
    · simp only [ctorApp] at hf hne ⊢
      rw [← hMc] at hsp hne hf ⊢
      rw [← htv] at hf
      rw [← htvj] at hfj
      obtain ⟨usj', ys', h1, h2, h3, h4, h5, h6, h7⟩ :=
        hT (r.fam hfc hfam) usj hu xs ys hxl hyl hf hfj hsp hne
      exact ⟨usj', ys', h1, h2, h3, h4, by rw [← htvj]; exact h5, h6, h7⟩
    · obtain ⟨hP, hU⟩ := hPU usj hu hψ
      refine ⟨fun xs a hl hf ha ys hfj hyl hsp => ?_,
        fun xs ys hxl hyl hf hfj hsp hplain hnest hidxC hpt => ?_⟩
      · simp only [ctorApp]
        rw [← hMc] at hsp ⊢
        rw [← htv] at hf
        rw [← htvj] at hfj
        exact hP xs a hl hf ha ys hfj hyl hsp
      · simp only [ctorApp] at hf hplain hnest hidxC hpt
        rw [← hMc] at hsp hf hplain hnest hidxC hpt
        rw [← htv] at hf
        rw [← htvj] at hfj
        have hidx' := hU xs ys hxl hyl hf hfj hsp hplain
          (fun lvls pins hn h0 i hi h1 h2 => by
            rw [hpv lvls pins hn] at h2 ⊢
            exact hnest lvls pins hn h0 i hi h1 h2)
          (fun h0 => ((iotaIndexPinS_iff hM (hTVj hfc usj) _ _ _ _ _ _).2).mpr (hidxC h0)) hpt
        exact ((iotaIndexPinS_iff hM (hTVj hfc usj) _ _ _ _ _ _).1).mp hidx'
  · -- the constructor's level count (model-free)
    intro cvj cnP cnF iT hfc'
    exact hLv cvj cnP cnF iT (hctor hfc').1
  · -- the forward typing
    dsimp only
    intro cvj cnP cnF iT hfc' usj hu hψ xs ps hxl hfx hps
    obtain ⟨hfc, htvj⟩ := hctor hfc'
    have hpsr : RuleParamsReadS M φ cv cnP us rl xs ps := by
      refine ⟨hps.1, fun i hi => ?_⟩
      have := hps.2 i hi
      revert this
      cases hfire : RecRule.fire rl with
      | nested lvls pins => simp only []; rw [hpv lvls pins hfire]; exact id
      | _ => exact id
    rw [← htv] at hfx
    obtain ⟨hF1, hF2⟩ := hF us hus cvj cnP cnF iT hfc usj hu hψ xs ps hxl hfx hpsr
    have hbr := hTVj hfc usj
    refine ⟨fun fs hfl hsk => ?_, fun fs is hfl hil hfit hidx => ?_⟩
    · unfold TeleSkipFitS at hsk
      rw [← evalTele_congr_M hM _ _ (constsResolve_piBody _ hbr)] at hsk
      rw [← htvj]
      exact hF1 fs hfl hsk
    · rw [← htvj] at hfit
      obtain ⟨h1, h2⟩ := hF2 fs is hfl hil hfit
        (((iotaIndexPinS_iff hM hbr _ _ _ _ _ _).1).mpr hidx)
      simp only [ctorApp] at h1 h2 ⊢
      rw [← hMc, ← htv]
      refine ⟨h1, fun pre idx rest body u h₁ h₂ h₃ => ?_⟩
      have := h2 pre idx rest body u h₁ h₂ h₃
      unfold bodyS at this ⊢
      rwa [eval_congr_M hM _ (constsResolve_piBody _ (hTV us))] at this


end Law

/-! ## A constructor's family -/

/-- A constructor's family reads the lookup at the name its type concludes in, where the two
copies there are alike. -/
theorem ctorTypeFamilyS_alike {f g : Name → Option ConstantInfo} {cvj : ConstantVal}
    (h : ∀ T us, cvj.type.piResult.getAppFn = .const T us → LookAlike (f T) (g T)) :
    ctorTypeFamilyS f cvj = ctorTypeFamilyS g cvj := by
  unfold ctorTypeFamilyS ctorFamily
  split
  · next T us hh =>
    obtain ⟨a, b, e1, e2, hab⟩ := h T us hh
    rw [e1, e2]
    rcases hab with rfl | ⟨-, h1, h2⟩
    · rfl
    · cases a <;> cases b <;> simp_all [ConstantInfo.isStmtKind]
  · rfl

theorem ctorTypeFamilyS_find {f : Name → Option ConstantInfo} {cvj cvT : ConstantVal}
    {caps : IndCaps} (h : ctorTypeFamilyS f cvj = some (cvT, caps)) :
    ∃ T us, cvj.type.piResult.getAppFn = .const T us ∧ f T = some (.indInfo cvT caps) := by
  unfold ctorTypeFamilyS ctorFamily at h
  split at h
  · next T us hh =>
    split at h
    · next hf =>
      cases Option.some.inj h
      exact ⟨T, us, hh, hf⟩
    · exact nomatch h
  · exact nomatch h

namespace CtxSrc

variable {V : Type w} [SetTheory V] {C : Env} {E R : Name → Env}
  {MC : Name → List Nat → V} (S : CtxSrc V C E R MC)
include S

/-! ## The recursor rules -/

/-- **A rule's law reads alike.** -/
theorem ruleAg {φ : Name → Nat} {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} (hf : C.find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    RuleAgS (E n) C (R n) (S.m n).M MC φ n cv rl := by
  have hn := isSome_of hf
  obtain ⟨hrhsR, hcR, hpinsR⟩ := (S.scopeR hf).2.2.1 cv mI rP isK rules rfl rl hrl
  refine ⟨S.agree hn, (S.leafSelf hf).symm, (S.leaf n hn _ hcR).symm, resR (S.scopeR hf).1,
    resR hrhsR, fun lvls pins hp p hpp => resR (hpinsR lvls pins hp p hpp),
    fun hfc => S.findE hn hcR hfc rfl,
    fun hfc => S.deepType hn hcR (S.findC hn hcR hfc rfl) rfl, fun {cvj} _ _ _ hfc us h => ?_⟩
  have hfcC := S.findC hn hcR hfc rfl
  have hty := S.deepType hn hcR hfcC rfl
  have hfam : ctorTypeFamilyS C.find? cvj = ctorTypeFamilyS (E n).find? cvj :=
    ctorTypeFamilyS_alike fun T us hh =>
      S.look hn (Expr.find?_isSome_of_piResult_getAppFn_const hty hh)
  obtain ⟨cvT, caps, hfC, hlen, hor⟩ := h
  obtain ⟨T, us', hh, hfT⟩ := ctorTypeFamilyS_find hfC
  have hTR := Expr.find?_isSome_of_piResult_getAppFn_const hty hh
  have hTr : (cvT.type.instantiateLevelParams cvT.levelParams us).constsResolve (R n) = true :=
    resInst (S.deepType hn hTR hfT rfl) cvT.levelParams us
  refine ⟨cvT, caps, hfam ▸ hfC, hlen, hor.imp_right fun ⟨h1, w, hw, htow⟩ => ⟨h1, w, hw, ?_⟩⟩
  unfold evalS at htow ⊢
  rw [← S.eval_eq hn hTr]; exact htow

theorem rec_rules : RecRulesS C MC := by
  intro φ n cv mI rP isK rules hf rl hrl
  exact recRuleLawS_ag (S.ruleAg hf hrl)
    ((S.m n).laws.rec_rules φ n cv mI rP isK rules (S.src_ind hf rfl) rl hrl)

/-! ## The projection tables and entries -/

theorem tower_ok (φ : Name → Nat) : TowerOkS C MC φ := by
  refine ⟨fun T tbl ht => ?_, fun T i entry hfP => ?_⟩
  · obtain ⟨-, -, hT⟩ := Env.findTable?_mem ht
    have hR := S.read.self T hT
    have htE : (E T).findTable? T = some tbl := by rw [← S.table_eq hT hR]; exact ht
    obtain ⟨⟨cvT, capsT, hfT, hlT⟩, heta⟩ := ((S.m T).laws.tower_ok φ).table T tbl htE
    have hfTC := S.findC hT hR hfT rfl
    obtain ⟨-, -, -, hind, -⟩ := S.scopeR hfTC
    obtain ⟨hcR, -⟩ := (hind cvT capsT rfl).2 tbl ht
    have hMT : MC T = (S.m T).M T := S.leaf T hT T hR
    have hMC : MC tbl.ctor = (S.m T).M tbl.ctor := S.leaf T hT _ hcR
    refine ⟨⟨cvT, capsT, hfTC, hlT⟩, fun cv' caps' hf' us hus => ?_⟩
    obtain ⟨hl1, hl2⟩ := heta cv' caps' (S.findE hT hR hf' rfl) us hus
    refine ⟨fun ts x hlen hfam hmem => ?_, fun he cvC' nPc nFc iT hfC' ts x hlen hfam hxm hne => ?_⟩
    · rw [hMT] at hfam hmem
      rw [hMC]
      exact hl1 ts x hlen hfam hmem
    · rw [hMT] at hfam hxm
      have hCr : (cvC'.type.instantiateLevelParams cvC'.levelParams us).constsResolve (R T) = true :=
        resInst (S.deepType hT hcR hfC' rfl) cvC'.levelParams us
      unfold teleS
      rw [← evalTele_congr_M (S.agree hT) _ _ hCr]
      exact hl2 he cvC' nPc nFc iT (S.findE hT hcR hfC' rfl) ts x hlen hfam hxm hne
  · obtain ⟨tbl, ht, hi, rfl⟩ := Env.findProj?_some hfP
    obtain ⟨-, hsn, hT⟩ := Env.findTable?_mem ht
    have hR := S.read.self T hT
    have hfPE : (E T).findProj? T i = some (tbl.entry i) := by
      rw [← S.findProj_eq hT hR]; exact hfP
    obtain ⟨h1, h2, h3, ⟨cvT, capsT, hfT, hlT⟩, cvC, iTC, hfC, hlC, hlaw⟩ :=
      ((S.m T).laws.tower_ok φ).entry T i _ hfPE
    have hfTC := S.findC hT hR hfT rfl
    obtain ⟨-, -, -, hind, -⟩ := S.scopeR hfTC
    obtain ⟨hcR, hbR⟩ := (hind cvT capsT rfl).2 tbl ht
    have hctor : (tbl.entry i).ctor = tbl.ctor := rfl
    rw [hctor] at hfC
    have hfCC := S.findC hT hcR hfC rfl
    have hsnT : (tbl.entry i).structName = T := hsn
    have hMT : MC T = (S.m T).M T := S.leaf T hT T hR
    have hMC : MC tbl.ctor = (S.m T).M tbl.ctor := S.leaf T hT _ hcR
    have hsz := ((S.m T).wf.table (by rw [← S.table_eq hT hR]; exact ht)).2.1
    have hbmem : tbl.bodies.getD i default ∈ tbl.bodies.toList := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hsz]; exact hi)]
      exact Array.mem_toList_iff.mpr (Array.getElem_mem _)
    refine ⟨h1, h2, h3, ⟨cvT, capsT, hfTC, hlT⟩, cvC, iTC, by rw [hctor]; exact hfCC, hlC,
      fun us hus => ?_⟩
    obtain ⟨hA, hB⟩ := hlaw us hus
    have hbr : ((tbl.entry i).body.instantiateLevelParams (tbl.entry i).levelParams
        us).constsResolve (R T) = true := resInst (resR (hbR _ hbmem)) _ us
    have hCr : (cvC.type.instantiateLevelParams cvC.levelParams us).constsResolve (R T) = true :=
      resInst (S.deepType hT hcR hfCC rfl) cvC.levelParams us
    have hguard : TowerGuardAtS C MC φ (tbl.entry i) us cvC →
        TowerGuardAtS (E T) (S.m T).M φ (tbl.entry i) us cvC := by
      have hrows : ∀ u, RowsAtS MC φ (tbl.entry i) us cvC u →
          RowsAtS (S.m T).M φ (tbl.entry i) us cvC u :=
        fun u hr hs => towerRowsAtS_back (S.agree hT) hCr (hr hs)
      rintro (⟨cvT', caps, s, hf, hres, hz⟩ | hr | ⟨cvT', caps, u, hf, htow, hor⟩)
      · rw [hsnT] at hf
        exact .inl ⟨cvT', caps, s, by rw [hsnT]; exact S.findE hT hR hf rfl, hres, hz⟩
      · exact .inr (.inl (hrows 0 hr))
      · rw [hsnT] at hf
        have hTr : (cvT'.type.instantiateLevelParams cvT'.levelParams us).constsResolve (R T)
            = true := resInst (S.deepType hT hR hf rfl) cvT'.levelParams us
        refine .inr (.inr ⟨cvT', caps, u, by rw [hsnT]; exact S.findE hT hR hf rfl, ?_, hor.imp_right (hrows u)⟩)
        unfold evalS at htow ⊢
        rw [← S.eval_eq hT hTr]
        exact htow
    refine ⟨fun vs x hl hsp hne hxm hg => ?_, fun ys hl hsp hfit hne => ?_⟩
    · rw [hMT] at hsp hne hxm
      obtain ⟨hf, hw, hm⟩ := hA vs x hl hsp hne hxm (hg.imp_left hguard)
      exact ⟨hf, ⟨(S.WD_eq hT hbr _ _ _).mpr hw.1, by rw [S.eval_eq hT hbr]; exact hw.2⟩,
        by rw [S.eval_eq hT hbr]; exact hm⟩
    · rw [hctor, hMC] at hsp hne ⊢
      unfold teleS at hfit
      rw [← evalTele_congr_M (S.agree hT) _ _ hCr] at hfit
      exact hB ys hl hsp hfit hne

end CtxSrc

end ConLeche.Model.Modular
