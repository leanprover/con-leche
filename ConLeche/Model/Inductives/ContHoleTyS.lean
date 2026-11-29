module

public import ConLeche.Model.Inductives.ContKeyS
import ConLeche.Model.RulesS.Sound
import ConLeche.Model.RulesS.IotaSound
import ConLeche.Verify.Rules.Bridge
public import ConLeche.Verify.Inductives.NestContInv
import ConLeche.Verify.Inductives.RecCheckRun
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.InstLevels
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Cached.Erase

public section

/-!
# A frame hole's whole application inhabits its hole type (task NOTERM, Gen bulk W13)

The semantic step of the frame stack's true valuation (`StackPlacedS`, `NodeTrueValS.lean`): a
frame hole stands for its container applied to the key (`nestHoleImg`), and its hole type is
the container's family telescope instantiated at the key (`nestInstType`).  At a model of the
walk's environment, wherever the key's parameters are placed:

* **the container inhabits its family telescope** (`familyTelescope_constMem`): its stored
  type (`EnvModelS.const_at`) or its reduct, which reads alike (`whnfTelescope_sem`);
* **the key fits the telescope's parameter binders** (`familyKeyCheck` is a full-grade
  certificate run, `certsF_sound`; its substitution-peeling fit is the value fit,
  `fitsS_of_peelFit`) — NO fit to a recorded block's parameters is needed, unlike `keyInstS`;
* **so the application lies in the hole type** (`frameHole_mem`): the telescope's body at the
  key's values (`eval_instPisAt`), a telescope over a sort, hence a type.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantVal ConstantInfo IndCaps CheckM NestCtx NestKey
  pureOps closeTelescope instPisWith ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- A telescope ending in a sort has its binder count of binders over the sort. -/
theorem SortTele.of_piBinders {s : Level} : ∀ (e : Expr), e.piBinders.2 = .sort s →
    SortTele e.piBinders.1.length e
  | .sort _, _ => trivial
  | .forallE _ b, h => by
    simp only [Expr.piBinders, List.length_cons] at h ⊢
    exact SortTele.of_piBinders b h
  | .bvar _, h | .fvar _ _, h | .const _ _, h | .app _ _, h | .lam _ _, h | .letE _ _ _, h
  | .lit _, h | .proj _ _ _, h => by simp [Expr.piBinders] at h

/-- **A container inhabits its family telescope** (its stored type or its reduct) at the use
levels `us`, at every valuation. -/
theorem familyTelescope_constMem {env : Env} (m : EnvModelS V env) (hoff : OffBase env m.M)
    {C : Name} {cv : ConstantVal} {caps : IndCaps} (hf : env.find? C = some (.indInfo cv caps))
    {tyC : Expr} (hfam : ConLeche.familyTelescope (pureOps .verified) env cv caps = .ok tyC)
    {us : List Level} (hus : us.length = cv.levelParams.length) (φ : Name → Nat) (σ : Nat → V)
    (ρ : Nat → V) :
    WellDenotedTy m.M φ σ ρ (tyC.instantiateLevelParams cv.levelParams us) ∧
      eval m.M φ σ ρ (.const C us) ∈ˢ
        eval m.M φ σ ρ (tyC.instantiateLevelParams cv.levelParams us) := by
  have hca := m.const_at hf hus φ σ ρ
  rcases ConLeche.familyTelescope_cases hfam with ⟨-, rfl⟩ | ⟨-, cvR, hr, rfl⟩
  · exact hca
  · have hwfc := m.wf.consts _ (ConLeche.Env.find?_mem hf)
    have h1 : cv.type.hasFvar = false := hwfc.1
    have h4 : cv.type.looseBVarsBounded 0 = true := hwfc.2.2.2.1
    have hWD : ∀ σ ρ, WellDenotedTy m.M φ σ ρ (cv.type.instantiateLevelParams cv.levelParams us) :=
      fun σ ρ => (m.const_at hf hus φ σ ρ).1
    unfold ConLeche.reducedFormer at hr
    simp only [bind, Except.bind] at hr
    split at hr
    · simp at hr
    rename_i q hq
    obtain ⟨bs, s⟩ := q
    simp only [pure, Except.pure, Except.ok.injEq] at hr
    subst hr
    let φ' := Level.substFn φ cv.levelParams us
    have hfr0 : Frame 0 cv.type := ⟨ConLeche.Expr.WScoped.of_not_hasFvar h1, h4, fun l hl => by
      rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar h1] at hl; exact absurd hl List.not_mem_nil⟩
    have hP : FrameDomS m.M φ' (fun _ => True) cv.type := fun σ _ => by
      refine ⟨fun l hl => by
        rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar h1] at hl; exact absurd hl List.not_mem_nil, ?_⟩
      obtain ⟨hw1, hw2⟩ := hWD σ ρ₀
      rw [WD_instLevels] at hw1
      rw [eval_instLevels] at hw2
      exact ⟨hw1, hw2⟩
    obtain ⟨hfC, hC⟩ := whnfTelescope_sem (redSoundS_of m hoff φ') _ 0 cv.type bs s hq hfr0 hP
    obtain ⟨hc1, hc2⟩ := hC σ trivial
    have heq : eval m.M φ σ ρ ((closeTelescope bs 0 (.sort s)).instantiateLevelParams
        cv.levelParams us) = eval m.M φ σ ρ (cv.type.instantiateLevelParams cv.levelParams us) := by
      rw [eval_instLevels, eval_instLevels, eval_closed hfC.2.1 ρ ρ₀, eval_closed h4 ρ ρ₀]
      exact hc2
    have hwd : WellDenoted m.M φ σ ρ ((closeTelescope bs 0 (.sort s)).instantiateLevelParams
        cv.levelParams us) := by
      rw [WD_instLevels, WD_closed hfC.2.1 ρ ρ₀]; exact hc1
    exact ⟨⟨hwd, by rw [heq]; exact (hWD σ ρ).2⟩, by rw [heq]; exact hca.2⟩

/-- **A frame hole's whole application inhabits its hole type, from its pieces**: the
container's record and family telescope at the model's environment, `nestInstType`'s facts
and the key's certificate run (`checkSpineAt`) there. -/
theorem frameHole_mem_of {env : Env} (m : EnvModelS V env) (hoff : OffBase env m.M)
    {ctx : NestCtx} {hi : Nat} {key : NestKey} {nI : Nat} {cty : Expr} {cvC : ConstantVal}
    {capsC : IndCaps} {tyC : Expr} (hfC : env.find? key.cname = some (.indInfo cvC capsC))
    (hfam : ConLeche.familyTelescope (pureOps .verified) env cvC capsC = .ok tyC)
    (hF : ConLeche.NestInstFacts ctx hi key cvC.levelParams tyC nI cty)
    (hspine : ConLeche.checkSpineAt (pureOps .verified) env hi
      (tyC.instantiateLevelParams cvC.levelParams key.lvls) key.ds = .ok ())
    (hds : ∀ x ∈ key.ds, Frame hi x) {φ : Name → Nat} {σ : Nat → V}
    (hσ : ∀ x ∈ key.ds, FvarsOk m.M φ σ x) :
    appList (eval m.M φ σ ρ₀ (.const key.cname key.lvls)) (key.ds.map (eval m.M φ σ ρ₀)) ∈ˢ
        eval m.M φ σ ρ₀ cty ∧ WellDenotedTy m.M φ σ ρ₀ cty ∧
      ∀ x ∈ key.ds, WellDenoted m.M φ σ ρ₀ x := by
  have hwfc := m.wf.consts _ (ConLeche.Env.find?_mem hfC)
  have hclT : tyC.hasFvar = false :=
    ConLeche.familyTelescope_hasFvar (fun d e w hw he => ConLeche.whnf_WScoped m.wf hw he) hfam
      hwfc.1
  have hbT : tyC.looseBVarsBounded 0 = true :=
    ConLeche.familyTelescope_bounded (fun d e w hw he => ConLeche.whnf_looseBVars m.wf hw he) hfam
      hwfc.2.2.2.1
  generalize hT : tyC.instantiateLevelParams cvC.levelParams key.lvls = T at hF hspine
  have hcl : T.hasFvar = false := by rw [← hT, Expr.hasFvar_instantiateLevelParams]; exact hclT
  have hbcl : T.looseBVarsBounded 0 = true := by
    rw [← hT, Expr.looseBVarsBounded_instantiateLevelParams]; exact hbT
  obtain ⟨hTy, hmemC⟩ := familyTelescope_constMem m hoff hfC hfam hF.lvls φ σ ρ₀
  rw [hT] at hTy hmemC
  have hnl : T.fvarLeaves = [] := Expr.fvarLeaves_eq_nil_of_not_hasFvar hcl
  have hfrT : Frame hi T :=
    ⟨ConLeche.Expr.WScoped.of_not_hasFvar hcl, hbcl, fun l hl => by
      rw [hnl] at hl; exact absurd hl List.not_mem_nil⟩
  obtain ⟨hwdds, hpeel⟩ := RulesS.certsF_sound m (rulesInputsS_of m hoff φ)
    (checkSpineAt_certsS hspine) hfrT hds σ
    (fun l hl => by rw [hnl] at hl; exact absurd hl List.not_mem_nil) hσ hTy.1
  have hinst : instPisWith key.ds T = some cty := hT ▸ hF.inst
  have hwd : WellDenoted m.M φ σ ρ₀ cty :=
    RulesS.WD_of_peelFit key.ds hpeel (by rw [piResidual_eq_instPisWith]; exact hinst)
  have hstrip : (T.stripPis key.ds.length).isSome = true := by
    rw [← hT]; exact ConLeche.Expr.stripPis_instantiateLevelParams_isSome _ _ _ hF.strip
  have hbds : ∀ a ∈ key.ds, a.looseBVarsBounded 0 = true := fun a ha => (hds a ha).2.1
  have hfitT := RulesS.fitsS_of_peelFit key.ds hbds hstrip hpeel
  obtain ⟨⟨doms, rest⟩, hpa, hrest⟩ : ∃ p, Expr.instPisAt key.ds T = some p ∧ p.2 = cty := by
    rw [ConLeche.instPisWith_eq_instPisAt] at hinst
    obtain ⟨p, hp, hp2⟩ := Option.map_eq_some_iff.mp hinst
    exact ⟨p, hp, hp2⟩
  simp only at hrest
  subst hrest
  obtain ⟨hR, -⟩ := eval_instPisAt (M := m.M) (φ := φ) (σ := σ) key.ds ρ₀ hbds hstrip hpa
  have hE := eval_piTele (M := m.M) (φ := φ) (σ := σ) key.ds.length ρ₀ hstrip
  rw [hE] at hmemC
  have hmem := appList_mem _ hmemC hfitT
  rw [← hR] at hmem
  refine ⟨hmem, ⟨hwd, ?_⟩, hwdds⟩
  obtain ⟨s, hs, -⟩ := hF.sort
  have hST := SortTele.of_piBinders rest hs
  rw [eval_sortTele hST (by rw [← SortTele.piBinders_snd _ _ hST]; exact hs)]
  exact IsTy_piTele _ fun _ _ => IsTy_univ _

/-- **A frame hole's whole application inhabits its hole type** (see the module docstring): at
a model of the walk's environment, a key checked by `nestInstType` (hole type `cty`) and by
`familyKeyCheck` at the scope `hi`, its parameters framed there and placed at `σ`: the
container applied to the key's values lies in `cty`, a graded type, and the parameters are
graded. -/
theorem frameHole_mem {env : Env} (m : EnvModelS V env) (hoff : OffBase env m.M)
    {ctx : NestCtx} (hfind : ∀ n, ctx.find? n = env.find? n) {hi : Nat} {key : NestKey}
    {nI : Nat} {cty : Expr}
    (hnI : ConLeche.nestInstType (m := CheckM) ctx (pureOps .verified) env hi key = .ok (nI, cty))
    (hkey : ConLeche.familyKeyCheck (pureOps .verified) env ctx.find? hi key.cname key.lvls key.ds
      = .ok ())
    (hds : ∀ x ∈ key.ds, Frame hi x) {φ : Name → Nat} {σ : Nat → V}
    (hσ : ∀ x ∈ key.ds, FvarsOk m.M φ σ x) :
    appList (eval m.M φ σ ρ₀ (.const key.cname key.lvls)) (key.ds.map (eval m.M φ σ ρ₀)) ∈ˢ
        eval m.M φ σ ρ₀ cty ∧ WellDenotedTy m.M φ σ ρ₀ cty ∧
      ∀ x ∈ key.ds, WellDenoted m.M φ σ ρ₀ x := by
  obtain ⟨cvC, capsC, tyC, hfC0, hfam, hF⟩ := ConLeche.nestInstType_inv hnI
  have hfC : env.find? key.cname = some (.indInfo cvC capsC) := by rw [← hfind]; exact hfC0
  obtain ⟨tyC₂, hfam₂, hspine⟩ := familyKeyCheck_invS hfC0 hkey
  have htt : tyC₂ = tyC := by rw [hfam] at hfam₂; exact (Except.ok.inj hfam₂).symm
  rw [htt] at hspine
  exact frameHole_mem_of m hoff hfC hfam hF hspine hds hσ

end ConLeche.Model
