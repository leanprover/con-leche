module

public import ConLeche.Model.Inductives.GenOutLive
public import ConLeche.Model.Inductives.ClassStack
import ConLeche.Model.Inductives.ContHoleTy
import ConLeche.Model.Rules.Kit
import ConLeche.Model.Capstone
import ConLeche.Model.Rules.Sound
import ConLeche.Model.Rules.IotaSound
import ConLeche.Verify.Inductives.NestContInv
import ConLeche.Verify.InstLevels

public section

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape TargetMajor
  GenRecRun NestCtx NestHole PosTree PosNodeOk PosD mkFEnv σ₀ ρ₀ pureOps)

universe w

variable {V : Type w} [SetTheory V] {env : Env}

theorem familyKey_fit (m : EnvModel V env) (hoff : OffBase env m.M)
    {find? : Name → Option ConstantInfo} {d : Nat} {n : Name} {cv : ConstantVal}
    {caps : ConLeche.IndCaps} {ty : Expr} {us : List Level} {ds : List Expr}
    (hf : env.find? n = some (.indInfo cv caps))
    (hT : ConLeche.familyTelescope (pureOps .verified) env cv caps = .ok ty)
    (hs : (ty.stripPis ds.length).isSome)
    (hk : ConLeche.familyKeyCheck (pureOps .verified) env find? d n us ds = .ok ())
    (hfind : find? n = env.find? n) (hul : us.length = cv.levelParams.length)
    (hfr : ∀ x ∈ ds, Frame d x) {ψ : Name → Nat} {σ : Nat → V}
    (hσ : ∀ x ∈ ds, FvarsOk m.M ψ σ x)
    {M : Name → List Nat → V} (hag : AgreeOn env m.M M) :
    TeleTy (teleS m.M ψ ds.length (ty.instantiateLevelParams cv.levelParams us)) ∧
    FitsS (teleS m.M ψ ds.length (ty.instantiateLevelParams cv.levelParams us))
      (keyVals M ψ ds σ) ∧
    keyVals M ψ ds σ = keyVals m.M ψ ds σ ∧
    ∀ x ∈ ds, WellDenoted m.M ψ σ ρ₀ x := by
  have ⟨T, ht, hsp⟩ := familyKeyCheck_inv (hfind.trans hf) hk
  rw [hT] at ht
  cases Except.ok.inj ht
  have hw := m.wf.consts _ (ConLeche.Env.find?_mem hf)
  have hcl : (ty.instantiateLevelParams cv.levelParams us).hasFvar = false := by
    rw [Expr.hasFvar_instantiateLevelParams]
    exact ConLeche.familyTelescope_hasFvar (fun _ _ _ => ConLeche.whnf_WScoped m.wf) hT hw.1
  have hb : (ty.instantiateLevelParams cv.levelParams us).looseBVarsBounded 0 = true := by
    rw [Expr.looseBVarsBounded_instantiateLevelParams]
    exact ConLeche.familyTelescope_bounded (fun _ _ _ => ConLeche.whnf_looseBVars m.wf) hT hw.2.2.2.1
  have hwd := (familyTelescope_constMem m hoff hf hT hul ψ σ ρ₀).1.1
  have hstrip := ConLeche.Expr.stripPis_instantiateLevelParams_isSome cv.levelParams us _ hs
  have certs := checkSpineAt_certs hsp
  have closed := Rules.frame_closed (d := d) (M := m.M) (φ := ψ) (σ := σ) hcl hb
  have ⟨wd, hp⟩ := Rules.certsF_sound m (rulesInputsS_of m hoff ψ) certs
    closed.1 hfr σ closed.2.2 hσ hwd
  have he : keyVals M ψ ds σ = keyVals m.M ψ ds σ :=
    List.map_congr_left fun x hx => (eval_congr_M_rnf hag ρ₀ (CertsF.rnf certs x hx)).symm
  refine ⟨?_, ?_, he, wd⟩
  · unfold teleS
    rw [← Sem.evalTele_fvar_irrel σ σ₀ _ ρ₀ hcl]
    exact teleTy_of_WD _ hstrip hwd
  · unfold teleS
    rw [← Sem.evalTele_fvar_irrel σ σ₀ _ ρ₀ hcl, he]
    exact Rules.fitsS_of_peelFit ds (fun x hx => (hfr x hx).2.1) hstrip hp

end ConLeche.Model
