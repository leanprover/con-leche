module

public import ConLeche.Model.RulesS.Inputs
public import ConLeche.Model.ClaimsS
import ConLeche.Model.RulesS.Sound
import ConLeche.Verify.Rules.Bridge

public section

/-!
# The recomposition over `eval`: the five claims through the rules tier (task NOTERM, wave B)

`Model/Rules/Recompose.lean` on the new claims: bridge the run to a derivation
(`Verify/Rules/Bridge.lean`), apply the derivation's soundness (`Model/RulesS/Sound.lean`) at
the claim's premises.  There is no reading to identify: each claim is the motive's
conclusion at its valuation.
-/

namespace ConLeche.Model.RulesS
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name ρ₀)
open ConLeche.Model (WhnfCoreClaim WhnfClaim DefEqClaim InferClaim InferClaimIO)
open ConLeche.Rules

universe w

variable {V : Type w} [SetTheory V] {env : Env} {φ : Name → Nat}

/-- **The soundness at one environment — the five claims**, recomposed from the bridge and the
rules soundness. -/
theorem checkSoundAtP5 (m : EnvModelS V env) (h : RulesInputsS m φ) :
    WhnfCoreClaim env m.M φ ∧ WhnfClaim env m.M φ ∧ DefEqClaim env m.M φ ∧
      InferClaim env m.M φ ∧ InferClaimIO env m.M φ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d e e' hrun hf σ hσ hg hne
    exact (red_sound m h (whnfCore_bridge hrun) hf).2.2 σ hσ hg hne
  · intro d e e' hrun hf σ hσ hg hne
    exact (red_sound m h (whnf_bridge hrun) hf).2.2 σ hσ hg hne
  · intro d a b hrun hfa hfb σ hσa hσb hga hgb hna hnb
    exact defeq_sound m h (isDefEqCore_bridge hrun) hfa hfb σ hσa hσb hga hgb hna hnb
  · intro d e t hrun hf σ hσ
    exact (infer_sound m h (inferTypeCore_bridge hrun) hf).2.2 σ hσ
  · intro d e t hrun hf σ hσ hg
    exact ((infer_sound m h (inferTypeIO_bridge hrun) hf).2.2 σ hσ hg).1

/-- The four sealed claims. -/
theorem checkSoundAt (m : EnvModelS V env) (h : RulesInputsS m φ) :
    WhnfCoreClaim env m.M φ ∧ WhnfClaim env m.M φ ∧ DefEqClaim env m.M φ ∧
      InferClaim env m.M φ :=
  ⟨(checkSoundAtP5 m h).1, (checkSoundAtP5 m h).2.1, (checkSoundAtP5 m h).2.2.1,
    (checkSoundAtP5 m h).2.2.2.1⟩

end ConLeche.Model.RulesS
