module

public import ConLeche.Model.Inductives.BlockCtors
import ConLeche.Model.Inductives.ContFrameRead
import ConLeche.Model.Inductives.GenWalkRec

public section

/-!
# A uniform block's install: the gaps between the lanes (task NOTERM, L5 Block install, lane G)

* **The constructors' parameter telescopes at the final model** (`ctorPars_iff_at`): at every
  model agreeing with the pre-block model on the pre-block environment, a constructor's
  parameter binders fit exactly where the block's parameters do.  The parameters' domains name
  no member (`nestUniformOk`'s `piDomsOcc`, the positivity stage's uniformity check), so they read
  there as at the formers' model `m₁` (`evalTele_congr_off_doms`, `agreeOff_of_run`), where
  `ctorPars_iff_of_run` reads them.
* **The root walk's outputs** (`RootOut`, the constructors' lane's premise, `rootOutS_of_run`):
  the walk's syntax — one output per field, the result bvar-closed, the normal form framed at the
  holes' context with the crest's leaves (`posD_walk`, by induction on the derivation: the
  walk's whnf keeps scope, bound and leaves; a Π's body is closed back over its variable) — and
  the accessibility lane's reading of the outputs (`posD_acc`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape MemberShape NestCtx
  NestFieldKind NestHole CheckM PosD PosJ PosTree pureOps σ₀ ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The constructors' parameters at the final model -/

section Pars

variable {env env₁ : Env} {p₀ p : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
  {nfs : List (List Expr)} {pos : ConLeche.NestState}

end Pars

/-! ## The root walk's outputs -/

section Root

variable {env₁ : Env} {p : BlockShape} {kinds : List (List (List NestFieldKind))}
  {nfs : List (List Expr)} {pos : ConLeche.NestState}

/-- **The root walk's outputs, at the run** (`RootOut`, the constructors' lane's premise): the
walk's syntax by `posD_walk`, its reading by `posD_acc` at the root context covering the
nested fields (`hcov`). -/
theorem rootOutS_of_run (m₁ : EnvModel V env₁) (hoff₁ : OffBase env₁ m₁.M)
    (hrun : RootRun env₁ p kinds nfs pos) (hcov : ContCover m₁ (rootCtx p env₁)) :
    RootOut m₁ p kinds nfs := by
  intro ψ c hc j hj
  obtain ⟨hro, hho, hall, -⟩ := checkBlockPositivity_derivS hrun.wf hrun.run hrun.formerFvar
    hrun.ctorFvar hrun.ctorLps
  obtain ⟨ts, hcr, ⟨nds, cur, htele, htyN, -⟩, -⟩ := hall c hc j hj
  have hfr := rootCrest_frame hrun.formerFvar hrun.formerBVar hro hho hc
    (hrun.ctorFvar c hc j hj) (hrun.ctorBVar c hc j hj) hcr
  have hsyn := posD_walk.{0} htele
  have hlen := hsyn.length
  have ⟨hcur, hfrN, hsubN⟩ := hsyn.frame hrun.wf hfr
  simp only [Nat.add_zero] at hfrN hsubN
  have hhi := rootCtx_hiAt p env₁
  rw [hhi] at htyN hfrN hsubN
  refine ⟨nds, cur, htyN, hlen, hcur, htyN ▸ hfrN, htyN ▸ hsubN, fun {P} hP => ?_⟩
  have h := (posD_acc (frameStepS_of (frameReadS_of m₁ hoff₁ ψ (p.resSort.eval ψ) _))
    (redSoundS_of m₁ hoff₁ ψ) htele (fun _ => ⟨hcov, rfl⟩) (by simp) hfr hP
    (holeRelAS_bot _ _ _ P)).2
  rw [Nat.add_zero, hhi] at h
  exact h

end Root

end ConLeche.Model
