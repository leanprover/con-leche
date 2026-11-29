module

public import ConLeche.Model.Fold
import ConLeche.Model.BasisCover
public import ConLeche.Model.Inductives.GenOutLive
import ConLeche.Model.Inductives.GenWalkDerRun

public section

/-!
# The inductive tier's contract

`indTier` — **the one place the capstones take the inductive tier from**: `IndTierS`
(`Model/Fold.lean`) from the uniform block install (`blockInstallS_of`,
`Model/Inductives/GenOpenRun.lean`) and the coverage across the pinned blocks and the
quotient records (`basisCoverS`, `quotCoverS`, `Model/BasisCover.lean`).  The install's
premise, the positivity walk's node lists at a block with an outside class, is
`genNodeListOpenS` (`Model/Inductives/GenWalkDerRun.lean`).

The pure checker's capstones (`no_proof_of_Empty_pure`, `no_proof_of_False_pure`) live here
rather than in `Model/Fold.lean`, which the block install imports.
-/

namespace ConLeche.Model
open ConLeche (Env Declaration checkDeclsPure pureOps)

universe w

variable {V : Type w} [SetTheory V]
variable {pins : List ConLeche.NatOpPinSet}

/-- **The inductive tier's contract.** -/
theorem indTier : IndTierS V where
  install := blockInstallS_of genNodeListOpenS
  basis_cover m m' D hcov hq hok hrun _ _ hL hD := basisCoverS m m' D hcov hq hok hrun hL hD
  quot_cover m m' hcov hq _ _ hL := quotCoverS m m' hcov hq hL

/-- **THE CAPSTONE**: the
checker, running in a validating mode, never accepts a declaration stream in which some stored
constant has type `Empty`. -/
theorem no_proof_of_Empty_pure (V : Type w) [SetTheory V]
    {ds : List Declaration} {env' : Env}
    (h : checkDeclsPure .verified (pureOps .verified) pins ds = .ok env') :
    ∀ c ∈ env'.consts, c.toConstantVal.type = .const ConLeche.emptyName [] → False :=
  (checkDeclsPure_inv (indTier (V := V)) h).no_Empty

/-- **THE CAPSTONE ABOUT `False`**. -/
theorem no_proof_of_False_pure (V : Type w) [SetTheory V]
    {ds : List Declaration} {env' : Env}
    (h : checkDeclsPure .verified (pureOps .verified) pins ds = .ok env') :
    ∀ c ∈ env'.consts, c.toConstantVal.type = .const ConLeche.falseName [] → False :=
  (checkDeclsPure_inv (indTier (V := V)) h).no_False

end ConLeche.Model
