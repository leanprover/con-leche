module

public import ConLeche.Model.Fold
import ConLeche.Model.BasisCover
import ConLeche.Model.Inductives.Install
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.Cached.PushChain

public section

/-!
# The inductive tier's contract

`indTier` — **the one place the capstones take the inductive tier from**: `IndTier`
(`Model/Fold.lean`) from the uniform block install (`blockInstall`,
`Model/Inductives/Install.lean`) and the coverage across the pinned blocks and the
quotient records (`basisCover`, `quotCover`, `Model/BasisCover.lean`).

The pure checker's capstones (`no_proof_of_Empty_pure`, `no_proof_of_False_pure`) live here
rather than in `Model/Fold.lean`, which the block install imports.
-/

namespace ConLeche.Model

variable {lim : Nat}
open ConLeche (Env Declaration checkDeclsPure pureOps)

universe w

variable {V : Type w} [SetTheory V]
variable {pins : List ConLeche.NatOpPinSet}

/-- **The inductive tier's contract.** -/
theorem indTier : IndTier lim V where
  install := blockInstall
  basis_cover m m' D hcov hq hok hrun _ _ hL hD := basisCover m m' D hcov hq hok hrun hL hD
  quot_cover m m' hcov hq _ _ hL := quotCover m m' hcov hq hL

/-- **The acceptance theorem**: what the pure fold accepts carries the invariant. -/
theorem checkDeclsPure_inv {ds : List Declaration} {env' : Env}
    (h : checkDeclsPure (.verified lim) (pureOps (.verified lim)) false pins ds = .ok env') :
    (∃ M, FoldInv V env' M) ∧ (env'.consts.map (·.name)).Nodup := by
  have run := ConLeche.PureRun.of_foldlM ds h
  obtain ⟨M, -, hM⟩ := pureRun_model (V := V) indTier run FoldInv.empty
  exact ⟨⟨M, hM⟩, (run.chain (ConLeche.Cached.PushChain.refl _)).2.2.1 List.nodup_nil⟩

/-- **THE CAPSTONE**: the
checker, running in a validating mode, never accepts a declaration stream in which some stored
constant has type `Empty`. -/
theorem no_proof_of_Empty_pure (V : Type w) [SetTheory V]
    {ds : List Declaration} {env' : Env}
    (h : checkDeclsPure (.verified lim) (pureOps (.verified lim)) false pins ds = .ok env') :
    ∀ c ∈ env'.consts, c.toConstantVal.type = .const ConLeche.emptyName [] → False :=
  have ⟨⟨_, hinv⟩, hnd⟩ := checkDeclsPure_inv (V := V) h
  hinv.no_Empty hnd

/-- **THE CAPSTONE ABOUT `False`**. -/
theorem no_proof_of_False_pure (V : Type w) [SetTheory V]
    {ds : List Declaration} {env' : Env}
    (h : checkDeclsPure (.verified lim) (pureOps (.verified lim)) false pins ds = .ok env') :
    ∀ c ∈ env'.consts, c.toConstantVal.type = .const ConLeche.falseName [] → False :=
  have ⟨⟨_, hinv⟩, hnd⟩ := checkDeclsPure_inv (V := V) h
  hinv.no_False hnd

end ConLeche.Model
