module

import ConLeche.Semantics.DeclWF
import ConLeche.Model.IndTier
public import ConLeche.Model.Solution.Fold
import ConLeche.IsModel
import ConLeche.Model.Modular.Valid
import ConLeche.Model.IsModelBridge
import ConLeche.Verify.IsModelSide
import ConLeche.Verify.IsModelRecords
import ConLeche.Verify.Cached.Mates
import ConLeche.Verify.Cached.PushChain
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.Cached.DeclPushes

public section

/-!
# A stream checked with a solution has a model

The solution's accepted fold carries a covered model with every proof the point
(`pureRun_model`); renamed to the input's level-parameter names (`renEnv`), the same values are a
model of the renamed solution (`EnvModel.copyStmt`, `ProofLeaves.copies`).  The input's fold with
the solution then carries a model (`sideFold`), and the records the fold checked have a model
(`isModel_of_envModelS'`), which is a model of the input (`isModel_sideRecords`).  The step of an inductive block is the inductive tier's contract
(`IndTier`, `Model/Fold.lean`), here `indTier` (`Model/IndTier.lean`).
-/

namespace ConLeche.Model.Solution

variable {lim : Nat}

open ConLeche ConLeche.Cached ConLeche.Model ConLeche.Model.Modular ConLeche.Verify
open ConLeche.Semantics SetTheory

universe w

variable {V : Type w} [SetTheory V] {pins : List NatOpPinSet} {cfg : Config}

/-- **A run with a solution carries a model**, where the solution's environment does and its tables
are its structures'. -/
theorem solvedRun_model {envS E : Env} {M : Name → List Nat → V} (hM : FoldInv V envS M)
    (hnd : NodupNames envS)
    (htS : ∀ t ∈ envS.tables, envS.findTable? t.structName = some t ∧
      ∃ cv caps, envS.find? t.structName = some (.indInfo cv caps))
    {mates : Std.HashMap Name (Array Name)} {ds : List Declaration}
    (run : SolvedRun lim false pins ⟨mkFEnv envS, mates⟩ ds Env.empty E)
    (hmat : ∀ pd ∈ ds, ∀ block nP, pd = .indDecl block nP → ∀ b ∈ block, ∀ b' ∈ block,
      b'.name ∈ mates.getD b.name #[]) :
    Nonempty (EnvModel V E) := by
  obtain ⟨hPL, mS₀, hcovS₀, hNS₀, hagS⟩ := hM
  have hPLS₀ : ProofLeaves envS mS₀.M := hPL.agree mS₀.wf fun n hn => (hagS n hn).symm
  -- the renamed solution's model
  obtain ⟨mS, hac, hcovS⟩ := EnvModel.copyStmt mS₀ hcovS₀ (renEnv_copies (Ef := E) hnd)
    (renEnv_stmt E envS)
  have hNS : NatFacts (renEnv E envS) := NatFacts.copies (renEnv_copies hnd) hNS₀
  have hPLS : ProofLeaves (renEnv E envS) mS.M := by
    rw [hac]; exact ProofLeaves.copies mS₀.wf (renEnv_copies hnd) hPLS₀
  obtain ⟨mq, -⟩ := sideFold ConLeche.Model.indTier (envS := envS) rfl mS hcovS hNS
    hPLS htS run rfl hmat (L := []) rfl List.nodup_nil Scoped.empty
    EnvModel.base (lfpCover_empty EnvModel.base_lfpBlocks)
    ⟨fun h => by rcases h with h | h | h <;> exact nomatch h⟩ (fun x hx => nomatch hx)
  exact ⟨mq⟩

/-- **An accepting run of the fold with a solution carries a model**: over any records `rs`,
read with the solution's environment and `rs`'s record mates (`solutionOf`). -/
theorem solution_envModel_run (hv : cfg.mode = (.verified lim)) (ha : cfg.allowAxioms = false)
    {dsS rs : Array Declaration} {envS : Env}
    {n : Nat} {fe : FEnv}
    (hS : checkDecls cfg pins dsS = .ok envS)
    (run : DeclsRun cfg pins (solutionOf (some envS) rs) rs.toList
      (0, mkFEnv Env.empty) (n, fe)) :
    Nonempty (EnvModel V fe.env) := by
  -- the solution's model
  obtain ⟨nS, feS, runS, -, rfl⟩ := checkDecls_run cfg hS
  have hpure := (DeclsRun.pureRun hv runS rfl EnvWF.empty).1
  rw [ha] at hpure
  have hndS : NodupNames feS.env := (declsRun_chain runS (PushChain.refl _)).2.2.1 List.nodup_nil
  have henv : feS.env = streamEnv (sideRecords none dsS).toList := by
    rw [declsRun_env runS, installs_solutionOf]
    show streamEnv _ Env.empty cfg.allowAxioms = _
    rw [ha]
  -- the input's run
  have run' := DeclsRun.solvedRun hv run rfl EnvWF.empty
  obtain ⟨MS, -, hMS⟩ := pureRun_model (V := V) ConLeche.Model.indTier hpure FoldInv.empty
  refine solvedRun_model hMS hndS ?_ run' fun pd hpd block nP he b hb b' hb' => by
    subst he; exact recordMates_spec hpd hb hb'
  rw [henv]; exact fun t ht => stream_tables_mem (henv ▸ hndS) ht

/-- **The input's environment, checked with a solution, carries a model.** -/
theorem solution_envModel (hv : cfg.mode = (.verified lim)) (ha : cfg.allowAxioms = false)
    {dsS ds : Array Declaration} {envS env : Env}
    (hS : checkDecls cfg pins dsS = .ok envS)
    (hC : checkDeclsWith cfg pins ds (some envS) = .ok env) :
    Nonempty (EnvModel V env) := by
  obtain ⟨n, fe, run, -, hfe⟩ := checkDecls_run cfg hC
  exact hfe ▸ solution_envModel_run hv ha hS run

/-- **A stream checked with a solution has a model.** -/
theorem solution_isModel (hv : cfg.mode = (.verified lim)) (ha : cfg.allowAxioms = false)
    {dsS ds : Array Declaration} {envS env : Env}
    (hS : checkDecls cfg pins dsS = .ok envS)
    (hC : checkDeclsWith cfg pins ds (some envS) = .ok env) :
    ∃ model, IsModel V model (· ∈ constantsOf ds.toList) := by
  obtain ⟨m⟩ := solution_envModel (V := V) hv ha hS hC
  obtain ⟨model, hm⟩ := isModel_of_envModelS' m (checkDecls_recordsStored hC)
  exact ⟨model, (isModel_sideRecords _ (some envS) ds).mp hm⟩

/-- **A challenge checked with an accepted solution has a model** (`checkChallenge`). -/
theorem challenge_isModel (hv : cfg.mode = (.verified lim)) (ha : cfg.allowAxioms = false)
    {dsS ds : Array Declaration}
    (solution : (checkDecls cfg pins dsS).isOk)
    (challenge : (checkChallenge cfg pins dsS ds).isOk) :
    ∃ model, IsModel V model (· ∈ constantsOf ds.toList) := by
  cases hS : checkDecls cfg pins dsS with
  | error e => rw [hS] at solution; cases solution
  | ok envS =>
    cases hC : checkChallenge cfg pins dsS ds with
    | error e => rw [hC] at challenge; cases challenge
    | ok env =>
      have henv : envS = streamEnv dsS.toList (allowAxioms := cfg.allowAxioms) :=
        checkDecls_env hS
      subst henv
      exact solution_isModel hv ha hS hC

end ConLeche.Model.Solution

namespace ConLeche

open SetTheory
open ConLeche.Cached (checkDecls checkChallenge)

/-- **A challenge stream accepted with its axioms justified by an accepted solution stream has
a model in every set theory**. -/
theorem solution_model_exists (V : Type w) [SetTheory V]
    (cfg : Cached.Config) (hv : cfg.mode = (.verified lim)) (ha : cfg.allowAxioms = false)
    (pins : List NatOpPinSet)
    (dsS ds : Array Declaration)
    (solution : (checkDecls cfg pins dsS).isOk)
    (challenge : (checkChallenge cfg pins dsS ds).isOk) :
    ∃ model, IsModel V model (· ∈ constantsOf ds.toList) :=
  Model.Solution.challenge_isModel hv ha solution challenge

end ConLeche
