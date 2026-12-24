module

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

open ConLeche ConLeche.Cached ConLeche.Model ConLeche.Model.Modular ConLeche.Verify
open ConLeche.Semantics SetTheory

universe w

variable {V : Type w} [SetTheory V] {pins : List NatOpPinSet} {cfg : Config}

/-- **An accepting run of the fold with a solution carries a model**: over any records `rs`,
read with the solution's environment and `rs`'s record mates (`solutionOf`). -/
theorem solution_envModel_run (hv : cfg.mode = .verified) (ha : cfg.allowAxioms = false)
    {dsS rs : Array Declaration} {envS : Env}
    {n : Nat} {fe : FEnv}
    (hS : checkDecls cfg pins dsS = .ok envS)
    (run : DeclsRun cfg pins (solutionOf (some envS) rs) rs.toList
      (0, mkFEnv Env.empty) (n, fe)) :
    Nonempty (EnvModel V fe.env) := by
  -- the solution's model
  obtain ⟨nS, feS, runS, -, hfeS⟩ := checkDecls_run cfg hS
  have runS' : DeclsRun cfg pins none (sideRecords none dsS).toList
      (0, mkFEnv Env.empty) (nS, feS) := runS
  let m₀ : EnvModel V Env.empty := EnvModel.base
  have hcov₀ : LfpCover m₀ [] := lfpCover_empty EnvModel.base_lfpBlocks
  have hN₀ : NatFacts Env.empty := ⟨fun h => by rcases h with h | h | h <;> exact nomatch h⟩
  have hpure := (DeclsRun.pureRun hv runS' rfl EnvWF.empty).1
  rw [ha] at hpure
  obtain ⟨MS, -, hPL, mS₀, hcovS₀, hNS₀, hagS⟩ :=
    pureRun_model (V := V) ConLeche.Model.indTier hpure FoldInv.empty
  have hPLS₀ : ProofLeaves feS.env mS₀.M := hPL.agree mS₀.wf fun n hn => (hagS n hn).symm
  subst hfeS
  have hchS := declsRun_chain runS (PushChain.refl Env.empty)
  have hndS : NodupNames feS.env := hchS.2.2.1 List.nodup_nil
  have hfeS.env : feS.env = streamEnv (sideRecords none dsS).toList := by
    rw [declsRun_env runS, ha]; rfl
  have htS : ∀ t ∈ feS.env.tables, feS.env.findTable? t.structName = some t ∧
      ∃ cv caps, feS.env.find? t.structName = some (.indInfo cv caps) := by
    rw [hfeS.env]; exact fun t ht => stream_tables_mem (hfeS.env ▸ hndS) ht
  -- the input's run
  let JS : Solution := ⟨mkFEnv feS.env, recordMates rs⟩
  have run' : SolvedRun false pins JS rs.toList Env.empty fe.env := by
    have := DeclsRun.solvedRun hv run rfl EnvWF.empty
    rwa [ha] at this
  -- the renamed solution's model
  obtain ⟨mS, hac, hcovS⟩ := EnvModel.copyStmt mS₀ hcovS₀ (renEnv_copies (Ef := fe.env) hndS)
    (renEnv_stmt fe.env feS.env)
  have hNS : NatFacts (renEnv fe.env feS.env) := NatFacts.copies (renEnv_copies hndS) hNS₀
  have hPLS : ProofLeaves (renEnv fe.env feS.env) mS.M := by
    rw [hac]; exact ProofLeaves.copies mS₀.wf (renEnv_copies hndS) hPLS₀
  obtain ⟨mq, -⟩ := sideFold ConLeche.Model.indTier (JS := JS) (envS := feS.env) rfl mS hcovS hNS
    hPLS htS run' rfl (fun pd hpd block nP he b hb b' hb' => by
      subst he; exact recordMates_spec hpd hb hb') (L := []) rfl List.nodup_nil Scoped.empty
    m₀ hcov₀ hN₀ (fun x hx => nomatch hx)
  exact ⟨mq⟩

/-- **The input's environment, checked with a solution, carries a model.** -/
theorem solution_envModel (hv : cfg.mode = .verified) (ha : cfg.allowAxioms = false)
    {dsS ds : Array Declaration} {envS env : Env}
    (hS : checkDecls cfg pins dsS = .ok envS)
    (hC : checkDeclsWith cfg pins ds (some envS) = .ok env) :
    Nonempty (EnvModel V env) := by
  obtain ⟨n, fe, run, -, hfe⟩ := checkDecls_run cfg hC
  exact hfe ▸ solution_envModel_run hv ha hS run

/-- **A stream checked with a solution has a model.** -/
theorem solution_isModel (hv : cfg.mode = .verified) (ha : cfg.allowAxioms = false)
    {dsS ds : Array Declaration} {envS env : Env}
    (hS : checkDecls cfg pins dsS = .ok envS)
    (hC : checkDeclsWith cfg pins ds (some envS) = .ok env) :
    ∃ model, IsModel V model (· ∈ constantsOf ds.toList) := by
  obtain ⟨m⟩ := solution_envModel (V := V) hv ha hS hC
  obtain ⟨model, hm⟩ := isModel_of_envModelS' m (checkDecls_recordsStored hC)
  exact ⟨model, (isModel_sideRecords _ (some envS) ds).mp hm⟩

/-- **A challenge checked with an accepted solution has a model** (`checkChallenge`). -/
theorem challenge_isModel (hv : cfg.mode = .verified) (ha : cfg.allowAxioms = false)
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
    (cfg : Cached.Config) (hv : cfg.mode = .verified) (ha : cfg.allowAxioms = false)
    (pins : List NatOpPinSet)
    (dsS ds : Array Declaration)
    (solution : (checkDecls cfg pins dsS).isOk)
    (challenge : (checkChallenge cfg pins dsS ds).isOk) :
    ∃ model, IsModel V model (· ∈ constantsOf ds.toList) :=
  Model.Solution.challenge_isModel hv ha solution challenge

end ConLeche
