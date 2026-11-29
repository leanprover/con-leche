module

public import ConLeche.Model.Inductives.GenOutLive
import ConLeche.Model.IndTier
public import ConLeche.Model.Solution.Fold
import ConLeche.IsModel
import ConLeche.Model.Modular.Step
import ConLeche.Model.Modular.Valid
import ConLeche.Model.IsModelBridge
import ConLeche.Verify.IsModelSide
import ConLeche.Verify.IsModelRecords
import ConLeche.Verify.Cached.Mates
import ConLeche.Verify.Cached.PushChain
import ConLeche.Verify.Cached.DeclPushes

public section

/-!
# A stream checked with a solution has a model

The solution's accepted fold carries a covered model with every proof the point
(`declsRun_proofs`); renamed to the input's level-parameter names (`renEnv`), the same values are a
model of the renamed solution (`EnvModelS.copyStmt`, `ProofLeavesS.copies`).  The input's fold with
the solution then carries a model (`sideFold`), and the records the fold checked have a model
(`isModel_of_envModelS'`), which is a model of the input (`isModel_sideRecords`).

**Task NOTERM (temporary)**: the step of an inductive block is the inductive tier's contract
(`IndTierS`, `Model/Fold.lean`), here `indTier hdef hnodes` (`Model/IndTier.lean`) from the Gen
lane's two open premises until they are proved.
-/

namespace ConLeche.Model.Solution

open ConLeche ConLeche.Cached ConLeche.Model ConLeche.Model.Modular ConLeche.Verify
open ConLeche.Semantics SetTheory

universe w

variable {V : Type w} [SetTheory V] {pins : List NatOpPinSet} {maxNatSize : Nat}

/-- **An accepting run of the fold with a solution carries a model**: over any records `rs`,
read with the solution's environment and `rs`'s record mates (`solutionOf`). -/
theorem solution_envModel_run (hdef : FamParsDefLawS V)
    (hnodes : GenNodeListOpenS V) {dsS rs : Array Declaration} {envS : Env}
    {n : Nat} {fe : FEnv}
    (hS : checkDecls .verified pins maxNatSize dsS = .ok envS)
    (run : DeclsRun .verified pins maxNatSize (solutionOf (some envS) rs) rs.toList
      (0, mkFEnv Env.empty) (n, fe)) :
    Nonempty (EnvModelS V fe.env) := by
  -- the solution's model
  obtain ⟨nS, feS, runS, hfeS⟩ := checkDecls_run .verified hS
  have runS' : DeclsRun .verified pins maxNatSize none (sideRecords none dsS).toList
      (0, mkFEnv Env.empty) (nS, feS) := runS
  let m₀ : EnvModelS V Env.empty := EnvModelS.base
  have hcov₀ : LfpCover m₀ [] := lfpCover_empty EnvModelS.base_lfpBlocks
  have hN₀ : NatFacts Env.empty := ⟨fun h => by rcases h with h | h | h <;> exact nomatch h⟩
  obtain ⟨mS₀, -, hcovS₀, hNS₀, hPLS₀⟩ := declsRun_proofs (ConLeche.Model.indTier hdef hnodes) runS' rfl m₀ hcov₀ hN₀
    (ProofLeavesS.empty _)
  subst hfeS
  have hchS := declsRun_chain .verified runS (PushChain.refl Env.empty)
  have hndS : NodupNames feS.env := hchS.2.2.1 List.nodup_nil
  have hfeS.env : feS.env = streamEnv (sideRecords none dsS).toList := by
    rw [declsRun_env .verified runS]; rfl
  have htS : ∀ t ∈ feS.env.tables, feS.env.findTable? t.structName = some t ∧
      ∃ cv caps, feS.env.find? t.structName = some (.indInfo cv caps) := by
    rw [hfeS.env]; exact fun t ht => stream_tables_mem (hfeS.env ▸ hndS) ht
  -- the input's run
  let JS : Solution := ⟨mkFEnv feS.env, recordMates rs⟩
  have run' : DeclsRun .verified pins maxNatSize (some JS) rs.toList (0, mkFEnv Env.empty) (n, fe) :=
    run
  -- the renamed solution's model
  obtain ⟨mS, hac, hcovS⟩ := EnvModelS.copyStmt mS₀ hcovS₀ (renEnv_copies (Ef := fe.env) hndS)
    (renEnv_stmt fe.env feS.env)
  have hNS : NatFacts (renEnv fe.env feS.env) := NatFacts.copies (renEnv_copies hndS) hNS₀
  have hPLS : ProofLeavesS (renEnv fe.env feS.env) mS.M := by
    rw [hac]; exact ProofLeavesS.copies mS₀.wf (renEnv_copies hndS) hPLS₀
  obtain ⟨mq, -⟩ := sideFold (ConLeche.Model.indTier hdef hnodes) (JS := JS) (envS := feS.env) (Ef := fe.env) rfl mS hcovS hNS
    hPLS htS run' rfl (fun pd hpd block nP he b hb b' hb' => by
      subst he; exact recordMates_spec hpd hb hb') (L := []) rfl rfl List.nodup_nil Scoped.empty
    m₀ hcov₀ hN₀ (fun x hx => nomatch hx)
  exact ⟨mq⟩

/-- **The input's environment, checked with a solution, carries a model.** -/
theorem solution_envModel (hdef : FamParsDefLawS V)
    (hnodes : GenNodeListOpenS V) {dsS ds : Array Declaration} {envS env : Env}
    (hS : checkDecls .verified pins maxNatSize dsS = .ok envS)
    (hC : checkDeclsWith .verified pins maxNatSize ds (some envS) = .ok env) :
    Nonempty (EnvModelS V env) := by
  obtain ⟨n, fe, run, hfe⟩ := checkDecls_run .verified hC
  exact hfe ▸ solution_envModel_run hdef hnodes hS run

/-- **A stream checked with a solution has a model.** -/
theorem solution_isModel (hdef : FamParsDefLawS V)
    (hnodes : GenNodeListOpenS V) {dsS ds : Array Declaration} {envS env : Env}
    (hS : checkDecls .verified pins maxNatSize dsS = .ok envS)
    (hC : checkDeclsWith .verified pins maxNatSize ds (some envS) = .ok env) :
    ∃ model, IsModel V model (· ∈ constantsOf ds.toList) := by
  obtain ⟨m⟩ := solution_envModel hdef hnodes hS hC
  obtain ⟨model, hm⟩ := isModel_of_envModelS' m (checkDecls_recordsStored hC)
  exact ⟨model, (isModel_sideRecords _ (some envS) ds).mp hm⟩

/-- **A challenge checked with an accepted solution has a model** (`checkChallenge`). -/
theorem challenge_isModel (hdef : FamParsDefLawS V)
    (hnodes : GenNodeListOpenS V) {dsS ds : Array Declaration}
    (solution : (checkDecls .verified pins maxNatSize dsS).isOk)
    (challenge : (checkChallenge .verified pins maxNatSize dsS ds).isOk) :
    ∃ model, IsModel V model (· ∈ constantsOf ds.toList) := by
  cases hS : checkDecls .verified pins maxNatSize dsS with
  | error e => rw [hS] at solution; cases solution
  | ok envS =>
    cases hC : checkChallenge .verified pins maxNatSize dsS ds with
    | error e => rw [hC] at challenge; cases challenge
    | ok env =>
      have henv : envS = streamEnv dsS.toList := checkDecls_env hS
      subst henv
      exact solution_isModel hdef hnodes hS hC

end ConLeche.Model.Solution

namespace ConLeche

open SetTheory
open ConLeche.Cached (checkDecls checkChallenge)

/-- **A challenge stream accepted with its axioms justified by an accepted solution stream has
a model in every set theory** (task NOTERM: `hdef hnodes` explicit, temporary). -/
theorem solution_model_exists (V : Type w) [SetTheory V] (hdef : Model.FamParsDefLawS V)
    (hnodes : Model.GenNodeListOpenS V)
    (pins : List NatOpPinSet) (maxNatSize : Nat) (dsS ds : Array Declaration)
    (solution : (checkDecls .verified pins maxNatSize dsS).isOk)
    (challenge : (checkChallenge .verified pins maxNatSize dsS ds).isOk) :
    ∃ model, IsModel V model (· ∈ constantsOf ds.toList) :=
  Model.Solution.challenge_isModel hdef hnodes solution challenge

end ConLeche
