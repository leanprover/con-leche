module

public import ConLeche.Model.IndTier
import ConLeche.Model.IsModelBridge
import ConLeche.Model.IsModelJson
import ConLeche.Verify.Driver.CompareJsonRun
public import ConLeche.Model.Fold
import ConLeche.Model.Solution
import ConLeche.Verify.CompareInput
public import ConLeche.OleanInput
public import ConLeche.Driver.Cli

public section

/-!
# The `.olean` challenge checked with a solution has a model (task #619)

An exit 0 of `--olean --compare --trusted-search-path=<T> --search-path=<D> -- <c> <s>` checked
a solution stream and ran the fold with its environment as the solution over the challenge's
records, a run whose environment stores every constant of the closure of the challenge through
`T` (`Driver.runArgs_compare_stored`).  The run carries a model
(`Model.Solution.solution_envModel_run`), the bridge carries it to the closure's constants
(`isModel_of_envModelS'`), and those are the same on every snapshot that agrees with the run's on
the paths the reader forms under `T` (`closureConstants_local`).

**Task NOTERM (temporary)**: both theorems take the Gen lane's two open premises
(`hdef hnodes`, `Model.indTier`, `Model/IndTier.lean`) until they are discharged.
-/

namespace ConLeche

open Frontend

universe w

/-- **An accepted `.olean` comparison's challenge has a model, on every snapshot that agrees
under the trusted path**: the constants of the closure of `C` through `T`. -/
theorem compare_isModel (V : Type w) [SetTheory V] (hdef : Model.FamParsDefLawS V)
    (hnodes : Model.GenNodeListOpenS V) {T D c s : String}
    {C S : Name} {fs : FS}
    (hc : Olean.parseModName c = some C) (hs : Olean.parseModName s = some S)
    (h : ModelIO.CanGive (Driver.runArgs ["--olean", "--compare", "--trusted-search-path=" ++ T,
      "--search-path=" ++ D, "--", c, s]) fs 0) :
    ∀ fs', FS.AgreeUnder (Driver.trustedOr (Driver.searchPathOf T) (Driver.searchPathOf D)) fs fs' →
      ∃ model, IsModel V model (Olean.closureConstants (Driver.trustedOr (Driver.searchPathOf T) (Driver.searchPathOf D)) fs' #[C]) := by
  intro fs' hag
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, _, _, fe, hS, hrun, hst⟩ := Driver.runArgs_compare_stored hc hs h
  obtain ⟨m⟩ := Model.Solution.solution_envModel_run hdef hnodes hS hrun
  rw [← closureConstants_local hag]
  exact isModel_of_envModelS' m hst

/-- **An accepted JSON comparison's challenge has a model.** -/
theorem compare_json_isModel (V : Type w) [SetTheory V] (hdef : Model.FamParsDefLawS V)
    (hnodes : Model.GenNodeListOpenS V) {c s : String} {fs : FS}
    (h : ModelIO.CanGive (Driver.runArgs ["--compare", "--", c, s]) fs 0) :
    ∃ bC rC, fs.file c = some bC ∧ parseChunks [bC] = .ok rC ∧
      ∃ model, IsModel V model (· ∈ constantsOf rC.decls.toList) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨pre, bC, rC, bS, rS, env, -, hbC, hpC, -, -, hS, hC⟩ :=
    Driver.runArgs_compare_json_accept h
  obtain ⟨model, hm⟩ :=
    solution_model_exists V hdef hnodes _ _ _ _ (by rw [hS]; rfl) (by rw [hC]; rfl)
  exact ⟨bC, rC, hbC, hpC, model, hm.anti fun _ => constantsOf_preparePrelude⟩

end ConLeche
