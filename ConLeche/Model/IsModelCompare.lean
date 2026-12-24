module

import ConLeche.Model.IsModelBridge
import ConLeche.Model.IsModelJson
import ConLeche.Verify.Driver.CompareJsonRun
import ConLeche.Model.Solution
import ConLeche.Model.Solution.WithAxioms
import ConLeche.Model.GoodPart
public import ConLeche.IsModelOfSolved
import ConLeche.Verify.Frontend.Prepare
import ConLeche.Verify.CompareInput
import ConLeche.Verify.Frontend.Olean.Local
import ConLeche.Verify.Driver.SeesMoves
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
(`isModel_of_envModelS'`), and those are the same on every snapshot that agrees with the run's
below the challenge's directories, the challenge's name a safe one (`closureConstants_local`).
-/

namespace ConLeche

open Frontend

universe w

/-- **An accepted `.olean` comparison's challenge has a model, on every snapshot that agrees
under the trusted path**: the constants of the closure of `C` through `T`. -/
theorem compare_isModel (V : Type w) [SetTheory V]
    {T D c s : String}
    {C S : Name} {fs : FS}
    (hc : Olean.parseModName c = some C) (hs : Olean.parseModName s = some S)
    (h : ModelIO.CanGive (Driver.runArgs ["--olean", "--compare", "--trusted-search-path=" ++ T,
      "--search-path=" ++ D, "--", c, s]) fs 0) :
    ∀ fs', FS.AgreeUnder (Driver.trustedOr (Driver.searchPathOf T) (Driver.searchPathOf D)) fs fs' →
      (∀ m, Olean.InClosure (Driver.trustedOr (Driver.searchPathOf T) (Driver.searchPathOf D)) fs'
        #[C] m → ∃ d, Olean.ViewOf (Driver.trustedOr (Driver.searchPathOf T)
          (Driver.searchPathOf D)) fs' m d) ∧
      ∃ model, IsModel V model (Olean.closureConstants (Driver.trustedOr (Driver.searchPathOf T) (Driver.searchPathOf D)) fs' #[C]) := by
  intro fs' hag
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, _, _, fe, hS, hrun, hst, hviews⟩ := Driver.runArgs_compare_stored hc hs h
  obtain ⟨m⟩ := Model.Solution.solution_envModel_run (V := V) rfl rfl hS hrun
  have hsafe : ∀ r ∈ #[C], Olean.safeModName r = true := by
    simpa using Olean.parseModName_safe hc
  refine ⟨Driver.Compose.views_of_agree hag hsafe hviews, ?_⟩
  rw [← closureConstants_local hag hsafe]
  exact isModel_of_envModelS' m hst

/-- **An accepted JSON comparison's challenge has a model.** -/
theorem compare_json_isModel (V : Type w) [SetTheory V]
    {c s : String} {fs : FS}
    (h : ModelIO.CanGive (Driver.runArgs ["--compare", "--", c, s]) fs 0) :
    ∃ bC rC, fs.file c = some bC ∧ parseChunks [bC] = .ok rC ∧
      ∃ model, IsModel V model (· ∈ constantsOf rC.decls.toList) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨pre, bC, rC, bS, rS, env, -, hbC, hpC, -, -, hS, hC⟩ :=
    Driver.runArgs_compare_json_accept h
  obtain ⟨model, hm⟩ :=
    solution_model_exists V _ rfl rfl _ _ _ (by rw [hS]; rfl) (by rw [hC]; rfl)
  exact ⟨bC, rC, hbC, hpC, model, hm.anti fun _ => constantsOf_preparePrelude⟩

/-- **An accepted JSON comparison, axioms allowed**: the solution has a model as far as its axioms
allow, and the challenge one as far as the axioms behind its holes do.  The prelude's declarations,
which are checked with both files', depend on none. -/
theorem compare_json_isModelOfSolved (V : Type w) [SetTheory V] {c s : String} {fs : FS}
    (h : ModelIO.CanGive (Driver.runArgs ["--allow-axioms", "--compare", "--", c, s]) fs 0) :
    ∃ bC rC bS rS, fs.file c = some bC ∧ parseChunks [bC] = .ok rC ∧
      fs.file s = some bS ∧ parseChunks [bS] = .ok rS ∧
      ∃ modelS model, IsModelWithAxioms V modelS (· ∈ rS.decls.toList) ∧
        IsModelOfSolved V modelS model (· ∈ rS.decls.toList) (· ∈ rC.decls.toList) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨pre, bC, rC, bS, rS, env, hpre, hbC, hpC, hbS, hpS, hS, hC⟩ :=
    Driver.runArgs_allow_compare_json_accept h
  obtain ⟨modelS, model, hmS, hmC⟩ := isModelOfSolved_exists V _ rfl rfl _ _ _ hS hC
  -- the declarations the preparation adds depend on no axiom, in either file
  have inPrep : ∀ {ds : Array Declaration} d, d ∈ ds.toList → d ∈ (preparePrelude pre ds).toList :=
    fun d hd => Array.mem_toList_iff.2
      (Frontend.mem_preparePrelude (pre := pre) (Array.mem_toList_iff.1 hd))
  have added : ∀ {ds : Array Declaration} d, d ∈ (preparePrelude pre ds).toList → ¬ d ∈ ds.toList →
      ∃ n ∈ d.names, n ∈ builtinNames := fun {ds} d hd hnd => by
    obtain ⟨extra, hex, hperm⟩ := Frontend.preparePrelude_perm pre ds
    exact builtinPreludeE_names hpre d
      (hex d ((List.mem_append.mp (hperm.mem_iff.mp hd)).resolve_left hnd))
  have outS : ∀ d, d ∈ (preparePrelude pre rS.decls).toList → ¬ d ∈ rS.decls.toList →
      ∀ a, ¬ AxiomOf (· ∈ (preparePrelude pre rS.decls).toList) d a := fun d hd hnd =>
    Model.checkDecls_builtin rfl rfl hS hd (added d hd hnd)
  refine ⟨bC, rC, bS, rS, hbC, hpC, hbS, hpS, modelS, model, hmS.anti inPrep outS,
    hmC.anti inPrep outS fun d hd hnd =>
      checkDeclsWith_builtin rfl rfl hC hd (added d hd hnd)⟩

end ConLeche
