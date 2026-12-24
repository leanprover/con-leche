module

import ConLeche.Model.IsModelBridge
public import ConLeche.Verify.OleanInput
public import ConLeche.Verify.Driver.Main
import ConLeche.Verify.Cached.MainC
import ConLeche.Model.GoodPart
import ConLeche.Model.IsModelRename
public import ConLeche.OleanInputAxioms
import ConLeche.Verify.OleanAxioms
import ConLeche.Verify.Frontend.Prepare

public section

/-!
# The `.olean` input has a model (task #618)

An exit 0 of `--olean -- <root>` checked the records the reader read off the closure of `root`,
prepared with the built-in prelude, with the theorems' values in place
(`Driver.runArgs_olean_accept`).  The fold's accept gives the proofs' model of the environment it
built (`Cached.checkDecls_sound`), every record of the closure's views is stored in it
(`Frontend.Olean.checkDecls_inputStored`), and the bridge carries the model to one of those
records (`isModel_of_envModelS'`).
-/

namespace ConLeche

open Frontend SetTheory

universe w

/-- **An accepted `.olean` run's input has a model**: every exit 0 of `runArgs` at
`--olean --search-path=<dirs> -- <root>` has every module of the closure of `root`'s module with
its private view (`ViewOf`: malformed is not empty, task #651), and a model of every record of
every constant of those views (`closureConstants`).  The prelude declarations the
preparation adds are checked with them, and the model is one of the closure's records alone. -/
theorem oleans_isModel (V : Type w) [SetTheory V]
    {dirs root : String} {r : Name} {fs : FS}
    (hr : Olean.parseModName root = some r)
    (h : ModelIO.CanGive (Driver.runArgs ["--olean", "--search-path=" ++ dirs, "--", root]) fs 0) :
    (∀ m, Olean.InClosure (Driver.searchPathOf dirs) fs #[r] m →
      ∃ d, Olean.ViewOf (Driver.searchPathOf dirs) fs m d) ∧
    ∃ model, IsModel V model (Olean.closureConstants (Driver.searchPathOf dirs) fs #[r]) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨pre, rd, env, -, hrd, hchk, hvals⟩ := Driver.runArgs_olean_accept h
  have hroots : (#[root].filterMap Olean.parseModName) = #[r] := by simp [hr]
  rw [hroots] at hrd
  obtain ⟨_, _, hrd⟩ := hrd
  obtain ⟨m⟩ := Cached.checkDecls_sound (V := V) rfl rfl hchk
  exact ⟨Olean.readOleansAt_views rfl hrd hvals,
    isModel_of_envModelS' m (Olean.checkDecls_inputStored rfl hrd hchk)⟩

/-- **An accepted `.olean` run, axioms allowed, has a model as far as its axioms allow**: every module
of the closure has its private view, and there is a model of every constant of those views all of
whose non-standard axioms have non-empty types in it. -/
theorem oleans_isModelWithAxioms (V : Type w) [SetTheory V]
    {dirs root : String} {r : Name} {fs : FS} (hr : Olean.parseModName root = some r)
    (h : ModelIO.CanGive (Driver.runArgs
      ["--allow-axioms", "--olean", "--search-path=" ++ dirs, "--", root]) fs 0) :
    (∀ m, Olean.InClosure (Driver.searchPathOf dirs) fs #[r] m →
      ∃ d, Olean.ViewOf (Driver.searchPathOf dirs) fs m d) ∧
    ∃ model, EntriesModelWithAxioms V model
      (Olean.ClosureEntry (Driver.searchPathOf dirs) fs #[r]) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨pre, rd, env, hpre, hrd, hchk, hvals⟩ := Driver.runArgs_allow_olean_accept h
  have hroots : (#[root].filterMap Olean.parseModName) = #[r] := by simp [hr]
  rw [hroots] at hrd
  obtain ⟨_, _, hrd⟩ := hrd
  refine ⟨Olean.readOleansAt_views rfl hrd hvals, ?_⟩
  obtain ⟨mg, hmg, F, -⟩ := Olean.readOleansAt_entry rfl hrd
  subst hmg
  generalize hR : Driver.searchPathOf dirs = sp at hrd hchk hvals ⊢
  have hsp : (sp : Olean.Roots).bare = sp := by rw [← hR]; rfl
  obtain ⟨M, G, EG, runG, ⟨-, m, -, -, hag⟩, hG⟩ := Model.checkDecls_goodRun V rfl rfl hchk
  refine ⟨M, fun e he hs c hc => ?_⟩
  -- the record that stores the constant
  sorry

end ConLeche
