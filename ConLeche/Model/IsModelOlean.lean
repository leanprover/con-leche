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
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.Cached.PushChain
import ConLeche.Semantics.DeclWF
import ConLeche.Verify.Driver.Oleans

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
  obtain ⟨G, EG, M, -, runG, ⟨-, m, -, -, hag⟩, -, hG, -⟩ := Model.checkDecls_goodRun V rfl rfl hchk
  refine ⟨M, fun e he hs c hc => ?_⟩
  -- the record that stores the constant, among those the fold checked
  obtain ⟨d, hd, hn, hcov⟩ := Olean.readOleansAt_covers_entry hsp hrd he hc
  obtain ⟨n, fe, r', -, -⟩ := Cached.checkDecls_run _ hchk
  have run := (Cached.DeclsRun.pureRun rfl r' rfl Semantics.EnvWF.empty).1
  have hd' := Array.mem_toList_iff.mpr (Array.mem_map_of_mem (f := Cached.fillDecl
    (Driver.fillOf sp fs rd.values)) (Frontend.mem_prepareD (pre := pre)
      (used := Driver.usedOf (some (sp, rd))) hd))
  have hbn : basisNamesOk d = true := by
    have := run.basisNamesOk _ hd'
    cases d <;> exact this
  obtain ⟨c', hc', hst⟩ := hcov hbn
  -- it is a good one: its axioms are the constant's
  have hgood := (hG _ hd').mpr fun a ha => hs a (Olean.axiomOf_entries (sp := sp) (fs := fs) F
    (fun hg => Olean.merged_source hsp hrd hvals hg) (fun d'' hd'' => ?_) ha d hd rfl e hn)
  · refine isModel_of_agree (R := (· = c)) m (RecordsStored.mono (runG.recordsStored
      ((runG.chain (Cached.PushChain.refl _)).2.2.1 List.nodup_nil)) fun r hr => ?_) hag c rfl
    subst hr
    exact ⟨c', mem_constantsOf.mpr ⟨_, hgood, by cases d <;> exact hc'⟩, hst⟩
  · -- every checked record is the reader's or the prelude's
    obtain ⟨d₀, hd₀, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hd'')
    obtain ⟨extra, hex, hperm⟩ := Frontend.prepareD_perm pre rd.decls
      (Driver.usedOf (some (sp, rd)))
    rcases List.mem_append.mp (hperm.mem_iff.mp (Array.mem_toList_iff.mpr hd₀)) with h | h
    · exact .inl ⟨d₀, Array.mem_toList_iff.mp h, rfl⟩
    · obtain ⟨n, hn, hb⟩ := builtinPreludeE_names hpre d₀ (hex d₀ h)
      exact .inr (Model.checkDecls_builtin rfl rfl hchk hd''
        ⟨n, by rw [Driver.names_fillDecl]; exact hn, hb⟩)

end ConLeche
