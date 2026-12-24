module

public import ConLeche.Model.GoodPart
import ConLeche.Model.IsModelBridge
import ConLeche.Verify.OleanInput
public import ConLeche.Verify.Driver.Main
import ConLeche.Verify.Cached.MainC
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

/-- **What a read closure's checked records hold, its constants hold**: from the state after the run of
the prepared records with their values in place. -/
theorem entries_of_resting {V : Type w} [SetTheory V] {sp : Olean.Roots} (hsp : sp.bare = sp)
    {roots : Array Name} {jobs : Nat} {pace : Pace} {lenient homes : Bool} {fs : FS}
    {rd : Olean.OleanRead} {hs hs' : HS}
    (hrd : (Olean.readOleansAt sp roots none jobs pace lenient homes : ModelIO _) fs hs
      (.ok (.ok rd)) hs')
    (hvals : ∀ code ∈ rd.valueCodes, ∃ e, Olean.ValueAt sp fs rd.values code e)
    {pre : PreludeIx} (hpre : builtinPreludeE = .ok pre) {ds : Array Declaration}
    (hds : ds = (prepareD pre rd.decls (Driver.usedOf (some (sp, rd)))).decls.map
      (Cached.fillDecl (Driver.fillOf sp fs rd.values)))
    {cfg : Cached.Config} (hv : cfg.mode = .verified) (ha : cfg.allowAxioms = true)
    {pins : List NatOpPinSet} {env : Env} (hchk : Cached.checkDecls cfg pins ds = .ok env)
    {G : List Declaration} {EG : Env} {M : Name → List Nat → V}
    (hR : Model.Resting (· ∈ ds.toList) pins ds.toList G env EG M) :
    EntriesModelWithAxioms V M (Olean.ClosureEntry sp fs roots) ∧
    ∀ d ∈ ds.toList, ∀ a, AxiomOf (· ∈ ds.toList) d a → ∀ n ∈ d.names,
      ∃ s, Olean.ClosureEntry sp fs roots s ∧ s.name = n ∧
        Olean.EntryAxiomOf (Olean.ClosureEntry sp fs roots) s a := by
  obtain ⟨mg, hmg, F, -⟩ := Olean.readOleansAt_entry hsp hrd
  subst hmg
  obtain ⟨run, runG, ⟨-, m, -, -, hag⟩, -, hG, -⟩ := hR
  have src : ∀ {n : Name} {e' : Olean.CEntry}, rd.merged.map[n]? = some e' →
      ∃ c, Olean.ClosureEntry sp fs roots c ∧ Olean.ReadOf sp fs rd.values e' c :=
    fun hg => Olean.merged_source hsp hrd hvals hg
  -- every checked record is the reader's or the prelude's
  have hD : ∀ d'' ∈ ds.toList, (∃ d ∈ rd.decls, d'' = id (Cached.fillDecl
      (Driver.fillOf sp fs rd.values) d)) ∨ ∀ a, ¬ AxiomOf (· ∈ ds.toList) d'' a := by
    intro d'' hd''
    have hd2 := hd''
    rw [hds] at hd2
    obtain ⟨d₀, hd₀, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hd2)
    obtain ⟨extra, hex, hperm⟩ := Frontend.prepareD_perm pre rd.decls
      (Driver.usedOf (some (sp, rd)))
    rcases List.mem_append.mp (hperm.mem_iff.mp (Array.mem_toList_iff.mpr hd₀)) with h | h
    · exact .inl ⟨d₀, Array.mem_toList_iff.mp h, rfl⟩
    · obtain ⟨n, hn, hb⟩ := builtinPreludeE_names hpre d₀ (hex d₀ h)
      exact .inr (Model.checkDecls_builtin hv ha hchk hd''
        ⟨n, by rw [Driver.names_fillDecl]; exact hn, hb⟩)
  have transfer := fun {d'} {a} (h : AxiomOf (· ∈ ds.toList) d' a) =>
    Olean.axiomOf_entries (Olean.Reading.plain sp fs rd.values) F src hD h
  simp only [id_eq, exists_eq_right] at transfer
  constructor
  · intro e he hs c hc
    -- the record that stores the constant, among those the fold checked
    obtain ⟨d, hd, hn, hcov⟩ := Olean.readOleansAt_covers_entry hsp hrd he hc
    have hd' : Cached.fillDecl (Driver.fillOf sp fs rd.values) d ∈ ds.toList := by
      rw [hds]
      exact Array.mem_toList_iff.mpr (Array.mem_map_of_mem (Frontend.mem_prepareD (pre := pre)
        (used := Driver.usedOf (some (sp, rd))) hd))
    have hbn : basisNamesOk d = true := by
      have := run.basisNamesOk _ hd'
      cases d <;> exact this
    obtain ⟨c', hc', hst⟩ := hcov hbn
    -- it is a good one: its axioms are the constant's
    have hgood := (hG _ hd').mpr fun a ha => hs a (transfer ha d hd rfl e hn)
    refine isModel_of_agree (R := (· = c)) m (RecordsStored.mono (runG.recordsStored
      ((runG.chain (Cached.PushChain.refl _)).2.2.1 List.nodup_nil)) fun r hr => ?_) hag c rfl
    subst hr
    exact ⟨c', mem_constantsOf.mpr ⟨_, hgood, by cases d <;> exact hc'⟩, hst⟩
  · intro d' hd' a ha n hn
    rcases hD d' hd' with ⟨d, hd, rfl⟩ | hno
    · have hn' : n ∈ d.names := by rwa [id_eq, Driver.names_fillDecl] at hn
      obtain ⟨s, hs, rfl⟩ := Olean.decl_entry F src hd hn'
      exact ⟨s, hs, rfl, transfer ha d hd rfl s hn'⟩
    · exact absurd ha (hno a)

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
  obtain ⟨_, _, M, hR⟩ := Model.checkDecls_goodRun V rfl rfl hchk
  exact ⟨Olean.readOleansAt_views rfl hrd hvals, M,
    (entries_of_resting rfl hrd hvals hpre rfl rfl rfl hchk hR).1⟩

end ConLeche
