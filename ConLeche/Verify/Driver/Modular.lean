module

public import ConLeche.Driver.Modular
public import ConLeche.Verify.Driver.Tables
public import ConLeche.Verify.Driver.Graph
public import ConLeche.Verify.Driver.Worker

/-!
# The one-process mode, in the model

What an exit 0 of the one-process mode at a root (`checkModularG`,
`ConLeche/Driver/Modular.lean`) establishes on a snapshot:

* `tables_ok` — **the tables are read off the snapshot** (`TablesOk`, so that their reads refine
  the search path's, `modTables_within`, `ConLeche/Verify/Driver/Tables.lean`): each module's
  location is `findModule`'s answer, its imports the graph's, its two parts' name positions
  `readPartNamesAt`'s at that location;
* `checkModularG_accept` — **every module of the closure is an accepted worker**: the closure
  is the graph check's (`graphOf`, whose accepting outcome gives `checkGraphG_ok`'s facts,
  `graphOf_ok`), and at every module of it, `WorkerRan` at one job (so, at the mode `.verified`,
  `WorkerAccepted`): the per-module facts an exit 0 of `--module` at that module gives
  (`checkModuleG_accept`), the same steps run over the tables.
-/

public section

namespace ConLeche.Driver

open ConLeche ConLeche.Frontend.Olean

/-- **The sequential map's accepting outcome, element by element**: each result is an element's,
and each element has one among the results. -/
theorem mapExcept_both {α β ε : Type} {f : α → ModelIO (Except ε β)} {fs : FS} :
    ∀ {xs : List α} {ys : List β} {hs hs' : HS},
      (mapExcept f xs : ModelIO _) fs hs (.ok (.ok ys)) hs' →
      (∀ y ∈ ys, ∃ x ∈ xs, ModelIO.CanGive (f x) fs (.ok y)) ∧
        (∀ x ∈ xs, ∃ y ∈ ys, ModelIO.CanGive (f x) fs (.ok y))
  | [], ys, _, _, h => by
    simp only [mapExcept, ModelIO.pure_iff, Except.ok.injEq] at h
    obtain ⟨h, -⟩ := h
    subst h; simp
  | a :: xs, ys, _, _, h => by
    simp only [mapExcept, ModelIO.bind_ok] at h
    obtain ⟨u, _, hu, h⟩ := h
    rcases u with e | b
    · simp at h
    simp only [ModelIO.bind_ok] at h
    obtain ⟨v, _, hv, h⟩ := h
    rcases v with e | bs
    · simp at h
    simp only [ModelIO.pure_iff, Except.ok.injEq] at h
    obtain ⟨h, -⟩ := h
    subst h
    obtain ⟨h1, h2⟩ := mapExcept_both hv
    refine ⟨fun y hy => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨a, List.mem_cons_self .., _, _, hu⟩
      · obtain ⟨x, hx, h⟩ := h1 y hy
        exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨b, List.mem_cons_self .., _, _, hu⟩
      · obtain ⟨y, hy, h⟩ := h2 x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

/-! ## The tables -/

theorem readModTable_ok {sp : Roots} {fs : FS} {e : Graph.Node} {t : ModTable} {hs hs' : HS}
    (h : (readModTable sp e : ModelIO _) fs hs (.ok (.ok t)) hs') :
    t.name = e.1 ∧ t.imports = some e.2 ∧ ModelIO.CanGive (findModule sp e.1) fs (.ok t.loc) ∧
    (∀ p, t.priv = some p → ModelIO.CanGive (readPartNamesAt sp.oleanVersion t.loc (e.1, .private)) fs (.ok p)) ∧
    (∀ p, t.expo = some p → ModelIO.CanGive (readPartNamesAt sp.oleanVersion t.loc (e.1, .exported)) fs (.ok p)) ∧
    t.files = none := by
  simp only [readModTable, ModelIO.bind_ok] at h
  obtain ⟨x, hs₁, hx, h⟩ := h
  rcases x with err | loc
  · simp at h
  simp only [ModelIO.bind_ok] at h
  obtain ⟨y, hs₂, hy, h⟩ := h
  rcases y with err | priv
  · simp at h
  simp only [ModelIO.bind_ok] at h
  obtain ⟨z, hs₃, hz, h⟩ := h
  rcases z with err | expo
  · simp at h
  simp only [ModelIO.pure_iff, Except.ok.injEq] at h
  obtain ⟨h, -⟩ := h
  subst h
  exact ⟨rfl, rfl, ⟨_, _, hx⟩, (fun p h => by cases h; exact ⟨_, _, hy⟩),
    (fun p h => by cases h; exact ⟨_, _, hz⟩), rfl⟩

/-- The tables of the graph's modules, read off the snapshot. -/
theorem tables_ok {sp : Roots} {R : Roots} {fs : FS} {C : List Graph.Node}
    {ts : List ModTable} (hR : R.Ok fs) (hp : R.bare = sp)
    (hC : ∀ e ∈ C, ModelIO.CanGive (moduleImports sp e.1) fs (.ok e.2))
    (h : ∀ t ∈ ts, ∃ e ∈ C, ModelIO.CanGive (readModTable R e) fs (.ok t)) :
    TablesOk fs sp (ModTables.ofArray ts.toArray) := by
  intro t ht
  simp only [ModTables.ofArray, List.mem_toArray] at ht
  obtain ⟨e, he, _, _, hr⟩ := h t ht
  obtain ⟨hn, hi, h1, h2, h3, h4⟩ := readModTable_ok hr
  have hov : R.oleanVersion = sp.oleanVersion := by rw [← hp]; rfl
  rw [hov] at h2 h3
  rw [hn]
  exact ⟨(hp ▸ findModule_sub hR _ : ModelIO.Sub fs _ (findModule (sp : Roots) _)).canGive h1, (fun is h => by rw [hi] at h; cases h; exact hC e he),
    h2, h3, fun f h => by rw [h4] at h; cases h⟩

/-! ## The run -/

/-- A node of a graph with imports added, with its header's imports. -/
theorem headerNode_ok {sp : Roots} {fs : FS} {extra : Name → Array ImportRec} {e : Graph.Node}
    (h : Graph.NodeOk sp fs extra e) :
    ModelIO.CanGive (moduleImports sp (headerNode extra e).1) fs (.ok (headerNode extra e).2) := by
  obtain ⟨imps, hi, he⟩ := h
  simp only [headerNode, he, Array.size_append, Nat.add_sub_cancel]
  rw [Array.extract_append_left]
  simpa using hi

/-- **An exit 0 of the one-process mode, in the model**: the closure is the graph check's
accepting outcome, and every module of it is a worker run (`WorkerRan`, at one job)
with the imports the run adds to its header (`modExtra`: with `--compare`, `sol = some S`, the
solution to the challenge `root`'s), whatever the `liftIO` actions answered and whatever the
challenge's walk `pre` answered, where the run does not allow axioms. -/
theorem checkModularG_accept {sp : Roots} (hsp : sp.bare = sp) {root : Name} {sol : Option Name}
    {pre : ModelIO (Option CheckError)}
    {cfg : Cached.Config} {pace : Pace} {jobs : Nat} {fs : FS} {hs hs' : HS}
    (h : (checkModularG sp root sol pre cfg pace jobs : ModelIO _) fs hs
      (.ok 0) hs') (ha : cfg.allowAxioms = false := by rfl) :
    ∃ C T, ModelIO.CanGive (Graph.graphOf sp [root] jobs (modExtra root sol)) fs (.ok (C, T)) ∧
      (∀ e ∈ C.toList, WorkerRan cfg sp fs e.1 1 (modExtra root sol e.1)) ∧
      ModelIO.CanGive pre fs none := by
  simp only [checkModularG, clockMs, diagLine, outLine, ModelIO.bind_ok] at h
  obtain ⟨t0, _, -, x, _, hx, h⟩ := h
  rcases x with e | ⟨C, R⟩
  · simp only [ModelIO.bind_ok, ModelIO.pure_iff, Except.ok.injEq] at h
    obtain ⟨_, _, -, h, -⟩ := h
    exact absurd h.symm (CheckError.exitCode_ne_zero _)
  simp only [ModelIO.bind_ok] at h
  obtain ⟨_, _, -, g, _, hg, h⟩ := h
  cases g with
  | some e =>
    -- the challenge's walk failed: its exit code is not 0
    simp only [ModelIO.bind_ok, ModelIO.liftIO_iff, ModelIO.pure_iff, Except.ok.injEq] at h
    obtain ⟨_, _, -, h, -⟩ := h
    exact absurd h.symm (CheckError.exitCode_ne_zero _)
  | none =>
  simp only [ModelIO.bind_ok] at h
  obtain ⟨y, _, hy, h⟩ := h
  rcases y with e | ts
  · simp only [ModelIO.bind_ok, ModelIO.pure_iff, Except.ok.injEq] at h
    obtain ⟨_, _, -, h, -⟩ := h
    exact absurd h.symm (CheckError.exitCode_ne_zero _)
  obtain ⟨rk, hgood, hroot, -, -, hR, hp⟩ := Graph.graphOf_ok hsp hx
  have hT := tables_ok hR hp (fun e he => by
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    exact headerNode_ok (hgood e₀ he₀)) (mapExcept_both hy).1
  have hrd := modTables_within hR hp hT
  simp only [ModelIO.bind_ok] at h
  obtain ⟨_, _, -, _, _, -, ⟨ss, res⟩, _, hz, h⟩ := h
  rcases res with e | rs
  · exact nomatch e
  have hm := (mapExcept_both (hz : workerMap _ _ _ fs _ (.ok (ss, .ok rs)) _).2).2
  simp only [ModelIO.bind_ok] at h
  obtain ⟨_, _, -, h⟩ := h
  cases hf : rs.find? (·.2 != 0) with
  | none =>
    refine ⟨C, R, ⟨_, _, hx⟩, fun e he => ?_, ⟨_, _, hg⟩⟩
    obtain ⟨r, hr, _, _, hw⟩ := hm _ (List.mem_map_of_mem he)
    obtain ⟨hsa, -, s', hs⟩ := hw
    simp only [modularStep, ModelIO.bind_ok, ModelIO.pure_iff, Except.ok.injEq,
      Prod.mk.injEq] at hs
    obtain ⟨c, hs₂, hc, ⟨-, rfl⟩, -⟩ := hs
    have h0 : c = 0 := by
      have := List.find?_eq_none.1 hf _ hr
      simpa using this
    subst h0
    cases hsol : sol with
    | none =>
      simp only [hsol, stepCode, Option.map_none] at hc
      simpa [modExtra] using checkModuleG_accept hrd hR hp hc ha
    | some S =>
      by_cases hne : e.1 = root
      · simp only [hsol, hne, stepCode, Option.map_some, beq_self_eq_true, ↓reduceIte,
          checkCmpModuleG, ModelIO.bind_ok, ModelIO.pure_iff] at hc
        obtain ⟨_, _, ⟨h1, rfl⟩, hc⟩ := hc
        cases h1
        simpa [modExtra, Graph.cmpExtra, hne] using checkModuleG_accept hrd hR hp hc ha
      · have hne' : (e.1 == root) = false := by simpa using hne
        simp only [hsol, hne', stepCode, Option.map_some, Bool.false_eq_true, ↓reduceIte] at hc
        simpa [modExtra, Graph.cmpExtra, hne] using checkModuleG_accept hrd hR hp hc ha
  | some mc =>
    obtain ⟨m, c⟩ := mc
    simp only [hf, ModelIO.bind_ok, ModelIO.pure_iff, Except.ok.injEq] at h
    obtain ⟨_, _, -, h, -⟩ := h
    have := List.find?_some hf
    simp only [bne_iff_ne, ne_eq] at this
    exact absurd h.symm this

end ConLeche.Driver
