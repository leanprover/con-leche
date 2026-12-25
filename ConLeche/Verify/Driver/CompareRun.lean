module

public import ConLeche.Driver.Compare
public import ConLeche.Verify.Driver.Oleans

/-!
# A compared run, in the model (tasks #607, #619)

`compareG_accept`: every outcome of `compareG` that is an exit 0 read the challenge's closure
through the challenge's lookup (`CmpReq.chalRoots`, the trusted path alone) and the solution's
through the solution's (`CmpReq.solRoots`, the trusted path, then the search path); every
`--constant` name is a declaration of the challenge module; `checkDecls` accepts the solution's
prepared records with its theorems' values in place (`solChecked`), at the environment they
denote (the solution `envS`); and the fold with `envS` as the solution has an accepting run over
the challenge's records as its check reads them (`chalChecked`: every hole the axiom of its
statement, the theorems' values in place), which pass the axioms' check (`axiomRule`).  The run, not `checkDeclsWith`: a theorem the
challenge's file does not mark as a hole is checked as a theorem whatever its value, and the
model needs only the run (`Model.SolutionC.solution_envModel_run`).
-/

public section

namespace ConLeche.Driver

open ConLeche Frontend.Olean Cached

/-- **The solution's records, as its check reads them**: its prepared records, its theorems'
values in place. -/
@[expose] noncomputable def solChecked (pre : Frontend.PreludeIx) (R : Roots) (fs : FS)
    (rd : OleanRead) : Array Declaration :=
  (Frontend.prepareD pre rd.decls (usedOf (some (R.path, rd)))).decls.map
    (fillDecl (fillOf R fs rd.values))

/-- **The challenge's records, as its check reads them** with the solution's environment `envS`
(`chalRecords`: every hole the axiom of its statement, `holes` those among the theorems), its theorems'
values in place. -/
@[expose] noncomputable def chalChecked (pre : Frontend.PreludeIx) (envS : Env)
    (holes : Std.HashSet Nat) (R : Roots) (fs : FS) (rd : OleanRead) : Array Declaration :=
  (chalRecords envS holes
    (Frontend.prepareD pre rd.decls (usedOf (some (R.path, rd)))).decls).map
    (fillDecl (fillOf R fs rd.values))

theorem CmpReq.chalRoots_bare (r : CmpReq) : r.chalRoots.bare = r.chalRoots := by
  unfold CmpReq.chalRoots
  split <;> rfl

/-- The challenge's lookup is its directories' (`trustedOr`). -/
theorem CmpReq.chalRoots_trustedOr (r : CmpReq) :
    r.chalRoots = { path := trustedOr r.trusted r.path, oleanVersion := r.oleanVersion } := by
  unfold CmpReq.chalRoots trustedOr
  split <;> rfl

theorem CmpReq.solRoots_bare (r : CmpReq) : r.solRoots.bare = r.solRoots := by
  unfold CmpReq.solRoots
  split <;> rfl

/-- **The challenge's lookup is the solution's without its fallback** (task #608). -/
theorem CmpReq.chal_trims (r : CmpReq) : r.chalRoots.Trims r.solRoots := by
  unfold CmpReq.chalRoots CmpReq.solRoots
  split
  · exact Roots.Trims.refl _
  · exact Or.inr ⟨rfl, rfl⟩

/-- A failed read's verdict is no exit 0. -/
theorem readFailed_ne {modeTag label : String} {x : CheckError × Nat} {fs : FS} {hs : HS} :
    ModelIO.AllOk (readFailed modeTag label x) fs hs (fun c => c ≠ 0) := by
  obtain ⟨e, line⟩ := x
  cases e <;> simp [readFailed, diagLine]

/-- No `--constant` fault: every name is a declaration of the challenge module. -/
theorem foreignConstant_none {r : CmpReq} {homes : Std.HashMap Name Name}
    (h : foreignConstant r homes = none) :
    ∀ cs, r.constants = some cs → ∀ c ∈ cs, homes[c]? = some r.challenge := by
  intro cs hcs c hc
  cases hf : cs.find? (homes[·]? != some r.challenge) with
  | some c' => simp [foreignConstant, hcs, hf, bind, Option.bind] at h
  | none =>
    have := Array.find?_eq_none.mp hf c hc
    simpa using this

/-- The good regions of a read's modules, for its check phase. -/
theorem readOleansAt_goodRoots {R : Roots} (hR : R.bare = R) {roots : Array Name}
    {cs : Option (Array Name)} {jobs : Nat} {pace : Pace} {lenient homes : Bool} {fs : FS}
    {rd : OleanRead} {hs hs' : HS}
    (h : (readOleansAt R roots cs jobs pace lenient homes : ModelIO _) fs hs (.ok (.ok rd)) hs') :
    (∀ md ∈ rd.values, ∃ f r a,
      ModelIO.CanGive (readFiles rd.roots md.name .private) fs (.ok f) ∧
      f.viewRegion .private = some (r, a) ∧ md.frontier.Good r) ∧
    fillOf rd.roots fs rd.values = fillOf R fs rd.values ∧ ValueAt rd.roots fs = ValueAt R fs := by
  obtain ⟨-, -, -, -, ⟨T, -, hrT, hT, hTp⟩, -⟩ := readOleansAt_ok hR h
  refine ⟨fun md hmd => ?_, ?_, ?_⟩
  · obtain ⟨f, r', a, h1, h2, h3⟩ := readOleansAt_good hR h md hmd
    exact ⟨f, r', a, readFiles_rev (hrT ▸ hT) (hrT ▸ hTp ▸ h1), h2, h3⟩
  · rw [hrT, fillOf_roots hT, hTp]
  · rw [hrT, ValueAt.roots hT, hTp]

/-- **The holes read are theorems whose value uses `sorryAx`**, where the files have it. -/
@[expose] def HolesRead (R : Roots) (fs : FS) (values : Array ModRef) (holes : Std.HashSet Nat) : Prop :=
  ∀ code, holes.contains code = true → ∃ v, ValueAt R fs values code v ∧
    Expr.mentionsAnyConstC [sorryAxName] v = true

theorem readHoles_spec {sp : Roots} {fs : FS} {values : Array ModRef}
    {uses : Declaration → Array Name}
    (hgood : ∀ md ∈ values, ∃ f r a, ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f) ∧
      f.viewRegion .private = some (r, a) ∧ md.frontier.Good r) :
    ∀ {ds : List Declaration} {c : ValueCache} {holes H : Std.HashSet Nat} {hs hs' : HS},
      CacheOK sp fs values c → HolesRead sp fs values holes →
      (readHoles sp values uses c ds holes : ModelIO _) fs hs (.ok (.ok H)) hs' →
      HolesRead sp fs values H
  | [], c, holes, H, hs, hs', _, hh, h => by
    simp only [readHoles, ModelIO.pure_iff, Except.ok.injEq] at h
    exact h.1 ▸ hh
  | d :: ds, c, holes, H, hs, hs', hc, hh, h => by
    unfold readHoles at h
    split at h
    · rename_i cv code
      split at h
      · simp only [ModelIO.bind_ok] at h
        obtain ⟨⟨c', y⟩, _, hx, h⟩ := h
        obtain ⟨hc', hv⟩ := readValue_spec hgood hc hx
        rcases y with e | v
        · simp at h
        · refine readHoles_spec hgood hc' ?_ h
          split
          · rename_i hs
            intro k hk
            rw [Std.HashSet.contains_insert] at hk
            rcases Bool.or_eq_true_iff.mp hk with hk | hk
            · obtain rfl : code = k := by simpa using hk
              exact ⟨v, hv v rfl, hs⟩
            · exact hh k hk
          · exact hh
      · exact readHoles_spec hgood hc hh h
    · exact readHoles_spec hgood hc hh h

/-- **An exit 0 of a compared run** (see the module docstring). -/
theorem compareG_accept {r : CmpReq} {cfg : Cached.Config} {pace : Pace}
    {jobs : Nat} {fs : FS} {hs hs' : HS}
    (h : (compareG r cfg pace jobs : ModelIO _) fs hs (.ok 0) hs') :
    ∃ pre rdC rdS holes n fe, Frontend.builtinPreludeE = .ok pre ∧
      ModelIO.CanGive (readOleansAt r.chalRoots #[r.challenge] r.constants (lenient := true)
        (homes := true)) fs (.ok rdC) ∧
      (∀ cs, r.constants = some cs → ∀ c ∈ cs, rdC.homes[c]? = some r.challenge) ∧
      ModelIO.CanGive (readOleansAt r.solRoots #[r.solution]
        (r.constants.map fun _ => (Frontend.prepareD pre rdC.decls
          (usedOf (some (r.chalRoots.path, rdC)))).decls.map recKey) (lenient := true))
        fs (.ok rdS) ∧
      checkDecls cfg natOpPinSets (solChecked pre r.solRoots fs rdS)
        = .ok (streamEnv (solChecked pre r.solRoots fs rdS).toList (allowAxioms := cfg.allowAxioms)) ∧
      DeclsRun cfg natOpPinSets
        (solutionOfC (some (streamEnv (solChecked pre r.solRoots fs rdS).toList (allowAxioms := cfg.allowAxioms)))
          (chalChecked pre (streamEnv (solChecked pre r.solRoots fs rdS).toList (allowAxioms := cfg.allowAxioms)) holes r.chalRoots fs rdC))
        (chalChecked pre (streamEnv (solChecked pre r.solRoots fs rdS).toList (allowAxioms := cfg.allowAxioms)) holes r.chalRoots fs
          rdC).toList (0, mkFEnv Env.empty) (n, fe) ∧
      axiomRule cfg natOpPinSets (chalChecked pre (streamEnv (solChecked pre r.solRoots fs rdS).toList
        (allowAxioms := cfg.allowAxioms)) holes r.chalRoots fs rdC) = .ok () ∧
      HolesRead r.chalRoots fs rdC.values holes ∧
      (∀ code ∈ rdS.valueCodes, ∃ e, ValueAt r.solRoots fs rdS.values code e) ∧
      ∀ code ∈ rdC.valueCodes, ∃ e, ValueAt r.chalRoots fs rdC.values code e := by
  suffices H : ModelIO.AllOk (compareG r cfg pace jobs) fs hs (fun c => c = 0 → _) from
    H 0 hs' h rfl
  cases hp : Frontend.builtinPreludeE with
  | error x =>
    rcases x with ⟨_ | _ | _, _⟩ <;>
      simp [compareG, hp, clockMs, diagLine]
  | ok pre =>
    simp only [compareG, hp, clockMs, diagLine, outLine, ModelIO.allOk_bind,
      ModelIO.liftIO_iff, forall_eq]
    intro t0 pre' hs1 hpre
    simp only [ModelIO.pure_iff, Except.ok.injEq] at hpre
    obtain ⟨rfl, rfl⟩ := hpre
    intro _ x hs2 hx
    rcases x with e | rdC
    · simp only [ModelIO.allOk_bind]
      intro w hs3 _
      split
      · simp
      · exact fun c hs4 hc h0 => (readFailed_ne c hs4 hc h0).elim
    simp only
    cases hfc : foreignConstant r rdC.homes with
    | some why => simp
    | none =>
    have hcs := foreignConstant_none hfc
    simp only [ModelIO.allOk_bind, ModelIO.liftIO_iff, forall_eq]
    intro _ y hs3 hy
    rcases y with e | rdS
    · exact fun c hs4 hc h0 => (readFailed_ne c hs4 hc h0).elim
    simp only
    cases hin : rdS.values.any (·.name == r.challenge) with
    | true => simp
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ModelIO.allOk_bind, ModelIO.liftIO_iff, forall_eq]
    intro _ _ _ _ _ _ vS hs5 hvS
    rcases vS with e | u
    · exact fun c hs6 hc h0 => absurd (verdictG_ok hc h0) (by simp)
    cases u
    dsimp only
    simp only [ModelIO.allOk_bind]
    intro uS _ huS
    rcases uS with e | ⟨⟩
    · simp only [ModelIO.allOk_bind, ModelIO.liftIO_iff, ModelIO.allOk_pure]
      rintro - _ rfl h0
      exact absurd h0 (CheckError.exitCode_ne_zero _)
    dsimp only
    -- a challenge that uses an undeclared `sorryAx` is no accept
    split
    · exact fun c hs6 hc h0 => absurd (verdictG_ok hc h0) (by simp)
    simp only [ModelIO.allOk_bind]
    intro _ _ _ holes _ hho
    rcases holes with e | holes
    · simp only [ModelIO.allOk_bind, ModelIO.liftIO_iff, ModelIO.allOk_pure]
      rintro - _ rfl h0
      exact absurd h0 (CheckError.exitCode_ne_zero _)
    simp only [ModelIO.allOk_bind]
    intro u _ hu
    rcases u with e | ⟨⟩
    · simp only [ModelIO.allOk_bind, ModelIO.liftIO_iff, ModelIO.allOk_pure]
      rintro - _ rfl h0
      exact absurd h0 (CheckError.exitCode_ne_zero _)
    simp only [ModelIO.allOk_bind, ModelIO.liftIO_iff, forall_eq]
    intro _ _ _ vC hs7 hvC
    rcases vC with e | u'
    · exact fun c hs8 hc h0 => absurd (verdictG_ok hc h0) (by simp)
    intro _ _ _ _
    have hx' : (readOleansAt r.chalRoots #[r.challenge] r.constants (lenient := true)
        (homes := true) : ModelIO _) fs _ (.ok (.ok rdC)) _ := hx
    obtain ⟨hgoodC, hfC, hvC'⟩ := readOleansAt_goodRoots r.chalRoots_bare hx'
    obtain ⟨hgoodS, hfS, hvS'⟩ := readOleansAt_goodRoots r.solRoots_bare hy
    obtain ⟨envS, henvS⟩ := checkClosureG_accept hgoodS hvS
    rw [hfS] at henvS
    have hS : checkDecls cfg natOpPinSets (solChecked pre' r.solRoots fs rdS)
        = .ok (streamEnv (solChecked pre' r.solRoots fs rdS).toList (allowAxioms := cfg.allowAxioms)) := by
      rw [solChecked, henvS, checkDecls_env henvS]; rfl
    obtain ⟨⟨_, hvC⟩, hrC⟩ := checkClosureG_ok hgoodC hvC
    obtain ⟨n, fe, hrun⟩ := checkOleansG_run hgoodC hvC
    rw [hfC] at hrun hrC
    have hHr : HolesRead rdC.roots fs rdC.values holes :=
      readHoles_spec hgoodC cacheOK_empty (fun _ h => by simp at h) hho
    refine ⟨pre', rdC, rdS, holes, n, fe, rfl, ⟨_, _, hx⟩, hcs, ⟨_, _, hy⟩, hS, ?_, ?_, ?_,
      fun code hcode => ?_, fun code hcode => ?_⟩
    · rw [solChecked, Array.toList_map, streamEnv_fill]
      exact hrun
    · rw [solChecked, Array.toList_map, streamEnv_fill]
      exact hrC
    · intro code hk; rw [← hvC']; exact hHr code hk
    · -- the solution's values: its checks read those they check, the run the others
      rw [← hvS']
      rcases readOtherValues_spec hgoodS cacheOK_empty huS code (by simpa using hcode) with
        ⟨cv, hm⟩ | h
      · obtain ⟨t, ht, hdt⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hm)
        obtain ⟨⟨_, hvS⟩, -⟩ := checkClosureG_ok hgoodS hvS
        exact (checkOleansG_jobs hgoodS cacheOK_empty hvS t (Nat.zero_le _) ht).2 cv code
          (by rw [Array.getElem?_eq_getElem ht, hdt])
      · exact h
    -- the challenge's values: its checks read those they check, the run the others
    rw [← hvC']
    by_cases hhc : holes.contains code = true
    · obtain ⟨v, hv, -⟩ := hHr code hhc
      exact ⟨v, hv⟩
    rcases readOtherValues_spec hgoodC cacheOK_empty hu code
        (List.mem_filter.mpr ⟨by simpa using hcode, by simpa using hhc⟩) with
      ⟨cv, hm⟩ | h
    · obtain ⟨t, ht, hdt⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hm)
      exact (checkOleansG_jobs hgoodC cacheOK_empty hvC t (Nat.zero_le _) ht).2 cv code
        (by rw [Array.getElem?_eq_getElem ht, hdt])
    · exact h

end ConLeche.Driver
