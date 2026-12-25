module

import ConLeche.Verify.IsModelSide
public import ConLeche.OleanInputAxioms
public import ConLeche.Driver.Cli
import ConLeche.Model.IsModelOlean
import ConLeche.Model.IsModelRename
public import ConLeche.Model.Solution.WithAxioms
import ConLeche.Verify.CompareInput
import ConLeche.Verify.Driver.Main
public import ConLeche.Verify.Driver.CompareRun
public import ConLeche.Verify.OleanAxioms
import ConLeche.Verify.Frontend.Prepare
import ConLeche.Verify.Cached.IndWalksC
import ConLeche.Verify.Cached.Cone

public section

/-!
# An `.olean` challenge has a model as far as the solution's axioms allow

`compare_oleans_isModelOfSolved`: an exit 0 of `--allow-axioms --olean --compare` checked the solution's
closure and, with its environment, the challenge's records, each hole the axiom of its statement
(`Driver.chalChecked`).  Which theorems are holes the run decides by the values it reads; that it misses
none follows from the accept, as no check of a challenge accepts a use of `sorryAx`
(`chalRecord_eq`).  So the records are those the statement speaks of, and their axioms are the
constants' (`Frontend.Olean.axiomOf_entries`).
-/

namespace ConLeche

variable {lim : Nat}

open SetTheory Frontend Cached

universe w

private theorem readNames_of_mentions {n : Name} : ∀ {e : Expr}, e.mentionsAnyConst [n] = true →
    n ∈ e.readNames := by
  intro e
  induction e with
  | const m us => intro h; simpa [Expr.mentionsAnyConst, Expr.readNames, eq_comm] using h
  | proj s i e ih =>
    intro h
    simp only [Expr.mentionsAnyConst, Bool.or_eq_true, List.contains_iff_mem, List.mem_singleton] at h
    rcases h with h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
  | fvar _ _ ih => exact fun h => ih h
  | app _ _ i1 i2 | lam _ _ i1 i2 | forallE _ _ i1 i2 =>
    intro h
    simp only [Expr.mentionsAnyConst, Bool.or_eq_true] at h
    exact List.mem_append.mpr (h.imp i1 i2)
  | letE _ _ _ i1 i2 i3 =>
    intro h
    simp only [Expr.mentionsAnyConst, Bool.or_eq_true] at h
    exact List.mem_append.mpr (h.imp (fun h => List.mem_append.mpr (h.imp i1 i2)) i3)
  | _ => exact fun h => nomatch h

/-- **The records a compared run checks are the challenge's, each hole the axiom of its statement**,
where no record they hold mentions `sorryAx`. -/
private theorem chalRecord_eq {R : Olean.Roots} {fs : FS} {values : Array Olean.ModRef}
    {holes : Std.HashSet Nat} (hh : Driver.HolesRead R fs values holes) (d : Declaration)
    (hno : sorryAxName ∉ (fillDecl (Driver.fillOf R fs values)
      (sideRecordC (Driver.holeRecord holes d))).mentions) :
    fillDecl (Driver.fillOf R fs values) (sideRecordC (Driver.holeRecord holes d)) =
      sideRecordC (fillDecl (Driver.fillOf R fs values) d) := by
  cases d with
  | thmDecl cv v =>
    have other : ∀ v, Driver.fillOf R fs values v = v →
        fillDecl (Driver.fillOf R fs values) (sideRecordC (.thmDecl cv v)) =
          sideRecordC (fillDecl (Driver.fillOf R fs values) (.thmDecl cv v)) := by
      intro v hv
      simp only [fillDecl, hv, sideRecordC]
      cases !builtinAxiomName cv.name && Expr.mentionsAnyConstC [sorryAxName] v
      · simp only [Bool.false_eq_true, ↓reduceIte, hv]
      · simp only [↓reduceIte]
    cases v with
    | bvar code =>
      have hplain : sideRecordC (.thmDecl cv (.bvar code)) = .thmDecl cv (.bvar code) := by
        simp only [sideRecordC, Expr.mentionsAnyConstC_spec, Expr.mentionsAnyConst, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
      by_cases hc : (!builtinAxiomName cv.name && holes.contains code) = true
      · simp only [Bool.and_eq_true] at hc
        obtain ⟨v, hv, hs⟩ := hh code hc.2
        simp only [Driver.holeRecord, hc.1, hc.2, Bool.and_self, ↓reduceIte, fillDecl,
          Driver.fillOf_value hv, sideRecordC, hs]
      · rw [show Driver.holeRecord holes (.thmDecl cv (.bvar code)) = .thmDecl cv (.bvar code) by
          simp only [Driver.holeRecord, hc, Bool.false_eq_true, ↓reduceIte], hplain] at hno ⊢
        have hs : Expr.mentionsAnyConstC [sorryAxName] (Driver.fillOf R fs values (.bvar code)) =
            false := by
          rw [Expr.mentionsAnyConstC_spec]
          cases hm : (Driver.fillOf R fs values (.bvar code)).mentionsAnyConst [sorryAxName] with
          | false => rfl
          | true => exact absurd (List.mem_append_right _ (readNames_of_mentions hm)) hno
        simp only [fillDecl, sideRecordC, hs, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    | _ => exact other _ (Driver.fillOf_other fun _ h => nomatch h)
  | defnDecl cv v h | opaqueDecl cv v =>
    simp only [Driver.holeRecord, fillDecl, sideRecordC]
    cases !builtinAxiomName cv.name && Expr.mentionsAnyConstC [sorryAxName] v <;> rfl
  | _ => rfl

/-- **What an accepted `.olean` comparison read has a model as far as the axioms allow**, axioms
allowed: from what the reads of the two closures say, the holes read, and the two runs of the records
the comparison checks. -/
theorem compare_oleans_of_runs (V : Type w) [SetTheory V] {rC rS : Olean.Roots} {C S : Array Name}
    {fs : FS} {rdC rdS : Olean.OleanRead} (hrdC : Olean.ClosureRead rC fs C rdC)
    (hrdS : Olean.ClosureRead rS fs S rdS) {pre : PreludeIx}
    (hpre : ∀ d ∈ pre.decls.toList, ∃ n ∈ d.names, n ∈ builtinNames)
    {pins : List NatOpPinSet} {envS E : Env} {holes : Std.HashSet Nat}
    (hS : Model.RuledRun lim pins (Driver.solChecked pre rS fs rdS).toList envS)
    (hR : Model.Solution.RuledChallenge lim pins
      envS (Driver.chalChecked pre envS holes rC fs rdC).toList E)
    (hh : Driver.HolesRead rC fs rdC.values holes) :
    ∃ modelS model, EntriesModelWithAxioms V modelS (Olean.ClosureEntry rS fs S) ∧
      EntriesModelOfSolved V modelS model (Olean.ClosureEntry rS fs S)
        (Olean.ClosureEntry rC fs C) := by
  obtain ⟨GS, ESG, modelS, E, ⟨m⟩, hRS, hmC⟩ := Model.Solution.solution_filled_run V hS hR
  obtain ⟨hentS, hbackS⟩ := entries_of_resting hrdS hpre rfl hS hRS
  refine ⟨modelS, m.M, hentS, fun e he hsat k hk => ?_⟩
  -- the challenge's records
  have run' := hR.run.withoutSorry
  have hno := run'.no_sorry
  have hax := hR.rule
  have hbasis := hR.run.basisNamesOk
  -- each is the prepared record, its value in place, read with its hole
  have each : ∀ d₀ ∈ (prepareD pre rdC.decls (Driver.usedOf (some (rC.path, rdC)))).decls,
      fillDecl (Driver.fillOf rC fs rdC.values) (sideRecordC (Driver.holeRecord holes d₀)) ∈
        (Driver.chalChecked pre envS holes rC fs rdC).toList := fun d₀ hd₀ =>
    Array.mem_toList_iff.mpr
      (Array.mem_map_of_mem (Array.mem_map_of_mem (Array.mem_map_of_mem hd₀)))
  generalize hrs : (Driver.chalChecked pre envS holes rC fs rdC).toList = rs at *
  have sorryStays : ∀ d₀, declaresSorry (fillDecl (Driver.fillOf rC fs rdC.values)
      (sideRecordC (Driver.holeRecord holes d₀))) = declaresSorry d₀ := by
    intro d₀
    rw [show ∀ x, declaresSorry (fillDecl (Driver.fillOf rC fs rdC.values) x) =
      declaresSorry x by intro x; cases x <;> rfl, sideRecordC_eq, Model.Solution.declaresSorry_sideRecord]
    unfold Driver.holeRecord
    split
    · split
      · rename_i hc
        simp only [builtinAxiomName, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          Bool.or_eq_false_iff] at hc
        exact hc.1.1.1.1.2
      · rfl
    · rfl
  have made : ∀ d₀ ∈ (prepareD pre rdC.decls (Driver.usedOf (some (rC.path, rdC)))).decls,
      declaresSorry d₀ = false →
      (fillDecl (Driver.fillOf rC fs rdC.values) d₀).asHole ∈
        rs.filter Model.Solution.stores ∧
      fillDecl (Driver.fillOf rC fs rdC.values) (sideRecordC (Driver.holeRecord holes d₀)) =
        (fillDecl (Driver.fillOf rC fs rdC.values) d₀).asHole := by
    intro d₀ hd₀ hs₀
    have hm : _ ∈ rs.filter Model.Solution.stores := List.mem_filter.mpr
      ⟨each d₀ hd₀, by rw [Model.Solution.stores, sorryStays, hs₀]; rfl⟩
    have he := chalRecord_eq hh d₀ (hno _ hm)
    rw [he, sideRecordC_eq, ← Model.Solution.asHole_eq] at hm
    exact ⟨hm, he.trans ((sideRecordC_eq _).trans (Model.Solution.asHole_eq _).symm)⟩
  -- every checked record is the reader's or the prelude's
  have hD : ∀ d' ∈ rs.filter Model.Solution.stores, (∃ d ∈ rdC.decls,
      d' = (fillDecl (Driver.fillOf rC fs rdC.values) d).asHole) ∨
      ∀ a, ¬ AxiomOf (· ∈ rs.filter Model.Solution.stores) d' a := by
    intro d' hd'
    obtain ⟨d₀, hd₀, rfl⟩ : ∃ d₀ ∈ (prepareD pre rdC.decls
        (Driver.usedOf (some (rC.path, rdC)))).decls,
        fillDecl (Driver.fillOf rC fs rdC.values)
          (sideRecordC (Driver.holeRecord holes d₀)) = d' := by
      have := (List.mem_filter.mp hd').1
      rw [← hrs] at this
      obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp this)
      obtain ⟨y, hy, rfl⟩ := Array.mem_map.mp hx
      obtain ⟨z, hz, rfl⟩ := Array.mem_map.mp hy
      exact ⟨z, hz, rfl⟩
    have hs₀ : declaresSorry d₀ = false := by
      have := (List.mem_filter.mp hd').2
      rw [Model.Solution.stores, sorryStays] at this
      simpa using this
    have he := (made d₀ hd₀ hs₀).2
    obtain ⟨extra, hex, hperm⟩ := Frontend.prepareD_perm pre rdC.decls
      (Driver.usedOf (some (rC.path, rdC)))
    rcases List.mem_append.mp (hperm.mem_iff.mp (Array.mem_toList_iff.mpr hd₀)) with h | h
    · exact .inl ⟨d₀, Array.mem_toList_iff.mp h, he⟩
    · obtain ⟨n, hn, hb⟩ := hpre d₀ (hex d₀ h)
      refine .inr (hax _ hd' n ?_ (List.mem_flatMap.mpr ⟨n, hb, List.mem_append_left _
        List.mem_cons_self⟩))
      rw [he, (Olean.Reading.holes rC fs rdC.values).names, Driver.names_fillDecl]
      exact hn
  -- the record that stores the constant
  obtain ⟨d, hd, hn, hcov⟩ := hrdC.covers he hk
  have hd₀ := Frontend.mem_prepareD (pre := pre)
    (used := Driver.usedOf (some (rC.path, rdC))) hd
  have hbn : basisNamesOk d = true := by
    have := hbasis _ (each d hd₀)
    rwa [show ∀ x, basisNamesOk (fillDecl (Driver.fillOf rC fs rdC.values) x) =
      basisNamesOk x by intro x; cases x <;> rfl, basisNamesOk_sideRecord,
      basisNamesOk_holeRecord] at this
  obtain ⟨k', hk', hst⟩ := hcov hbn
  have hs₀ : declaresSorry d = false := by
    cases d with
    | axiomDecl cv =>
      cases hs : declaresSorry (.axiomDecl cv) with
      | false => rfl
      | true =>
        have hn : cv.name = sorryAxName := by simpa [declaresSorry] using hs
        simp [Declaration.constants, hn, show sorryAxName ≠ quotSoundName by decide] at hk'
    | _ => rfl
  obtain ⟨hmem, -⟩ := made d hd₀ hs₀
  refine isModel_of_agree (R := (· = k)) m ((hmC _ hmem fun a ha s' hs' hns b hb => ?_).mono
    fun r' hr' => ?_) (fun _ _ => rfl) k rfl
  · -- its holes are the constant's, and the axioms behind them the solution's constants'
    have hole := Olean.axiomOf_entries (Olean.Reading.holes rC fs rdC.values) hrdC.merge hrdC.source hD ha
      d hd rfl e hn
    obtain ⟨t, ht, htn, hta⟩ := hbackS s' hs' b hb a.name hns
    exact hsat a hole t ht htn b hta
  · subst hr'
    obtain ⟨k'', hk'', hst'⟩ := covers_stmt (constants_sideRecord
      (fillDecl (Driver.fillOf rC fs rdC.values) d)) k' (by cases d <;> exact hk')
    exact ⟨k'', by rw [Model.Solution.asHole_eq]; exact hk'', hst'.trans hst⟩
/-- **An accepted `.olean` comparison, axioms allowed**: every module of both closures has its private
view, the solution's constants have a model as far as their axioms allow, and the challenge's as far as
the axioms behind their holes do.  The challenge is read through its own directories, the solution
through these and the search path. -/
theorem compare_oleans_isModelOfSolved (V : Type w) [SetTheory V] {T D c s : String} {C S : Name}
    {fs : FS} (hc : Olean.parseModName c = some C) (hs : Olean.parseModName s = some S)
    (h : ModelIO.CanGive (Driver.runArgs ["--allow-axioms", "--olean", "--compare",
      "--trusted-search-path=" ++ T, "--search-path=" ++ D, "--", c, s]) fs 0) :
    let r : Driver.CmpReq := ⟨C, S, Driver.searchPathOf T, Driver.searchPathOf D, none, none⟩
    (∀ m, Olean.InClosure r.chalRoots fs #[C] m → ∃ d, Olean.ViewOf r.chalRoots fs m d) ∧
    (∀ m, Olean.InClosure r.solRoots fs #[S] m → ∃ d, Olean.ViewOf r.solRoots fs m d) ∧
    ∃ modelS model, EntriesModelWithAxioms V modelS (Olean.ClosureEntry r.solRoots fs #[S]) ∧
      EntriesModelOfSolved V modelS model (Olean.ClosureEntry r.solRoots fs #[S])
        (Olean.ClosureEntry r.chalRoots fs #[C]) := by
  intro r
  obtain ⟨_, _, h⟩ := h
  obtain ⟨jobs, _, _, hg⟩ := Driver.runArgs_compare_run (cfg := { allowAxioms := true }) hc hs
    (by rw [Driver.helpWanted_allow, Driver.helpWanted_compare])
    (by rw [Driver.parseArgs_allow]; exact Driver.parseArgs_compare _ T D c s) h
  obtain ⟨pre, rdC, rdS, holes, n, fe, hpre, ⟨_, _, hrdC⟩, -, ⟨_, _, hrdS⟩, hS, run, hrule, hh, hvS,
    hvC⟩ := Driver.compareG_accept hg
  exact ⟨Olean.readOleansAt_views r.chalRoots_bare hrdC hvC,
    Olean.readOleansAt_views r.solRoots_bare hrdS hvS,
    compare_oleans_of_runs V (.of_read r.chalRoots_bare hrdC hvC) (.of_read r.solRoots_bare hrdS hvS)
      (builtinPreludeE_names hpre) (.of_checkDecls rfl rfl hS) (.of_declsRun rfl rfl hrule run) hh⟩

end ConLeche
