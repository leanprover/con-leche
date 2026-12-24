module

import ConLeche.Verify.Driver.CompareRun
public import ConLeche.Driver.Cli
import ConLeche.Verify.Cached.DeclPushes
import ConLeche.Verify.Driver.Main

/-!
# A lean4export file checked with a solution, in the model

`compareJsonG_accept`: every outcome of `compareJsonG` that is an exit 0 found the challenge
file's bytes `bC` and the solution file's bytes `bS` in the snapshot, each parsing as one chunk;
`checkDecls` accepts the solution's prepared records, at the environment they denote (the
solution `envS`), and the challenge's prepared records with `envS` as their solution.
-/

public section

namespace ConLeche.Driver

open ConLeche Frontend Cached

/-- **An exit 0 of a run with a solution** (see the module docstring). -/
theorem compareJsonG_accept {r : JCmpReq} {cfg : Cached.Config} {pace : Pace}
    {jobs : Nat} {fs : FS} {hs hs' : HS}
    (h : (compareJsonG r cfg pace jobs : ModelIO _) fs hs (.ok 0) hs') :
    ∃ pre bC rC bS rS env, builtinPreludeE = .ok pre ∧
      fs.file r.challenge = some bC ∧ parseChunks [bC] = .ok rC ∧
      fs.file r.solution = some bS ∧ parseChunks [bS] = .ok rS ∧
      checkDecls cfg natOpPinSets (preparePrelude pre rS.decls)
        = .ok (streamEnv (preparePrelude pre rS.decls).toList (allowAxioms := cfg.allowAxioms)) ∧
      checkChallenge cfg natOpPinSets (preparePrelude pre rS.decls)
        (preparePrelude pre rC.decls) = .ok env := by
  suffices H : ModelIO.AllOk (compareJsonG r cfg pace jobs) fs hs
      (fun c => c = 0 → _) from H 0 hs' h rfl
  cases hp : Frontend.builtinPreludeE with
  | error x =>
    rcases x with ⟨_ | _ | _, _⟩ <;>
      simp [compareJsonG, hp, clockMs, diagLine]
  | ok pre =>
    simp only [compareJsonG, hp, clockMs, outLine, ModelIO.allOk_bind,
      ModelIO.liftIO_iff, forall_eq]
    intro t0 pre' hs1 hpre
    simp only [ModelIO.pure_iff, Except.ok.injEq] at hpre
    obtain ⟨rfl, rfl⟩ := hpre
    intro _ x hs2 hx
    rcases x with e | rC
    · exact fun c hs3 hc h0 => (readFailed_ne c hs3 hc h0).elim
    obtain ⟨bC, hbC, hpC⟩ := parseStreamG_model hx
    simp only [ModelIO.allOk_bind, ModelIO.liftIO_iff, forall_eq]
    intro _ y hs3 hy
    rcases y with e | rS
    · exact fun c hs4 hc h0 => (readFailed_ne c hs4 hc h0).elim
    obtain ⟨bS, hbS, hpS⟩ := parseStreamG_model hy
    simp only [ModelIO.allOk_bind, ModelIO.liftIO_iff, forall_eq]
    intro _ _ _ _ _ _ vS
    rcases vS with e | ⟨⟨envS', henvS⟩⟩
    · exact fun c hs6 hc h0 => absurd (verdictG_ok hc h0) (by simp)
    have hS : checkDecls cfg natOpPinSets (prepareD pre' rS.decls).decls
        = .ok (streamEnv (prepareD pre' rS.decls).decls.toList (allowAxioms := cfg.allowAxioms)) := by
      rw [checkDecls, henvS, checkDecls_env henvS]; rfl
    dsimp only
    -- a challenge that uses an undeclared `sorryAx` is no accept
    split
    · exact fun c hs6 hc h0 => absurd (verdictG_ok hc h0) (by simp)
    simp only [ModelIO.allOk_bind, ModelIO.liftIO_iff, forall_eq]
    intro _ _ _ _ _ _ vC
    rcases vC with e | ⟨⟨envC, henvC⟩⟩
    · exact fun c hs6 hc h0 => absurd (verdictG_ok hc h0) (by simp)
    intro _ _ _ _
    rw [checkDecls_sideRecords] at henvC
    exact ⟨pre', bC, rC, bS, rS, envC, rfl, hbC, hpC, hbS, hpS, hS, henvC⟩

/-- The arguments `--compare -- <c> <s>`: those two files, every other setting at its default
(the mode `.verified`). -/
theorem parseArgs_compare_json (c s : String) :
    parseArgs ["--compare", "--", c, s] {} = { compare := true, files := #[c, s] } := by
  simp [parseArgs, Args.closed]

/-- The flags of the JSON compare arguments ask for no help. -/
theorem helpWanted_compare_json (c s : String) :
    helpWanted ["--compare", "--", c, s] = false := by
  simp [helpWanted]

/-- **`runArgs` on arguments that ask to compare two files, in the model**: every outcome that is an
exit 0 is one of `compareJsonG` on the two files, at the configuration `cfg` the arguments give. -/
theorem runArgs_compare_json_run {args : List String} {cfg : Cached.Config} {c s : String} {fs : FS}
    {hs hs' : HS} (hh : helpWanted args = false)
    (hp : parseArgs args {} = { config := cfg, compare := true, files := #[c, s] })
    (h : (runArgs args : ModelIO _) fs hs (.ok 0) hs') :
    ∃ jobs, ModelIO.CanGive (compareJsonG ⟨c, s⟩ cfg .off jobs) fs 0 := by
  suffices H : ModelIO.AllOk (runArgs args) fs hs
      (fun x => x = 0 → ∃ jobs, ModelIO.CanGive (compareJsonG ⟨c, s⟩ cfg .off jobs) fs 0) from
    H 0 hs' h rfl
  refine ModelIO.allOk_tryCatch ?_ fun _ _ _ => ?_
  · simp only [hh, hp]
    intro x hs₂ hx h0
    subst h0
    simp only [Bool.false_eq_true, ↓reduceIte, Array.isEmpty, List.isEmpty, Bool.not_true,
      Array.size_empty, decide_true, Bool.or_false] at hx
    split at hx
    · simp [eprintln] at hx
    · exact ⟨_, _, _, hx⟩
  · simp

/-- **`runArgs` on `--compare -- <c> <s>`, in the model**: every outcome that is an exit 0 found
the challenge file's bytes and the solution file's in the snapshot, each parsing as one chunk;
`checkDecls .verified` accepts the solution's records prepared with the built-in prelude, at the
environment they denote, and the challenge's with that environment as their solution. -/
theorem runArgs_compare_json_accept {c s : String} {fs : FS} {hs hs' : HS}
    (h : (runArgs ["--compare", "--", c, s] : ModelIO _) fs hs (.ok 0) hs') :
    ∃ pre bC rC bS rS env, builtinPreludeE = .ok pre ∧
      fs.file c = some bC ∧ parseChunks [bC] = .ok rC ∧
      fs.file s = some bS ∧ parseChunks [bS] = .ok rS ∧
      checkDecls {} natOpPinSets (preparePrelude pre rS.decls)
        = .ok (streamEnv (preparePrelude pre rS.decls).toList) ∧
      checkChallenge {} natOpPinSets
        (preparePrelude pre rS.decls) (preparePrelude pre rC.decls) = .ok env := by
  obtain ⟨jobs, _, _, hg⟩ := runArgs_compare_json_run (cfg := {})
    (helpWanted_compare_json c s) (parseArgs_compare_json c s) h
  exact compareJsonG_accept hg

/-- **`runArgs` on `--allow-axioms --compare -- <c> <s>`, in the model**, as
`runArgs_compare_json_accept`. -/
theorem runArgs_allow_compare_json_accept {c s : String} {fs : FS} {hs hs' : HS}
    (h : (runArgs ["--allow-axioms", "--compare", "--", c, s] : ModelIO _) fs hs (.ok 0) hs') :
    ∃ pre bC rC bS rS env, builtinPreludeE = .ok pre ∧
      fs.file c = some bC ∧ parseChunks [bC] = .ok rC ∧
      fs.file s = some bS ∧ parseChunks [bS] = .ok rS ∧
      checkDecls { allowAxioms := true } natOpPinSets (preparePrelude pre rS.decls)
        = .ok (streamEnv (preparePrelude pre rS.decls).toList (allowAxioms := true)) ∧
      checkChallenge { allowAxioms := true } natOpPinSets
        (preparePrelude pre rS.decls) (preparePrelude pre rC.decls) = .ok env := by
  obtain ⟨jobs, _, _, hg⟩ := runArgs_compare_json_run (cfg := { allowAxioms := true }) (c := c) (s := s)
    (by rw [helpWanted_allow, helpWanted_compare_json])
    (by rw [parseArgs_allow]; simp [parseArgs, Args.closed]) h
  exact compareJsonG_accept hg

end ConLeche.Driver
