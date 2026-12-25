module

public import ConLeche.Kernel.CheckDecls

public section

/-!
# The specification's accept, read

`checkDeclsPureWith_ok`: the specification accepts exactly the files that have an accepting run
(`CheckRun`) over the declarations it checks, and pass the axioms' check where axioms are allowed.
-/

namespace ConLeche

variable {cfg : CheckConfig} {pins : List NatOpPinSet}

/-- The configuration of the core at the verified mode. -/
theorem CheckConfig.core_verified (hv : cfg.mode = .verified) :
    cfg.toCoreConfig = .verified cfg.maxNatSize := by
  obtain ⟨⟨m, l⟩, a⟩ := cfg
  cases hv; rfl

private theorem run_foldlM {S : Option Solution} : ∀ {ds : List Declaration} {E E' : Env},
    ds.foldlM (checkRecord cfg pins S) E = .ok E' ↔ CheckRun cfg pins S ds E E'
  | [], E, E' => by
    constructor
    · intro h; cases h; exact .nil _
    · intro h; cases h; rfl
  | d :: ds, E, E' => by
    rw [List.foldlM_cons]
    cases hd : checkRecord cfg pins S E d with
    | error e =>
      constructor
      · intro h; exact nomatch h
      · intro h; cases h with | cons h _ => rw [hd] at h; exact nomatch h
    | ok E₁ =>
      constructor
      · intro h; exact .cons hd (run_foldlM.mp h)
      · intro h
        cases h with
        | cons h rest => rw [hd] at h; cases h; exact run_foldlM.mpr rest

theorem checkAxiomRule_ok {ds : List Declaration} :
    (checkAxiomRule pins ds : CheckM Unit) = .ok () ↔ axiomBehind pins ds = none := by
  unfold checkAxiomRule
  cases axiomBehind pins ds with
  | none => simp [pure, Except.pure]
  | some a => simp [throw, throwThe, MonadExceptOf.throw]

/-- **What the specification accepts**, with a solution's environment or none. -/
theorem checkDeclsPureWith_ok {ds : List Declaration} {justify : Option Env} {E : Env} :
    checkDeclsPureWith cfg pins ds justify = .ok E ↔
      CheckRun cfg pins (solutionOf justify (sideRecords justify ds)) (sideRecords justify ds)
        Env.empty E ∧ (cfg.allowAxioms = true → axiomBehind pins (sideRecords justify ds) = none) := by
  unfold checkDeclsPureWith
  rw [← run_foldlM]
  dsimp only
  cases (sideRecords justify ds).foldlM
      (checkRecord cfg pins (solutionOf justify (sideRecords justify ds))) Env.empty with
  | error e => exact ⟨(fun h => nomatch h), fun h => nomatch h.1⟩
  | ok E₁ =>
    cases cfg.allowAxioms with
    | false => simp [bind, Except.bind, pure, Except.pure]
    | true =>
      rw [← checkAxiomRule_ok (ds := sideRecords justify ds)]
      cases (checkAxiomRule pins (sideRecords justify ds) : CheckM Unit) with
      | error e => simp [bind, Except.bind]
      | ok u => simp [bind, Except.bind, pure, Except.pure]

/-- **Without a solution, a run in the verified mode is a `PureRun`.** -/
theorem checkRun_none (hv : cfg.mode = .verified) {ds : List Declaration} {E E' : Env} :
    CheckRun cfg pins none ds E E' ↔ PureRun cfg.maxNatSize cfg.allowAxioms pins ds E E' := by
  have h : ∀ E d, checkRecord cfg pins none E d =
      checkDecl (.verified cfg.maxNatSize) (pureOps (.verified cfg.maxNatSize)) cfg.allowAxioms pins E d := by
    intro E d; unfold checkRecord; rw [CheckConfig.core_verified hv]; rfl
  constructor
  · intro r
    induction r with
    | nil => exact .nil _
    | cons hd _ ih => exact .cons ((h _ _).symm.trans hd) ih
  · intro r
    induction r with
    | nil => exact .nil _
    | cons hd _ ih => exact .cons ((h _ _).trans hd) ih

/-- **What the specification accepts without a solution.** -/
theorem checkDeclsPure_ok (hv : cfg.mode = .verified) {ds : List Declaration} {E : Env} :
    checkDeclsPure cfg pins ds = .ok E ↔
      PureRun cfg.maxNatSize cfg.allowAxioms pins ds Env.empty E ∧
        (cfg.allowAxioms = true → axiomBehind pins ds = none) := by
  unfold checkDeclsPure
  rw [checkDeclsPureWith_ok, ← checkRun_none hv]; rfl

end ConLeche
