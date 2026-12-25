module

public import ConLeche.Cached.Justify
public import ConLeche.Cached.AxiomRule

@[expose] public section

/-!
# The declaration fold

`checkDecls cfg pins ds` is the verified implementation: the pure fold the main theorem and
main corollary are stated about (`ConLeche/MainTheorem.lean`).  At each position it checks the
record (`checkDeclStepC`, from a fresh memo state: nothing but the index crosses from one record to
the next), and what the record adds to the index is a function of the record and of whether axioms
are allowed (`declConstants`, `declTables`, `ConLeche/Kernel/Install.lean`;
`checkDeclStepC_pushes`).

The binary's driver (`ConLeche/Driver/*`) builds the index of the whole stream first and runs the
checks in any order, each at the view of its position (`ConLeche/Cached/StreamIndex.lean`); that
every check passing is an accept of this fold is `checkDecls_of_jobs`
(`ConLeche/Verify/Cached/StreamIndex.lean`), so the driver's accept comes with the proof that
`checkDecls` accepts.

**The configuration and the pin list are parameters.**  `checkDecls` and `declStep` take the
checker's configuration (`Config`, `ConLeche/Cached/Config.lean`), and each record's fresh memo
state carries the settings the core reads (`CState.init`).  The pin list is the list of
`Nat.div`/`Nat.mod` pin variants the gate tries, right after the configuration (the mode, below
`declStep`).  The shipped checker runs at `natOpPinSets`, the variants this toolchain committed;
the main theorem and the main corollary are stated for every list, because nothing the model tier
consumes reads which list the matched variant came from, and at every configuration in the
verified mode that does not allow axioms.

Nothing here is `IO`.  A rejection carries the fold position of the declaration it names, so the
driver reports the declaration by indexing the record array it already holds.
-/

namespace ConLeche.Cached

open ConLeche

variable (cfg : Config)

/-- **One record of the fold**: the record's check from a fresh memo state.  The accumulator is
the position and the index; a failure is tagged with the position. -/
def declStep (pins : List NatOpPinSet) (J : Option SolutionC) (p : Nat × FEnv)
    (pd : Declaration) : Except (CheckError × Nat) (Nat × FEnv) :=
  match checkRecordC cfg.mode (cfg.installs J) pins J p.2 pd (.init cfg) with
  | .ok (fe', _) => .ok (p.1 + 1, fe')
  | .error e => .error (e, p.1)

/-- An accepting run of the fold: a chain of accepting `declStep`s. -/
inductive DeclsRun (pins : List NatOpPinSet) (J : Option SolutionC) :
    List Declaration → Nat × FEnv → Nat × FEnv → Prop where
  | nil (p : Nat × FEnv) : DeclsRun pins J [] p p
  | cons {pd : Declaration} {ds : List Declaration} {p p₁ p' : Nat × FEnv}
      (h : declStep cfg pins J p pd = .ok p₁)
      (rest : DeclsRun pins J ds p₁ p') :
      DeclsRun pins J (pd :: ds) p p'

/-- The accepting step's result, unfolded. -/
theorem declStep_ok {cfg : Config} {pins : List NatOpPinSet}
    {J : Option SolutionC} {p q : Nat × FEnv}
    {pd : Declaration} (h : declStep cfg pins J p pd = .ok q) :
    ∃ fe' s', q = (p.1 + 1, fe') ∧
      checkRecordC cfg.mode (cfg.installs J) pins J p.2 pd (.init cfg) = .ok (fe', s') := by
  unfold declStep at h
  cases hs : checkRecordC cfg.mode (cfg.installs J) pins J p.2 pd (.init cfg) with
  | error e => rw [hs] at h; exact nomatch h
  | ok r =>
    obtain ⟨fe', s₁⟩ := r
    rw [hs] at h
    simp only [Except.ok.injEq] at h
    exact ⟨fe', s₁, h.symm, rfl⟩

/-- **The declaration fold, with or without a solution** (the two checkers below).

`justify` is the solution's environment, if any.  With one, every record whose value uses a hole
(`sorryAx`) is read as the axiom of its statement (`sideRecordsC`), and an axiom other than the
built-in ones is accepted when the solution holds a constant of its name and statement,
everything the statement reads being the same constant in both (`checkRecordC`,
`ConLeche/Cached/Justify.lean`); every other record is checked as without one.

Where the configuration allows axioms, the records it accepts are asked for one more thing: that
nothing the checker computes with rests on a non-standard axiom (`axiomRule`,
`ConLeche/Cached/AxiomRule.lean`).

The records are the array the frontend produces (`Frontend.preparePrelude`); the proofs read the
fold as `ds.toList.foldlM` (`Array.foldlM_toList`), which is where `DeclsRun` lives.  The `× Nat` of
the error is the failure's position: here the record's position in the fold, in the frontend's half
of the same error type the input's line number (`ConLeche/Frontend/Export.lean`). -/
def checkDeclsWith (cfg : Config) (pins : List NatOpPinSet)
    (ds : Array Declaration) (justify : Option Env) : Except (CheckError × Nat) Env := do
  let p ← (sideRecordsC justify ds).foldlM
    (declStep cfg pins (solutionOfC justify (sideRecordsC justify ds)))
    (0, mkFEnv Env.empty)
  axiomRule cfg pins (sideRecordsC justify ds)
  pure p.2.env

/-- **The checker**: the declaration fold, every axiom other than the built-in ones declined,
unless the configuration allows axioms. -/
def checkDecls (cfg : Config) (pins : List NatOpPinSet)
    (ds : Array Declaration) : Except (CheckError × Nat) Env :=
  checkDeclsWith cfg pins ds none

/-- **A challenge checked with its axioms justified by a solution**: the fold over the
challenge's records `ds`, with the environment of the solution's records `dsS` justifying its
axioms (`checkDeclsWith`).  The solution itself is not checked here: the main theorem asks for
`checkDecls` on `dsS` too. -/
def checkChallenge (cfg : Config) (pins : List NatOpPinSet)
    (dsS ds : Array Declaration) : Except (CheckError × Nat) Env :=
  checkDeclsWith cfg pins ds (some (streamEnv dsS.toList (allowAxioms := cfg.allowAxioms)))

/-- An accepting run is an accepting `foldlM`. -/
theorem DeclsRun.foldlM {pins : List NatOpPinSet} {J : Option SolutionC}
    {ds : List Declaration} {p p' : Nat × FEnv}
    (h : DeclsRun cfg pins J ds p p') :
    ds.foldlM (declStep cfg pins J) p = .ok p' := by
  induction h with
  | nil p => rfl
  | cons hstep _ ih =>
    rw [List.foldlM_cons]
    simp only [Bind.bind, hstep, Except.bind]
    exact ih

/-- An accepting `foldlM` is an accepting run. -/
theorem DeclsRun.of_foldlM {pins : List NatOpPinSet} {J : Option SolutionC} :
    ∀ (ds : List Declaration) (p : Nat × FEnv) {p' : Nat × FEnv},
      ds.foldlM (declStep cfg pins J) p = .ok p' → DeclsRun cfg pins J ds p p'
  | [], p, p', h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .nil p
  | pd :: ds, p, p', h => by
    rw [List.foldlM_cons] at h
    simp only [Bind.bind] at h
    cases hstep : declStep cfg pins J p pd with
    | error e => simp only [hstep, Except.bind] at h; exact nomatch h
    | ok p₁ =>
      simp only [hstep, Except.bind] at h
      exact .cons hstep (DeclsRun.of_foldlM ds p₁ h)

/-- A run extends at its end by one accepting step. -/
theorem DeclsRun.snoc {pins : List NatOpPinSet} {J : Option SolutionC}
    {ds : List Declaration} {p p' p₁ : Nat × FEnv}
    (h : DeclsRun cfg pins J ds p p') {pd : Declaration}
    (hstep : declStep cfg pins J p' pd = .ok p₁) :
    DeclsRun cfg pins J (ds ++ [pd]) p p₁ := by
  induction h with
  | nil p => exact .cons hstep (.nil _)
  | cons h₀ _ ih => exact .cons h₀ (ih hstep)

/-- **Every accept of the fold is an accepting run from the empty index**, over the records the
fold checks (`sideRecordsC`: the input's, without a solution). -/
theorem checkDecls_run {pins : List NatOpPinSet} {ds : Array Declaration}
    {justify : Option Env} {env : Env}
    (h : checkDeclsWith cfg pins ds justify = .ok env) :
    ∃ n fe, DeclsRun cfg pins (solutionOfC justify (sideRecordsC justify ds)) (sideRecordsC justify ds).toList
      (0, mkFEnv Env.empty) (n, fe) ∧ axiomRule cfg pins (sideRecordsC justify ds) = .ok () ∧
      fe.env = env := by
  unfold checkDeclsWith at h
  rw [← Array.foldlM_toList] at h
  cases hrun : (sideRecordsC justify ds).toList.foldlM
      (declStep cfg pins (solutionOfC justify (sideRecordsC justify ds))) (0, mkFEnv Env.empty) with
  | error e => rw [hrun] at h; exact nomatch h
  | ok r =>
    obtain ⟨n, fe⟩ := r
    rw [hrun] at h
    cases hr : axiomRule cfg pins (sideRecordsC justify ds) with
    | error e => simp only [bind, Except.bind, hr] at h; exact nomatch h
    | ok u =>
      simp only [bind, Except.bind, hr] at h
      obtain rfl : fe.env = env := Except.ok.inj h
      exact ⟨n, fe, DeclsRun.of_foldlM cfg _ _ hrun, rfl, rfl⟩

/-- **An accepting run over records that pass the axioms' check is an accept.** -/
theorem checkDecls_of_run {pins : List NatOpPinSet} {ds : Array Declaration}
    {justify : Option Env} {n : Nat} {fe : FEnv}
    (h : DeclsRun cfg pins (solutionOfC justify (sideRecordsC justify ds)) (sideRecordsC justify ds).toList
      (0, mkFEnv Env.empty) (n, fe)) (hr : axiomRule cfg pins (sideRecordsC justify ds) = .ok ()) :
    checkDeclsWith cfg pins ds justify = .ok fe.env := by
  unfold checkDeclsWith
  rw [← Array.foldlM_toList, h.foldlM]
  simp only [bind, Except.bind, hr]
  rfl

end ConLeche.Cached
