module

public import ConLeche.Kernel.CheckDecl
public import ConLeche.Kernel.Justify

@[expose] public section

/-!
# The specification of the checker

`checkDeclsPure cfg pins ds` checks the declarations `ds` of a file, and `checkChallengePure` a
file whose axioms a solution justifies: every declaration in order (`checkRecord`), and, where the
configuration allows axioms, the axioms' check (`checkAxiomRule`).  Everything a verdict depends on,
once the input is read, is here and in what this calls.

The checker the binary runs (`Cached.checkDecls`, `Cached.checkChallenge`,
`ConLeche/Cached/Decls.lean`) is these functions over other data structures.
-/

namespace ConLeche

variable (cfg : CheckConfig) (pins : List NatOpPinSet)

/-- **One declaration's check**, with a solution or none.  One that offers a statement
(`justifiable`) is, where there is a solution, justified by it: its type is checked, and its
constant installed as an axiom.  Every other one takes its own check (`checkDecl`). -/
def checkRecord (S : Option Solution) (env : Env) (d : Declaration) : CheckM Env :=
  match S, justifiable d with
  | some S, some cv => do
    unless S.justifies env cv do
      throw (.invalid s!"{cv.name} is not justified by the solution")
    checkConstantVal (pureOps cfg.toCoreConfig) env cv
    unless basisNamesOk d do
      throw (basisNamesError d)
    pure ⟨.axiomInfo cv :: env.consts, env.tables⟩
  | _, _ => checkDecl cfg.toCoreConfig (pureOps cfg.toCoreConfig) (cfg.installs S) pins env d

/-- **The check of a file, with a solution's environment or none**: every declaration in order,
from the empty environment, then the axioms' check where axioms are allowed. -/
def checkDeclsPureWith (ds : List Declaration) (justify : Option Env) : CheckM Env := do
  let ds := sideRecords justify ds
  let env ← ds.foldlM (checkRecord cfg pins (solutionOf justify ds)) Env.empty
  if cfg.allowAxioms then checkAxiomRule pins ds
  pure env

/-- **The specification of the checker.** -/
def checkDeclsPure (ds : List Declaration) : CheckM Env := checkDeclsPureWith cfg pins ds none

/-- **The specification of the comparison**: the challenge `ds` checked with the environment of the
solution's declarations `dsS` justifying its axioms.  The solution itself is not checked here. -/
def checkChallengePure (dsS ds : List Declaration) : CheckM Env :=
  checkDeclsPureWith cfg pins ds (some (streamEnv dsS (allowAxioms := cfg.allowAxioms)))

/-- **An accepting run over declarations**, from any environment: a chain of accepting checks, with a
solution or none.  In the verified mode and without a solution it is a `PureRun`
(`checkRun_none`, `ConLeche/Verify/CheckDecls.lean`). -/
inductive CheckRun (S : Option Solution) : List Declaration → Env → Env → Prop where
  | nil (E : Env) : CheckRun S [] E E
  | cons {d : Declaration} {ds : List Declaration} {E E₁ E' : Env}
      (h : checkRecord cfg pins S E d = .ok E₁) (rest : CheckRun S ds E₁ E') :
      CheckRun S (d :: ds) E E'

end ConLeche
