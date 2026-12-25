module

public import ConLeche.Kernel.Checker
public import ConLeche.Kernel.Reads

@[expose] public section

/-!
# Nothing the checker computes with rests on a declared axiom

With `--allow-axioms` the checker accepts any axiom, and what it then shows of a declaration is
conditional on the axioms that declaration depends on.  The checker itself uses constants a
declaration does not mention: it computes `Nat.div` on literals because the certificates checked at
`Nat.div`'s definition say what `Nat.div` is.  Were a certificate proved from an axiom, every
declaration using the operation would rest on that axiom without mentioning it.

So such a run has one more check over its input (`checkAxiomRule`): **no constant the checker
computes with, and no constant its certificates read, depends on a non-standard axiom**.  Dependence
is what `#print axioms` follows, through the proofs of theorems.  All pin sets count, whichever one
matches, and so does a constant declared after the operation.  An input that fails it is declined.

The binary's version (`axiomRule`, `ConLeche/Cached/AxiomRule.lean`) reads each constant once;
it accepts what this one accepts (`axiomRule_iff`, `ConLeche/Verify/Cached/AxiomRuleC.lean`).
-/

namespace ConLeche

/-! ## Non-standard axioms -/

/-- **The built-in axioms**, which the checker accepts at their usual statements only, and the
placeholder `sorryAx`. -/
def builtinAxiomName (n : Name) : Bool :=
  n == propextName || n == choiceName || n == quotSoundName || n == sorryAxName ||
    n == trustCompilerName || n == ofReduceNatName || n == ofReduceBoolName

/-- **A non-standard axiom's name**: other than Lean's standard ones and the compiler-trust
family; `sorryAx` is one. -/
def nonStdAxiomName (n : Name) : Bool := !builtinAxiomName n || n == sorryAxName

/-- **A non-standard axiom's record.** -/
def nonStdAxiom : Declaration → Bool
  | .axiomDecl cv => nonStdAxiomName cv.name
  | _ => false

/-! ## The names the checker reads for itself -/

/-- What a pin set holds for `op`: its pin, its certificates and its type pins. -/
def certExprs (ps : NatOpPinSet) (op : Name) : List Expr :=
  let typePins (l : List (Name × Expr)) : List Expr := l.flatMap fun p => [.const p.1 [], p.2]
  if natDivModNames.contains op then
    divModDeclPin ps op :: divModCertProofs ps op ++ typePins (divModTypePins ps op)
  else if op = stringName then ps.stringPin :: ps.stringProofs ++ typePins ps.stringTypePins
  else if ofListGateNames.contains op then
    ps.ofListPin :: ofListProofsOf ps op ++ typePins (ofListTypePinsOf ps op)
  else []

/-- What the check at `op` looks up beside its pins. -/
def certFootprint (op : Name) : List Name :=
  if op = propextName then [eqName, iffName, iffIntroName, iffRecName]
  else if op = choiceName then [nonemptyName, nonemptyIntroName, nonemptyRecName]
  else if op = quotSoundName then [eqName]
  else if op = trustCompilerName then [trueName, trueIntroName]
  else pinFootprint op

/-- **The names the checker reads for `op`**, itself among them. -/
def certReads (pins : List NatOpPinSet) (op : Name) : List Name :=
  op :: certFootprint op ++ (pins.flatMap (certExprs · op)).flatMap Expr.needs

/-- **The names no axiom may stand behind**: the checker reads them for its own constants. -/
def certNames (pins : List NatOpPinSet) : List Name := builtinNames.flatMap (certReads pins)

/-! ## The check -/

/-- The declaration of `n` in the file `ds`: the first that declares it. -/
def declOf (ds : List Declaration) (n : Name) : Option Declaration :=
  ds.find? fun d => d.names.contains n

/-- What the declaration of `n` mentions. -/
def declReadsOf (ds : List Declaration) (n : Name) : List Name :=
  match declOf ds n with
  | some d => d.reads
  | none => []

/-- **The constants the names `ns` depend on in the file `ds`**, themselves among them. -/
def dependsOn (ds : List Declaration) (ns : List Name) : List Name :=
  closeNames (declReadsOf ds) (ds.flatMap Declaration.names).length ns

/-- **A non-standard axiom behind a constant the checker reads for itself**, if there is one. -/
def axiomBehind (pins : List NatOpPinSet) (ds : List Declaration) : Option Name :=
  (dependsOn ds (certNames pins)).find? fun n => (declOf ds n).any nonStdAxiom

/-- **The axioms' check**: no constant the checker computes with, and none its certificates read,
depends on a non-standard axiom. -/
def checkAxiomRule {m : Type → Type} [Monad m] [MonadExceptOf CheckError m]
    (pins : List NatOpPinSet) (ds : List Declaration) : m Unit :=
  match axiomBehind pins ds with
  | none => pure ()
  | some a => throw (.notImplemented s!"a constant the checker computes with or relies on depends on \
      the axiom {a}; --allow-axioms does not cover it")

end ConLeche
