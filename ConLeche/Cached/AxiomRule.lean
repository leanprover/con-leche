module

public import ConLeche.Cached.Justify
public import ConLeche.Cached.Config

@[expose] public section

/-!
# Nothing the checker computes with rests on a declared axiom

With `--allow-axioms` the checker accepts any axiom, and what it then shows of a declaration is
conditional on the axioms that declaration depends on.  The checker itself uses constants a
declaration does not mention: it computes `Nat.div` on literals because the certificates checked at
`Nat.div`'s definition say what `Nat.div` is.  Were a certificate proved from an axiom, every
declaration using the operation would rest on that axiom without mentioning it.

So such a run has one more check over its input (`axiomRule`): **no constant the checker computes
with, and no constant its certificates read, depends on a non-standard axiom**.  Dependence is what
`#print axioms` follows, through the proofs of theorems.  All pin sets count, whichever one matches,
and so does a constant declared after the operation.  An input that fails it is declined.

The check walks the constants from the names the certificates read (`certReads`), each one once.
It reads the input through a lookup, as a theorem's value of an `.olean` input is still in its file.
-/

namespace ConLeche.Cached

open ConLeche

/-! ## The names to start from -/

/-- The constants the checker computes with, and those it takes at their usual statements only: the
standard axioms and the quotients.  The check of each looks up constants its record need not
mention. -/
def certifiedNames : List Name :=
  natOpNames ++ natDivModNames ++ byteOpNames ++ ofListGateNames ++ reduceOpNames ++
    [stringName, propextName, choiceName, trustCompilerName, ofReduceNatName, ofReduceBoolName,
      quotName, quotMkName, quotLiftName, quotIndName, quotSoundName]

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
  op :: certFootprint op ++
    ((pins.flatMap (certExprs · op)).foldl NeedsSt.expr (({}, #[]) : NeedsSt)).2.toList

/-- **The names the checker reads for all of them.** -/
def certNames (pins : List NatOpPinSet) : List Name := certifiedNames.flatMap (certReads pins)

/-! ## The walk -/

/-- **A non-standard axiom's name**: other than Lean's standard ones and the compiler-trust
family; `sorryAx` is one. -/
def nonStdAxiomName (n : Name) : Bool := !builtinAxiomName n || n == sorryAxName

/-- **A non-standard axiom's record.** -/
def nonStdAxiom : Declaration → Bool
  | .axiomDecl cv => nonStdAxiomName cv.name
  | _ => false

/-- What a constant of an inductive block mentions. -/
def NeedsSt.record (x : NeedsSt) (ci : ConstantInfo) : NeedsSt :=
  let x := x.expr ci.toConstantVal.type
  match ci with
  | .indInfo _ caps => x.names caps.ctors
  | .recInfo _ _ _ _ rules => rules.foldl (fun x r => (x.expr r.rhs).names [r.ctor]) x
  | _ => x

/-- **What a record mentions** (`Declaration.mentions`), one memoized walk. -/
def declReads : Declaration → List Name
  | .axiomDecl cv | .quotDecl _ cv => (NeedsSt.expr ({}, #[]) cv.type).2.toList
  | .defnDecl cv v _ | .thmDecl cv v | .opaqueDecl cv v =>
    ((NeedsSt.expr ({}, #[]) cv.type).expr v).2.toList
  | .indDecl block _ => (block.foldl NeedsSt.record ({}, #[])).2.toList

/-- Each declared name's record, by position. -/
def declIndex (ds : Array Declaration) : Std.HashMap Name Nat :=
  (List.range ds.size).foldl (fun idx i =>
    match ds[i]? with
    | some d => d.names.foldl (·.insertIfNew · i) idx
    | none => idx) {}

/-- The decline: `op` rests on the axiom `a`. -/
def axiomRuleError (op a : Name) : CheckError :=
  .notImplemented s!"the checker computes with or relies on {op}, whose definition or certificates \
    depend on the axiom {a}; --allow-axioms does not cover it"

section Walk

variable {μ : Type → Type} [Monad μ] {σ : Type}

/-- **The walk**: every constant reached from `ns`, each read once (`S`: those read so far), none a
non-standard axiom.  `fetch` reads a record, `idx` says which one declares a name; a name nothing
declares is passed over.  `fuel` bounds the constants read, of which there are at most `idx.size`. -/
def axiomWalk (idx : Std.HashMap Name Nat)
    (fetch : σ → Nat → μ (σ × Except (CheckError × Nat) Declaration)) (op : Name) :
    Nat → List Name → σ → Std.HashSet Name →
      μ (σ × Except (CheckError × Nat) (Std.HashSet Name))
  | _, [], s, S => pure (s, .ok S)
  | fuel, n :: ns, s, S =>
    if S.contains n then axiomWalk idx fetch op fuel ns s S
    else match idx[n]? with
      | none => axiomWalk idx fetch op fuel ns s S
      | some i => match fuel with
        | 0 => pure (s, .error (.internal "the axioms' check read more constants than there are", i))
        | fuel + 1 => do
          match ← fetch s i with
          | (s, .error e) => pure (s, .error e)
          | (s, .ok d) =>
            if nonStdAxiom d then pure (s, .error (axiomRuleError op n, i))
            else axiomWalk idx fetch op fuel (declReads d ++ ns) s (S.insert n)
termination_by fuel ns => (fuel, ns)

/-- The walk from every name of `certifiedNames`. -/
def axiomRuleGo (idx : Std.HashMap Name Nat) (pins : List NatOpPinSet)
    (fetch : σ → Nat → μ (σ × Except (CheckError × Nat) Declaration)) :
    List Name → σ → Std.HashSet Name → μ (σ × Except (CheckError × Nat) Unit)
  | [], s, _ => pure (s, .ok ())
  | op :: ops, s, S => do
    match ← axiomWalk idx fetch op idx.size (certReads pins op) s S with
    | (s, .error e) => pure (s, .error e)
    | (s, .ok S) => axiomRuleGo idx pins fetch ops s S

end Walk

/-- **No constant the checker computes with, and none its certificates read, depends on a
non-standard axiom**; asked of a run that allows axioms.  The error carries the axiom's position. -/
def axiomRule (cfg : Config) (pins : List NatOpPinSet) (ds : Array Declaration) :
    Except (CheckError × Nat) Unit :=
  if cfg.allowAxioms then
    (axiomRuleGo (μ := Id) (declIndex ds) pins (fun u i => (u, match ds[i]? with
      | some d => .ok d
      | none => .error (.internal "the axioms' check: no such record", i))) certifiedNames () {}).run.2
  else .ok ()

end ConLeche.Cached
