module

public import ConLeche.Kernel.AxiomRule
public import ConLeche.Cached.Needs
public import ConLeche.Cached.Config

@[expose] public section

/-!
# The axioms' check, each constant read once

`axiomRule` is `checkAxiomRule` (`ConLeche/Kernel/AxiomRule.lean`): no constant the checker computes
with, and none its certificates read, depends on a non-standard axiom.  It walks the constants
from the names the certificates read (`certReadsC`), with a set of those read so far.  It reads the
input through a lookup, as a theorem's value of an `.olean` input is still in its file.
-/

namespace ConLeche.Cached

open ConLeche

/-- `certReads`, by the memoized walk. -/
def certReadsC (pins : List NatOpPinSet) (op : Name) : List Name :=
  op :: certFootprint op ++
    ((pins.flatMap (certExprs · op)).foldl NeedsSt.expr (({}, #[]) : NeedsSt)).2.toList

/-! ## The walk -/

/-- `ConstantInfo.reads`. -/
def NeedsSt.record (x : NeedsSt) (ci : ConstantInfo) : NeedsSt :=
  let x := x.expr ci.toConstantVal.type
  match ci with
  | .recInfo _ _ _ _ rules => rules.foldl (fun x r => (x.expr r.rhs).names [r.ctor]) x
  | _ => x

/-- `sorryAx`'s declaration. -/
def declaresSorry : Declaration → Bool
  | .axiomDecl cv => cv.name == sorryAxName
  | _ => false

/-- **What a record mentions** (`Declaration.reads`), one memoized walk. -/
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

/-- The walk from every name of `builtinNames`. -/
def axiomRuleGo (idx : Std.HashMap Name Nat) (pins : List NatOpPinSet)
    (fetch : σ → Nat → μ (σ × Except (CheckError × Nat) Declaration)) :
    List Name → σ → Std.HashSet Name → μ (σ × Except (CheckError × Nat) Unit)
  | [], s, _ => pure (s, .ok ())
  | op :: ops, s, S => do
    match ← axiomWalk idx fetch op idx.size (certReadsC pins op) s S with
    | (s, .error e) => pure (s, .error e)
    | (s, .ok S) => axiomRuleGo idx pins fetch ops s S

end Walk

/-- **The axioms' check** (`checkAxiomRule`), of a run that allows axioms.  The error carries the
axiom's position. -/
def axiomRule (cfg : Config) (pins : List NatOpPinSet) (ds : Array Declaration) :
    Except (CheckError × Nat) Unit :=
  if cfg.allowAxioms then
    (axiomRuleGo (μ := Id) (declIndex ds) pins (fun u i => (u, match ds[i]? with
      | some d => .ok d
      | none => .error (.internal "the axioms' check: no such record", i))) builtinNames () {}).run.2
  else .ok ()

end ConLeche.Cached
