module

public import ConLeche.Cached.ParsedC
public import ConLeche.Cached.Needs
public import ConLeche.Kernel.Justify

@[expose] public section

/-!
# Axioms justified by a solution, over the index

The solution's justification of an axiom (`ConLeche/Kernel/Justify.lean`) over the index
(`justifyWhy`): each shared name is compared once, constants and tables pointer-first, and the
input's blocks are a map (`recordMates`).  It answers with the reason where the solution does not
justify the axiom.  `checkRecordC` is `checkRecord` with it; without a solution it is
`checkDeclStepC`.
-/

namespace ConLeche.Cached

open ConLeche

/-! ## The records a run checks -/

/-- `sideRecord`, the hole found by the cached walk. -/
def sideRecordC : Declaration → Declaration
  | d@(.defnDecl cv v _) | d@(.thmDecl cv v) | d@(.opaqueDecl cv v) =>
    if !builtinAxiomName cv.name && Expr.mentionsAnyConstC [sorryAxName] v then .axiomDecl cv
    else d
  | d => d

/-- `sideRecords`, over the frontend's array. -/
def sideRecordsC : Option Env → Array Declaration → Array Declaration
  | none, ds => ds
  | some _, ds => ds.map sideRecordC

/-! ## The comparison -/

/-- `sameStatement`: the solution's statement is the one renamed, as it is checked, so its level
parameters are all among its names, and the renaming reads it whole. -/
def sameStatementC (cv cv' : ConstantVal) : Bool :=
  if cv.levelParams == cv'.levelParams then cv.beqP cv'
  else levelsRenaming cv.levelParams cv'.levelParams && (cv'.atLpsC cv.levelParams).beqP cv

/-- A projection table, pointer-first. -/
def _root_.ConLeche.ProjTable.beqP (a b : ProjTable) : Bool :=
  a.structName == b.structName && a.levelParams == b.levelParams &&
    a.numParams == b.numParams && a.ctor == b.ctor && a.numFields == b.numFields &&
    a.bodies == b.bodies

/-- Two lookups' tables, pointer-first. -/
def tableBeqP : Option ProjTable → Option ProjTable → Bool
  | none, none => true
  | some a, some b => a.beqP b
  | _, _ => false

/-- `copyOf`, pointer-first. -/
def copyOfC (ci' ci : ConstantInfo) : Bool :=
  let ps := ci.toConstantVal.levelParams
  if ps == ci'.toConstantVal.levelParams then ci.beqP ci'
  else ci'.isStmtKind && !reservedBasisNames.contains ci'.toConstantVal.name &&
    levelsRenaming ci'.toConstantVal.levelParams ps && (ci'.atLpsC ps).beqP ci

/-- `refines`, pointer-first. -/
def refinesC (ci ci' : ConstantInfo) : Bool :=
  copyOfC ci' ci ||
    match ci with
    | .axiomInfo _ => ci'.isStmtKind && !reduceOpNames.contains ci'.toConstantVal.name &&
      copyOfC (.axiomInfo ci'.toConstantVal) ci
    | _ => false

/-- **The solution, as the justification reads it** (`Solution`): its index, and the input's record
mates (`recordMates`). -/
structure SolutionC where
  idx : FEnv
  mates : Std.HashMap Name (Array Name)

/-- **The input's record mates**: each name an inductive block declares, mapped to the names of
every block that declares it. -/
def recordMates (ds : Array Declaration) : Std.HashMap Name (Array Name) :=
  ds.foldl (fun m d => match d with
    | .indDecl block _ =>
      let ns := (block.map (·.name)).toArray
      block.foldl (fun m b => m.insert b.name (m.getD b.name #[] ++ ns)) m
    | _ => m) {}

/-- **The solution a fold over `ds` reads**: the solution's environment indexed, with the input's record mates. -/
def solutionOfC (justify : Option Env) (ds : Array Declaration) : Option SolutionC :=
  justify.map fun e => ⟨mkFEnv e, recordMates ds⟩

/-- `Solution.entryNeeds`, by the memoized walk. -/
def entryNeedsC (mates : Std.HashMap Name (Array Name)) (findT : Name → Option ProjTable)
    (ci : ConstantInfo) : Array Name :=
  let x := NeedsSt.const ({}, #[]) ci
  let x := match ci with
    | .indInfo _ caps => x.names (caps.ctors ++ caps.all.map (fun m : Name => m.str "rec"))
    | _ => x
  let x := x.names (mates.getD ci.toConstantVal.name #[]).toList
  match findT ci.toConstantVal.name with
  | some t => (x.table t).2
  | none => x.2

/-- **The cone walk**: every name of `work`, and everything it reads, is the same constant in
the input's index (its lookups `find`, `findT`) and the solution's `J` (`refinesC`, the same
table); `none`, or the first name that is not.  Each name is compared once (`seen`); `fuel`
bounds the names compared, and the solution's name count bounds those (every compared name is
the solution's). -/
def coneGo (J : SolutionC) (find : Name → Option ConstantInfo) (findT : Name → Option ProjTable)
    (fuel : Nat) (seen : Std.HashSet Name) (work : List Name) : Option Name :=
  match work with
  | [] => none
  | n :: work =>
    if seen.contains n then coneGo J find findT fuel seen work
    else match fuel with
      | 0 => some n
      | fuel + 1 =>
        match find n, J.idx.find? n with
        | some ci, some ci' =>
          if refinesC ci ci' && tableBeqP (findT n) (J.idx.findTable? n) then
            coneGo J find findT fuel (seen.insert n) ((entryNeedsC J.mates findT ci).toList ++ work)
          else some n
        | _, _ => some n
termination_by (fuel, work.length)

/-- **Is the statement `cv` justified by the solution `J`** (`Solution.justifies`), at the input's
index `fe`: `none`, or why not. -/
def justifyWhy (J : SolutionC) (fe : FEnv) (cv : ConstantVal) : Option String :=
  match J.idx.find? cv.name with
  | none => some s!"the solution has no constant {cv.name}"
  | some cS =>
    if !sameStatementC cv cS.toConstantVal then
      some s!"the solution's {cv.name} has another type"
    else
      match coneGo J fe.find? fe.findTable? (J.idx.idx.size + 1) {} (needsGo {} #[] cv.type).2.toList with
      | none => none
      | some n => some s!"its type reads {n}, which the solution does not declare alike"

/-! ## The check of one record, with a solution -/

/-- **The check of one record** (`checkRecord`), with a solution's index `J` or none.
`allowAxioms` frees no axiom a solution must justify. -/
def checkRecordC (mode : CheckMode) (allowAxioms : Bool) (pins : List NatOpPinSet)
    (J : Option SolutionC) (fe : FEnv) (pd : Declaration) : CheckCM FEnv :=
  match J, justifiable pd with
  | some J, some cv => do
    flushC
    if let some why := justifyWhy J fe cv then
      throw (.invalid s!"{declCLabel pd} is not justified by the solution: {why}")
    checkConstantValC mode fe cv
    unless basisNamesOk pd do
      throw (basisNamesError pd)
    pure (fe.push (.axiomInfo cv))
  | _, _ => checkDeclStepC mode allowAxioms pins fe pd

end ConLeche.Cached
