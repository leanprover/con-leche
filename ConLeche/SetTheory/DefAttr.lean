module

public meta import Lean

/-!
# The `@[fo_def]` attribute and persistent rule table

Kept in its own tiny module (mirroring `ConLeche/Verify/Cached/GrindAttr.lean`)
so that `ConLeche/SetTheory/DefTactic.lean` and every downstream proof module
can immediately use `attribute [fo_def] ...` and `@[fo_def] theorem ...`.

All `Lean.*` imports are `meta import` only.
-/

public meta section

namespace ConLeche.SetTheory.DefTactic

open Lean Meta

inductive RuleKind where
  | defFun
  | defRel
  | defFrame
  | defList
  | wrapper
  deriving BEq, Repr, Inhabited

structure FoDefEntry where
  declName : Name
  kind : RuleKind
  headConst : Name
  deriving BEq, Repr, Inhabited

structure FoDefState where
  funRules : Std.HashMap Name (Array Name) := {}
  relRules : Std.HashMap Name (Array Name) := {}
  frameRules : Std.HashMap Name (Array Name) := {}
  listRules : Std.HashMap Name (Array Name) := {}
  wrapRules : Std.HashMap Name (Array Name) := {}
  deriving Inhabited

private def addRule (m : Std.HashMap Name (Array Name)) (k : Name) (v : Name) :
    Std.HashMap Name (Array Name) :=
  let arr := m.getD k #[]
  if arr.contains v then m else m.insert k (arr.push v)

def FoDefState.insert (s : FoDefState) (e : FoDefEntry) : FoDefState :=
  match e.kind with
  | .defFun => { s with funRules := addRule s.funRules e.headConst e.declName }
  | .defRel => { s with relRules := addRule s.relRules e.headConst e.declName }
  | .defFrame => { s with frameRules := addRule s.frameRules e.headConst e.declName }
  | .defList => { s with listRules := addRule s.listRules e.headConst e.declName }
  | .wrapper => { s with wrapRules := addRule s.wrapRules e.headConst e.declName }

initialize foDefExt : SimpleScopedEnvExtension FoDefEntry FoDefState ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s e => s.insert e
    exportEntry? := fun _ e =>
      if isPrivateName e.declName then
        { exported := none, server := some e, «private» := some e }
      else
        OLeanEntries.uniform (some e)
  }

/-- Strip outer `mdata` and perform head beta reduction. -/
partial def cleanHead (e : Expr) : Expr :=
  let e := e.consumeMData
  let e' := e.headBeta
  if e' != e then cleanHead e' else e

/-- Classify a `DefFun` / `DefRel` / `DefFrame` / `DefList` / wrapper theorem type into `(RuleKind, headConst)`. -/
def classifyRuleType (ty : Expr) : MetaM (Option (RuleKind × Name)) := do
  let headOfLam (f : Expr) : MetaM (Option Name) :=
    lambdaTelescope f fun _ body => return (cleanHead body).getAppFn.constName?
  forallTelescopeReducing ty fun _ body => do
    let body ← whnfR body
    let some c := body.getAppFn.constName? | return none
    let args := body.getAppArgs
    if c == `ConLeche.SetTheory.DefFun && args.size ≥ 4 then
      return (← headOfLam args[3]!).map (.defFun, ·)
    else if c == `ConLeche.SetTheory.DefRel && args.size ≥ 4 then
      return (← headOfLam args[3]!).map (.defRel, ·)
    else if c == `ConLeche.SetTheory.DefFunCtx && args.size ≥ 5 then
      return (← headOfLam args[4]!).map (.defFun, ·)
    else if c == `ConLeche.SetTheory.DefRelCtx && args.size ≥ 5 then
      return (← headOfLam args[4]!).map (.defRel, ·)
    else if c == `ConLeche.SetTheory.DefFrame && args.size ≥ 4 then
      return (← headOfLam args[3]!).map (.defFrame, ·)
    else if c == `ConLeche.SetTheory.DefList && args.size ≥ 5 then
      return (← headOfLam args[4]!).map (.defList, ·)
    else if c == `ConLeche.SetTheory.HasImage
         || c == `ConLeche.SetTheory.HasSep
         || c == `ConLeche.SetTheory.HasGraph
         || c == `ConLeche.SetTheory.HasSigmaPairs
         || c == `ConLeche.SetTheory.DefFunOn
         || c == `ConLeche.SetTheory.DefPredOn
         || c == `ConLeche.SetTheory.Tower.DefTeleS
         || c == `ConLeche.SetTheory.Tower.DefListFun
         || c == `ConLeche.SetTheory.Tower.DefListTeleS then
      return some (.wrapper, c)
    else
      return none

initialize
  registerBuiltinAttribute {
    name := `fo_def
    descr := "Register a first-order definability closure lemma for the `fo_def` tactic."
    add := fun decl _ kind => do
      let info ← getConstInfo decl
      let res ← MetaM.run' (classifyRuleType info.type)
      let some (rkind, headConst) := res
        | throwError "@[fo_def] expects a lemma concluding `DefFun`, `DefRel`, `DefFrame`, `DefList`, or `Has*` with a constant head, got:\n{info.type}"
      foDefExt.add { declName := decl, kind := rkind, headConst } kind
  }

end ConLeche.SetTheory.DefTactic

end
