module

public meta import Lean.Elab.Term

/-!
# `@[knot_inv name]`: knot-level corollaries of record-generic inversions

An inversion of a core body is stated once, over an arbitrary record `r`
(`h : inferBody r env d e = .ok t → facts about r.infer …`), because the
fixpoint-induction steps need it at an approximation of the knot.  Fixed-point
consumers want it at the knot itself.  `@[knot_inv name]` on the generic lemma
adds `name`, the same lemma with

* `r` instantiated to the knot record selected by the body in the hypothesis
  (`whnfCoreBody`/`whnfBody`/`inferBody`/`defeqBody` → `pureFns mode eager env`,
  `inferBodyIO` → `pureFnsIO mode eager env`; `mode`/`eager` are taken from the
  body's arguments where it has them, otherwise new implicit binders);
* the hypothesis read at the entry point (`whnfCore`, `whnf`, `inferTypeCore`,
  `isDefEqCore`, `inferTypeCoreIO`), transported along its `*_unfold` equation;
* the conclusion spelled with the entry points' names: every slot of the knot
  record (`(pureFns …).infer d e` ↦ `inferTypeCore … d e`, …) and `ensureSort`
  over it (`ensureSortCore`) — all definitional, so the statement is checked by
  the kernel against the instantiated generic lemma.

Elaboration-time only: nothing here is linked into the checker.
-/

public meta section

namespace ConLeche.KnotInv

open Lean Meta Elab

private def C (n : String) : Name := Name.mkSimple "ConLeche" ++ n.toName

/-- Read a knot-record slot application back as the named entry point. -/
private def renameSlots (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let args := e.getAppArgs
    let some fn := e.getAppFn.constName? | return .continue
    -- `@CoreFns.slot CheckM rc args…` with `rc` the knot record or its io view
    let knot? (rc : Expr) : Option (Bool × Expr × Expr × Expr) :=
      if rc.isAppOfArity (C "pureFns") 3 then
        some (false, rc.getArg! 0, rc.getArg! 1, rc.getArg! 2)
      else if rc.isAppOfArity (C "pureFnsIO") 3 then
        some (true, rc.getArg! 0, rc.getArg! 1, rc.getArg! 2)
      else none
    -- a helper over the knot record and its environment: its `…Pure` spelling
    if fn != C "ensureSort" then
      for i in [0:args.size] do
        if let some (false, mode, eager, env) := knot? args[i]! then
          if i + 1 < args.size && args[i+1]! == env then
            let pn := Name.str fn.getPrefix (fn.getString! ++ "Pure")
            if (← getEnv).contains pn then
              return .done (mkAppN (mkConst pn) (#[mode, eager, env] ++ args.extract (i + 2) args.size))
    if fn == C "ensureSort" && args.size ≥ 4 then
      -- @ensureSort m inst inst rc env d e
      let rc := args[args.size - 4]!
      if let some (_, mode, eager, env) := knot? rc then
        let rest := args.extract (args.size - 2) args.size
        return .done (mkAppN (mkConst (C "ensureSortCore")) (#[mode, eager, env] ++ rest))
      return .continue
    let slot? : Option String :=
      if fn == C "CoreFns.whnfCore" then some "whnfCore"
      else if fn == C "CoreFns.whnf" then some "whnf"
      else if fn == C "CoreFns.infer" then some "infer"
      else if fn == C "CoreFns.defeq" then some "defeq"
      else if fn == C "CoreFns.defeqE" then some "defeqE"
      else if fn == C "CoreFns.inferIO" then some "inferIO"
      else none
    let some slot := slot? | return .continue
    if args.size < 2 then return .continue
    let some (io, mode, eager, env) := knot? args[1]! | return .continue
    let rest := args.extract 2 args.size
    -- only applied slots: a slot passed as a function stays a projection
    if rest.isEmpty then return .continue
    let mk (n : String) (xs : Array Expr) := mkAppN (mkConst (C n)) xs
    match slot, io with
    | "whnfCore", _ =>
      -- slot order `c d e`, entry point order `d e c`
      if rest.size == 3 then
        return .done (mk "whnfCore" #[mode, eager, env, rest[1]!, rest[2]!, rest[0]!])
      return .continue
    | "whnf", _ => return .done (mk "whnf" (#[mode, eager, env] ++ rest))
    | "infer", false => return .done (mk "inferTypeCore" (#[mode, eager, env] ++ rest))
    | "infer", true => return .done (mk "inferTypeCoreIO" (#[mode, eager, env] ++ rest))
    | "defeq", _ => return .done (mk "isDefEqCore" (#[mode, eager, env] ++ rest))
    | "defeqE", _ => return .done (mk "isDefEqCore" (#[mode, mkConst ``Bool.true, env] ++ rest))
    | "inferIO", _ => return .done (mk "inferTypeIO" (#[mode, eager, env] ++ rest))
    | _, _ => return .continue)

/-- The entry point of a body application: `(record, entry-point app, unfold proof
of entry point = body over the knot record, mode, eager needed?)`. -/
private def bodyInfo (lhs : Expr) (r : Expr) (mode eager : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let args := lhs.getAppArgs
  let some fn := lhs.getAppFn.constName? | return none
  let last (k : Nat) := args.extract (args.size - k) args.size
  if fn == C "whnfCoreBody" then
    let a := last 6  -- mode r env c d e
    unless a[1]! == r do return none
    let (m, env, c, d, e) := (a[0]!, a[2]!, a[3]!, a[4]!, a[5]!)
    let rec_ := mkAppN (mkConst (C "pureFns")) #[m, eager, env]
    let knot := mkAppN (mkConst (C "whnfCore")) #[m, eager, env, d, e, c]
    let eq ← mkAppOptM (C "whnfCore_unfold") #[m, eager, env, d, e, c]
    return some (rec_, knot, eq)
  else if fn == C "whnfBody" then
    let a := last 4
    unless a[0]! == r do return none
    let rec_ := mkAppN (mkConst (C "pureFns")) #[mode, eager, a[1]!]
    let knot := mkAppN (mkConst (C "whnf")) #[mode, eager, a[1]!, a[2]!, a[3]!]
    let eq ← mkAppOptM (C "whnf_unfold") #[mode, eager, a[1]!, a[2]!, a[3]!]
    return some (rec_, knot, eq)
  else if fn == C "inferBody" then
    let a := last 4
    unless a[0]! == r do return none
    let rec_ := mkAppN (mkConst (C "pureFns")) #[mode, eager, a[1]!]
    let knot := mkAppN (mkConst (C "inferTypeCore")) #[mode, eager, a[1]!, a[2]!, a[3]!]
    let eq ← mkAppOptM (C "inferTypeCore_unfold") #[mode, eager, a[1]!, a[2]!, a[3]!]
    return some (rec_, knot, eq)
  else if fn == C "inferBodyIO" then
    let a := last 4
    unless a[0]! == r do return none
    let rec_ := mkAppN (mkConst (C "pureFnsIO")) #[mode, eager, a[1]!]
    let knot := mkAppN (mkConst (C "inferTypeCoreIO")) #[mode, eager, a[1]!, a[2]!, a[3]!]
    let eq ← mkAppOptM (C "inferTypeCoreIO_unfold") #[mode, eager, a[1]!, a[2]!, a[3]!]
    return some (rec_, knot, eq)
  else if fn == C "defeqBody" then
    let a := last 7  -- mode eager r env d a b
    unless a[2]! == r do return none
    let (m, eg, env) := (a[0]!, a[1]!, a[3]!)
    let rec_ := mkAppN (mkConst (C "pureFns")) #[m, eg, env]
    let knot := mkAppN (mkConst (C "isDefEqCore")) #[m, eg, env, a[4]!, a[5]!, a[6]!]
    let eq ← mkAppOptM (C "isDefEqCore_unfold") #[m, eg, env, a[4]!, a[5]!, a[6]!]
    return some (rec_, knot, eq)
  return none

def derive (gen target : Name) : TermElabM Unit := do
  let ci ← getConstInfo gen
  forallTelescope ci.type fun xs _ => do
    let some ri ← xs.findIdxM? (fun x => return (← inferType x).isAppOfArity (C "CoreFns") 1)
      | throwError "knot_inv: {gen} has no record binder `r : CoreFns CheckM`"
    let r := xs[ri]!
    withLocalDecl `mode .implicit (mkConst (C "CheckMode")) fun mode => do
    withLocalDecl `eager .implicit (mkConst ``Bool) fun eager => do
      -- the hypothesis: an equation whose left side is a body over `r`
      let mut found : Option (Nat × Expr × Expr × Expr × Expr) := none
      for x in xs, i in [0:xs.size] do
        let t ← whnfR (← inferType x)
        if t.isAppOfArity ``Eq 3 then
          if let some (rec_, knot, eq) ← bodyInfo (t.getArg! 1) r mode eager then
            found := some (i, t.getArg! 2, rec_, knot, eq); break
      let some (hi, rhs, rec_, knot, eq) := found
        | throwError "knot_inv: {gen} has no hypothesis `<body> r … = …`"
      let h := xs[hi]!
      for x in xs do
        if x != r && x != h && (← inferType x).containsFVar r.fvarId! then
          throwError "knot_inv: binder {x} of {gen} mentions the record"
      withLocalDecl ((← h.fvarId!.getDecl).userName) .default (← mkEq knot rhs) fun h' => do
        -- `body (knot record) … = rhs` from `entry point … = rhs`
        let hBody ← mkEqTrans (← mkEqSymm eq) h'
        let val := (mkAppN (mkConst gen (ci.levelParams.map mkLevelParam)) xs).replaceFVars
          #[r, h] #[rec_, hBody]
        let body ← renameSlots (← instantiateMVars (← inferType val))
        -- `mode`/`eager` only where the statement mentions them (an unused
        -- implicit binder could never be inferred at a use)
        let rest := (xs.eraseIdx! ri).map fun x => if x == h then h' else x
        let mentions (v : Expr) : MetaM Bool := do
          if body.containsFVar v.fvarId! || knot.containsFVar v.fvarId! then return true
          rest.anyM fun x => return (← inferType x).containsFVar v.fvarId!
        let useMode ← mentions mode
        let useEager ← mentions eager
        -- binder order `mode eager …`: `eager` right after a `mode` the
        -- generic lemma already has, else both in front
        let modeIdx? ← rest.findIdxM? fun x => return (← inferType x) == mkConst (C "CheckMode")
        let fvars := match modeIdx? with
          | some k =>
            (rest.extract 0 (k + 1)) ++ (if useEager then #[eager] else #[]) ++
              rest.extract (k + 1) rest.size
          | none =>
            (if useMode then #[mode] else #[]) ++ (if useEager then #[eager] else #[]) ++ rest
        let ty ← mkForallFVars fvars body
        let val ← mkLambdaFVars fvars val
        addDecl <| .thmDecl {
          name := target, levelParams := ci.levelParams, type := ty, value := val }
        addDocStringCore target s!"Knot-level form of `{gen}` (generated by `@[knot_inv]`)."

syntax (name := knotInv) "knot_inv " ident : attr

initialize registerBuiltinAttribute {
  name := `knotInv
  descr := "add the knot-level corollary of a record-generic inversion lemma"
  applicationTime := .afterTypeChecking
  add := fun declName stx _ => do
    let id := stx[1].getId
    let target := declName.getPrefix ++ id
    (derive declName target).run' {} |>.run'
}

end ConLeche.KnotInv
