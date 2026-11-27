module

public meta import Lean.Elab.Tactic.Monotonicity
public meta import Lean.Elab.PreDefinition.Structural.Eqns
public meta import Lean.Elab.Term

/-!
# `@[record_monotone]`: derived monotonicity lemmas for monad-polymorphic bodies

For a definition `f {m} [Monad m] [MonadExceptOf CheckError m] (xs…)`, the
attribute states and proves, at `m := CheckM`,

    theorem f.record_monotone {γ} [PartialOrder γ] (xs…) :
      monotone (fun x => f xs[p ↦ p x])

where every explicit parameter `p : T` whose type mentions `CheckM` (the core
record, a callback) is lifted to `p : γ → T` with a hypothesis: `monotone p`
for a non-function `T`, `∀ ys, monotone (fun x => p x ys)` for a function
type.  The proof unfolds `f` (under an induction on the structural recursion
argument, if there is one) and runs `monotonicity` together with the
hypotheses.  The theorem is registered `@[partial_fixpoint_monotone]`, so a
`partial_fixpoint` whose body calls `f` discharges its monotonicity
automatically, as do later `@[record_monotone]` proofs.

Elaboration-time only: nothing here is linked into the checker.
-/

public meta section

namespace ConLeche.RecordMono

open Lean Meta Elab
open scoped Lean.Order

/-- The monad the lemmas are stated at. -/
def monadName : Name := `ConLeche.CheckM

private def mentionsMonad (e : Expr) : Bool :=
  (e.find? (·.isConstOf monadName)).isSome

/-- Instantiate the leading implicit monad binder and instance binders. -/
private partial def instPrefix (e ty : Expr) : MetaM (Expr × Expr) := do
  match ty with
  | .forallE _ d b bi =>
    if bi.isInstImplicit then
      let inst ← synthInstance d
      instPrefix (mkApp e inst) (b.instantiate1 inst)
    else if !bi.isExplicit then
      if ← isDefEq d (← mkArrow (mkSort Level.one) (mkSort Level.one)) then
        let m ← mkConstWithFreshMVarLevels monadName
        unless ← isDefEq d (← inferType m) do
          throwError "record_monotone: monad binder of unexpected type {d}"
        let m ← instantiateMVars m
        instPrefix (mkApp e m) (b.instantiate1 m)
      else
        throwError "record_monotone: unexpected implicit binder of type {d}"
    else return (e, ty)
  | _ => return (e, ty)

/-- Number of leading non-explicit binders (to translate `recArgPos`). -/
private def numPrefix (ty : Expr) : Nat := go ty 0
where go : Expr → Nat → Nat
  | .forallE _ _ b bi, n => if bi.isExplicit then n else go b (n + 1)
  | _, n => n

def tac (declName : Name) (names : Array Ident) (recArg? : Option (Ident × Array Ident)) :
    MetaM Syntax := do
  let f := mkIdent declName
  let loop ← `(tactic| repeat' (first | monotonicity | assumption | apply_assumption |
      (injections <;> subst_vars <;> apply_assumption)))
  let body ← `(tactic| (unfold $f:ident; $loop:tactic))
  match recArg? with
  | none => `(tactic| (intro $names*; $body:tactic))
  | some (n, gen) =>
    if gen.isEmpty then
      `(tactic| (intro $names*; induction $n:ident <;> $body:tactic))
    else
      `(tactic| (intro $names*; induction $n:ident generalizing $gen* <;> $body:tactic))

def derive (declName : Name) : TermElabM Name := do
  let ci ← getConstInfo declName
  let u ← mkFreshUserName `u
  let lvl := mkLevelParam u
  let (f0, ty) ← instPrefix (mkConst declName (ci.levelParams.map mkLevelParam)) ci.type
  let recPos? := (Structural.eqnInfoExt.find? (← getEnv) declName).map
    (·.recArgPos - numPrefix ci.type)
  forallTelescope ty fun xs _ => do
  withLocalDeclD `γ (mkSort lvl) fun γ => do
  withLocalDecl `inst .instImplicit (← mkAppM ``Lean.Order.PartialOrder #[γ]) fun inst => do
    -- which parameters are lifted, and the kept ones (for `generalizing`)
    let mut lifted : Array (Option Expr) := #[]
    let mut kept : Array (Nat × Ident) := #[]
    for x in xs, i in [0:xs.size] do
      let xty ← inferType x
      if mentionsMonad xty then
        lifted := lifted.push (some xty)
      else
        lifted := lifted.push none
        kept := kept.push (i, mkIdent (Name.mkSimple s!"a{i}"))
    -- build the statement with fresh fvars for the lifted parameters
    let rec build (i : Nat) (args : Array Expr) (acc : Array Expr) (accNames : Array Ident) :
        MetaM (Expr × Array Ident) := do
      if h : i < xs.size then
        let x := xs[i]
        let nm := Name.mkSimple s!"a{i}"
        match lifted[i]! with
        | none =>
          withLocalDeclD nm (← inferType x) fun y =>
            build (i + 1) (args.push y) (acc.push y) (accNames.push (mkIdent nm))
        | some xty =>
          withLocalDeclD nm (← mkArrow γ xty) fun p => do
            let hyp ← forallTelescope xty fun ys _ => do
              if ys.isEmpty then mkAppM ``Lean.Order.monotone #[p]
              else
                let lam ← withLocalDeclD `x γ fun g => do mkLambdaFVars #[g] (mkAppN (.app p g) ys)
                mkForallFVars ys (← mkAppM ``Lean.Order.monotone #[lam])
            let hnm := Name.mkSimple s!"h{i}"
            withLocalDeclD hnm hyp fun h =>
              build (i + 1) (args.push p) ((acc.push p).push h)
                ((accNames.push (mkIdent nm)).push (mkIdent hnm))
      else
        let concl ← withLocalDeclD `x γ fun g => do
          let callArgs := args.mapIdx fun j a => if lifted[j]!.isSome then mkApp a g else a
          mkAppM ``Lean.Order.monotone #[← mkLambdaFVars #[g] (mkAppN f0 callArgs)]
        return (← mkForallFVars acc concl, accNames)
    let (stmt, argNames) ← build 0 #[] #[] #[]
    let stmt ← mkForallFVars #[γ, inst] stmt
    let recArg? := recPos?.map fun p =>
      (mkIdent (Name.mkSimple s!"a{p}"), (kept.filter (·.1 != p)).map (·.2))
    let tacStx ← tac declName (#[mkIdent `γ, mkIdent `inst] ++ argNames) recArg?
    let mvar ← mkFreshExprMVar stmt
    Term.runTactic mvar.mvarId! tacStx .term
    let pf ← instantiateMVars mvar
    let thmName := declName ++ `record_monotone
    addDecl <| .thmDecl {
      name := thmName, levelParams := u :: ci.levelParams,
      type := ← instantiateMVars stmt, value := pf }
    return thmName

initialize registerBuiltinAttribute {
  name := `record_monotone
  descr := "derive and register a monotonicity lemma for a body over the core record"
  applicationTime := .afterCompilation
  add := fun declName _ _ => do
    let thm ← (derive declName).run' {} |>.run'
    Attribute.add thm `partial_fixpoint_monotone .missing .global
}

end ConLeche.RecordMono
