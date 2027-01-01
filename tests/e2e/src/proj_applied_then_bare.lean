--#export applied_then_bare applied_then_bare_ctor
/- End-to-end fixture (task #702): an applied projection, `inst.f x`, whose field is a bare PRIMITIVE
   projection `(S x).1` of a structure that does not finish evaluating, a fold over `2^40` elements.
   Resolving `inst` is cheap and needed; evaluating `S` is neither: `S u` and `S ()` are equal by their
   arguments.  So the full `whnfCore` after an unfolding is for `inst.f` alone, not for the application
   (`whnfCoreDelta`).  (Written `(S x).re`, the field is the projection function's application, a
   definition, where `whnfCore` stops by itself.)
   * `applied_then_bare`: the instance is a definition, which the cheap `whnfCore` does not unfold.  An
     improvement: before the task con-leche put the whole application through the full `whnfCore` next
     and did not finish, as the official kernel does not (v4.29.1, v4.37.0).
   * `applied_then_bare_ctor`: the structure is a constructor application as it stands, so the cheap mode
     gets through, in the official kernel too.
   The declarations are added without Lean's kernel check, which does not finish.  con-leche accepts, at
   once (the target verdict). -/
import Lean
open Lean

structure C where
  re : Nat
  im : Nat

class Op where
  f : Unit → Nat

def u : Unit := ()
noncomputable def S (_ : Unit) : C := (List.range 1099511627776).foldr (fun i acc => ⟨Nat.add i acc.re, 0⟩) ⟨0, 0⟩

/-- `⟨fun x => (S x).1⟩` -/
def opE : Expr := .app (.const ``Op.mk []) (.lam `x (.const ``Unit []) (.proj ``C 0 (.app (.const ``S []) (.bvar 0))) .default)

set_option debug.skipKernelTC true in
run_cmd Elab.Command.liftCoreM do
  addDecl (← mkDefinitionValInferringUnsafe `inst [] (.const ``Op []) opE .abbrev |> (Declaration.defnDecl <$> ·))
  let thm (n : Name) (i : Expr) : CoreM Unit := do
    let nat := .const ``Nat []
    let l := mkApp2 (.const ``Op.f []) i (.const ``u [])
    let r := mkApp2 (.const ``Op.f []) i (.const ``Unit.unit [])
    let ty := mkApp3 (.const ``Eq [1]) nat l r
    let val := mkApp2 (.const ``Eq.refl [1]) nat l
    addDecl (.thmDecl { name := n
                        levelParams := []
                        type := ty
                        value := val })
  thm `applied_then_bare (.const `inst [])
  thm `applied_then_bare_ctor opE
