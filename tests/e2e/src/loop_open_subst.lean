--#export loopOpenSubst
/- End-to-end fixture (task #695): a loop whose rule is normalised through a chain of definitions
   that share an open value.

   The rule of `go`'s loop calls `f28 (fun _ => .leaf i) r`, for the variables `i` and `r`, and each
   definition passes on a tree over its argument, twice, under one more binder.  Normalising the rule
   substitutes 28 times, each result among the values of the next substitution.  The last argument
   has a few hundred different subterms and 2^28 occurrences of them: where a substitution makes a
   copy of a value per occurrence, the check is exponential in the length of the chain.

   The theorem is added with `addDecl` under `debug.skipKernelTC`. -/
import Lean
open Lean Elab Command

inductive Tree where
  | leaf (n : Nat)
  | node (l r : Unit → Tree)

def f0 (_ : Unit → Tree) (r : Bool) : Bool := r
def f1 (a : Unit → Tree) (r : Bool) : Bool := f0 (fun _ => .node a a) r
def f2 (a : Unit → Tree) (r : Bool) : Bool := f1 (fun _ => .node a a) r
def f3 (a : Unit → Tree) (r : Bool) : Bool := f2 (fun _ => .node a a) r
def f4 (a : Unit → Tree) (r : Bool) : Bool := f3 (fun _ => .node a a) r
def f5 (a : Unit → Tree) (r : Bool) : Bool := f4 (fun _ => .node a a) r
def f6 (a : Unit → Tree) (r : Bool) : Bool := f5 (fun _ => .node a a) r
def f7 (a : Unit → Tree) (r : Bool) : Bool := f6 (fun _ => .node a a) r
def f8 (a : Unit → Tree) (r : Bool) : Bool := f7 (fun _ => .node a a) r
def f9 (a : Unit → Tree) (r : Bool) : Bool := f8 (fun _ => .node a a) r
def f10 (a : Unit → Tree) (r : Bool) : Bool := f9 (fun _ => .node a a) r
def f11 (a : Unit → Tree) (r : Bool) : Bool := f10 (fun _ => .node a a) r
def f12 (a : Unit → Tree) (r : Bool) : Bool := f11 (fun _ => .node a a) r
def f13 (a : Unit → Tree) (r : Bool) : Bool := f12 (fun _ => .node a a) r
def f14 (a : Unit → Tree) (r : Bool) : Bool := f13 (fun _ => .node a a) r
def f15 (a : Unit → Tree) (r : Bool) : Bool := f14 (fun _ => .node a a) r
def f16 (a : Unit → Tree) (r : Bool) : Bool := f15 (fun _ => .node a a) r
def f17 (a : Unit → Tree) (r : Bool) : Bool := f16 (fun _ => .node a a) r
def f18 (a : Unit → Tree) (r : Bool) : Bool := f17 (fun _ => .node a a) r
def f19 (a : Unit → Tree) (r : Bool) : Bool := f18 (fun _ => .node a a) r
def f20 (a : Unit → Tree) (r : Bool) : Bool := f19 (fun _ => .node a a) r
def f21 (a : Unit → Tree) (r : Bool) : Bool := f20 (fun _ => .node a a) r
def f22 (a : Unit → Tree) (r : Bool) : Bool := f21 (fun _ => .node a a) r
def f23 (a : Unit → Tree) (r : Bool) : Bool := f22 (fun _ => .node a a) r
def f24 (a : Unit → Tree) (r : Bool) : Bool := f23 (fun _ => .node a a) r
def f25 (a : Unit → Tree) (r : Bool) : Bool := f24 (fun _ => .node a a) r
def f26 (a : Unit → Tree) (r : Bool) : Bool := f25 (fun _ => .node a a) r
def f27 (a : Unit → Tree) (r : Bool) : Bool := f26 (fun _ => .node a a) r
def f28 (a : Unit → Tree) (r : Bool) : Bool := f27 (fun _ => .node a a) r

noncomputable def go (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i r => f28 (fun _ => .leaf i) r) n

run_cmd liftTermElabM do
  let v := mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``true [])
  let t := mkApp3 (.const ``Eq [1]) (.const ``Bool []) (.app (.const ``go []) (mkNatLit 1000)) (.const ``true [])
  withOptions (debug.skipKernelTC.set · true) do
    addDecl (.thmDecl { name := `loopOpenSubst, levelParams := [], type := t, value := v })
