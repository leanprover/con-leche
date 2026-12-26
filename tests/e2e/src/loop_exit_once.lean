--#export loopExitOnce
/- End-to-end fixture (task #696): many short loops whose exits hold a large term.

   `lp b 3` is a loop of three rounds that ends in `b`, a pair of `true` and a term over a large closed
   tree of `Nat.add`s.  The theorem is a conjunction of `(lp b 3).1 = true` for 2,048 different `b`, so
   there are 2,048 prefixes, and the rule for `Nat.zero` fires once at each.  Normalising a rule reads
   all of it, for the definitions that it calls: where that is done at the first firing, each loop
   reads the tree.

   The theorem is added with `addDecl` under `debug.skipKernelTC`. -/
import Lean
open Lean Elab Command

def lp (b : Bool × Nat) (n : Nat) : Bool × Nat :=
  Nat.rec (motive := fun _ => Bool × Nat) b (fun _ ih => ih) n

/-- A balanced tree over the sums `a + b`, for `64 * a + b` from `lo`, `2 ^ d` of them. -/
def tree (lo : Nat) : Nat → Expr
  | 0 => mkApp2 (.const ``Nat.add []) (mkRawNatLit (lo / 64)) (mkRawNatLit (lo % 64))
  | d + 1 => mkApp2 (.const ``Nat.add []) (tree lo d) (tree (lo + 2 ^ d) d)

/-- A balanced conjunction of the statements from `lo`, `2 ^ d` of them, with its proof. -/
def conj (stmt : Nat → Expr) (pf : Expr) (lo : Nat) : Nat → Expr × Expr
  | 0 => (stmt lo, pf)
  | d + 1 =>
    let (p, hp) := conj stmt pf lo d
    let (q, hq) := conj stmt pf (lo + 2 ^ d) d
    (mkAnd p q, mkApp4 (.const ``And.intro []) p q hp hq)

run_cmd liftTermElabM do
  let nat := Expr.const ``Nat []
  let bool := Expr.const ``Bool []
  let tt := Expr.const ``Bool.true []
  let big := tree 0 13
  let stmt k :=
    let b := mkApp4 (.const ``Prod.mk [0, 0]) bool nat tt (mkApp2 (.const ``Nat.add []) (mkRawNatLit k) big)
    mkApp3 (.const ``Eq [1]) bool (.proj ``Prod 0 (mkApp2 (.const ``lp []) b (mkRawNatLit 3))) tt
  let (t, v) := conj stmt (mkApp2 (.const ``Eq.refl [1]) bool tt) 0 11
  withOptions (debug.skipKernelTC.set · true) do
    addDecl (.thmDecl { name := `loopExitOnce, levelParams := [], type := t, value := v })
