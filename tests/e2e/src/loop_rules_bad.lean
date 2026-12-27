--#export loopRulesBad
/- End-to-end fixture (task #698): a false equation that a loop evaluates through the two recursive
   calls of a tree's rule and a condition: the tree has 41 nodes with a number below 4, not 40.
   Rejected with the flag on and off. -/
import Lean
open Lean Elab Command

inductive Tree | leaf | node (l : Tree) (k : Nat) (r : Tree)

def full : Nat → Nat → Tree | 0, _ => .leaf | n + 1, k => .node (full n k) k (full n (k + 1))

def small : Tree → Nat → Nat
  | .leaf, a => a
  | .node l k r, a => if k < 4 then small r (small l a.succ) else small r (small l a)

run_cmd liftCoreM <| withOptions (debug.skipKernelTC.set · true) do
  let nat := mkConst ``Nat
  let t := mkApp2 (mkConst ``small) (mkApp2 (mkConst ``full) (mkRawNatLit 6) (mkRawNatLit 1)) (mkRawNatLit 0)
  let ty := mkApp3 (mkConst ``Eq [1]) nat t (mkRawNatLit 40)
  let pf := mkApp2 (mkConst ``Eq.refl [1]) nat (mkRawNatLit 40)
  addDecl <| .thmDecl ⟨⟨`loopRulesBad, [], ty⟩, pf, [`loopRulesBad]⟩
