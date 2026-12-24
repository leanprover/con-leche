--#export loopBad
/- End-to-end fixture (task #682): a false equation a loop evaluates: `sumTo 100 3` is 4953,
   not 4952.  Rejected with the flag on and off. -/
import Lean
open Lean Elab Command

def sumTo : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => sumTo n (a + n)

run_cmd liftCoreM <| withOptions (debug.skipKernelTC.set · true) do
  let nat := mkConst ``Nat
  let sum := mkApp2 (mkConst ``sumTo) (mkRawNatLit 100) (mkRawNatLit 3)
  let ty := mkApp3 (mkConst ``Eq [1]) nat sum (mkRawNatLit 4952)
  let pf := mkApp2 (mkConst ``Eq.refl [1]) nat (mkRawNatLit 4952)
  addDecl <| .thmDecl ⟨⟨`loopBad, [], ty⟩, pf, [`loopBad]⟩
