--#export PropBox.opq_use
/- Task #669: a recursor's major premise gets structure η at an instance
   that is a proposition.  `PropBox.{u} (p : Prop) : Sort u` (one field
   `val : p`, so large elimination; added through the kernel, the
   structure command refuses a sort that may be `Prop`) is an η structure
   whose instance `PropBox.{0} True` is a proposition, as `PProd.{0,0}`
   is after lean4#17106.  `PropBox.rec` into `Nat` on a THEOREM-proved
   major (opaque) fires only through the rescue `PropBox.mk (h.1)`;
   the use-site theorem is added through the task #208 probe kit.
   Official (lean4 master, lean4#16595: `to_cnstr_when_structure` keyed on
   `hasEta` alone) 0; today 0, the target. -/
import Lean
open Lean Elab Command

namespace Probe
def probeAdd (d : Declaration) : CommandElabM Unit := do
  liftCoreM <| withOptions (debug.skipKernelTC.set · true) <| addDecl d
def c (n : Name) (ls : List Level := []) : Expr := mkConst n ls
def ap (f : Expr) (as : List Expr) : Expr := mkAppN f as.toArray
def eq (l : Level) (a b d : Expr) : Expr := ap (c ``Eq [l]) [a, b, d]
def rfl' (l : Level) (a b : Expr) : Expr := ap (c ``Eq.refl [l]) [a, b]
def thm (n : Name) (lps : List Name) (ty val : Expr) : Declaration :=
  .thmDecl { name := n, levelParams := lps, type := ty, value := val }
end Probe
open Probe

/-- `PropBox.{u} (p : Prop) : Sort u` with `mk (val : p)`, through the kernel. -/
elab "mk_box" : command => do
  let u := Level.param `u
  let ty := Expr.forallE `p (.sort .zero) (.sort u) .default
  let ctorTy := Expr.forallE `p (.sort .zero)
    (Expr.forallE `val (.bvar 0) (ap (c `PropBox [u]) [.bvar 1]) .default) .implicit
  liftCoreM <| addDecl (.inductDecl [`u] 1
    [{ name := `PropBox, type := ty, ctors := [{ name := `PropBox.mk, type := ctorTy }] }] false)
mk_box

theorem PropBox.opq : PropBox.{0} True := PropBox.mk trivial
noncomputable def PropBox.opq_elim : Nat :=
  PropBox.rec (motive := fun _ => Nat) (fun _ => Nat.zero) PropBox.opq

elab "mk_use" : command => do
  probeAdd (thm `PropBox.opq_use []
    (eq 1 (c ``Nat) (c `PropBox.opq_elim) (c ``Nat.zero))
    (rfl' 1 (c ``Nat) (c ``Nat.zero)))
mk_use
