module

public import ConLeche.Kernel.Core
public import ConLeche.Verify.Shift

public section

/-!
# Syntactic facts about the string-literal constructor form

`strLitToConstructor s` is `String.ofByteArray b"…" (.proj String 1 s)` (lean4#16917): constants,
applications, a projection and literals only — no free variables, no loose bound variables.
-/

namespace ConLeche

open Expr

/-- The constructor form of a string literal has no free variables. -/
theorem strLitToConstructor_hasFvar (s : String) :
    (strLitToConstructor s).hasFvar = false := rfl

/-- The constructor form of a string literal has no loose bound
variables. -/
theorem strLitToConstructor_looseBVars (s : String) (k : Nat) :
    (strLitToConstructor s).looseBVarsBounded k = true := by
  simp [strLitToConstructor, looseBVarsBounded]

/-- The constructor form of a string literal is well-scoped at every
depth. -/
theorem strLitToConstructor_WScoped (s : String) (d : Nat) :
    WScoped d (strLitToConstructor s) :=
  WScoped.of_not_hasFvar (strLitToConstructor_hasFvar s)

/-- The constructor form of a string literal has no free-variable
leaves. -/
theorem strLitToConstructor_fvarLeaves (s : String) :
    (strLitToConstructor s).fvarLeaves = [] := by
  simp [strLitToConstructor, fvarLeaves]

/-- The constructor form of a string literal is invariant under
depth-shifting (it is closed). -/
theorem strLitToConstructor_shiftFrom (s : String) (p : Nat) :
    shiftFrom p (strLitToConstructor s) = strLitToConstructor s :=
  shiftFrom_eq_self_of_not_hasFvar (strLitToConstructor_hasFvar s)

end ConLeche
