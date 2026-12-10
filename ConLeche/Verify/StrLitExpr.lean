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

/-! ## The old constructor form (task #662)

`strLitOfList s` is `String.ofList [Char.ofNat c₁, …]`: constants, applications and `Nat`
literals only. -/

/-- The old constructor form of a string literal has no free variables. -/
theorem strLitOfList_hasFvar (s : String) : (strLitOfList s).hasFvar = false := by
  unfold strLitOfList
  simp only [hasFvar, Bool.or_eq_false_iff, true_and]
  induction s.toList with
  | nil => simp [hasFvar]
  | cons c cs ih => simp [hasFvar, ih]

/-- The old constructor form of a string literal has no loose bound variables. -/
theorem strLitOfList_looseBVars (s : String) (k : Nat) :
    (strLitOfList s).looseBVarsBounded k = true := by
  unfold strLitOfList
  simp only [looseBVarsBounded]
  induction s.toList with
  | nil => simp [looseBVarsBounded]
  | cons c cs ih => simp [looseBVarsBounded, ih]

/-- The old constructor form of a string literal is well-scoped at every depth. -/
theorem strLitOfList_WScoped (d : Nat) (s : String) : WScoped d (strLitOfList s) :=
  WScoped.of_not_hasFvar (strLitOfList_hasFvar s)

/-- The old constructor form of a string literal has no free-variable leaves. -/
theorem strLitOfList_fvarLeaves (s : String) : (strLitOfList s).fvarLeaves = [] := by
  unfold strLitOfList
  simp only [fvarLeaves, List.nil_append]
  induction s.toList with
  | nil => simp [fvarLeaves]
  | cons c cs ih => simp [fvarLeaves, ih]

/-- The old constructor form of a string literal is invariant under depth-shifting. -/
theorem strLitOfList_shiftFrom (s : String) (p : Nat) :
    shiftFrom p (strLitOfList s) = strLitOfList s :=
  shiftFrom_eq_self_of_not_hasFvar (strLitOfList_hasFvar s)

end ConLeche
