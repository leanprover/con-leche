module

public import ConLeche.Kernel.Core
public import ConLeche.Verify.Shift

public section

/-!
# Syntactic facts about the byte-array-literal constructor form

`byteLitToConstructor` (lean4#16917) produces a *closed* expression
(constants, applications and `Nat` literals only), like
`strLitToConstructor` (`ConLeche/Verify/StrLitExpr.lean`).  This module
exposes its byte list as a structural recursion (`byteLitList`) and
states the closedness facts.
-/

namespace ConLeche

open Expr

/-- The byte-list part of `byteLitToConstructor`, as a standalone
recursion (the kernel function folds; this is its unfolding). -/
@[expose] def byteLitList : List UInt8 → Expr
  | [] => .app (.const listNilName [.zero]) (.const uint8Name [])
  | x :: xs =>
    .app (.app (.app (.const listConsName [.zero]) (.const uint8Name []))
      (.app (.const uint8OfNatName []) (.lit (.natVal x.toNat))))
      (byteLitList xs)

private theorem byteLitList_foldr : ∀ xs : List UInt8,
    xs.foldr
      (fun x e =>
        .app (.app (.app (.const listConsName [.zero]) (.const uint8Name []))
          (.app (.const uint8OfNatName []) (.lit (.natVal x.toNat)))) e)
      (.app (.const listNilName [.zero]) (.const uint8Name [])) =
    byteLitList xs
  | [] => rfl
  | x :: xs => by rw [List.foldr_cons, byteLitList_foldr xs, byteLitList]

theorem byteLitToConstructor_eq (b : ByteArray) :
    byteLitToConstructor b =
      .app (.const byteArrayMkName [])
        (.app (.app (.const arrayMkName [.zero]) (.const uint8Name []))
          (byteLitList b.data.toList)) := by
  unfold byteLitToConstructor
  rw [byteLitList_foldr b.data.toList]

theorem byteLitList_hasFvar : ∀ xs : List UInt8,
    (byteLitList xs).hasFvar = false
  | [] => rfl
  | x :: xs => by
    simp only [byteLitList, hasFvar, Bool.or_self, byteLitList_hasFvar xs]

/-- The constructor form of a byte array literal has no free variables. -/
theorem byteLitToConstructor_hasFvar (b : ByteArray) :
    (byteLitToConstructor b).hasFvar = false := by
  rw [byteLitToConstructor_eq]
  simp only [hasFvar, byteLitList_hasFvar b.data.toList, Bool.or_self]

theorem byteLitList_looseBVarsBounded : ∀ (xs : List UInt8) (k : Nat),
    (byteLitList xs).looseBVarsBounded k = true
  | [], k => rfl
  | x :: xs, k => by
    simp only [byteLitList, looseBVarsBounded, Bool.and_self,
      byteLitList_looseBVarsBounded xs k]

/-- The constructor form of a byte array literal has no loose bound variables. -/
theorem byteLitToConstructor_looseBVars (b : ByteArray) (k : Nat) :
    (byteLitToConstructor b).looseBVarsBounded k = true := by
  rw [byteLitToConstructor_eq]
  simp only [looseBVarsBounded, byteLitList_looseBVarsBounded b.data.toList k,
    Bool.and_self]

/-- The constructor form of a byte array literal is well-scoped at every depth. -/
theorem byteLitToConstructor_WScoped (b : ByteArray) (d : Nat) :
    WScoped d (byteLitToConstructor b) :=
  WScoped.of_not_hasFvar (byteLitToConstructor_hasFvar b)

theorem byteLitList_fvarLeaves : ∀ xs : List UInt8,
    (byteLitList xs).fvarLeaves = []
  | [] => by simp only [byteLitList, fvarLeaves, List.append_nil]
  | x :: xs => by
    simp only [byteLitList, fvarLeaves, List.append_nil,
      byteLitList_fvarLeaves xs]

/-- The constructor form of a byte array literal has no free-variable leaves. -/
theorem byteLitToConstructor_fvarLeaves (b : ByteArray) :
    (byteLitToConstructor b).fvarLeaves = [] := by
  rw [byteLitToConstructor_eq]
  simp only [fvarLeaves, byteLitList_fvarLeaves b.data.toList, List.append_nil]

/-- The constructor form of a byte array literal is invariant under depth-shifting. -/
theorem byteLitToConstructor_shiftFrom (b : ByteArray) (p : Nat) :
    shiftFrom p (byteLitToConstructor b) = byteLitToConstructor b :=
  shiftFrom_eq_self_of_not_hasFvar (byteLitToConstructor_hasFvar b)

end ConLeche
