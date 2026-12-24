/- `--allow-axioms` (task #683): an axiom at `Lean.reduceNat`, with the type of Lean's opaque
constant, and the compiler-trust axiom about it, which the checker accepts only of the identity.
Rejected (1) without the flag and with it, at `Lean.reduceNat`. -/

--#export Lean.ofReduceNat

prelude

set_option genCtorIdx false in
inductive Nat
  | zero
  | succ (n : Nat)

inductive Eq : {α : Sort u} → α → α → Prop where
  | refl (a : α) : Eq a a

axiom Lean.reduceNat : Nat → Nat
axiom Lean.ofReduceNat (a b : Nat) (h : Eq (Lean.reduceNat a) b) : Eq a b
