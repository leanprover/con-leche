-- Big `Nat` literals (task #665): a GMP number in formats 2 and 4, a byte array of the
-- number's 64-bit words from format 5 (lean4 #16240).  At the edges of the encodings:
-- 2^63 - 1, the largest scalar; 2^63, the least big number, one word; 2^64, two words;
-- 2^128 + 1, three.  Each theorem holds only of the literals' exact values.
prelude
set_option genCtorIdx false

unsafe axiom lcErased : Type
unsafe axiom lcAny : Type
unsafe axiom lcVoid : Type

universe u

inductive Eq {α : Sort u} : α → α → Prop where
  | refl (a : α) : Eq a a

inductive Nat where
  | zero : Nat
  | succ (n : Nat) : Nat

class OfNat (α : Type u) (_ : Nat) where
  ofNat : α

instance instOfNatNat (n : Nat) : OfNat Nat n where
  ofNat := n

def maxSmall : Nat := 9223372036854775807
def twoPow63 : Nat := 9223372036854775808
def twoPow64 : Nat := 18446744073709551616
def twoPow128Succ : Nat := 340282366920938463463374607431768211457

theorem maxSmall_succ : Eq (Nat.succ maxSmall) twoPow63 := Eq.refl _
theorem twoPow64_pred : Eq (Nat.succ (18446744073709551615)) twoPow64 := Eq.refl _
theorem twoPow128_succ :
    Eq (Nat.succ (340282366920938463463374607431768211456)) twoPow128Succ := Eq.refl _
