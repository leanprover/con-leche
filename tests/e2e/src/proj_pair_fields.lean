--#export pair24
/- End-to-end fixture (tasks #702, #703): a comparison of two bare projections, `(S24 u k).re = (S24 () k).re`.
   The structures `S24 u k` and `S24 () k` are equal by their arguments, and `defeqProjPair` sees that
   when both sides still are projections.  Their fields are trees of `2^24` leaves, each with an argument
   of its own: a checker that reduces the projections after an unfolding and compares the fields does not
   finish (the cost doubles with every level, about 100k instructions a leaf).  There is no recursion
   anywhere, so no other limit ends it.  It guards a change to the lazy-delta step's head normalization
   (task #702's applied-projection step, not landed).  Official accepts; con-leche accepts, at once (the
   target verdict). -/
prelude
import Init.Core
import Init.Data.Nat.Basic

structure C where
 re : Nat
 im : Nat

def u : Unit := ()

opaque g (x : Unit) (n : Nat) : Nat
def S0 (x : Unit) (n : Nat) : C := ⟨g x n, 0⟩
def S1 (x : Unit) (n : Nat) : C := ⟨Nat.add (S0 x (Nat.add n n)).re (S0 x (Nat.succ (Nat.add n n))).re, 0⟩
def S2 (x : Unit) (n : Nat) : C := ⟨Nat.add (S1 x (Nat.add n n)).re (S1 x (Nat.succ (Nat.add n n))).re, 0⟩
def S3 (x : Unit) (n : Nat) : C := ⟨Nat.add (S2 x (Nat.add n n)).re (S2 x (Nat.succ (Nat.add n n))).re, 0⟩
def S4 (x : Unit) (n : Nat) : C := ⟨Nat.add (S3 x (Nat.add n n)).re (S3 x (Nat.succ (Nat.add n n))).re, 0⟩
def S5 (x : Unit) (n : Nat) : C := ⟨Nat.add (S4 x (Nat.add n n)).re (S4 x (Nat.succ (Nat.add n n))).re, 0⟩
def S6 (x : Unit) (n : Nat) : C := ⟨Nat.add (S5 x (Nat.add n n)).re (S5 x (Nat.succ (Nat.add n n))).re, 0⟩
def S7 (x : Unit) (n : Nat) : C := ⟨Nat.add (S6 x (Nat.add n n)).re (S6 x (Nat.succ (Nat.add n n))).re, 0⟩
def S8 (x : Unit) (n : Nat) : C := ⟨Nat.add (S7 x (Nat.add n n)).re (S7 x (Nat.succ (Nat.add n n))).re, 0⟩
def S9 (x : Unit) (n : Nat) : C := ⟨Nat.add (S8 x (Nat.add n n)).re (S8 x (Nat.succ (Nat.add n n))).re, 0⟩
def S10 (x : Unit) (n : Nat) : C := ⟨Nat.add (S9 x (Nat.add n n)).re (S9 x (Nat.succ (Nat.add n n))).re, 0⟩
def S11 (x : Unit) (n : Nat) : C := ⟨Nat.add (S10 x (Nat.add n n)).re (S10 x (Nat.succ (Nat.add n n))).re, 0⟩
def S12 (x : Unit) (n : Nat) : C := ⟨Nat.add (S11 x (Nat.add n n)).re (S11 x (Nat.succ (Nat.add n n))).re, 0⟩
def S13 (x : Unit) (n : Nat) : C := ⟨Nat.add (S12 x (Nat.add n n)).re (S12 x (Nat.succ (Nat.add n n))).re, 0⟩
def S14 (x : Unit) (n : Nat) : C := ⟨Nat.add (S13 x (Nat.add n n)).re (S13 x (Nat.succ (Nat.add n n))).re, 0⟩
def S15 (x : Unit) (n : Nat) : C := ⟨Nat.add (S14 x (Nat.add n n)).re (S14 x (Nat.succ (Nat.add n n))).re, 0⟩
def S16 (x : Unit) (n : Nat) : C := ⟨Nat.add (S15 x (Nat.add n n)).re (S15 x (Nat.succ (Nat.add n n))).re, 0⟩
def S17 (x : Unit) (n : Nat) : C := ⟨Nat.add (S16 x (Nat.add n n)).re (S16 x (Nat.succ (Nat.add n n))).re, 0⟩
def S18 (x : Unit) (n : Nat) : C := ⟨Nat.add (S17 x (Nat.add n n)).re (S17 x (Nat.succ (Nat.add n n))).re, 0⟩
def S19 (x : Unit) (n : Nat) : C := ⟨Nat.add (S18 x (Nat.add n n)).re (S18 x (Nat.succ (Nat.add n n))).re, 0⟩
def S20 (x : Unit) (n : Nat) : C := ⟨Nat.add (S19 x (Nat.add n n)).re (S19 x (Nat.succ (Nat.add n n))).re, 0⟩
def S21 (x : Unit) (n : Nat) : C := ⟨Nat.add (S20 x (Nat.add n n)).re (S20 x (Nat.succ (Nat.add n n))).re, 0⟩
def S22 (x : Unit) (n : Nat) : C := ⟨Nat.add (S21 x (Nat.add n n)).re (S21 x (Nat.succ (Nat.add n n))).re, 0⟩
def S23 (x : Unit) (n : Nat) : C := ⟨Nat.add (S22 x (Nat.add n n)).re (S22 x (Nat.succ (Nat.add n n))).re, 0⟩
def S24 (x : Unit) (n : Nat) : C := ⟨Nat.add (S23 x (Nat.add n n)).re (S23 x (Nat.succ (Nat.add n n))).re, 0⟩

theorem pair24 (k : Nat) : (S24 u k).re = (S24 () k).re := rfl
