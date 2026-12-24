module
prelude
-- Guards task #683 (`--allow-axioms`): theorems from AlA's axioms, and one from `Init.Prelude`'s
-- `sorryAx`, which its worker reads as a context record.
public import AlA
public section
theorem alc_symm : Eq Nat.zero alc := Eq.symm alc_eq
set_option warn.sorry false in
theorem al_sorry : Eq alc (Nat.succ Nat.zero) := sorry
end
