/- `--allow-axioms` (task #683): a data axiom `c`, an axiom whose type uses it, an axiomatised type
with an element, and theorems from them.  2 without the flag (at `c`), 0 with it. -/

--#export c_symm a_self

axiom c : Nat
axiom c_eq : c = 3
theorem c_symm : 3 = c := c_eq.symm

axiom A : Type
axiom a : A
theorem a_self : ∃ x : A, x = a := ⟨a, rfl⟩
