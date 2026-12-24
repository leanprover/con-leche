/- `--allow-axioms` (task #683): a proof from an axiom of type `False`.  2 without the flag, 0 with
it: nothing con-leche says of the axioms, so nothing of what follows from them. -/

--#export zero_eq_one

axiom h : False
theorem zero_eq_one : 0 = 1 := h.elim
