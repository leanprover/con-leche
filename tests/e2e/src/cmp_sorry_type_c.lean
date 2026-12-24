/- A challenge that uses `sorry` in a type and not in the value, which is no hole (task #683):
declined, with `--allow-axioms` too. -/

--#export t

def K (_ : Prop) : Prop := True

theorem t : K sorry := trivial
