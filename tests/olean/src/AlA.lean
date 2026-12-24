module
prelude
-- Guards task #683 (`--allow-axioms`): a data axiom, and an axiom whose type uses it, for AlB.
public import Init.Prelude
public section
axiom alc : Nat
axiom alc_eq : Eq alc Nat.zero
end
