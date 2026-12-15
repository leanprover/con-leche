module

@[expose] public section

/-!
# The hash of a `Nat` literal: the runtime's

`natHash n` is the runtime's `lean_nat_hash` (lean4#16146, which fixes
lean4#15686), the function behind Lean's own `Literal.natHash`: the
number itself below `2^64`, and above all its 64-bit words mixed with
`mixHash`.  `lean.h` defines it as a `static inline` function over the
runtime's exported `lean_nat_big_hash`.  The declaration is our own, not
`Lean.Literal.natHash`: con-leche keeps its own `Expr` and does not import
`Lean`.

Why not `hash n`: `Hashable Nat` is `n mod 2^64`, so literals that agree
in their low 64 bits — all multiples of `2^64` (lean4#15686), the packed
matrices of CFSG's certificate computations (DESIGN #598) — shared one
hash, and every memo lookup among them walked one bucket.  A hash that
reads every word is one linear pass in C; Lean has no word access to a
big `Nat`.

To the proofs `natHash` is an opaque function of the number: equal
literals have equal hashes whatever it computes, which is all a
`LawfulHashable` instance asks.  The module is its own library
(`ConLecheNative` in `lakefile.toml`), compiled to native code, so that
the interpreter (elaboration-time code and the test library's `#guard`s)
can call it: the interpreter cannot call a `static inline` function, the
module's compiled code inlines it.
-/

namespace ConLeche

/-- **The hash of a `Nat` reading all its bits** (the runtime's
`lean_nat_hash`, lean4#16146): `n` itself below `2^64`, above it all its
64-bit words mixed with `mixHash`, least significant first. -/
@[extern "lean_nat_hash"]
opaque natHash (n : @& Nat) : UInt64

end ConLeche
