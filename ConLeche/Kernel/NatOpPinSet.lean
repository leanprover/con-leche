module
public import ConLeche.Kernel.Expr

@[expose] public section

/-!
# One toolchain's Nat-operation pins (task #273)

A **pin variant**: the pinned defining expressions and certificate
proof blobs of the eight pin-certified `Nat` operations as ONE
toolchain's generator produced them (`pins/<toolchain>.json`, see
`pins/README.md`).  `ConLeche/Kernel/NatOpPins.lean` splices one such
record per committed dump and lists them in `natOpPinSets`; the install
gate (`checkDivModPin`, `ConLeche/Kernel/Checker.lean`) tries the
variants of the list it is **given** — a parameter threaded from the
fold since task #304, `natOpPinSets` in the shipped checker — in that
order, and enables the operation's literal fast path on the first
whose guards pass, whose pin is definitionally equal to the stream's
stored value and whose certificates check.  Before that comparison
the gate checks the variant's **type pins** (task #364): for each
operation, the toolchain's types of the few constants its certificates
use whose types differ between supported toolchains (`PUnit`, a
`Type u` since lean4#17118, and `Decidable.rec` and
`Decidable.casesOn`, rewritten when `Decidable` became a
structure), so that a variant whose certificates would be ill-typed
against the stream is recognised by a boolean comparison before they
are checked.

The record is data the checker reads; the model never inspects a pin
or a proof blob (the certificate *statements* it consumes are
hand-pinned in `Checker.lean` and shared by every variant).
-/

namespace ConLeche

/-- The pins of one toolchain: eight pinned defining expressions and
eight certificate-proof lists and eight type-pin lists, in the order of
`natDivModNames`' family (`div`, `mod`, `gcd`, `land`, `lor`, `xor`,
`shiftLeft`, `shiftRight`), plus the toolchain string for
diagnostics.  A type pin `(n, ty)` says that the constant `n`, which
the operation's certificates use, has type `ty` in this toolchain. -/
structure NatOpPinSet where
  /-- The generating toolchain (`lean-toolchain` at generation time),
  named in the decline message when no variant matches. -/
  toolchain : String
  divPin : Expr
  modPin : Expr
  gcdPin : Expr
  landPin : Expr
  lorPin : Expr
  xorPin : Expr
  shiftLeftPin : Expr
  shiftRightPin : Expr
  /-- `String`'s slot (task #657): the toolchain's `List.utf8Encode` value, which tells the
  variants' UTF-8 certificates apart (`checkStrCertsAt`). -/
  stringPin : Expr
  /-- `String.ofList`'s slot (task #662): the same `List.utf8Encode` value as `stringPin`, which
  tells the variants' `String.ofList` certificates apart. -/
  ofListPin : Expr
  divProofs : List Expr
  modProofs : List Expr
  gcdProofs : List Expr
  landProofs : List Expr
  lorProofs : List Expr
  xorProofs : List Expr
  shiftLeftProofs : List Expr
  shiftRightProofs : List Expr
  /-- The UTF-8 certificates checked at `String`'s install (`strCertStmts`). -/
  stringProofs : List Expr
  /-- The `String.ofList` certificates of the old string-literal rule (task #662), checked at
  `String.ofList`'s install. -/
  ofListProofs : List Expr
  /-- The `Char.ofNat` certificates of the old string-literal rule (task #662), checked at
  `Char.ofNat`'s install.  `Char.ofNat` has no pin slot: its variants are told apart by their
  type pins. -/
  charOfNatProofs : List Expr
  divTypePins : List (Name × Expr)
  modTypePins : List (Name × Expr)
  gcdTypePins : List (Name × Expr)
  landTypePins : List (Name × Expr)
  lorTypePins : List (Name × Expr)
  xorTypePins : List (Name × Expr)
  shiftLeftTypePins : List (Name × Expr)
  shiftRightTypePins : List (Name × Expr)
  stringTypePins : List (Name × Expr)
  /-- The type pins of the `String.ofList` certificates (task #662). -/
  ofListTypePins : List (Name × Expr)
  /-- The type pins of the `Char.ofNat` certificates (task #662). -/
  charOfNatTypePins : List (Name × Expr)

end ConLeche
