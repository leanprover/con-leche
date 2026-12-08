module

public import ConLeche.Kernel.Env

@[expose] public section

/-!
# Basis names

The reserved names of the pinned basis blocks (see `ConLeche.Kernel.Basis`).
-/

namespace ConLeche

open Name (anonymous)

/-- The name of the basis equality type. -/
def eqName : Name := anonymous |>.str "Eq"

/-- The name of the basis equality constructor. -/
def eqReflName : Name := eqName |>.str "refl"

/-- The name `Nat`. -/
def natName : Name := anonymous |>.str "Nat"

/-- The name `Nat.zero`. -/
def natZeroName : Name := natName |>.str "zero"

/-- The name `Nat.succ`. -/
def natSuccName : Name := natName |>.str "succ"

def emptyName : Name := anonymous |>.str "Empty"

/-- The name of the pinned `False` basis type (task #181): the
zero-constructor `Prop`, pinned like `Empty` so that the consistency
corollary about `False` needs no hypothesis about how a stream declares
it. -/
def falseName : Name := anonymous |>.str "False"

/-- The name of the basis quotient type. -/
def quotName : Name := anonymous |>.str "Quot"

/-- The name of the basis quotient constructor. -/
def quotMkName : Name := quotName |>.str "mk"

/-- The name of the basis quotient lift eliminator. -/
def quotLiftName : Name := quotName |>.str "lift"

/-- The name of the basis quotient induction eliminator. -/
def quotIndName : Name := quotName |>.str "ind"

/-- The name of the basis quotient soundness axiom. -/
def quotSoundName : Name := quotName |>.str "sound"

/-! The names of the string-literal support constants (see
`litShapeOk` in `ConLeche.Kernel.CoreDefs`).  These are *not* basis
names — the constants are ordinary stream-installed declarations
(inductive blocks and plain definitions); the names are
pinned only so that a string literal knows what it means
(`strLitToConstructor`), exactly like the `Nat` literal names above. -/

/-- The name `String`. -/
def stringName : Name := anonymous |>.str "String"

/-- The name `String.ofByteArray`, `String`'s constructor (lean4#16917's string literal
expansion applies it). -/
def stringOfByteArrayName : Name := stringName.str "ofByteArray"

/-- The name `List`. -/
def listName : Name := anonymous |>.str "List"

/-- The name `List.utf8Encode` (the definition the string certificates' variants are told apart
by, `NatOpPinSet.stringPin`). -/
def listUtf8EncodeName : Name := listName.str "utf8Encode"

/-! The names of the old string-literal rule (task #662, official v4.36's
`try_string_lit_expansion`): a string literal against a `String.ofList` application is compared
as `String.ofList [Char.ofNat c₁, …]`.  Ordinary stream declarations, read by the rule's guard
`ofListOn` by their types (and `String.ofList` by its value); not reserved. -/

/-- The name `String.ofList`. -/
def stringOfListName : Name := stringName.str "ofList"

/-- The name `String.ofList._proof_1`, the proof `String.ofList`'s value applies. -/
def stringOfListProofName : Name := stringOfListName.str "_proof_1"

/-- The name `Char`. -/
def charName : Name := anonymous |>.str "Char"

/-- The name `Char.ofNat`. -/
def charOfNatName : Name := charName.str "ofNat"

/-- The name `List.nil`. -/
def listNilName : Name := listName.str "nil"

/-- The name `List.cons`. -/
def listConsName : Name := listName.str "cons"

/-- The name `And`: the one propositional structure whose recursor is
rescued on a stuck proof (`majorToCtor`'s `And` branch,
`ConLeche/Kernel/Core.lean`, gated by `andRescueSlots`).  `And` is
pinned (`andPin`, `ConLeche/Kernel/Basis/And.lean`): a record that
declares one of its names and is not the toolchain's block is rejected
(`andPinOk`), the matching block installs through the ordinary
installer, and the built-in prelude supplies it to a stream that does
not declare it — so the name always denotes the toolchain's `And` and
the rescue is always available.  (The rescue's soundness does not rest
on the pin: its certificate is proof irrelevance.) -/
def andName : Name := anonymous |>.str "And"

/-! The names of the byte-array-literal support constants (lean4#16917):
like the string-literal names, ordinary stream declarations pinned only
by their types (`litShapeOk`), so that a byte array literal knows what it
means (`byteLitToConstructor`) and what its projection reduces to (`byteLitData`). -/

/-- The name `ByteArray`. -/
def byteArrayName : Name := anonymous |>.str "ByteArray"

/-- The name `ByteArray.IsValidUTF8`, the predicate `String`'s second field states of the first
(task #657: a string literal's meaning needs it of the literal's bytes). -/
def byteArrayIsValidUTF8Name : Name := byteArrayName.str "IsValidUTF8"

/-- The name `ByteArray.mk`. -/
def byteArrayMkName : Name := byteArrayName.str "mk"

/-- The name `Array`. -/
def arrayName : Name := anonymous |>.str "Array"

/-- The name `Array.mk`. -/
def arrayMkName : Name := arrayName.str "mk"

/-- The name `UInt8`. -/
def uint8Name : Name := anonymous |>.str "UInt8"

/-- The name `UInt8.ofNat`. -/
def uint8OfNatName : Name := uint8Name.str "ofNat"

/-- The name `BitVec` (the field type of `UInt8`). -/
def bitVecName : Name := anonymous |>.str "BitVec"

/-- The name `Fin` (the field type of `BitVec`). -/
def finName : Name := anonymous |>.str "Fin"

/-- Names reserved for the pinned basis blocks; no other declaration
may use them. -/
def reservedBasisNames : List Name :=
  [eqName, eqReflName, eqName.str "rec",
   natName, natZeroName, natSuccName, natName.str "rec",
   emptyName, emptyName.str "rec",
   falseName, falseName.str "rec",
   quotName, quotMkName, quotLiftName, quotIndName, quotSoundName]

/-! ## The tolerated axiom

`sorryAx` is the one axiom the checker tolerates as a *declaration*:
an export declares it whenever the module it came from mentions
`sorry`, whether or not anything uses it, so a stream that merely
DECLARES it must not be turned away.  Its record installs nothing —
there is no set model for `∀ (α : Sort u), Bool → α` and there cannot
be one — and therefore any USE of it is a positively detected
unsupported feature: a decline, at the record that uses it
(`unknownConstError`, `ConLeche/Kernel/Core.lean`).  The name lives
here, at the bottom of the kernel, because the decline is decided
where a constant fails to resolve — inside the inference body. -/

/-- The name `sorryAx`. -/
def sorryAxName : Name := anonymous |>.str "sorryAx"

/-- **The tolerated axiom's name**: only that axiom may take it (`checkConstantVal`'s
`allowSorry`), and its record installs nothing. -/
def sorryAxNameAt (n : Name) : Bool := n == sorryAxName

end ConLeche
