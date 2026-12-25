module

public import ConLeche.Kernel.Install

@[expose] public section

/-!
# What a constant and a declaration read

The names an expression, a stored constant and a declaration read, as lists, and the closure of a
list of names under such a relation (`closeNames`): what a constant depends on.  The checks that
follow dependences (`ConLeche/Kernel/AxiomRule.lean`, `ConLeche/Kernel/Justify.lean`) are this
closure and a test.  The cached twins (`ConLeche/Cached/Needs.lean`) visit each name and each shared
subterm once.
-/

namespace ConLeche

/-- The names a literal reads (`Expr.constsResolve`'s): the `Nat` basis, for a byte array the
byte-array-support constants, and for a string those and `String`, `String.ofByteArray`. -/
def litNeeds : Literal → List Name
  | .natVal _ => [natName, natZeroName, natSuccName]
  | .strVal _ => [natName, natZeroName, natSuccName, byteArrayName, byteArrayMkName,
      arrayName, arrayMkName, uint8Name, uint8OfNatName, listName, listNilName, listConsName,
      stringName, stringOfByteArrayName]
  | .byteArrayVal _ => [natName, natZeroName, natSuccName, byteArrayName, byteArrayMkName,
      arrayName, arrayMkName, uint8Name, uint8OfNatName, listName, listNilName, listConsName]

/-- **The names an expression reads**: those `Expr.constsResolve` asks stored. -/
def Expr.needs : Expr → List Name
  | .bvar _ | .sort _ => []
  | .lit l => litNeeds l
  | .const n _ => [n]
  | .fvar _ ty => ty.needs
  | .app f a => f.needs ++ a.needs
  | .lam ty b | .forallE ty b => ty.needs ++ b.needs
  | .letE ty v b => ty.needs ++ v.needs ++ b.needs
  | .proj s _ e => s :: e.needs

/-- What a recursor's rule reads: its right-hand side, its constructor, a nested rule's pins. -/
def RecRule.needs (r : RecRule) : List Name :=
  r.ctor :: r.rhs.needs ++
    match r.fire with
    | .nested _ pins => pins.flatMap Expr.needs
    | _ => []

/-- **What a stored constant's laws read**: its type, a definition's value, a recursor's rules, a
type former's block members, and the names the checker's own rules for it look up. -/
def ConstantInfo.needs (ci : ConstantInfo) : List Name :=
  ci.toConstantVal.type.needs ++
    (match ci with
      | .defnInfo _ v _ => v.needs
      | .recInfo _ _ _ _ rules => rules.flatMap RecRule.needs
      | .indInfo _ caps => caps.all
      | _ => []) ++
    pinFootprint ci.toConstantVal.name

/-- What a projection table reads: its structure, its constructor, its bodies. -/
def ProjTable.needs (t : ProjTable) : List Name :=
  t.structName :: t.ctor :: t.bodies.toList.flatMap Expr.needs

/-- What a constant of an inductive block's declaration mentions: its type, and a recursor's
rules. -/
def ConstantInfo.reads (ci : ConstantInfo) : List Name :=
  ci.toConstantVal.type.needs ++
    match ci with
    | .recInfo _ _ _ _ rules => rules.flatMap fun r => r.ctor :: r.rhs.needs
    | _ => []

/-- **The names a declaration mentions**: in its type, and in its value, the proof of a theorem
included; an inductive block's in all its constants. -/
def Declaration.reads : Declaration → List Name
  | .axiomDecl cv | .quotDecl _ cv => cv.type.needs
  | .defnDecl cv v _ | .thmDecl cv v | .opaqueDecl cv v => cv.type.needs ++ v.needs
  | .indDecl block _ => block.flatMap ConstantInfo.reads

/-- **`ns` closed under `next`**, `k` times.  With `k` the number of names that have successors at
all, these are all the names reachable from `ns` (`mem_closeNames`, `ConLeche/Verify/Closure.lean`). -/
def closeNames (next : Name → List Name) : Nat → List Name → List Name
  | 0, ns => ns
  | k + 1, ns => closeNames next k (ns ++ ns.flatMap next).eraseDups

end ConLeche
