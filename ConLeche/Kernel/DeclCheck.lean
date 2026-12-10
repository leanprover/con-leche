module

public import ConLeche.Kernel.Checker
public import ConLeche.Kernel.FEnv

@[expose] public section

/-!
# The declaration checker through the environment index (task #63)

The `FEnv`-indexed guard twins and the `F`-mirrors of every
`ConLeche/Kernel/Checker.lean` declaration-level function.  Each mirror
is its generic counterpart with every environment lookup
(`Env.find?`, `Expr.constsResolve` and the compound
guards built from them) routed through the index; under `mkFEnv` the
two are equal (`ConLeche/Verify/CheckerF.lean`), and environment-
extending mirrors return the pushed index (`FEnv.push`, `mkFEnv` of
the cons-extended environment).

**Representation-free.**  Everything here is `Expr`-typed and
monad-polymorphic over `CheckerOps m`: no core, no state, no
expression representation.  Both executable drivers instantiate these
same functions.
-/

namespace ConLeche

variable (mode : CheckMode)

/-- Indexed `Expr.constsResolve` (same clauses, lookups through the
index). -/
def Expr.constsResolveF (fe : FEnv) : Expr → Bool
  | .bvar _ | .sort _ => true
  | .lit (.natVal _) =>
    (fe.find? natName).isSome && (fe.find? natZeroName).isSome &&
      (fe.find? natSuccName).isSome
  | .lit (.strVal _) => strLitStoredBy fe.find?
  | .lit (.byteArrayVal _) => byteLitStoredBy fe.find?
  | .const n _ => (fe.find? n).isSome
  | .fvar _ ty => ty.constsResolveF fe
  | .app f a => f.constsResolveF fe && a.constsResolveF fe
  | .lam ty body | .forallE ty body =>
    ty.constsResolveF fe && body.constsResolveF fe
  | .letE ty val body =>
    ty.constsResolveF fe && val.constsResolveF fe &&
      body.constsResolveF fe
  | .proj s _ e => (fe.find? s).isSome && e.constsResolveF fe

/-! ## Indexed guard twins (same result as the `Env` versions under
`mkFEnv`; agreement lemmas in `ConLeche/Verify/CheckerF.lean`) -/

/-- `natOpCod` through the index. -/
def natOpCodF (fe : FEnv) (c : Name) (e : Expr) : Bool :=
  if c = natBeqName || c = natBleName then
    e == .const boolName [] &&
    (match fe.find? boolName with
     | some ci => ci.toConstantVal.levelParams.isEmpty &&
         ci.toConstantVal.type == .sort (.succ .zero)
     | none => false)
  else e == .const natName []

/-- `natOpTyPinned` through the index. -/
def natOpTyPinnedF (fe : FEnv) (c : Name) (ty : Expr) : Bool :=
  if c = natPredName then
    match ty with
    | .forallE dom body =>
      dom == .const natName [] && natOpCodF fe c body
    | _ => false
  else
    match ty with
    | .forallE dom (.forallE dom2 body) =>
      dom == .const natName [] && dom2 == .const natName [] &&
      natOpCodF fe c body
    | _ => false

/-- `natOpStoredOk` through the index. -/
def natOpStoredOkF (fe : FEnv) (n : Name) : Bool :=
  match fe.find? n with
  | some (.defnInfo cv _ _) =>
    cv.levelParams.isEmpty && natOpTyPinnedF fe n cv.type
  | _ => false

/-- `byteArraySupported` through the index. -/
def byteArraySupportedF (fe : FEnv) : Bool :=
  natLitSupportedF fe &&
    byteArrayTyOk (fe.find? byteArrayName) &&
    byteArrayMkTyOk (fe.find? byteArrayMkName) &&
    arrayTyOk (fe.find? arrayName) &&
    arrayMkTyOk (fe.find? arrayMkName) &&
    uint8TyOk (fe.find? uint8Name) &&
    listTyOk (fe.find? listName) &&
    listNilTyOk (fe.find? listNilName) &&
    listConsTyOk (fe.find? listConsName)

/-- `byteLitSupported` through the index. -/
def byteLitSupportedF (fe : FEnv) : Bool :=
  natLitSupportedF fe &&
    byteArrayTyOk (fe.find? byteArrayName) &&
    byteArrayMkTyOk (fe.find? byteArrayMkName) &&
    arrayTyOk (fe.find? arrayName) &&
    arrayMkTyOk (fe.find? arrayMkName) &&
    uint8TyOk (fe.find? uint8Name) &&
    uint8OfNatTyOk (fe.find? uint8OfNatName) &&
    listTyOk (fe.find? listName) &&
    listNilTyOk (fe.find? listNilName) &&
    listConsTyOk (fe.find? listConsName)

/-- `byteOpGuard` through the index. -/
def byteOpGuardF (fe : FEnv) (c : Name) : Bool :=
  if c = byteArraySizeName then byteArraySupportedF fe
  else if c = byteArrayGetAsNatName then
    byteArraySupportedF fe && (fe.find? bitVecName).isSome && (fe.find? finName).isSome
  else
    natLitSupportedF fe && uint8TyOk (fe.find? uint8Name) && (fe.find? bitVecName).isSome &&
      (fe.find? finName).isSome && (fe.find? natModName).isSome

/-- `structTypeValued` through the index. -/
def structTypeValuedF (fe : FEnv) (T : Name) : Bool :=
  match fe.find? T with
  | some (.indInfo cvT _) =>
    match formerResSort cvT.type with
    | some s => !s.isAlwaysZero
    | none => false
  | _ => false

/-- `byteFieldOk` through the index. -/
def byteFieldOkF (fe : FEnv) (T : Name) (nP : Nat) (body : Expr → Bool) : Bool :=
  (match fe.findProj? T 0 with
   | some e => e.numParams == nP && e.levelParams.isEmpty && body e.body
   | none => false) &&
  structTypeValuedF fe T

/-- `byteOpTowerOk` through the index. -/
def byteOpTowerOkF (fe : FEnv) (c : Name) : Bool :=
  c == byteArraySizeName ||
    (byteFieldOkF fe uint8Name 0 (appOfConst bitVecName) &&
     byteFieldOkF fe bitVecName 1 (appOfConst finName) &&
     byteFieldOkF fe finName 1 (· == .const natName []))

/-- `byteOpStoredOk` through the index. -/
def byteOpStoredOkF (fe : FEnv) (n : Name) : Bool :=
  match fe.find? n with
  | some (.defnInfo cv _ _) => cv.levelParams.isEmpty && byteOpTyPinned n cv.type
  | _ => false

/-- `stdAxiomOk` through the index. -/
def stdAxiomOkF (fe : FEnv) (cv : ConstantVal) : Bool :=
  if cv.name = propextName then
    (fe.find? eqName).isSome &&
    (match fe.find? iffName with
     | some (.indInfo cvI _) => ConstantVal.matchesPin cvI iffA.toConstantVal
     | _ => false) &&
    (match fe.find? iffIntroName with
     | some (.ctorInfo cvIi 2 2 _) =>
       ConstantVal.matchesPin cvIi iffIntroA.toConstantVal
     | _ => false) &&
    (match fe.find? iffRecName with
     | some (.recInfo cvIr 4 4 _ _) =>
       ConstantVal.matchesPin cvIr iffRecA.toConstantVal
     | _ => false) &&
    ConstantVal.matchesPin cv propextA
  else if cv.name = choiceName then
    (match fe.find? nonemptyName with
     | some (.indInfo cvN _) =>
       ConstantVal.matchesPin cvN nonemptyA.toConstantVal
     | _ => false) &&
    (match fe.find? nonemptyIntroName with
     | some (.ctorInfo cvNi 1 1 _) =>
       ConstantVal.matchesPin cvNi nonemptyIntroA.toConstantVal
     | _ => false) &&
    (match fe.find? nonemptyRecName with
     | some (.recInfo cvNr 3 3 _ _) =>
       ConstantVal.matchesPin cvNr nonemptyRecA.toConstantVal
     | _ => false) &&
    ConstantVal.matchesPin cv choiceA
  else false

/-- `trustCompilerOk` through the index. -/
def trustCompilerOkF (fe : FEnv) (cv : ConstantVal) : Bool :=
  (match fe.find? trueName with
   | some (.indInfo cvT _) => ConstantVal.matchesPin cvT trueCvA
   | _ => false) &&
  (match fe.find? trueIntroName with
   | some (.ctorInfo cvTi 0 0 _) => ConstantVal.matchesPin cvTi trueIntroCvA
   | _ => false) &&
  ConstantVal.matchesPin cv trustCompilerA

/-- `reduceStoredOk` through the index. -/
def reduceStoredOkF (fe : FEnv) (c : Name) : Bool :=
  match fe.find? c with
  | some (.axiomInfo cvR) => ConstantVal.matchesPin cvR (reduceOpCvA c)
  | _ => false

/-- `reduceElemOk` through the index. -/
def reduceElemOkF (fe : FEnv) (c : Name) : Bool :=
  if c = reduceNatName then
    match fe.find? natName with
    | some (.indInfo cvN _) => ConstantVal.matchesPin cvN natA.toConstantVal
    | _ => false
  else
    match fe.find? boolName with
    | some (.indInfo cvB _) => ConstantVal.matchesPin cvB boolCvA
    | _ => false

/-- `ofReduceAxOk` through the index. -/
def ofReduceAxOkF (fe : FEnv) (cv : ConstantVal) : Bool :=
  let c := ofReduceOp cv.name
  (fe.find? eqName).isSome &&
  reduceElemOkF fe c &&
  reduceStoredOkF fe c &&
  ConstantVal.matchesPin cv (ofReducePinA cv.name)

/-- `reducePinGuard` through the index. -/
def reducePinGuardF (fe : FEnv) (c : Name) : Bool :=
  (reduceDeclPin c).looseBVarsBounded 0 && !(reduceDeclPin c).hasFvar &&
  (reduceDeclPin c).allLevelParamsDefined [] &&
  (reduceDeclPin c).constsResolveF fe

/-- `divModEnvGuard` through the index. -/
def divModEnvGuardF (fe2 : FEnv) (c : Name) : Bool :=
  natOpGuardF fe2 c && natOpStoredOkF fe2 c &&
  (fe2.find? eqName).isSome &&
  (match fe2.find? boolTrueName with
    | some ci => ci.toConstantVal.type == .const boolName []
    | none => false) &&
  (match fe2.find? boolFalseName with
    | some ci => ci.toConstantVal.type == .const boolName []
    | none => false)

/-- `divModCertGuard` through the index. -/
def divModCertGuardF (fe : FEnv) (c : Name) (annVal : Expr)
    (hyps : List Expr) (eqE proof : Expr) : Bool :=
  (Expr.substConstAll c annVal proof).looseBVarsBounded 0 &&
  !(Expr.substConstAll c annVal proof).hasFvar &&
  (Expr.substConstAll c annVal proof).allLevelParamsDefined [] &&
  (Expr.substConstAll c annVal proof).constsResolveF fe &&
  (hyps.map (Expr.substConst0 c annVal)).all
    (fun h => h.constsResolveF fe) &&
  (Expr.substConst0 c annVal eqE).constsResolveF fe

/-- `typePinStored` through the index. -/
def typePinStoredF (fe : FEnv) (n : Name) : Expr :=
  match fe.find? n with
  | some ci => ci.toConstantVal.type
  | none => .sort .zero

/-- `divModPinGuard` through the index. -/
def divModPinGuardF (ps : NatOpPinSet) (fe : FEnv) (c : Name) : Bool :=
  (divModDeclPin ps c).looseBVarsBounded 0 && !(divModDeclPin ps c).hasFvar &&
  (divModDeclPin ps c).allLevelParamsDefined [] &&
  (divModDeclPin ps c).constsResolveF fe &&
  (divModTypePins ps c).all fun p =>
    (fe.find? p.1).isSome && !(typePinStoredF fe p.1).hasFvar &&
    p.2.looseBVarsBounded 0 && !p.2.hasFvar && p.2.constsResolveF fe

/-- `divModCertsGuard` through the index. -/
def divModCertsGuardF (ps : NatOpPinSet) (fe : FEnv) (c : Name)
    (annVal : Expr) : Bool :=
  ((divModCertStmts c).zip (divModCertProofs ps c)).all
    (fun p => divModCertGuardF fe c annVal p.1.1 p.1.2 p.2)

/-! ## Indexed mirrors of the declaration-checker functions (task #63)

Each mirrors its `ConLeche/Kernel/Checker.lean` counterpart clause by
clause; the only difference is that every environment lookup
(`Env.find?`, `Expr.constsResolve` and the compound
guards built from them) goes through the `FEnv` index.  Under
`mkFEnv` each mirror *is* its generic counterpart
(`ConLeche/Verify/CheckerF.lean`); environment-extending mirrors return
the pushed index (`FEnv.push`, `mkFEnv` of the cons-extended
environment). -/

section Mirrors

variable {m : Type → Type} [Monad m] [MonadExceptOf CheckError m]

/-- `checkConstantVal` through the index. -/
def checkConstantValF (ops : CheckerOps m) (fe : FEnv)
    (cv : ConstantVal) (allowOp : Bool := false) (allowReduce : Bool := false)
    (allowSorry : Bool := false) : m Unit := do
  if (fe.find? cv.name).isSome then
    throw (.invalid s!"duplicate declaration {cv.name}")
  if natOpName cv.name && !allowOp then
    throw (.invalid s!"a certified Nat operation's name, not a definition: {cv.name}")
  if reduceOpNames.contains cv.name && !allowReduce then
    throw (.invalid s!"a compiler-trust name, not an opaque constant: {cv.name}")
  if sorryAxNameAt cv.name && !allowSorry then
    throw (.invalid s!"the tolerated axiom's name, not an axiom: {cv.name}")
  unless litShapeOk (.axiomInfo cv) do
    throw (.notImplemented s!"a declaration at a literal's name with another shape ({cv.name})")
  unless Name.nodup cv.levelParams do
    throw (.invalid s!"duplicate universe parameters in {cv.name}")
  unless cv.type.looseBVarsBounded 0 do
    throw (.invalid s!"loose bound variable in type of {cv.name}")
  if cv.type.hasFvar then
    throw (.invalid s!"unexpected free variable in type of {cv.name}")
  unless cv.type.allLevelParamsDefined cv.levelParams do
    throw (.invalid s!"undeclared universe parameter in type of {cv.name}")
  unless cv.type.constsResolveF fe do
    throw (unresolvedConstsErrorL (fe.strLit) s!"type of {cv.name}" cv.type)
  let stype ← ops.inferType fe.env 0 cv.type
  let _u ← ops.ensureSort fe.env 0 stype

/-- `installBasisDecl` through the index, returning the pushed index. -/
def installBasisDeclF (fe : FEnv) (ci : ConstantInfo) : m FEnv := do
  unless (fe.find? ci.name).isNone do
    throw (.invalid s!"duplicate declaration {ci.name}")
  pure (fe.push ci)

/-- `checkDivModCerts` through the index. -/
def checkDivModCertsF (ops : CheckerOps m) (fe : FEnv) (c : Name)
    (annVal : Expr) : List (List Expr × Expr) → List Expr → m Bool
  | [], [] => pure true
  | (hyps, eqE) :: srest, proof :: prest => do
    if divModCertGuardF fe c annVal hyps eqE proof then
      let appliedA :=
        (divModCertApplied (Expr.substConstAll c annVal proof)
          (hyps.map (Expr.substConst0 c annVal)))
      let tp ← ops.inferType fe.env 4 appliedA
      if ← ops.isDefEq fe.env 4 tp (Expr.substConst0 c annVal eqE) then
        checkDivModCertsF ops fe c annVal srest prest
      else pure false
    else pure false
  | _, _ => pure false

/-- `checkTypePins` through the index. -/
def checkTypePinsF (ops : CheckerOps m) (fe : FEnv) :
    List (Name × Expr) → m Bool
  | [] => pure true
  | p :: rest => do
    if ← ops.isDefEq fe.env 0 (typePinStoredF fe p.1) p.2 then
      checkTypePinsF ops fe rest
    else pure false

/-- `checkByteOp` through the index. -/
def checkByteOpF (ops : CheckerOps m) (fe fe2 : FEnv) (c : Name) : m Unit := do
  unless byteOpGuardF fe2 c && byteOpStoredOkF fe2 c && byteOpTowerOkF fe c do
    throw (.notImplemented s!"nonstandard byte array operation environment ({c})")
  match fe2.find? c with
  | some (.defnInfo _ value' _) =>
    let ok ← certifyEqs (ops.isDefEq fe.env) 3
      ((byteOpEquations 0 c).map fun eq =>
        (Expr.substConst0 c value' eq.1, Expr.substConst0 c value' eq.2))
    unless ok do
      throw (.notImplemented s!"nonstandard byte array operation ({c})")
  | _ => throw (.internal s!"byte array operation not stored ({c})")

/-- `strCertGuard` through the index. -/
def strCertGuardF (fe : FEnv) (hyps : List Expr) (concl proof : Expr) : Bool :=
  proof.looseBVarsBounded 0 && !proof.hasFvar && proof.allLevelParamsDefined [] &&
    proof.constsResolveF fe && hyps.all (·.constsResolveF fe) && concl.constsResolveF fe

/-- `checkStrCerts` through the index. -/
def checkStrCertsF (ops : CheckerOps m) (fe : FEnv) :
    List (Nat × List Expr × Expr) → List Expr → m Bool
  | [], [] => pure true
  | (vars, hyps, concl) :: srest, proof :: prest => do
    if strCertGuardF fe hyps concl proof then
      let tp ← ops.inferType fe.env 4 (strCertApplied proof vars hyps)
      if ← ops.isDefEq fe.env 4 tp concl then checkStrCertsF ops fe srest prest
      else pure false
    else pure false
  | _, _ => pure false

/-- `strCertEnvGuard` through the index. -/
def strCertEnvGuardF (fe : FEnv) : Bool :=
  byteLitSupportedF fe &&
  [natAddName, natDivName, natModName, natBleName, eqName, boolName, boolTrueName].all
    (fun n => (fe.find? n).isSome) &&
  (match fe.find? listUtf8EncodeName with
   | some (.defnInfo cv _ _) => cv.levelParams.isEmpty
   | _ => false) &&
  isValidUTF8TyOk (fe.find? byteArrayIsValidUTF8Name)

/-- `utf8EncodeStored` through the index. -/
def utf8EncodeStoredF (fe : FEnv) : Expr :=
  match fe.find? listUtf8EncodeName with
  | some (.defnInfo _ v _) => v
  | _ => .sort .zero

/-- `checkStrCertsAt` through the index. -/
def checkStrCertsAtF (ops : CheckerOps m) (fe : FEnv) (ps : NatOpPinSet) : m Bool := do
  if ← checkTypePinsF ops fe ps.stringTypePins then
    if ← ops.isDefEq fe.env 0 (utf8EncodeStoredF fe) ps.stringPin then
      checkStrCertsF ops fe strCertStmts ps.stringProofs
    else pure false
  else pure false

/-- `strPinGuard` through the index. -/
def strPinGuardF (fe : FEnv) (ps : NatOpPinSet) : Bool :=
  (strCertStmts.zip ps.stringProofs).all (fun p => strCertGuardF fe p.1.2.1 p.1.2.2 p.2) &&
  ps.stringTypePins.all (fun p => (fe.find? p.1).isSome && !(typePinStoredF fe p.1).hasFvar &&
    p.2.looseBVarsBounded 0 && !p.2.hasFvar && p.2.constsResolveF fe) &&
  ps.stringPin.looseBVarsBounded 0 && !ps.stringPin.hasFvar &&
  ps.stringPin.allLevelParamsDefined [] && ps.stringPin.constsResolveF fe

/-- `checkStrCertLoop` through the index. -/
def checkStrCertLoopF (ops : CheckerOps m) (fe : FEnv) :
    List NatOpPinSet → List String → m Unit
  | [], tried =>
    throw (.notImplemented s!"unsupported String: no pin variant's UTF-8 certificates \
      checked — {String.intercalate "; " tried}")
  | ps :: rest, tried =>
    if strPinGuardF fe ps then do
      if ← checkStrCertsAtF ops fe ps then pure ()
      else
        checkStrCertLoopF ops fe rest
          (tried ++ [s!"{ps.toolchain}: a type pin, the pin or a certificate failed"])
    else
      checkStrCertLoopF ops fe rest
        (tried ++ [s!"{ps.toolchain}: certificate ground constants absent"])

/-- `checkStrCertPin` through the index. -/
def checkStrCertPinF (ops : CheckerOps m) (pins : List NatOpPinSet) (fe : FEnv) : m Unit := do
  unless strCertEnvGuardF fe do
    throw (.notImplemented "unsupported String environment (the UTF-8 certificates' constants)")
  checkStrCertLoopF ops fe pins []

/-- `charTowerOk` through the index. -/
def charTowerOkF (fe : FEnv) : Bool :=
  byteFieldOkF fe charName 0 (· == .const uint32Name []) &&
  byteFieldOkF fe uint32Name 0 (appOfConst bitVecName) &&
  byteFieldOkF fe bitVecName 1 (appOfConst finName) &&
  byteFieldOkF fe finName 1 (· == .const natName [])

/-- `teleCertGuard` through the index. -/
def teleCertGuardF (fe : FEnv) (tys : List Expr) (concl proof : Expr) : Bool :=
  proof.looseBVarsBounded 0 && !proof.hasFvar && proof.allLevelParamsDefined [] &&
    proof.constsResolveF fe && tys.all (·.constsResolveF fe) && concl.constsResolveF fe

/-- `checkTeleCerts` through the index. -/
def checkTeleCertsF (ops : CheckerOps m) (fe : FEnv) :
    List (List Expr × Expr) → List Expr → m Bool
  | [], [] => pure true
  | (tys, concl) :: srest, proof :: prest => do
    if teleCertGuardF fe tys concl proof then
      let tp ← ops.inferType fe.env tys.length (teleApplied proof 0 tys)
      if ← ops.isDefEq fe.env tys.length tp concl then checkTeleCertsF ops fe srest prest
      else pure false
    else pure false
  | _, _ => pure false

/-- `checkOfListCertsAt` through the index. -/
def checkOfListCertsAtF (ops : CheckerOps m) (fe : FEnv) (c : Name) (v : Expr)
    (ps : NatOpPinSet) : m Bool := do
  if ← checkTypePinsF ops fe (ofListTypePinsOf ps c) then
    if c = stringOfListName then
      if ← ops.isDefEq fe.env 0 (utf8EncodeStoredF fe) ps.ofListPin then
        checkTeleCertsF ops fe (ofListCertStmtsAt c v) (ofListProofsAt ps c v)
      else pure false
    else checkTeleCertsF ops fe (ofListCertStmtsAt c v) (ofListProofsAt ps c v)
  else pure false

/-- `ofListPinGuard` through the index. -/
def ofListPinGuardF (fe : FEnv) (c : Name) (v : Expr) (ps : NatOpPinSet) : Bool :=
  ((ofListCertStmtsAt c v).zip (ofListProofsAt ps c v)).all
      (fun p => teleCertGuardF fe p.1.1 p.1.2 p.2) &&
  (ofListTypePinsOf ps c).all (fun p => (fe.find? p.1).isSome &&
    !(typePinStoredF fe p.1).hasFvar && p.2.looseBVarsBounded 0 && !p.2.hasFvar &&
    p.2.constsResolveF fe) &&
  (if c = stringOfListName then
    ps.ofListPin.looseBVarsBounded 0 && !ps.ofListPin.hasFvar &&
      ps.ofListPin.allLevelParamsDefined [] && ps.ofListPin.constsResolveF fe
   else true)

/-- `checkOfListLoop` through the index. -/
def checkOfListLoopF (ops : CheckerOps m) (fe : FEnv) (c : Name) (v : Expr) :
    List NatOpPinSet → List String → m Unit
  | [], tried =>
    throw (.notImplemented s!"unsupported {c}: no pin variant's certificates \
      checked — {String.intercalate "; " tried}")
  | ps :: rest, tried =>
    if ofListPinGuardF fe c v ps then do
      if ← checkOfListCertsAtF ops fe c v ps then pure ()
      else
        checkOfListLoopF ops fe c v rest
          (tried ++ [s!"{ps.toolchain}: a type pin, the pin or a certificate failed"])
    else
      checkOfListLoopF ops fe c v rest
        (tried ++ [s!"{ps.toolchain}: certificate ground constants absent"])

/-- `charOfNatEnvGuard` through the index. -/
def charOfNatEnvGuardF (fe : FEnv) : Bool :=
  natLitSupportedF fe &&
    [natBleName, eqName, boolName, boolTrueName].all (fun n => (fe.find? n).isSome)

/-- `ofListEnvOk` through the index. -/
def ofListEnvOkF (fe fe2 : FEnv) (c : Name) : Bool :=
  charTyOk (fe.find? charName) && charTowerOkF fe &&
    if c = stringOfListName then
      stringOfListOk (fe2.find? c) && strTableOkF fe && strCertEnvGuardF fe
    else charOfNatOk (fe2.find? c) && charOfNatEnvGuardF fe

/-- `checkOfListGate` through the index. -/
def checkOfListGateF (ops : CheckerOps m) (pins : List NatOpPinSet) (fe fe2 : FEnv) (c : Name) :
    m Unit :=
  if ofListGateNames.contains c then do
    unless ofListEnvOkF fe fe2 c do
      throw (.notImplemented s!"unsupported {c} environment (its certificates' constants)")
    match fe2.find? c with
    | some (.defnInfo _ value' _) =>
      if c = stringOfListName then
        unless ← ops.isDefEq fe.env 1 (ofListBytesEq value').1 (ofListBytesEq value').2 do
          throw (.notImplemented "nonstandard String.ofList (its bytes are not List.utf8Encode's)")
      checkOfListLoopF ops fe c value' pins []
    | _ => throw (.internal s!"String.ofList certificate name not stored ({c})")
  else pure ()

/-- `checkDivModPinAt` through the index. -/
def checkDivModPinAtF (ops : CheckerOps m) (fe : FEnv) (c : Name)
    (value' : Expr) (ps : NatOpPinSet) : m Bool := do
  if ← checkTypePinsF ops fe (divModTypePins ps c) then
    let pinA := (divModDeclPin ps c)
    let okPin ← ops.isDefEq fe.env 0 value' pinA
    if okPin then
      checkDivModCertsF ops fe c value' (divModCertStmts c)
        (divModCertProofs ps c)
    else pure false
  else pure false

/-- `checkDivModPinLoop` through the index. -/
def checkDivModPinLoopF (ops : CheckerOps m) (fe : FEnv) (c : Name)
    (value' : Expr) : List NatOpPinSet → List String → m Unit
  | [], tried =>
    throw (.notImplemented s!"unsupported Nat.div/mod spelling ({c}: no \
      pin variant matched — {String.intercalate "; " tried})")
  | ps :: rest, tried =>
    if divModPinGuardF ps fe c && divModCertsGuardF ps fe c value' then do
      if ← checkDivModPinAtF ops fe c value' ps then pure ()
      else
        checkDivModPinLoopF ops fe c value' rest
          (tried ++ [divModAttemptReason ps])
    else
      checkDivModPinLoopF ops fe c value' rest
        (tried ++ [s!"{ps.toolchain}: pin or certificate ground constants \
          absent"])

/-- `checkDivModPin` through the index — the variant list is its
parameter too (task #304). -/
def checkDivModPinF (ops : CheckerOps m) (pins : List NatOpPinSet)
    (fe fe2 : FEnv) (c : Name) : m Unit := do
  if divModEnvGuardF fe2 c then
    match fe2.find? c with
    | some (.defnInfo _ value' _) =>
      checkDivModPinLoopF ops fe c value' pins []
    | _ => throw (.internal s!"Nat.div/mod operation not stored ({c})")
  else throw (.notImplemented
    s!"unsupported Nat.div/mod environment ({c})")

/-- `checkReducePin` through the index. -/
def checkReducePinF (ops : CheckerOps m) (fe fe2 : FEnv) (c : Name)
    (value : Expr) : m Unit := do
  if reduceStoredOkF fe2 c && reduceElemOkF fe c then
    if reducePinGuardF fe c then do
      let valA := value
      let pinA := (reduceDeclPin c)
      let okPin ← ops.isDefEq fe.env 0 valA pinA
      if okPin then do
        let x := reduceCertVar c
        let ok ← ops.isDefEq fe.env 1 (.app valA x) x
        if ok then pure ()
        else throw (.internal
          s!"pinned compiler-trust opaque is not the identity ({c})")
      else throw (.notImplemented
        s!"unsupported compiler-trust opaque spelling ({c})")
    else throw (.notImplemented
      s!"unsupported compiler-trust opaque spelling ({c}: pin ground constants absent)")
  else throw (.notImplemented
    s!"unsupported compiler-trust opaque declaration ({c})")

end Mirrors

end ConLeche
