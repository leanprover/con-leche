module

public import ConLeche.Cached.IotaReadC

@[expose] public section

/-!
# The parsed-declaration driver on the cached representation

One `CState` for the whole stream, the environment-dependent caches
flushed per declaration, declarations consumed as `Declaration` records
straight from the direct parse (`ConLeche/Frontend/ExportC.lean`, task
#171 — no conversion detour).

`checkDeclStepC` is the check of one record, every kind: the fold `checkDecls`
(`ConLeche/Cached/Decls.lean`) runs it at each position, and the binary's driver
(`ConLeche/Driver/*`) runs it as a job at a view of the stream's index and returns the fold's
environment together with the proof that `checkDecls` returns it.  It runs at `.verified` and at
`.trusted` alike (the trusted mode is the same fold at the other mode, and nothing else):
acceptance at `.verified` is covered by `model_exists` (`ConLeche/Model/PureChecker.lean`) and
the main theorems about the binary (`ConLeche/MainTheorem.lean`), and two modes that both accept end in the same
environment (`checkDecls_agree`, `ConLeche/Verify/Cached/DeclPushes.lean`).

The driver's parameter is the `CheckMode` itself (task #185): the knot it
enters (`inferI mode`, `defeqI mode`) and the block's stages all take the same
mode.
-/

namespace ConLeche.Cached

open ConLeche

/-! ## The parsed-declaration checker -/

variable (mode : CheckMode)

/-- Check a definition's value against its declared type, returning the
record to install, unpushed: the pinned `Nat`-operation arm of
`checkDeclC` certifies against an overlay before it pushes. -/
def checkDefnValCI (fe : FEnv) (cv : ConstantVal)
    (value : Expr) (hint : ReducibilityHint) : CheckCM ConstantInfo := do
  unless Expr.looseBVarsBounded 0 value do
    throw (.invalid s!"loose bound variable in value of {cv.name}")
  if value.hasFvar then
    throw (.invalid s!"unexpected free variable in value of {cv.name}")
  let jv := value
  unless Expr.allLevelParamsDefinedC cv.levelParams jv do
    throw (.invalid s!"undeclared universe parameter in value of {cv.name}")
  unless constsResolveFC fe jv do
    throw (unresolvedConstsErrorLC (fe.strLit) s!"value of {cv.name}" jv)
  let jvt ← inferI mode fe false checkFuel false 0 jv
  unless ← defeqI mode fe false checkFuel 0 jvt cv.type do
    throw (.invalid s!"type mismatch in definition {cv.name}")
  pure (.defnInfo cv jv hint)

/-- Check a theorem's value against its declared type, returning the
record to install, unpushed: its statement alone, a theorem being opaque
to reduction. -/
def checkThmValCI (fe : FEnv) (cv : ConstantVal) (value : Expr) : CheckCM ConstantInfo := do
  let jsty ← inferI mode fe false checkFuel false 0 cv.type
  let u ← opSIxC mode fe 0 jsty
  unless Level.isEquiv u .zero do
    throw (.invalid s!"type of theorem {cv.name} is not a proposition")
  unless Expr.looseBVarsBounded 0 value do
    throw (.invalid s!"loose bound variable in value of {cv.name}")
  if value.hasFvar then
    throw (.invalid s!"unexpected free variable in value of {cv.name}")
  let jv := value
  unless Expr.allLevelParamsDefinedC cv.levelParams jv do
    throw (.invalid s!"undeclared universe parameter in value of {cv.name}")
  unless constsResolveFC fe jv do
    throw (unresolvedConstsErrorLC (fe.strLit) s!"value of {cv.name}" jv)
  let jvt ← inferI mode fe false checkFuel false 0 jv
  unless ← defeqI mode fe false checkFuel 0 jvt cv.type do
    throw (.invalid s!"type mismatch in theorem {cv.name}")
  pure (.thmInfo cv)

/-- Check an opaque's value against its declared type, returning the
axiom record to install, unpushed (as `checkDefnValCI`). -/
def checkOpaqueValCI (fe : FEnv) (cv : ConstantVal)
    (value : Expr) : CheckCM ConstantInfo := do
  unless Expr.looseBVarsBounded 0 value do
    throw (.invalid s!"loose bound variable in value of {cv.name}")
  if value.hasFvar then
    throw (.invalid s!"unexpected free variable in value of {cv.name}")
  let jv := value
  unless Expr.allLevelParamsDefinedC cv.levelParams jv do
    throw (.invalid s!"undeclared universe parameter in value of {cv.name}")
  unless constsResolveFC fe jv do
    throw (unresolvedConstsErrorLC (fe.strLit) s!"value of {cv.name}" jv)
  let jvt ← inferI mode fe false checkFuel false 0 jv
  unless ← defeqI mode fe false checkFuel 0 jvt cv.type do
    throw (.invalid s!"type mismatch in opaque {cv.name}")
  pure (.axiomInfo cv)

/-- `checkQuotRecord`'s cached twin. -/
def checkQuotRecordC (fe : FEnv) (k : QuotKind) (cv : ConstantVal) : CheckCM FEnv := do
  unless quotPinHit k cv do
    throw (match k with
      | .sound => .notImplemented "quotient soundness axiom mismatch"
      | _ => .invalid "quotient declaration mismatch")
  unless quotPredsOk fe.find? k do
    throw (.invalid "quotient declaration before what it needs")
  unless quotFormOk fe.find? k cv do
    throw (.invalid "Quot.sound's equation is at another universe than the stored Quot's type")
  installBasisDeclF fe (quotAt k cv)

/-- **An inductive block's install** (`checkDeclKind`'s `.indDecl` arm's
twin).

* Task #228: the stream's DECLARED parameter count, checked before the
  dispatch.
* ONE ROUTE (task #210), dispatched by the RECOGNISER alone (task
  #219): a recognised block is the installer's, nested ones and the
  pinned basis blocks included; any other is rejected with the reason
  `readBlock` gives. -/
def checkIndDeclC (fe : FEnv) (block : List ConstantInfo) (nP : Nat) :
    CheckCM FEnv :=
  if indParamsOk nP block then
    match readBlock nP block with
    | .ok p => do
      let fe' ← checkBlockKS mode fe block p
      -- the recursors' ι equations read off their own types (`blockReadsOkC`)
      match blockReadsOkC fe'.find? p with
      | .ok _ => pure fe'
      | .error e => throw e
    | .error e => throw e
  else throw (.invalid "number of parameters mismatch")

/-! ## The `Nat.div`/`Nat.mod` pin check (task #497)

`checkDivModPinF`'s twin (and `checkReducePinF`'s).  The specification substitutes the pinned
operation's value into each certificate proof with the tree walk
`Expr.substConstAll` (written five times per certificate: four guards
and the inference), and guards the result with the structurally
memoised `constsResolveF`/`allLevelParamsDefined`.  Here each variant's
proofs are substituted ONCE, by the sharing-preserving `substConstAllC`,
and the substituted proofs feed both the guard and the check; the guards
are the cached tier's (`constsResolveFC`, `allLevelParamsDefinedC`).
The twins are monomorphic in `CheckCM` and call the cached core
(`inferI`, `defeqI` at `checkFuel`) directly; `checkDivModPinC_eq` and `checkReducePinC_eq`
(`ConLeche/Verify/Cached/PinsC.lean`) are their equations to the
specification at the shared operations (`sharedOpsC`). -/

/-- `divModCertGuardF` at a substituted proof `sp`. -/
def divModCertGuardC (fe : FEnv) (c : Name) (annVal : Expr)
    (hyps : List Expr) (eqE sp : Expr) : Bool :=
  sp.looseBVarsBounded 0 && !sp.hasFvar &&
  Expr.allLevelParamsDefinedC [] sp && constsResolveFC fe sp &&
  (hyps.map (Expr.substConst0 c annVal)).all (fun h => constsResolveFC fe h) &&
  constsResolveFC fe (Expr.substConst0 c annVal eqE)

/-- `divModPinGuardF` over the cached guards. -/
def divModPinGuardC (ps : NatOpPinSet) (fe : FEnv) (c : Name) : Bool :=
  (divModDeclPin ps c).looseBVarsBounded 0 && !(divModDeclPin ps c).hasFvar &&
  Expr.allLevelParamsDefinedC [] (divModDeclPin ps c) &&
  constsResolveFC fe (divModDeclPin ps c) &&
  (divModTypePins ps c).all fun p =>
    (fe.find? p.1).isSome && !(typePinStoredF fe p.1).hasFvar &&
    p.2.looseBVarsBounded 0 && !p.2.hasFvar && constsResolveFC fe p.2

/-- `checkTypePinsF` at the cached core. -/
def checkTypePinsC (fe : FEnv) : List (Name × Expr) → CheckCM Bool
  | [] => pure true
  | p :: rest => do
    if ← defeqI mode fe false checkFuel 0 (typePinStoredF fe p.1) p.2 then
      checkTypePinsC fe rest
    else pure false

/-- `checkDivModCertsF` at the substituted proofs, at the cached core. -/
def checkDivModCertsC (fe : FEnv) (c : Name) (annVal : Expr) :
    List (List Expr × Expr) → List Expr → CheckCM Bool
  | [], [] => pure true
  | (hyps, eqE) :: srest, sp :: prest => do
    if divModCertGuardC fe c annVal hyps eqE sp then
      let tp ← inferI mode fe false checkFuel false 4
        (divModCertApplied sp (hyps.map (Expr.substConst0 c annVal)))
      if ← defeqI mode fe false checkFuel 4 tp (Expr.substConst0 c annVal eqE) then
        checkDivModCertsC fe c annVal srest prest
      else pure false
    else pure false
  | _, _ => pure false

/-- `checkDivModPinAtF` at the substituted proofs `sps`, at the cached core. -/
def checkDivModPinAtC (fe : FEnv) (c : Name) (value' : Expr) (ps : NatOpPinSet)
    (sps : List Expr) : CheckCM Bool := do
  if ← checkTypePinsC mode fe (divModTypePins ps c) then
    if ← defeqI mode fe false checkFuel 0 value' (divModDeclPin ps c) then
      checkDivModCertsC mode fe c value' (divModCertStmts c) sps
    else pure false
  else pure false

/-- `checkDivModPinLoopF`: each variant's proofs substituted once. -/
def checkDivModPinLoopC (fe : FEnv) (c : Name) (value' : Expr) :
    List NatOpPinSet → List String → CheckCM Unit
  | [], tried =>
    throw (.notImplemented s!"unsupported Nat.div/mod spelling ({c}: no \
      pin variant matched — {String.intercalate "; " tried})")
  | ps :: rest, tried =>
    let sps := (divModCertProofs ps c).map (Expr.substConstAllC c value')
    if divModPinGuardC ps fe c &&
        ((divModCertStmts c).zip sps).all
          (fun p => divModCertGuardC fe c value' p.1.1 p.1.2 p.2) then do
      if ← checkDivModPinAtC mode fe c value' ps sps then pure ()
      else
        checkDivModPinLoopC fe c value' rest
          (tried ++ [divModAttemptReason ps])
    else
      checkDivModPinLoopC fe c value' rest
        (tried ++ [s!"{ps.toolchain}: pin or certificate ground constants \
          absent"])

/-- `checkDivModPinF`'s twin, at the cached core. -/
def checkDivModPinC (pins : List NatOpPinSet) (fe fe2 : FEnv) (c : Name) : CheckCM Unit := do
  if divModEnvGuardF fe2 c then
    match fe2.find? c with
    | some (.defnInfo _ value' _) =>
      checkDivModPinLoopC mode fe c value' pins []
    | _ => throw (.internal s!"Nat.div/mod operation not stored ({c})")
  else throw (.notImplemented
    s!"unsupported Nat.div/mod environment ({c})")

/-! ## The UTF-8 certificates of `String` (task #657)

`checkStrCertPinF`'s twin, over the cached guards (`constsResolveFC`, `allLevelParamsDefinedC`)
and the cached core; `checkStrCertPinC_eq` (`ConLeche/Verify/Cached/PinsC.lean`) is its
equation to the specification at the shared operations. -/

/-- `strCertGuardF` over the cached guards. -/
def strCertGuardC (fe : FEnv) (hyps : List Expr) (concl proof : Expr) : Bool :=
  proof.looseBVarsBounded 0 && !proof.hasFvar && Expr.allLevelParamsDefinedC [] proof &&
    constsResolveFC fe proof && hyps.all (fun h => constsResolveFC fe h) &&
    constsResolveFC fe concl

/-- `checkStrCertsF` at the cached core. -/
def checkStrCertsC (fe : FEnv) : List (Nat × List Expr × Expr) → List Expr → CheckCM Bool
  | [], [] => pure true
  | (vars, hyps, concl) :: srest, proof :: prest => do
    if strCertGuardC fe hyps concl proof then
      let tp ← inferI mode fe false checkFuel false 4 (strCertApplied proof vars hyps)
      if ← defeqI mode fe false checkFuel 4 tp concl then checkStrCertsC fe srest prest
      else pure false
    else pure false
  | _, _ => pure false

/-- `checkStrCertsAtF` at the cached core. -/
def checkStrCertsAtC (fe : FEnv) (ps : NatOpPinSet) : CheckCM Bool := do
  if ← checkTypePinsC mode fe ps.stringTypePins then
    if ← defeqI mode fe false checkFuel 0 (utf8EncodeStoredF fe) ps.stringPin then
      checkStrCertsC mode fe strCertStmts ps.stringProofs
    else pure false
  else pure false

/-- `strPinGuardF` over the cached guards. -/
def strPinGuardC (fe : FEnv) (ps : NatOpPinSet) : Bool :=
  (strCertStmts.zip ps.stringProofs).all (fun p => strCertGuardC fe p.1.2.1 p.1.2.2 p.2) &&
  ps.stringTypePins.all (fun p => (fe.find? p.1).isSome && !(typePinStoredF fe p.1).hasFvar &&
    p.2.looseBVarsBounded 0 && !p.2.hasFvar && constsResolveFC fe p.2) &&
  ps.stringPin.looseBVarsBounded 0 && !ps.stringPin.hasFvar &&
  Expr.allLevelParamsDefinedC [] ps.stringPin && constsResolveFC fe ps.stringPin

/-- `checkStrCertLoopF` at the cached core. -/
def checkStrCertLoopC (fe : FEnv) : List NatOpPinSet → List String → CheckCM Unit
  | [], tried =>
    throw (.notImplemented s!"unsupported String: no pin variant's UTF-8 certificates \
      checked — {String.intercalate "; " tried}")
  | ps :: rest, tried =>
    if strPinGuardC fe ps then do
      if ← checkStrCertsAtC mode fe ps then pure ()
      else
        checkStrCertLoopC fe rest
          (tried ++ [s!"{ps.toolchain}: a type pin, the pin or a certificate failed"])
    else
      checkStrCertLoopC fe rest
        (tried ++ [s!"{ps.toolchain}: certificate ground constants absent"])

/-- `checkStrCertPinF`'s twin, at the cached core. -/
def checkStrCertPinC (pins : List NatOpPinSet) (fe : FEnv) : CheckCM Unit := do
  unless strCertEnvGuardF fe do
    throw (.notImplemented "unsupported String environment (the UTF-8 certificates' constants)")
  checkStrCertLoopC mode fe pins []

/-! ## The `String.ofList` certificates (task #662)

`checkOfListGateF`'s twin, over the cached guards and the cached core.  As in the `Nat.div`/`Nat.mod`
twin, each variant's proofs are substituted once (`substConstAllC`, sharing-preserving) and the
substituted proofs feed both the guard and the check; `checkOfListGateC_eq`
(`ConLeche/Verify/Cached/PinsC.lean`) is its equation to the specification at the shared
operations. -/

/-- `teleCertGuardF` over the cached guards. -/
def teleCertGuardC (fe : FEnv) (tys : List Expr) (concl proof : Expr) : Bool :=
  proof.looseBVarsBounded 0 && !proof.hasFvar && Expr.allLevelParamsDefinedC [] proof &&
    constsResolveFC fe proof && tys.all (fun t => constsResolveFC fe t) &&
    constsResolveFC fe concl

/-- `checkTeleCertsF` at the cached core. -/
def checkTeleCertsC (fe : FEnv) : List (List Expr × Expr) → List Expr → CheckCM Bool
  | [], [] => pure true
  | (tys, concl) :: srest, proof :: prest => do
    if teleCertGuardC fe tys concl proof then
      let tp ← inferI mode fe false checkFuel false tys.length (teleApplied proof 0 tys)
      if ← defeqI mode fe false checkFuel tys.length tp concl then checkTeleCertsC fe srest prest
      else pure false
    else pure false
  | _, _ => pure false

/-- `checkOfListCertsAtF` at the substituted proofs `sps`, at the cached core. -/
def checkOfListCertsAtC (fe : FEnv) (c : Name) (v : Expr) (ps : NatOpPinSet)
    (sps : List Expr) : CheckCM Bool := do
  if ← checkTypePinsC mode fe (ofListTypePinsOf ps c) then
    if c = stringOfListName then
      if ← defeqI mode fe false checkFuel 0 (utf8EncodeStoredF fe) ps.ofListPin then
        checkTeleCertsC mode fe (ofListCertStmtsAt c v) sps
      else pure false
    else checkTeleCertsC mode fe (ofListCertStmtsAt c v) sps
  else pure false

/-- `ofListPinGuardF` at the substituted proofs `sps`, over the cached guards. -/
def ofListPinGuardC (fe : FEnv) (c : Name) (v : Expr) (ps : NatOpPinSet) (sps : List Expr) :
    Bool :=
  ((ofListCertStmtsAt c v).zip sps).all (fun p => teleCertGuardC fe p.1.1 p.1.2 p.2) &&
  (ofListTypePinsOf ps c).all (fun p => (fe.find? p.1).isSome &&
    !(typePinStoredF fe p.1).hasFvar && p.2.looseBVarsBounded 0 && !p.2.hasFvar &&
    constsResolveFC fe p.2) &&
  (if c = stringOfListName then
    ps.ofListPin.looseBVarsBounded 0 && !ps.ofListPin.hasFvar &&
      Expr.allLevelParamsDefinedC [] ps.ofListPin && constsResolveFC fe ps.ofListPin
   else true)

/-- `checkOfListLoopF`: each variant's proofs substituted once. -/
def checkOfListLoopC (fe : FEnv) (c : Name) (v : Expr) :
    List NatOpPinSet → List String → CheckCM Unit
  | [], tried =>
    throw (.notImplemented s!"unsupported {c}: no pin variant's certificates \
      checked — {String.intercalate "; " tried}")
  | ps :: rest, tried =>
    let sps := (ofListProofsOf ps c).map (Expr.substConstAllC c v)
    if ofListPinGuardC fe c v ps sps then do
      if ← checkOfListCertsAtC mode fe c v ps sps then pure ()
      else
        checkOfListLoopC fe c v rest
          (tried ++ [s!"{ps.toolchain}: a type pin, the pin or a certificate failed"])
    else
      checkOfListLoopC fe c v rest
        (tried ++ [s!"{ps.toolchain}: certificate ground constants absent"])

/-- `checkOfListGateF`'s twin, at the cached core. -/
def checkOfListGateC (pins : List NatOpPinSet) (fe fe2 : FEnv) (c : Name) : CheckCM Unit :=
  if ofListGateNames.contains c then do
    unless ofListEnvOkF fe fe2 c do
      throw (.notImplemented s!"unsupported {c} environment (its certificates' constants)")
    match fe2.find? c with
    | some (.defnInfo _ value' _) =>
      if c = stringOfListName then
        unless ← defeqI mode fe false checkFuel 1 (ofListBytesEq value').1
            (ofListBytesEq value').2 do
          throw (.notImplemented "nonstandard String.ofList (its bytes are not List.utf8Encode's)")
      checkOfListLoopC mode fe c value' pins []
    | _ => throw (.internal s!"String.ofList certificate name not stored ({c})")
  else pure ()

/-- `reducePinGuardF` over the cached guards. -/
def reducePinGuardC (fe : FEnv) (c : Name) : Bool :=
  (reduceDeclPin c).looseBVarsBounded 0 && !(reduceDeclPin c).hasFvar &&
  Expr.allLevelParamsDefinedC [] (reduceDeclPin c) &&
  constsResolveFC fe (reduceDeclPin c)

/-- `checkReducePinF`'s twin, at the cached core. -/
def checkReducePinC (fe fe2 : FEnv) (c : Name) (value : Expr) : CheckCM Unit := do
  if reduceStoredOkF fe2 c && reduceElemOkF fe c then
    if reducePinGuardC fe c then do
      let valA := value
      let pinA := (reduceDeclPin c)
      let okPin ← defeqI mode fe false checkFuel 0 valA pinA
      if okPin then do
        let x := reduceCertVar c
        let ok ← defeqI mode fe false checkFuel 1 (.app valA x) x
        if ok then pure ()
        else throw (.internal
          s!"pinned compiler-trust opaque is not the identity ({c})")
      else throw (.notImplemented
        s!"unsupported compiler-trust opaque spelling ({c})")
    else throw (.notImplemented
      s!"unsupported compiler-trust opaque spelling ({c}: pin ground constants absent)")
  else throw (.notImplemented
    s!"unsupported compiler-trust opaque declaration ({c})")

/-- **The names whose constant the checker computes with**: a certified operation
(`natOpName`: on `Nat` and byte array literals, and the two of the old string-literal rule), a
compiler-trust operation, `String` (the literals).  Such a constant is installed only by its own
checks, which certify what the checker computes; an axiom has none to offer. -/
def computedName (n : Name) : Bool :=
  natOpName n || reduceOpNames.contains n || n == stringName

/-- **A non-standard axiom's record**, without `allowAxioms` (`--allow-axioms`) or with it: with
it, the axiom is installed as an opaque constant is, except at a name the checker computes with
(`computedName`); without it, the record declines, but for `sorryAx`, which installs nothing. -/
def checkOtherAxiomC (allowAxioms : Bool) (fe : FEnv) (cv : ConstantVal) : CheckCM FEnv :=
  if allowAxioms then
    if computedName cv.name then
      throw (.notImplemented s!"axiom {cv.name}, a name the checker computes with; \
        --allow-axioms does not cover it")
    else pure (fe.push (.axiomInfo cv))
  else if cv.name = sorryAxName then pure fe
  else throw (.notImplemented (nonStdAxiomMsg cv.name))

/-- **A declaration's own checks** (`checkDeclKind`'s twin), every kind (inductive blocks reuse
the `Expr`-level drivers).  `allowAxioms` is the configuration's (`Config.allowAxioms`), `pins`
the `Nat.div`/`Nat.mod` pin-variant list the gate tries (task #304), both threaded from the fold.

**The pinned arms push last.**  A pinned `Nat`-operation definition and
a `reduce*` opaque are certified against the environment before the
push (`fe`) AND after it.  Holding both alive across a push would copy
the whole index, so the value check returns the record unpushed
(`checkDefnValCI`, `checkOpaqueValCI`), the "after" environment is an
overlay sharing `fe`'s index (`FEnv.overlay`, read-only; it answers
`find?` as the push would, `find?_overlay_push`), and the push comes
last, onto an index nothing else holds. -/
def checkDeclKindC (allowAxioms : Bool) (pins : List NatOpPinSet) (fe : FEnv) (pd : Declaration) :
    CheckCM FEnv :=
  match pd with
  | .defnDecl cv value hint => do
    checkConstantValC mode fe cv true
    let ci ← checkDefnValCI mode fe cv value hint
    if natOpNames.contains cv.name then
      let fe2 := fe.overlay [ci]
      unless natOpGuardF fe2 cv.name && natOpStoredOkF fe2 cv.name do
        throw (.notImplemented
          s!"nonstandard structural Nat operation environment ({cv.name})")
      match fe2.find? cv.name with
      | some (.defnInfo _ value' _) =>
        let ok ← certifyEqs ((sharedOpsC mode fe).isDefEq fe.env) 2
          ((natOpEquations 0 cv.name).map fun eq =>
            (Expr.substConst0 cv.name value' eq.1,
             Expr.substConst0 cv.name value' eq.2))
        unless ok do
          throw (.notImplemented
            s!"nonstandard structural Nat operation ({cv.name})")
      | _ => throw (.internal
          s!"structural Nat operation not stored ({cv.name})")
    if byteOpNames.contains cv.name then
      checkByteOpF (sharedOpsC mode fe) fe (fe.overlay [ci]) cv.name
    if natDivModNames.contains cv.name then
      checkDivModPinC mode pins fe (fe.overlay [ci]) cv.name
    checkOfListGateC mode pins fe (fe.overlay [ci]) cv.name
    pure (fe.push ci)
  | .thmDecl cv value => do
    checkConstantValC mode fe cv
    let ci ← checkThmValCI mode fe cv value
    pure (fe.push ci)
  | .opaqueDecl cv value => do
    checkConstantValC mode fe cv (allowReduce := true)
    let ci ← checkOpaqueValCI mode fe cv value
    if reduceOpNames.contains cv.name then
      checkReducePinC mode fe (fe.overlay [ci]) cv.name value
    pure (fe.push ci)
  | .axiomDecl cv =>
    if cv.name = quotSoundName then
      checkQuotRecordC fe .sound cv
    else do
      checkConstantValC mode fe cv (allowSorry := true)
      if stdAxiomOkF fe cv then
        pure (fe.push (.axiomInfo cv))
      else if cv.name = trustCompilerName then
        if trustCompilerOkF fe cv then
          pure (fe.push (.axiomInfo cv))
        else throw (.notImplemented
          s!"unsupported Lean.trustCompiler shape ({cv.name})")
      else if cv.name = ofReduceNatName ∨ cv.name = ofReduceBoolName then
        if ofReduceAxOkF fe cv then
          pure (fe.push (.axiomInfo cv))
        else throw (.notImplemented
          s!"unsupported compiler-trust axiom environment ({cv.name})")
      else if cv.name = propextName ∨ cv.name = choiceName then
        throw (.notImplemented s!"standard axiom shape mismatch ({cv.name})")
      else checkOtherAxiomC allowAxioms fe cv
  | .indDecl block nP => checkIndDeclC mode fe block nP
  | .quotDecl k cv => checkQuotRecordC fe k cv

/-- `strGateBefore`'s twin, at the cached core. -/
def strGateBeforeC (pins : List NatOpPinSet) (fe : FEnv) (pd : Declaration) : CheckCM Unit :=
  if declStoresString pd then checkStrCertPinC mode pins fe else pure ()

/-- `strGateAfter` through the index. -/
def strGateAfterF (fe₂ : FEnv) (pd : Declaration) : CheckCM Unit :=
  if declStoresString pd && !strGateOkF fe₂ then throw strTableError else pure ()

/-- **One declaration** (`checkDecl`'s twin): at the declaration storing `String`, its UTF-8
certificates (on `fe`, before the push, which keeps the index unshared); its own checks; at the
declaration storing `String`, the structure's table; then the reserved names'. -/
def checkDeclC (allowAxioms : Bool) (pins : List NatOpPinSet) (fe : FEnv) (pd : Declaration) :
    CheckCM FEnv := do
  strGateBeforeC mode pins fe pd
  let fe₂ ← checkDeclKindC mode allowAxioms pins fe pd
  strGateAfterF fe₂ pd
  unless basisNamesOk pd do
    throw (basisNamesError pd)
  pure fe₂

/-! ## Names and durations for the driver's messages -/

/-- Milliseconds as `s.d` seconds (`12345` ↦ `"12.3"`).  `Nat`
arithmetic — no `Float` formatting on a message path. -/
def msSecs (ms : Nat) : String := s!"{ms / 1000}.{(ms % 1000) / 100}"

/-- A parsed declaration's display label (`ConLeche.Driver.declCName`,
shared with the driver's progress callback so the two can never
drift). -/
def declCLabel : Declaration → String
  | .defnDecl cv _ _ => s!"def {cv.name}"
  | .thmDecl cv _ => s!"theorem {cv.name}"
  | .opaqueDecl cv _ => s!"opaque {cv.name}"
  | .axiomDecl cv => s!"axiom {cv.name}"
  | .indDecl b _ => s!"inductive {(b.head?.map (·.name)).getD .anonymous}"
  | .quotDecl _ cv => s!"quot {cv.name}"

/-- The check of one record: flush, then check. -/
def checkDeclStepC (allowAxioms : Bool) (pins : List NatOpPinSet) (fe : FEnv) (pd : Declaration) :
    CheckCM FEnv := do
  flushC
  checkDeclC mode allowAxioms pins fe pd

end ConLeche.Cached
