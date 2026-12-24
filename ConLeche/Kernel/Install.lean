module

public import ConLeche.Kernel.Inductives.BlockInstall

@[expose] public section

/-!
# What a declaration adds

A declaration's constants and projection tables are a direct consequence of the declaration: this
file reads them off it, with no environment, no inference and no reduction.  The fold's step pushes
exactly this once the declaration's checks pass, and the stream's index is built from it before any
check runs.

A block the checks reject may still read as something here (a recursor whose major is not a
container reads as firing `.plain`, a block with a structure whose constructor is too short has
no tables): what it reads as never reaches an accepted environment.
-/

namespace ConLeche

/-- The environment with a declaration's constants and tables pushed, each list oldest first. -/
def Env.pushDelta (env : Env) (L : List ConstantInfo) (Q : List ProjTable) : Env :=
  ⟨L.reverse ++ env.consts, Q.reverse ++ env.tables⟩

/-- The formers, in block order, as declared, with the capabilities their block gives them. -/
def blockFormers (p : BlockShape) (isRec : Bool) : List ConstantInfo :=
  (p.members.map (·.declared)).zipIdx.map fun (cv, i) => .indInfo cv (blockCapsAt p i isRec)

/-- The constructors of every member, as declared, in block order, each under its member's
name (`consBlockCtors`). -/
def blockCtors (p : BlockShape) : List ConstantInfo :=
  p.ctorGroups.flatMap fun g => g.2.map fun c => .ctorInfo c.1 p.nP c.2 g.1

/-- **How a recursor's rules fire**: `.plain` at a member major; at a major outside the block,
`.nested` at the levels and parameters of the major's container.  Those are read off the major's
domain, whose arguments end in the `mI - rP` index variables; the parameters are moved from under
the index binders to the rule prefix. -/
def recFire (p : BlockShape) (rc : RecShape) : RecRuleFire :=
  if rc.tgt < p.k then .plain
  else
    match rc.cvR.type.stripPis rc.mI with
    | some (_, .forallE dom _) =>
      match dom.getAppFn with
      | .const _ us =>
        let nI := rc.mI - rc.rP
        let args := dom.getAppArgs
        .nested us ((args.take (args.length - nI)).map (Expr.dropVars nI))
      | _ => .plain
    | _ => .plain

/-- The recursors, in block order: each record with its rules' firing mode. -/
def blockRecs (p : BlockShape) : List RecShape → List ConstantInfo
  | [] => []
  | rc :: rest =>
    .recInfo rc.cvR rc.mI rc.rP rc.isK (rc.rules.map ({ · with fire := recFire p rc })) ::
      blockRecs p rest

/-- **The projection tables**, in block order: one per structure-like member, its bodies read off
its constructor's type (`structProjBodies`).  `none` where a structure-like member's constructor
type is too short to read them: a block whose constructors pass their checks always has its
tables (`checkBlock` rejects the other case). -/
def blockTables (p : BlockShape) : List MemberShape → Option (List ProjTable)
  | [] => some []
  | ms :: rest =>
    match ms.structCtor? with
    | some c =>
      (structProjBodies ms.declared.name p.nP c.2 c.1.type).bind fun bodies =>
        (blockTables p rest).map (⟨ms.declared.name, p.lps, p.nP, c.1.name, c.2, bodies⟩ :: ·)
    | none => blockTables p rest

/-- The block's constants, in push order: the formers, the constructors, the recursors. -/
def blockConstants (p : BlockShape) : List ConstantInfo :=
  blockFormers p (blockIsRec p) ++ blockCtors p ++
    blockRecs p p.recs

/-- **The constants a declaration installs**, in push order.  A block `readBlock` cannot read
installs nothing (its job rejects it), and `sorryAx` nothing (any use of it declines), unless
`allowAxioms` (`--allow-axioms`) makes it an axiom like any other. -/
def declConstants (d : Declaration) (allowAxioms : Bool := false) : List ConstantInfo :=
  match d with
  | .defnDecl cv value hint => [.defnInfo cv value hint]
  | .thmDecl cv _ => [.thmInfo cv]
  | .opaqueDecl cv _ => [.axiomInfo cv]
  | .axiomDecl cv =>
    if cv.name = quotSoundName then [quotAt .sound cv]
    else if cv.name = sorryAxName then if allowAxioms then [.axiomInfo cv] else []
    else [.axiomInfo cv]
  | .quotDecl k cv => [quotAt k cv]
  | .indDecl block nP =>
    match readBlock nP block with
    | .ok p => blockConstants p
    | .error _ => []

/-- **The projection tables a declaration installs**: those of a recognised inductive block. -/
def declTables : Declaration → List ProjTable
  | .indDecl block nP =>
    match readBlock nP block with
    | .ok p => (blockTables p p.projMembers).getD []
    | .error _ => []
  | _ => []

/-- **The environment a list of records denotes**: every record's constants and tables, in order,
pushed onto `env`. -/
def streamEnv (ds : List Declaration) (env : Env := Env.empty) (allowAxioms : Bool := false) :
    Env :=
  ds.foldl (fun e pd => e.pushDelta (declConstants pd allowAxioms) (declTables pd)) env

/-- **What a string literal's meaning reads**, beyond `String` (task #657): the byte array
literal's constants, `String.ofByteArray` and `ByteArray.IsValidUTF8` (the string literal's law). -/
def strFootprint : List Name :=
  [natName, natZeroName, natSuccName, byteArrayName, byteArrayMkName, arrayName, arrayMkName,
    uint8Name, uint8OfNatName, listName, listNilName, listConsName, stringOfByteArrayName,
    byteArrayIsValidUTF8Name]

/-- **What a certificate of the old string-literal rule reads** (task #662), at `String.ofList` or
`Char.ofNat` (`ofListEnvOk`): `Char` and the projections of its code point (`Char`, `UInt32`,
`BitVec`, `Fin`), the `Nat` basis, `Nat.ble`, `Eq` and `Bool`; at `String.ofList` also `String`,
what a string literal's meaning reads (`strFootprint`), the other `Nat` operations its bytes are
spelled with and `List.utf8Encode`. -/
def ofListFootprint (n : Name) : List Name :=
  [charName, uint32Name, bitVecName, finName, natName, natZeroName, natSuccName, natBleName,
    eqName, boolName, boolTrueName] ++
  (if n = stringOfListName then
    stringName :: strFootprint ++ [natAddName, natDivName, natModName, listUtf8EncodeName]
   else [])

/-- **The names a pinned constant's fast path reads**, beyond its own type and value: a certified
`Nat` operation's dependencies, the `Nat` basis and, for the `Bool`-valued and `ble`-guarded ones,
the `Bool` type and constructors; a `reduce*` opaque's element type; a certified byte array
operation's guard reads (`byteOpReads`); `String`'s, what a string literal's meaning reads
(`strFootprint`, task #657); `String.ofList`'s and `Char.ofNat`'s, what their certificates read
(`ofListFootprint`, task #662). -/
def pinFootprint (n : Name) : List Name :=
  (if natOpNames.contains n || natDivModNames.contains n then
    natOpDeps n ++ [natName, natZeroName, natSuccName] ++
      (if n = natBeqName || n = natBleName || natDivModNames.contains n then
        [boolName, boolTrueName, boolFalseName] else [])
   else []) ++
  (if reduceOpNames.contains n then [reduceElemName n] else []) ++
  (if byteOpNames.contains n then byteOpReads n else []) ++
  (if n = stringName then strFootprint else []) ++
  (if ofListGateNames.contains n then ofListFootprint n else [])

/-- The constants the checker computes with, and those it takes at their usual statements only: the
standard axioms and the quotients.  The check of each looks up constants its record need not
mention. -/
def certifiedNames : List Name :=
  natOpNames ++ natDivModNames ++ byteOpNames ++ ofListGateNames ++ reduceOpNames ++
    [stringName, propextName, choiceName, trustCompilerName, ofReduceNatName, ofReduceBoolName,
      quotName, quotMkName, quotLiftName, quotIndName, quotSoundName]

/-- **The constants the checker knows**: the certified ones (`certifiedNames`), and the basis
types it takes as pinned (`reservedBasisNames`, `Bool`), which its prelude declares. -/
def builtinNames : List Name := certifiedNames ++ reservedBasisNames ++ [boolName]

end ConLeche
