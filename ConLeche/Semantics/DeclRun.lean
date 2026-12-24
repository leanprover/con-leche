module

public import ConLeche.Semantics.Decl

@[expose] public section

/-!
# `DeclRun` — the per-declaration run/guard records (task #161 S4)

Each record carries **guards and runs** only — `Bool` side conditions
on stored data, `inferTypeCore`/`isDefEqCore`/`ensureSortCore`
verdicts, and the `env₂ = ⟨… :: env.consts, env.tables⟩` shapes.  It is
**valuation-free**: no `cval` parameter, no `denote`, no `Infer`, no
`DefEq`, no `V`.

**Which conjuncts each record carries, and its model consumer** (every
one is read off a consumer):

| record | kept, and its consumer |
|---|---|
| `ConstantValRun` | the five freshness/level/scoping guards (`hfresh` at every harvest), the stored term (`stored_syntax`), the two `allLevelParamsDefined`/`constsResolve` guards, and the run chain `∃ stype u, inferTypeCore … ∧ ensureSortCore …` (the type's reading, through `acceptedReads_of`) |
| `ValueFrontRun` | the value's two syntactic guards, the stored value (`value' = value`), its two resolution guards, and the run **pair** `∃ vtype, inferTypeCore … ∧ isDefEqCore …` (the leaf's reading, and the membership crossing) |
| `EqsRun` | one `isDefEqCore` run per recurrence, carried by `DeclDefnRun`; `natOps_install` consumes the runs |
| `DivModPinRun` | the guards and the certificate verdict; `divMod_install` consumes them |
| `ReducePinRun` | the three storage guards and the recorded identity-certificate run; `reduceOps_install` consumes exactly these |
| `DeclThmRun` | the prop-check run triple (`inferTypeCore` + `ensureSortCore` + `Level.isEquiv`) |
| `DeclAxiomRun` | the branch disjunction — pure stored-data guards; the last branch, the non-standard axioms', reads `allowAxioms` |
| the inductive kind | the `Ind` parameter below |

**The reserved names' check is one conjunct beside the kind's record** (`DeclRun`), as
`checkDecl` runs `basisNamesOk` after `checkDeclKind`: a pinned basis block's record is the
inductive kind's like any other block's.

**The inductive kind is a parameter.**  `DeclKindRun`
takes the inductive kind's payload as a **`Prop`-valued parameter**
`Ind`.  The caller instantiates
`Ind := DeclIndRunDispatchK env` (`Semantics/Bridge/Sound.lean`:
`DeclBlockRun` at a recognised block).
-/

namespace ConLeche.Semantics

variable {lim : Nat}

open ConLeche.Verify

/-! ## Shared syntactic plumbing

The stored term is the declared one (`e' = e`); the first thing every
consumer of a `*Run` record's storage conjunct calls. -/

/-- The stored terms' syntactic facts, packaged: no fvars, bounded,
from the input's own guards. -/
theorem stored_syntax {e e' : Expr} (hst : e' = e)
    (hef : e.hasFvar = false) (heb : e.looseBVarsBounded 0 = true) :
    e'.hasFvar = false ∧ e'.looseBVarsBounded 0 = true :=
  hst ▸ ⟨hef, heb⟩

/-! ## The shared front doors, run half -/

/-- The shared front door's guards and runs: the stored type's checks. -/
def ConstantValRun (lim : Nat) (env : Env)
    (cv : ConstantVal) (type' : Expr) : Prop :=
  (env.find? cv.name).isNone = true ∧
  Name.nodup cv.levelParams = true ∧
  cv.type.looseBVarsBounded 0 = true ∧
  cv.type.hasFvar = false ∧
  type' = cv.type ∧
  type'.allLevelParamsDefined cv.levelParams = true ∧
  type'.constsResolve env = true ∧
  (∃ stype u, inferTypeCore (.verified lim) false env 0 type' = .ok stype ∧
    ensureSortCore (.verified lim) false env 0 stype = .ok u) ∧
  LitShapeAt cv

/-- The value front door's guards and runs. -/
def ValueFrontRun (lim : Nat) (env : Env)
    (cv : ConstantVal) (value : Expr) (type' value' : Expr) : Prop :=
  value.looseBVarsBounded 0 = true ∧
  value.hasFvar = false ∧
  value' = value ∧
  value'.allLevelParamsDefined cv.levelParams = true ∧
  value'.constsResolve env = true ∧
  (∃ vtype, inferTypeCore (.verified lim) false env 0 value' = .ok vtype ∧
    isDefEqCore (.verified lim) false env 0 vtype type' = .ok true)

/-! ## The conditional pin packs, run half -/

/-- The `Nat.div`/`Nat.mod` pin pack: the pin comparison is not
transposed and the certificates enter as the checker's verdict.

**The matched variant is existential and unlisted** (task #304): the
install gate's pin list is a parameter of the fold, so naming the
shipped list here would tie the whole run tier to it.  Nothing downstream reads
the membership — the model's conversion (`divMod_install`,
`ConLeche/Model/DivModCert.lean`) is over an arbitrary
`ps : NatOpPinSet`, because what it consumes is the certificates'
verdict *in this environment* and not where the variant came from.  So
the pack says only that SOME variant's guards passed and certificates
checked, which is what an install at any pin list establishes. -/
def DivModPinRun (lim : Nat) (env env₂ : Env)
    (c : Name) (value' : Expr) : Prop :=
  divModEnvGuard env₂ c = true ∧
  -- the pin variant that matched (task #273): its guards, its
  -- certificates checked
  ∃ ps : NatOpPinSet,
    divModPinGuard ps env c = true ∧
    divModCertsGuard ps env c value' = true ∧
      checkDivModCerts (m := CheckM) (pureOps (.verified lim)) env c value'
        (divModCertStmts c) (divModCertProofs ps c) = .ok true

/-- The reduce pin pack: the storage guards and the recorded
identity-certificate run. -/
def ReducePinRun (lim : Nat) (env env₂ : Env)
    (c : Name) (value : Expr) : Prop :=
  reduceStoredOk env₂ c = true ∧
  reduceElemOk env c = true ∧
  reducePinGuard env c = true ∧
    isDefEqCore (.verified lim) false env 1 (.app value (reduceCertVar c))
      (reduceCertVar c) = .ok true

/-- **A certificate run of the old string-literal rule** (task #662), at the definition of `c`
(`String.ofList` or `Char.ofNat`, value `v`), in the environment `env` before it and `env₂` after:
what its certificates need (`ofListEnvOk`), and some variant whose guards pass and whose
certificates (`ofListCertStmtsAt`) checked in `env`. -/
def OfListRun (lim : Nat) (env env₂ : Env) (c : Name) (v : Expr) : Prop :=
  ofListEnvOk env env₂ c = true ∧ ∃ ps : NatOpPinSet,
    ofListPinGuard env c v ps = true ∧
    checkTeleCerts (m := CheckM) (pureOps (.verified lim)) env (ofListCertStmtsAt c v)
      (ofListProofsAt ps c v) = .ok true

/-- **`String.ofList`'s run** (task #662): `OfListRun` at its name — what its certificates need,
and a variant whose proofs of `ofListCertStmts` checked. -/
def StringOfListRun (lim : Nat) (env env₂ : Env) (v : Expr) : Prop :=
  ofListEnvOk env env₂ stringOfListName = true ∧ ∃ ps : NatOpPinSet,
    ofListPinGuard env stringOfListName v ps = true ∧
    checkTeleCerts (m := CheckM) (pureOps (.verified lim)) env (ofListCertStmts v)
      (ps.ofListProofs.map (Expr.substConstAll stringOfListName v)) = .ok true

/-- **`Char.ofNat`'s run** (task #662): `OfListRun` at its name — what its certificates need, and
a variant whose proofs of `charOfNatCertStmts` checked. -/
def CharOfNatRun (lim : Nat) (env env₂ : Env) (v : Expr) : Prop :=
  ofListEnvOk env env₂ charOfNatName = true ∧ ∃ ps : NatOpPinSet,
    ofListPinGuard env charOfNatName v ps = true ∧
    checkTeleCerts (m := CheckM) (pureOps (.verified lim)) env (charOfNatCertStmts v)
      (ps.charOfNatProofs.map (Expr.substConstAll charOfNatName v)) = .ok true

/-- `OfListRun` at `String.ofList` is its run. -/
theorem OfListRun.stringOfList {env env₂ : Env} {c : Name} {v : Expr}
    (h : OfListRun lim env env₂ c v) (hc : c = stringOfListName) : StringOfListRun lim env env₂ v := by
  subst hc
  simpa [OfListRun, StringOfListRun, ofListCertStmtsAt, ofListProofsAt, ofListProofsOf] using h

/-- `OfListRun` at `Char.ofNat` is its run. -/
theorem OfListRun.charOfNat {env env₂ : Env} {c : Name} {v : Expr}
    (h : OfListRun lim env env₂ c v) (hc : c = charOfNatName) : CharOfNatRun lim env env₂ v := by
  subst hc
  have hne : charOfNatName ≠ stringOfListName := by decide
  simpa [OfListRun, CharOfNatRun, ofListCertStmtsAt, ofListProofsAt, ofListProofsOf, hne] using h

/-! ## The value kinds, run half -/

/-- A `defnDecl`'s guards and runs. -/
def DeclDefnRun (lim : Nat) (env : Env)
    (cv : ConstantVal) (value : Expr) (hint : ReducibilityHint)
    (env₂ : Env) : Prop :=
  ∃ type' value',
    ConstantValRun lim env cv type' ∧
    ValueFrontRun lim env cv value type' value' ∧
    env₂ = ⟨.defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint ::
      env.consts, env.tables⟩ ∧
    (natOpNames.contains cv.name = true →
      natOpGuard env₂ cv.name = true ∧
      natOpStoredOk env₂ cv.name = true ∧
      EqsRun lim env 2
        ((natOpEquations 0 cv.name).map fun eq =>
          (Expr.substConst0 cv.name value' eq.1,
           Expr.substConst0 cv.name value' eq.2))) ∧
    (byteOpNames.contains cv.name = true →
      byteOpGuard env₂ cv.name = true ∧
      byteOpStoredOk env₂ cv.name = true ∧
      byteOpTowerOk env cv.name = true ∧
      EqsRun lim env 3
        ((byteOpEquations 0 cv.name).map fun eq =>
          (Expr.substConst0 cv.name value' eq.1,
           Expr.substConst0 cv.name value' eq.2))) ∧
    (natDivModNames.contains cv.name = true →
      DivModPinRun lim env env₂ cv.name value') ∧
    (cv.name = stringOfListName → StringOfListRun lim env env₂ value') ∧
    (cv.name = charOfNatName → CharOfNatRun lim env env₂ value')

/-- A `thmDecl`'s guards and runs. -/
def DeclThmRun (lim : Nat) (env : Env)
    (cv : ConstantVal) (value : Expr) (env₂ : Env) : Prop :=
  natOpName cv.name = false ∧
  ∃ type' value',
    ConstantValRun lim env cv type' ∧
    (∃ stype u, inferTypeCore (.verified lim) false env 0 type' = .ok stype ∧
      ensureSortCore (.verified lim) false env 0 stype = .ok u ∧
      Level.isEquiv u .zero = true) ∧
    ValueFrontRun lim env cv value type' value' ∧
    -- stored by statement only: the constant carries no value (the
    -- checked `value'` is the realizability witness, not stored)
    env₂ = ⟨.thmInfo ⟨cv.name, cv.levelParams, type'⟩ ::
      env.consts, env.tables⟩

/-- **A type the checker finds to be a proposition**: its inferred type
reduces to a sort whose level is zero (the prop row of `DeclThmRun`).  A definition or opaque constant whose type passes it gets the
canonical proof as its leaf (`Model/Harvest.lean`), so that every proof
of one statement has one leaf. -/
def PropTypeRun (lim : Nat) (env : Env) (ty : Expr) : Prop :=
  ∃ stype u, inferTypeCore (.verified lim) false env 0 ty = .ok stype ∧
    ensureSortCore (.verified lim) false env 0 stype = .ok u ∧ Level.isEquiv u .zero = true

/-- An `opaqueDecl`'s guards and runs. -/
def DeclOpaqueRun (lim : Nat) (env : Env)
    (cv : ConstantVal) (value : Expr) (env₂ : Env) : Prop :=
  natOpName cv.name = false ∧
  ∃ type' value',
    ConstantValRun lim env cv type' ∧
    ValueFrontRun lim env cv value type' value' ∧
    env₂ = ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ :: env.consts, env.tables⟩ ∧
    (reduceOpNames.contains cv.name = true →
      ReducePinRun lim env env₂ cv.name value)

/-- An `axiomDecl`'s guards and runs: the branch disjunction is pure
stored-data guards and is carried verbatim. -/
def DeclAxiomRun (lim : Nat) (allowAxioms : Bool) (env : Env)
    (cv : ConstantVal) (env₂ : Env) : Prop :=
  -- **`Quot.sound`**: the pinned quotient package's own record, compared
  -- with the pin BEFORE the common checks (its name is a reserved basis
  -- name).  No `ConstantValRun`: the pin is what is stored.
  (cv.name = quotSoundName ∧ DeclQuotRun env .sound cv env₂) ∨
  cv.name ≠ quotSoundName ∧ ∃ type',
    natOpName cv.name = false ∧
    ConstantValRun lim env cv type' ∧
    (let cv : ConstantVal := ⟨cv.name, cv.levelParams, type'⟩
     (stdAxiomOk env cv = true ∧
        env₂ = ⟨.axiomInfo cv :: env.consts, env.tables⟩) ∨
     (cv.name = trustCompilerName ∧ trustCompilerOk env cv = true ∧
        env₂ = ⟨.axiomInfo cv :: env.consts, env.tables⟩) ∨
     ((cv.name = ofReduceNatName ∨ cv.name = ofReduceBoolName) ∧
        ofReduceAxOk env cv = true ∧
        env₂ = ⟨.axiomInfo cv :: env.consts, env.tables⟩) ∨
     (cv.name ≠ trustCompilerName ∧
        cv.name ≠ ofReduceNatName ∧ cv.name ≠ ofReduceBoolName ∧
        cv.name ≠ propextName ∧ cv.name ≠ choiceName ∧
        ((allowAxioms = false ∧ cv.name = sorryAxName ∧ env₂ = env) ∨
         (allowAxioms = true ∧ computedName cv.name = false ∧
            env₂ = ⟨.axiomInfo cv :: env.consts, env.tables⟩))))

/-! ## The assembly -/

/-- **A declaration's own checks' run relation**: the kind dispatch, with the inductive kind's
payload taken as a parameter (see the module docstring). -/
def DeclKindRun (lim : Nat) 
    (Ind : List ConstantInfo → Nat → Env → Prop) (allowAxioms : Bool) (env : Env) :
    Declaration → Env → Prop
  | .defnDecl cv value hint, env₂ => DeclDefnRun lim env cv value hint env₂
  | .thmDecl cv value, env₂ => DeclThmRun lim env cv value env₂
  | .opaqueDecl cv value, env₂ => DeclOpaqueRun lim env cv value env₂
  | .axiomDecl cv, env₂ => DeclAxiomRun lim allowAxioms env cv env₂
  | .indDecl block nP, env₂ => Ind block nP env₂
  | .quotDecl k cv, env₂ => DeclQuotRun env k cv env₂

/-- **The UTF-8 certificates' run** (task #657), at the declaration that stores `String`, in the
environment before it: the certificates' environment, and SOME variant's certificates guarded and
checked.  As for `DivModPinRun`, nothing downstream reads which variant: the model consumes the
certificates' verdict in this environment. -/
def StrCertRun (lim : Nat) (env : Env) : Prop :=
  strCertEnvGuard env = true ∧ ∃ ps : NatOpPinSet,
    (strCertStmts.zip ps.stringProofs).all (fun p => strCertGuard env p.1.2.1 p.1.2.2 p.2) = true ∧
    checkStrCerts (m := CheckM) (pureOps (.verified lim)) env strCertStmts ps.stringProofs = .ok true

/-- **The per-declaration run relation**: the declaration's own checks, then the reserved names'
(`basisNamesOk`); at the declaration that stores `String`, the UTF-8 certificates before it and
the structure's table after it. -/
def DeclRun (lim : Nat) 
    (Ind : List ConstantInfo → Nat → Env → Prop) (allowAxioms : Bool) (env : Env)
    (d : Declaration) (env₂ : Env) : Prop :=
  basisNamesOk d = true ∧ DeclKindRun lim Ind allowAxioms env d env₂ ∧
    (declStoresString d = true → StrCertRun lim env ∧ strGateOk env₂ = true)

end ConLeche.Semantics
