module

public import ConLeche.Kernel.Inductives.BlockInstall

@[expose] public section

/-!
# The checker

The stages `checkDecl` (`ConLeche/Kernel/CheckDecl.lean`) dispatches to:
the value checks, the basis installs, the certified `Nat` operations.  The
entry-point records (`CheckerOps` and its instantiations) and the
common `checkConstantVal` live in `ConLeche/Kernel/CheckerBase.lean`; the
direct simple-structure install in `ConLeche/Kernel/Inductives/StructInstall.lean`.
Verification: `ConLeche.Verify.*` (inversions and claims) and
`ConLeche.Model.*` (the graded model's capstones).
-/

namespace ConLeche

variable {m : Type -> Type} [Monad m] [MonadExceptOf CheckError m]
variable (mode : CheckMode)

/-- Install one pinned basis declaration (duplicate-checked). -/
def installBasisDecl (env : Env) (ci : ConstantInfo) : m Env := do
  unless (env.find? ci.name).isNone do
    throw (.invalid s!"duplicate declaration {ci.name}")
  pure (⟨ci :: env.consts, env.tables⟩ : Env)

/-- Check a `def` declaration's value against its checked constant.
The reducibility hint is stored untouched: it steers only the lazy
delta unfolding order in `isDefEq`, never a verdict, so nothing about
it needs checking. -/
def checkDefnVal (ops : CheckerOps m) (env : Env) (cv : ConstantVal)
    (value : Expr) (hint : ReducibilityHint) : m Env := do
  unless value.looseBVarsBounded 0 do
    throw (.invalid s!"loose bound variable in value of {cv.name}")
  if value.hasFvar then
    throw (.invalid s!"unexpected free variable in value of {cv.name}")
  unless value.allLevelParamsDefined cv.levelParams do
    throw (.invalid s!"undeclared universe parameter in value of {cv.name}")
  unless value.constsResolve env do
    throw (unresolvedConstsErrorL (strLitStored env) s!"value of {cv.name}" value)
  let vtype ← ops.inferType env 0 value
  unless ← ops.isDefEq env 0 vtype cv.type do
    throw (.invalid s!"type mismatch in definition {cv.name}")
  pure ⟨.defnInfo cv value hint :: env.consts, env.tables⟩

/-- Check a `theorem` declaration's value against its checked constant
(whose type must additionally be a proposition).  **A theorem is
stored by its statement only**: `thmInfo` carries no value — a theorem
is opaque to reduction (`unfoldDefinition` has no `thmInfo` arm), and
the checked value is a *realizability witness*, checked against the
statement and then discarded, exactly as an opaque's is: the result
environment does not mention `value`, so nothing downstream can read a
proof term.  This is what lets a later record's job read a theorem whose
own job has not run: what it reads is the statement alone
(`ConLeche/Cached/StreamIndex.lean`). -/
def checkThmVal (ops : CheckerOps m) (env : Env) (cv : ConstantVal)
    (value : Expr) : m Env := do
  -- the type of a theorem must be a proposition
  let stype ← ops.inferType env 0 cv.type
  let u ← ops.ensureSort env 0 stype
  unless (← liftFueled "level comparison" (Level.isEquiv u .zero)) do
    throw (.invalid s!"type of theorem {cv.name} is not a proposition")
  unless value.looseBVarsBounded 0 do
    throw (.invalid s!"loose bound variable in value of {cv.name}")
  if value.hasFvar then
    throw (.invalid s!"unexpected free variable in value of {cv.name}")
  let jv := value
  unless jv.allLevelParamsDefined cv.levelParams do
    throw (.invalid s!"undeclared universe parameter in value of {cv.name}")
  unless jv.constsResolve env do
    throw (unresolvedConstsErrorL (strLitStored env) s!"value of {cv.name}" jv)
  let vtype ← ops.inferType env 0 jv
  unless ← ops.isDefEq env 0 vtype cv.type do
    throw (.invalid s!"type mismatch in theorem {cv.name}")
  pure ⟨.thmInfo cv :: env.consts, env.tables⟩

/-- Check an `opaque` declaration's value against its checked
constant: exactly the theorem check without the is-a-proposition
requirement.  The result is stored as an `axiomInfo` — the checked
value is a *realizability witness*, consumed by the model extension
and then discarded: the official kernel's `is_delta` never unfolds an
opaque (unlike theorems, task #66), so storing the value in an
unfoldable kind would be a reduction-strategy superset (it would
e.g. compute `Lean.reduceBool b` where the reference kernels are
stuck; the task-#95 honest limit relies on that stuckness). -/
def checkOpaqueVal (ops : CheckerOps m) (env : Env) (cv : ConstantVal)
    (value : Expr) : m Env := do
  unless value.looseBVarsBounded 0 do
    throw (.invalid s!"loose bound variable in value of {cv.name}")
  if value.hasFvar then
    throw (.invalid s!"unexpected free variable in value of {cv.name}")
  unless value.allLevelParamsDefined cv.levelParams do
    throw (.invalid s!"undeclared universe parameter in value of {cv.name}")
  unless value.constsResolve env do
    throw (unresolvedConstsErrorL (strLitStored env) s!"value of {cv.name}" value)
  let vtype ← ops.inferType env 0 value
  unless ← ops.isDefEq env 0 vtype cv.type do
    throw (.invalid s!"type mismatch in opaque {cv.name}")
  pure ⟨.axiomInfo cv :: env.consts, env.tables⟩
/-- Certify a list of recurrence equations by the definitional-equality check
`defeq` at depth `d` (the equations' variables are `fvar 0` … `fvar (d - 1)`: two for the
structural `Nat` operations, three for the byte array operations). -/
def certifyEqs (defeq : Nat → Expr → Expr → m Bool) (d : Nat) :
    List (Expr × Expr) → m Bool
  | [] => pure true
  | eq :: rest => do
    if ← defeq d eq.1 eq.2 then
      certifyEqs defeq d rest
    else pure false

/-- **A certified byte array operation's install check** (lean4#16917), in the environment
`env` before it is stored and `env2` after: the support constants its recurrences read stored
with their pinned types (`byteOpGuard`), the operation's own type pinned, the projections its
recurrences read the expected ones in `env` (`byteOpTowerOk`), and its recurrences
(`byteOpEquations`, three variables) holding by definitional equality in `env` with its
self-references replaced by its value.  A nonstandard definition is declined. -/
def checkByteOp (ops : CheckerOps m) (env env2 : Env) (c : Name) : m Unit := do
  unless byteOpGuard env2 c && byteOpStoredOk env2 c && byteOpTowerOk env c do
    throw (.notImplemented s!"nonstandard byte array operation environment ({c})")
  match env2.find? c with
  | some (.defnInfo _ value' _) =>
    let ok ← certifyEqs (ops.isDefEq env) 3
      ((byteOpEquations 0 c).map fun eq =>
        (Expr.substConst0 c value' eq.1, Expr.substConst0 c value' eq.2))
    unless ok do
      throw (.notImplemented s!"nonstandard byte array operation ({c})")
  | _ => throw (.internal s!"byte array operation not stored ({c})")

/-- The pinned defining expression of a pin-certified WF-recursive op
in one **pin variant** (`ConLeche/Kernel/NatOpPinSet.lean`: one
toolchain's generated pins, `ConLeche/Kernel/NatOpPins.lean` splices one
per committed dump). -/
def divModDeclPin (ps : NatOpPinSet) (c : Name) : Expr :=
  if c = natDivName then ps.divPin
  else if c = natGcdName then ps.gcdPin
  else if c = natLandName then ps.landPin
  else if c = natLorName then ps.lorPin
  else if c = natXorName then ps.xorPin
  else if c = natShiftLeftName then ps.shiftLeftPin
  else if c = natShiftRightName then ps.shiftRightPin
  else ps.modPin

/-- The certificate proof terms of a pin-certified WF-recursive op in
one pin variant, one per statement of `divModCertStmts`. -/
def divModCertProofs (ps : NatOpPinSet) (c : Name) : List Expr :=
  if c = natDivName then ps.divProofs
  else if c = natGcdName then ps.gcdProofs
  else if c = natLandName then ps.landProofs
  else if c = natLorName then ps.lorProofs
  else if c = natXorName then ps.xorProofs
  else if c = natShiftLeftName then ps.shiftLeftProofs
  else if c = natShiftRightName then ps.shiftRightProofs
  else ps.modProofs

/-- The type pins of a pin-certified WF-recursive op in one pin variant
(task #364): the constants its certificates use whose types differ
between supported toolchains, each with its type in this variant's
toolchain. -/
def divModTypePins (ps : NatOpPinSet) (c : Name) : List (Name × Expr) :=
  if c = natDivName then ps.divTypePins
  else if c = natGcdName then ps.gcdTypePins
  else if c = natLandName then ps.landTypePins
  else if c = natLorName then ps.lorTypePins
  else if c = natXorName then ps.xorTypePins
  else if c = natShiftLeftName then ps.shiftLeftTypePins
  else if c = natShiftRightName then ps.shiftRightTypePins
  else ps.modTypePins

/-- The stored type a type pin is compared against: the constant's type
in the environment.  An absent constant gives `Sort 0`, which nothing
is compared against: the guard (`divModPinGuard`) requires every
type-pinned constant present. -/
def typePinStored (env : Env) (n : Name) : Expr :=
  match env.find? n with
  | some ci => ci.toConstantVal.type
  | none => .sort .zero

/-- The pinned characterization statements of a pin-certified
WF-recursive op, in *open* form over `x := fvar 0`, `y := fvar 1` (the
hypotheses become `fvar 2, fvar 3`): per certificate, the list of
hypothesis types and the characteristic equation `Eq Nat lhs rhs`.
The guards are spelled with the already-certified `Nat.ble` (never the
`Nat.le`/`Nat.lt` `Prop` inductives) and the numeral `1` as
`Nat.succ Nat.zero`, so the model side consumes them through the
existing `NatOps` literal semantics for `ble`/`sub`.  The op's
self-reference is `.const c []`, substituted with the stored
value before checking (all statement components are application
spines, so `Expr.substConst0` applies). -/
def divModCertStmts (c : Name) : List (List Expr × Expr) :=
  let natTy : Expr := .const natName []
  let x : Expr := .fvar 0 natTy
  let y : Expr := .fvar 1 natTy
  let one : Expr := .app (.const natSuccName []) (.const natZeroName [])
  let ble2 : Expr → Expr → Expr := fun a b =>
    .app (.app (.const natBleName []) a) b
  let eqB : Expr → Expr → Expr := fun a b =>
    .app (.app (.app (.const eqName [.succ .zero]) (.const boolName [])) a) b
  let eqN : Expr → Expr → Expr := fun a b =>
    .app (.app (.app (.const eqName [.succ .zero]) natTy) a) b
  let op2 : Expr → Expr → Expr := fun a b => .app (.app (.const c []) a) b
  let sub2 : Expr → Expr → Expr := fun a b =>
    .app (.app (.const natSubName []) a) b
  let bT : Expr := .const boolTrueName []
  let bF : Expr := .const boolFalseName []
  let z : Expr := .const natZeroName []
  let two : Expr := .app (.const natSuccName []) one
  let mod2 : Expr → Expr → Expr := fun a b =>
    .app (.app (.const natModName []) a) b
  let div2 : Expr → Expr → Expr := fun a b =>
    .app (.app (.const natDivName []) a) b
  let add2 : Expr → Expr → Expr := fun a b =>
    .app (.app (.const natAddName []) a) b
  let mul2 : Expr → Expr → Expr := fun a b =>
    .app (.app (.const natMulName []) a) b
  if c = natGcdName then
    -- `gcd`: `1 ≤ x → gcd x y = gcd (y % x) x`, `x = 0 → gcd x y = y`
    [([eqB (ble2 one x) bT], eqN (op2 x y) (op2 (mod2 y x) x)),
     ([eqB (ble2 one x) bF], eqN (op2 x y) y)]
  else if c = natShiftLeftName then
    -- `1 ≤ y → x <<< y = (2*x) <<< (y-1)`, `y = 0 → x <<< y = x`
    [([eqB (ble2 one y) bT], eqN (op2 x y) (op2 (mul2 two x) (sub2 y one))),
     ([eqB (ble2 one y) bF], eqN (op2 x y) x)]
  else if c = natShiftRightName then
    -- `1 ≤ y → x >>> y = (x >>> (y-1)) / 2`, `y = 0 → x >>> y = x`
    [([eqB (ble2 one y) bT], eqN (op2 x y) (div2 (op2 x (sub2 y one)) two)),
     ([eqB (ble2 one y) bF], eqN (op2 x y) x)]
  else if c = natLandName then
    -- `1 ≤ x → x &&& y = 2*((x/2) &&& (y/2)) + (x%2)*(y%2)`,
    -- `x = 0 → x &&& y = 0`
    [([eqB (ble2 one x) bT],
      eqN (op2 x y) (add2 (mul2 two (op2 (div2 x two) (div2 y two)))
        (mul2 (mod2 x two) (mod2 y two)))),
     ([eqB (ble2 one x) bF], eqN (op2 x y) z)]
  else if c = natLorName then
    -- `1 ≤ x → x ||| y = 2*((x/2) ||| (y/2)) + (x%2 + y%2 - (x%2)*(y%2))`,
    -- `x = 0 → x ||| y = y`
    [([eqB (ble2 one x) bT],
      eqN (op2 x y) (add2 (mul2 two (op2 (div2 x two) (div2 y two)))
        (sub2 (add2 (mod2 x two) (mod2 y two))
          (mul2 (mod2 x two) (mod2 y two))))),
     ([eqB (ble2 one x) bF], eqN (op2 x y) y)]
  else if c = natXorName then
    -- `1 ≤ x → x ^^^ y = 2*((x/2) ^^^ (y/2)) + (x%2 + y%2) % 2`,
    -- `x = 0 → x ^^^ y = y`
    [([eqB (ble2 one x) bT],
      eqN (op2 x y) (add2 (mul2 two (op2 (div2 x two) (div2 y two)))
        (mod2 (add2 (mod2 x two) (mod2 y two)) two))),
     ([eqB (ble2 one x) bF], eqN (op2 x y) y)]
  else
  let recRhs : Expr :=
    if c = natDivName then .app (.const natSuccName []) (op2 (sub2 x y) y)
    else op2 (sub2 x y) y
  let baseRhs : Expr := if c = natDivName then .const natZeroName [] else x
  [([eqB (ble2 y x) bT, eqB (ble2 one y) bT], eqN (op2 x y) recRhs),
   ([eqB (ble2 y x) bF], eqN (op2 x y) baseRhs),
   ([eqB (ble2 one y) bF], eqN (op2 x y) baseRhs)]

/-- The vendored proof applied to the statement's free variables
(`x`, `y`, then one `fvar` per hypothesis, carrying the hypothesis
*type* as its `fvar` annotation — the checker's implicit local
context). -/
def divModCertApplied (proofS : Expr) (hyps : List Expr) : Expr :=
  let base : Expr :=
    .app (.app proofS (.fvar 0 (.const natName [])))
      (.fvar 1 (.const natName []))
  match hyps with
  | [h1] => .app base (.fvar 2 h1)
  | [h1, h2] =>
    .app (.app base (.fvar 2 h1))
      (.fvar 3 h2)
  | _ => base

/-- The syntactic guards of one certificate check: the substituted
proof is closed, level-monomorphic and resolving, and the substituted
statement components resolve. -/
def divModCertGuard (env : Env) (c : Name) (annVal : Expr)
    (hyps : List Expr) (eqE proof : Expr) : Bool :=
  (Expr.substConstAll c annVal proof).looseBVarsBounded 0 &&
  !(Expr.substConstAll c annVal proof).hasFvar &&
  (Expr.substConstAll c annVal proof).allLevelParamsDefined [] &&
  (Expr.substConstAll c annVal proof).constsResolve env &&
  (hyps.map (Expr.substConst0 c annVal)).all
    (fun h => h.constsResolve env) &&
  (Expr.substConst0 c annVal eqE).constsResolve env

/-- Check the pinned certificates of op `c`: per certificate, the
vendored proof (with the op's self-references replaced by the stored
value — the checks run in the *pre-insertion* environment,
exactly like the structural-Nat certification: post-insertion the op's
own just-enabled fast path would participate in checking the very
certificates that justify it) is applied to free variables typed by
the pinned open statement, its type inferred, and compared against the
pinned characteristic equation.  This checks each certificate exactly
like a theorem declaration over an opened telescope — nothing is
installed. -/
def checkDivModCerts (ops : CheckerOps m) (env : Env) (c : Name)
    (annVal : Expr) : List (List Expr × Expr) → List Expr → m Bool
  | [], [] => pure true
  | (hyps, eqE) :: srest, proof :: prest => do
    if divModCertGuard env c annVal hyps eqE proof then
      let appliedA :=
        (divModCertApplied (Expr.substConstAll c annVal proof)
          (hyps.map (Expr.substConst0 c annVal)))
      let tp ← ops.inferType env 4 appliedA
      if ← ops.isDefEq env 4 tp (Expr.substConst0 c annVal eqE) then
        checkDivModCerts ops env c annVal srest prest
      else pure false
    else pure false
  | _, _ => pure false

/-- Environment prerequisites of a certified `Nat.div`/`Nat.mod`:
dependency guard, the operation's own pinned type, the pinned `Eq` basis (the
certificate statements are equations in the pinned equality), and the
`Bool` constructors stored at the type `Bool` itself (the guards'
`true`/`false` must inhabit the `Bool` value semantically). -/
def divModEnvGuard (env2 : Env) (c : Name) : Bool :=
  natOpGuard env2 c && natOpStoredOk env2 c &&
  (env2.find? eqName).isSome &&
  (match env2.find? boolTrueName with
    | some ci => ci.toConstantVal.type == .const boolName []
    | none => false) &&
  (match env2.find? boolFalseName with
    | some ci => ci.toConstantVal.type == .const boolName []
    | none => false)

/-- Syntactic guards on one variant's pin (generated; checked once at
install rather than proven about the blob), and on its type pins: each
type-pinned constant stored with a closed type, each pinned type closed
over constants the stream declares. -/
def divModPinGuard (ps : NatOpPinSet) (env : Env) (c : Name) : Bool :=
  (divModDeclPin ps c).looseBVarsBounded 0 && !(divModDeclPin ps c).hasFvar &&
  (divModDeclPin ps c).allLevelParamsDefined [] &&
  (divModDeclPin ps c).constsResolve env &&
  (divModTypePins ps c).all fun p =>
    (env.find? p.1).isSome && !(typePinStored env p.1).hasFvar &&
    p.2.looseBVarsBounded 0 && !p.2.hasFvar && p.2.constsResolve env

/-- All of one variant's certificates' syntactic guards at once.
Checked *before* the pin comparison; a failure moves on to the next
variant: a stream may legitimately stop short of the constants a
variant's proofs mention. -/
def divModCertsGuard (ps : NatOpPinSet) (env : Env) (c : Name)
    (annVal : Expr) : Bool :=
  ((divModCertStmts c).zip (divModCertProofs ps c)).all
    (fun p => divModCertGuard env c annVal p.1.1 p.1.2 p.2)

/-- The type pins (task #364): each type-pinned constant's stored type
against the variant's pinned one, by definitional equality. -/
def checkTypePins (ops : CheckerOps m) (env : Env) :
    List (Name × Expr) → m Bool
  | [] => pure true
  | p :: rest => do
    if ← ops.isDefEq env 0 (typePinStored env p.1) p.2 then
      checkTypePins ops env rest
    else pure false

/-- **One pin variant's attempt** (task #273): the variant's type pins
(`checkTypePins`), then the stored value against the variant's pin by
definitional equality, and on a match the variant's certificates
(`checkDivModCerts`).  `true` = matched, the fast path is justified;
`false` = a type pin or the pin is not definitionally equal, or a
certificate did not check.

**The type pins come first** (task #364).  The value pin alone cannot
tell toolchains apart where the certificates differ: the pins mention
`ite`/`dite`/`Nat.decLe` BY NAME, so a stream of one toolchain can
match another's pin while that variant's certificate blobs are
ill-typed against it (the v4.33.0 blobs eliminate `Decidable` with
two minor premises; since lean4 master made it a structure it has
one).  The type pins compare the types of exactly the constants whose
types differ between supported toolchains, so on every supported
stream a foreign variant fails here by a boolean `false` and its
certificates are never inferred.  A certificate that still throws is
an error of the run, not a variant mismatch: nothing recovers from it. -/
def checkDivModPinAt (ops : CheckerOps m) (env : Env) (c : Name)
    (value' : Expr) (ps : NatOpPinSet) : m Bool := do
  if ← checkTypePins ops env (divModTypePins ps c) then
    let pinA := (divModDeclPin ps c)
    let okPin ← ops.isDefEq env 0 value' pinA
    if okPin then
      checkDivModCerts ops env c value' (divModCertStmts c)
        (divModCertProofs ps c)
    else pure false
  else pure false

/-- What a variant whose guards passed failed on, for the decline
message. -/
def divModAttemptReason (ps : NatOpPinSet) : String :=
  s!"{ps.toolchain}: a type pin or the pin not definitionally equal, or \
    a certificate failed"

/-- **The variant loop**: the first variant whose guards pass and whose
attempt succeeds enables the fast path; every other outcome moves on
to the next variant, and when none is left the stream DECLINES with
the per-variant reasons (`scripts/diagnose_natop_prefix.py` explains a
"ground constants absent" entry).  Every step is a boolean decision:
the guards, then the attempt's `true`/`false` (`checkDivModPinAt`). -/
def checkDivModPinLoop (ops : CheckerOps m) (env : Env) (c : Name)
    (value' : Expr) : List NatOpPinSet → List String → m Unit
  | [], tried =>
    throw (.notImplemented s!"unsupported Nat.div/mod spelling ({c}: no \
      pin variant matched — {String.intercalate "; " tried})")
  | ps :: rest, tried =>
    if divModPinGuard ps env c && divModCertsGuard ps env c value' then do
      if ← checkDivModPinAt ops env c value' ps then pure ()
      else
        checkDivModPinLoop ops env c value' rest
          (tried ++ [divModAttemptReason ps])
    else
      checkDivModPinLoop ops env c value' rest
        (tried ++ [s!"{ps.toolchain}: pin or certificate ground constants \
          absent"])

/-! ## The UTF-8 certificates of the string literal (task #657)

A string literal means `String.ofByteArray` of its UTF-8 bytes and the proof point; the model
needs `ByteArray.IsValidUTF8` of those bytes.  The six certificates
(`ConLeche/PinGen/Certs.lean`, `utf8EmptyCert` … `utf8Cert4`) give it: the empty byte list is
valid, and one character's encoding in front of a valid list keeps it valid.  Their statements
are pinned here; the proofs come from the pin variants (`NatOpPinSet.stringProofs`) and are
checked at the declaration that stores `String` (`checkDecl`), in the environment before it.

**Choosing the variant is boolean** (task #364's design: no backtracking on an error).  The
certificate proofs unfold `List.utf8Encode`, whose value differs between toolchains, so a
foreign variant's proofs are ill-typed against a stream's `List.utf8Encode` and inferring them
would throw.  Each variant therefore pins that value (`NatOpPinSet.stringPin`), compared by
definitional equality before any certificate is inferred, as the `Nat.div`/`Nat.mod` variants
pin their operations' values. -/

/-- **The pinned UTF-8 certificate statements**, open over `n := fvar 0 : Nat`,
`l := fvar 1 : List UInt8` (the hypotheses `fvar 2`, `fvar 3`): per certificate, the number of
variables it quantifies (`0` for the empty list's, `2` otherwise), its `Nat.ble` hypotheses, and
its conclusion `IsValidUTF8 ⟨⟨l⟩⟩ → IsValidUTF8 ⟨⟨bytes ++ l⟩⟩`, the bytes those of one code
point `n` of the range the hypotheses bound, in `String.utf8EncodeChar`'s formulas. -/
def strCertStmts : List (Nat × List Expr × Expr) :=
  let natTy : Expr := .const natName []
  let n : Expr := .fvar 0 natTy
  let l : Expr := .fvar 1 (.app (.const listName [.zero]) (.const uint8Name []))
  let lit : Nat → Expr := fun k => .lit (.natVal k)
  let ble2 : Expr → Expr → Expr := fun a b => .app (.app (.const natBleName []) a) b
  let eqB : Expr → Expr → Expr := fun a b =>
    .app (.app (.app (.const eqName [.succ .zero]) (.const boolName [])) a) b
  let geq : Nat → Expr := fun k => eqB (ble2 (lit k) n) (.const boolTrueName [])
  let leq : Nat → Expr := fun k => eqB (ble2 n (lit k)) (.const boolTrueName [])
  let op2 : Name → Expr → Expr → Expr := fun c a b => .app (.app (.const c []) a) b
  let u : Expr → Expr := (.app (.const uint8OfNatName []) ·)
  let tail : Expr := u (op2 natAddName (op2 natModName n (lit 64)) (lit 128))
  let mid : Nat → Expr := fun d =>
    u (op2 natAddName (op2 natModName (op2 natDivName n (lit d)) (lit 64)) (lit 128))
  let lead : Nat → Nat → Nat → Expr := fun d m k =>
    u (op2 natAddName (op2 natModName (op2 natDivName n (lit d)) (lit m)) (lit k))
  let valid : Expr → Expr := fun bs =>
    .app (.const byteArrayIsValidUTF8Name []) (byteArrayOfList bs)
  let step : List Expr → Expr := fun bs =>
    .forallE (valid l) (valid (bs.foldr byteListCons l))
  [(0, [], valid byteListNil),
   (2, [leq 127], step [u n]),
   (2, [geq 128, leq 2047], step [lead 64 32 192, tail]),
   (2, [geq 2048, leq 55295], step [lead 4096 16 224, mid 64, tail]),
   (2, [geq 57344, leq 65535], step [lead 4096 16 224, mid 64, tail]),
   (2, [geq 65536, leq 1114111], step [lead 262144 8 240, mid 4096, mid 64, tail])]

/-- The vendored proof applied to the statement's variables and hypotheses (`fvar 0 : Nat`,
`fvar 1 : List UInt8`, then one `fvar` per hypothesis, carrying its type). -/
def strCertApplied (proof : Expr) (vars : Nat) (hyps : List Expr) : Expr :=
  if vars = 0 then proof else
  let base : Expr :=
    .app (.app proof (.fvar 0 (.const natName [])))
      (.fvar 1 (.app (.const listName [.zero]) (.const uint8Name [])))
  match hyps with
  | [h1] => .app base (.fvar 2 h1)
  | [h1, h2] => .app (.app base (.fvar 2 h1)) (.fvar 3 h2)
  | _ => base

/-- The syntactic guards of one UTF-8 certificate: the proof is closed, level-monomorphic and
resolving, and the statement's components resolve. -/
def strCertGuard (env : Env) (hyps : List Expr) (concl proof : Expr) : Bool :=
  proof.looseBVarsBounded 0 && !proof.hasFvar && proof.allLevelParamsDefined [] &&
    proof.constsResolve env && hyps.all (·.constsResolve env) && concl.constsResolve env

/-- Check the UTF-8 certificates: per certificate, the vendored proof applied to the
statement's variables, its type inferred and compared with the pinned conclusion by definitional
equality — a theorem check over an opened telescope; nothing is installed. -/
def checkStrCerts (ops : CheckerOps m) (env : Env) :
    List (Nat × List Expr × Expr) → List Expr → m Bool
  | [], [] => pure true
  | (vars, hyps, concl) :: srest, proof :: prest => do
    if strCertGuard env hyps concl proof then
      let tp ← ops.inferType env 4 (strCertApplied proof vars hyps)
      if ← ops.isDefEq env 4 tp concl then checkStrCerts ops env srest prest
      else pure false
    else pure false
  | _, _ => pure false

/-- The certificates' environment: the byte array literal's support constants with their pinned
types, the certified `Nat` operations the statements read, the pinned `Eq`, the `Bool`
constructor, `List.utf8Encode` a level-free definition and `ByteArray.IsValidUTF8 : ByteArray →
Prop`. -/
def strCertEnvGuard (env : Env) : Bool :=
  byteLitSupported env &&
  [natAddName, natDivName, natModName, natBleName, eqName, boolName, boolTrueName].all
    (fun n => (env.find? n).isSome) &&
  (match env.find? listUtf8EncodeName with
   | some (.defnInfo cv _ _) => cv.levelParams.isEmpty
   | _ => false) &&
  isValidUTF8TyOk (env.find? byteArrayIsValidUTF8Name)

/-- The stored value of `List.utf8Encode` (`Sort 0` where it is not a stored definition, which
the guard excludes). -/
def utf8EncodeStored (env : Env) : Expr :=
  match env.find? listUtf8EncodeName with
  | some (.defnInfo _ v _) => v
  | _ => .sort .zero

/-- One variant's attempt at the UTF-8 certificates: its type pins, the stored
`List.utf8Encode` against its pin by definitional equality (a foreign variant fails here by a
boolean `false`, before any certificate is inferred), then its proofs. -/
def checkStrCertsAt (ops : CheckerOps m) (env : Env) (ps : NatOpPinSet) : m Bool := do
  if ← checkTypePins ops env ps.stringTypePins then
    if ← ops.isDefEq env 0 (utf8EncodeStored env) ps.stringPin then
      checkStrCerts ops env strCertStmts ps.stringProofs
    else pure false
  else pure false

/-- A variant's ground guard: its certificates' syntactic guards, its type pins' and its pin's. -/
def strPinGuard (env : Env) (ps : NatOpPinSet) : Bool :=
  (strCertStmts.zip ps.stringProofs).all (fun p => strCertGuard env p.1.2.1 p.1.2.2 p.2) &&
  ps.stringTypePins.all (fun p => (env.find? p.1).isSome && !(typePinStored env p.1).hasFvar &&
    p.2.looseBVarsBounded 0 && !p.2.hasFvar && p.2.constsResolve env) &&
  ps.stringPin.looseBVarsBounded 0 && !ps.stringPin.hasFvar &&
  ps.stringPin.allLevelParamsDefined [] && ps.stringPin.constsResolve env

/-- **The variant loop of the UTF-8 certificates**: the first variant whose guards pass and whose
certificates check admits `String`; none is a decline. -/
def checkStrCertLoop (ops : CheckerOps m) (env : Env) :
    List NatOpPinSet → List String → m Unit
  | [], tried =>
    throw (.notImplemented s!"unsupported String: no pin variant's UTF-8 certificates \
      checked — {String.intercalate "; " tried}")
  | ps :: rest, tried =>
    if strPinGuard env ps then do
      if ← checkStrCertsAt ops env ps then pure ()
      else
        checkStrCertLoop ops env rest
          (tried ++ [s!"{ps.toolchain}: a type pin, the pin or a certificate failed"])
    else
      checkStrCertLoop ops env rest
        (tried ++ [s!"{ps.toolchain}: certificate ground constants absent"])

/-- **The UTF-8 certificates' gate** (task #657), run at the declaration that stores `String`, in
the environment before it: the certificates' environment, then the variant loop. -/
def checkStrCertPin (ops : CheckerOps m) (pins : List NatOpPinSet) (env : Env) : m Unit := do
  unless strCertEnvGuard env do
    throw (.notImplemented "unsupported String environment (the UTF-8 certificates' constants)")
  checkStrCertLoop ops env pins []

/-! ## The certificates of the old string-literal rule (task #662)

The rule (`strOfListExpand`) reduces a string literal to `String.ofList [Char.ofNat c₁, …]`; the
model needs that this application means the literal, `String.ofByteArray b"…" pt`.  Each of the
two names is certified at its own install, over its own dependencies, in the environment before
it and with the name replaced by its value.  `String.ofList`'s six certificates, by induction
over the characters: `String.ofList []` is the empty string, and `String.ofList (c :: l)` is the
UTF-8 bytes of a character `c` in front of `String.ofList l`'s, `c`'s code point read through
its projections (`charCode`) and bounded to one of the five ranges of the UTF-8 certificates.
`Char.ofNat`'s two: `Char.ofNat n` has the code point `n`, on the two valid ranges.  The proofs
come from the pin variants (`NatOpPinSet.ofListProofs`, `.charOfNatProofs`), told apart by their
type pins and, for `String.ofList`, by `List.utf8Encode`'s value (as `String`'s are).  The two
names are reserved to definitions (`natOpName`), and a definition at either that is not certified
is declined: storing it is its certificate. -/

/-- **The pinned `String.ofList` certificate statements**, over the term standing for
`String.ofList` (`ofl`): per certificate, its binders' types (the binder `i` is `fvar i`) and its
conclusion.  The empty list's: `∀ h, String.ofList [] = String.ofByteArray ⟨⟨[]⟩⟩ h`.  A range's,
`n` the code point `charCode c`: `∀ c l t h', String.ofList l = String.ofByteArray ⟨⟨t⟩⟩ h' →
(the range's `Nat.ble` bounds on n) → ∀ h, String.ofList (c :: l) = String.ofByteArray
⟨⟨bytes ++ t⟩⟩ h`, the bytes `String.utf8EncodeChar`'s, as in `strCertStmts`. -/
def ofListCertStmts (ofl : Expr) : List (List Expr × Expr) :=
  let strTy : Expr := .const stringName []
  let charTy : Expr := .const charName []
  let c : Expr := .fvar 0 charTy
  let n : Expr := charCode c
  let l : Expr := .fvar 1 listCharTy
  let listU8 : Expr := .app (.const listName [.zero]) (.const uint8Name [])
  let t : Expr := .fvar 2 listU8
  let lit : Nat → Expr := fun k => .lit (.natVal k)
  let ble2 : Expr → Expr → Expr := fun a b => .app (.app (.const natBleName []) a) b
  let eqB : Expr → Expr → Expr := fun a b =>
    .app (.app (.app (.const eqName [.succ .zero]) (.const boolName [])) a) b
  let eqS : Expr → Expr → Expr := fun a b =>
    .app (.app (.app (.const eqName [.succ .zero]) strTy) a) b
  let geq : Nat → Expr := fun k => eqB (ble2 (lit k) n) (.const boolTrueName [])
  let leq : Nat → Expr := fun k => eqB (ble2 n (lit k)) (.const boolTrueName [])
  let op2 : Name → Expr → Expr → Expr := fun c a b => .app (.app (.const c []) a) b
  let u : Expr → Expr := (.app (.const uint8OfNatName []) ·)
  let tail : Expr := u (op2 natAddName (op2 natModName n (lit 64)) (lit 128))
  let mid : Nat → Expr := fun d =>
    u (op2 natAddName (op2 natModName (op2 natDivName n (lit d)) (lit 64)) (lit 128))
  let lead : Nat → Nat → Nat → Expr := fun d m k =>
    u (op2 natAddName (op2 natModName (op2 natDivName n (lit d)) (lit m)) (lit k))
  let valid : Expr → Expr := fun bs =>
    .app (.const byteArrayIsValidUTF8Name []) (byteArrayOfList bs)
  let ofBA : Expr → Expr → Expr := fun bs h =>
    .app (.app (.const stringOfByteArrayName []) (byteArrayOfList bs)) h
  let h' : Expr := .fvar 3 (valid t)
  let heq : Expr := eqS (.app ofl l) (ofBA t h')
  let step : List Expr → List Expr → List Expr × Expr := fun hyps bs =>
    let bt := bs.foldr byteListCons t
    let h : Expr := .fvar (5 + hyps.length) (valid bt)
    ([charTy, listCharTy, listU8, valid t, heq] ++ hyps ++ [valid bt],
     eqS (.app ofl (.app (.app (.app (.const listConsName [.zero]) charTy) c) l)) (ofBA bt h))
  [([valid byteListNil],
    eqS (.app ofl (.app (.const listNilName [.zero]) charTy))
      (ofBA byteListNil (.fvar 0 (valid byteListNil)))),
   step [leq 127] [u n],
   step [geq 128, leq 2047] [lead 64 32 192, tail],
   step [geq 2048, leq 55295] [lead 4096 16 224, mid 64, tail],
   step [geq 57344, leq 65535] [lead 4096 16 224, mid 64, tail],
   step [geq 65536, leq 1114111] [lead 262144 8 240, mid 4096, mid 64, tail]]

/-- **The pinned `Char.ofNat` certificate statements**, over the term standing for `Char.ofNat`
(`ofn`): `∀ n, Nat.ble n 55295 = true → charCode (Char.ofNat n) = n` and `∀ n, Nat.ble 57344 n =
true → Nat.ble n 1114111 = true → charCode (Char.ofNat n) = n`. -/
def charOfNatCertStmts (ofn : Expr) : List (List Expr × Expr) :=
  let natTy : Expr := .const natName []
  let n : Expr := .fvar 0 natTy
  let lit : Nat → Expr := fun k => .lit (.natVal k)
  let ble2 : Expr → Expr → Expr := fun a b => .app (.app (.const natBleName []) a) b
  let eqB : Expr → Expr → Expr := fun a b =>
    .app (.app (.app (.const eqName [.succ .zero]) (.const boolName [])) a) b
  let concl : Expr :=
    .app (.app (.app (.const eqName [.succ .zero]) natTy) (charCode (.app ofn n))) n
  [([natTy, eqB (ble2 n (lit 55295)) (.const boolTrueName [])], concl),
   ([natTy, eqB (ble2 (lit 57344) n) (.const boolTrueName []),
     eqB (ble2 n (lit 1114111)) (.const boolTrueName [])], concl)]

/-- The statements at the definition of `c` (`String.ofList` or `Char.ofNat`), whose value `v`
stands for it. -/
def ofListCertStmtsAt (c : Name) (v : Expr) : List (List Expr × Expr) :=
  if c = stringOfListName then ofListCertStmts v else charOfNatCertStmts v

/-- A variant's proofs of `c`'s certificates. -/
def ofListProofsOf (ps : NatOpPinSet) (c : Name) : List Expr :=
  if c = stringOfListName then ps.ofListProofs else ps.charOfNatProofs

/-- A variant's type pins of `c`'s certificates. -/
def ofListTypePinsOf (ps : NatOpPinSet) (c : Name) : List (Name × Expr) :=
  if c = stringOfListName then ps.ofListTypePins else ps.charOfNatTypePins

/-- A proof applied to its statement's binders, `fvar i` carrying the binder `i`'s type. -/
def teleApplied : Expr → Nat → List Expr → Expr
  | e, _, [] => e
  | e, i, ty :: tys => teleApplied (.app e (.fvar i ty)) (i + 1) tys

/-- The syntactic guards of one telescope certificate: the proof is closed, level-monomorphic
and resolving, and the statement's components resolve. -/
def teleCertGuard (env : Env) (tys : List Expr) (concl proof : Expr) : Bool :=
  proof.looseBVarsBounded 0 && !proof.hasFvar && proof.allLevelParamsDefined [] &&
    proof.constsResolve env && tys.all (·.constsResolve env) && concl.constsResolve env

/-- Check telescope certificates: per certificate, the proof applied to its binders, its type
inferred and compared with the pinned conclusion by definitional equality. -/
def checkTeleCerts (ops : CheckerOps m) (env : Env) :
    List (List Expr × Expr) → List Expr → m Bool
  | [], [] => pure true
  | (tys, concl) :: srest, proof :: prest => do
    if teleCertGuard env tys concl proof then
      let tp ← ops.inferType env tys.length (teleApplied proof 0 tys)
      if ← ops.isDefEq env tys.length tp concl then checkTeleCerts ops env srest prest
      else pure false
    else pure false
  | _, _ => pure false

/-- A variant's proofs of `c`'s certificates at the definition of `c` (value `v`). -/
def ofListProofsAt (ps : NatOpPinSet) (c : Name) (v : Expr) : List Expr :=
  (ofListProofsOf ps c).map (Expr.substConstAll c v)

/-- One variant's attempt at `c`'s certificates: its type pins, for `String.ofList` the stored
`List.utf8Encode` against its pin (the variant choice of `String`'s certificates), its proofs. -/
def checkOfListCertsAt (ops : CheckerOps m) (env : Env) (c : Name) (v : Expr)
    (ps : NatOpPinSet) : m Bool := do
  if ← checkTypePins ops env (ofListTypePinsOf ps c) then
    if c = stringOfListName then
      if ← ops.isDefEq env 0 (utf8EncodeStored env) ps.ofListPin then
        checkTeleCerts ops env (ofListCertStmtsAt c v) (ofListProofsAt ps c v)
      else pure false
    else checkTeleCerts ops env (ofListCertStmtsAt c v) (ofListProofsAt ps c v)
  else pure false

/-- A variant's ground guard for `c`'s certificates. -/
def ofListPinGuard (env : Env) (c : Name) (v : Expr) (ps : NatOpPinSet) : Bool :=
  ((ofListCertStmtsAt c v).zip (ofListProofsAt ps c v)).all
      (fun p => teleCertGuard env p.1.1 p.1.2 p.2) &&
  (ofListTypePinsOf ps c).all (fun p => (env.find? p.1).isSome &&
    !(typePinStored env p.1).hasFvar && p.2.looseBVarsBounded 0 && !p.2.hasFvar &&
    p.2.constsResolve env) &&
  (if c = stringOfListName then
    ps.ofListPin.looseBVarsBounded 0 && !ps.ofListPin.hasFvar &&
      ps.ofListPin.allLevelParamsDefined [] && ps.ofListPin.constsResolve env
   else true)

/-- **The variant loop of `c`'s certificates**: the first variant whose guards pass and whose
certificates check; none is a decline. -/
def checkOfListLoop (ops : CheckerOps m) (env : Env) (c : Name) (v : Expr) :
    List NatOpPinSet → List String → m Unit
  | [], tried =>
    throw (.notImplemented s!"unsupported {c}: no pin variant's certificates \
      checked — {String.intercalate "; " tried}")
  | ps :: rest, tried =>
    if ofListPinGuard env c v ps then do
      if ← checkOfListCertsAt ops env c v ps then pure ()
      else
        checkOfListLoop ops env c v rest
          (tried ++ [s!"{ps.toolchain}: a type pin, the pin or a certificate failed"])
    else
      checkOfListLoop ops env c v rest
        (tried ++ [s!"{ps.toolchain}: certificate ground constants absent"])

/-- The constants `Char.ofNat`'s certificate statements read beyond the code point's
projections: the `Nat` literal's support, `Nat.ble`, the pinned `Eq`, `Bool` and `Bool.true`. -/
def charOfNatEnvGuard (env : Env) : Bool :=
  natLitSupported env &&
    [natBleName, eqName, boolName, boolTrueName].all (fun n => (env.find? n).isSome)

/-- **What `c`'s certificates need** (`c` `String.ofList` or `Char.ofNat`), in the environment
`env` before its definition and `env2` after: `Char : Type` and the code point's projections
(`charTowerOk`); `c` stored at its type, a level-free definition; for `String.ofList`, `String`
the literal's structure and the UTF-8 certificates' constants (`strCertEnvGuard`), for
`Char.ofNat` its statements' (`charOfNatEnvGuard`). -/
def ofListEnvOk (env env2 : Env) (c : Name) : Bool :=
  charTyOk (env.find? charName) && charTowerOk env &&
    if c = stringOfListName then
      stringOfListOk (env2.find? c) && strTableOk env && strCertEnvGuard env
    else charOfNatOk (env2.find? c) && charOfNatEnvGuard env

/-- `String.ofList`'s bytes are `List.utf8Encode`'s, at an open list `l` (`fvar 0`):
`(v l).toByteArray` against `List.utf8Encode l`.  The certificates' proofs use this equation
inside; checked first, a nonstandard value is a decline, not an ill-typed proof. -/
def ofListBytesEq (v : Expr) : Expr × Expr :=
  let l : Expr := .fvar 0 listCharTy
  (.proj stringName 0 (.app v l), .app (.const listUtf8EncodeName []) l)

/-- **The old string-literal rule's gate at a definition** (task #662): at the definition of
`String.ofList` or `Char.ofNat`, its certificates at its stored value, in the environment `env`
before it (`env2` after); what they need absent, the value nonstandard, or no variant's
certificates checking is a decline. -/
def checkOfListGate (ops : CheckerOps m) (pins : List NatOpPinSet) (env env2 : Env) (c : Name) :
    m Unit :=
  if ofListGateNames.contains c then do
    unless ofListEnvOk env env2 c do
      throw (.notImplemented s!"unsupported {c} environment (its certificates' constants)")
    match env2.find? c with
    | some (.defnInfo _ value' _) =>
      if c = stringOfListName then
        unless ← ops.isDefEq env 1 (ofListBytesEq value').1 (ofListBytesEq value').2 do
          throw (.notImplemented "nonstandard String.ofList (its bytes are not List.utf8Encode's)")
      checkOfListLoop ops env c value' pins []
    | _ => throw (.internal s!"String.ofList certificate name not stored ({c})")
  else pure ()

/-- What the declaration storing `String` reports when `String` is not the structure a string
literal is a value of (`strTableOk`). -/
def strTableError : CheckError :=
  .notImplemented "unsupported String: not the structure String.ofByteArray \
    (toByteArray : ByteArray) (isValidUTF8 : toByteArray.IsValidUTF8)"

/-- The pin-certified operations' install gate, run after the ordinary
definition check (`env2` is the already-extended environment, `env`
the pre-insertion one all checks run in): the dependency and
pinned-`Eq` guards, then the pin variants in `pins` order
(`checkDivModPinLoop`) — each variant's type pins (`checkTypePins`),
then the stored value against the variant's pin of its toolchain's own
helper-unfolded definition by definitional equality, and on a match
that variant's certificates (`checkDivModCerts`).  No variant matching is a decline (exit 2),
never a silent accept; the operation's literal fast path is enabled
exactly when a variant's certificates checked in this run.

**The variant list is a parameter** (task #304): every function from
here up to the fold takes it, and the shipped checker passes
`natOpPinSets` — so a statement about the checker can be made for an
arbitrary list, which is what the pin list being data rather than a
constant buys.  The parameter sits right after `ops` (the "how to
check" arguments) all the way up, and right after `mode` in the cached
driver. -/
def checkDivModPin (ops : CheckerOps m) (pins : List NatOpPinSet)
    (env env2 : Env) (c : Name) : m Unit := do
  if divModEnvGuard env2 c then
    match env2.find? c with
    | some (.defnInfo _ value' _) =>
      checkDivModPinLoop ops env c value' pins []
    | _ => throw (.internal s!"Nat.div/mod operation not stored ({c})")
  else throw (.notImplemented
    s!"unsupported Nat.div/mod environment ({c})")

/-- The `Lean.reduceNat`/`Lean.reduceBool` install gate, run after the
ordinary opaque check (`env2` is the already-extended environment,
`env` the pre-insertion one the comparisons run in; `value` the
declaration's witness value, checked again here — the stored
constant is an `axiomInfo`, which carries no value):

* the stored constant must carry the pinned type;
* the witness value must be definitionally equal to the build-time pin
  of the toolchain's own defining expression
  (`ConLeche/Kernel/TrustPins.lean`) — toolchain drift surfaces as a
  decline (exit 2), never silently;
* the *identity certificate*: `value x ≡ x` over an opened `fvar` at
  the element type.  This is what the model consumes
  (`EnvModel.reduce_ops`): with the operation interpreted as the
  identity, the `ofReduce*` axioms' types are trivially inhabited.  A
  certificate failure after the pin matched is an internal
  inconsistency (the pin *is* the identity function). -/
def checkReducePin (ops : CheckerOps m) (env env2 : Env) (c : Name)
    (value : Expr) : m Unit := do
  if reduceStoredOk env2 c && reduceElemOk env c then
    if reducePinGuard env c then do
      let valA := value
      let pinA := (reduceDeclPin c)
      let okPin ← ops.isDefEq env 0 valA pinA
      if okPin then do
        let x := reduceCertVar c
        let ok ← ops.isDefEq env 1 (.app valA x) x
        if ok then pure ()
        else throw (.internal
          s!"pinned compiler-trust opaque is not the identity ({c})")
      else throw (.notImplemented
        s!"unsupported compiler-trust opaque spelling ({c})")
    else throw (.notImplemented
      s!"unsupported compiler-trust opaque spelling ({c}: pin ground constants absent)")
  else throw (.notImplemented
    s!"unsupported compiler-trust opaque declaration ({c})")

/-- **A quotient record's check and install**: compared with its slot's
pin, the slots it needs stored, and installed at its own names.  A `quot`
record that does not match its pin, or comes before the slots it needs, is
rejected, as the arena and the other checkers do.  The soundness axiom
is an ordinary `axiom` for official, which accepts it at any type, so a
`Quot.sound` that does not match is declined. -/
def checkQuotRecord (env : Env) (k : QuotKind) (cv : ConstantVal) : m Env := do
  unless quotPinHit k cv do
    throw (match k with
      | .sound => .notImplemented "quotient soundness axiom mismatch"
      | _ => .invalid "quotient declaration mismatch")
  unless quotPredsOk env.find? k do
    throw (.invalid "quotient declaration before what it needs")
  unless quotFormOk env.find? k cv do
    throw (.invalid "Quot.sound's equation is at another universe than the stored Quot's type")
  installBasisDecl env (quotAt k cv)

end ConLeche
