module

public import ConLeche.Kernel.PropRead
public import ConLeche.Kernel.Basis

@[expose] public section

/-!
# The checker core's fuel-free helpers

The definitions of the core checker that mention no monad, no
`CoreFns` record and no fuel: the delta step and its readers
(`unfoldDefinition`, `unfoldableHead`, `headHint`, `sameConstHeads`),
the literal shapes and their guards (`natLitToConstructor`,
`natLitStored`, `strLitToConstructor`, `strLitStored`, `litShapeOk`,
`rawNatLit?`), the certified `Nat` operations' names, recurrences,
reducts and pins (`natOpNames`, `natDivModNames`, `natOpEquations`,
`natOpResult`, `natOpStoredOk`, …), the structure-η fabrications
(`etaProjs`, `etaFabArgsE`), the rule
data (`etaRescueTable?`, `recFireComparands`), the ι case split
(`iotaCtorNeverProp`, `iotaCase3`) and the tower entry's readers
(`projGuardRows`, `ProjEntry.typeAt`).

Split out of `ConLeche/Kernel/Core.lean` at task #305 (prep): a
relational description of the core's moves — a relation over `Expr`
and `Env` — must name these without importing the executable bodies,
and every one of them is exactly what such a relation needs.  The
bodies (`whnfCoreBody`, `whnfBody`, `inferBody`, `defeqBody`,
the knot) stay in `Core.lean`,
which re-exports this module, so every importer of `Core` sees the
names unchanged.  Nothing here was rewritten: the definitions keep
their names, docstrings, attributes and relative order.
-/

namespace ConLeche

/-- **Is the spine's head neither a λ nor a `let`** (nor a loose bound
variable)?  The io grade's claim of such a term, where the term is not
the point, is a membership of its io-inferred type (task #342 L18,
`IORel`): a hereditary claim arises only at an abstraction.  A term in
weak-head normal form that is not a λ has such a head. -/
def Expr.ioNeutral (e : Expr) : Bool :=
  match e.getAppFn with
  | .lam .. | .letE .. | .bvar _ => false
  | _ => true


/-- **Is the expression `Nat.succ x`?**  The one constructor application
whose whnf is not itself: the official kernel's whnf folds it to a
literal (`reduce_nat`'s one-argument case) when `x` reduces to one.  The
ι step's major takes that whnf (`prepareMajor`), so a counter that forces
its index through `Nat.succ` holds a literal, not a unary tower (task
#582). -/
def Expr.isNatSuccApp : Expr → Bool
  | .app (.const c []) _ => c == natSuccName
  | _ => false

/-- Is the expression headed by a stored constructor? -/
def isCtorApp (env : Env) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const c _ =>
    match env.find? c with
    | some (.ctorInfo _ _ _ _) => true
    | _ => false
  | _ => false

/-- **A stored inductive's result sort, read where it is needed**: the sort
its stored type ends in.  `none` where the type does not end in one.
Nothing about it is stored. -/
def formerResSort (ty : Expr) : Option Level :=
  match ty.piResult with
  | .sort s => some s
  | _ => none

/-- A stored former that does not show its telescope. -/
def formerDefHeaded (cv : ConstantVal) : Bool :=
  (formerResSort cv.type).isNone

/-- **The family's result-sort zero-ness datum**, read off its type; where the
sort is not read, `ifAllZero []`, "zero at every valuation", which no rescue
passes. -/
def formerZ (cvT : ConstantVal) : PropWhen :=
  match formerResSort cvT.type with
  | some s => Level.zeronessOf s
  | none => .ifAllZero []

/-- Is a stored inductive's result sort, at the given level
instantiation, provably nonzero (official `is_never_zero`)?  The
official kernel's structure rescue (`to_cnstr_when_structure`)
requires this of the major's type; `majorToCtor`'s structure-η
rescue mirrors it (`Sort u` at a concrete level such as `Unit`'s `1` passes, the
parameter `u` itself does not).  The instantiated zero-ness datum is
unsatisfiable exactly where the instantiated sort is never zero. -/
def formerNeverZero (cvT : ConstantVal) (us : List Level) : Bool :=
  (Level.substPW cvT.levelParams us (formerZ cvT)).isNever

/-- **A constructor's family**: the former and the capabilities stored at
the constructor's `induct` (the head of its type's result, `CtorWF`).
`none` where no inductive is stored there. -/
def ctorFamily (find? : Name → Option ConstantInfo) (induct : Name) :
    Option (ConstantVal × IndCaps) :=
  match find? induct with
  | some (.indInfo cvT caps) => some (cvT, caps)
  | _ => none

/-- **A recursor's majors are never proofs**, by its rules.

* Two rules or more: nothing is looked up (lean4#17491).  A recursor has rules only if it eliminates
  into every sort, and a type with two constructors has such a recursor only where its sort is never
  zero (`blockLargeElimAllowed`).
* Otherwise the family of the first rule's constructor records a sort that is never zero
  (`IndCaps.neverZero`).  A major of the recursor has that family as its type's head, so its type is
  not a proposition.

`false` claims nothing.  No theorem needs `true` to be right either: the answer only decides whether
a major is head-normalised (`majorIsProof`). -/
def rulesNeverZero (find? : Name → Option ConstantInfo) : List RecRule → Bool
  | _ :: _ :: _ => true
  | rl :: _ =>
    match find? rl.ctor with
    | some (.ctorInfo _ _ _ T) =>
      match ctorFamily find? T with
      | some (_, caps) => caps.neverZero
      | none => false
    | _ => false
  | [] => false

/-- Unfold the (application of a) definition at the head, one step.
`none` when the head is not an unfoldable constant.  **Theorems are
opaque to reduction**: a stored `thmInfo` never unfolds, so whether a
declaration type-checks never depends on a theorem's value — this
anticipates https://github.com/leanprover/lean4/pull/14896 (theorems
become opaque to the kernel: `is_delta` stops unfolding them).  The
one known input whose typing needs a theorem to unfold, the arena's
`subject-reduction-redex`, is rejected (an accept-subset of the
reference kernels until that PR lands). -/
def unfoldDefinition (env : Env) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const n us =>
    match env.find? n with
    | some (.defnInfo cv value _) =>
      if us.length = cv.levelParams.length then
        some (Expr.mkAppN (value.instantiateLevelParams cv.levelParams us)
          e.getAppArgs)
      else none
    | _ => none
  | _ => none

/-- May the delta step unfold `e`'s head — is it a constant whose
stored declaration carries a value at a matching level-parameter count
(the official kernel's `is_delta`)?  This is the *decision* the lazy
delta step takes; the unfolding itself is materialized only inside the
branch that consumes it (`unfoldDefinition`), never in both slots of a
match scrutinee.  By construction
`unfoldableHead env e = (unfoldDefinition env e).isSome`. -/
def unfoldableHead (env : Env) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const n us =>
    match env.find? n with
    | some (.defnInfo cv _ _) => us.length == cv.levelParams.length
    | _ => false
  | _ => false

/-- The reducibility hint of the constant at the head of `e` (`opaque`
when the head is not a stored definition — a theorem included, which
never unfolds). -/
def headHint (env : Env) (e : Expr) : ReducibilityHint :=
  match e.getAppFn with
  | .const n _ =>
    match env.find? n with
    | some (.defnInfo _ _ hint) => hint
    | _ => .opaque
  | _ => .opaque

/-- Are `a` and `b` applications of the *same* constant (the lazy delta
same-head short-circuit: try level and spine congruence before
unfolding both sides)?  Mirrors the official kernel's
`try_eq_const_app`: both sides must actually be applications. -/
def sameConstHeads : Expr → Expr → Bool
  | .app f₁ _, .app f₂ _ =>
    match f₁.getAppFn, f₂.getAppFn with
    | .const n₁ _, .const n₂ _ => n₁ == n₂
    | _, _ => false
  | _, _ => false

/-- The constructor form of a `Nat` literal, one layer:
`n + 1` becomes `Nat.succ (lit n)`, `0` becomes `Nat.zero` (the
official kernel's `natLitToConstructor`, used on recursor majors). -/
def natLitToConstructor (n : Nat) : Expr :=
  match n with
  | 0 => .const natZeroName []
  | k + 1 => .app (.const natSuccName []) (.lit (.natVal k))

/-- The stored `Nat` declaration has the expected shape. -/
def natIndOk : Option ConstantInfo → Bool
  | some (.indInfo cv _) =>
    cv.levelParams.isEmpty && cv.type == .sort (.succ .zero)
  | _ => false

/-- The stored `Nat.zero` declaration has the expected shape. -/
def natZeroOk : Option ConstantInfo → Bool
  | some (.ctorInfo cv _ _ _) =>
    cv.levelParams.isEmpty && cv.type == .const natName []
  | _ => false

/-- The stored `Nat.succ` declaration has the expected shape. -/
def natSuccOk : Option ConstantInfo → Bool
  | some (.ctorInfo cv _ _ _) =>
    cv.levelParams.isEmpty &&
    (match cv.type with
     | .forallE (.const c1 []) (.const c2 []) =>
       c1 == natName && c2 == natName
     | _ => false)
  | _ => false

/-- `Nat`, `Nat.zero` and `Nat.succ` are stored with exactly the expected kinds, level parameters and
types.  The model interprets a literal by iterating the `Nat.succ` value on the `Nat.zero` value and
reads those shapes off this; a certified operation's check asks it of the environment it runs at. -/
def natLitSupported (env : Env) : Bool :=
  natIndOk (env.find? natName) && natZeroOk (env.find? natZeroName) &&
    natSuccOk (env.find? natSuccName)

/-- Whether a `Nat` literal's constants are stored.  What they are is the declarations' own check
(`litShapeOk`), so this reads no type: it says only that a literal may be read at all. -/
def natLitStored (env : Env) : Bool :=
  (env.find? natName).isSome && (env.find? natZeroName).isSome && (env.find? natSuccName).isSome

/-- Whether a byte array literal's constants are stored (`natLitStored`). -/
def byteLitStored (env : Env) : Bool :=
  natLitStored env && (env.find? byteArrayName).isSome &&
    (env.find? byteArrayMkName).isSome && (env.find? arrayName).isSome &&
    (env.find? arrayMkName).isSome && (env.find? uint8Name).isSome &&
    (env.find? uint8OfNatName).isSome && (env.find? listName).isSome &&
    (env.find? listNilName).isSome && (env.find? listConsName).isSome

/-- Whether a `String` literal's constants are stored: the byte array literal's
(`byteLitStored`), `String` and `String.ofByteArray` — the constants of its meaning
(`strLitToConstructor`). -/
def strLitStored (env : Env) : Bool :=
  byteLitStored env && (env.find? stringName).isSome &&
    (env.find? stringOfByteArrayName).isSome

/-- `byteLitStored`, as a conjunction of propositions. -/
theorem byteLitStored_iff {env : Env} :
    byteLitStored env = true ↔
      (env.find? natName).isSome ∧ (env.find? natZeroName).isSome ∧
      (env.find? natSuccName).isSome ∧ (env.find? byteArrayName).isSome ∧
      (env.find? byteArrayMkName).isSome ∧ (env.find? arrayName).isSome ∧
      (env.find? arrayMkName).isSome ∧ (env.find? uint8Name).isSome ∧
      (env.find? uint8OfNatName).isSome ∧ (env.find? listName).isSome ∧
      (env.find? listNilName).isSome ∧ (env.find? listConsName).isSome := by
  simp only [byteLitStored, natLitStored, Bool.and_eq_true, and_assoc]

/-- `byteLitStored` reads only which names are found. -/
theorem byteLitStored_of_find {env env' : Env}
    (hf : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true)
    (h : byteLitStored env = true) : byteLitStored env' = true := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := byteLitStored_iff.mp h
  exact byteLitStored_iff.mpr ⟨hf _ h0, hf _ h1, hf _ h2, hf _ h3, hf _ h4, hf _ h5, hf _ h6,
    hf _ h7, hf _ h8, hf _ h9, hf _ h10, hf _ h11⟩

/-- `strLitStored`, as its parts. -/
theorem strLitStored_iff {env : Env} :
    strLitStored env = true ↔
      byteLitStored env = true ∧ (env.find? stringName).isSome ∧
        (env.find? stringOfByteArrayName).isSome := by
  simp only [strLitStored, Bool.and_eq_true, and_assoc]

/-- `strLitStored` reads only which names are found. -/
theorem strLitStored_of_find {env env' : Env}
    (hf : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true)
    (h : strLitStored env = true) : strLitStored env' = true := by
  obtain ⟨hb, hs, ho⟩ := strLitStored_iff.mp h
  exact strLitStored_iff.mpr ⟨byteLitStored_of_find hf hb, hf _ hs, hf _ ho⟩

/-- Do all constants referenced in `e` (including inside `fvar` type
annotations) resolve in `env`?  A `Nat` literal implicitly references
the `Nat` basis constants (and a `String` literal additionally the
string-support constants).  Checked once per declaration; keeps the
environment well-formedness invariant syntactic. -/
def Expr.constsResolve (env : Env) : Expr → Bool
  | .bvar _ | .sort _ => true
  | .lit (.natVal _) =>
    (env.find? natName).isSome && (env.find? natZeroName).isSome &&
      (env.find? natSuccName).isSome
  | .lit (.strVal _) =>
    -- a string literal implicitly references its meaning's constants: the
    -- byte array literal's and `String`, `String.ofByteArray`
    strLitStored env
  | .lit (.byteArrayVal _) =>
    -- a byte array literal implicitly references the `Nat` trio (its
    -- byte numerals) and the byte-array-support constants
    byteLitStored env
  | .const n _ => (env.find? n).isSome
  | .fvar _ ty => ty.constsResolve env
  | .app f a => f.constsResolve env && a.constsResolve env
  | .lam ty body | .forallE ty body =>
    ty.constsResolve env && body.constsResolve env
  | .letE ty val body =>
    ty.constsResolve env && val.constsResolve env && body.constsResolve env
  | .proj s _ e => (env.find? s).isSome && e.constsResolve env

/-- Convert a `Nat`-literal major premise to constructor form, one
layer; anything else passes through. -/
def litToCtorIfNat (env : Env) : Expr → Expr
  | .lit (.natVal n) =>
    if natLitStored env then natLitToConstructor n else .lit (.natVal n)
  | e => e

/-- A `Nat` literal reading of a whnf'd expression: literals and the
`Nat.zero` constant (the official kernel's `rawNatLitExt?`). -/
def rawNatLit? : Expr → Option Nat
  | .lit (.natVal n) => some n
  | .const c [] => if c = natZeroName then some 0 else none
  | _ => none

/-! ## String literals

A string literal means `String.ofByteArray b"…" pt`: its UTF-8 bytes as a byte array literal,
and the proof that they are valid UTF-8 (`IsModel.strLitVal`).  Nothing builds that form: only
the literal's first field reduces, to the byte array literal (`litProj?`, official's
`string_lit_bytes`, lean4#16917); its second field, a proof, does not reduce, and a recursor on
the literal goes through structure η.  What makes the literal a value of the structure
`String` (its projection table, its constructor's type, `ByteArray.IsValidUTF8`'s) and why the
bytes are valid UTF-8 (the six UTF-8 certificates) is checked once, at the declaration that
stores `String` (`checkStrGate`, `ConLeche/Kernel/Checker.lean`).  A string literal in the input
without its constants is a positively detected unsupported feature: inference *declines*
(exit 2), and so does the constant-resolution guard's error path (`unresolvedConstsErrorL`). -/

/-- The constructor form a `String` literal means, with its own second field as the proof:
`String.ofByteArray b"<the UTF-8 bytes of s>" (.proj String 1 s)`.  The checker never builds
it; the model reads the projection's reduct off it. -/
def strLitToConstructor (s : String) : Expr :=
  .app (.app (.const stringOfByteArrayName []) (.lit (.byteArrayVal s.toUTF8)))
    (.proj stringName 1 (.lit (.strVal s)))

/-- The stored `String` declaration has the expected shape
(`String : Type`, no level parameters; any constant kind). -/
def stringTyOk : Option ConstantInfo → Bool
  | some ci =>
    ci.toConstantVal.levelParams.isEmpty &&
      ci.toConstantVal.type == .sort (.succ .zero)
  | none => false

/-- The stored `List` declaration has the expected shape
`List.{p} : Type p → Type p`. -/
def listTyOk : Option ConstantInfo → Bool
  | some ci =>
    match ci.toConstantVal.levelParams with
    | [p] =>
      (match ci.toConstantVal.type with
       | .forallE (.sort u1) (.sort u2) =>
         u1 == .succ (.param p) && u2 == .succ (.param p)
       | _ => false)
    | _ => false
  | none => false

/-- The stored `List.nil` declaration has the expected shape
`List.nil.{p} : ∀ (α : Type p), List.{p} α`. -/
def listNilTyOk : Option ConstantInfo → Bool
  | some ci =>
    match ci.toConstantVal.levelParams with
    | [p] =>
      (match ci.toConstantVal.type with
       | .forallE (.sort u1) (.app (.const l1 us1) (.bvar 0)) =>
         u1 == .succ (.param p) && l1 == listName && us1 == [.param p]
       | _ => false)
    | _ => false
  | none => false

/-- The stored `List.cons` declaration has the expected shape
`List.cons.{p} : ∀ (α : Type p) (head : α) (tail : List.{p} α),
List.{p} α`. -/
def listConsTyOk : Option ConstantInfo → Bool
  | some ci =>
    match ci.toConstantVal.levelParams with
    | [p] =>
      (match ci.toConstantVal.type with
       | .forallE (.sort u1)
           (.forallE (.bvar 0)
             (.forallE (.app (.const l1 us1) (.bvar 1))
               (.app (.const l2 us2) (.bvar 2)))) =>
         u1 == .succ (.param p) && l1 == listName && l2 == listName &&
           us1 == [.param p] && us2 == [.param p]
       | _ => false)
    | _ => false
  | none => false

/-- The stored `ByteArray.IsValidUTF8` declaration has the expected shape
`ByteArray.IsValidUTF8 : ByteArray → Prop`. -/
def isValidUTF8TyOk : Option ConstantInfo → Bool
  | some ci =>
    ci.toConstantVal.levelParams.isEmpty &&
      ci.toConstantVal.type == .forallE (.const byteArrayName []) (.sort .zero)
  | none => false

/-- The stored `String.ofByteArray` declaration has the expected shape
`String.ofByteArray : (b : ByteArray) → ByteArray.IsValidUTF8 b → String`. -/
def stringOfByteArrayTyOk : Option ConstantInfo → Bool
  | some ci =>
    ci.toConstantVal.levelParams.isEmpty &&
      ci.toConstantVal.type ==
        .forallE (.const byteArrayName [])
          (.forallE (.app (.const byteArrayIsValidUTF8Name []) (.bvar 0)) (.const stringName []))
  | none => false

/-- **`String` is the structure a string literal is a value of** (checked at the declaration
that stores `String`, in the environment after it): the projection table of `String` at field 1
names `String.ofByteArray` as the level-free constructor of no parameters and two fields. -/
def strTableOk (env : Env) : Bool :=
  match env.findProj? stringName 1 with
  | some e => e.ctor == stringOfByteArrayName && e.numParams == 0 && e.numFields == 2 &&
      e.levelParams.isEmpty
  | none => false

/-- **The check after the declaration storing `String`**: `String` is the structure a string
literal is a value of (`strTableOk`), and the literal's constants are stored. -/
def strGateOk (env : Env) : Bool := strTableOk env && strLitStored env

/-- Does the declaration store a constant named `String`?  (The installer stores a record under
its own name, so this reads the records' names; a quotient record stores a pinned quotient
name.) -/
def declStoresString : Declaration → Bool
  | .indDecl block _ => block.any (·.name == stringName)
  | .quotDecl _ _ => false
  | .axiomDecl cv | .defnDecl cv .. | .thmDecl cv .. | .opaqueDecl cv .. => cv.name == stringName

/-! ## The old string-literal rule (task #662)

Official v4.36's `try_string_lit_expansion`, dropped by lean4#16917 and kept here as a bolt-on
for the proofs older toolchains produce: a string literal against an application of the constant
`String.ofList` is compared as `String.ofList [Char.ofNat c₁, …]` (`strLitOfList`).  The rule
reads `ofListOn`: `String` is the literal's structure (`strTableOk`), `Char : Type`, and
`String.ofList : List Char → String` and `Char.ofNat : Nat → Char` are stored as definitions.
Why `String.ofList [Char.ofNat c₁, …]` means the literal is checked at the install of each of the
two, over its own dependencies (`checkOfListGate`, `ConLeche/Kernel/Checker.lean`): the two names
are reserved to definitions (`natOpName`), and a definition at either is certified or declined,
so storing it is its certificate. -/

/-- **The literal's old constructor form**: `String.ofList (List.cons.{0} Char (Char.ofNat (lit
c₁)) (… (List.nil.{0} Char)))` — official v4.36's `string_lit_to_constructor`. -/
def strLitOfList (s : String) : Expr :=
  .app (.const stringOfListName []) <|
    s.toList.foldr
      (init := .app (.const listNilName [.zero]) (.const charName []))
      fun c e =>
        .app (.app (.app (.const listConsName [.zero]) (.const charName []))
          (.app (.const charOfNatName []) (.lit (.natVal c.toNat)))) e

/-- The stored `Char` declaration has the expected shape (`Char : Type`, no level parameters). -/
def charTyOk : Option ConstantInfo → Bool
  | some ci =>
    ci.toConstantVal.levelParams.isEmpty &&
      ci.toConstantVal.type == .sort (.succ .zero)
  | none => false

/-- `List.{0} Char`. -/
def listCharTy : Expr := .app (.const listName [.zero]) (.const charName [])

/-- The stored `Char.ofNat` is a level-free definition `Char.ofNat : Nat → Char` (its value is
the certificates' business). -/
def charOfNatOk : Option ConstantInfo → Bool
  | some (.defnInfo cv _ _) =>
    cv.levelParams.isEmpty && cv.type == .forallE (.const natName []) (.const charName [])
  | _ => false

/-- The stored `String.ofList` is a level-free definition `String.ofList : List.{0} Char → String`
(its value is the certificates' business). -/
def stringOfListOk : Option ConstantInfo → Bool
  | some (.defnInfo cv _ _) =>
    cv.levelParams.isEmpty && cv.type == .forallE listCharTy (.const stringName [])
  | _ => false

/-- **The old string-literal rule's guard**: `String` is the literal's structure,
`String.ofList : List Char → String` and `Char.ofNat : Nat → Char` definitions, `Char : Type`.
Each of the two definitions was certified at its install (`checkOfListGate`). -/
def ofListOn (env : Env) : Bool :=
  strTableOk env && stringOfListOk (env.find? stringOfListName) &&
    charOfNatOk (env.find? charOfNatName) && charTyOk (env.find? charName)

/-- **The old rule's expansion** (`lazyDeltaStep`): a string literal `a` against an application
`b` of the constant `String.ofList` expands to `strLitOfList`, where `ofListOn` holds.  The
comparison then has `String.ofList` on both sides, and lazy delta's same-head shortcut compares the
character lists before either side unfolds. -/
def strOfListExpand (env : Env) : Expr → Expr → Option Expr
  | .lit (.strVal s), .app (.const c []) _ =>
    if c == stringOfListName && ofListOn env then some (strLitOfList s) else none
  | _, _ => none

/-- **The names certified for the old string-literal rule**: reserved to definitions (`natOpName`),
and a definition at either checks its own certificates at its install (`checkOfListGate`). -/
def ofListGateNames : List Name := [stringOfListName, charOfNatName]

/-! ## Byte array literals (lean4#16917)

A byte array literal means its constructor form
`ByteArray.mk (Array.mk.{0} UInt8 [UInt8.ofNat (lit b₁), …])` (`byteLitToConstructor`), but
nothing builds that form: only its projection reduces, to the field `byteLitData`
(official's `byte_array_lit_data`, the reduct of `reduce_proj_core` at `ByteArray`'s field 0).
A recursor on a byte array literal goes through structure η, as on any value of an η
structure.  The literal's names are pinned like the string literal's: a declaration at one of
them has exactly the expected type (`litShapeOk`). -/

/-- The field of a byte array literal: `Array.mk.{0} UInt8 (List.cons.{0} UInt8 (UInt8.ofNat
(lit b₁)) (… (List.nil.{0} UInt8)))` — official's `byte_array_lit_data`, the reduct of the
literal's projection at `ByteArray`'s field 0. -/
def byteLitData (b : ByteArray) : Expr :=
  .app (.app (.const arrayMkName [.zero]) (.const uint8Name [])) <|
    b.data.toList.foldr
      (init := .app (.const listNilName [.zero]) (.const uint8Name []))
      fun x e =>
        .app (.app (.app (.const listConsName [.zero]) (.const uint8Name []))
          (.app (.const uint8OfNatName []) (.lit (.natVal x.toNat)))) e

/-- The constructor form a byte array literal means: `ByteArray.mk (byteLitData b)`
(`IsModel.byteLitVal`).  The checker never builds it; the model reads the projection's
reduct off it. -/
def byteLitToConstructor (b : ByteArray) : Expr :=
  .app (.const byteArrayMkName []) (byteLitData b)

/-- **`ByteArray` is the structure a byte array literal's projection reads**: the projection
table of `ByteArray` at field 0 names `ByteArray.mk` as the level-free constructor of no
parameters and one field.  Asked where the projection fires, one table lookup. -/
def byteTableOk (env : Env) : Bool :=
  match env.findProj? byteArrayName 0 with
  | some e => e.ctor == byteArrayMkName && e.numParams == 0 && e.numFields == 1 &&
      e.levelParams.isEmpty
  | none => false

/-- **The projection of a literal** (lean4#16917, official's `reduce_proj_core`): field 0 of
`String` at a string literal is the byte array literal of its UTF-8 bytes; field 0 of
`ByteArray` at a byte array literal is `byteLitData`.  Each where the literal's constants are
stored and its structure's table is the expected one (`strTableOk`, `byteTableOk`).  `none`
everywhere else: field 1 of a string literal, a proof, does not reduce, and neither does a
literal's projection at another structure. -/
def litProj? (env : Env) (sn : Name) (i : Nat) : Expr → Option Expr
  | .lit (.strVal s) =>
    if sn == stringName && i == 0 && strLitStored env && strTableOk env then
      some (.lit (.byteArrayVal s.toUTF8))
    else none
  | .lit (.byteArrayVal b) =>
    if sn == byteArrayName && i == 0 && byteLitStored env && byteTableOk env then
      some (byteLitData b)
    else none
  | _ => none

/-- The stored `ByteArray` declaration has the expected shape (`ByteArray : Type`). -/
def byteArrayTyOk : Option ConstantInfo → Bool
  | some ci =>
    ci.toConstantVal.levelParams.isEmpty &&
      ci.toConstantVal.type == .sort (.succ .zero)
  | none => false

/-- The stored `UInt8` declaration has the expected shape (`UInt8 : Type`). -/
def uint8TyOk : Option ConstantInfo → Bool
  | some ci =>
    ci.toConstantVal.levelParams.isEmpty &&
      ci.toConstantVal.type == .sort (.succ .zero)
  | none => false

/-- The stored `Array` declaration has the expected shape
`Array.{p} : Type p → Type p`. -/
def arrayTyOk : Option ConstantInfo → Bool
  | some ci =>
    match ci.toConstantVal.levelParams with
    | [p] =>
      (match ci.toConstantVal.type with
       | .forallE (.sort u1) (.sort u2) =>
         u1 == .succ (.param p) && u2 == .succ (.param p)
       | _ => false)
    | _ => false
  | none => false

/-- The stored `Array.mk` declaration has the expected shape
`Array.mk.{p} : ∀ (α : Type p) (toList : List.{p} α), Array.{p} α`. -/
def arrayMkTyOk : Option ConstantInfo → Bool
  | some ci =>
    match ci.toConstantVal.levelParams with
    | [p] =>
      (match ci.toConstantVal.type with
       | .forallE (.sort u1)
           (.forallE (.app (.const l1 us1) (.bvar 0)) (.app (.const a1 us2) (.bvar 1))) =>
         u1 == .succ (.param p) && l1 == listName && a1 == arrayName &&
           us1 == [.param p] && us2 == [.param p]
       | _ => false)
    | _ => false
  | none => false

/-- The stored `ByteArray.mk` declaration has the expected shape
`ByteArray.mk : Array.{0} UInt8 → ByteArray`. -/
def byteArrayMkTyOk : Option ConstantInfo → Bool
  | some ci =>
    ci.toConstantVal.levelParams.isEmpty &&
      (match ci.toConstantVal.type with
       | .forallE (.app (.const a1 us1) (.const u1 [])) (.const b1 []) =>
         a1 == arrayName && us1 == [.zero] && u1 == uint8Name && b1 == byteArrayName
       | _ => false)
  | none => false

/-- The stored `UInt8.ofNat` declaration has the expected shape `UInt8.ofNat : Nat → UInt8`. -/
def uint8OfNatTyOk : Option ConstantInfo → Bool
  | some ci =>
    ci.toConstantVal.levelParams.isEmpty &&
      (match ci.toConstantVal.type with
       | .forallE (.const c1 []) (.const c2 []) =>
         c1 == natName && c2 == uint8Name
       | _ => false)
  | none => false

/-- `natLitSupported` plus `ByteArray`, `ByteArray.mk`, `Array`, `Array.mk`, `UInt8`,
`UInt8.ofNat`, `List`, `List.nil` and `List.cons` stored with exactly the expected level
parameters and types: the model interprets a byte array literal through the values of these
constants and reads those shapes off this. -/
def byteLitSupported (env : Env) : Bool :=
  natLitSupported env &&
    byteArrayTyOk (env.find? byteArrayName) &&
    byteArrayMkTyOk (env.find? byteArrayMkName) &&
    arrayTyOk (env.find? arrayName) &&
    arrayMkTyOk (env.find? arrayMkName) &&
    uint8TyOk (env.find? uint8Name) &&
    uint8OfNatTyOk (env.find? uint8OfNatName) &&
    listTyOk (env.find? listName) &&
    listNilTyOk (env.find? listNilName) &&
    listConsTyOk (env.find? listConsName)

/-- `byteLitSupported` plus `String` and `String.ofByteArray` stored with exactly the expected
level parameters and types: the model interprets a string literal through the values of these
constants and reads those shapes off this (with what the declaration storing `String` checked:
`strTableOk`, `ByteArray.IsValidUTF8`'s type and the UTF-8 certificates). -/
def strLitSupported (env : Env) : Bool :=
  byteLitSupported env && stringTyOk (env.find? stringName) &&
    stringOfByteArrayTyOk (env.find? stringOfByteArrayName)

/-- **The shape a declaration at a literal's name must have**: what a literal's meaning reads off
it, its level parameters and type.  Checked at the declaration, once; nothing at a literal's use
compares a stored type.  A declaration check cannot show a kind, so the three `Nat` names are read
at the kinds their guards ask for; what they are beyond their types is the pinned `Nat` block's
(`basisNamesOk`). -/
def litShapeOk (c : ConstantInfo) : Bool :=
  if c.name = natName then natIndOk (some (.indInfo c.toConstantVal {}))
  else if c.name = natZeroName then natZeroOk (some (.ctorInfo c.toConstantVal 0 0 natName))
  else if c.name = natSuccName then natSuccOk (some (.ctorInfo c.toConstantVal 0 1 natName))
  else if c.name = stringName then stringTyOk (some c)
  else if c.name = stringOfByteArrayName then stringOfByteArrayTyOk (some c)
  else if c.name = listName then listTyOk (some c)
  else if c.name = listNilName then listNilTyOk (some c)
  else if c.name = listConsName then listConsTyOk (some c)
  else if c.name = byteArrayName then byteArrayTyOk (some c)
  else if c.name = byteArrayMkName then byteArrayMkTyOk (some c)
  else if c.name = arrayName then arrayTyOk (some c)
  else if c.name = arrayMkName then arrayMkTyOk (some c)
  else if c.name = uint8Name then uint8TyOk (some c)
  else if c.name = uint8OfNatName then uint8OfNatTyOk (some c)
  else true

/-! ## Structural-Nat literal acceleration

The official kernel accelerates the structural `Nat` operations on
literals (GMP-backed there).  Here the fast path is *certified*: an
operation participates only when its defining recurrence equations
hold by definitional equality — checked once, at its check: `checkDecl`
positively rejects a nonstandard definition under one of these names,
so *presence in the store is the certificate* (no runtime flag, no
re-checking; a reduction-time re-check would in fact livelock — the
certification's own `pred zero` equation re-enters the fast path).

The certification runs in the environment *before* the operation is
stored, on the equations with the operation's self-references replaced
by its stored definition value (`Expr.substConst0`): running it
after insertion would let the operation's own just-enabled fast path
discharge its all-literal-argument equations (`pred zero ≡ zero`,
`beq zero zero ≡ true`) vacuously — accepting definitions that
disagree with the fast path on those points, which is unsound.  The
install also pins the operation's type to the expected
`Nat → … → Nat`/`Bool` shape (`natOpStoredOk`): the model reads the
operations' function-space memberships off these shapes.  Its
dependencies need only be stored (`natOpGuard`): each is pinned and
certified by its own install.

The environment model carries the matching semantic clause: a stored
definition under one of these names satisfies its recurrences, from
which meta-level induction over the literal yields the computed
value.  WF-recursive operations (`div`, `mod`, `gcd`) and string
literals are deferred. -/

def natPredName : Name := natName.str "pred"
def natAddName : Name := natName.str "add"
def natSubName : Name := natName.str "sub"
def natMulName : Name := natName.str "mul"
def natPowName : Name := natName.str "pow"
def natBeqName : Name := natName.str "beq"
def natBleName : Name := natName.str "ble"
def natDivName : Name := natName.str "div"
def natModName : Name := natName.str "mod"
def natGcdName : Name := natName.str "gcd"
def natLandName : Name := natName.str "land"
def natLorName : Name := natName.str "lor"
def natXorName : Name := natName.str "xor"
def natShiftLeftName : Name := natName.str "shiftLeft"
def natShiftRightName : Name := natName.str "shiftRight"
def boolName : Name := .str .anonymous "Bool"

/-- `eagerReduce` (`Init/Core.lean`: `def eagerReduce (a : α) : α := a`),
the gadget that sets the official kernel's eager flag (task #353). -/
def eagerReduceName : Name := .str .anonymous "eagerReduce"

/-- Is `e` of the form `eagerReduce _ _` — official `is_eager_reduce`
(`type_checker.cpp`): the head constant `eagerReduce`, exactly two
arguments, any universe levels. -/
@[inline] def Expr.isEagerReduce : Expr → Bool
  | .app (.app (.const c _) _) _ => c == eagerReduceName
  | _ => false
def boolTrueName : Name := boolName.str "true"
def boolFalseName : Name := boolName.str "false"


/-- The certified structural-`Nat` operations.  Six of them
(`add sub mul pow beq ble`) carry a literal fast path; `Nat.pred` is
here without one — it has no fast path (official's `reduce_nat` folds
nothing unary but `Nat.succ`), but `Nat.sub`'s recurrence
`sub x (succ y) = pred (sub x y)` names it, so its own recurrences
must be certified for `sub`'s literal fold to be sound. -/
def natOpNames : List Name :=
  [natPredName, natAddName, natSubName, natMulName, natPowName,
   natBeqName, natBleName]

/-- The WF-recursive operations with a *pinned-declaration* certified
fast path: at its check, `checkDecl` compares the stream's definition
against a vendored pin of the toolchain's own (helper-unfolded)
definition by definitional equality, and then checks the pinned
`Nat.ble`-guarded characterization certificates
(`ConLeche/Kernel/NatOpPins.lean`) like theorem declarations — without
installing them.  Presence in the store is therefore again the
capability: a stored operation under one of these names has passed pin
and certificates, or the install declined.  (The family: every pin-certified WF-recursive kernel-accelerated `Nat`
operation, `Nat.div` and `Nat.mod` among them; official folds no unary
operation but `Nat.succ`.) -/
def natDivModNames : List Name :=
  [natDivName, natModName, natGcdName, natLandName, natLorName,
   natXorName, natShiftLeftName, natShiftRightName]

/-- `ByteArray.size`, computed on a byte array literal (lean4#16917). -/
def byteArraySizeName : Name := byteArrayName.str "size"

/-- `ByteArray.getAsNat!`, computed on a byte array literal and a `Nat` literal (lean4#16917). -/
def byteArrayGetAsNatName : Name := byteArrayName.str "getAsNat!"

/-- **The certified byte array operations** (lean4#16917): official's `reduce_nat` computes
`ByteArray.size` on a byte array literal and `ByteArray.getAsNat!` on a byte array literal and
a `Nat` literal; `UInt8.ofNat` builds a literal's bytes.  Certified like the structural `Nat`
operations: at the definition's check, its recurrences (`byteOpEquations`) hold by
definitional equality and its type is pinned, so presence in the store is the certificate. -/
def byteOpNames : List Name := [byteArraySizeName, byteArrayGetAsNatName, uint8OfNatName]

/-- **The certified operations' names**: the fast path fires on them by name, so only a
definition may take one, and its job holds it to the pin; any other declaration at such a
name is refused (`checkConstantVal`, `reservedRecName`). -/
def natOpName (n : Name) : Bool :=
  natOpNames.contains n || natDivModNames.contains n || byteOpNames.contains n ||
    ofListGateNames.contains n

/-- The byte array operations are no structural `Nat` operations. -/
theorem natOp_false_of_byteOp {c : Name} (h : byteOpNames.contains c = true) :
    natOpNames.contains c = false ∧ natDivModNames.contains c = false := by
  simp only [byteOpNames, List.contains_cons, List.contains_nil, Bool.or_false,
    Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl | rfl <;> decide

/-! ## The names the environment's own guards look up

`natLitStored`, `byteLitStored` and `strLitStored` decide whether a literal may be READ,
by looking fixed names up in the store; `litShapeOk` says what a
declaration at one of them is.  Three of them (`Nat`, `Nat.zero`,
`Nat.succ`) are reserved basis names, so only the pinned `Nat` block can
fill them (`basisNamesOk`); the others — `String`, `String.ofByteArray`, `List`, `List.nil`,
`List.cons` and the byte array literal's — are ORDINARY stream
declarations, and a stream is free to install them (it must: that is how
a stream earns literals).

What must not happen is a *recursor* taking one of these names: it would
never pass the shape test as what it is.  The block's check refuses such
a name outright (`blockRecNamesUnreserved`,
`ConLeche/Kernel/Inductives/BlockShape.lean`). -/

/-- The names whose declarations `litShapeOk` pins: the `Nat` guard's three, `String`,
`String.ofByteArray`, the `List` trio and the byte array literal's six. -/
def litGuardNames : List Name :=
  [natName, natZeroName, natSuccName,
   stringName, stringOfByteArrayName, listName, listNilName, listConsName,
   byteArrayName, byteArrayMkName, arrayName, arrayMkName, uint8Name, uint8OfNatName]

/-- **A name no block RECURSOR may take**: one a literal guard looks
up, one of the certified `Nat` or byte array operations (whose presence
in the store IS their certificate, so a recursor stored under such a name
would claim a capability nothing certified), or `Bool` and its two constructors, whose stored entries the
certified operations' guards read (`natOpTyPinned`, `natOpGuard`; task
#431: the stored recursors replace the generated ones' types, which
must not move a guard).  Type formers and constructors are NOT held to this — a
stream must be able to declare `List`, `List.cons` and `Nat.add` —
which is why the block install spends this predicate on the recursors
alone.  The basis names are `basisNamesOk`'s: a pinned block's own
recursor carries one, and no other declaration may. -/
def reservedRecName (n : Name) : Bool :=
  litGuardNames.contains n ||
    natOpNames.contains n || natDivModNames.contains n || byteOpNames.contains n ||
    ofListGateNames.contains n ||
    n == boolName || n == boolTrueName || n == boolFalseName

/-- The operations (transitively) involved in `c`'s recurrences. -/
def natOpDeps (c : Name) : List Name :=
  if c = natPredName then [natPredName]
  else if c = natAddName then [natAddName]
  else if c = natSubName then [natPredName, natSubName]
  else if c = natMulName then [natAddName, natMulName]
  else if c = natPowName then [natAddName, natMulName, natPowName]
  else if c = natBeqName then [natBeqName]
  else if c = natBleName then [natBleName]
  else if c = natDivName then [natPredName, natSubName, natBleName, natDivName]
  else if c = natModName then [natPredName, natSubName, natBleName, natModName]
  else if c = natGcdName then [natBleName, natModName, natGcdName]
  else if c = natLandName then
    [natAddName, natMulName, natBleName, natDivName, natModName, natLandName]
  else if c = natLorName then
    [natAddName, natSubName, natMulName, natBleName, natDivName, natModName,
     natLorName]
  else if c = natXorName then
    [natAddName, natMulName, natBleName, natDivName, natModName, natXorName]
  else if c = natShiftLeftName then
    [natSubName, natMulName, natBleName, natShiftLeftName]
  else if c = natShiftRightName then
    [natSubName, natBleName, natDivName, natShiftRightName]
  else []

/-- The defining recurrence equations of a structural-Nat operation,
over constructor forms with free variables `d`, `d + 1` (the equation
sides are binder-free). -/
def natOpEquations (d : Nat) (c : Name) : List (Expr × Expr) :=
  let natTy : Expr := .const natName []
  let x : Expr := .fvar d natTy
  let y : Expr := .fvar (d + 1) natTy
  let z : Expr := .const natZeroName []
  let s : Expr → Expr := (.app (.const natSuccName []) ·)
  let ap1 : Name → Expr → Expr := fun n a => .app (.const n []) a
  let ap2 : Name → Expr → Expr → Expr := fun n a b =>
    .app (.app (.const n []) a) b
  let bT : Expr := .const boolTrueName []
  let bF : Expr := .const boolFalseName []
  if c = natPredName then
    [(ap1 c z, z), (ap1 c (s x), x)]
  else if c = natAddName then
    [(ap2 c x z, x), (ap2 c x (s y), s (ap2 c x y))]
  else if c = natSubName then
    [(ap2 c x z, x), (ap2 c x (s y), ap1 natPredName (ap2 c x y))]
  else if c = natMulName then
    [(ap2 c x z, z), (ap2 c x (s y), ap2 natAddName (ap2 c x y) x)]
  else if c = natPowName then
    [(ap2 c x z, s z), (ap2 c x (s y), ap2 natMulName (ap2 c x y) x)]
  else if c = natBeqName then
    [(ap2 c z z, bT), (ap2 c z (s y), bF), (ap2 c (s x) z, bF),
     (ap2 c (s x) (s y), ap2 c x y)]
  else if c = natBleName then
    [(ap2 c z y, bT), (ap2 c (s x) z, bF), (ap2 c (s x) (s y), ap2 c x y)]
  else []

/-! ## The maximum `Nat` size

The official kernel refuses a `Nat` numeral larger than a byte bound
(`g_nat_max_size`, `LEAN_NAT_MAX_SIZE`, default 128 MiB;
`src/kernel/type_checker.cpp`, lean4#14849) at the four places one
enters or grows: a literal it infers (`infer_lit`), the results of
`Nat.succ`, `Nat.add`, `Nat.sub` and `Nat.mul` (`reduce_nat`,
`reduce_bin_nat_op`, measured after computing: their operands are
bounded already), and `Nat.pow` and `Nat.shiftLeft` (`reduce_pow`,
`reduce_shiftLeft`, estimated from the operands before computing: the
result can be exponentially larger).  Those two also refuse a second
argument above `UINT_MAX`.  Each refusal is a kernel exception, so the
declaration is rejected; here it is `.invalid` (exit 1).

The bound is part of the core's configuration (`CoreConfig.maxNatSize`), and the specification
refuses where the cached core does.  The rules below are stated by the operation's name, as
`natOpResult` is; the cached core's fast form over `NatBinOp` (`natOpRefusal`,
`ConLeche/Cached/StateC.lean`) is proved equal. -/

/-- The official kernel's size of a numeral in bytes
(`lean_nat_size_in_bytes`): one machine word for a scalar, the limbs
for a GMP number — 8 bytes per started 64 bits, and at least 8. -/
def natSizeBytes (n : Nat) : Nat := 8 * (n.log2 / 64 + 1)

/-- The largest exponent / shift amount the official kernel evaluates
(`get_count_arg`: it must fit in a 32-bit unsigned integer). -/
def natCountMax : Nat := 4294967295

/-- Official's `check_nat_size` message. -/
def natNumeralTooBig : CheckError :=
  .invalid "the kernel refused a `Nat` numeral because its size exceeds the maximum; \
    raise it with --max-nat-size"

/-- Official's `get_count_arg` message. -/
def natCountTooBig (op : String) : CheckError :=
  .invalid s!"the kernel refused to evaluate `{op}` because its second argument does not fit \
    in a 32-bit unsigned integer"

/-- Official's `reduce_pow` message. -/
def natPowTooBig : CheckError :=
  .invalid "the kernel refused to evaluate `Nat.pow` because the result would \
    exceed the maximum numeral size; raise it with --max-nat-size"

/-- **The refusal before computing** `c a b` at the maximum size `maxNatSize`
(official `reduce_pow`, `reduce_shiftLeft`): `none` lets the operation
compute.  `a ^ b` has at most `natSizeBytes a * b` bytes, and a base
`≤ 1` gives `0` or `1`; `a <<< b` has about `natSizeBytes a + b / 8`
bytes, and `0 <<< b = 0`. -/
def natNameRefusal (maxNatSize : Nat) (c : Name) (a b : Nat) : Option CheckError :=
  if c = natPowName then
    if b > natCountMax then some (natCountTooBig "Nat.pow")
    else if a > 1 && b != 0 && natSizeBytes a > maxNatSize / b then some natPowTooBig
    else none
  else if c = natShiftLeftName then
    if a = 0 then none
    else if b > natCountMax then some (natCountTooBig "Nat.shiftLeft")
    else if natSizeBytes a + b / 8 + 1 > maxNatSize then some natNumeralTooBig
    else none
  else none

/-- **The refusal after computing** (official `reduce_bin_nat_op`'s
`check_size`): the result `x` of `c`, a `Nat.add`, `Nat.sub` or
`Nat.mul`, is a numeral above the maximum size. -/
def natNameResultRefused (maxNatSize : Nat) (c : Name) (x : Expr) : Bool :=
  if c = natAddName ∨ c = natSubName ∨ c = natMulName then
    match x with
    | .lit (.natVal n) => natSizeBytes n > maxNatSize
    | _ => false
  else false

/-- The reduct of op `c` on literal arguments (`pred` ignores the
second slot): the computation itself, at any size.  The official kernel's
maximum `Nat` size, which refuses a computation that would be too large,
is `natNameRefusal` and `natNameResultRefused`, which `reduceNat` applies around it. -/
def natOpResult (c : Name) (a b : Nat) : Option Expr :=
  if c = natPredName then some (.lit (.natVal (a - 1)))
  else if c = natAddName then some (.lit (.natVal (a + b)))
  else if c = natSubName then some (.lit (.natVal (a - b)))
  else if c = natMulName then some (.lit (.natVal (a * b)))
  else if c = natPowName then some (.lit (.natVal (a ^ b)))
  else if c = natDivName then some (.lit (.natVal (a / b)))
  else if c = natModName then some (.lit (.natVal (a % b)))
  else if c = natGcdName then some (.lit (.natVal (Nat.gcd a b)))
  else if c = natLandName then some (.lit (.natVal (Nat.land a b)))
  else if c = natLorName then some (.lit (.natVal (Nat.lor a b)))
  else if c = natXorName then some (.lit (.natVal (Nat.xor a b)))
  else if c = natShiftLeftName then
    some (.lit (.natVal (Nat.shiftLeft a b)))
  else if c = natShiftRightName then
    some (.lit (.natVal (Nat.shiftRight a b)))
  else if c = natBeqName then
    some (.const (if a = b then boolTrueName else boolFalseName) [])
  else if c = natBleName then
    some (.const (if a <= b then boolTrueName else boolFalseName) [])
  else none

/-- Stored-constant guards for op `c`: the `Nat` basis, every
dependency stored, and (for the `Bool`-valued ops and
the `ble`-guarded `div`/`mod`, whose semantic clauses mention the
`Bool` constructor values) the `Bool` constructors stored, level-free,
at the type `Bool` itself (their values must be members of `Bool`'s,
so that a recurrence `beq 0 0 = true` relates two members of one
type).

A dependency is only required to be stored: what kind of constant it
is, its level parameters and its type are its own job's business.  At
a certified operation's name nothing but a definition is accepted, and
a definition there runs the operation's own install check, which pins
its type (`natOpStoredOk`) and certifies its recurrences.  Storedness
is what that leaves: an absent dependency would let a certificate pass
over a name with nothing behind it. -/
def natOpGuard (env : Env) (c : Name) : Bool :=
  natLitSupported env &&
  (natOpDeps c).all (fun n => (env.find? n).isSome) &&
  (if c = natBeqName || c = natBleName || natDivModNames.contains c then
    (match env.find? boolTrueName with
      | some ci => ci.toConstantVal.levelParams.isEmpty &&
          ci.toConstantVal.type == .const boolName []
      | none => false) &&
    (match env.find? boolFalseName with
      | some ci => ci.toConstantVal.levelParams.isEmpty &&
          ci.toConstantVal.type == .const boolName []
      | none => false)
   else true)

/-- Substitute the level-monomorphic constant `n` by `r` through an
application spine and projections (the certification equations' self-references; the
equation sides are binder-free, so only `app` and `proj` recurse). -/
def Expr.substConst0 (n : Name) (r : Expr) : Expr → Expr
  | .const c us => if c = n ∧ us = [] then r else .const c us
  | .app f a => .app (Expr.substConst0 n r f) (Expr.substConst0 n r a)
  | .proj s i e => .proj s i (Expr.substConst0 n r e)
  | e => e

/-- Substitute the level-monomorphic constant `n` by the *closed* term
`r` everywhere, including under binders (the div/mod certificate
statements' and proofs' references to the pinned operation; `r` being
closed, no lifting is needed).  `fvar` annotations are not entered:
the substitution runs on closed input terms only. -/
def Expr.substConstAll (n : Name) (r : Expr) : Expr → Expr
  | .const c us => if c = n ∧ us = [] then r else .const c us
  | .app f a => .app (Expr.substConstAll n r f) (Expr.substConstAll n r a)
  | .lam ty b =>
    .lam (Expr.substConstAll n r ty) (Expr.substConstAll n r b)
  | .forallE ty b =>
    .forallE (Expr.substConstAll n r ty) (Expr.substConstAll n r b)
  | .letE ty v b =>
    .letE (Expr.substConstAll n r ty) (Expr.substConstAll n r v)
      (Expr.substConstAll n r b)
  | .proj s i e => .proj s i (Expr.substConstAll n r e)
  | e => e

/-- The pinned codomain of a structural-Nat operation: `Bool` (itself
stored level-monomorphically at type `Sort 1`) for the comparisons,
`Nat` otherwise. -/
def natOpCod (env : Env) (c : Name) (e : Expr) : Bool :=
  if c = natBeqName || c = natBleName then
    e == .const boolName [] &&
    (match env.find? boolName with
     | some ci => ci.toConstantVal.levelParams.isEmpty &&
         ci.toConstantVal.type == .sort (.succ .zero)
     | none => false)
  else e == .const natName []

/-- The pinned type of a certified `Nat` operation:
`Nat → Nat` for the unary `pred`, `Nat → Nat → Nat` for the arithmetic
operations, `Nat → Nat → Bool` for the comparisons.  The model reads
the operations' function-space memberships off this shape. -/
def natOpTyPinned (env : Env) (c : Name) (ty : Expr) : Bool :=
  if c = natPredName then
    match ty with
    | .forallE dom body =>
      dom == .const natName [] && natOpCod env c body
    | _ => false
  else
    match ty with
    | .forallE dom (.forallE dom2 body) =>
      dom == .const natName [] && dom2 == .const natName [] &&
      natOpCod env c body
    | _ => false

/-- Op `n` is stored as a level-monomorphic definition with the pinned
type. -/
def natOpStoredOk (env : Env) (n : Name) : Bool :=
  match env.find? n with
  | some (.defnInfo cv _ _) =>
    cv.levelParams.isEmpty && natOpTyPinned env n cv.type
  | _ => false

/-! ## The certified byte array operations (lean4#16917)

`ByteArray.size`, `ByteArray.getAsNat!` and `UInt8.ofNat` are certified as the structural `Nat`
operations are: at the definition's check, in the environment before it is stored, its
recurrences hold by definitional equality, its self-references replaced by its value, and its
type is pinned (`byteOpTy`).  The recurrences are stated over the constructor form of a byte
array (`byteLitToConstructor`'s shape) with free variables for a byte `x : UInt8`, a byte list
`l : List UInt8` and an index or number `i : Nat`.  A byte's number is read through the
projections `x.toBitVec.toFin.val` (`byteNat`): `getAsNat!` of a list headed by `x` at `0` is
`byteNat x`, and `byteNat (UInt8.ofNat i)` is `Nat.mod i 256`.  Each operation is certified
over its own dependencies: `getAsNat!` does not name `UInt8.ofNat`, and `UInt8.ofNat` names
the certified `Nat.mod`, which it depends on. -/

/-- The constructor form of a byte array over the byte list `l`:
`ByteArray.mk (Array.mk.{0} UInt8 l)`. -/
def byteArrayOfList (l : Expr) : Expr :=
  .app (.const byteArrayMkName []) (.app (.app (.const arrayMkName [.zero]) (.const uint8Name [])) l)

/-- `List.cons.{0} UInt8 x l`. -/
def byteListCons (x l : Expr) : Expr :=
  .app (.app (.app (.const listConsName [.zero]) (.const uint8Name [])) x) l

/-- `List.nil.{0} UInt8`. -/
def byteListNil : Expr := .app (.const listNilName [.zero]) (.const uint8Name [])

/-- A byte's number, `x.toBitVec.toFin.val`, as three projections (field 0 of `UInt8`, of
`BitVec`, of `Fin`). -/
def byteNat (x : Expr) : Expr :=
  .proj finName 0 (.proj bitVecName 0 (.proj uint8Name 0 x))

/-- The defining recurrences of a certified byte array operation, over constructor forms with
the free variables `x : UInt8` (`d`), `l : List UInt8` (`d + 1`) and `i : Nat` (`d + 2`) (the
equation sides are binder-free). -/
def byteOpEquations (d : Nat) (c : Name) : List (Expr × Expr) :=
  let natTy : Expr := .const natName []
  let x : Expr := .fvar d (.const uint8Name [])
  let l : Expr := .fvar (d + 1) (.app (.const listName [.zero]) (.const uint8Name []))
  let i : Expr := .fvar (d + 2) natTy
  let z : Expr := .const natZeroName []
  let s : Expr → Expr := (.app (.const natSuccName []) ·)
  let ap1 : Name → Expr → Expr := fun n a => .app (.const n []) a
  let ap2 : Name → Expr → Expr → Expr := fun n a b =>
    .app (.app (.const n []) a) b
  if c = byteArraySizeName then
    [(ap1 c (byteArrayOfList byteListNil), z),
     (ap1 c (byteArrayOfList (byteListCons x l)), s (ap1 c (byteArrayOfList l)))]
  else if c = byteArrayGetAsNatName then
    [(ap2 c (byteArrayOfList byteListNil) i, z),
     (ap2 c (byteArrayOfList (byteListCons x l)) (s i), ap2 c (byteArrayOfList l) i),
     (ap2 c (byteArrayOfList (byteListCons x l)) z, byteNat x)]
  else if c = uint8OfNatName then
    [(byteNat (ap1 c i), ap2 natModName i (.lit (.natVal 256)))]
  else []

/-- The pinned type of a certified byte array operation: `ByteArray → Nat` for `size`,
`ByteArray → Nat → Nat` for `getAsNat!`, `Nat → UInt8` for `UInt8.ofNat`. -/
def byteOpTy (c : Name) : Expr :=
  if c = byteArraySizeName then
    .forallE (.const byteArrayName []) (.const natName [])
  else if c = byteArrayGetAsNatName then
    .forallE (.const byteArrayName []) (.forallE (.const natName []) (.const natName []))
  else .forallE (.const natName []) (.const uint8Name [])

/-- The stored type is the pinned one. -/
def byteOpTyPinned (c : Name) (ty : Expr) : Bool := ty == byteOpTy c

/-- `byteLitSupported` but for `UInt8.ofNat`: the support constants the array operations'
recurrences read. -/
def byteArraySupported (env : Env) : Bool :=
  natLitSupported env &&
    byteArrayTyOk (env.find? byteArrayName) &&
    byteArrayMkTyOk (env.find? byteArrayMkName) &&
    arrayTyOk (env.find? arrayName) &&
    arrayMkTyOk (env.find? arrayMkName) &&
    uint8TyOk (env.find? uint8Name) &&
    listTyOk (env.find? listName) &&
    listNilTyOk (env.find? listNilName) &&
    listConsTyOk (env.find? listConsName)

/-- **A certified byte array operation's install guard**, read after it is stored: the
constants its recurrences read stored, those it reads the values of with their pinned types —
the byte array's support for `ByteArray.size`; that, `BitVec` and `Fin` for
`ByteArray.getAsNat!`; the `Nat` literal's support, `UInt8`, `BitVec`, `Fin` and the certified
`Nat.mod` for `UInt8.ofNat`. -/
def byteOpGuard (env : Env) (c : Name) : Bool :=
  if c = byteArraySizeName then byteArraySupported env
  else if c = byteArrayGetAsNatName then
    byteArraySupported env && (env.find? bitVecName).isSome && (env.find? finName).isSome
  else
    natLitSupported env && uint8TyOk (env.find? uint8Name) && (env.find? bitVecName).isSome &&
      (env.find? finName).isSome && (env.find? natModName).isSome

/-- The names a byte array operation's install guard reads (`byteOpGuard`). -/
def byteOpReads (c : Name) : List Name :=
  if c = byteArraySizeName then
    [natName, natZeroName, natSuccName, byteArrayName, byteArrayMkName, arrayName, arrayMkName,
     uint8Name, listName, listNilName, listConsName]
  else if c = byteArrayGetAsNatName then
    [natName, natZeroName, natSuccName, byteArrayName, byteArrayMkName, arrayName, arrayMkName,
     uint8Name, listName, listNilName, listConsName, bitVecName, finName]
  else [natName, natZeroName, natSuccName, uint8Name, bitVecName, finName, natModName]

/-- Byte operation `n` is stored as a level-monomorphic definition with the pinned type. -/
def byteOpStoredOk (env : Env) (n : Name) : Bool :=
  match env.find? n with
  | some (.defnInfo cv _ _) => cv.levelParams.isEmpty && byteOpTyPinned n cv.type
  | _ => false

/-- An application of the level-free constant `n`, read off a projection's result type. -/
def appOfConst (n : Name) : Expr → Bool
  | .app (.const h []) _ => h == n
  | _ => false

/-- The stored structure `T` is a type, not a proposition: its stored type ends in a sort that
is not zero at every valuation. -/
def structTypeValued (env : Env) (T : Name) : Bool :=
  match env.find? T with
  | some (.indInfo cvT _) =>
    match formerResSort cvT.type with
    | some s => !s.isAlwaysZero
    | none => false
  | _ => false

/-- Field 0 of the structure `T`: a level-free table of `nP` parameters, the field's type
satisfying `body`, and `T` a type. -/
def byteFieldOk (env : Env) (T : Name) (nP : Nat) (body : Expr → Bool) : Bool :=
  (match env.findProj? T 0 with
   | some e => e.numParams == nP && e.levelParams.isEmpty && body e.body
   | none => false) &&
  structTypeValued env T

/-- **The projections `byteNat` reads** (`x.toBitVec.toFin.val`): field 0 of `UInt8` is a
`BitVec`, field 0 of `BitVec w` (one parameter) a `Fin`, field 0 of `Fin n` (one parameter) a
`Nat`; all three type-valued structures.  Read in the environment the recurrences are certified
in, by `ByteArray.getAsNat!` and `UInt8.ofNat`. -/
def byteTowerOk (env : Env) : Bool :=
  byteFieldOk env uint8Name 0 (appOfConst bitVecName) &&
  byteFieldOk env bitVecName 1 (appOfConst finName) &&
  byteFieldOk env finName 1 (· == .const natName [])

/-- **The projections a character's code point is read through** (task #662,
`c.val.toBitVec.toFin.val`): field 0 of `Char` is a `UInt32`, field 0 of `UInt32` a `BitVec`,
then `byteTowerOk`'s two steps; all four type-valued structures.  Read by the certificates of
`String.ofList` and `Char.ofNat`, in the environment before each. -/
def charTowerOk (env : Env) : Bool :=
  byteFieldOk env charName 0 (· == .const uint32Name []) &&
  byteFieldOk env uint32Name 0 (appOfConst bitVecName) &&
  byteFieldOk env bitVecName 1 (appOfConst finName) &&
  byteFieldOk env finName 1 (· == .const natName [])

/-- A character's code point, `c.val.toBitVec.toFin.val`, as four projections (task #662). -/
def charCode (c : Expr) : Expr :=
  .proj finName 0 (.proj bitVecName 0 (.proj uint32Name 0 (.proj charName 0 c)))

/-- The projections an operation's recurrences read: all but `ByteArray.size`'s. -/
def byteOpTowerOk (env : Env) (c : Name) : Bool :=
  c == byteArraySizeName || byteTowerOk env

/-- A byte array literal, as `reduceNat` reads its argument (official `is_byte_array_lit`). -/
def rawByteLit? : Expr → Option ByteArray
  | .lit (.byteArrayVal b) => some b
  | _ => none

/-- `ByteArray.getAsNat!` on a literal: the byte at `i` as a number, `0` out of bounds
(official `reduce_byte_array_get_as_nat`). -/
def byteGetAsNat (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then b[i].toNat else 0

/-- Peel a `∀`-telescope along an argument list (the residual type of
a fully applied telescope). -/
def piResidual : Expr → List Expr → Option Expr
  | e, [] => some e
  | .forallE _ b, a :: as => piResidual (b.instantiate1 a) as
  | _, _ :: _ => none

/-- The fabricated projections of a structure-eta spine: the
`.proj T j b` nodes, one per field of the family's projection table
(the node is what the table types and reduces). -/
def etaProjs (T : Name) (b : Expr) (nF : Nat) : List Expr :=
  (List.range nF).map fun j => Expr.proj T j b

/-- The constructor shape official's `try_eta_struct_core` tests before
inferring anything (`type_checker.cpp:824-829`): the candidate's head is
a stored constructor applied to exactly its parameters and fields.
(`structEtaCertWith` re-reads the same head; this is the gate that
keeps the inferences behind it.) -/
def etaCtorShape (env : Env) (a : Expr) : Bool :=
  match a.getAppFn with
  | .const c _ =>
    match env.find? c with
    | some (.ctorInfo _ cnP cnF _) => a.getAppArgs.length == cnP + cnF
    | _ => false
  | _ => false

/-- **A partially applied η constructor** (official's `try_eta_struct_core`
since lean4#15373): the candidate's head is a stored constructor applied
to fewer than its parameters and fields, and its family (the record's `induct`)
is a stored η family whose projection table's constructor it is.  `some k`, `k > 0`
the arguments it lacks.  Read off the stored records alone, before any
inference, as official's `is_non_rec_structure` gate is. -/
def etaCtorPartial (env : Env) (a : Expr) : Option Nat :=
  match a.getAppFn with
  | .const c _ =>
    match env.find? c with
    | some (.ctorInfo _ cnP cnF T) =>
      if a.getAppArgs.length < cnP + cnF then
        match env.find? T with
        | some (.indInfo _ caps) =>
          match env.findTable? T with
          | some tbl =>
            if caps.eta = true ∧ tbl.ctor = c then
              some (cnP + cnF - a.getAppArgs.length)
            else none
          | none => none
        | _ => none
      else none
    | _ => none
  | _ => none

/-- **Does a recursor's major premise range over an η family?**  The
single rule's constructor's family carries the η flag (`IndCaps.eta`,
lean4#16595's `hasEta`).  Official reads the recursor's major inductive
(`has_eta(rec_val.get_major_induct())`); an η family has exactly one
constructor, so its recursor has exactly one rule, whose constructor's
family is that inductive. -/
def recMajorEta (find? : Name → Option ConstantInfo) : List RecRule → Bool
  | [rl] =>
    match find? rl.ctor with
    | some (.ctorInfo _ _ _ T) =>
      match find? T with
      | some (.indInfo _ caps) => caps.eta
      | _ => false
    | _ => false
  | _ => false

/-- **A partially applied recursor that η-expands** (official's
`eta_expand_iota_reduce_recursor` gate since lean4#15374): the
candidate's head is a stored recursor applied to at most `mI` arguments
(its major, and possibly more before it, missing), whose recursor is K or
whose major ranges over an η family (`recMajorEta`).  `some k`, `k > 0` the
arguments it lacks up to the major.  Read off the stored records alone,
before any inference, as official's gate is. -/
def recEtaPartial (env : Env) (e : Expr) : Option Nat :=
  match e.getAppFn with
  | .const c _ =>
    match env.find? c with
    | some (.recInfo _ mI _ isK rules) =>
      if e.getAppArgs.length ≤ mI ∧ (isK = true ∨ recMajorEta env.find? rules = true) then
        some (mI + 1 - e.getAppArgs.length)
      else none
    | _ => none
  | _ => none

/-- **The constructor shortcut's target** (`defeqBody`): `some c` when
`e` is a closed application of the stored constructor `c` to exactly its
parameters and fields, whose family is never a proposition
(`IndCaps.neverZero`), has no η law (`IndCaps.eta`: the structures and
the unit-like types) and is not `Nat`.  On such a side a comparison is
decided by the other side's head normal form (`ctorHeadAgainst`). -/
def ctorTarget (env : Env) (e : Expr) : Option Name :=
  if e.hasFvar then none else
  match e.getAppFn with
  | .const c _ =>
    match env.find? c with
    | some (.ctorInfo _ cnP cnF T) =>
      if T != natName && e.getAppArgs.length == cnP + cnF then
        match env.find? T with
        | some (.indInfo _ caps) => if caps.neverZero && !caps.eta then some c else none
        | _ => none
      else none
    | _ => none
  | _ => none

/-- **The constructor shortcut's gate**: the target `e` (`ctorTarget`)
when the other side `o`, the one to be head-normalised, is fvar-free or
the eager flag is set (official's `!has_fvar(t) || m_eager_reduce`, task
#353). -/
def ctorTargetFor (env : Env) (eager : Bool) (o e : Expr) : Option Name :=
  if eager || !o.hasFvar then ctorTarget env e else none

/-- **A head normal form against the constructor `c`**: `some true` when
its head is `c`, `some false` when it is another stored constructor,
`none` otherwise. -/
def ctorHeadAgainst (env : Env) (c : Name) (w : Expr) : Option Bool :=
  match w.getAppFn with
  | .const d _ =>
    if d == c then some true else
    match env.find? d with
    | some (.ctorInfo ..) => some false
    | _ => none
  | _ => none

/-- **The field telescope of an η family's instance** (the opening of
official's `is_unit_like` field loop): the η constructor's type at the
levels `us`, its `nP` parameter binders dropped and instantiated with the
type's arguments `targs` in one pass (official's `binding_body` ×`nP`,
then `instantiate_rev`). -/
def unitFieldTele (cty : Expr) (nP : Nat) (targs : List Expr) : Option Expr :=
  (Expr.peelPis nP cty).map fun body => body.instantiateList targs.reverse

/-- **The shape of an instance in official's `is_unit_like`**, read off
the stored records: `w`, a head normal form, is an instance of a stored
η family (one constructor, no index, not recursive) at its parameters,
whose constructor's field telescope at the instance's parameters is
`tele` with `n` fields to check (`some (tele, n)`), or not (`none`).
The constructor and the field count are the family's projection table's
(official takes the constructor from the family's constructor list): a
structure-like family has a table whatever its field count, and the
table's constructor is a stored constructor (`TableHead`). -/
def unitLikeShape (env : Env) (w : Expr) : Option (Expr × Nat) :=
  match w.getAppFn with
  | .const S us =>
    match env.find? S with
    | some (.indInfo cvS caps) =>
      if caps.eta = true ∧ us.length = cvS.levelParams.length then
        match env.findTable? S with
        | some tbl =>
          if w.getAppArgs.length = tbl.numParams then
            match env.find? tbl.ctor with
            | some (.ctorInfo cvC _ _ _) =>
              (unitFieldTele (cvC.type.instantiateLevelParams cvC.levelParams us)
                tbl.numParams w.getAppArgs).map fun tele => (tele, tbl.numFields)
            | _ => none
          else none
        | none => none
      else none
    | _ => none
  | _ => none

/-- The eta-rescue fabrication's argument spine: the major's type's
arguments, then the major's projections (`etaProjs`). -/
def etaFabArgsE (T : Name) (targs : List Expr) (major : Expr) (nF : Nat) :
    List Expr :=
  targs ++ etaProjs T major nF

/-- **The telescope check of a spine** (task #342 L18): the
telescope's syntactic arity, nothing else.  It is applied to spines of
the subject (the projection fire, `projCert`; the recursor's own
telescope in `iotaRec`): where the redex is not the point, its spine
fits its head's telescope by the application slots of its own
invariant, and a reduction claims nothing of a redex that is the
point. -/
def teleArityOk (ty : Expr) (args : List Expr) : Bool :=
  (Expr.peelPis args.length ty).isSome

/-- Open the first `n` `∀`-binders at fresh free variables `0..n-1`
(each fvar's type is the binder domain, instantiated with the earlier
fvars).  Returns the fvars and the opened body. -/
def openPisAtFvars : Nat → Expr → Nat → Option (List Expr × Expr)
  | 0, e, _ => some ([], e)
  | n + 1, .forallE dom body, i =>
    let fv : Expr := .fvar i dom
    match openPisAtFvars n (body.instantiate1 fv) (i + 1) with
    | some (fvs, e) => some (fv :: fvs, e)
    | none => none
  | _ + 1, _, _ => none

/-- Does `bvar i` occur loose in `e`?  (Not through fvar type
annotations — the generated telescopes are fvar-free.) -/
def Expr.hasLooseBVar : Nat → Expr → Bool
  | i, .bvar j => i == j
  | _, .fvar .. => false
  | _, .sort _ => false
  | _, .const .. => false
  | _, .lit _ => false
  | i, .app f a => hasLooseBVar i f || hasLooseBVar i a
  | i, .lam ty b => hasLooseBVar i ty || hasLooseBVar (i + 1) b
  | i, .forallE ty b => hasLooseBVar i ty || hasLooseBVar (i + 1) b
  | i, .letE t v b =>
    hasLooseBVar i t || hasLooseBVar i v || hasLooseBVar (i + 1) b
  | i, .proj _ _ e => hasLooseBVar i e

/-- `hasLooseBVar` with the packed bound's cutoff (task #214, P4): a
node whose loose-bvar bound is at or below `i` has no `bvar i`, so the
walk stops there without descending, so `structUsedLater` calls touch
only the spine of a large telescope, never its shared instance towers.  Read as `hasLooseBVar`
by `Expr.hasLooseBVarB_eq` (`ConLeche/Verify/LooseBVar.lean`). -/
def Expr.hasLooseBVarB (i : Nat) (e : Expr) : Bool :=
  if e.bvarB ≤ i then false else
  match e with
  | .bvar j => i == j
  | .fvar .. => false
  | .sort _ => false
  | .const .. => false
  | .lit _ => false
  | .app f a => hasLooseBVarB i f || hasLooseBVarB i a
  | .lam ty b => hasLooseBVarB i ty || hasLooseBVarB (i + 1) b
  | .forallE ty b => hasLooseBVarB i ty || hasLooseBVarB (i + 1) b
  | .letE t v b =>
    hasLooseBVarB i t || hasLooseBVarB i v || hasLooseBVarB (i + 1) b
  | .proj _ _ e => hasLooseBVarB i e

/-- **Binder `nP + j` is used by the rest of the telescope**: its
variable occurs in the remainder of `cty` after it (a later field's
domain or the result).  The occurrence predicate the positivity check
and the model state their facts in. -/
def structUsedLater (cty : Expr) (nP j : Nat) : Bool :=
  match cty.stripPis (nP + j + 1) with
  | some (_, rest) => rest.hasLooseBVarB 0
  | none => false

/-- **The rows of a projection's guard: the field loop of the official
`infer_proj`.**  `r` is the constructor telescope with its parameters and
every field before the current one opened, the current field's variable
at depth `d`; `k` fields remain before the projected one.  A field the
rest of the telescope uses is a row, its domain at depth `d`, and is
opened at its variable; one it does not use is stepped over, as official
does.  The rest's only loose variable is the current field's, so
`hasLooseBVarB 0` is answered by the packed bound at the binder.  The
projected field's domain is the last row.  `none` where the telescope
binds too few fields. -/
def projGuardRowsGo : Nat → Nat → Expr → Option (List (Nat × Expr))
  | 0, d, .forallE dom _ => some [(d, dom)]
  | k + 1, d, .forallE dom body =>
    if body.hasLooseBVarB 0 then
      match projGuardRowsGo k (d + 1) (body.instantiate1 (.fvar d dom)) with
      | some rows => some ((d, dom) :: rows)
      | none => none
    else projGuardRowsGo k (d + 1) body
  | _, _, _ => none

/-- **What a `.proj` use on a `Prop`-declared structure must show**
(official `infer_proj`, task #480): the domains, at the use's level
instantiation and at the constructor telescope's own variables, that
must be propositions — the projected field's, and that of every earlier
field a later field's type uses.  The parameters are opened, then the
fields stepped (`projGuardRowsGo`).  Each row is a depth and a term at
that depth.  `none` where the stored constructor does not bind what the
entry says (the use is a reject).  Computed where it is read; nothing
about it is stored. -/
def projGuardRows (find? : Name → Option ConstantInfo) (entry : ProjEntry)
    (us : List Level) : Option (List (Nat × Expr)) :=
  match find? entry.ctor with
  | some ci =>
    let cv := ci.toConstantVal
    match openPisAtFvars entry.numParams
        (cv.type.instantiateLevelParams cv.levelParams us) 0 with
    | some (_, r) => projGuardRowsGo entry.idx entry.numParams r
    | none => none
  | none => none

/-- **The structure-η rescue's standing condition, at use**: the single
rule's constructor `ctor` (stored as `cvj`) is the constructor of its
family's projection table `tbl?` (the family `cvT` structure-like,
`IndCaps.eta`), and carries the family's level parameters; the table, for
the fabrication's counts.  The rescue asks this where it has just looked
all of them up; nothing about it is stored.

The level-parameter conjunct is what lets the rescue fabricate the
constructor application at the major type's levels without comparing
the two lists per call. -/
def etaRescueTable? (tbl? : Option ProjTable) (ctor : Name) (cvj cvT : ConstantVal)
    (caps : IndCaps) : Option ProjTable :=
  match tbl? with
  | some tbl =>
    if caps.eta && tbl.ctor == ctor && cvj.levelParams == cvT.levelParams then some tbl
    else none
  | none => none

/-- What `etaRescueTable?` says. -/
theorem etaRescueTable?_inv {tbl? : Option ProjTable} {ctor : Name} {cvj cvT : ConstantVal}
    {caps : IndCaps} {tbl : ProjTable}
    (h : etaRescueTable? tbl? ctor cvj cvT caps = some tbl) :
    tbl? = some tbl ∧ caps.eta = true ∧ tbl.ctor = ctor ∧
      cvj.levelParams = cvT.levelParams := by
  unfold etaRescueTable? at h
  split at h
  · split at h
    · rename_i h'
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      cases h
      exact ⟨rfl, h'.1.1, h'.1.2, h'.2⟩
    · exact nomatch h
  · exact nomatch h

/-- The level and constructor-parameter comparands a firing rule's
checks compare the major's constructor levels and parameters against:
for a `.plain` rule the constructor's levels link to the recursor's by
name and its parameters are the recursor's leading arguments; for a
`.nested` rule both are the stored instantiations (the class the
auxiliary recursor's type was generated from, `auxRuleFire`), at the
recursor's level instantiation and (for the parameters) instantiated at
the recursor's leading-argument spine (the stored pins live in the
`rP`-binder prefix context; index arguments never occur in them); a
`.levels` rule's levels are stored and its parameters a `.plain` rule's. -/
def recFireComparands (rl : RecRule) (cnP : Nat) (lps : List Name)
    (us : List Level) (cvjLps : List Name) (args : List Expr)
    (rP : Nat) : List Level × List Expr :=
  match rl.fire with
  | .nested lvls pins =>
    (lvls.map (Level.subst lps us),
     pins.map fun p => Expr.instSpine (args.take rP) (rP - 1)
       (p.instantiateLevelParams lps us))
  | .plain =>
    (cvjLps.map fun p => Level.subst lps us (.param p),
     args.take cnP)
  | .levels lvls =>
    (lvls.map (Level.subst lps us), args.take cnP)

/-- **The ι reduct** of the rule `rl` of a recursor with level parameters
`lps` and rule prefix `rP`, at the levels `us` and the values `vals` (the
recursor's `rP` leading arguments, then the constructor's fields): the
right-hand side's body under its `rP + nfields` λs (`lamBody`; the install
checks it has them, `RuleWF`), at the levels, the values substituted at
once in reverse (official's `instantiate_rev`, lean4 PR #10565's peel): no
β-redex is built. -/
def RecRule.iotaReduct (rl : RecRule) (lps : List Name) (us : List Level) (rP : Nat)
    (vals : List Expr) : Expr :=
  ((rl.rhs.lamBody (rP + rl.nfields)).instantiateLevelParams lps us).instantiateList
    vals.reverse

/-- **How many comparand levels a rule has** (`recFireComparands`' first
component's length, read without substituting). -/
def recFireLevelCount (rl : RecRule) (cvjLps : List Name) : Nat :=
  match rl.fire with
  | .nested lvls _ => lvls.length
  | .plain => cvjLps.length
  | .levels lvls => lvls.length

theorem recFireComparands_fst_length (rl : RecRule) (cnP : Nat) (lps : List Name)
    (us : List Level) (cvjLps : List Name) (args : List Expr) (rP : Nat) :
    (recFireComparands rl cnP lps us cvjLps args rP).1.length = recFireLevelCount rl cvjLps := by
  unfold recFireComparands recFireLevelCount
  cases rl.fire <;> simp

/-- **A rule fires with no certificate, by the stored facts** (the ι case
split's case 2 read off the records, task #573): at a K recursor, or where
the constructor's family records a sort that is never zero
(`IndCaps.neverZero`) and has `n` level parameters, the comparand levels'
count. -/
def iotaNoCert (find? : Name → Option ConstantInfo) (isK : Bool) (induct : Name) (n : Nat) :
    Bool :=
  isK ||
    match ctorFamily find? induct with
    | some (cvT, caps) => caps.neverZero && cvT.levelParams.length == n
    | none => false

/-- **The type of a `.proj` node at a tower-backed entry** (task #175
S1): the stored body `F_i[p⃗ ↦ bvars, f_j ↦ .proj T j (bvar 0)]`,
level-instantiated at the subject type's levels, with the subject
type's arguments and the subject substituted for its `numParams + 1`
loose variables in ONE traversal (`instantiateList`: `bvar 0` is the
subject, `bvar (numParams - k)` parameter `k`). -/
def ProjEntry.typeAt (entry : ProjEntry) (us : List Level) (targs : List Expr)
    (pe : Expr) : Expr :=
  (entry.body.instantiateLevelParams entry.levelParams us).instantiateList
    (pe :: targs.reverse)

end ConLeche
