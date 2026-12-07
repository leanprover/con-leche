module

@[expose] public section

/-!
# The lean4export dialect: its syntax records and its key alphabet (task #256)

The stream the checker reads is NDJSON in one fixed dialect —
lean4export 3.x.  This module is the dialect's *syntax*: one record
per line shape, in **stream indices**, with nothing resolved and no
representation in sight.  The line scanner
(`ConLeche/Frontend/Scan/Scanner.lean`) produces these; the semantic
layer (`applyLine` in `ConLeche/Frontend/ExportC.lean`) consumes them
— resolves the indices, builds the `Expr`/`Name`/`Level` nodes
through the smart constructors, and pushes the declaration records.
A record keeps every field of its line, including those the checker
does not read (a binder's name and binder info, a `letE`'s
`nondep`): what a line MEANS is the format schema's
(`ConLeche/Verify/Scan/Schema.lean`), what the checker does with it is
`applyLine`'s.

Two things live here besides the records:

* `Key`, the dialect's whole key alphabet as a no-argument
  enumeration (Lean compiles such a type to a scalar, so classifying a
  key allocates nothing), with its spelling table `keyTable` —
  the scanner is order-insensitive, so every object is read by a slot
  loop that classifies a key, fills its slot and marks a seen-bit;
* `ScanErr` and `ScanRes`: a failure is a position and a static tag,
  so the scanner never formats a message, and a success is ONE object
  carrying the value and the position after it.

This module and the scanner import nothing but `Init`: they are the
implementation, and everything that specifies or verifies them imports
them, never the other way round.
-/

namespace ConLeche.Frontend

/-! ## Errors -/

/-- What went wrong, as a static tag: the recogniser reports a
position and one of these, and the driver renders the sentence.  No
`s!"…"` runs while a stream is being read. -/
inductive ErrTag where
  /-- a line that is not `{`…`}` -/
  | expectedObject
  /-- a key was expected (an opening quote) -/
  | expectedKey
  /-- `:` was expected after a key -/
  | expectedColon
  /-- `,` or `}` was expected after a member -/
  | expectedComma
  /-- `[` or `]` was expected, or a list member -/
  | expectedList
  /-- a key that is not in the dialect -/
  | unknownKey
  /-- the same key twice in one object -/
  | duplicateKey
  /-- an object that lacks a key its kind requires -/
  | missingKey
  /-- an object that mixes two kinds' keys (e.g. `in` with `app`) -/
  | mixedKeys
  /-- a decimal number was expected -/
  | expectedNat
  /-- a JSON string was expected, or one that does not end -/
  | expectedString
  /-- `true` or `false` was expected -/
  | expectedBool
  /-- a string escape JSON does not have: an unknown `\c`, or `\u`
  without four hexadecimal digits -/
  | badEscape
  /-- a string whose bytes are not UTF-8 -/
  | badUtf8
  /-- a `\u` escape of a surrogate that is not the first half of a pair
  followed by its second: it denotes no character -/
  | badSurrogate
  /-- a `binderInfo` spelling that is not one of the four -/
  | badBinderInfo
  /-- a `hints` field that is neither a spelling nor `{"regular":n}` -/
  | badHints
  /-- a `natVal` literal that is not a quoted decimal -/
  | badNatVal
  /-- a `byteArrayVal` literal that is not a quoted string of lowercase hexadecimal digit pairs -/
  | badByteArrayVal
  /-- bytes after the line's closing brace -/
  | trailing
  /-- a scanner that did not advance (unreachable: every scanner
  consumes at least the byte it dispatched on; the check is what makes
  the loops' termination measure the remaining bytes) -/
  | noProgress
  deriving DecidableEq

/-- Where the recogniser stopped, and why. -/
structure ScanErr where
  /-- byte offset from the start of the line -/
  offset : Nat
  what : ErrTag

/-- The sentence the driver prints for a syntactic failure. -/
def ErrTag.describe : ErrTag → String
  | .expectedObject => "expected a JSON object"
  | .expectedKey => "expected a key"
  | .expectedColon => "expected ':' after a key"
  | .expectedComma => "expected ',' or '}'"
  | .expectedList => "expected a JSON list"
  | .unknownKey => "unknown key"
  | .duplicateKey => "duplicate key"
  | .missingKey => "missing key"
  | .mixedKeys => "keys of two different record kinds in one line"
  | .expectedNat => "expected a decimal number"
  | .expectedString => "expected a JSON string"
  | .expectedBool => "expected true or false"
  | .badEscape => "unknown string escape"
  | .badUtf8 => "string is not valid UTF-8"
  | .badSurrogate => "string escapes a surrogate without its pair"
  | .badBinderInfo => "unknown binderInfo"
  | .badHints => "malformed hints field"
  | .badNatVal => "malformed natVal literal"
  | .badByteArrayVal => "malformed byteArrayVal literal"
  | .trailing => "trailing bytes after the record"
  | .noProgress => "a scanner made no progress"

/-- A scanner's result: the value and the position after it, or a
failure.  ONE constructor, with the position in the constructor's
scalar area: an `Except ScanErr (α × USize)` would be three heap
objects per scan — the `ok`, the pair, and a box for the machine word
— and the recogniser makes tens of millions of them. -/
inductive ScanRes (α : Type) where
  | ok (val : α) (pos : USize)
  | err (e : ScanErr)

/-- The parse-error message, at the byte offset in the line. -/
def ScanErr.render (e : ScanErr) : String :=
  s!"{e.what.describe} (byte {e.offset})"

/-! ## The syntax records -/

/-- A name-table entry: `{"in":i,"str":{"pre":p,"str":s}}` or
`{"in":i,"num":{"i":n,"pre":p}}`. -/
inductive NameRec where
  | str (pre : Nat) (s : String)
  | num (pre : Nat) (n : Nat)

/-- A level-table entry. -/
inductive LevelRec where
  | succ (u : Nat)
  | max (u v : Nat)
  | imax (u v : Nat)
  | param (n : Nat)

/-- A binder's annotation, by its four spellings. -/
inductive BinderInfoRec where
  | «default»
  | implicit
  | strictImplicit
  | instImplicit

/-- An expression-table entry.  A binder keeps its `name` index and its
`binderInfo`, and a `letE` its `name` and `nondep`, as the line has
them; the semantic layer does not read them (parsed binders are
anonymous, task #203, and kernel typing ignores binder annotations,
task #142). -/
inductive ExprRec where
  | bvar (k : Nat)
  | sort (u : Nat)
  | const (name : Nat) (us : List Nat)
  | app (fn arg : Nat)
  | lam (name : Nat) (binderInfo : BinderInfoRec) (type body : Nat)
  | forallE (name : Nat) (binderInfo : BinderInfoRec) (type body : Nat)
  | letE (name : Nat) (type value body : Nat) (nondep : Bool)
  | proj (typeName idx struct : Nat)
  | natVal (n : Nat)
  | strVal (s : String)
  | byteArrayVal (b : ByteArray)

/-- A declaration's common data, in stream indices. -/
structure CVRec where
  name : Nat
  levelParams : List Nat
  type : Nat

/-- A definition's reducibility hint. -/
inductive HintsRec where
  | «abbrev»
  | «opaque»
  | regular (n : Nat)

/-- One recursor rule. -/
structure RuleRec where
  ctor : Nat
  nfields : Nat
  rhs : Nat

/-- One member of an inductive block's `types`.  `all` is the format's
redundant list of the block's type names (issue #27), a required key:
validated against the block at `ConLeche/Frontend/ExportC.lean`. -/
structure IndTypeRec where
  cv : CVRec
  ctors : List Nat
  isRec : Bool
  isUnsafe : Bool
  numIndices : Nat
  numNested : Nat
  numParams : Nat
  /-- the claimed names of the block's inductive types, as name indices -/
  all : List Nat
  /-- The feature flags of lean4export 3.2.0 (lean4 PR #16595), each `none` where the
  record omits its key; `IndTypeRec.flags` (`ConLeche/Frontend/ExportC.lean`) takes all five or none. -/
  isImpredicative : Option Bool := none
  isK : Option Bool := none
  hasProjections : Option Bool := none
  hasEta : Option Bool := none
  hasLargeElim : Option Bool := none

/-- One member of an inductive block's `ctors`.  `cidx` and `induct`
are the format's REDUNDANT fields (task #271, issues #5 and #7): the
block's own records determine both, and the parse validates what the
stream claims against them.  They are optional in the dialect — a
record that omits one carries `none` and is not contradicted. -/
structure IndCtorRec where
  cv : CVRec
  isUnsafe : Bool
  numFields : Nat
  numParams : Nat
  /-- the claimed position of this constructor in its type's `ctors` -/
  cidx : Option Nat := none
  /-- the claimed owning inductive type, as a name index -/
  induct : Option Nat := none

/-- One member of an inductive block's `recs`.  `all` as at
`IndTypeRec`. -/
structure IndRecRec where
  cv : CVRec
  isUnsafe : Bool
  k : Bool
  numIndices : Nat
  numMinors : Nat
  numMotives : Nat
  numParams : Nat
  rules : List RuleRec
  /-- the claimed names of the block's inductive types, as name indices -/
  all : List Nat

/-- A declaration record.  `safety` and `kind` keep their spelling:
both are reported back to the user verbatim (an unsupported safety is
a DECLINE naming it). -/
inductive DeclRec where
  | ax (cv : CVRec) (isUnsafe : Bool)
  | defn (cv : CVRec) (value : Nat) (hints : HintsRec) (safety : String)
  | thm (cv : CVRec) (value : Nat)
  | opaq (cv : CVRec) (value : Nat) (isUnsafe : Bool)
  | quot (cv : CVRec) (kind : String)
  | ind (types : List IndTypeRec) (ctors : List IndCtorRec)
        (recs : List IndRecRec)

/-- One line of the stream. -/
inductive LineRec where
  | name (i : Nat) (r : NameRec)
  | level (i : Nat) (r : LevelRec)
  | expr (i : Nat) (r : ExprRec)
  | decl (d : DeclRec)
  /-- the `meta` header: its value is a JSON object, and nothing in it
  is read; the first line, which it must be, and malformed on any
  other (`applyLine`) -/
  | header

/-! ## The key alphabet -/

/-- Every key of the dialect, as a no-argument enumeration: Lean
compiles such a type to a scalar, so classifying a key allocates
nothing.  A key outside this alphabet is an error — the recogniser
knows the whole format, and a key it does not know is a stream it does
not know. -/
inductive Key where
  /-- not a key of the dialect -/
  | kUnknown
  | kAll
  | kApp
  | kArg
  | kAxiom
  | kBinderInfo
  | kBody
  | kBvar
  | kByteArrayVal
  | kCidx
  | kConst
  | kCtor
  | kCtors
  | kDef
  | kFn
  | kForallE
  | kHasEta
  | kHasLargeElim
  | kHasProjections
  | kHints
  | kI
  | kIdx
  | kIe
  | kIl
  | kImax
  | kIn
  | kInduct
  | kInductive
  | kIsImpredicative
  | kIsK
  | kIsRec
  | kIsReflexive
  | kIsUnsafe
  | kK
  | kKind
  | kLam
  | kLetE
  | kLevelParams
  | kMax
  | kMeta
  | kName
  | kNatVal
  | kNfields
  | kNondep
  | kNum
  | kNumFields
  | kNumIndices
  | kNumMinors
  | kNumMotives
  | kNumNested
  | kNumParams
  | kOpaque
  | kParam
  | kPre
  | kProj
  | kQuot
  | kRecs
  | kRegular
  | kRhs
  | kRules
  | kSafety
  | kSort
  | kStr
  | kStrVal
  | kStruct
  | kSucc
  | kThm
  | kType
  | kTypeName
  | kTypes
  | kUs
  | kValue
  deriving DecidableEq

/-- The dialect's keys, by spelling. -/
def keyTable : List (String × Key) :=
  [("all", .kAll), ("app", .kApp), ("arg", .kArg), ("axiom", .kAxiom),
   ("binderInfo", .kBinderInfo), ("body", .kBody), ("bvar", .kBvar), ("byteArrayVal", .kByteArrayVal),
   ("cidx", .kCidx), ("const", .kConst), ("ctor", .kCtor), ("ctors", .kCtors),
   ("def", .kDef), ("fn", .kFn), ("forallE", .kForallE), ("hasEta", .kHasEta),
   ("hasLargeElim", .kHasLargeElim), ("hasProjections", .kHasProjections), ("hints", .kHints),
   ("i", .kI), ("idx", .kIdx), ("ie", .kIe), ("il", .kIl), ("imax", .kImax),
   ("in", .kIn), ("induct", .kInduct), ("inductive", .kInductive),
   ("isImpredicative", .kIsImpredicative), ("isK", .kIsK), ("isRec", .kIsRec),
   ("isReflexive", .kIsReflexive), ("isUnsafe", .kIsUnsafe),
   ("k", .kK), ("kind", .kKind), ("lam", .kLam), ("letE", .kLetE),
   ("levelParams", .kLevelParams), ("max", .kMax), ("meta", .kMeta),
   ("name", .kName), ("natVal", .kNatVal), ("nfields", .kNfields),
   ("nondep", .kNondep), ("num", .kNum), ("numFields", .kNumFields),
   ("numIndices", .kNumIndices), ("numMinors", .kNumMinors),
   ("numMotives", .kNumMotives), ("numNested", .kNumNested),
   ("numParams", .kNumParams), ("opaque", .kOpaque), ("param", .kParam),
   ("pre", .kPre), ("proj", .kProj), ("quot", .kQuot),
   ("recs", .kRecs), ("regular", .kRegular), ("rhs", .kRhs), ("rules", .kRules),
   ("safety", .kSafety), ("sort", .kSort), ("str", .kStr), ("strVal", .kStrVal),
   ("struct", .kStruct), ("succ", .kSucc), ("thm", .kThm), ("type", .kType),
   ("typeName", .kTypeName), ("types", .kTypes), ("us", .kUs), ("value", .kValue)]

/-- The key with this spelling; `kUnknown` outside the dialect. -/
def Key.ofString (s : String) : Key :=
  match keyTable.find? (·.1 == s) with
  | some (_, k) => k
  | none => .kUnknown

end ConLeche.Frontend
