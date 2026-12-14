module

public import ConLeche.Frontend.Prelude
public import ConLeche.Verify.Scan.Proof.Line
public import ConLeche.Verify.Scan.Proof.JsonParseCorrect
public import ConLeche.Verify.Scan.Main
public import ConLeche.Frontend.ExportC
/- The `#guard`s below are EVALUATED, so the constants they name have to be
reachable from meta code too; a plain import is not.  A module needed at
both levels is imported twice. -/
meta import ConLeche.Frontend.Prelude
meta import ConLeche.Verify.Scan.Proof.Line
meta import ConLeche.Frontend.ExportC

public section

/-!
# The lean4export line scanner (tasks #256, #641)

`ConLeche/Frontend/Scan/Scanner.lean` reads the stream's bytes directly.
These guards pin the properties the recogniser's shape is chosen for,
which no end-to-end fixture would isolate:

* **key order does not matter.**  The raw stream sorts its keys and so
  writes the payload before the index (`{"app":…,"ie":8}`); the
  hand-written fixtures put the tag first.  Both, and every
  permutation, decode to the same record.
* **JSON whitespace is whitespace**, inside the record as well as
  around it.
* **a key outside the dialect, a repeated key, a missing key and bytes
  after the record are errors**, not silently tolerated.
* **the chunk boundary is invisible**: feeding the same bytes in
  three-byte pieces through `feedChunk`, carrying the incomplete tail
  exactly as the streaming driver does, yields the parse the
  whole-buffer reader yields.
* **the specification agrees** (task #641): on every line above, a
  line of each declaration kind and the corners of the JSON grammar,
  the specification — the JSON parser, then the format schema
  (`lineRecord`) — EVALUATES to the scanner's record, or both refuse.
  The theorem `scanLineFwd_ok_iff` says so for every input; these
  guards are what catches a slip in the schema's fidelity to the format
  that the theorem, being about two Lean functions, cannot.
-/

namespace ConLecheTests

open ConLeche ConLeche.Frontend

/-! ## One line, many spellings -/

/-- The scanned record of a whole line. -/
def scan1 (s : String) : Option LineRec :=
  let b := s.toUTF8
  match scanLineFwd b 0 with
  | .ok r _ => some r
  | .err _ => none

/-- The tag a line of bytes fails with. -/
def scanErrB (b : ByteArray) : Option ErrTag :=
  match scanLineFwd b 0 with
  | .ok _ _ => none
  | .err e => some e.what

/-- The tag a line fails with, for the negative guards. -/
def scanErr (s : String) : Option ErrTag := scanErrB s.toUTF8

def isApp (f a i : Nat) : LineRec → Bool
  | .expr j (.app f' a') => j == i && f' == f && a' == a
  | _ => false

-- the emitter's sorted layout and the tag-first layout are one record
#guard (scan1 "{\"app\":{\"arg\":1,\"fn\":7},\"ie\":8}").any (isApp 7 1 8)
#guard (scan1 "{\"ie\":8,\"app\":{\"fn\":7,\"arg\":1}}").any (isApp 7 1 8)
#guard (scan1 "{\"ie\": 8 , \"app\" : { \"fn\" : 7 , \"arg\" : 1 } }").any (isApp 7 1 8)

-- a name entry, both ways round
#guard (scan1 "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"Nat\"}}").any fun
  | .name 3 (.str 0 s) => s == "Nat"
  | _ => false
#guard (scan1 "{\"str\":{\"str\":\"Nat\",\"pre\":0},\"in\":3}").any fun
  | .name 3 (.str 0 s) => s == "Nat"
  | _ => false

-- the level entries
#guard (scan1 "{\"il\":1,\"succ\":0}").any fun | .level 1 (.succ 0) => true | _ => false
#guard (scan1 "{\"il\":2,\"max\":[1,0]}").any fun | .level 2 (.max 1 0) => true | _ => false
#guard (scan1 "{\"imax\":[1,0],\"il\":2}").any fun | .level 2 (.imax 1 0) => true | _ => false

-- the literals: a `natVal` is a quoted decimal, a `strVal` a JSON string
#guard (scan1 "{\"ie\":9,\"natVal\":\"40000\"}").any fun
  | .expr 9 (.natVal n) => n == 40000
  | _ => false
-- `natVal` literals of every length around the 18-digit machine-word
-- limit and well beyond it (`readNatDC`), plain and with an escape
def natValOf (digits : String) : Option Nat :=
  match scan1 ("{\"ie\":0,\"natVal\":\"" ++ digits ++ "\"}") with
  | some (.expr 0 (.natVal n)) => some n
  | _ => none
/-- The digits `123456789012…` up to length `k`. -/
def digitPattern (k : Nat) : String :=
  String.ofList ((List.range k).map fun j => Char.ofNat (48 + (j + 1) % 10))
#guard [1, 2, 17, 18, 19, 20, 35, 36, 37, 38, 73, 100, 1000, 10000].all fun k =>
  natValOf (digitPattern k) == some (digitPattern k).toNat! &&
  natValOf ("1" ++ "".pushn '0' (k - 1)) == some (10 ^ (k - 1)) &&
  natValOf ("".pushn '9' k) == some (10 ^ k - 1) &&
  natValOf ("\\u0031" ++ "".pushn '0' (k - 1)) == some (10 ^ (k - 1))
-- a `byteArrayVal` is a quoted string of lowercase hexadecimal digit
-- pairs (lean4#16917); an odd count, an uppercase digit or a non-digit
-- is malformed
#guard (scan1 "{\"ie\":9,\"byteArrayVal\":\"00ff7a\"}").any fun
  | .expr 9 (.byteArrayVal b) => b.data == #[0, 255, 122]
  | _ => false
#guard (scan1 "{\"byteArrayVal\":\"\",\"ie\":9}").any fun
  | .expr 9 (.byteArrayVal b) => b.size == 0
  | _ => false
#guard scanErr "{\"ie\":9,\"byteArrayVal\":\"0f0\"}" == some .badByteArrayVal
#guard scanErr "{\"ie\":9,\"byteArrayVal\":\"0F\"}" == some .badByteArrayVal
#guard scanErr "{\"ie\":9,\"byteArrayVal\":\"0g\"}" == some .badByteArrayVal
#guard (scan1 "{\"ie\":9,\"strVal\":\"a\\\"b\\\\c\"}").any fun
  | .expr 9 (.strVal s) => s == "a\"b\\c"
  | _ => false
-- a surrogate pair is one code point; a surrogate on its own denotes no
-- `Char`, so the string is no `String` (no U+FFFD substitution: it
-- would equate `"\ud800"` with `"\ud801"`)
#guard (scan1 "{\"ie\":9,\"strVal\":\"\\ud83d\\ude00\"}").any fun
  | .expr 9 (.strVal s) => s == String.singleton (Char.ofNat 0x1F600)
  | _ => false
#guard scanErr "{\"ie\":9,\"strVal\":\"\\ud800\"}" == some .badSurrogate
#guard scanErr "{\"ie\":9,\"strVal\":\"\\ud800x\"}" == some .badSurrogate
#guard scanErr "{\"ie\":9,\"strVal\":\"\\ud800\\u0041\"}" == some .badSurrogate
#guard scanErr "{\"ie\":9,\"strVal\":\"\\ud800\\ud801\"}" == some .badSurrogate
#guard scanErr "{\"ie\":9,\"strVal\":\"\\ude00\"}" == some .badSurrogate
#guard scanErr "{\"ie\":9,\"strVal\":\"\\ude00\\ud83d\"}" == some .badSurrogate
#guard scanErr "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"\\ud800\"}}" == some .badSurrogate
-- a high surrogate followed by an escape that is not one: that escape's tag
#guard scanErr "{\"ie\":9,\"strVal\":\"\\ud800\\u00\"}" == some .badEscape
-- the first failure from the left decides
#guard scanErrB ((String.toUTF8 "{\"ie\":9,\"strVal\":\"").push 0xFF
  ++ String.toUTF8 "\\ud800\"}") == some .badUtf8
#guard scanErrB ((String.toUTF8 "{\"ie\":9,\"strVal\":\"\\ud800").push 0xFF
  ++ String.toUTF8 "\"}") == some .badSurrogate
#guard scanErrB ((String.toUTF8 "{\"ie\":9,\"strVal\":\"\\x").push 0xFF
  ++ String.toUTF8 "\"}") == some .badEscape
-- a line that is not one of the format's is a reject (`invalid`, exit 1);
-- only the scanner's progress guard, which no input reaches, is an
-- error (`internal`, exit 3)
#guard (match ScanErr.toError ⟨0, .badUtf8⟩ with | .invalid _ => true | _ => false)
#guard (match ScanErr.toError ⟨0, .badSurrogate⟩ with | .invalid _ => true | _ => false)
#guard (match ScanErr.toError ⟨0, .badByteArrayVal⟩ with | .invalid _ => true | _ => false)
#guard (match ScanErr.toError ⟨0, .badEscape⟩ with | .invalid _ => true | _ => false)
#guard (match ScanErr.toError ⟨0, .expectedString⟩ with | .invalid _ => true | _ => false)
#guard (match ScanErr.toError ⟨0, .unknownKey⟩ with | .invalid _ => true | _ => false)
#guard (match ScanErr.toError ⟨0, .noProgress⟩ with | .internal _ => true | _ => false)

-- a binder keeps its `name` and `binderInfo`
#guard (scan1 "{\"ie\":5,\"lam\":{\"binderInfo\":\"instImplicit\",\"body\":4,\"name\":1,\"type\":0}}").any fun
  | .expr 5 (.lam 1 .instImplicit 0 4) => true
  | _ => false

-- the header's value is any JSON object; a blank line is no record
#guard (scan1 "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"}}}").any fun
  | .header => true | _ => false
#guard (scan1 "   ").isNone

/-! ## What the recogniser refuses -/

#guard scanErr "{\"ie\":8,\"app\":{\"arg\":1,\"fn\":7},\"nope\":1}" == some .unknownKey
#guard scanErr "{\"ie\":8,\"ie\":9,\"bvar\":0}" == some .duplicateKey
#guard scanErr "{\"ie\":8,\"app\":{\"arg\":1}}" == some .missingKey
#guard scanErr "{\"ie\":8,\"bvar\":0} x" == some .trailing
#guard scanErr "{\"ie\":8,\"str\":{\"pre\":0,\"str\":\"a\"}}" == some .mixedKeys
#guard scanErr "{\"ie\":8,\"bvar\":x}" == some .expectedNat
#guard scanErr "{\"ie\":8,\"lam\":{\"binderInfo\":\"nope\",\"body\":4,\"name\":1,\"type\":0}}"
    == some .badBinderInfo
#guard scanErr "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"a}}" == some .expectedString
#guard scanErr "{\"ie\":8,\"const\":{\"name\":1,\"us\":[1,]}}" == some .expectedList
#guard scanErr "not an object" == some .expectedObject

/-! ## The chunk boundary is invisible

`chunked` is the streaming driver's carry logic, purely: the bytes
arrive in `sz`-byte pieces, `feedChunk` consumes the complete lines and
reports where the incomplete tail begins, and the tail is prepended to
the next piece.  At `sz = 3` every line of the fixture is cut several
times. -/

private partial def chunked (st : StateD) (b : ByteArray) (sz pos : Nat)
    (carry : ByteArray) (lineNo : Nat) : Except (CheckError × Nat) StateD :=
  if b.size ≤ pos then
    if carry.isEmpty then .ok st else applyFinalLine st carry 0 (lineNo + 1)
  else
    let buf := carry ++ b.extract pos (min b.size (pos + sz))
    match feedChunk st buf 0 lineNo with
    | .error e => .error e
    | .ok (st, lineNo, tail) =>
      chunked st b sz (pos + sz) (buf.extract tail.toNat buf.size) lineNo

def chunkFixture : String :=
  include_str "../e2e/delta_chain.ndjson"

-- the whole-buffer parse and the three-byte-piece parse agree record
-- for record
#guard
  match parseExportD chunkFixture, chunked .init chunkFixture.toUTF8 3 0 .empty 0 with
  | .ok r, .ok st =>
    let s := ParseResultD.ofState st
    r.decls.size == s.decls.size && r.decls.size > 0 &&
      (r.decls.zip s.decls).all (fun p => p.1 == p.2)
  | _, _ => false

/-! ## The specification agrees, by evaluation

`specLine` is the specification's record of the line: its bytes (up to
a newline) parsed as a JSON text, the value decoded by the schema. -/

deriving instance DecidableEq for BinderInfoRec, NameRec, LevelRec, ExprRec, CVRec, HintsRec, RuleRec,
  IndTypeRec, IndCtorRec, IndRecRec, DeclRec, LineRec

def specLine (s : String) : Option LineRec :=
  lineRecord (s.toUTF8.data.toList.takeWhile (· != 10))

def fastLine (s : String) : Option LineRec := scan1 s

/-- Every line the guards above read, a line of each declaration kind
from the fixtures, the escapes, and the corners the spec exposed
(a leading-zero list member, a hints object without its colon). -/
def probes : List String :=
  ["{\"app\":{\"arg\":1,\"fn\":7},\"ie\":8}",
   "{\"ie\":8,\"app\":{\"fn\":7,\"arg\":1}}",
   "{\"ie\": 8 , \"app\" : { \"fn\" : 7 , \"arg\" : 1 } }",
   "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"Nat\"}}",
   "{\"str\":{\"str\":\"Nat\",\"pre\":0},\"in\":3}",
   "{\"in\":4,\"num\":{\"i\":2,\"pre\":3}}",
   "{\"il\":1,\"succ\":0}",
   "{\"il\":2,\"max\":[1,0]}",
   "{\"imax\":[1,0],\"il\":2}",
   "{\"il\":3,\"param\":5}",
   "{\"ie\":9,\"natVal\":\"40000\"}",
   "{\"ie\":9,\"natVal\":\"123456789012345678901234567890\"}",
   "{\"ie\":9,\"strVal\":\"a\\\"b\\\\c\"}",
   "{\"ie\":9,\"strVal\":\"caf\\u00e9 \\ud83d\\ude00 \\n\"}",
   "{\"ie\":9,\"strVal\":\"\\ud800\"}",
   "{\"ie\":9,\"strVal\":\"\\x\"}",
   "{\"ie\":40,\"strVal\":\"a\"}",
   "{\"ie\":5,\"lam\":{\"binderInfo\":\"instImplicit\",\"body\":4,\"name\":1,\"type\":0}}",
   "{\"ie\":5,\"forallE\":{\"binderInfo\":\"implicit\",\"body\":4,\"name\":1,\"type\":0}}",
   "{\"ie\":1855,\"letE\":{\"body\":1854,\"name\":430,\"nondep\":false,\"type\":1809,\"value\":1845}}",
   "{\"ie\":112,\"proj\":{\"idx\":1,\"struct\":5,\"typeName\":23}}",
   "{\"ie\":7,\"const\":{\"name\":1,\"us\":[1, 2 ,3]}}",
   "{\"ie\":0,\"bvar\":0}",
   "{\"ie\":1,\"sort\":2}",
   "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"}}}",
   "   ",
   "",
   "{\"ie\":8,\"bvar\":0}\n{\"ie\":9,\"bvar\":1}",
   "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":2}}",
   "{\"def\":{\"all\":[28],\"hints\":\"abbrev\",\"levelParams\":[11],\"name\":28,\"safety\":\"safe\",\"type\":96,\"value\":99}}",
   "{\"def\":{\"all\":[46],\"hints\":{\"regular\":1},\"levelParams\":[],\"name\":46,\"safety\":\"safe\",\"type\":155,\"value\":160}}",
   "{\"def\":{\"all\":[46],\"hints\":{ \"regular\" : 1 },\"levelParams\":[],\"name\":46,\"safety\":\"safe\",\"type\":155,\"value\":160}}",
   "{\"thm\":{\"all\":[43],\"levelParams\":[],\"name\":43,\"type\":161,\"value\":166}}",
   "{\"quot\": {\"name\": 5, \"levelParams\": [], \"type\": 132, \"kind\": \"type\"}}",
   "{\"opaque\":{\"all\":[31],\"isUnsafe\":false,\"levelParams\":[],\"name\":31,\"type\":43,\"value\":108}}",
   "{\"inductive\":{\"ctors\":[{\"cidx\":0,\"induct\":1,\"isUnsafe\":false,\"levelParams\":[2],\"name\":9,\"numFields\":0,\"numParams\":2,\"type\":12}],\"recs\":[{\"all\":[1],\"isUnsafe\":false,\"k\":true,\"levelParams\":[11,2],\"name\":10,\"numIndices\":1,\"numMinors\":1,\"numMotives\":1,\"numParams\":2,\"rules\":[{\"ctor\":9,\"nfields\":0,\"rhs\":41}],\"type\":37}],\"types\":[{\"all\":[1],\"ctors\":[9],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[2],\"name\":1,\"numIndices\":1,\"numNested\":0,\"numParams\":2,\"type\":6}]}}",
   "{\"inductive\":{\"ctors\":[],\"recs\":[],\"types\":[]}}",
   -- the feature flags (task #630): all five, two of them, a non-boolean, a repeat
   "{\"inductive\":{\"ctors\":[],\"recs\":[],\"types\":[{\"all\":[1],\"ctors\":[],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"isImpredicative\":true,\"isK\":false,\"hasProjections\":false,\"hasEta\":false,\"hasLargeElim\":true,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":6}]}}",
   "{\"inductive\":{\"ctors\":[],\"recs\":[],\"types\":[{\"all\":[1],\"ctors\":[],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"isImpredicative\":true,\"isK\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":6}]}}",
   "{\"inductive\":{\"ctors\":[],\"recs\":[],\"types\":[{\"all\":[1],\"ctors\":[],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"hasEta\":1,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":6}]}}",
   "{\"inductive\":{\"ctors\":[],\"recs\":[],\"types\":[{\"all\":[1],\"ctors\":[],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"isK\":true,\"isK\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":6}]}}",
   -- `isReflexive` is optional (lean4 dropped it): absent, non-boolean, repeated
   "{\"inductive\":{\"ctors\":[],\"recs\":[],\"types\":[{\"all\":[1],\"ctors\":[],\"isRec\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":6}]}}",
   "{\"inductive\":{\"ctors\":[],\"recs\":[],\"types\":[{\"all\":[1],\"ctors\":[],\"isRec\":false,\"isReflexive\":0,\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":6}]}}",
   "{\"inductive\":{\"ctors\":[],\"recs\":[],\"types\":[{\"all\":[1],\"ctors\":[],\"isRec\":false,\"isReflexive\":false,\"isReflexive\":true,\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":6}]}}",
   -- the refusals
   "{\"ie\":8,\"app\":{\"arg\":1,\"fn\":7},\"nope\":1}",
   "{\"ie\":8,\"ie\":9,\"bvar\":0}",
   "{\"ie\":8,\"app\":{\"arg\":1}}",
   "{\"ie\":8,\"bvar\":0} x",
   "{\"ie\":8,\"str\":{\"pre\":0,\"str\":\"a\"}}",
   "{\"ie\":8,\"bvar\":x}",
   "{\"ie\":8,\"lam\":{\"binderInfo\":\"nope\",\"body\":4,\"name\":1,\"type\":0}}",
   "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"a}}",
   "{\"ie\":8,\"const\":{\"name\":1,\"us\":[1,]}}",
   "not an object",
   "{\"ie\":8,\"const\":{\"name\":1,\"us\":[01]}}",
   "{\"ie\":08,\"bvar\":0}",
   "{\"def\":{\"hints\":{\"regular\" 1},\"levelParams\":[],\"name\":46,\"type\":155,\"value\":160}}",
   "{\"def\":{\"hints\":{\"regulax\":1},\"levelParams\":[],\"name\":46,\"type\":155,\"value\":160}}",
   "{\"ie\":8,\"bvar\":0,}",
   "{,\"ie\":8}",
   "{\"ie\":8 \"bvar\":0}",
   "{\"ie\"8}",
   "{\"ie\":8,\"app\":{\"arg\":1,\"fn\":7}",
   "{\"meta\":{\"unbalanced\":[}}",
   "{\"meta\":[1,2]}",
   "{\"il\":2,\"max\":[1,0,3]}",
   -- the JSON grammar's corners (task #641)
   "{\"ie\":5,\"sort\":-0}",
   "{\"ie\":5,\"sort\":-1}",
   "{\"ie\":5,\"sort\":-01}",
   "{\"ie\":5,\"sort\":1.0}",
   "{\"ie\":5,\"sort\":1e3}",
   "{\"i\\u0065\":5,\"sort\":0}",
   "{\"ie\":5,\"natVal\":\"\\u0031\"}",
   "{\"ie\":5,\"natVal\":\"007\"}",
   "{\"ie\":5,\"natVal\":\"\"}",
   "{\"ie\":3,\"lam\":{\"binderInfo\":\"\\u0064efault\",\"body\":1,\"name\":2,\"type\":0}}",
   "{\"def\":{\"all\":[28],\"hints\":\"\\u0061bbrev\",\"levelParams\":[],\"name\":28,\"safety\":\"safe\",\"type\":96,\"value\":99}}",
   "{\"ie\":3,\"const\":{\"name\":1,\"us\":[-0, 1]}}",
   "{\"meta\":{\"a\":[1,-2,{\"b\":null},true,\"x\\n\"]}}",
   "{\"meta\":{\"a\":[1,2.5]}}",
   "{\"meta\":{\"a\" \"b\"}}",
   "{\"meta\":{\"a\":\"\\ud800\"}}",
   "{\"ie\":5,\"sort\":0}\r",
   "\t{\"ie\":5,\"sort\":0} "]

#guard probes.all fun s => specLine s == fastLine s

/-! ## The feature flags (task #630)

A type record of lean4export 3.2.0 carries five more booleans; each is
an optional slot of the recogniser, and the record is complete with all
five or with none (`IndTypeRec.flags`).  Some but not all is malformed,
rejected by `validateIndF`; a non-boolean or a repeated key is a scan
error. -/

def flagLine (fs : String) : String :=
  "{\"inductive\":{\"ctors\":[],\"recs\":[],\"types\":[{\"all\":[1],\"ctors\":[],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false," ++ fs ++
    "\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":6}]}}"

def typeRec? (s : String) : Option IndTypeRec :=
  match scan1 s with
  | some (.decl (.ind [t] _ _)) => some t
  | _ => none

#guard (typeRec? (flagLine "\"isImpredicative\":true,\"isK\":false,\"hasProjections\":false,\"hasEta\":false,\"hasLargeElim\":true,")).any
  fun t => t.flags == some ⟨true, false, false, false, true⟩ && !t.flagsPartial
-- order-free, like every other key
#guard (typeRec? (flagLine "\"hasLargeElim\":false,\"hasEta\":true,\"hasProjections\":true,\"isK\":false,\"isImpredicative\":false,")).any
  fun t => t.flags == some ⟨false, false, true, true, false⟩
#guard (typeRec? (flagLine "")).any fun t => t.flags == none && !t.flagsPartial
#guard (typeRec? (flagLine "\"isImpredicative\":true,\"isK\":false,")).any
  fun t => t.flags == none && t.flagsPartial
#guard scanErr (flagLine "\"hasEta\":1,") != none
#guard scanErr (flagLine "\"isK\":true,\"isK\":false,") == some .duplicateKey

/-! ## `isReflexive` is optional

lean4 dropped `isReflexive` from `InductiveVal`; the checker never read it.
A type record is read with or without it, and two records that differ
only in it read the same. -/

def reflLine (refl : String) : String :=
  "{\"inductive\":{\"ctors\":[],\"recs\":[],\"types\":[{\"all\":[1],\"ctors\":[2],\"isRec\":true," ++ refl ++
    "\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":6}]}}"

#guard (typeRec? (reflLine "")).any fun t => t.ctors == [2] && t.isRec
#guard (typeRec? (reflLine "\"isReflexive\":true,")).any fun t => t.ctors == [2] && t.isRec
#guard scanErr (reflLine "\"isReflexive\":1,") != none
#guard scanErr (reflLine "\"isReflexive\":true,\"isReflexive\":true,") == some .duplicateKey

-- The theorems' footprint: the standard three, nothing else.
/--
info: 'ConLeche.Frontend.scanLineFwd_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms scanLineFwd_ok_iff

/--
info: 'ConLeche.Json.jsonText_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ConLeche.Json.jsonText_det

end ConLecheTests
