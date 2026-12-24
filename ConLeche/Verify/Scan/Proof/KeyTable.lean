module

import ConLeche.Verify.Scan.Proof.Scalars
public import ConLeche.Verify.Scan.Proof.Kit
import ConLeche.Verify.Scan.Proof.JsonParseCorrect
public import ConLeche.Verify.Scan.Proof.JsonParse

public section

/-!
# The key classifier against the key table

`keyAt` classifies a key by its first byte, its length and an unrolled
compare of the rest (`ConLeche/Frontend/Scan/Scanner.lean`).  On the
raw bytes `k` of a key, it is the table lookup `keyOf k` — the
spelling whose bytes are `k` — and a key it knows is plain ASCII, whose
text (`Json.unescape`) is its spelling, so `keyOf` agrees with
`Key.ofString` on it (`keyOf_sound`).
-/

namespace ConLeche.Frontend

open ConLeche (Json)

/-- The key whose spelling's bytes are `k`; `kUnknown` outside the
dialect. -/
def keyOf (k : List UInt8) : Key :=
  match keyTable.find? fun (s, _) => lit s == k with
  | some (_, key) => key
  | none => .kUnknown

/-! ### The key table's literals -/

theorem lit_all : lit "all" = [97, 108, 108] := by rw [lit_eq_toByteArray]; rfl
theorem lit_app : lit "app" = [97, 112, 112] := by rw [lit_eq_toByteArray]; rfl
theorem lit_arg : lit "arg" = [97, 114, 103] := by rw [lit_eq_toByteArray]; rfl
theorem lit_axiom : lit "axiom" = [97, 120, 105, 111, 109] := by rw [lit_eq_toByteArray]; rfl
theorem lit_binderInfo :
    lit "binderInfo" = [98, 105, 110, 100, 101, 114, 73, 110, 102, 111] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_body : lit "body" = [98, 111, 100, 121] := by rw [lit_eq_toByteArray]; rfl
theorem lit_bvar : lit "bvar" = [98, 118, 97, 114] := by rw [lit_eq_toByteArray]; rfl
theorem lit_byteArrayVal :
    lit "byteArrayVal" = [98, 121, 116, 101, 65, 114, 114, 97, 121, 86, 97, 108] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_cidx : lit "cidx" = [99, 105, 100, 120] := by rw [lit_eq_toByteArray]; rfl
theorem lit_const : lit "const" = [99, 111, 110, 115, 116] := by rw [lit_eq_toByteArray]; rfl
theorem lit_ctor : lit "ctor" = [99, 116, 111, 114] := by rw [lit_eq_toByteArray]; rfl
theorem lit_ctors : lit "ctors" = [99, 116, 111, 114, 115] := by rw [lit_eq_toByteArray]; rfl
theorem lit_def : lit "def" = [100, 101, 102] := by rw [lit_eq_toByteArray]; rfl
theorem lit_fn : lit "fn" = [102, 110] := by rw [lit_eq_toByteArray]; rfl
theorem lit_forallE :
    lit "forallE" = [102, 111, 114, 97, 108, 108, 69] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_hasEta :
    lit "hasEta" = [104, 97, 115, 69, 116, 97] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_hasLargeElim :
    lit "hasLargeElim" = [104, 97, 115, 76, 97, 114, 103, 101, 69, 108, 105, 109] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_hasProjections :
    lit "hasProjections" = [104, 97, 115, 80, 114, 111, 106, 101, 99, 116, 105, 111, 110, 115] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_hints : lit "hints" = [104, 105, 110, 116, 115] := by rw [lit_eq_toByteArray]; rfl
theorem lit_i : lit "i" = [105] := by rw [lit_eq_toByteArray]; rfl
theorem lit_idx : lit "idx" = [105, 100, 120] := by rw [lit_eq_toByteArray]; rfl
theorem lit_ie : lit "ie" = [105, 101] := by rw [lit_eq_toByteArray]; rfl
theorem lit_il : lit "il" = [105, 108] := by rw [lit_eq_toByteArray]; rfl
theorem lit_imax : lit "imax" = [105, 109, 97, 120] := by rw [lit_eq_toByteArray]; rfl
theorem lit_in : lit "in" = [105, 110] := by rw [lit_eq_toByteArray]; rfl
theorem lit_induct :
    lit "induct" = [105, 110, 100, 117, 99, 116] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_inductive :
    lit "inductive" = [105, 110, 100, 117, 99, 116, 105, 118, 101] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_isImpredicative :
    lit "isImpredicative" = [105, 115, 73, 109, 112, 114, 101, 100, 105, 99, 97, 116, 105, 118, 101] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_isK :
    lit "isK" = [105, 115, 75] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_isRec : lit "isRec" = [105, 115, 82, 101, 99] := by rw [lit_eq_toByteArray]; rfl
theorem lit_isReflexive :
    lit "isReflexive" = [105, 115, 82, 101, 102, 108, 101, 120, 105, 118, 101] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_isUnsafe :
    lit "isUnsafe" = [105, 115, 85, 110, 115, 97, 102, 101] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_k : lit "k" = [107] := by rw [lit_eq_toByteArray]; rfl
theorem lit_kind : lit "kind" = [107, 105, 110, 100] := by rw [lit_eq_toByteArray]; rfl
theorem lit_lam : lit "lam" = [108, 97, 109] := by rw [lit_eq_toByteArray]; rfl
theorem lit_letE : lit "letE" = [108, 101, 116, 69] := by rw [lit_eq_toByteArray]; rfl
theorem lit_levelParams :
    lit "levelParams" = [108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_max : lit "max" = [109, 97, 120] := by rw [lit_eq_toByteArray]; rfl
theorem lit_meta : lit "meta" = [109, 101, 116, 97] := by rw [lit_eq_toByteArray]; rfl
theorem lit_name : lit "name" = [110, 97, 109, 101] := by rw [lit_eq_toByteArray]; rfl
theorem lit_natVal : lit "natVal" = [110, 97, 116, 86, 97, 108] := by rw [lit_eq_toByteArray]; rfl
theorem lit_nfields :
    lit "nfields" = [110, 102, 105, 101, 108, 100, 115] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_nondep :
    lit "nondep" = [110, 111, 110, 100, 101, 112] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_num : lit "num" = [110, 117, 109] := by rw [lit_eq_toByteArray]; rfl
theorem lit_numFields :
    lit "numFields" = [110, 117, 109, 70, 105, 101, 108, 100, 115] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_numIndices :
    lit "numIndices" = [110, 117, 109, 73, 110, 100, 105, 99, 101, 115] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_numMinors :
    lit "numMinors" = [110, 117, 109, 77, 105, 110, 111, 114, 115] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_numMotives :
    lit "numMotives" = [110, 117, 109, 77, 111, 116, 105, 118, 101, 115] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_numNested :
    lit "numNested" = [110, 117, 109, 78, 101, 115, 116, 101, 100] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_numParams :
    lit "numParams" = [110, 117, 109, 80, 97, 114, 97, 109, 115] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_opaque :
    lit "opaque" = [111, 112, 97, 113, 117, 101] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_param : lit "param" = [112, 97, 114, 97, 109] := by rw [lit_eq_toByteArray]; rfl
theorem lit_pre : lit "pre" = [112, 114, 101] := by rw [lit_eq_toByteArray]; rfl
theorem lit_proj : lit "proj" = [112, 114, 111, 106] := by rw [lit_eq_toByteArray]; rfl
theorem lit_quot : lit "quot" = [113, 117, 111, 116] := by rw [lit_eq_toByteArray]; rfl
theorem lit_recs : lit "recs" = [114, 101, 99, 115] := by rw [lit_eq_toByteArray]; rfl
theorem lit_regular :
    lit "regular" = [114, 101, 103, 117, 108, 97, 114] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_rhs : lit "rhs" = [114, 104, 115] := by rw [lit_eq_toByteArray]; rfl
theorem lit_rules : lit "rules" = [114, 117, 108, 101, 115] := by rw [lit_eq_toByteArray]; rfl
theorem lit_safety :
    lit "safety" = [115, 97, 102, 101, 116, 121] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_sort : lit "sort" = [115, 111, 114, 116] := by rw [lit_eq_toByteArray]; rfl
theorem lit_str : lit "str" = [115, 116, 114] := by rw [lit_eq_toByteArray]; rfl
theorem lit_strVal :
    lit "strVal" = [115, 116, 114, 86, 97, 108] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_struct :
    lit "struct" = [115, 116, 114, 117, 99, 116] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_succ : lit "succ" = [115, 117, 99, 99] := by rw [lit_eq_toByteArray]; rfl
theorem lit_thm : lit "thm" = [116, 104, 109] := by rw [lit_eq_toByteArray]; rfl
theorem lit_type : lit "type" = [116, 121, 112, 101] := by rw [lit_eq_toByteArray]; rfl
theorem lit_typeName :
    lit "typeName" = [116, 121, 112, 101, 78, 97, 109, 101] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_types : lit "types" = [116, 121, 112, 101, 115] := by rw [lit_eq_toByteArray]; rfl
theorem lit_us : lit "us" = [117, 115] := by rw [lit_eq_toByteArray]; rfl
theorem lit_value : lit "value" = [118, 97, 108, 117, 101] := by rw [lit_eq_toByteArray]; rfl

/-! ### `keyOf`, first byte by first byte -/

private def lookupKey (k : List UInt8) : List (String × Key) → Key
  | [] => .kUnknown
  | (s, key) :: rest => if k = lit s then key else lookupKey k rest

private theorem keyOf_lookup (k : List UInt8) : keyOf k = lookupKey k keyTable := by
  unfold keyOf
  induction keyTable with
  | nil => rfl
  | cons entry rest ih =>
    have ⟨s, key⟩ := entry
    by_cases h : k = lit s
    · simp [lookupKey, h]
    · simp [lookupKey, h, Ne.symm h, ih]

/-- Closes `keyOf (c :: k') = <chain of ifs on k'>`: `keyOf` is `lookupKey` over the
table, whose spellings are rewritten to byte lists. -/
local macro "key_lookup" : tactic => `(tactic| (
  simp only [keyOf_lookup, keyTable, lookupKey, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_def, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isReflexive, lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp))

theorem keyOf_97 (k' : List UInt8) : keyOf (97 :: k') =
    if k' = [108, 108] then Key.kAll
    else if k' = [112, 112] then Key.kApp
    else if k' = [114, 103] then Key.kArg
    else if k' = [120, 105, 111, 109] then Key.kAxiom
    else Key.kUnknown := by
  key_lookup

theorem keyOf_98 (k' : List UInt8) : keyOf (98 :: k') =
    if k' = [105, 110, 100, 101, 114, 73, 110, 102, 111] then Key.kBinderInfo
    else if k' = [111, 100, 121] then Key.kBody
    else if k' = [118, 97, 114] then Key.kBvar
    else if k' = [121, 116, 101, 65, 114, 114, 97, 121, 86, 97, 108] then Key.kByteArrayVal
    else Key.kUnknown := by
  key_lookup

theorem keyOf_99 (k' : List UInt8) : keyOf (99 :: k') =
    if k' = [105, 100, 120] then Key.kCidx
    else if k' = [111, 110, 115, 116] then Key.kConst
    else if k' = [116, 111, 114] then Key.kCtor
    else if k' = [116, 111, 114, 115] then Key.kCtors
    else Key.kUnknown := by
  key_lookup

theorem keyOf_100 (k' : List UInt8) : keyOf (100 :: k') =
    if k' = [101, 102] then Key.kDef
    else Key.kUnknown := by
  key_lookup

theorem keyOf_102 (k' : List UInt8) : keyOf (102 :: k') =
    if k' = [110] then Key.kFn
    else if k' = [111, 114, 97, 108, 108, 69] then Key.kForallE
    else Key.kUnknown := by
  key_lookup

theorem keyOf_104 (k' : List UInt8) : keyOf (104 :: k') =
    if k' = [97, 115, 69, 116, 97] then Key.kHasEta
    else if k' = [97, 115, 76, 97, 114, 103, 101, 69, 108, 105, 109] then Key.kHasLargeElim
    else if k' = [97, 115, 80, 114, 111, 106, 101, 99, 116, 105, 111, 110, 115] then Key.kHasProjections
    else if k' = [105, 110, 116, 115] then Key.kHints
    else Key.kUnknown := by
  key_lookup

theorem keyOf_105 (k' : List UInt8) : keyOf (105 :: k') =
    if k' = [] then Key.kI
    else if k' = [100, 120] then Key.kIdx
    else if k' = [101] then Key.kIe
    else if k' = [108] then Key.kIl
    else if k' = [109, 97, 120] then Key.kImax
    else if k' = [110] then Key.kIn
    else if k' = [110, 100, 117, 99, 116] then Key.kInduct
    else if k' = [110, 100, 117, 99, 116, 105, 118, 101] then Key.kInductive
    else if k' = [115, 73, 109, 112, 114, 101, 100, 105, 99, 97, 116, 105, 118, 101] then Key.kIsImpredicative
    else if k' = [115, 75] then Key.kIsK
    else if k' = [115, 82, 101, 99] then Key.kIsRec
    else if k' = [115, 82, 101, 102, 108, 101, 120, 105, 118, 101] then Key.kIsReflexive
    else if k' = [115, 85, 110, 115, 97, 102, 101] then Key.kIsUnsafe
    else Key.kUnknown := by
  key_lookup

theorem keyOf_107 (k' : List UInt8) : keyOf (107 :: k') =
    if k' = [] then Key.kK
    else if k' = [105, 110, 100] then Key.kKind
    else Key.kUnknown := by
  key_lookup

theorem keyOf_108 (k' : List UInt8) : keyOf (108 :: k') =
    if k' = [97, 109] then Key.kLam
    else if k' = [101, 116, 69] then Key.kLetE
    else if k' = [101, 118, 101, 108, 80, 97, 114, 97, 109, 115] then Key.kLevelParams
    else Key.kUnknown := by
  key_lookup

theorem keyOf_109 (k' : List UInt8) : keyOf (109 :: k') =
    if k' = [97, 120] then Key.kMax
    else if k' = [101, 116, 97] then Key.kMeta
    else Key.kUnknown := by
  key_lookup

theorem keyOf_110 (k' : List UInt8) : keyOf (110 :: k') =
    if k' = [97, 109, 101] then Key.kName
    else if k' = [97, 116, 86, 97, 108] then Key.kNatVal
    else if k' = [102, 105, 101, 108, 100, 115] then Key.kNfields
    else if k' = [111, 110, 100, 101, 112] then Key.kNondep
    else if k' = [117, 109] then Key.kNum
    else if k' = [117, 109, 70, 105, 101, 108, 100, 115] then Key.kNumFields
    else if k' = [117, 109, 73, 110, 100, 105, 99, 101, 115] then Key.kNumIndices
    else if k' = [117, 109, 77, 105, 110, 111, 114, 115] then Key.kNumMinors
    else if k' = [117, 109, 77, 111, 116, 105, 118, 101, 115] then Key.kNumMotives
    else if k' = [117, 109, 78, 101, 115, 116, 101, 100] then Key.kNumNested
    else if k' = [117, 109, 80, 97, 114, 97, 109, 115] then Key.kNumParams
    else Key.kUnknown := by
  key_lookup

theorem keyOf_111 (k' : List UInt8) : keyOf (111 :: k') =
    if k' = [112, 97, 113, 117, 101] then Key.kOpaque
    else Key.kUnknown := by
  key_lookup

theorem keyOf_112 (k' : List UInt8) : keyOf (112 :: k') =
    if k' = [97, 114, 97, 109] then Key.kParam
    else if k' = [114, 101] then Key.kPre
    else if k' = [114, 111, 106] then Key.kProj
    else Key.kUnknown := by
  key_lookup

theorem keyOf_113 (k' : List UInt8) : keyOf (113 :: k') =
    if k' = [117, 111, 116] then Key.kQuot
    else Key.kUnknown := by
  key_lookup

theorem keyOf_114 (k' : List UInt8) : keyOf (114 :: k') =
    if k' = [101, 99, 115] then Key.kRecs
    else if k' = [101, 103, 117, 108, 97, 114] then Key.kRegular
    else if k' = [104, 115] then Key.kRhs
    else if k' = [117, 108, 101, 115] then Key.kRules
    else Key.kUnknown := by
  key_lookup

theorem keyOf_115 (k' : List UInt8) : keyOf (115 :: k') =
    if k' = [97, 102, 101, 116, 121] then Key.kSafety
    else if k' = [111, 114, 116] then Key.kSort
    else if k' = [116, 114] then Key.kStr
    else if k' = [116, 114, 86, 97, 108] then Key.kStrVal
    else if k' = [116, 114, 117, 99, 116] then Key.kStruct
    else if k' = [117, 99, 99] then Key.kSucc
    else Key.kUnknown := by
  key_lookup

theorem keyOf_116 (k' : List UInt8) : keyOf (116 :: k') =
    if k' = [104, 109] then Key.kThm
    else if k' = [121, 112, 101] then Key.kType
    else if k' = [121, 112, 101, 78, 97, 109, 101] then Key.kTypeName
    else if k' = [121, 112, 101, 115] then Key.kTypes
    else Key.kUnknown := by
  key_lookup

theorem keyOf_117 (k' : List UInt8) : keyOf (117 :: k') =
    if k' = [115] then Key.kUs
    else Key.kUnknown := by
  key_lookup

theorem keyOf_118 (k' : List UInt8) : keyOf (118 :: k') =
    if k' = [97, 108, 117, 101] then Key.kValue
    else Key.kUnknown := by
  key_lookup

/-! ### The classifier's arithmetic -/

private theorem keyLength {k : List UInt8} {kl : USize} (h : kl.toNat = k.length + 1)
    (n : USize) : (kl == n) = true ↔ k.length = n.toNat - 1 ∧ 0 < n.toNat := by
  rw [beq_iff_eq, ← USize.toNat_inj, h]
  omega

theorem keyOf_nil : keyOf [] = Key.kUnknown := by
  unfold keyOf keyTable
  simp only [lit_eq_toByteArray]
  rfl


/-! ### The unrolled literal compares (task #264)

`keyAt` compares a key's tail by `litN b j c₀ … c_{n-1}`, an unrolled
chain of `byteAt` equalities; when the key has exactly `n` more bytes,
every read is inside the key and the chain is the list equality. -/

/-- One byte of a key: the tail at `j` starts with `c`, so `byteAt b j = c`
and the tail at `j + 1` is the rest. -/
theorem key_byte_step {b : ByteArray} {j : USize} {c : UInt8} {t : List UInt8}
    (h : tailAt b j = c :: t) : byteAt b j = c ∧ tailAt b (j + 1) = t := by
  have hlt : j < b.usize := by
    by_cases hlt : j < b.usize
    · exact hlt
    · rw [tailAt_of_not_lt hlt] at h; exact absurd h (by simp)
  have hx := tailAt_of_lt hlt
  rw [h] at hx
  injection hx with h1 h2
  exact ⟨by rw [byteAt_eq, h]; rfl, h2.symm⟩

/-- A small `USize` literal step, `j + (m + 1) = j + m + 1`. -/
theorem usize_lit_step (j : USize) (m : Nat) (hm : m + 1 < 2 ^ 32) :
    j + (m + 1).toUSize = j + m.toUSize + 1 := by
  rw [USize.add_assoc]; congr 1
  apply USize.toNat_inj.mp
  have h1 : m + 1 < USize.size := Nat.lt_of_lt_of_le hm USize.le_size
  have h2 : m < USize.size := by omega
  have h3 : (1 : Nat) < USize.size := by omega
  simp only [USize.toNat_add, Nat.toUSize, USize.toNat_ofNat', USize.size] at *
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have : (1 : USize).toNat = 1 := by
    simp only [USize.toNat_ofNat] at *; exact Nat.mod_eq_of_lt h3
  rw [this, Nat.mod_eq_of_lt h1]
theorem usize_add_2 (j : USize) : j + 2 = j + 1 + 1 := usize_lit_step j 1 (by decide)
theorem usize_add_3 (j : USize) : j + 3 = j + 2 + 1 := usize_lit_step j 2 (by decide)
theorem usize_add_4 (j : USize) : j + 4 = j + 3 + 1 := usize_lit_step j 3 (by decide)
theorem usize_add_5 (j : USize) : j + 5 = j + 4 + 1 := usize_lit_step j 4 (by decide)
theorem usize_add_6 (j : USize) : j + 6 = j + 5 + 1 := usize_lit_step j 5 (by decide)
theorem usize_add_7 (j : USize) : j + 7 = j + 6 + 1 := usize_lit_step j 6 (by decide)
theorem usize_add_8 (j : USize) : j + 8 = j + 7 + 1 := usize_lit_step j 7 (by decide)
theorem usize_add_9 (j : USize) : j + 9 = j + 8 + 1 := usize_lit_step j 8 (by decide)
theorem usize_add_10 (j : USize) : j + 10 = j + 9 + 1 := usize_lit_step j 9 (by decide)
theorem usize_add_11 (j : USize) : j + 11 = j + 10 + 1 := usize_lit_step j 10 (by decide)
theorem usize_add_12 (j : USize) : j + 12 = j + 11 + 1 := usize_lit_step j 11 (by decide)
theorem usize_add_13 (j : USize) : j + 13 = j + 12 + 1 := usize_lit_step j 12 (by decide)

private def keyBytes (b : ByteArray) (j : USize) : Nat → List UInt8
  | 0 => []
  | n + 1 => byteAt b j :: keyBytes b (j + 1) n

private theorem keyBytes_eq {b : ByteArray} {j : USize} {k r : List UInt8} {n : Nat}
    (ht : tailAt b j = k ++ 34 :: r) (hl : k.length = n) : keyBytes b j n = k := by
  subst n
  induction k generalizing j with
  | nil => rfl
  | cons c cs ih =>
    have ⟨hb, ht'⟩ := key_byte_step (c := c) (t := cs ++ 34 :: r) ht
    rw [List.length_cons, keyBytes, hb, ih ht']

local macro "key_bytes " lit:ident ht:ident hl:ident : tactic => `(tactic| (
  rw [← keyBytes_eq $ht $hl]
  unfold $lit
  simp only [keyBytes, usize_add_13, usize_add_12, usize_add_11, usize_add_10,
    usize_add_9, usize_add_8, usize_add_7, usize_add_6, usize_add_5, usize_add_4,
    usize_add_3, usize_add_2, beq_iff_eq, Bool.and_eq_true, List.cons.injEq, and_true,
    and_assoc]))

theorem lit1_key {b : ByteArray} {j : USize} {k' r : List UInt8}
    (hT : tailAt b j = k' ++ 34 :: r) (c0 : UInt8)
    (hl : k'.length = 1) :
    (lit1 b j c0 = true) = (k' = [c0]) := by
  key_bytes lit1 hT hl

theorem lit2_key {b : ByteArray} {j : USize} {k' r : List UInt8}
    (hT : tailAt b j = k' ++ 34 :: r) (c0 c1 : UInt8)
    (hl : k'.length = 2) :
    (lit2 b j c0 c1 = true) = (k' = [c0, c1]) := by
  key_bytes lit2 hT hl

theorem lit3_key {b : ByteArray} {j : USize} {k' r : List UInt8}
    (hT : tailAt b j = k' ++ 34 :: r) (c0 c1 c2 : UInt8)
    (hl : k'.length = 3) :
    (lit3 b j c0 c1 c2 = true) = (k' = [c0, c1, c2]) := by
  key_bytes lit3 hT hl

theorem lit4_key {b : ByteArray} {j : USize} {k' r : List UInt8}
    (hT : tailAt b j = k' ++ 34 :: r) (c0 c1 c2 c3 : UInt8)
    (hl : k'.length = 4) :
    (lit4 b j c0 c1 c2 c3 = true) = (k' = [c0, c1, c2, c3]) := by
  key_bytes lit4 hT hl

theorem lit5_key {b : ByteArray} {j : USize} {k' r : List UInt8}
    (hT : tailAt b j = k' ++ 34 :: r) (c0 c1 c2 c3 c4 : UInt8)
    (hl : k'.length = 5) :
    (lit5 b j c0 c1 c2 c3 c4 = true) = (k' = [c0, c1, c2, c3, c4]) := by
  key_bytes lit5 hT hl

theorem lit6_key {b : ByteArray} {j : USize} {k' r : List UInt8}
    (hT : tailAt b j = k' ++ 34 :: r) (c0 c1 c2 c3 c4 c5 : UInt8)
    (hl : k'.length = 6) :
    (lit6 b j c0 c1 c2 c3 c4 c5 = true) = (k' = [c0, c1, c2, c3, c4, c5]) := by
  key_bytes lit6 hT hl

theorem lit7_key {b : ByteArray} {j : USize} {k' r : List UInt8}
    (hT : tailAt b j = k' ++ 34 :: r) (c0 c1 c2 c3 c4 c5 c6 : UInt8)
    (hl : k'.length = 7) :
    (lit7 b j c0 c1 c2 c3 c4 c5 c6 = true) = (k' = [c0, c1, c2, c3, c4, c5, c6]) := by
  key_bytes lit7 hT hl

theorem lit8_key {b : ByteArray} {j : USize} {k' r : List UInt8}
    (hT : tailAt b j = k' ++ 34 :: r) (c0 c1 c2 c3 c4 c5 c6 c7 : UInt8)
    (hl : k'.length = 8) :
    (lit8 b j c0 c1 c2 c3 c4 c5 c6 c7 = true) = (k' = [c0, c1, c2, c3, c4, c5, c6, c7]) := by
  key_bytes lit8 hT hl

theorem lit9_key {b : ByteArray} {j : USize} {k' r : List UInt8}
    (hT : tailAt b j = k' ++ 34 :: r) (c0 c1 c2 c3 c4 c5 c6 c7 c8 : UInt8)
    (hl : k'.length = 9) :
    (lit9 b j c0 c1 c2 c3 c4 c5 c6 c7 c8 = true) = (k' = [c0, c1, c2, c3, c4, c5, c6, c7, c8]) := by
  key_bytes lit9 hT hl

theorem lit10_key {b : ByteArray} {j : USize} {k' r : List UInt8}
    (hT : tailAt b j = k' ++ 34 :: r) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : UInt8)
    (hl : k'.length = 10) :
    (lit10 b j c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 = true) = (k' = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]) := by
  key_bytes lit10 hT hl

theorem lit11_key {b : ByteArray} {j : USize} {k' r : List UInt8}
    (hT : tailAt b j = k' ++ 34 :: r) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : UInt8)
    (hl : k'.length = 11) :
    (lit11 b j c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 = true) = (k' = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]) := by
  key_bytes lit11 hT hl

theorem lit13_key {b : ByteArray} {j : USize} {k' r : List UInt8}
    (hT : tailAt b j = k' ++ 34 :: r) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : UInt8)
    (hl : k'.length = 13) :
    (lit13 b j c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 = true) = (k' = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]) := by
  key_bytes lit13 hT hl

theorem lit14_key {b : ByteArray} {j : USize} {k' r : List UInt8}
    (hT : tailAt b j = k' ++ 34 :: r) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : UInt8)
    (hl : k'.length = 14) :
    (lit14 b j c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 = true) = (k' = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) := by
  key_bytes lit14 hT hl

private theorem keyCase {k v : List UInt8} {a b c : Key}
    (yes : k = v → a = b) (no : k ≠ v → a = c) : a = if k = v then b else c := by
  split
  · exact yes (by assumption)
  · exact no (by assumption)

private theorem keyLength_congr {p : Prop} [Decidable p] {a b c d : Key}
    (yes : p → a = b) (no : c = d) :
    (if p then a else c) = if p then b else d := by
  split
  · exact yes (by assumption)
  · exact no

/-- One first-byte case of `keyAt_eq`: the scanner's chain of tests on the key's length and
unrolled compares, against the spellings' `if` chain of `keyOf_<byte>`.  The compares become
list equalities (`litN_key`) under their length test, then the chains are matched arm by arm.
(A `split`-everything proof was tried: 11 times the elaboration cost, and it does not finish
for `i` and `n`.) -/
local macro "key_branch " hkl:ident hT:ident k:ident : tactic => `(tactic| (
  conv => lhs; simp [keyLength $hkl]
  apply Eq.trans
  · repeat
      apply keyLength_congr
      · intro h
        try simp (disch := assumption) only
          [lit1_key $hT, lit2_key $hT, lit3_key $hT, lit4_key $hT, lit5_key $hT,
            lit6_key $hT, lit7_key $hT, lit8_key $hT, lit9_key $hT, lit10_key $hT,
            lit11_key $hT, lit13_key $hT, lit14_key $hT]
        rfl
    rfl
  repeat
    apply keyCase
    · intro he
      subst $k
      simp
    intro hn
  simp [*]))

/-- The classifier — first byte, length, one unrolled compare — is the
table lookup. -/
theorem keyAt_eq {b : ByteArray} {i kl : USize} {k r : List UInt8}
    (happ : tailAt b (i + 1) = k ++ 34 :: r) (hkl : kl.toNat = k.length) :
    keyAt b i kl = keyOf k := by
  cases k with
  | nil =>
    have hb : byteAt b (i + 1) = 34 := by rw [byteAt_eq, happ]; rfl
    unfold keyAt
    rw [hb]
    exact keyOf_nil.symm
  | cons c k' =>
    have ⟨hb, hT2⟩ := key_byte_step (c := c) (t := k' ++ 34 :: r) happ
    simp only [List.length_cons] at hkl
    unfold keyAt
    rw [hb]
    split
    · -- 'a'
      rw [keyOf_97]
      key_branch hkl hT2 k'
    · -- 'b'
      rw [keyOf_98]
      key_branch hkl hT2 k'
    · -- 'c'
      rw [keyOf_99]
      key_branch hkl hT2 k'
    · -- 'd'
      rw [keyOf_100]
      key_branch hkl hT2 k'
    · -- 'f'
      rw [keyOf_102]
      key_branch hkl hT2 k'
    · -- 'h'
      rw [keyOf_104]
      key_branch hkl hT2 k'
    · -- 'i'
      rw [keyOf_105]
      key_branch hkl hT2 k'
    · -- 'k'
      rw [keyOf_107]
      key_branch hkl hT2 k'
    · -- 'l'
      rw [keyOf_108]
      key_branch hkl hT2 k'
    · -- 'm'
      rw [keyOf_109]
      key_branch hkl hT2 k'
    · -- 'n'
      rw [keyOf_110]
      key_branch hkl hT2 k'
    · -- 'o'
      rw [keyOf_111]
      key_branch hkl hT2 k'
    · -- 'p'
      rw [keyOf_112]
      key_branch hkl hT2 k'
    · -- 'q'
      rw [keyOf_113]
      key_branch hkl hT2 k'
    · -- 'r'
      rw [keyOf_114]
      key_branch hkl hT2 k'
    · -- 's'
      rw [keyOf_115]
      key_branch hkl hT2 k'
    · -- 't'
      rw [keyOf_116]
      key_branch hkl hT2 k'
    · -- 'u'
      rw [keyOf_117]
      key_branch hkl hT2 k'
    · -- 'v'
      rw [keyOf_118]
      key_branch hkl hT2 k'
    · key_lookup
      simp_all

/-! ## A key the classifier knows is its spelling's text -/

theorem fromUTF8_lit (s : String) : String.fromUTF8? ⟨⟨lit s⟩⟩ = some s := by
  rw [Json.fromUTF8_eq_some_iff, lit_eq_toByteArray, ← String.utf8Encode_toList, List.utf8Encode]

theorem lit_inj {s t : String} (h : lit s = lit t) : s = t := by
  have := fromUTF8_lit s
  rw [h, fromUTF8_lit t] at this
  exact (Option.some.inj this).symm

theorem keyTable_noesc : ∀ e ∈ keyTable, ∀ x ∈ lit e.1, x ≠ 92 := by
  simp only [keyTable, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body, lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_def, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints, lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec, lit_isReflexive, lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields, lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque, lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules, lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type, lit_typeName, lit_types, lit_us, lit_value]
  simp

/-- **The table lookup on a key's bytes is `Key.ofString` of its text**,
for every key the table knows. -/
theorem keyOf_sound {k : List UInt8} (h : keyOf k ≠ .kUnknown) :
    ∃ s, Json.unescape k = some s ∧ Key.ofString s = keyOf k := by
  unfold keyOf at h ⊢
  cases hf : keyTable.find? (fun (s, _) => lit s == k) with
  | none => rw [hf] at h; exact absurd rfl h
  | some e =>
    obtain ⟨s0, key⟩ := e
    have hmem := List.mem_of_find?_eq_some hf
    have hk : lit s0 = k := by simpa using List.find?_some hf
    subst hk
    refine ⟨s0, ?_, ?_⟩
    · rw [unescape_noesc (keyTable_noesc _ hmem), fromUTF8_lit]
    · unfold Key.ofString
      have : (keyTable.find? fun x => x.1 == s0) = keyTable.find? (fun (s, _) => lit s == lit s0) := by
        congr 1
        funext x
        obtain ⟨t, _⟩ := x
        simp only
        by_cases ht : t = s0
        · subst ht; simp
        · have : lit t ≠ lit s0 := fun hx => ht (lit_inj hx)
          rw [beq_eq_false_iff_ne.mpr ht, beq_eq_false_iff_ne.mpr this]
      rw [this, hf]

end ConLeche.Frontend
