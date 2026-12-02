module

public import ConLeche.Verify.Scan.Kit

public section

/-!
# The scalars: the scanner's primitives against the JSON reading

Each primitive of `ConLeche/Frontend/Scan/Scanner.lean` against the
corresponding reader of `ConLeche/Json/Parse.lean` on the rest of the
line: whitespace, digit runs and numbers, literals.  The proofs are the
primitives' own inductions, with `lineRest_of_lt` turning the byte at
`i` into the head of the line.
-/

namespace ConLeche.Frontend

open ConLeche (Json)

/-! ## Lists -/

theorem takeWhile_takeWhile_of_imp {p q : UInt8 → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ l : List UInt8, (l.takeWhile q).takeWhile p = l.takeWhile p
  | [] => rfl
  | x :: l => by
    by_cases hp : p x = true
    · simp [hp, h x hp, takeWhile_takeWhile_of_imp h l]
    · by_cases hq : q x = true
      · simp [hp, hq]
      · simp [hp, hq]

/-- A run of bytes that are no newline, read on the line or on the
array, is the same run. -/
theorem lineRest_takeWhile (b : ByteArray) (i : USize) {p : UInt8 → Bool} (hp : p 10 = false) :
    (lineRest b i).takeWhile p = (tailAt b i).takeWhile p := by
  unfold lineRest
  apply takeWhile_takeWhile_of_imp
  intro x hx
  simp only [bne_iff_ne, ne_eq]
  intro h; subst h; simp [hp] at hx

theorem toNat_toUSize {n : Nat} (h : n < USize.size) : n.toUSize.toNat = n := by
  simp [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem posOf_eq_iff {b : ByteArray} {i e : USize} {r : List UInt8} (hr : r <:+ lineRest b i) :
    e = posOf b i r ↔ e.toNat = i.toNat + ((lineRest b i).length - r.length) := by
  rw [← toNat_posOf hr]
  exact ⟨fun h => h ▸ rfl, fun h => USize.toNat_inj.mp h⟩

theorem posOf_self (b : ByteArray) (i : USize) : posOf b i (lineRest b i) = i := by
  simp [posOf, Nat.toUSize]

/-! ## Whitespace -/

theorem isWs_json {c : UInt8} (h : isWs c = true) : Json.isWs c = true := by
  simp only [isWs, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h <;> subst h <;> decide

theorem not_isWs_json {c : UInt8} (h : isWs c = false) (h10 : c ≠ 10) : Json.isWs c = false := by
  simp only [isWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  simp only [Json.isWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  exact ⟨⟨⟨h.1.1, h.1.2⟩, h10⟩, h.2⟩

/-- The scanner's whitespace skip is JSON's on the line. -/
theorem skipWs_eq (b : ByteArray) (i : USize) :
    skipWs b i = posOf b i (Json.skipWs (lineRest b i)) := by
  fun_induction skipWs b i with
  | case1 i h hws ih =>
    have h10 : b.uget i (usizeInBounds b i h) ≠ 10 := by intro hc; rw [hc] at hws; simp [isWs] at hws
    have hL := lineRest_of_lt h h10
    have hsuf : Json.skipWs (lineRest b (i + 1)) <:+ lineRest b (i + 1) := List.dropWhile_suffix _
    rw [ih]
    have hJ : Json.skipWs (lineRest b i) = Json.skipWs (lineRest b (i + 1)) := by
      rw [hL]; simp [Json.skipWs, isWs_json hws]
    rw [hJ]
    have hpos : posOf b i (lineRest b (i + 1)) = i + 1 := by
      refine ((posOf_eq_iff (by rw [hL]; exact List.suffix_cons _ _)).mpr ?_).symm
      rw [hL, usizeStep b i h]; simp
    have := posOf_shift (b := b) (i := i) (r' := lineRest b (i + 1)) (r := Json.skipWs (lineRest b (i + 1)))
      (by rw [hL]; exact List.suffix_cons _ _) hsuf
    rw [hpos] at this
    exact this
  | case2 i h hws =>
    by_cases h10 : b.uget i (usizeInBounds b i h) = 10
    · have hl := lineRest_nl h h10
      simp [Json.skipWs, posOf, Nat.toUSize, hl]
    · have hL := lineRest_of_lt h h10
      have hws' : isWs (b.uget i (usizeInBounds b i h)) = false := by simpa using hws
      have : Json.skipWs (lineRest b i) = lineRest b i := by
        rw [hL]; simp [Json.skipWs, not_isWs_json hws' h10]
      rw [this, posOf_self]
  | case3 i h =>
    have hl := lineRest_of_not_lt h
    simp [Json.skipWs, posOf, Nat.toUSize, hl]

theorem skipWs_suffix (b : ByteArray) (i : USize) : Json.skipWs (lineRest b i) <:+ lineRest b i :=
  List.dropWhile_suffix _

theorem lineRest_skipWs (b : ByteArray) (i : USize) :
    lineRest b (skipWs b i) = Json.skipWs (lineRest b i) := by
  rw [skipWs_eq, lineRest_posOf (skipWs_suffix b i)]

/-! ## Digit runs -/

theorem isDigit_json : Json.isDigit = isDigit := rfl

theorem skipDigits_toNat (b : ByteArray) (i : USize) :
    (skipDigits b i).toNat = i.toNat + ((tailAt b i).takeWhile isDigit).length := by
  fun_induction skipDigits b i with
  | case1 i h hd ih =>
    rw [ih, tailAt_of_lt h, List.takeWhile_cons_of_pos hd, usizeStep b i h]
    simp; omega
  | case2 i h hd =>
    rw [tailAt_of_lt h, List.takeWhile_cons_of_neg hd]; simp
  | case3 i h =>
    rw [tailAt_of_not_lt h]; simp

theorem le_skipDigits (b : ByteArray) (i : USize) : i ≤ skipDigits b i := by
  rw [USize.le_iff_toNat_le, skipDigits_toNat]; omega

theorem readNat_eq (b : ByteArray) (i : USize) (acc : Nat) :
    readNat b i acc =
      ((tailAt b i).takeWhile isDigit).foldl (fun acc d => acc * 10 + (d.toNat - 48)) acc := by
  fun_induction readNat b i acc with
  | case1 i acc h c hd ih =>
    rw [tailAt_of_lt h, List.takeWhile_cons_of_pos hd, List.foldl_cons, ih]
  | case2 i acc h c hd =>
    rw [tailAt_of_lt h, List.takeWhile_cons_of_neg hd, List.foldl_nil]
  | case3 i acc h =>
    rw [tailAt_of_not_lt h, List.takeWhile_nil, List.foldl_nil]

theorem digitStep (acc : UInt64) (c : UInt8) (hdig : isDigit c = true) (k : Nat)
    (hb : acc.toNat * 10 ^ (k + 1) + (10 ^ (k + 1) - 1) < 2 ^ 64) :
    (acc * 10 + (c - 48).toUInt64).toNat = acc.toNat * 10 + (c.toNat - 48) ∧
      (acc * 10 + (c - 48).toUInt64).toNat * 10 ^ k + (10 ^ k - 1) < 2 ^ 64 := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hdig
  have h48 : (48 : UInt8).toNat = 48 := by decide
  have h57 : (57 : UInt8).toNat = 57 := by decide
  have hlo : 48 ≤ c.toNat := by rw [← h48]; exact UInt8.le_iff_toNat_le.mp hdig.1
  have hhi : c.toNat ≤ 57 := by rw [← h57]; exact UInt8.le_iff_toNat_le.mp hdig.2
  have hd : (c - 48).toUInt64.toNat = c.toNat - 48 := by
    rw [UInt8.toNat_toUInt64, UInt8.toNat_sub_of_le c 48 hdig.1, h48]
  have hP : 1 ≤ (10 : Nat) ^ k := Nat.one_le_pow k 10 (by decide)
  rw [Nat.pow_succ] at hb
  have h10P : (10 : Nat) ≤ 10 ^ k * 10 := by omega
  have hmul : acc.toNat * 10 ≤ acc.toNat * (10 ^ k * 10) := Nat.mul_le_mul (Nat.le_refl _) h10P
  have h10 : (10 : UInt64).toNat = 10 := by decide
  have hb1 : acc.toNat * 10 < 2 ^ 64 := by omega
  have hb2 : acc.toNat * 10 + (c.toNat - 48) < 2 ^ 64 := by omega
  have haccval : (acc * 10 + (c - 48).toUInt64).toNat = acc.toNat * 10 + (c.toNat - 48) := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, hd, h10, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2]
  refine ⟨haccval, ?_⟩
  rw [haccval]
  have hexp : (acc.toNat * 10 + (c.toNat - 48)) * 10 ^ k
      = acc.toNat * (10 ^ k * 10) + (c.toNat - 48) * 10 ^ k := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ k)]
  have hle : (c.toNat - 48) * 10 ^ k ≤ 9 * 10 ^ k := Nat.mul_le_mul (by omega) (Nat.le_refl _)
  omega

/-- The machine-word accumulation over the digit run at `i` is the
naive fold, as long as the run cannot overflow. -/
theorem readNat64_eq (b : ByteArray) (i e : USize) (acc : UInt64) :
    skipDigits b i = e →
    acc.toNat * 10 ^ ((tailAt b i).takeWhile isDigit).length
        + (10 ^ ((tailAt b i).takeWhile isDigit).length - 1) < 2 ^ 64 →
    (readNat64 b i e acc).toNat
      = ((tailAt b i).takeWhile isDigit).foldl (fun a d => a * 10 + (d.toNat - 48)) acc.toNat := by
  fun_induction readNat64 b i e acc with
  | case1 i acc h hie ih =>
    intro he hb
    have hT := tailAt_of_lt h
    have hsd := skipDigits_toNat b i
    have hstep := usizeStep b i h
    have hdig : isDigit (b.uget i (usizeInBounds b i h)) = true := by
      cases hnd : isDigit (b.uget i (usizeInBounds b i h)) with
      | true => rfl
      | false =>
        exfalso
        have hnil : (tailAt b i).takeWhile isDigit = [] := by
          rw [hT, List.takeWhile_cons_of_neg (by simp [hnd])]
        rw [hnil, List.length_nil, Nat.add_zero, he] at hsd
        exact absurd (USize.lt_iff_toNat_lt.mp hie) (by omega)
    have hds : (tailAt b i).takeWhile isDigit
        = b.uget i (usizeInBounds b i h) :: (tailAt b (i + 1)).takeWhile isDigit := by
      rw [hT, List.takeWhile_cons_of_pos hdig]
    have hsd' := skipDigits_toNat b (i + 1)
    have hev : e.toNat = i.toNat + ((tailAt b i).takeWhile isDigit).length := by rw [← he, hsd]
    have he' : skipDigits b (i + 1) = e := by
      apply USize.toNat_inj.mp
      rw [hsd', hev, hds]
      simp only [List.length_cons]
      omega
    rw [hds] at hb
    simp only [List.length_cons] at hb
    obtain ⟨haccval, hb'⟩ := digitStep acc (b.uget i (usizeInBounds b i h)) hdig
      ((tailAt b (i + 1)).takeWhile isDigit).length hb
    rw [ih he' hb', haccval, hds, List.foldl_cons]
  | case2 i acc h hie =>
    intro he _hb
    have hsd := skipDigits_toNat b i
    have hnil : (tailAt b i).takeWhile isDigit = [] := by
      apply List.eq_nil_of_length_eq_zero
      have hev : e.toNat = i.toNat + ((tailAt b i).takeWhile isDigit).length := by rw [← he, hsd]
      have h2 : ¬ i.toNat < e.toNat := fun hx => hie (USize.lt_iff_toNat_lt.mpr hx)
      omega
    rw [hnil, List.foldl_nil]
  | case3 i acc h =>
    intro _he _hb
    rw [tailAt_of_not_lt h, List.takeWhile_nil, List.foldl_nil]

/-- `readNatAt` over the digit run at `i` is its value: the machine-word
path (at most 18 digits, which cannot overflow) and the `Nat` path agree
with the naive fold. -/

theorem digitsValue_eq (ds : List UInt8) :
    Json.digitsValue ds = ds.foldl (fun acc d => acc * 10 + (d.toNat - 48)) 0 := by
  unfold Json.digitsValue
  congr 1
  funext n d
  rw [Nat.mul_comm]

/-- `readNatAt` over a digit run is its value: the machine-word path
(at most 18 digits, which cannot overflow) and the `Nat` path agree. -/
theorem readNatAt_digits (b : ByteArray) (i : USize) (h45 : byteAt b i ≠ 45) :
    readNatAt b i (skipDigits b i) = Json.digitsValue ((tailAt b i).takeWhile isDigit) := by
  unfold readNatAt
  rw [digitsValue_eq]
  split
  · rename_i hle
    have h45' : (byteAt b i == 45) = false := by simpa using h45
    simp only [h45', Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hi := le_skipDigits b i
    have hsd := skipDigits_toNat b i
    have h1 : (skipDigits b i - i).toNat = (skipDigits b i).toNat - i.toNat :=
      USize.toNat_sub_of_le _ _ hi
    have h2 : (skipDigits b i - i).toNat ≤ (18 : USize).toNat := USize.le_iff_toNat_le.mp hle
    have h3 : ((18 : USize)).toNat = 18 := by simp
    have hk : ((tailAt b i).takeWhile isDigit).length ≤ 18 := by omega
    have h0 : (0 : UInt64).toNat = 0 := by decide
    have hmono : (10 : Nat) ^ ((tailAt b i).takeWhile isDigit).length ≤ 10 ^ 18 :=
      Nat.pow_le_pow_right (by decide) hk
    have h18 : (10 : Nat) ^ 18 < 2 ^ 64 := by decide
    have hbound : (0 : UInt64).toNat * 10 ^ ((tailAt b i).takeWhile isDigit).length
        + (10 ^ ((tailAt b i).takeWhile isDigit).length - 1) < 2 ^ 64 := by
      rw [h0, Nat.zero_mul]; omega
    rw [readNat64_eq b i (skipDigits b i) 0 rfl hbound, h0]
  · exact readNat_eq b i 0

/-! ## Agreement, generically -/

/-- The specification of a reader: a JSON value, decoded. -/
@[expose] def valueSpec (D : Json → Option α) (l : List UInt8) : Option (α × List UInt8) :=
  (Json.parseValue l).bind fun (j, r) => (D j).map (·, r)

theorem lt_posOf {b : ByteArray} {i : USize} {r : List UInt8} (hr : r <:+ lineRest b i)
    (hlt : r.length < (lineRest b i).length) : i < posOf b i r := by
  rw [USize.lt_iff_toNat_lt, toNat_posOf hr]; omega

/-- An agreement at a later position `j` of the line at `i` is one at `i`. -/
theorem Agrees.shift {b : ByteArray} {i j : USize} {res : ScanRes α} {spec : Option (α × List UInt8)}
    (h : Agrees b j res spec) (hj : lineRest b j <:+ lineRest b i)
    (hpos : j = posOf b i (lineRest b j)) : Agrees b i res spec := by
  cases res with
  | err e => cases spec <;> exact h
  | ok x e =>
    cases spec with
    | none => simp [Agrees] at h
    | some p =>
      obtain ⟨y, r⟩ := p
      obtain ⟨rfl, hr, rfl⟩ := h
      refine ⟨rfl, hr.trans hj, ?_⟩
      conv => lhs; rw [hpos]
      exact posOf_shift hj hr

theorem parseValue_suffix {l r : List UInt8} {v : Json} (h : Json.parseValue l = some (v, r)) :
    r <:+ l := by
  obtain ⟨s, rfl, _⟩ := Json.parseValue_sound h
  exact List.suffix_append _ _

theorem parseValue_length {l r : List UInt8} {v : Json} (h : Json.parseValue l = some (v, r)) :
    r.length < l.length := by
  obtain ⟨s, rfl, hv⟩ := Json.parseValue_sound h
  have := hv.length_pos
  simp; omega

/-! ## Numbers -/

theorem intEnd_spec (b : ByteArray) (v : USize) :
    match Json.parseInt (lineRest b v) with
    | none => intEnd b v = v
    | some (n, r) => r <:+ lineRest b v ∧ intEnd b v = posOf b v r ∧
        r.length < (lineRest b v).length ∧ (byteAt b v ≠ 45 → readNatAt b v (intEnd b v) = n) := by
  sorry

/-- The `Nat` reader the slot loops inline: `numEnd`, then `readNatAt`. -/
@[expose] def natRes (b : ByteArray) (v : USize) : ScanRes Nat :=
  let e := numEnd b v
  if e == v then .err ⟨v.toNat, .expectedNat⟩ else .ok (readNatAt b v e) e

theorem natRes_agrees (b : ByteArray) (v : USize) :
    Agrees b v (natRes b v) (valueSpec Json.nat? (lineRest b v)) := by
  sorry

theorem scanBool_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanBool b v) (valueSpec Json.bool? (lineRest b v)) := by
  sorry

/-! ## Strings -/

/-- A string's text, read from its opening quote. -/
@[expose] def strSpec (l : List UInt8) : Option (String × List UInt8) :=
  match l with
  | 0x22 :: t => Json.parseStringRest t
  | _ => none

theorem scanString_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanString b v) (strSpec (lineRest b v)) := by
  sorry

theorem valueSpec_str (l : List UInt8) : valueSpec Json.str? l = strSpec l := by
  sorry

theorem scanQuotedNat_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanQuotedNat b v) (valueSpec Json.natVal? (lineRest b v)) := by
  sorry

theorem scanBinderInfo_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanBinderInfo b v) (valueSpec Json.binderInfo? (lineRest b v)) := by
  sorry
