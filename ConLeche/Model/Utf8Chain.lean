module

public section

/-!
# The bytes of a Lean string are a chain of the UTF-8 certificates' shapes (task #657)

A fact about Lean's own `String`, no model in sight: the bytes of every string
(`s.toByteArray`, which `s.toUTF8` is) are built from the empty list by the six shapes of the
UTF-8 certificates (`strCertStmts`, `ConLeche/Kernel/Checker.lean`): one code point's encoding
in front of a chain, in `String.utf8EncodeChar`'s formulas, for each of the five code-point
ranges.  `Model/StrCert.lean` inducts on the chain.
-/

namespace ConLeche.Model.Utf8Cert

/-- The byte lists the certificates make valid, by the same six rules. -/
inductive Chain : List UInt8 → Prop
  | nil : Chain []
  | c1 (n : Nat) (l : List UInt8) : n ≤ 127 → Chain l → Chain (UInt8.ofNat n :: l)
  | c2 (n : Nat) (l : List UInt8) : 128 ≤ n → n ≤ 2047 → Chain l →
      Chain (UInt8.ofNat (n / 64 % 32 + 192) ::
        UInt8.ofNat (n % 64 + 128) :: l)
  | c3a (n : Nat) (l : List UInt8) : 2048 ≤ n → n ≤ 55295 → Chain l →
      Chain (UInt8.ofNat (n / 4096 % 16 + 224) ::
        UInt8.ofNat (n / 64 % 64 + 128) ::
        UInt8.ofNat (n % 64 + 128) :: l)
  | c3b (n : Nat) (l : List UInt8) : 57344 ≤ n → n ≤ 65535 → Chain l →
      Chain (UInt8.ofNat (n / 4096 % 16 + 224) ::
        UInt8.ofNat (n / 64 % 64 + 128) ::
        UInt8.ofNat (n % 64 + 128) :: l)
  | c4 (n : Nat) (l : List UInt8) : 65536 ≤ n → n ≤ 1114111 → Chain l →
      Chain (UInt8.ofNat (n / 262144 % 8 + 240) ::
        UInt8.ofNat (n / 4096 % 64 + 128) ::
        UInt8.ofNat (n / 64 % 64 + 128) ::
        UInt8.ofNat (n % 64 + 128) :: l)

theorem enc (c : Char) :
    String.utf8EncodeChar c =
      if c.toNat ≤ 0x7f then [UInt8.ofNat c.toNat]
      else if c.toNat ≤ 0x7ff then
        [UInt8.ofNat (c.toNat / 64 % 32 + 192),
         UInt8.ofNat (c.toNat % 64 + 128)]
      else if c.toNat ≤ 0xffff then
        [UInt8.ofNat (c.toNat / 4096 % 16 + 224),
         UInt8.ofNat (c.toNat / 64 % 64 + 128),
         UInt8.ofNat (c.toNat % 64 + 128)]
      else
        [UInt8.ofNat (c.toNat / 262144 % 8 + 240),
         UInt8.ofNat (c.toNat / 4096 % 64 + 128),
         UInt8.ofNat (c.toNat / 64 % 64 + 128),
         UInt8.ofNat (c.toNat % 64 + 128)] := rfl

theorem chain_char (c : Char) (l : List UInt8) (h : Chain l) :
    Chain (String.utf8EncodeChar c ++ l) := by
  have hv := c.valid
  have hlt : c.toNat < 0xd800 ∨ (0xdfff < c.toNat ∧ c.toNat < 0x110000) := by
    exact hv
  rw [enc]
  split
  · exact .c1 _ _ (by assumption) h
  · split
    · exact .c2 _ _ (by omega) (by assumption) h
    · split
      · by_cases hs : c.toNat ≤ 55295
        · exact .c3a _ _ (by omega) hs h
        · exact .c3b _ _ (by omega) (by assumption) h
      · exact .c4 _ _ (by omega) (by omega) h

theorem chain_flatMap (m : List Char) : Chain (m.flatMap String.utf8EncodeChar) := by
  induction m with
  | nil => exact .nil
  | cons c m ih => simpa [List.flatMap_cons] using chain_char c _ ih

/-- **The bytes of a Lean string are a certificate chain.** -/
theorem chain_string (s : String) : Chain s.toByteArray.data.toList := by
  obtain ⟨m, hm⟩ := s.isValidUTF8
  rw [hm]
  have : (List.utf8Encode m).data.toList = m.flatMap String.utf8EncodeChar := by
    simp [List.utf8Encode]
  rw [this]; exact chain_flatMap m

/-- A chain's bytes, read as numerals, are what the certificates' formulas compute
(each formula value is below 256, so `UInt8.ofNat` keeps it). -/
theorem ofNat_toNat_lt (x : Nat) (h : x < 256) : (UInt8.ofNat x).toNat = x := by
  simp [Nat.mod_eq_of_lt h]

end ConLeche.Model.Utf8Cert
