module

public import ConLeche.Verify.Scan.Kit

public section

/-!
# The line scanner reads standard JSON, then the schema

`scanLineFwd b i` (`ConLeche/Frontend/Scan/Scanner.lean`) reads the
line that starts at `i`.  **`scanLineFwd_ok_iff`**: it returns the
record `r` exactly when the line's bytes are a JSON text
(`ConLeche/Json/Text.lean`) whose value the format schema decodes to
`r` (`decodeLine`, `ConLeche/Verify/Scan/Schema.lean`), and then the
position it returns is where the next line begins (`0` when no newline
ends the line).  **`scanLineFwd_err_iff`**: it fails exactly when the
line is no such text.  How it reports a failure is not specified.

The line is `lineAt b i`: the bytes from `i` up to the first newline,
or to the end of the array.
-/

namespace ConLeche.Frontend

open ConLeche (Json)
open ConLeche.Json (JsonText TextBytes)

/-- The bytes of the line at `i`: up to its newline, or to the end. -/
@[expose] def lineAt (b : ByteArray) (i : USize) : ByteArray := ⟨⟨lineRest b i⟩⟩

/-- Where the line after the one at `i` begins: past the newline that
ends it, or `0` when no newline does. -/
@[expose] def nextLine (b : ByteArray) (i : USize) : USize :=
  if (lineRest b i).length < (tailAt b i).length then
    (i.toNat + (lineRest b i).length + 1).toUSize
  else 0

/-- The record of a line by the specification: its bytes are a JSON
text, and the schema decodes the text's value. -/
@[expose] def lineRecord (line : List UInt8) : Option LineRec :=
  (Json.parseText line).bind fun v => (decodeLine v).toOption

theorem lineRecord_eq_some_iff (line : List UInt8) (r : LineRec) :
    lineRecord line = some r ↔ ∃ v, TextBytes line v ∧ decodeLine v = .ok r := by
  unfold lineRecord
  constructor
  · intro h
    cases hp : Json.parseText line with
    | none => rw [hp] at h; simp at h
    | some v =>
      rw [hp] at h
      refine ⟨v, Json.parseText_sound hp, ?_⟩
      simp only [Option.bind_some] at h
      cases hd : decodeLine v with
      | error e => rw [hd] at h; simp [Except.toOption] at h
      | ok r' => rw [hd] at h; simp [Except.toOption] at h; rw [h]
  · rintro ⟨v, hv, hd⟩
    rw [Json.parseText_complete hv]
    simp [hd, Except.toOption]

/-- **The scanner is the specification on the line**, list-level: the
record it returns is the line's record, and a failure is a line
without one. -/
theorem scanLineFwd_spec (b : ByteArray) (i : USize) :
    match scanLineFwd b i with
    | .ok r j => lineRecord (lineRest b i) = some r ∧ j = nextLine b i
    | .err _ => lineRecord (lineRest b i) = none := by
  sorry

/-- **The line scanner reads standard JSON, then the schema.** -/
theorem scanLineFwd_ok_iff (b : ByteArray) (i : USize) (r : LineRec) (j : USize) :
    scanLineFwd b i = .ok r j ↔
      (∃ v, JsonText (lineAt b i) v ∧ decodeLine v = .ok r) ∧ j = nextLine b i := by
  have h := scanLineFwd_spec b i
  have e1 : (∃ v, JsonText (lineAt b i) v ∧ decodeLine v = .ok r) ↔
      lineRecord (lineRest b i) = some r := (lineRecord_eq_some_iff _ r).symm
  rw [e1]
  cases hs : scanLineFwd b i with
  | ok r' j' =>
    rw [hs] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1, h2]
    constructor
    · intro he; cases he; exact ⟨rfl, rfl⟩
    · rintro ⟨he, rfl⟩; cases he; rfl
  | err e =>
    rw [hs] at h
    rw [h]
    simp

/-- **A line the scanner refuses is no line of the format.** -/
theorem scanLineFwd_err_iff (b : ByteArray) (i : USize) :
    (∃ e, scanLineFwd b i = .err e) ↔ ¬ ∃ v r, JsonText (lineAt b i) v ∧ decodeLine v = .ok r := by
  have h := scanLineFwd_spec b i
  constructor
  · rintro ⟨e, he⟩ ⟨v, r, hv, hd⟩
    rw [he] at h
    have := (lineRecord_eq_some_iff (lineRest b i) r).mpr ⟨v, hv, hd⟩
    rw [h] at this; cases this
  · intro hn
    cases hs : scanLineFwd b i with
    | err e => exact ⟨e, rfl⟩
    | ok r j =>
      rw [hs] at h
      exact absurd ⟨_, _, ((lineRecord_eq_some_iff _ r).mp h.1).choose_spec⟩ hn

end ConLeche.Frontend
