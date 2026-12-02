module

public import ConLeche.Verify.Scan.Scalars

public section

/-!
# The member step: a key, a colon, a value position

Every slot loop of the scanner, at a key's opening quote at `i`, finds
the key's closing quote (`keyEnd`), classifies the key
(`keyOfMember`) and skips the colon (`valueAt`).  Against the JSON
reading of the line at `i + 1`: the key is the string the parser reads
(`parseStringRest`), its class is `Key.ofString` of that string (a key
the scanner classifies in place is plain ASCII, so its bytes are its
text), and the value starts where the parser looks for it.
-/

namespace ConLeche.Frontend

open ConLeche (Json)

theorem keyEnd_zero {b : ByteArray} {i : USize} (h : keyEnd b (i + 1) = 0) :
    Json.parseStringRest (lineRest b (i + 1)) = none := by
  sorry

theorem member_key {b : ByteArray} {i ke : USize} (hke : keyEnd b (i + 1) = ke) (h0 : ke ≠ 0) :
    ∃ body, Json.strBody (lineRest b (i + 1)) = some (body, lineRest b (ke + 1)) ∧
      keyOfMember b i ke = (match Json.unescape body with
        | some s => Key.ofString s
        | none => .kUnknown) ∧
      lineRest b (ke + 1) <:+ lineRest b (i + 1) ∧
      ke + 1 = posOf b (i + 1) (lineRest b (ke + 1)) ∧ (i + 1).toNat ≤ ke.toNat := by
  sorry

theorem valueAt_spec (b : ByteArray) (i ke : USize) (hke : (i + 1).toNat ≤ ke.toNat)
    (hk : ke + 1 = posOf b (i + 1) (lineRest b (ke + 1)))
    (hks : lineRest b (ke + 1) <:+ lineRest b (i + 1)) :
    (valueAt b i ke = i → ∀ r₂, Json.skipWs (lineRest b (ke + 1)) ≠ 0x3A :: r₂) ∧
    (valueAt b i ke ≠ i → ∃ r₂, Json.skipWs (lineRest b (ke + 1)) = 0x3A :: r₂ ∧
      Json.skipWs r₂ = lineRest b (valueAt b i ke) ∧
      lineRest b (valueAt b i ke) <:+ lineRest b (ke + 1) ∧
      valueAt b i ke = posOf b (ke + 1) (lineRest b (valueAt b i ke))) := by
  sorry

end ConLeche.Frontend
