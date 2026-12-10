module

public import ConLeche.Verify.Scan.Spec.Line
public import ConLeche.Json.Text
public import ConLeche.Verify.Scan.Spec.Schema
public import ConLeche.Frontend.Scan.Scanner
import ConLeche.Verify.Scan.Proof.Line
import ConLeche.Verify.Scan.Proof.JsonParseCorrect

/-!
# The line scanner is correct

The main theorems about `scanLineFwd`, the scanner behind the stream
reader (`ConLeche/Frontend/Scan/Scanner.lean`).  Their statements use
only the specification:

* `ConLeche/Json/Value.lean`: JSON values, with objects as lists of
  members;
* `ConLeche/Json/Text.lean`: `JsonText`, the RFC 8259 grammar as a
  relation between bytes and values;
* `ConLeche/Verify/Scan/Spec/Schema.lean`: `decodeLine`, the format's
  schema from a JSON value to a line record;
* `ConLeche/Verify/Scan/Spec/Line.lean`: `lineAt` and `nextLine`, how
  a stream is cut into lines.

They also mention the scanner and its records (`LineRec` and the
records it contains, `ConLeche/Frontend/Scan/Records.lean`).

This file and the specification files are what the theorems mean;
the proofs in `ConLeche/Verify/Scan/Proof/` may change with the
implementation.
-/

public section

namespace ConLeche.Frontend

open ConLeche (Json)
open ConLeche.Json (JsonText)

/-- The scanner returns a record exactly when the line is a JSON text whose value the schema
decodes to that record; it then returns where the next line starts. -/
theorem scanLineFwd_ok_iff (b : ByteArray) (i : USize) (r : LineRec) (j : USize) :
    scanLineFwd b i = .ok r j ↔
      (∃ v, JsonText (lineAt b i) v ∧ decodeLine v = some r) ∧ j = nextLine b i :=
  Proof.scanLineFwd_ok_iff b i r j

/-- The scanner fails exactly when the line is not a JSON text that the schema decodes. -/
theorem scanLineFwd_err_iff (b : ByteArray) (i : USize) :
    (∃ e, scanLineFwd b i = .err e) ↔ ¬ ∃ v r, JsonText (lineAt b i) v ∧ decodeLine v = some r :=
  Proof.scanLineFwd_err_iff b i

end ConLeche.Frontend

namespace ConLeche.Json

/-- The grammar is unambiguous: a JSON text denotes one value. -/
theorem jsonText_det {b : ByteArray} {v₁ v₂ : Json} (h₁ : JsonText b v₁) (h₂ : JsonText b v₂) :
    v₁ = v₂ :=
  Proof.jsonText_det h₁ h₂

end ConLeche.Json
