module

public import ConLeche.Verify.Scan.Objects

public section

/-!
# The line loop is the line schema

`scanLineLoop` (`ConLeche/Frontend/Scan/Scanner.lean`) reads the
members of a line.  Its specification is `decodeLine`
(`ConLeche/Verify/Scan/Schema.lean`), which folds `decodeLineMember`
over the members and matches the index key with the payload at the
end (`closeLine`).  That fold is the generic object decode of the slot
loops (`decodeMembers`) over the table `lineFields`, whose seen-bits
are `1` for the index key and `2` for the payload (`lineMembers_eq`),
followed by `closeLine`; so the loop's specification at a point inside
the line is `lineSpec`, the slot loops' `objSpec` with `closeLine` after
it, and the loop agrees with it by the slot loops' case lemmas.
-/

namespace ConLeche.Frontend

open ConLeche (Json)

/-! ## The line as an object kind -/

/-- The `meta` header's value: any object. -/
@[expose] def _root_.ConLeche.Json.metaVal? : Json → Option Unit
  | .obj _ => some ()
  | _ => none

/-- A list of exactly two indices (`max`, `imax`). -/
@[expose] def _root_.ConLeche.Json.pair? (j : Json) : Option (Nat × Nat) :=
  match j.natList? with
  | some [a, d] => some (a, d)
  | _ => none

/-- The state of a line's decode: its index key and its payload. -/
abbrev LineSt := Option (IdxKey × Nat) × LinePayload

/-- The keys of a line: an index key has the seen-bit `1`, a payload
key `2`. -/
@[expose] def lineFields : Key → Option (Field LineSt)
  | .kIn => some (.of 1 Json.nat? fun n (_, pl) => (some (.in, n), pl))
  | .kIl => some (.of 1 Json.nat? fun n (_, pl) => (some (.il, n), pl))
  | .kIe => some (.of 1 Json.nat? fun n (_, pl) => (some (.ie, n), pl))
  | .kBvar => some (.of 2 Json.nat? fun n (ix, _) => (ix, .expr (.bvar n)))
  | .kSort => some (.of 2 Json.nat? fun n (ix, _) => (ix, .expr (.sort n)))
  | .kSucc => some (.of 2 Json.nat? fun n (ix, _) => (ix, .level (.succ n)))
  | .kParam => some (.of 2 Json.nat? fun n (ix, _) => (ix, .level (.param n)))
  | .kMax => some (.of 2 Json.pair? fun (a, d) (ix, _) => (ix, .level (.max a d)))
  | .kImax => some (.of 2 Json.pair? fun (a, d) (ix, _) => (ix, .level (.imax a d)))
  | .kStr => some (.of 2 (fun j => (decodeStrName j).toOption) fun r (ix, _) => (ix, .name r))
  | .kNum => some (.of 2 (fun j => (decodeNumName j).toOption) fun r (ix, _) => (ix, .name r))
  | .kApp => some (.of 2 (fun j => (decodeApp j).toOption) fun r (ix, _) => (ix, .expr r))
  | .kLam => some (.of 2 (fun j => (decodeLam j).toOption) fun r (ix, _) => (ix, .expr r))
  | .kForallE => some (.of 2 (fun j => (decodeForall j).toOption) fun r (ix, _) => (ix, .expr r))
  | .kLetE => some (.of 2 (fun j => (decodeLet j).toOption) fun r (ix, _) => (ix, .expr r))
  | .kConst => some (.of 2 (fun j => (decodeConst j).toOption) fun r (ix, _) => (ix, .expr r))
  | .kProj => some (.of 2 (fun j => (decodeProj j).toOption) fun r (ix, _) => (ix, .expr r))
  | .kNatVal => some (.of 2 Json.natVal? fun n (ix, _) => (ix, .expr (.natVal n)))
  | .kStrVal => some (.of 2 Json.str? fun s (ix, _) => (ix, .expr (.strVal s)))
  | .kAxiom => some (.of 2 (fun j => (decodeAxiom j).toOption) fun d (ix, _) => (ix, .decl d))
  | .kDef => some (.of 2 (fun j => (decodeDef j).toOption) fun d (ix, _) => (ix, .decl d))
  | .kThm => some (.of 2 (fun j => (decodeThm j).toOption) fun d (ix, _) => (ix, .decl d))
  | .kOpaque => some (.of 2 (fun j => (decodeOpaque j).toOption) fun d (ix, _) => (ix, .decl d))
  | .kQuot => some (.of 2 (fun j => (decodeQuot j).toOption) fun d (ix, _) => (ix, .decl d))
  | .kInductive => some (.of 2 (fun j => (decodeInductive j).toOption) fun d (ix, _) => (ix, .decl d))
  | .kMeta => some (.of 2 Json.metaVal? fun _ (ix, _) => (ix, .header))
  | _ => none

/-- The record at the end of a line: its payload and index key matched. -/
@[expose] def lineFin (st : LineSt) : Option LineRec := (closeLine st.2 st.1).toOption

/-- The seen-bits of a line's state. -/
@[expose] def seenOf (st : LineSt) : UInt32 :=
  (if st.1.isSome then 1 else 0) ||| (if st.2.isAbsent then 0 else 2)

/-- The specification of the line loop standing at the line `l`. -/
@[expose] def lineSpec (w : Bool) (seen : UInt32) (st : LineSt) (l : List UInt8) :
    Option (LineRec × List UInt8) :=
  (objSpec lineFields 0 lineFin w seen st l).bind fun (o, r) => o.map (·, r)

/-- The scanner's index key (`0` none, `1` `in`, `2` `il`, `3` `ie`). -/
@[expose] def idxOf (k : UInt8) (idx : Nat) : Option (IdxKey × Nat) :=
  if k == 0 then none else if k == 1 then some (.in, idx) else if k == 2 then some (.il, idx)
  else some (.ie, idx)

/-! ## The fold is the generic decode -/

theorem seenOf_cases (st : LineSt) :
    seenOf st = 0 ∨ seenOf st = 1 ∨ seenOf st = 2 ∨ seenOf st = 3 := by
  unfold seenOf
  cases st.1.isSome <;> cases st.2.isAbsent <;> decide

theorem toOption_bind2 {ε α β γ : Type} (E : Except ε α) (g : α → β) (h : β → γ) :
    (do let p ← (do let x ← E; pure (g x)); pure (h p)).toOption = E.toOption.map (fun x => h (g x)) := by
  cases E <;> rfl

theorem lineMember_eq (k : String) (v : Json) (st : LineSt) :
    (decodeLineMember k v st.1 st.2).toOption =
      match lineFields (Key.ofString k) with
      | none => none
      | some f => if (seenOf st &&& f.mask) != 0 then none else f.read v st := by
  obtain ⟨ix, pl⟩ := st
  have hix : ∀ a p : Bool, (((if a then 1 else 0) ||| (if p then 0 else 2) : UInt32) &&& 1 != 0) = a := by
    decide
  have hpl : ∀ a p : Bool, (((if a then 1 else 0) ||| (if p then 0 else 2) : UInt32) &&& 2 != 0) = !p := by
    decide
  unfold decodeLineMember
  cases hk : Key.ofString k <;>
    simp only [lineFields, seenOf, Field.of, hix, hpl]
  all_goals
    first
    | rfl
    | (split <;> rename_i hc <;> (try simp only [hc, ↓reduceIte, Bool.false_eq_true])
       · rfl
       · first
         | (cases v.nat? <;> rfl)
         | (cases v.str? <;> rfl)
         | (cases v.natVal? <;> rfl)
         | (simp only [Json.metaVal?]; cases v <;> rfl)
         | (simp only [Json.pair?]
            cases v.natList? with
            | none => rfl
            | some l =>
              match l with
              | [] => rfl
              | [_] => rfl
              | [_, _] => rfl
              | _ :: _ :: _ :: _ => rfl)
         | exact toOption_bind2 _ _ _)

theorem seen_idx (ix : Option (IdxKey × Nat)) (pl : LinePayload) :
    (seenOf (ix, pl) &&& 1 != 0) = ix.isSome := by
  unfold seenOf; generalize ix.isSome = a; generalize pl.isAbsent = p; revert a p; decide

theorem seen_pl (ix : Option (IdxKey × Nat)) (pl : LinePayload) :
    (seenOf (ix, pl) &&& 2 != 0) = !pl.isAbsent := by
  unfold seenOf; generalize ix.isSome = a; generalize pl.isAbsent = p; revert a p; decide

theorem seen_or1 {ix : Option (IdxKey × Nat)} (h : ix.isSome = false) (pl : LinePayload)
    (p : IdxKey × Nat) : seenOf (ix, pl) ||| 1 = seenOf (some p, pl) := by
  unfold seenOf; simp only [h, Option.isSome_some]; generalize pl.isAbsent = q; revert q; decide

theorem seen_or2 (ix : Option (IdxKey × Nat)) {pl pl' : LinePayload} (h : pl.isAbsent = true)
    (h' : pl'.isAbsent = false) : seenOf (ix, pl) ||| 2 = seenOf (ix, pl') := by
  unfold seenOf; simp only [h, h']; generalize ix.isSome = a; revert a; decide

theorem lineFields_seen {K : Key} {f : Field LineSt} (hf : lineFields K = some f) {v : Json}
    {st st' : LineSt} (hr : f.read v st = some st') (hd : ¬ (seenOf st &&& f.mask != 0) = true) :
    seenOf st ||| f.mask = seenOf st' := by
  obtain ⟨ix, pl⟩ := st
  cases K <;> simp only [lineFields, reduceCtorEq, Option.some.injEq] at hf <;> subst hf <;>
    simp only [Field.of, Option.map_eq_some_iff] at hr <;> obtain ⟨x, -, rfl⟩ := hr <;>
    simp only [Field.of] at hd ⊢
  all_goals first
    | exact seen_or1 (by simpa [seen_idx] using hd) _ _
    | exact seen_or2 _ (by simpa [seen_pl] using hd) rfl

/-- **The line fold is the generic decode** over `lineFields`, with the
seen-bits of the state. -/
theorem lineMembers_eq (kvs : List (String × Json)) (st : LineSt) :
    ((decodeLineMembers kvs st.1 st.2) >>= fun (idx, pl) => closeLine pl idx).toOption =
      (decodeRest lineFields 0 lineFin kvs (seenOf st) st).bind id := by
  induction kvs generalizing st with
  | nil =>
    simp only [decodeLineMembers, decodeRest, decodeMembers, UInt32.and_zero, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, Option.bind_some, id]
    rfl
  | cons kv kvs ih =>
    obtain ⟨k, v⟩ := kv
    rw [decodeRest_cons]
    have hm := lineMember_eq k v st
    simp only [decodeLineMembers]
    cases hd : decodeLineMember k v st.1 st.2 with
    | error e =>
      rw [hd] at hm
      simp only [Except.toOption] at hm
      show none = _
      split
      · rfl
      · rename_i f hf
        rw [hf] at hm
        simp only at hm
        split
        · rfl
        · rename_i hdup
          simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hm
          rw [← hm]; rfl
    | ok st' =>
      rw [hd] at hm
      simp only [Except.toOption] at hm
      obtain ⟨ix', pl'⟩ := st'
      show ((decodeLineMembers kvs ix' pl') >>= fun (idx, pl) => closeLine pl idx).toOption = _
      rw [ih (ix', pl')]
      split
      · rename_i hf; rw [hf] at hm; cases hm
      · rename_i f hf
        rw [hf] at hm
        simp only at hm
        split
        · rename_i hdup; simp only [hdup, ↓reduceIte] at hm; cases hm
        · rename_i hdup
          simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hm
          rw [← hm, Option.bind_some, lineFields_seen hf hm.symm hdup]

theorem decodeLine_obj (kvs : List (String × Json)) :
    (decodeLine (.obj kvs)).toOption =
      (decodeRest lineFields 0 lineFin kvs 0 (none, .absent)).bind id := by
  have := lineMembers_eq kvs (none, .absent)
  have h0 : seenOf (none, .absent) = 0 := by decide
  rw [h0] at this
  rw [← this]
  rfl

/-! ## The payload readers -/

theorem scanStrName_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanStrName b v) (valueSpec (fun j => (decodeStrName j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanStrNameLoop_agrees b (v + 1) true 0 0 "" (fun h => absurd h (by decide))) _

theorem scanNumName_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanNumName b v) (valueSpec (fun j => (decodeNumName j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanNumNameLoop_agrees b (v + 1) true 0 0 0 (fun h => absurd h (by decide))) _

theorem scanAppExpr_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanAppExpr b v) (valueSpec (fun j => (decodeApp j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanAppExprLoop_agrees b (v + 1) true 0 0 0 (fun h => absurd h (by decide))) _

theorem scanLamExpr_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanLamExpr b v) (valueSpec (fun j => (decodeLam j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanLamExprLoop_agrees b (v + 1) true 0 .default 0 0 0 (fun h => absurd h (by decide))) _

theorem scanForallExpr_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanForallExpr b v) (valueSpec (fun j => (decodeForall j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanForallExprLoop_agrees b (v + 1) true 0 .default 0 0 0 (fun h => absurd h (by decide))) _

theorem scanLetExpr_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanLetExpr b v) (valueSpec (fun j => (decodeLet j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanLetExprLoop_agrees b (v + 1) true 0 0 0 false 0 0 (fun h => absurd h (by decide))) _

theorem scanConstExpr_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanConstExpr b v) (valueSpec (fun j => (decodeConst j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanConstExprLoop_agrees b (v + 1) true 0 0 [] (fun h => absurd h (by decide))) _

theorem scanProjExpr_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanProjExpr b v) (valueSpec (fun j => (decodeProj j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanProjExprLoop_agrees b (v + 1) true 0 0 0 0 (fun h => absurd h (by decide))) _

theorem scanAxiomDecl_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanAxiomDecl b v) (valueSpec (fun j => (decodeAxiom j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanAxiomDeclLoop_agrees b (v + 1) true 0 false [] 0 0 (fun h => absurd h (by decide))) _

theorem scanDefDecl_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanDefDecl b v) (valueSpec (fun j => (decodeDef j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanDefDeclLoop_agrees b (v + 1) true 0 (.regular 0) [] 0 "" 0 0 (fun h => absurd h (by decide))) _

theorem scanThmDecl_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanThmDecl b v) (valueSpec (fun j => (decodeThm j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanThmDeclLoop_agrees b (v + 1) true 0 [] 0 0 0 (fun h => absurd h (by decide))) _

theorem scanOpaqueDecl_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanOpaqueDecl b v) (valueSpec (fun j => (decodeOpaque j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanOpaqueDeclLoop_agrees b (v + 1) true 0 false [] 0 0 0 (fun h => absurd h (by decide))) _

theorem scanQuotDecl_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanQuotDecl b v) (valueSpec (fun j => (decodeQuot j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanQuotDeclLoop_agrees b (v + 1) true 0 "" [] 0 0 (fun h => absurd h (by decide))) _

theorem scanIndDecl_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanIndDecl b v) (valueSpec (fun j => (decodeInductive j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanIndDeclLoop_agrees b (v + 1) true 0 [] [] [] (fun h => absurd h (by decide))) _

/-- `max`/`imax`: an index list of two. -/
@[expose] def pairRes (b : ByteArray) (v : USize) : ScanRes (Nat × Nat) :=
  match scanNatList b v with
  | .ok [a, d] e => .ok (a, d) e
  | .ok _ _ => .err ⟨v.toNat, .expectedList⟩
  | .err err => .err err

theorem pairRes_agrees (b : ByteArray) (v : USize) :
    Agrees b v (pairRes b v) (valueSpec Json.pair? (lineRest b v)) := by
  have h := scanNatList_agrees' b v
  have hs : valueSpec Json.pair? (lineRest b v) =
      (valueSpec Json.natList? (lineRest b v)).bind fun (xs, r) =>
        (match xs with | [a, d] => some (a, d) | _ => none).map (·, r) := by
    unfold valueSpec Json.pair?
    cases Json.parseValue (lineRest b v) with
    | none => rfl
    | some p =>
      obtain ⟨j, r⟩ := p
      simp only [Option.bind_some]
      cases j.natList? with
      | none => rfl
      | some xs => match xs with
        | [] => rfl
        | [_] => rfl
        | [_, _] => rfl
        | _ :: _ :: _ :: _ => rfl
  rw [hs]
  unfold pairRes
  cases hr : scanNatList b v with
  | err e => rw [hr] at h; rw [h.err_inv]; trivial
  | ok xs e =>
    rw [hr] at h
    obtain ⟨r, hsp, hrs, hep⟩ := h.ok_inv
    rw [hsp]
    simp only [Option.bind_some]
    match xs with
    | [] => trivial
    | [_] => trivial
    | [_, _] => exact ⟨rfl, hrs, hep⟩
    | _ :: _ :: _ :: _ => trivial

theorem pairRes_err {b : ByteArray} {v : USize} {err : ScanErr} (h : scanNatList b v = .err err) :
    pairRes b v = .err err := by
  unfold pairRes; rw [h]

theorem pairRes_ok {b : ByteArray} {v e : USize} {a d : Nat} (h : scanNatList b v = .ok [a, d] e) :
    pairRes b v = .ok (a, d) e := by
  unfold pairRes; rw [h]

theorem pairRes_bad {b : ByteArray} {v e : USize} {xs : List Nat} (h : scanNatList b v = .ok xs e)
    (hx : ∀ a d, xs = [a, d] → False) : pairRes b v = .err ⟨v.toNat, .expectedList⟩ := by
  unfold pairRes; rw [h]
  match xs, hx with
  | [], _ => rfl
  | [_], _ => rfl
  | [a, d], hx => exact absurd rfl (hx a d)
  | _ :: _ :: _ :: _, _ => rfl

/-- The `meta` header's value, skipped. -/
@[expose] def metaRes (b : ByteArray) (v : USize) : ScanRes Unit :=
  if byteAt b v != 123 then .err ⟨v.toNat, .expectedObject⟩
  else if skipValue b v == 0 then .err ⟨v.toNat, .expectedObject⟩
  else .ok () (skipValue b v)

theorem metaRes_agrees (b : ByteArray) (v : USize) :
    Agrees b v (metaRes b v) (valueSpec Json.metaVal? (lineRest b v)) := by
  sorry

theorem metaRes_err1 {b : ByteArray} {v : USize} (hb : (byteAt b v != 123) = true) :
    metaRes b v = .err ⟨v.toNat, .expectedObject⟩ := by
  unfold metaRes; simp only [hb, ↓reduceIte]

theorem metaRes_err2 {b : ByteArray} {v : USize} (hb : ¬ (byteAt b v != 123) = true)
    (he : (skipValue b v == 0) = true) : metaRes b v = .err ⟨v.toNat, .expectedObject⟩ := by
  unfold metaRes; simp only [hb, he, Bool.false_eq_true, ↓reduceIte]

theorem metaRes_ok {b : ByteArray} {v : USize} (hb : ¬ (byteAt b v != 123) = true)
    (he : ¬ (skipValue b v == 0) = true) : metaRes b v = .ok () (skipValue b v) := by
  unfold metaRes; simp only [hb, he, Bool.false_eq_true, ↓reduceIte]

/-! ## The line's case lemmas -/

section LineCases
variable {b : ByteArray} {i : USize} {w : Bool} {seen : UInt32} {st : LineSt}

theorem line_of_obj (e' : ScanErr)
    (h : Agrees b i (.err ⟨0, .expectedObject⟩) (objSpec lineFields 0 lineFin w seen st (lineRest b i))) :
    Agrees b i (.err e' : ScanRes LineRec) (lineSpec w seen st (lineRest b i)) := by
  apply agrees_none; unfold lineSpec; rw [h.err_inv]; rfl

theorem line_ws (hi : i < b.usize) (hws : isWs (b.uget i (usizeInBounds b i hi)) = true)
    {res : ScanRes LineRec} (ih : Agrees b (i + 1) res (lineSpec w seen st (lineRest b (i + 1)))) :
    Agrees b i res (lineSpec w seen st (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) ≠ 10 := by intro h; rw [h] at hws; simp [isWs] at hws
  unfold lineSpec at ih ⊢
  rw [lineRest_of_lt hi hc, objSpec_ws lineFields 0 lineFin hws]
  exact ih.step hi hc

theorem line_comma (hi : i < b.usize) (h44 : (b.uget i (usizeInBounds b i hi) == 44) = true)
    (hw : ¬ w = true) (hseen : w = false → seen ≠ 0) {res : ScanRes LineRec}
    (ih : Agrees b (i + 1) res (lineSpec true seen st (lineRest b (i + 1)))) :
    Agrees b i res (lineSpec w seen st (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x2C := by simpa using h44
  have hc10 : b.uget i (usizeInBounds b i hi) ≠ 10 := by rw [hc]; decide
  have hw' : w = false := by simpa using hw
  subst hw'
  unfold lineSpec at ih ⊢
  rw [lineRest_of_lt hi hc10, hc, objSpec_comma _ _ _ _ _ hseen]
  exact ih.step hi hc10

theorem line_close_err (hi : i < b.usize) (h125 : (b.uget i (usizeInBounds b i hi) == 125) = true)
    (hbad : (w && seen != 0) = true ∨ lineFin st = none) {e : ScanErr} :
    Agrees b i (.err e) (lineSpec w seen st (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x7D := by simpa using h125
  apply agrees_none
  unfold lineSpec
  rw [lineRest_of_lt hi (by rw [hc]; decide), hc, objSpec_close]
  rcases hbad with h | h
  · simp [h]
  · simp [h]

theorem line_close_ok (hi : i < b.usize) (h125 : (b.uget i (usizeInBounds b i hi) == 125) = true)
    (h1 : ¬ (w && seen != 0) = true) {r : LineRec} (hr : lineFin st = some r) :
    Agrees b i (.ok r (i + 1)) (lineSpec w seen st (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x7D := by simpa using h125
  have hc10 : b.uget i (usizeInBounds b i hi) ≠ 10 := by rw [hc]; decide
  obtain ⟨hs, hp⟩ := lineRest_step hi hc10
  unfold lineSpec
  rw [lineRest_of_lt hi hc10, hc, objSpec_close]
  simp only [h1, Bool.false_eq_true, ↓reduceIte, UInt32.and_zero, bne_self_eq_false,
    Option.bind_some, hr, Option.map_some]
  exact ⟨rfl, hs, hp⟩

end LineCases

/-- A slot's value read, as an equation of the specifications. -/
theorem objSpec_read_eq {σ α β : Type} {fields : Key → Option (Field σ)} {req : UInt32}
    {fin : σ → α} {b : ByteArray} {i : USize} {seen : UInt32} {st : σ}
    (hfu : fields .kUnknown = none) (hi : i < b.usize)
    (h34 : (b.uget i (usizeInBounds b i hi) == 34) = true)
    (hke : ¬ (keyEnd b (i + 1) == 0) = true) (hv : ¬ (valueAt b i (keyEnd b (i + 1)) == i) = true)
    {K : Key} (hk : keyOfMember b i (keyEnd b (i + 1)) = K)
    {m : UInt32} {D : Json → Option β} {set : β → σ → σ}
    (hf : fields K = some (Field.of m D set))
    (hdup : ¬ (seen &&& m != 0) = true)
    {R : ScanRes β} (hR : Agrees b (valueAt b i (keyEnd b (i + 1))) R
      (valueSpec D (lineRest b (valueAt b i (keyEnd b (i + 1))))))
    {x : β} {e : USize} (hres : R = .ok x e) :
    objSpec fields req fin true seen st (lineRest b i) =
      objSpec fields req fin false (seen ||| m) (set x st) (lineRest b e) ∧
    lineRest b e <:+ lineRest b i ∧ e = posOf b i (lineRest b e) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x22 := by simpa using h34
  subst hres
  have hke' : keyEnd b (i + 1) ≠ 0 := by simpa using hke
  have hv' : valueAt b i (keyEnd b (i + 1)) ≠ i := by simpa using hv
  obtain ⟨hvs, -, hvp⟩ := member_pos hi hc hke' hv'
  obtain ⟨r, hspec, hrs, hep⟩ := hR.ok_inv
  have hre : lineRest b e = r := by rw [hep, lineRest_posOf hrs]
  refine ⟨?_, hre ▸ hrs.trans hvs, ?_⟩
  · rw [objSpec_member fields req fin hfu hi hc, hk]
    have hm : (Field.of m D set).mask = m := rfl
    simp only [hke, hv, Bool.false_eq_true, ↓reduceIte, hf, hm, hdup]
    rw [bind_read_of, hspec]
    simp only [Option.bind_some]
    rw [hre]
  · rw [hre, hep]
    conv => lhs; rw [hvp]
    exact posOf_shift hvs hrs

theorem line_read_ok {b : ByteArray} {i : USize} {w : Bool} {seen : UInt32} {st : LineSt}
    (hi : i < b.usize) (h34 : (b.uget i (usizeInBounds b i hi) == 34) = true) (hw : ¬ (!w) = true)
    (hke : ¬ (keyEnd b (i + 1) == 0) = true) (hv : ¬ (valueAt b i (keyEnd b (i + 1)) == i) = true)
    {K : Key} (hk : keyOfMember b i (keyEnd b (i + 1)) = K)
    {m : UInt32} {D : Json → Option β} {set : β → LineSt → LineSt}
    (hf : lineFields K = some (Field.of m D set))
    (hdup : ¬ (seen &&& m != 0) = true)
    {R : ScanRes β} (hR : Agrees b (valueAt b i (keyEnd b (i + 1))) R
      (valueSpec D (lineRest b (valueAt b i (keyEnd b (i + 1))))))
    {x : β} {e : USize} (hres : R = .ok x e) {res : ScanRes LineRec} {seen' : UInt32} {st' : LineSt}
    (ih : Agrees b e res (lineSpec false seen' st' (lineRest b e)))
    (hseen : seen ||| m = seen') (hst : set x st = st') :
    Agrees b i res (lineSpec w seen st (lineRest b i)) := by
  have hw' : w = true := by simpa using hw
  subst hw' hseen hst
  obtain ⟨heq, hs, hp⟩ := objSpec_read_eq (req := 0) (fin := lineFin) (seen := seen) (st := st) rfl hi h34
    hke hv hk hf hdup hR hres
  unfold lineSpec at ih ⊢
  rw [heq]
  exact ih.shift hs hp

/-! ## The seen-bits of the scanner's state -/

theorem idxOf_isSome (k : UInt8) (idx : Nat) : (idxOf k idx).isSome = (k != 0) := by
  unfold idxOf
  by_cases h0 : k = 0
  · subst h0; rfl
  · have : (k == 0) = false := by simpa using h0
    have hb : (k != 0) = true := by simp [bne, this]
    simp only [this, Bool.false_eq_true, ↓reduceIte, hb]
    split <;> (try split) <;> rfl

theorem seenOf_ne_iff (k : UInt8) (idx : Nat) (pl : LinePayload) :
    (seenOf (idxOf k idx, pl) != 0) = (k != 0 || !pl.isAbsent) := by
  unfold seenOf
  rw [show (idxOf k idx, pl).1 = idxOf k idx from rfl, idxOf_isSome]
  generalize (k != 0) = a; generalize pl.isAbsent = p; revert a p; decide

theorem seenOf_ne_zero {st : LineSt} (h : st.1.isSome = true ∨ st.2.isAbsent = false) :
    seenOf st ≠ 0 := by
  unfold seenOf
  rcases h with h | h
  · rw [h]; generalize st.2.isAbsent = p; revert p; decide
  · rw [h]; generalize st.1.isSome = a; revert a; decide

theorem lineFin_mismatch {k : UInt8} {idx : Nat} {pl : LinePayload} (hk3 : k ≤ 3)
    (h0 : pl = .absent → False) (h1 : ∀ r, pl = .name r → k = 1 → False)
    (h2 : ∀ r, pl = .level r → k = 2 → False) (h3 : ∀ r, pl = .expr r → k = 3 → False)
    (h4 : ∀ d, pl = .decl d → k = 0 → False) (h5 : pl = .header → k = 0 → False) :
    lineFin (idxOf k idx, pl) = none := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    have h := UInt8.le_iff_toNat_le.mp hk3
    have h3' : (3 : UInt8).toNat = 3 := rfl
    rw [h3'] at h
    have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 := by omega
    rcases this with h | h | h | h
    · exact .inl (UInt8.toNat_inj.mp h)
    · exact .inr (.inl (UInt8.toNat_inj.mp h))
    · exact .inr (.inr (.inl (UInt8.toNat_inj.mp h)))
    · exact .inr (.inr (.inr (UInt8.toNat_inj.mp h)))
  rcases hk with rfl | rfl | rfl | rfl <;> cases pl <;> simp_all [lineFin, closeLine, idxOf] <;> rfl

/-! ## The loop -/

/-- **The line loop agrees with the line schema** from every point
inside the line. -/
theorem scanLineLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (idxKind : UInt8) (idx : Nat)
    (pl : LinePayload) (hw : w = false → seenOf (idxOf idxKind idx, pl) ≠ 0) (hk3 : idxKind ≤ 3) :
    Agrees b i (scanLineLoop b i w idxKind idx pl)
      (lineSpec w (seenOf (idxOf idxKind idx, pl)) (idxOf idxKind idx, pl) (lineRest b i)) := by
  have hfu : lineFields .kUnknown = none := rfl
  fun_induction scanLineLoop b i w idxKind idx pl
  case case1 i w k8 idx pl hi c hws ih =>
    exact line_ws hi hws (ih hw hk3)
  case case2 i w k8 idx pl hi c hws h125 hbad =>
    exact line_close_err hi h125 (.inl (by rw [seenOf_ne_iff]; exact hbad))
  case case3 i w idx hi c hws h125 r hbad =>
    exact line_close_ok hi h125 (by rw [seenOf_ne_iff]; exact hbad) rfl
  case case4 i w idx hi c hws h125 r hbad =>
    exact line_close_ok hi h125 (by rw [seenOf_ne_iff]; exact hbad) rfl
  case case5 i w idx hi c hws h125 r hbad =>
    exact line_close_ok hi h125 (by rw [seenOf_ne_iff]; exact hbad) rfl
  case case6 i w idx hi c hws h125 d hbad =>
    exact line_close_ok hi h125 (by rw [seenOf_ne_iff]; exact hbad) rfl
  case case7 i w idx hi c hws h125 hbad =>
    exact line_close_ok hi h125 (by rw [seenOf_ne_iff]; exact hbad) rfl
  case case8 i w k8 idx hi c hws h125 hbad =>
    exact line_close_err hi h125 (.inr (by first | rfl | simp [lineFin, closeLine]))
  case case9 i w k8 idx pl hi c hws h125 hbad hm hm1 hm2 hm3 hm4 hm5 =>
    exact line_close_err hi h125 (.inr (lineFin_mismatch hk3 hm hm1 hm2 hm3 hm4 hm5))
  case case10 i k8 idx pl hi c hws h125 h44 =>
    exact line_of_obj _ (obj_comma_err hi h44 rfl)
  case case11 i w k8 idx pl hi c hws h125 h44 hnw ih =>
    exact line_comma hi h44 hnw hw (ih (fun h => absurd h (by decide)) hk3)
  case case12 i w k8 idx pl hi c hws h125 h44 h34 hnw =>
    exact line_of_obj _ (obj_quote_notwant hi h34 hnw)
  case case13 i w k8 idx pl hi c hws h125 h44 h34 hnw ke hke =>
    exact line_of_obj _ (obj_nokey hfu hi h34 hnw (.inl hke))
  case case14 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv =>
    exact line_of_obj _ (obj_nokey hfu hi h34 hnw (.inr hv))
  case case15 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_idx, idxOf_isSome]; exact hdup) rfl)
  case case16 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he))
  case case17 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_idx, idxOf_isSome]; exact hdup)
      (natRes_agrees b _) (natRes_ok he) (ih (fun _ => seenOf_ne_zero (.inl (by rw [hk] <;> rfl))) (by rw [hk] <;> decide))
      (by rw [hk]; exact seen_or1 (by rw [idxOf_isSome]; simpa using hdup) _ _) (by rw [hk] <;> rfl)
  case case18 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj =>
    exact absurd (obj_read_progress hi h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case19 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_idx, idxOf_isSome]; exact hdup) rfl)
  case case20 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he))
  case case21 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_idx, idxOf_isSome]; exact hdup)
      (natRes_agrees b _) (natRes_ok he) (ih (fun _ => seenOf_ne_zero (.inl (by rw [hk] <;> rfl))) (by rw [hk] <;> decide))
      (by rw [hk]; exact seen_or1 (by rw [idxOf_isSome]; simpa using hdup) _ _) (by rw [hk] <;> rfl)
  case case22 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj =>
    exact absurd (obj_read_progress hi h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case23 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_idx, idxOf_isSome]; exact hdup) rfl)
  case case24 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he))
  case case25 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_idx, idxOf_isSome]; exact hdup)
      (natRes_agrees b _) (natRes_ok he) (ih (fun _ => seenOf_ne_zero (.inl (by rw [hk] <;> rfl))) (by rw [hk] <;> decide))
      (by rw [hk]; exact seen_or1 (by rw [idxOf_isSome]; simpa using hdup) _ _) (by rw [hk] <;> rfl)
  case case26 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj =>
    exact absurd (obj_read_progress hi h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case27 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case28 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he))
  case case29 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj n ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (natRes_agrees b _) (natRes_ok he) (ih (fun _ => seenOf_ne_zero (.inr (by rw [hk] <;> rfl))) hk3)
      (seen_or2 _ (by simpa using hdup) (by rw [hk] <;> rfl)) (by rw [hk] <;> rfl)
  case case30 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj =>
    exact absurd (obj_read_progress hi h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case31 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case32 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he))
  case case33 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj n ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (natRes_agrees b _) (natRes_ok he) (ih (fun _ => seenOf_ne_zero (.inr (by rw [hk] <;> rfl))) hk3)
      (seen_or2 _ (by simpa using hdup) (by rw [hk] <;> rfl)) (by rw [hk] <;> rfl)
  case case34 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj =>
    exact absurd (obj_read_progress hi h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case35 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case36 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he))
  case case37 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj n ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (natRes_agrees b _) (natRes_ok he) (ih (fun _ => seenOf_ne_zero (.inr (by rw [hk] <;> rfl))) hk3)
      (seen_or2 _ (by simpa using hdup) (by rw [hk] <;> rfl)) (by rw [hk] <;> rfl)
  case case38 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj =>
    exact absurd (obj_read_progress hi h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case39 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case40 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he))
  case case41 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj n ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (natRes_agrees b _) (natRes_ok he) (ih (fun _ => seenOf_ne_zero (.inr (by rw [hk] <;> rfl))) hk3)
      (seen_or2 _ (by simpa using hdup) (by rw [hk] <;> rfl)) (by rw [hk] <;> rfl)
  case case42 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj =>
    exact absurd (obj_read_progress hi h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case43 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case44 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (pairRes_agrees b _) (pairRes_err hres))
  case case45 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e a d hj hres ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (pairRes_agrees b _) (pairRes_ok hres) (ih (fun _ => seenOf_ne_zero (.inr (by rw [hk] <;> rfl))) hk3)
      (seen_or2 _ (by simpa using hdup) (by rw [hk] <;> rfl)) (by rw [hk] <;> rfl)
  case case46 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e a d hj hres =>
    exact absurd (obj_read_progress hi h34 hke hv (pairRes_agrees b _) (pairRes_ok hres)) hj
  case case47 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup xs e hres hx =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (pairRes_agrees b _) (pairRes_bad hres hx))
  case case48 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case49 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (pairRes_agrees b _) (pairRes_err hres))
  case case50 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e a d hj hres ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (pairRes_agrees b _) (pairRes_ok hres) (ih (fun _ => seenOf_ne_zero (.inr (by rw [hk] <;> rfl))) hk3)
      (seen_or2 _ (by simpa using hdup) (by rw [hk] <;> rfl)) (by rw [hk] <;> rfl)
  case case51 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e a d hj hres =>
    exact absurd (obj_read_progress hi h34 hke hv (pairRes_agrees b _) (pairRes_ok hres)) hj
  case case52 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup xs e hres hx =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (pairRes_agrees b _) (pairRes_bad hres hx))
  case case53 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case54 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanStrName_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case55 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (scanStrName_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case56 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanStrName_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case57 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case58 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanNumName_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case59 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (scanNumName_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case60 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanNumName_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case61 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case62 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanAppExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case63 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (scanAppExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case64 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanAppExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case65 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case66 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanLamExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case67 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (scanLamExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case68 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanLamExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case69 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case70 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanForallExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case71 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (scanForallExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case72 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanForallExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case73 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case74 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanLetExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case75 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (scanLetExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case76 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanLetExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case77 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case78 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanConstExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case79 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (scanConstExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case80 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanConstExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case81 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case82 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanProjExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case83 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (scanProjExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case84 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanProjExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case85 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case86 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanQuotedNat_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case87 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup n e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (scanQuotedNat_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case88 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup n e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanQuotedNat_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case89 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case90 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanString_agrees' b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case91 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup s e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (scanString_agrees' b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case92 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup s e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanString_agrees' b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case93 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case94 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanAxiomDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case95 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (scanAxiomDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case96 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanAxiomDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case97 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case98 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanDefDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case99 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (scanDefDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case100 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanDefDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case101 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case102 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanThmDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case103 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (scanThmDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case104 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanThmDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case105 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case106 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanOpaqueDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case107 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (scanOpaqueDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case108 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanOpaqueDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case109 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case110 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanQuotDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case111 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (scanQuotDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case112 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanQuotDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case113 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case114 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanIndDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case115 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (scanIndDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case116 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanIndDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case117 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [Field.of]); rw [seen_pl]; exact hdup) rfl)
  case case118 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup hb =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (metaRes_agrees b _) (metaRes_err1 hb))
  case case119 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup hb e he =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (metaRes_agrees b _) (metaRes_err2 hb he))
  case case120 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup hb e he hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [Field.of]); rw [seen_pl]; exact hdup)
      (metaRes_agrees b _) (metaRes_ok hb he) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case121 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup hb e he hj =>
    exact absurd (obj_read_progress hi h34 hke hv (metaRes_agrees b _) (metaRes_ok hb he)) hj
  case case122 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hkn hkn1 hkn2 hkn3 hkn4 hkn5 hkn6 hkn7 hkn8 hkn9 hkn10 hkn11 hkn12 hkn13 hkn14 hkn15 hkn16 hkn17 hkn18 hkn19 hkn20 hkn21 hkn22 hkn23 hkn24 hkn25 =>
    refine line_of_obj _ (obj_unknown hfu hi h34 hnw ?_)
    show lineFields k = none
    clear_value k
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case123 i w k8 idx pl hi c hws h125 h44 h34 =>
    exact line_of_obj _ (obj_other hi hws h125 h44 h34)
  case case124 i w k8 idx pl hi =>
    exact line_of_obj _ (obj_end hi)

end ConLeche.Frontend
