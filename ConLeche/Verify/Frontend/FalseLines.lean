module

public import ConLeche.Verify.Frontend.Digits
public import ConLeche.Verify.Scan.Proof.Line
public import ConLeche.Verify.Scan.Proof.JsonParseCorrect
import ConLeche.Verify.Scan.Proof.LineFold

public section

/-!
# The three lines of the template, read (task #290)

The specification's record (`lineRecord`: JSON, then the schema) of
the three lines `jsonWithTheoremFalse` (`ConLeche/Accepts.lean`)
writes with `s!`:

* `{"in":i,"str":{"pre":0,"str":"False"}}` reads as the name entry
  `i ↦ str 0 "False"`;
* `{"ie":j,"const":{"name":i,"us":[]}}` as the expression entry
  `j ↦ const i []`;
* `{"thm":{"all":[k],"levelParams":[],"name":k,"type":j,"value":v}}`
  as the theorem record `thm ⟨k, [], j⟩ v`;

by computing the JSON parser and the schema on the line's bytes, the
four interpolated indices kept symbolic as decimal runs (`IsDec`,
`ConLeche/Verify/Frontend/Digits.lean`); and none of the three holds a
newline.
-/

namespace ConLeche.Frontend

open ConLeche (Json)
open ConLeche.Json


/-! ## Bytes of templates -/

-- the literal pieces of the three templates, as bytes
theorem tpl_in : lit (toString "{\"in\":") = [123, 34, 105, 110, 34, 58] := by
  rw [lit_eq_toByteArray]; decide
theorem tpl_strFalse : lit (toString ",\"str\":{\"pre\":0,\"str\":\"False\"}}") =
    [44, 34, 115, 116, 114, 34, 58, 123, 34, 112, 114, 101, 34, 58, 48, 44, 34, 115, 116, 114,
     34, 58, 34, 70, 97, 108, 115, 101, 34, 125, 125] := by
  rw [lit_eq_toByteArray]; decide
theorem tpl_ie : lit (toString "{\"ie\":") = [123, 34, 105, 101, 34, 58] := by
  rw [lit_eq_toByteArray]; decide
theorem tpl_constName : lit (toString ",\"const\":{\"name\":") =
    [44, 34, 99, 111, 110, 115, 116, 34, 58, 123, 34, 110, 97, 109, 101, 34, 58] := by
  rw [lit_eq_toByteArray]; decide
theorem tpl_usNil : lit (toString ",\"us\":[]}}") = [44, 34, 117, 115, 34, 58, 91, 93, 125, 125] := by
  rw [lit_eq_toByteArray]; decide
theorem tpl_thmAll : lit (toString "{\"thm\":{\"all\":[") =
    [123, 34, 116, 104, 109, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91] := by
  rw [lit_eq_toByteArray]; decide
theorem tpl_lpsName : lit (toString "],\"levelParams\":[],\"name\":") =
    [93, 44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58, 91, 93, 44, 34, 110,
     97, 109, 101, 34, 58] := by
  rw [lit_eq_toByteArray]; decide
theorem tpl_type : lit (toString ",\"type\":") = [44, 34, 116, 121, 112, 101, 34, 58] := by
  rw [lit_eq_toByteArray]; decide
theorem tpl_value : lit (toString ",\"value\":") = [44, 34, 118, 97, 108, 117, 101, 34, 58] := by
  rw [lit_eq_toByteArray]; decide
theorem tpl_close : lit (toString "}}") = [125, 125] := by
  rw [lit_eq_toByteArray]; decide

/-! ## Derivations without whitespace -/

theorem textBytes_of {s : List UInt8} {v : Json} (h : ValueText s v) : TextBytes s v := by
  have := TextBytes.mk (w₁ := []) (w₂ := []) (fun _ h => nomatch h) h (fun _ h => nomatch h)
  simpa using this

theorem textBytes_congr {l l' : List UInt8} {v : Json} (h : TextBytes l v) (e : l = l') :
    TextBytes l' v := e ▸ h

theorem obj_of {s : List UInt8} {kvs : List (String × Json)} (h : MembersText s kvs) :
    ValueText (0x7B :: s ++ [0x7D]) (.obj kvs) := by
  have := ValueText.obj (w₁ := []) (w₂ := []) (fun _ h => nomatch h) h (fun _ h => nomatch h)
  simpa using this

theorem members_cons {s t : List UInt8} {kv : String × Json} {kvs : List (String × Json)}
    (h : MemberText s kv) (ht : MembersText t kvs) : MembersText (s ++ 0x2C :: t) (kv :: kvs) := by
  have := MembersText.cons (w₁ := []) (w₂ := []) h (fun _ h => nomatch h) (fun _ h => nomatch h) ht
  simpa using this

theorem member_of {k s : List UInt8} {key : String} {v : Json} (hk : StringText k key)
    (hv : ValueText s v) : MemberText (k ++ 0x3A :: s) (key, v) := by
  have := MemberText.mk (w₁ := []) (w₂ := []) hk (fun _ h => nomatch h) (fun _ h => nomatch h) hv
  simpa using this

theorem string_of (cs : List Char) (h : ∀ c ∈ cs, PlainChar c) :
    StringText (0x22 :: cs.flatMap String.utf8EncodeChar ++ [0x22]) (String.ofList cs) :=
  .mk (strChars_flatMap cs h)

theorem num_of {d : List UInt8} {n : Nat} (hd : IsDec d n) : ValueText d (.num n) :=
  .num (.nonneg hd.intText)

theorem arr1_of {d : List UInt8} {n : Nat} (hd : IsDec d n) :
    ValueText (0x5B :: d ++ [0x5D]) (.arr [.num n]) := by
  have := ValueText.arr (w₁ := []) (w₂ := []) (fun _ h => nomatch h) (ElementsText.one (num_of hd))
    (fun _ h => nomatch h)
  simpa using this

theorem arr0_of : ValueText [0x5B, 0x5D] (.arr []) := by
  have := ValueText.emptyArr (w := []) (fun _ h => nomatch h)
  simpa using this

/-- A string of plain characters, its bytes and its text computed. -/
theorem string_lit {cs : List Char} {bs : List UInt8} {s : String} (h : ∀ c ∈ cs, PlainChar c)
    (e₁ : cs.flatMap String.utf8EncodeChar = bs) (e₂ : String.ofList cs = s) :
    StringText (0x22 :: bs ++ [0x22]) s := by
  rw [← e₁, ← e₂]; exact string_of cs h

/-- A key of the format, as a JSON string. -/
macro "key_of" cs:term:max bs:term:max s:term:max : term =>
  `(string_lit (cs := $cs) (bs := $bs) (s := $s) (by unfold ConLeche.Json.PlainChar; decide)
    (by decide) (by decide))

theorem isDigit_not_mem {d : List UInt8} {n : Nat} (hd : IsDec d n) : 10 ∉ d := by
  intro h
  have := hd.digits 10 h
  simp [isDigit] at this

/-! ## The name entry `{"in":i,"str":{"pre":0,"str":"False"}}` -/

theorem lineRecord_nameFalse (i : Nat) :
    lineRecord (lit s!"\{\"in\":{i},\"str\":\{\"pre\":0,\"str\":\"False\"}}") =
      some (.name i (.str 0 "False")) := by
  have hd := repr_isDec i
  rw [lit_append, lit_append, tpl_in, tpl_strFalse]
  generalize lit (toString i) = d at hd ⊢
  have hz : IsDec [48] 0 := ⟨by simp, by decide, by simp, by simp [digitsVal]⟩
  have hv := obj_of (members_cons (member_of (key_of ['i', 'n'] [105, 110] "in") (num_of hd))
    (MembersText.one (member_of (key_of ['s', 't', 'r'] [115, 116, 114] "str")
      (obj_of (members_cons (member_of (key_of ['p', 'r', 'e'] [112, 114, 101] "pre") (num_of hz))
        (MembersText.one (member_of (key_of ['s', 't', 'r'] [115, 116, 114] "str")
          (ValueText.str (key_of ['F', 'a', 'l', 's', 'e'] [70, 97, 108, 115, 101] "False")))))))))
  apply (lineRecord_eq_some_iff _ _).mpr
  refine ⟨_, textBytes_congr (textBytes_of hv) (by simp), ?_⟩
  rw [decodeLine_obj_eq_foldLine]
  simp [foldLine, decodeLineMembers, decodeLineMember, memberRead, decodeStrName, decodeObject,
    readMembers, fieldOf, strNameFields, Field.of, Json.nat?, Json.str?, FoldPayload.isAbsent,
    closeLine]

theorem nl_nameFalse (i : Nat) :
    10 ∉ lit s!"\{\"in\":{i},\"str\":\{\"pre\":0,\"str\":\"False\"}}" := by
  have hd := repr_isDec i
  rw [lit_append, lit_append, tpl_in, tpl_strFalse]
  generalize lit (toString i) = d at hd ⊢
  have := isDigit_not_mem hd
  simp [this]

/-! ## The expression entry `{"ie":j,"const":{"name":i,"us":[]}}` -/

theorem lineRecord_constFalse (j i : Nat) :
    lineRecord (lit s!"\{\"ie\":{j},\"const\":\{\"name\":{i},\"us\":[]}}") =
      some (.expr j (.const i [])) := by
  have hdj := repr_isDec j
  have hdi := repr_isDec i
  rw [lit_append, lit_append, lit_append, lit_append, tpl_ie, tpl_constName, tpl_usNil]
  generalize lit (toString j) = dj at hdj ⊢
  generalize lit (toString i) = di at hdi ⊢
  have hv := obj_of (members_cons (member_of (key_of ['i', 'e'] [105, 101] "ie") (num_of hdj))
    (MembersText.one (member_of (key_of ['c', 'o', 'n', 's', 't'] [99, 111, 110, 115, 116] "const")
      (obj_of (members_cons (member_of (key_of ['n', 'a', 'm', 'e'] [110, 97, 109, 101] "name")
        (num_of hdi))
        (MembersText.one (member_of (key_of ['u', 's'] [117, 115] "us") arr0_of)))))))
  apply (lineRecord_eq_some_iff _ _).mpr
  refine ⟨_, textBytes_congr (textBytes_of hv) (by simp), ?_⟩
  rw [decodeLine_obj_eq_foldLine]
  simp [foldLine, decodeLineMembers, decodeLineMember, memberRead, decodeConst, decodeObject,
    readMembers, fieldOf, constFields, Field.of, Json.nat?, Json.natList?, FoldPayload.isAbsent,
    closeLine]

theorem nl_constFalse (j i : Nat) :
    10 ∉ lit s!"\{\"ie\":{j},\"const\":\{\"name\":{i},\"us\":[]}}" := by
  have hdj := repr_isDec j
  have hdi := repr_isDec i
  rw [lit_append, lit_append, lit_append, lit_append, tpl_ie, tpl_constName, tpl_usNil]
  generalize lit (toString j) = dj at hdj ⊢
  generalize lit (toString i) = di at hdi ⊢
  have := isDigit_not_mem hdj
  have := isDigit_not_mem hdi
  simp [*]

/-! ## The theorem record -/

theorem lineRecord_thm (k j v : Nat) :
    lineRecord
      (lit s!"\{\"thm\":\{\"all\":[{k}],\"levelParams\":[],\"name\":{k},\"type\":{j},\"value\":{v}}}") =
      some (.decl (.thm ⟨k, [], j⟩ v)) := by
  have hdk := repr_isDec k
  have hdj := repr_isDec j
  have hdv := repr_isDec v
  rw [lit_append, lit_append, lit_append, lit_append, lit_append, lit_append, lit_append,
    lit_append, tpl_thmAll, tpl_lpsName, tpl_type, tpl_value, tpl_close]
  generalize lit (toString k) = dk at hdk ⊢
  generalize lit (toString j) = dj at hdj ⊢
  generalize lit (toString v) = dv at hdv ⊢
  have hv := obj_of (MembersText.one (member_of (key_of ['t', 'h', 'm'] [116, 104, 109] "thm")
    (obj_of (members_cons (member_of (key_of ['a', 'l', 'l'] [97, 108, 108] "all") (arr1_of hdk))
      (members_cons (member_of (key_of ['l', 'e', 'v', 'e', 'l', 'P', 'a', 'r', 'a', 'm', 's']
          [108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115] "levelParams") arr0_of)
        (members_cons (member_of (key_of ['n', 'a', 'm', 'e'] [110, 97, 109, 101] "name")
            (num_of hdk))
          (members_cons (member_of (key_of ['t', 'y', 'p', 'e'] [116, 121, 112, 101] "type")
              (num_of hdj))
            (MembersText.one (member_of (key_of ['v', 'a', 'l', 'u', 'e'] [118, 97, 108, 117, 101]
              "value") (num_of hdv))))))))))
  apply (lineRecord_eq_some_iff _ _).mpr
  refine ⟨_, textBytes_congr (textBytes_of hv) (by simp), ?_⟩
  rw [decodeLine_obj_eq_foldLine]
  simp [foldLine, decodeLineMembers, decodeLineMember, memberRead, decodeThm, decodeObject,
    readMembers, fieldOf, thmFields, cvFields, allField, valueField, Field.opt, Field.of,
    Field.check, Json.nat?, Json.natList?, FoldPayload.isAbsent, closeLine]

theorem nl_thm (k j v : Nat) :
    10 ∉ lit s!"\{\"thm\":\{\"all\":[{k}],\"levelParams\":[],\"name\":{k},\"type\":{j},\"value\":{v}}}" := by
  have hdk := repr_isDec k
  have hdj := repr_isDec j
  have hdv := repr_isDec v
  rw [lit_append, lit_append, lit_append, lit_append, lit_append, lit_append, lit_append,
    lit_append, tpl_thmAll, tpl_lpsName, tpl_type, tpl_value, tpl_close]
  generalize lit (toString k) = dk at hdk ⊢
  generalize lit (toString j) = dj at hdj ⊢
  generalize lit (toString v) = dv at hdv ⊢
  have := isDigit_not_mem hdk
  have := isDigit_not_mem hdj
  have := isDigit_not_mem hdv
  simp [*]

end ConLeche.Frontend
