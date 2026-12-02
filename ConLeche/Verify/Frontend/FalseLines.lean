module

public import ConLeche.Verify.Frontend.Digits
public import ConLeche.Verify.Scan.Line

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

theorem lineRecord_nameFalse (i : Nat) :
    lineRecord (lit s!"\{\"in\":{i},\"str\":\{\"pre\":0,\"str\":\"False\"}}") =
      some (.name i (.str 0 "False")) := by
  sorry

theorem nl_nameFalse (i : Nat) :
    10 ∉ lit s!"\{\"in\":{i},\"str\":\{\"pre\":0,\"str\":\"False\"}}" := by
  sorry

theorem lineRecord_constFalse (j i : Nat) :
    lineRecord (lit s!"\{\"ie\":{j},\"const\":\{\"name\":{i},\"us\":[]}}") =
      some (.expr j (.const i [])) := by
  sorry

theorem nl_constFalse (j i : Nat) :
    10 ∉ lit s!"\{\"ie\":{j},\"const\":\{\"name\":{i},\"us\":[]}}" := by
  sorry

theorem lineRecord_thm (k j v : Nat) :
    lineRecord
      (lit s!"\{\"thm\":\{\"all\":[{k}],\"levelParams\":[],\"name\":{k},\"type\":{j},\"value\":{v}}}") =
      some (.decl (.thm ⟨k, [], j⟩ v)) := by
  sorry

theorem nl_thm (k j v : Nat) :
    10 ∉ lit s!"\{\"thm\":\{\"all\":[{k}],\"levelParams\":[],\"name\":{k},\"type\":{j},\"value\":{v}}}" := by
  sorry

end ConLeche.Frontend
