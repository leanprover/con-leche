module

public import ConLeche.Frontend.Paths

/-!
# A module's file name is a safe name

The name of a module's file is its last component with an extension (`modFile`,
`ConLeche/Frontend/Olean/Files.lean`): where the component is a `safeComp`, that name is a
`safeName` for each of the three extensions (`safeName_modExt`), so that the file system
model's law (`FS.abs_joinName`) applies to it.
-/

public section

namespace ConLeche

theorem takeWhile_dot (s e : List Char) :
    (s ++ '.' :: e).takeWhile (· != '.') = s.takeWhile (· != '.') := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.takeWhile_cons]
    split <;> simp_all

/-- What follows the first `.` is no part of a device name. -/
theorem deviceName_dot (s e : List Char) : deviceName (s ++ '.' :: e) = deviceName s := by
  unfold deviceName; rw [takeWhile_dot]

/-- **A safe component with an extension is a safe name**, the extension of `nameChar`s, not
empty, not ending with `.`, and at most 54 characters long. -/
theorem safeName_ext {s e : String} (hs : safeComp s = true)
    (he : e.toList.all nameChar = true ∧ e.toList ≠ [] ∧ e.toList.getLast? ≠ some '.' ∧
      e.toList.length ≤ 54) :
    safeName (s ++ "." ++ e) = true := by
  obtain ⟨he1, he2, he3, he4⟩ := he
  simp only [safeComp, safeName, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at hs ⊢
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hs
  simp only [String.toList_append, List.append_assoc]
  have hd : ("." : String).toList = ['.'] := by decide
  rw [hd, List.singleton_append, deviceName_dot]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, h6⟩
  · simp; omega
  · simp; omega
  · simp only [List.all_append, List.all_cons, h3, he1]; decide
  · cases hl : s.toList with
    | nil => simp [hl] at h1
    | cons x xs => simp_all
  · rw [List.getLast?_append, List.getLast?_cons]
    cases hg : e.toList.getLast? with
    | none => simp_all
    | some x => simp_all [Option.getD]

/-- **A module's file name is a safe name**, at each of the three extensions. -/
theorem safeName_modExt {s ext : String} (hs : safeComp s = true)
    (he : ext = "olean" ∨ ext = "olean.server" ∨ ext = "olean.private") :
    safeName (s ++ "." ++ ext) = true := by
  refine safeName_ext hs ?_
  rcases he with rfl | rfl | rfl <;> decide

end ConLeche
