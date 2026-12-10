module

public import ConLeche.Frontend.ExportC
public import ConLeche.Verify.Scan.Proof.Line

public section

/-!
# The parse is a fold over the lines (task #290)

`parseBytes` reads its input through `feedChunk` — a loop over a
`ByteArray` at `USize` positions whose reader is the line scanner
`scanLineFwd` — and finishes with `applyFinalLine`.  This module states
what that computes as a function of the byte LIST alone: `parseLines`,
the specification's record of each line (`lineRecord`: the line's
bytes are a JSON text, decoded by the format schema) applied with
`applyLine`, line by line.  `parseBytes_toOption` says the two agree
whenever the input fits in the address space (`USize` positions are
machine words; the hypothesis is what makes them the list positions) —
and `parseBytes`'s size guard makes every parse that returns a result
one that does.  Only success is compared: the scanner's error messages
are its own.

`parseLines` is then read through the newline structure of its input:
`parseLines_split` says a parse of `l ++ 10 :: m` reaches `m` as a line
start — after some successful steps on the lines of `l` — and
`parseLines_reach` that a successful parse is a chain of successful
steps (`Reach`), which is how the file theorem carries a state
invariant across the arbitrary parts of the file.
-/

namespace ConLeche.Frontend

/-- One line's record applied: the next state, or nothing. -/
@[expose] def applyOk (st : StateD) (r : LineRec) (lineNo : Nat) : Option StateD :=
  match applyLine st r lineNo with
  | .ok (.inl st) => some st
  | _ => none

/-- The parse of a byte list, line by line: each line's record by the
specification (`lineRecord`), applied with `applyLine`; the last line
is the one without a newline, and an empty one is no line.  Exposed:
`ConLeche/Verify/Frontend/Chunks.lean` unfolds it. -/
@[expose] def parseLines (st : StateD) (l : List UInt8) (lineNo : Nat) : Option StateD :=
  if l.isEmpty then some st
  else
    match lineRecord (l.takeWhile (· != 10)) with
    | none => none
    | some r =>
      match applyOk st r lineNo with
      | none => none
      | some st =>
        match h : l.dropWhile (· != 10) with
        | [] => some st
        | _ :: rest =>
          have : rest.length < l.length := by
            have := congrArg List.length h
            have := (List.dropWhile_suffix (p := (· != (10 : UInt8))) (l := l)).length_le
            simp at *; omega
          parseLines st rest (lineNo + 1)
termination_by l.length

/-! ## The line at a position -/

theorem tailAt_split (b : ByteArray) (i : USize) :
    tailAt b i = lineRest b i ++ (tailAt b i).dropWhile (· != 10) :=
  List.takeWhile_append_dropWhile.symm

/-- The newline that ends the line at `i`, and where the next line
begins. -/
theorem length_lineRest_lt {b : ByteArray} {i : USize} (h : (lineRest b i).length < (tailAt b i).length) :
    ∃ d, (tailAt b i).dropWhile (· != 10) = 10 :: d := by
  have hs := tailAt_split b i
  have hl := congrArg List.length hs
  simp only [List.length_append] at hl
  cases hd : (tailAt b i).dropWhile (· != 10) with
  | nil => rw [hd, List.length_nil, Nat.add_zero] at hl; omega
  | cons c d =>
    have := List.head_dropWhile_not (p := (· != (10 : UInt8))) (l := tailAt b i) (by rw [hd]; simp)
    simp only [hd, List.head_cons, bne_eq_false_iff_eq] at this
    rw [this]; exact ⟨d, rfl⟩

theorem toNat_nextLine {b : ByteArray} {i : USize} (h : (lineRest b i).length < (tailAt b i).length) :
    (nextLine b i).toNat = i.toNat + (lineRest b i).length + 1 := by
  rw [nextLine_eq]
  simp only [h, ↓reduceIte]
  have h1 := length_tailAt b i
  have h2 := USize.toNat_lt_size b.usize
  have h3 : (i.toNat + (lineRest b i).length + 1) < USize.size := by omega
  simp only [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt h3]

theorem nextLine_ne_zero_iff {b : ByteArray} {i : USize} :
    nextLine b i ≠ 0 ↔ (lineRest b i).length < (tailAt b i).length := by
  constructor
  · intro h; rw [nextLine_eq] at h; split at h
    · assumption
    · exact absurd rfl h
  · intro h hz
    have := toNat_nextLine h
    rw [hz] at this; simp at this

/-- The newline that ends the line at `i`, and where the next line
begins. -/
theorem dropWhile_nextLine {b : ByteArray} {i : USize} (h : nextLine b i ≠ 0) :
    (tailAt b i).dropWhile (· != 10) = 10 :: tailAt b (nextLine b i) := by
  have hl := nextLine_ne_zero_iff.mp h
  obtain ⟨d, hd⟩ := length_lineRest_lt hl
  rw [hd]
  congr 1
  have hs := tailAt_split b i
  rw [hd] at hs
  have : tailAt b (nextLine b i) = (tailAt b i).drop ((lineRest b i).length + 1) := by
    unfold tailAt; rw [toNat_nextLine hl, List.drop_drop]; congr 1
  rw [this, hs]
  simp

theorem dropWhile_nextLine_zero {b : ByteArray} {i : USize} (h : nextLine b i = 0) :
    (tailAt b i).dropWhile (· != 10) = [] := by
  have hl : ¬ (lineRest b i).length < (tailAt b i).length := fun hl => nextLine_ne_zero_iff.mpr hl h
  have hs := congrArg List.length (tailAt_split b i)
  simp only [List.length_append] at hs
  exact List.eq_nil_of_length_eq_zero (by omega)

theorem lt_nextLine {b : ByteArray} {i : USize} (h : nextLine b i ≠ 0) : i < nextLine b i := by
  rw [USize.lt_iff_toNat_lt, toNat_nextLine (nextLine_ne_zero_iff.mp h)]; omega

/-! ## `feedChunk` and `applyFinalLine` compute `parseLines` -/

/-- What `parseBytes` does with a `feedChunk` result. -/
@[expose] def finishChunk (b : ByteArray) : Except (CheckError × Nat) (StateD × Nat × USize) →
    Except (CheckError × Nat) StateD
  | .error e => .error e
  | .ok (st, lineNo, tail) =>
    if tail < b.usize then applyFinalLine st b tail lineNo else .ok st

theorem applyOk_toOption (st : StateD) (r : LineRec) (n : Nat) :
    (match applyLine st r n with
      | .error msg => (Except.error (.internal msg, n + 1) : Except (CheckError × Nat) StateD)
      | .ok (.inr v) => .error (v.toError, n + 1)
      | .ok (.inl st) => .ok st).toOption = applyOk st r n := by
  unfold applyOk
  split <;> rename_i h <;> simp [h, Except.toOption]

theorem parseLines_line {st : StateD} {l : List UInt8} {r : LineRec} {n : Nat}
    (hr : lineRecord (l.takeWhile (· != 10)) = some r) (hne : l ≠ []) :
    parseLines st l n =
      (applyOk st r n).bind fun st =>
        match l.dropWhile (· != 10) with
        | [] => some st
        | _ :: rest => parseLines st rest (n + 1) := by
  rw [parseLines]
  have : l.isEmpty = false := by cases l <;> simp_all
  simp only [this, Bool.false_eq_true, ↓reduceIte, hr]
  cases applyOk st r n with
  | none => rfl
  | some st' =>
    simp only [Option.bind_some]
    split <;> simp_all

theorem parseLines_at (st : StateD) (b : ByteArray) (i : USize) (n : Nat) (h : i < b.usize) :
    parseLines st (tailAt b i) n =
      (lineRecord (lineRest b i)).bind fun r => (applyOk st r n).bind fun st =>
        if nextLine b i = 0 then some st else parseLines st (tailAt b (nextLine b i)) (n + 1) := by
  rw [parseLines]
  have hne : (tailAt b i).isEmpty = false := by rw [tailAt_of_lt h]; rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  show (match lineRecord (lineRest b i) with | none => none | some r => _) = _
  cases lineRecord (lineRest b i) with
  | none => rfl
  | some r =>
    simp only [Option.bind_some]
    cases applyOk st r n with
    | none => rfl
    | some st' =>
      simp only [Option.bind_some]
      by_cases hz : nextLine b i = 0
      · simp only [hz, ↓reduceIte]
        split
        · rfl
        · rename_i heq; rw [dropWhile_nextLine_zero hz] at heq; simp at heq
      · simp only [hz, ↓reduceIte]
        split
        · rename_i heq; rw [dropWhile_nextLine hz] at heq; simp at heq
        · rename_i heq; rw [dropWhile_nextLine hz] at heq
          simp only [List.cons.injEq] at heq; rw [heq.2]

theorem feedChunk_spec (st : StateD) (b : ByteArray) (i : USize) (lineNo : Nat) :
    (finishChunk b (feedChunk st b i lineNo)).toOption = parseLines st (tailAt b i) lineNo := by
  fun_induction feedChunk st b i lineNo with
  | case1 st i lineNo h e he hnl =>
    have hs := scanLineFwd_spec b i
    rw [he] at hs
    rw [parseLines_at st b i lineNo h, hs]; rfl
  | case2 st i lineNo h e he hnl =>
    have hs := scanLineFwd_spec b i
    rw [he] at hs
    rw [parseLines_at st b i lineNo h, hs]
    simp only [finishChunk, h, ↓reduceIte, applyFinalLine, he]; rfl
  | case3 st i lineNo h r j hj hj0 =>
    have hs := scanLineFwd_spec b i
    rw [hj] at hs
    obtain ⟨hr, hjn⟩ := hs
    have hz : nextLine b i = 0 := by rw [← hjn]; simpa using hj0
    rw [parseLines_at st b i lineNo h, hr]
    simp only [finishChunk, h, ↓reduceIte, applyFinalLine, hj, Option.bind_some, hz]
    unfold applyOk
    cases applyLine st r lineNo with
    | error => rfl
    | ok x => cases x <;> rfl
  | case4 st i lineNo h r j hj hj0 msg happ =>
    have hs := scanLineFwd_spec b i
    rw [hj] at hs
    rw [parseLines_at st b i lineNo h, hs.1]
    simp [applyOk, happ, finishChunk, Except.toOption]
  | case5 st i lineNo h r j hj hj0 v happ =>
    have hs := scanLineFwd_spec b i
    rw [hj] at hs
    rw [parseLines_at st b i lineNo h, hs.1]
    simp [applyOk, happ, finishChunk, Except.toOption]
  | case6 st i lineNo h r j hj hj0 st' happ hij ih =>
    have hs := scanLineFwd_spec b i
    rw [hj] at hs
    obtain ⟨hr, hjn⟩ := hs
    have hz : nextLine b i ≠ 0 := by rw [← hjn]; simpa using hj0
    rw [parseLines_at st b i lineNo h, hr, ih, hjn]
    simp [applyOk, happ, hz]
  | case7 st i lineNo h r j hj hj0 st' happ hij =>
    exfalso
    have hs := scanLineFwd_spec b i
    rw [hj] at hs
    have hz : nextLine b i ≠ 0 := by rw [← hs.2]; simpa using hj0
    exact hij (hs.2 ▸ lt_nextLine hz)
  | case8 st i lineNo h =>
    simp only [finishChunk, h, ↓reduceIte, tailAt_of_not_lt h]
    rw [parseLines]; rfl

/-- **The wholesale parse is the line fold**, whenever the input fits
in the address space — which, by the guard, every parse that returns a
result does. -/
theorem parseBytes_toOption (b : ByteArray) (hsz : b.size < USize.size) :
    (parseBytes b).toOption = (parseLines .init (bytes b) 0).map ParseResultD.ofState := by
  have key := feedChunk_spec .init b 0 0
  rw [tailAt_zero_of_size_lt hsz, ← bytes_eq_of_size_lt hsz] at key
  rw [← key]
  unfold parseBytes
  rw [ite_eq_right (Nat.not_le.mpr hsz)]
  simp only [bind, Except.bind, pure, Except.pure]
  cases feedChunk .init b 0 0 with
  | error e => rfl
  | ok p =>
    obtain ⟨st, lineNo, tail⟩ := p
    simp only [finishChunk]
    split
    · cases applyFinalLine st b tail lineNo <;> rfl
    · rfl

/-! ## Reading `parseLines` through the newlines -/

/-- A chain of successful line applications. -/
inductive Reach : StateD → StateD → Prop
  | refl (st : StateD) : Reach st st
  | step {st st₁ st₂ : StateD} {n : Nat} (r : LineRec) (h : applyLine st r n = .ok (.inl st₁))
      (h₂ : Reach st₁ st₂) : Reach st st₂

theorem Reach.trans {st₁ st₂ st₃ : StateD} (h₁ : Reach st₁ st₂) (h₂ : Reach st₂ st₃) :
    Reach st₁ st₃ := by
  induction h₁ with
  | refl => exact h₂
  | step r h _ ih => exact .step r h (ih h₂)

theorem Reach.single {st st₁ : StateD} {n : Nat} (r : LineRec)
    (h : applyLine st r n = .ok (.inl st₁)) : Reach st st₁ := .step r h (.refl _)

theorem applyOk_eq_some {st st' : StateD} {r : LineRec} {n : Nat} (h : applyOk st r n = some st') :
    applyLine st r n = .ok (.inl st') := by
  unfold applyOk at h
  split at h <;> simp_all

theorem ne_nl_of_not_mem {l : List UInt8} (hl : 10 ∉ l) : ∀ a ∈ l, (a != 10) = true := by
  intro a ha
  simp only [bne_iff_ne, ne_eq]
  rintro rfl; exact hl ha

theorem takeWhile_nl_append {l x : List UInt8} (hl : 10 ∉ l) :
    (l ++ 10 :: x).takeWhile (· != 10) = l := by
  rw [List.takeWhile_append_of_pos (ne_nl_of_not_mem hl)]
  simp

theorem dropWhile_nl_append {l x : List UInt8} (hl : 10 ∉ l) :
    (l ++ 10 :: x).dropWhile (· != 10) = 10 :: x := by
  rw [List.dropWhile_append_of_pos (ne_nl_of_not_mem hl)]
  simp

theorem dropWhile_nl_of_not_mem {l : List UInt8} (hl : 10 ∉ l) : l.dropWhile (· != 10) = [] := by
  have := dropWhile_nl_append (x := []) hl
  rw [List.dropWhile_append_of_pos (ne_nl_of_not_mem hl)] at this
  have h2 := List.dropWhile_append_of_pos (ne_nl_of_not_mem hl) (l₂ := [])
  rw [List.append_nil] at h2
  rw [h2]; rfl

/-- One line with a newline after it: the parse applies its record and
goes on with the rest. -/
theorem parseLines_nl {st : StateD} {l x : List UInt8} {r : LineRec} {n : Nat}
    (hl : 10 ∉ l) (hr : lineRecord l = some r) :
    parseLines st (l ++ 10 :: x) n = (applyOk st r n).bind fun st => parseLines st x (n + 1) := by
  rw [parseLines_line (by rw [takeWhile_nl_append hl]; exact hr) (by simp),
    dropWhile_nl_append hl]

/-- A newline-free line, then the rest: one successful step, or the
parse fails. -/
theorem parseLines_split_nonl {l : List UInt8} (hnl : 10 ∉ l) {st st' : StateD}
    {m : List UInt8} {n : Nat} (h : parseLines st (l ++ 10 :: m) n = some st') :
    ∃ st₁, Reach st st₁ ∧ parseLines st₁ m (n + 1) = some st' := by
  cases hr : lineRecord l with
  | none =>
    rw [parseLines] at h
    simp [takeWhile_nl_append hnl, hr] at h
  | some r =>
    rw [parseLines_nl hnl hr] at h
    cases ha : applyOk st r n with
    | none => rw [ha] at h; simp at h
    | some st₁ =>
      rw [ha] at h
      exact ⟨st₁, .single r (applyOk_eq_some ha), h⟩

/-- Splitting a list at its first newline. -/
theorem split_first_nl {l : List UInt8} (h : 10 ∈ l) :
    ∃ pre post, l = pre ++ 10 :: post ∧ 10 ∉ pre := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons c l ih =>
    by_cases hc : c = 10
    · exact ⟨[], l, by rw [hc]; rfl, List.not_mem_nil⟩
    · have hl : 10 ∈ l := by
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd h'.symm hc
        · exact h'
      obtain ⟨pre, post, rfl, hpre⟩ := ih hl
      refine ⟨c :: pre, post, rfl, ?_⟩
      intro hm
      rcases List.mem_cons.mp hm with h' | h'
      · exact hc h'.symm
      · exact hpre h'

/-- **A parse reaches every line start.**  A successful parse of
`l ++ 10 :: m` — for ANY `l` — first reaches the state at which `m`
starts, by successful steps, and then parses `m` from there. -/
theorem parseLines_split : ∀ (k : Nat) (l : List UInt8), l.length ≤ k →
    ∀ (st st' : StateD) (m : List UInt8) (n : Nat),
    parseLines st (l ++ 10 :: m) n = some st' →
    ∃ st₁ n₁, Reach st st₁ ∧ parseLines st₁ m n₁ = some st' := by
  intro k
  induction k with
  | zero =>
    intro l hl st st' m n h
    have : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
    subst this
    obtain ⟨st₁, hreach, hp⟩ := parseLines_split_nonl List.not_mem_nil h
    exact ⟨st₁, n + 1, hreach, hp⟩
  | succ k ih =>
    intro l hl st st' m n h
    by_cases hnl : 10 ∈ l
    · obtain ⟨pre, l₂, rfl, hpre⟩ := split_first_nl hnl
      rw [List.append_assoc, List.cons_append] at h
      obtain ⟨st₁, hreach, hp⟩ := parseLines_split_nonl hpre h
      have hlen : l₂.length ≤ k := by
        simp only [List.length_append, List.length_cons] at hl; omega
      obtain ⟨st₂, n₂, hreach₂, hp₂⟩ := ih l₂ hlen st₁ st' m (n + 1) hp
      exact ⟨st₂, n₂, hreach.trans hreach₂, hp₂⟩
    · obtain ⟨st₁, hreach, hp⟩ := parseLines_split_nonl hnl h
      exact ⟨st₁, n + 1, hreach, hp⟩

/-- **A successful parse is a chain of successful steps.** -/
theorem parseLines_reach : ∀ (k : Nat) (l : List UInt8), l.length ≤ k →
    ∀ (st st' : StateD) (n : Nat), parseLines st l n = some st' → Reach st st' := by
  intro k
  induction k with
  | zero =>
    intro l hl st st' n h
    have : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
    subst this
    rw [parseLines] at h
    simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h
    rw [← h]; exact .refl _
  | succ k ih =>
    intro l hl st st' n h
    by_cases hnl : 10 ∈ l
    · obtain ⟨pre, l₂, rfl, hpre⟩ := split_first_nl hnl
      obtain ⟨st₁, hreach, hp⟩ := parseLines_split_nonl hpre h
      have hlen : l₂.length ≤ k := by
        simp only [List.length_append, List.length_cons] at hl; omega
      exact hreach.trans (ih l₂ hlen st₁ st' (n + 1) hp)
    · rw [parseLines] at h
      split at h
      · simp only [Option.some.injEq] at h; rw [← h]; exact .refl _
      · have hdw : l.dropWhile (· != 10) = [] := dropWhile_nl_of_not_mem hnl
        split at h
        · simp at h
        · rename_i r _
          split at h
          · simp at h
          · rename_i st₁ ha
            split at h
            · simp only [Option.some.injEq] at h; rw [← h]
              exact .single r (applyOk_eq_some ha)
            · rename_i heq; rw [hdw] at heq; simp at heq

end ConLeche.Frontend
