module

public import ConLeche.Verify.Frontend.Lines

public section

/-!
# The chunk boundary is invisible (task #290)

The binary reads its input in chunks (`parseFileS`, 4 MiB at a
time; the rounds parse cuts each read at its last newline) and feeds each through
`chunkStep` — every complete line of the buffer, the incomplete tail
carried into the next chunk.  `parseChunks`
is that loop over a list of chunks, purely, and this module proves
that it computes the wholesale parse of the concatenation:

* `feedChunk_prefix`: feeding a buffer whose input is followed by more
  bytes parses the buffer's complete lines exactly as the wholesale
  parse of the longer input does, and stops where the wholesale parse
  continues.  This is where the line locality of
  `ConLeche/Verify/Frontend/Local.lean` is used in full: a line is read
  the same whatever follows its newline, so a chunk boundary after the
  newline changes nothing.
* `feedChunk_tail_nonl`: the carried tail holds no newline — the
  invariant that makes the last chunk's `chunkFinish` the wholesale
  parse's final line.
* `parseChunks_eq_parseBytes`: the two parses agree, for every
  chunking — empty chunks included — of a byte string that fits in the
  address space; and, by the streaming guard's running byte count, a
  result of `parseChunks` is about such a string
  (`parseChunks_ok_size`), so `parseChunks_ok_parseBytes` carries no
  hypothesis at all.
-/

namespace ConLeche.Frontend

theorem newlineFrom_iff (b : ByteArray) (i : USize) : newlineFrom b i = true ↔ 10 ∈ tailAt b i := by
  fun_induction newlineFrom b i with
  | case1 i h ih =>
    rw [tailAt_of_lt h, List.mem_cons, ← ih]
    simp only [Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (h | h)
      · exact .inl h.symm
      · exact .inr h
    · rintro (h | h)
      · exact .inl h.symm
      · exact .inr h
  | case2 i h => rw [tailAt_of_not_lt h]; simp

/-- The bytes of a buffer whose input is followed by more: feeding the
buffer parses its complete lines as the wholesale parse does, and stops
where the wholesale parse continues. -/
theorem feedChunk_prefix (st : StateD) (b : ByteArray) (i : USize) (lineNo : Nat)
    (m : List UInt8) :
    parseLines st (tailAt b i ++ m) lineNo =
      match feedChunk st b i lineNo with
      | .error _ => none
      | .ok (st', lineNo', tail) => parseLines st' (tailAt b tail ++ m) lineNo' := by
  sorry

/-- The carried tail holds no newline. -/
theorem feedChunk_tail_nonl {st st' : StateD} {b : ByteArray} {i tail : USize} {lineNo lineNo' : Nat}
    (h : feedChunk st b i lineNo = .ok (st', lineNo', tail)) : 10 ∉ tailAt b tail := by
  sorry

/-! ## Bytes of buffers -/

theorem bytes_empty : bytes ByteArray.empty = [] := rfl

theorem bytes_of_isEmpty {b : ByteArray} (h : b.isEmpty = true) : bytes b = [] := by
  have : b.size = 0 := by simp only [ByteArray.isEmpty, beq_iff_eq] at h; exact h
  simp only [bytes, List.take_eq_nil_iff, Array.toList_eq_nil_iff]
  right
  exact Array.size_eq_zero_iff.mp this

theorem eq_empty_of_isEmpty {b : ByteArray} (h : b.isEmpty = true) : b = ByteArray.empty := by
  have : b.size = 0 := by simp only [ByteArray.isEmpty, beq_iff_eq] at h; exact h
  apply ByteArray.ext
  exact Array.size_eq_zero_iff.mp this

theorem bytes_append {a b : ByteArray} (h : (a ++ b).size < USize.size) :
    bytes (a ++ b) = bytes a ++ bytes b := by
  rw [ByteArray.size_append] at h
  rw [bytes_eq_of_size_lt (by rw [ByteArray.size_append]; exact h),
    bytes_eq_of_size_lt (by omega), bytes_eq_of_size_lt (by omega), ByteArray.data_append,
    Array.toList_append]

theorem tailAt_zero (b : ByteArray) : tailAt b 0 = bytes b := by
  simp [tailAt]

/-- The carried tail's bytes are the tail of the buffer. -/
theorem bytes_extract_tail {b : ByteArray} (t : USize) (h : b.size < USize.size) :
    bytes (b.extract t.toNat b.size) = tailAt b t := by
  have hsz : (b.extract t.toNat b.size).size ≤ b.size := by
    rw [ByteArray.size_extract]; omega
  rw [bytes_eq_of_size_lt (by omega), tailAt, bytes_eq_of_size_lt h, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop, List.take_of_length_le]
  simp only [List.length_drop, Array.length_toList]
  have : b.size = b.data.size := rfl
  omega

/-! ## The loop -/

/-- The chunked loop, from any carry without a newline, is the line fold
of the carry followed by the chunks — for a running byte count the
carry fits in and that the chunks keep below the machine word.  No
chunk need be non-empty (task #294): an empty chunk's step feeds the
carry alone, which holds no newline, and hands it back. -/
theorem parseChunks_go :
    ∀ (cs : List ByteArray) (st : StateD) (carry : ByteArray) (lineNo total : Nat),
    10 ∉ bytes carry → carry.size ≤ total →
    total + (concatBytes cs).size < USize.size →
    (parseChunks.go st carry lineNo total cs).toOption =
      (parseLines st (bytes carry ++ bytes (concatBytes cs)) lineNo).map ParseResultD.ofState := by
  sorry

/-- **The chunk boundary is invisible.**  The streaming parse of any
chunking of a byte string that fits in the address space is the line
fold of the whole. -/
theorem parseChunks_toOption
    (cs : List ByteArray) (hsz : (concatBytes cs).size < USize.size) :
    (parseChunks cs).toOption =
      (parseLines .init (bytes (concatBytes cs)) 0).map ParseResultD.ofState := by
  unfold parseChunks
  rw [parseChunks_go cs _ ByteArray.empty 0 0
    (by rw [bytes_empty]; exact List.not_mem_nil) (by simp) (by simpa using hsz), bytes_empty,
    List.nil_append]

/-- The streaming parse of a list of chunks succeeds exactly as the
wholesale parse of their concatenation does, whenever that fits in the
address space. -/
theorem parseChunks_toOption_parseBytes
    (cs : List ByteArray) (hsz : (concatBytes cs).size < USize.size) :
    (parseChunks cs).toOption = (parseBytes (concatBytes cs)).toOption := by
  rw [parseChunks_toOption cs hsz, parseBytes_toOption (concatBytes cs) hsz]

/-! ## The streaming guard -/

/-- One step's count: a result means the guard passed, and the count
grew by the chunk. -/
theorem chunkStep_ok_total {st st' : StateD} {carry carry' : ByteArray} {lineNo lineNo' : Nat}
    {total total' : Nat} {c : ByteArray}
    (h : chunkStep st carry lineNo total c = .ok (st', carry', lineNo', total')) :
    total + c.size < USize.size ∧ total' = total + c.size := by
  unfold chunkStep at h
  split at h
  · cases h
  · rename_i hguard
    -- the buffer, with or without a carry; then the feed
    split at h
    all_goals
      dsimp only at h
      split at h
      · cases h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, -, rfl⟩ := h
        exact ⟨Nat.lt_of_not_le hguard, rfl⟩

/-- The loop's running count: a result means every chunk kept the
count below the machine word. -/
theorem parseChunks_go_ok_size :
    ∀ (cs : List ByteArray) (st : StateD) (carry : ByteArray) (lineNo total : Nat)
      {r : ParseResultD}, total < USize.size →
    parseChunks.go st carry lineNo total cs = .ok r →
    total + (concatBytes cs).size < USize.size := by
  intro cs
  induction cs with
  | nil =>
    intro st carry lineNo total r ht _
    simp only [concatBytes, ByteArray.size_empty]; omega
  | cons c cs ih =>
    intro st carry lineNo total r ht h
    simp only [parseChunks.go] at h
    split at h
    · cases h
    · rename_i st' carry' lineNo' total' hstep
      obtain ⟨hlt, rfl⟩ := chunkStep_ok_total hstep
      have := ih _ _ _ _ hlt h
      simp only [concatBytes, ByteArray.size_append]; omega

/-- **The streaming guard**: a result of the streaming parse is a
result about chunks that fit in the address space. -/
theorem parseChunks_ok_size {cs : List ByteArray} {r : ParseResultD}
    (h : parseChunks cs = .ok r) : (concatBytes cs).size < USize.size := by
  unfold parseChunks at h
  simpa using parseChunks_go_ok_size cs _ ByteArray.empty 0 0 USize.size_pos h

/-- **The chunk boundary is invisible, without a size hypothesis**: a
result of the streaming parse of a list of chunks is the result of
`parseBytes` on their concatenation. -/
theorem parseChunks_ok_parseBytes {cs : List ByteArray}
    {r : ParseResultD} (h : parseChunks cs = .ok r) :
    parseBytes (concatBytes cs) = .ok r := by
  have := parseChunks_toOption_parseBytes cs (parseChunks_ok_size h)
  rw [h] at this
  cases hp : parseBytes (concatBytes cs) with
  | error e => rw [hp] at this; simp [Except.toOption] at this
  | ok r' => rw [hp] at this; simp [Except.toOption] at this; rw [this]

end ConLeche.Frontend
