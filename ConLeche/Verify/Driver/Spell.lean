module

public import ConLeche.Driver.Schedule.Worker
public import ConLeche.Frontend.Olean

/-!
# A module's spelling reads back

The scheduler starts the worker of module `m` at the command-line word `spell m`
(`ConLeche/Driver/Schedule/Worker.lean`).  `parseModName_spell`: at a module whose name is a
`safeModName`, as every module of a closure is, `parseModName (spell m) = some m`, so the
worker it starts is `m`'s, the `root'` with `parseModName root' = some m'` that the premise
`hwork` of `ConLeche.main_modular` and `ConLeche.main_modular_compare` asks for (tasks #642,
#649, issues #28, #31).
-/

public section

namespace ConLeche.Driver.Schedule

open ConLeche Frontend.Olean

/-- **A module whose spelling reads back**: string components only, none empty and none holding
a `»`. -/
def spellable : Name → Bool
  | .str .anonymous s => !s.isEmpty && !s.contains '»'
  | .str p s => spellable p && !s.isEmpty && !s.contains '»'
  | _ => false

theorem safeComp_spell {s : String} (h : safeComp s = true) :
    (!s.isEmpty && !s.contains '»') = true := by
  simp only [safeComp, safeName, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, -⟩, h3⟩, -⟩, -⟩, -⟩, -⟩ := h
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨?_, ?_⟩
  · rw [Bool.eq_false_iff]
    intro he
    rw [String.isEmpty_iff] at he
    subst he
    simp at h1
  · rw [Bool.eq_false_iff]
    intro hc
    rw [String.contains_char_eq] at hc
    have := List.all_eq_true.mp h3 _ (of_decide_eq_true hc)
    simp [nameChar] at this

theorem spellable_of_safe : ∀ {m : Name}, safeModName m = true → spellable m = true
  | .str .anonymous s, h => by
    simp only [safeModName, safeModPre, Bool.true_and] at h
    simpa [spellable] using safeComp_spell h
  | .str (.str p t) s, h => by
    simp only [safeModName, safeModPre, Bool.and_eq_true] at h
    have := spellable_of_safe (m := .str p t) (by simp [safeModName, h.1.1, h.1.2])
    have hs := safeComp_spell h.2
    simp only [spellable, this, hs, Bool.true_and]
  | .str (.num _ _) _, h => by simp [safeModName, safeModPre] at h

/-- An escaped component, read up to its `»`. -/
theorem scanName_esc (nums : Bool) (n : Name) (rest : List Char) (l : List Char) (cur : String)
    (hl : '»' ∉ l) (hne : cur ++ String.ofList l ≠ "") :
    scanName nums (l ++ '»' :: rest) n .esc cur =
      scanName nums rest (n.str (cur ++ String.ofList l)) .closed "" := by
  induction l generalizing cur with
  | nil =>
    simp only [String.ofList_nil, String.append_empty] at hne ⊢
    simp [scanName, hne]
  | cons c l ih =>
    simp only [List.mem_cons, not_or] at hl
    rw [List.cons_append, scanName]
    simp only [show (c == '»') = false from beq_false_of_ne (Ne.symm hl.1), Bool.false_eq_true,
      ↓reduceIte]
    have e : cur.push c ++ String.ofList l = cur ++ String.ofList (c :: l) := by
      simp [← String.toList_inj]
    rw [ih _ hl.2 (by rwa [e]), e]

/-- A component in `«»`, read from a component's start. -/
theorem scanName_comp (nums : Bool) (n : Name) (rest : List Char) (s : String)
    (hs : (!s.isEmpty && !s.contains '»') = true) :
    scanName nums ((spellComp s).toList ++ rest) n .start "" =
      scanName nums rest (n.str s) .closed "" := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
  have hl : '»' ∉ s.toList := by simpa [String.contains_char_eq] using hs.2
  have hne : "" ++ String.ofList s.toList ≠ "" := by
    simpa [String.isEmpty_eq_false_iff] using hs.1
  simp only [spellComp, String.toList_append]
  simp only [show "«".toList = ['«'] from rfl, show "»".toList = ['»'] from rfl,
    List.cons_append, List.append_assoc, List.nil_append]
  rw [scanName]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [scanName_esc nums n rest _ _ hl hne]
  simp

/-- A spelling, read from the start: the scan is after its module's last `»`. -/
theorem scanName_spell (nums : Bool) (rest : List Char) :
    ∀ m : Name, spellable m = true →
      scanName nums ((spell m).toList ++ rest) .anonymous .start "" =
        scanName nums rest m .closed ""
  | .str .anonymous s, h => by
    simp only [spell]; exact scanName_comp nums _ rest s (by simpa [spellable] using h)
  | .str (.str p t) s, h => by
    simp only [spellable, Bool.and_eq_true] at h
    simp only [spell, String.toList_append, List.append_assoc]
    rw [scanName_spell nums _ (.str p t) h.1.1]
    simp only [show ".".toList = ['.'] from rfl, List.singleton_append]
    rw [scanName]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact scanName_comp nums _ rest s (by rw [h.1.2, h.2]; rfl)
  | .str (.num _ _) _, h => by simp [spellable] at h
  | .anonymous, h | .num _ _, h => by simp [spellable] at h

/-- **A module name's spelling reads back as it.** -/
theorem parseModName_spell (m : Name) (h : safeModName m = true) :
    parseModName (spell m) = some m := by
  have := scanName_spell false [] m (spellable_of_safe h)
  simp only [List.append_nil] at this
  simp only [parseModName, scanModName, this, scanName, Option.filter, h, ↓reduceIte]

end ConLeche.Driver.Schedule
