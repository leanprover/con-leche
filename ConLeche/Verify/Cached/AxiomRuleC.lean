module

public import ConLeche.Cached.AxiomRule
public import ConLeche.Kernel.CheckDecls
import ConLeche.Verify.Closure
import ConLeche.Verify.AxiomRule
import ConLeche.Verify.Cached.NeedsC

public section

/-!
# The cached axioms' check is the specification's

`axiomRule_iff`: `axiomRule`, which reads each constant once, passes exactly where `axiomBehind`
(`ConLeche/Kernel/AxiomRule.lean`) finds no non-standard axiom.  An accepted walk leaves a set of
names closed under what their declarations mention, none a non-standard axiom's (`Walked`), so it
holds what is reachable; and where nothing reachable is one, the walk meets none, and does not run
out of the number of names it may read (`axiomWalk_complete`).
-/

namespace ConLeche.Cached

open ConLeche ConLeche.Verify

/-! ## The index -/

private theorem insertNames (i : Nat) (n : Name) : ∀ (ns : List Name) (idx : Std.HashMap Name Nat),
    (ns.foldl (·.insertIfNew · i) idx)[n]? = idx[n]?.or (if ns.contains n then some i else none)
  | [], idx => by simp
  | m :: ns, idx => by
    rw [List.foldl_cons, insertNames i n ns, Std.HashMap.getElem?_insertIfNew]
    by_cases hm : m = n
    · subst hm
      cases hi : idx[m]? with
      | some j =>
        have hmem : m ∈ idx := Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hi]; rfl)
        simp [hmem]
      | none =>
        have hmem : m ∉ idx := fun h => by
          have := Std.HashMap.mem_iff_isSome_getElem?.mp h
          rw [hi] at this; exact nomatch this
        simp [hmem]
    · have hc : (m :: ns).contains n = ns.contains n := by
        rw [List.contains_cons, beq_eq_false_iff_ne.mpr (fun h : n = m => hm h.symm), Bool.false_or]
      rw [hc, ite_eq_right (by simp [hm])]

/-- **The index leads to the first declaration of a name.** -/
theorem declIndex_spec (ds : Array Declaration) (n : Name) :
    ((declIndex ds)[n]?.bind (ds[·]?)) = declOf ds.toList n ∧
      ((declIndex ds)[n]? = none ↔ declOf ds.toList n = none) := by
  have key : ∀ k, k ≤ ds.size → ((List.range k).foldl (fun idx i =>
      match ds[i]? with
      | some d => d.names.foldl (·.insertIfNew · i) idx
      | none => idx) ({} : Std.HashMap Name Nat))[n]? =
        (ds.toList.take k).findIdx? (fun d => d.names.contains n) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < ds.size := hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Array.getElem?_eq_getElem hk']
      simp only
      rw [insertNames, ih (by omega), List.take_add_one, List.findIdx?_append]
      have hl : (ds.toList.take k).length = k := by simp; omega
      rw [hl]
      have hg : ds.toList[k]? = some ds[k] := by
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hk']
      rw [hg]
      cases hc : ds[k].names.contains n <;>
        cases (ds.toList.take k).findIdx? (fun d => d.names.contains n) <;>
          simp only [Option.toList_some, List.findIdx?_cons, List.findIdx?_nil, hc, Option.or_some,
            Option.none_or, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.map_none,
            Nat.zero_add]
  have h := key ds.size (Nat.le_refl _)
  rw [List.take_of_length_le (by simp)] at h
  have h : (declIndex ds)[n]? = ds.toList.findIdx? (fun d => d.names.contains n) := h
  rw [h]
  unfold declOf
  constructor
  · cases hi : ds.toList.findIdx? (fun d => d.names.contains n) with
    | none =>
      rw [Option.bind_none]
      exact (List.find?_eq_none.mpr (by simpa using List.findIdx?_eq_none_iff.mp hi)).symm
    | some i =>
      rw [Option.bind_some, List.find?_eq_bind_findIdx?_getElem?, hi, Option.bind_some,
        Array.getElem?_toList]
  · rw [List.findIdx?_eq_none_iff, List.find?_eq_none]
    simp

/-! ## The walk -/

/-- The records in memory, by position (`axiomRule`'s lookup). -/
abbrev inMemory (ds : Array Declaration) (u : Unit) (i : Nat) :
    Id (Unit × Except (CheckError × Nat) Declaration) :=
  (u, match ds[i]? with
    | some d => .ok d
    | none => .error (.internal "the axioms' check: no such record", i))

/-- `S'` holds all of `ns` that is declared, and beyond `S` it holds no axiom and is closed. -/
structure Walked (ds : List Declaration) (S S' : Std.HashSet Name) (ns : List Name) : Prop where
  grow : ∀ n, S.contains n = true → S'.contains n = true
  start : ∀ n ∈ ns, declOf ds n ≠ none → S'.contains n = true
  step : ∀ n, S'.contains n = true → S.contains n = true ∨ ∃ d, declOf ds n = some d ∧
    nonStdAxiom d = false ∧ ∀ m ∈ d.reads, declOf ds m ≠ none → S'.contains m = true

/-- The index's entry for a declared name, and the declaration behind it. -/
private theorem declIndex_cases (ds : Array Declaration) (n : Name) :
    ((declIndex ds)[n]? = none ∧ declOf ds.toList n = none) ∨
      ∃ i d, (declIndex ds)[n]? = some i ∧ ds[i]? = some d ∧ declOf ds.toList n = some d := by
  obtain ⟨h1, h2⟩ := declIndex_spec ds n
  cases hi : (declIndex ds)[n]? with
  | none => exact .inl ⟨rfl, h2.mp hi⟩
  | some i =>
    rw [hi, Option.bind_some] at h1
    cases hd : ds[i]? with
    | none =>
      rw [hd] at h1
      rw [h2.mpr h1.symm] at hi; exact nomatch hi
    | some d => exact .inr ⟨i, d, rfl, hd, by rw [← h1, hd]⟩

private theorem axiomWalk_sound {ds : Array Declaration} {op : Name}
    (fuel : Nat) (ns : List Name) {S S' : Std.HashSet Name}
    (h : axiomWalk (declIndex ds) (inMemory ds) op fuel ns () S = pure ((), .ok S')) :
    Walked ds.toList S S' ns := by
  have skip : ∀ {ns : List Name} {n : Name} {S S' : Std.HashSet Name},
      Walked ds.toList S S' ns → (S.contains n = true ∨ declOf ds.toList n = none) →
      Walked ds.toList S S' (n :: ns) := fun h hn => ⟨h.grow, fun m hm hi => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hn.elim (h.grow _) fun hn => absurd hn hi
    · exact h.start m hm hi, h.step⟩
  have done : ∀ {S S' : Std.HashSet Name},
      (pure ((), .ok S) : Id (Unit × Except (CheckError × Nat) _)) = pure ((), .ok S') →
      Walked ds.toList S S' [] := fun {S S'} h => by
    have h : S = S' := Except.ok.inj (Prod.mk.inj h).2
    subst h
    exact ⟨fun _ h => h, (fun _ h => nomatch h), fun _ h => .inl h⟩
  induction fuel generalizing ns S S' with
  | zero =>
    induction ns generalizing S S' with
    | nil => rw [axiomWalk] at h; exact done h
    | cons n ns ih =>
      rw [axiomWalk] at h
      cases hS : S.contains n with
      | true => rw [hS] at h; exact skip (ih h) (.inl hS)
      | false =>
        rw [hS] at h
        rcases declIndex_cases ds n with ⟨hi, hn⟩ | ⟨i, d, hi, -, -⟩
        · rw [hi] at h; exact skip (ih h) (.inr hn)
        · rw [hi] at h; exact nomatch (Prod.mk.inj h).2
  | succ fuel ihf =>
    induction ns generalizing S S' with
    | nil => rw [axiomWalk] at h; exact done h
    | cons n ns ih =>
      rw [axiomWalk] at h
      cases hS : S.contains n with
      | true => rw [hS] at h; exact skip (ih h) (.inl hS)
      | false =>
        rw [hS] at h
        rcases declIndex_cases ds n with ⟨hi, hn⟩ | ⟨i, d, hi, hd, hn⟩
        · rw [hi] at h; exact skip (ih h) (.inr hn)
        · rw [hi] at h
          simp only [inMemory, hd] at h
          have h : (if nonStdAxiom d = true then
              (pure ((), .error (axiomRuleError op n, i)) :
                Id (Unit × Except (CheckError × Nat) (Std.HashSet Name)))
            else axiomWalk (declIndex ds) (inMemory ds) op fuel (declReads d ++ ns) () (S.insert n)) =
              pure ((), .ok S') := h
          cases ha : nonStdAxiom d with
          | true => rw [ha] at h; exact nomatch (Prod.mk.inj h).2
          | false =>
            rw [ha] at h
            have w := ihf (declReads d ++ ns) (S := S.insert n) (S' := S') h
            have hn' : S'.contains n = true := w.grow n (by simp)
            refine ⟨fun m hm => w.grow m (by simp [hm]), fun m hm hi => ?_, fun m hm => ?_⟩
            · rcases List.mem_cons.mp hm with rfl | hm
              · exact hn'
              · exact w.start m (List.mem_append_right _ hm) hi
            · rcases w.step m hm with h | h
              · rw [Std.HashSet.contains_insert] at h
                rcases Bool.or_eq_true_iff.mp h with h | h
                · obtain rfl : n = m := by simpa using h
                  exact .inr ⟨d, hn, ha, fun k hk =>
                    w.start k (List.mem_append_left _ (mem_declReads.mpr hk))⟩
                · exact .inl h
              · exact .inr h

/-- **The walk passes where nothing it can reach is an axiom** (`T`), if it may still read as many
names as there are declared ones not yet read. -/
private theorem axiomWalk_complete {ds : Array Declaration} {op : Name} {T : Name → Prop}
    (hT : ∀ n, T n → ∀ d, declOf ds.toList n = some d → nonStdAxiom d = false ∧ ∀ m ∈ d.reads, T m)
    (fuel : Nat) (ns : List Name) {S : Std.HashSet Name} (hns : ∀ n ∈ ns, T n)
    (hc : (declIndex ds).keys.countP (fun n => !S.contains n) ≤ fuel) :
    ∃ S', axiomWalk (declIndex ds) (inMemory ds) op fuel ns () S = pure ((), .ok S') := by
  induction fuel generalizing ns S with
  | zero =>
    induction ns with
    | nil => exact ⟨S, by rw [axiomWalk]⟩
    | cons n ns ih =>
      obtain ⟨S', h'⟩ := ih fun m hm => hns m (List.mem_cons_of_mem _ hm)
      refine ⟨S', ?_⟩
      rw [axiomWalk]
      cases hS : S.contains n with
      | true => exact h'
      | false =>
        rcases declIndex_cases ds n with ⟨hi, -⟩ | ⟨i, d, hi, -, -⟩
        · rw [hi]; exact h'
        · have hk : n ∈ (declIndex ds).keys := Std.HashMap.mem_keys.mpr
            (Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hi]; rfl))
          have := List.countP_eq_zero.mp (Nat.le_zero.mp hc) n hk
          simp [hS] at this
  | succ fuel ihf =>
    induction ns with
    | nil => exact ⟨S, by rw [axiomWalk]⟩
    | cons n ns ih =>
      rw [axiomWalk]
      cases hS : S.contains n with
      | true => exact ih fun m hm => hns m (List.mem_cons_of_mem _ hm)
      | false =>
        rcases declIndex_cases ds n with ⟨hi, -⟩ | ⟨i, d, hi, hd, hn⟩
        · rw [hi]; exact ih fun m hm => hns m (List.mem_cons_of_mem _ hm)
        · rw [hi]
          simp only [inMemory, hd]
          show ∃ S', (if nonStdAxiom d = true then
              (pure ((), .error (axiomRuleError op n, i)) :
                Id (Unit × Except (CheckError × Nat) (Std.HashSet Name)))
            else axiomWalk (declIndex ds) (inMemory ds) op fuel (declReads d ++ ns) () (S.insert n)) = _
          obtain ⟨ha, hr⟩ := hT n (hns n List.mem_cons_self) d hn
          rw [ha]
          refine ihf _ (fun m hm => ?_) ?_
          · rcases List.mem_append.mp hm with hm | hm
            · exact hr m (mem_declReads.mp hm)
            · exact hns m (List.mem_cons_of_mem _ hm)
          · have hk : n ∈ (declIndex ds).keys := Std.HashMap.mem_keys.mpr
              (Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hi]; rfl))
            have := countP_lt (p := fun n => !S.contains n) (q := fun m => !(S.insert n).contains m)
              (x := n) (fun a ha => by
                simp only [Bool.not_eq_true', Std.HashSet.contains_insert, Bool.or_eq_false_iff] at ha ⊢
                exact ha.2) (by simp [hS]) (by simp) hk
            omega

private theorem axiomRuleGo_sound {ds : Array Declaration} {pins : List NatOpPinSet} :
    ∀ {ops : List Name} {S : Std.HashSet Name},
    axiomRuleGo (declIndex ds) pins (inMemory ds) ops () S = pure ((), .ok ()) →
    ∃ S', Walked ds.toList S S' (ops.flatMap (certReads pins))
  | [], S, _ => ⟨S, fun _ h => h, (fun _ h => nomatch h), fun _ h => .inl h⟩
  | op :: ops, S, h => by
    unfold axiomRuleGo at h
    cases hw : axiomWalk (μ := Id) (declIndex ds) (inMemory ds) op (declIndex ds).size
        (certReadsC pins op) () S with
    | mk u r =>
      cases r with
      | error e => simp only [bind, hw] at h; exact nomatch (Prod.mk.inj h).2
      | ok S₁ =>
        simp only [bind, hw] at h
        have w := axiomWalk_sound _ _ (S' := S₁) hw
        obtain ⟨S', w'⟩ := axiomRuleGo_sound (S := S₁) (ops := ops) h
        refine ⟨S', fun n hn => w'.grow n (w.grow n hn), fun n hn hi => ?_, fun n hn => ?_⟩
        · rw [List.flatMap_cons] at hn
          rcases List.mem_append.mp hn with hn | hn
          · exact w'.grow n (w.start n (mem_certReadsC.mpr hn) hi)
          · exact w'.start n hn hi
        · rcases w'.step n hn with h | h
          · rcases w.step n h with h | ⟨d, h2, h3, h4⟩
            · exact .inl h
            · exact .inr ⟨d, h2, h3, fun m hm hi => w'.grow m (h4 m hm hi)⟩
          · exact .inr h

private theorem axiomRuleGo_complete {ds : Array Declaration} {pins : List NatOpPinSet}
    {T : Name → Prop}
    (hT : ∀ n, T n → ∀ d, declOf ds.toList n = some d → nonStdAxiom d = false ∧ ∀ m ∈ d.reads, T m) :
    ∀ {ops : List Name} {S : Std.HashSet Name}, (∀ op ∈ ops, ∀ n ∈ certReads pins op, T n) →
    axiomRuleGo (declIndex ds) pins (inMemory ds) ops () S = pure ((), .ok ())
  | [], _, _ => rfl
  | op :: ops, S, h => by
    obtain ⟨S', hS'⟩ := axiomWalk_complete (op := op) hT (declIndex ds).size (certReadsC pins op) (S := S)
      (fun n hn => h op List.mem_cons_self n (mem_certReadsC.mp hn))
      (Nat.le_trans List.countP_le_length (Nat.le_of_eq Std.HashMap.length_keys))
    unfold axiomRuleGo
    rw [hS']
    exact axiomRuleGo_complete hT fun op' h' => h op' (List.mem_cons_of_mem _ h')

/-! ## The equivalence -/

/-- **The cached axioms' check passes exactly where the specification's does.** -/
theorem axiomRule_iff {cfg : Config} {pins : List NatOpPinSet} {ds : Array Declaration} :
    axiomRule cfg pins ds = .ok () ↔
      (cfg.allowAxioms = true → axiomBehind pins ds.toList = none) := by
  unfold axiomRule
  cases cfg.allowAxioms with
  | false => simp
  | true =>
    simp only [↓reduceIte, forall_const]
    rw [axiomBehind_eq_none]
    constructor
    · intro h
      obtain ⟨S, w⟩ := axiomRuleGo_sound (ds := ds) (pins := pins) (ops := builtinNames) (S := {})
        (Prod.ext rfl h)
      have hin : ∀ n, Reachable (declReadsOf ds.toList) (certNames pins) n →
          declOf ds.toList n ≠ none → S.contains n = true := by
        intro n hn
        refine hn.closed (T := fun n => declOf ds.toList n ≠ none → S.contains n = true)
          (fun n hn => w.start n hn) fun n hn m hm hd => ?_
        have hne : declOf ds.toList n ≠ none := fun h => by simp [declReadsOf, h] at hm
        rcases w.step n (hn hne) with h | ⟨d, h1, -, h3⟩
        · simp at h
        · simp only [declReadsOf, h1] at hm
          exact h3 m hm hd
      intro n hn d hd
      rcases w.step n (hin n hn (by rw [hd]; exact fun h => nomatch h)) with h | ⟨d', h1, h2, -⟩
      · simp at h
      · rw [hd] at h1; cases h1; exact h2
    · intro h
      have := axiomRuleGo_complete (ds := ds) (pins := pins) (S := {}) (ops := builtinNames)
        (T := Reachable (declReadsOf ds.toList) (certNames pins))
        (fun n hn d hd => ⟨h n hn d hd, fun m hm => .step hn (by simpa [declReadsOf, hd] using hm)⟩)
        (fun op hop n hn => .start (List.mem_flatMap.mpr ⟨op, hop, hn⟩))
      exact congrArg Prod.snd this

end ConLeche.Cached
