module

public import ConLeche.IsModelWithAxioms
import ConLeche.Cached.AxiomRule
public import ConLeche.Verify.Driver.Reach
import ConLeche.Verify.Driver.RouteWorker

public section

/-!
# What the axioms' check shows

`axiomRule_sound`: where `Cached.axiomRule` passes, no declaration of a name a certified constant's
check reads (`Cached.certNames`) depends on a non-standard axiom, as `AxiomOf` says it.
-/

namespace ConLeche.Verify

open ConLeche ConLeche.Cached

/-! ## The memoized walks list what a record mentions -/

/-- The walk's state so far covers `L`, and stays usable. -/
structure Covers (x : NeedsSt) (L : List Name) : Prop where
  inv : Driver.NeedsInv x
  mem : ∀ n ∈ L, n ∈ x.2

theorem Covers.empty : Covers ({}, #[]) [] := ⟨fun e he => by simp at he, fun _ h => nomatch h⟩

theorem Covers.expr {x : NeedsSt} {L : List Name} (h : Covers x L) (e : Expr) :
    Covers (x.expr e) (L ++ e.readNames) := by
  have hs := Driver.needsGo_spec e x.1 x.2 h.inv
  refine ⟨hs.1, fun n hn => ?_⟩
  rcases List.mem_append.mp hn with hn | hn
  · exact hs.2.1 n (h.mem n hn)
  · exact hs.2.2 n (by rw [Driver.needs_eq_readNames]; exact hn)

theorem Covers.names {x : NeedsSt} {L : List Name} (h : Covers x L) (ns : List Name) :
    Covers (x.names ns) (L ++ ns) := by
  refine ⟨fun e he => (h.inv e he).mono fun _ h => ?_, fun n hn => ?_⟩
  · exact Driver.mem_appendList.2 (.inl h)
  · exact Driver.mem_appendList.2 ((List.mem_append.mp hn).imp (h.mem n) id)

theorem Covers.mono {x : NeedsSt} {L L' : List Name} (h : Covers x L) (hs : ∀ n ∈ L', n ∈ L) :
    Covers x L' := ⟨h.inv, fun n hn => h.mem n (hs n hn)⟩

theorem Covers.foldl {α : Type} {f : NeedsSt → α → NeedsSt} {g : α → List Name}
    (hf : ∀ x L a, Covers x L → Covers (f x a) (L ++ g a)) : ∀ (l : List α) {x : NeedsSt}
    {L : List Name}, Covers x L → Covers (l.foldl f x) (L ++ l.flatMap g)
  | [], _, _, h => by simpa using h
  | a :: l, x, L, h => by
    have := Covers.foldl hf l (hf x L a h)
    simpa [List.append_assoc] using this

theorem Covers.record {x : NeedsSt} {L : List Name} (h : Covers x L) (ci : ConstantInfo) :
    Covers (x.record ci) (L ++ ci.mentions) := by
  have h1 := h.expr ci.toConstantVal.type
  cases ci with
  | recInfo cv mI rP isK rules =>
    have := Covers.foldl (f := fun x (r : RecRule) => (NeedsSt.expr x r.rhs).names [r.ctor])
      (g := fun r => r.ctor :: r.rhs.readNames)
      (fun x L r h => ((h.expr r.rhs).names [r.ctor]).mono fun n hn => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢
        rcases hn with h | h | h
        · exact .inl (.inl h)
        · exact .inr h
        · exact .inl (.inr h)) rules h1
    simpa [NeedsSt.record, ConstantInfo.mentions, List.append_assoc] using this
  | _ => simpa [NeedsSt.record, ConstantInfo.mentions] using h1

/-- **The walk of a record lists what it mentions.** -/
theorem mentions_declReads {d : Declaration} : ∀ n ∈ d.mentions, n ∈ declReads d := by
  intro n hn
  have key : ∀ {x : NeedsSt} {L : List Name}, Covers x L → n ∈ L → n ∈ x.2.toList :=
    fun h hm => Array.mem_toList_iff.mpr (h.mem n hm)
  cases d with
  | axiomDecl cv | quotDecl _ cv => exact key (Covers.empty.expr cv.type) (by simpa [Declaration.mentions] using hn)
  | defnDecl cv v _ | thmDecl cv v | opaqueDecl cv v =>
    exact key ((Covers.empty.expr cv.type).expr v) (by simpa [Declaration.mentions] using hn)
  | indDecl block _ =>
    exact key (Covers.foldl (fun _ _ c h => h.record c) block Covers.empty) (by simpa [Declaration.mentions] using hn)

/-! ## The index -/

theorem declIndex_names : ∀ (ns : List Name) (i : Nat) (idx : Std.HashMap Name Nat) (n : Name),
    (ns.foldl (·.insertIfNew · i) idx)[n]? = idx[n]? ∨
      n ∈ ns ∧ (ns.foldl (·.insertIfNew · i) idx)[n]? = some i ∧ idx[n]? = none
  | [], _, _, _ => .inl rfl
  | m :: ns, i, idx, n => by
    rcases declIndex_names ns i (idx.insertIfNew m i) n with h | ⟨hm, h, h'⟩
    · rw [List.foldl_cons, h, Std.HashMap.getElem?_insertIfNew]
      split
      · rename_i hc
        have hn : idx[m]? = none := by
          rw [Std.HashMap.getElem?_eq_none]
          simpa using hc.2
        have he : m = n := by simpa using hc.1
        subst he
        exact .inr ⟨List.mem_cons_self, rfl, hn⟩
      · exact .inl rfl
    · rw [Std.HashMap.getElem?_insertIfNew] at h'
      split at h'
      · exact nomatch h'
      · exact .inr ⟨List.mem_cons_of_mem _ hm, h, h'⟩

theorem declIndex_names_mem : ∀ (ns : List Name) (i : Nat) (idx : Std.HashMap Name Nat) (n : Name),
    n ∈ ns → (ns.foldl (·.insertIfNew · i) idx)[n]?.isSome = true
  | m :: ns, i, idx, n, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rcases declIndex_names ns i (idx.insertIfNew n i) n with h | ⟨-, h, -⟩
      · rw [List.foldl_cons, h, Std.HashMap.getElem?_insertIfNew]
        split
        · rfl
        · rename_i hc
          cases hx : idx[n]? with
          | some _ => rfl
          | none => exact (hc ⟨by simp, by
            rw [Std.HashMap.mem_iff_isSome_getElem?, hx]; exact Bool.false_ne_true⟩).elim
      · rw [List.foldl_cons, h]; rfl
    · exact declIndex_names_mem ns i _ n h

/-- **An entry of the index declares its name.** -/
theorem declIndex_sound {ds : Array Declaration} {n : Name} {i : Nat}
    (h : (declIndex ds)[n]? = some i) : ∃ d, ds[i]? = some d ∧ n ∈ d.names := by
  unfold declIndex at h
  have key : ∀ (l : List Nat) (idx : Std.HashMap Name Nat),
      (∀ i, idx[n]? = some i → ∃ d, ds[i]? = some d ∧ n ∈ d.names) →
      ∀ i, (l.foldl (fun idx i => match ds[i]? with
        | some d => d.names.foldl (·.insertIfNew · i) idx
        | none => idx) idx)[n]? = some i → ∃ d, ds[i]? = some d ∧ n ∈ d.names := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons k l ih =>
      intro idx hi
      refine ih _ fun i h => ?_
      dsimp only at h
      cases hk : ds[k]? with
      | none => rw [hk] at h; exact hi i h
      | some d =>
        rw [hk] at h
        rcases declIndex_names d.names k idx n with h' | ⟨hm, h', -⟩
        · exact hi i (h' ▸ h)
        · rw [h'] at h
          cases h
          exact ⟨d, hk, hm⟩
  exact key _ {} (fun i h => by simp at h) i h

/-- **Every declared name has an entry.** -/
theorem declIndex_complete {ds : Array Declaration} {n : Name} {d : Declaration}
    (hd : d ∈ ds.toList) (hn : n ∈ d.names) : (declIndex ds)[n]?.isSome = true := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
  have hk : k < ds.size := hk
  unfold declIndex
  have key : ∀ (l : List Nat) (idx : Std.HashMap Name Nat),
      (k ∈ l ∨ idx[n]?.isSome = true) → (l.foldl (fun idx i => match ds[i]? with
        | some d => d.names.foldl (fun (x : Std.HashMap Name Nat) m => x.insertIfNew m i) idx
        | none => idx) idx)[n]?.isSome = true := by
    intro l
    induction l with
    | nil => exact fun _ h => h.resolve_left fun h => nomatch h
    | cons j l ih =>
      intro idx h
      refine ih _ ?_
      have keep : idx[n]?.isSome = true → (match ds[j]? with
          | some d => d.names.foldl (fun (x : Std.HashMap Name Nat) m => x.insertIfNew m j) idx
          | none => idx)[n]?.isSome = true := by
        intro hi
        cases ds[j]? with
        | none => exact hi
        | some d =>
          rcases declIndex_names d.names j idx n with h' | ⟨-, h', -⟩
          · dsimp only; rw [h']; exact hi
          · dsimp only; rw [h']; rfl
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · refine .inr ?_
          dsimp only
          rw [Array.getElem?_eq_getElem hk]
          exact declIndex_names_mem _ _ _ _ hn
        · exact .inl h
      · exact .inr (keep h)
  exact key _ _ (.inl (List.mem_range.mpr hk))

/-! ## The walk -/

/-- The records in memory, by position (`axiomRule`'s lookup). -/
abbrev inMemory (ds : Array Declaration) (u : Unit) (i : Nat) :
    Id (Unit × Except (CheckError × Nat) Declaration) :=
  (u, match ds[i]? with
    | some d => .ok d
    | none => .error (.internal "the axioms' check: no such record", i))

/-- `S'` holds all of `ns` that is declared, and beyond `S` it holds no axiom and is closed. -/
structure Walked (ds : Array Declaration) (idx : Std.HashMap Name Nat) (S S' : Std.HashSet Name)
    (ns : List Name) : Prop where
  grow : ∀ n, S.contains n = true → S'.contains n = true
  start : ∀ n ∈ ns, idx[n]?.isSome = true → S'.contains n = true
  step : ∀ n, S'.contains n = true → S.contains n = true ∨ ∃ i d, idx[n]? = some i ∧
    ds[i]? = some d ∧ nonStdAxiom d = false ∧
      ∀ m ∈ declReads d, idx[m]?.isSome = true → S'.contains m = true

theorem axiomWalk_sound {ds : Array Declaration} {idx : Std.HashMap Name Nat} {op : Name}
    (fuel : Nat) : ∀ (ns : List Name) {S S' : Std.HashSet Name},
      axiomWalk idx (inMemory ds) op fuel ns () S = pure ((), .ok S') → Walked ds idx S S' ns := by
  have skip : ∀ {ns : List Name} {n : Name} {S S' : Std.HashSet Name},
      Walked ds idx S S' ns → (S.contains n = true ∨ idx[n]? = none) →
      Walked ds idx S S' (n :: ns) := fun h hn => ⟨h.grow, fun m hm hi => by
    rcases List.mem_cons.mp hm with rfl | hm
    · rcases hn with hn | hn
      · exact h.grow _ hn
      · rw [hn] at hi; exact nomatch hi
    · exact h.start m hm hi, h.step⟩
  have done : ∀ {S S' : Std.HashSet Name},
      (pure ((), .ok S) : Id (Unit × Except (CheckError × Nat) _)) = pure ((), .ok S') →
      Walked ds idx S S' [] := fun {S S'} h => by
    have h : S = S' := Except.ok.inj (Prod.mk.inj h).2
    subst h
    exact ⟨fun _ h => h, (fun _ h => nomatch h), fun _ h => .inl h⟩
  induction fuel with
  | zero =>
    intro ns
    induction ns with
    | nil => intro S S' h; rw [axiomWalk] at h; exact done h
    | cons n ns ih =>
      intro S S' h
      rw [axiomWalk] at h
      cases hS : S.contains n with
      | true => rw [hS] at h; exact skip (ih h) (.inl hS)
      | false =>
        rw [hS] at h
        cases hi : idx[n]? with
        | none => rw [hi] at h; exact skip (ih h) (.inr hi)
        | some i => rw [hi] at h; exact nomatch (Prod.mk.inj h).2
  | succ fuel ihf =>
    intro ns
    induction ns with
    | nil => intro S S' h; rw [axiomWalk] at h; exact done h
    | cons n ns ih =>
      intro S S' h
      rw [axiomWalk] at h
      cases hS : S.contains n with
      | true => rw [hS] at h; exact skip (ih h) (.inl hS)
      | false =>
        rw [hS] at h
        cases hi : idx[n]? with
        | none => rw [hi] at h; exact skip (ih h) (.inr hi)
        | some i =>
          rw [hi] at h
          cases hd : ds[i]? with
          | none => simp only [inMemory, hd] at h; exact nomatch (Prod.mk.inj h).2
          | some d =>
            simp only [inMemory, hd] at h
            have h : (if nonStdAxiom d = true then
                (pure ((), .error (axiomRuleError op n, i)) :
                  Id (Unit × Except (CheckError × Nat) (Std.HashSet Name)))
              else axiomWalk idx (inMemory ds) op fuel (declReads d ++ ns) () (S.insert n)) =
                pure ((), .ok S') := h
            cases ha : nonStdAxiom d with
            | true =>
              rw [ha] at h
              exact nomatch (Prod.mk.inj h).2
            | false =>
              rw [ha] at h
              have w := ihf (declReads d ++ ns) (S := S.insert n) (S' := S') h
              have hn : S'.contains n = true := w.grow n (by simp)
              refine ⟨fun m hm => w.grow m (by simp [hm]), fun m hm hi => ?_, fun m hm => ?_⟩
              · rcases List.mem_cons.mp hm with rfl | hm
                · exact hn
                · exact w.start m (List.mem_append_right _ hm) hi
              · rcases w.step m hm with h | h
                · rw [Std.HashSet.contains_insert] at h
                  rcases Bool.or_eq_true_iff.mp h with h | h
                  · obtain rfl : n = m := by simpa using h
                    exact .inr ⟨i, d, hi, hd, ha, fun k hk =>
                      w.start k (List.mem_append_left _ hk)⟩
                  · exact .inl h
                · exact .inr h

theorem axiomRuleGo_sound {ds : Array Declaration} {idx : Std.HashMap Name Nat}
    {pins : List NatOpPinSet} : ∀ {ops : List Name} {S : Std.HashSet Name},
    axiomRuleGo idx pins (inMemory ds) ops () S = pure ((), .ok ()) →
    ∃ S', Walked ds idx S S' (ops.flatMap (certReads pins))
  | [], S, _ => ⟨S, fun _ h => h, (fun _ h => nomatch h), fun _ h => .inl h⟩
  | op :: ops, S, h => by
    unfold axiomRuleGo at h
    cases hw : axiomWalk (μ := Id) idx (inMemory ds) op idx.size (certReads pins op) () S with
    | mk u r =>
      cases r with
      | error e =>
        simp only [bind, hw] at h
        exact nomatch (Prod.mk.inj h).2
      | ok S₁ =>
        simp only [bind, hw] at h
        have w := axiomWalk_sound _ _ (S' := S₁) hw
        obtain ⟨S', w'⟩ := axiomRuleGo_sound (S := S₁) (ops := ops) h
        refine ⟨S', fun n hn => w'.grow n (w.grow n hn), fun n hn hi => ?_, fun n hn => ?_⟩
        · rw [List.flatMap_cons] at hn
          rcases List.mem_append.mp hn with hn | hn
          · exact w'.grow n (w.start n hn hi)
          · exact w'.start n hn hi
        · rcases w'.step n hn with h | h
          · rcases w.step n h with h | ⟨i, d, h1, h2, h3, h4⟩
            · exact .inl h
            · exact .inr ⟨i, d, h1, h2, h3, fun m hm hi => w'.grow m (h4 m hm hi)⟩
          · exact .inr h

/-! ## The theorem -/

theorem nonStdAxiom_iff {d : Declaration} : nonStdAxiom d = false → nonStdAxioms [d] = [] := by
  intro h
  cases d with
  | axiomDecl cv =>
    simp only [nonStdAxiom, nonStdAxiomName, builtinAxiomName, Bool.or_eq_false_iff,
      Bool.not_eq_eq_eq_not, Bool.not_false, Bool.or_eq_true, beq_iff_eq] at h
    have hc : standardAxioms.contains cv.name = true := by
      simp only [standardAxioms, List.contains_cons, List.contains_nil, Bool.or_false,
        Bool.or_eq_true, beq_iff_eq]
      obtain ⟨h, h'⟩ := h
      rcases h with (((((h | h) | h) | h) | h) | h) | h <;> simp_all
    simp only [nonStdAxioms, List.filterMap_cons, hc, ↓reduceIte, List.filterMap_nil]
  | _ => rfl

/-- **From a set of names closed under what their records mention, none a non-standard axiom's, no
axiom is reached.** -/
theorem not_axiomOf_of_closed {D : Declaration → Prop} {S : Name → Prop}
    (closed : ∀ e m, D e → m ∈ e.names → S m → nonStdAxiom e = false ∧
      ∀ k ∈ e.mentions, (∃ e', D e' ∧ k ∈ e'.names) → S k)
    {d : Declaration} (hd : D d) {n : Name} (hn : n ∈ d.names) (hS : S n) :
    ∀ a, ¬ AxiomOf D d a := by
  have main : ∀ e a, AxiomOf D e a → D e → ¬ ∃ m ∈ e.names, S m := by
    intro e a hax
    induction hax with
    | self hs =>
      rintro he ⟨m, hme, hm⟩
      rw [nonStdAxiom_iff (closed _ m he hme hm).1] at hs
      exact nomatch hs
    | @mention e e' a he' hm' _ ih =>
      rintro he ⟨m, hme, hm⟩
      obtain ⟨k, hk, hk'⟩ := hm'
      exact ih he' ⟨k, hk', (closed _ m he hme hm).2 k hk ⟨e', he', hk'⟩⟩
  exact fun a hax => main d a hax hd ⟨n, hn, hS⟩

/-- **Where the axioms' check passes, nothing a certified constant's check reads depends on a
non-standard axiom**, among declarations `D` of the input whose names the input declares once, but for
non-standard axioms. -/
theorem axiomRule_sound {cfg : Config} (ha : cfg.allowAxioms = true) {pins : List NatOpPinSet}
    {ds : Array Declaration} (h : axiomRule cfg pins ds = .ok ())
    {D : Declaration → Prop} (hD : ∀ d, D d → d ∈ ds.toList)
    (once : ∀ d, D d → ∀ d' ∈ ds.toList, ∀ n, n ∈ d.names → n ∈ d'.names →
      nonStdAxiom d' = true ∨ d = d')
    {n : Name} (hn : n ∈ certNames pins)
    {d : Declaration} (hd : D d) (hnd : n ∈ d.names) : ∀ a, ¬ AxiomOf D d a := by
  unfold axiomRule at h
  rw [ite_eq_left ha] at h
  obtain ⟨S, w⟩ := axiomRuleGo_sound (ds := ds) (idx := declIndex ds) (pins := pins)
    (ops := builtinNames) (S := {}) (Prod.ext rfl h)
  refine not_axiomOf_of_closed (S := fun m => S.contains m = true) (fun e m he hme hm => ?_) hd hnd
    (w.start n hn (declIndex_complete (hD d hd) hnd))
  rcases w.step m hm with h | ⟨i, e', h1, h2, h3, h4⟩
  · simp at h
  · obtain ⟨e'', h2', hme'⟩ := declIndex_sound h1
    rw [h2] at h2'
    cases h2'
    rcases once e he e' (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h2)) m hme hme' with h | rfl
    · rw [h3] at h; exact nomatch h
    · exact ⟨h3, fun k hk ⟨_, he', hk'⟩ =>
        h4 k (mentions_declReads k hk) (declIndex_complete (hD _ he') hk')⟩

end ConLeche.Verify
