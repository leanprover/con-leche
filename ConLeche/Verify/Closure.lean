module

public import ConLeche.Kernel.Reads

public section

/-!
# The closure of a list of names

`closeNames next k ns` lists the names reachable from `ns` under `next` (`Reachable`), where `k` is
at least the number of names that have successors at all (`mem_closeNames`).
-/

namespace ConLeche

/-- **`n` is reachable from `ns`**: one of them, or a successor of a reachable name. -/
inductive Reachable (next : Name → List Name) (ns : List Name) : Name → Prop
  | start {n : Name} : n ∈ ns → Reachable next ns n
  | step {n m : Name} : Reachable next ns n → m ∈ next n → Reachable next ns m

/-- A set that holds `ns` and is closed holds what is reachable. -/
theorem Reachable.closed {next : Name → List Name} {ns : List Name} {T : Name → Prop}
    (hs : ∀ n ∈ ns, T n) (hT : ∀ n, T n → ∀ m ∈ next n, T m) {n : Name} (h : Reachable next ns n) :
    T n := by
  induction h with
  | start h => exact hs _ h
  | step _ hm ih => exact hT _ ih _ hm

/-- What a property misses at a member where a weaker one holds, it counts less. -/
theorem countP_lt {α : Type} {p q : α → Bool} (hle : ∀ a, q a = true → p a = true) {x : α}
    (hx1 : p x = true) (hx2 : q x = false) : ∀ {l : List α}, x ∈ l → l.countP q < l.countP p
  | a :: l, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · have hle' : l.countP q ≤ l.countP p := List.countP_mono_left fun a _ h => hle a h
      simp only [List.countP_cons, hx1, hx2, Bool.false_eq_true, ↓reduceIte]
      omega
    · have ih := countP_lt hle hx1 hx2 hm
      simp only [List.countP_cons]
      by_cases hq : q a = true
      · simp [hq, hle a hq]; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        split <;> omega

private theorem mem_round {next : Name → List Name} {ns : List Name} {n : Name} :
    n ∈ (ns ++ ns.flatMap next).eraseDups ↔ n ∈ ns ∨ ∃ m ∈ ns, n ∈ next m := by
  rw [List.mem_eraseDups, List.mem_append, List.mem_flatMap]

private theorem closeNames_sound {next : Name → List Name} :
    ∀ (k : Nat) {ns : List Name} {n : Name}, n ∈ closeNames next k ns → Reachable next ns n
  | 0, _, _, h => .start h
  | k + 1, ns, n, h => by
    refine (closeNames_sound k h).closed (fun m hm => ?_) fun m hm k hk => .step hm hk
    rcases mem_round.mp hm with hm | ⟨a, ha, hm⟩
    · exact .start hm
    · exact .step (.start ha) hm

private theorem closeNames_grow {next : Name → List Name} :
    ∀ (k : Nat) {ns : List Name} {n : Name}, n ∈ ns → n ∈ closeNames next k ns
  | 0, _, _, h => h
  | k + 1, _, _, h => closeNames_grow k (mem_round.mpr (.inl h))

/-- After enough rounds the list is closed.  `E` are the names whose successors are already in. -/
private theorem closeNames_closed {next : Name → List Name} {K : List Name}
    (hK : ∀ n, next n ≠ [] → n ∈ K) : ∀ (k : Nat) (ns E : List Name), (∀ n ∈ E, n ∈ ns) →
      (∀ n ∈ E, ∀ m ∈ next n, m ∈ ns) → K.countP (fun n => !E.contains n) ≤ k →
      ∀ n ∈ closeNames next k ns, ∀ m ∈ next n, m ∈ closeNames next k ns := by
  intro k
  induction k with
  | zero =>
    intro ns E _ hE hc n hn m hm
    have hnK := hK n fun h => by rw [h] at hm; exact nomatch hm
    refine hE n ?_ m hm
    have := List.countP_eq_zero.mp (Nat.le_zero.mp hc) n hnK
    simpa using this
  | succ k ih =>
    intro ns E hsub hE hc
    have hsub' : ∀ n ∈ ns, n ∈ (ns ++ ns.flatMap next).eraseDups := fun n h => mem_round.mpr (.inl h)
    have hE' : ∀ n ∈ ns, ∀ m ∈ next n, m ∈ (ns ++ ns.flatMap next).eraseDups :=
      fun n h m hm => mem_round.mpr (.inr ⟨n, h, hm⟩)
    by_cases hnew : ∃ n ∈ ns, n ∉ E ∧ n ∈ K
    · obtain ⟨x, hx, hxE, hxK⟩ := hnew
      refine ih _ ns hsub' hE' ?_
      have : K.countP (fun n => !ns.contains n) < K.countP (fun n => !E.contains n) :=
        countP_lt (x := x) (fun a ha => by
          simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at ha ⊢
          exact fun h => ha (hsub a h)) (by simpa using hxE) (by simpa using hx) hxK
      omega
    · -- nothing new: the list was closed before the round
      have hcl : ∀ n ∈ ns, ∀ m ∈ next n, m ∈ ns := by
        intro n hn m hm
        have hnK := hK n fun h => by rw [h] at hm; exact nomatch hm
        by_cases hnE : n ∈ E
        · exact hE n hnE m hm
        · exact absurd ⟨n, hn, hnE, hnK⟩ hnew
      have same : ∀ n, n ∈ closeNames next (k + 1) ns → n ∈ ns := fun n hn =>
        (closeNames_sound (k + 1) hn).closed (fun _ h => h) hcl
      exact fun n hn m hm => closeNames_grow (k + 1) (hcl n (same n hn) m hm)

/-- **The closure is what is reachable**, after as many rounds as there are names with successors. -/
theorem mem_closeNames {next : Name → List Name} {K : List Name} (hK : ∀ n, next n ≠ [] → n ∈ K)
    {k : Nat} (hk : K.length ≤ k) {ns : List Name} {n : Name} :
    n ∈ closeNames next k ns ↔ Reachable next ns n := by
  refine ⟨closeNames_sound k, fun h => h.closed (fun _ h => closeNames_grow k h) ?_⟩
  exact closeNames_closed hK k ns [] (fun _ h => nomatch h) (fun _ h => nomatch h)
    (Nat.le_trans List.countP_le_length hk)

end ConLeche
