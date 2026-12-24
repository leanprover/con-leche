module

public import ConLeche.SetModel.TupleTower

@[expose] public section

/-!
# The tagged disjoint union (task #175 sum-types)

The semantic carrier of a directly-installed inductive with **any
number of constructors other than one**: a value is the pair of a
**numeral tag** — the constructor's index, a finite ordinal
`vnat i ∈ ω` — and that constructor's tuple tower
(`ConLeche/SetModel/TupleTower.lean`):

    sumSet w f = sigmaSet w ω (natFibre f)        f i = the i-th tower
    inj i a    = spair (vnat i) a

`natFibre f` is the fibre function over `ω`: `f i` at `vnat i`, junk
(`empty`) off the numerals — never consulted there, since every member
of `ω` is a unique numeral (`mem_omega_iff`/`vnat_inj`).

Both regimes ride one definition: `sigmaSet` reads `w` only through
its zero test, so at `w = 0` the carrier is the truth value "some
constructor's tower is inhabited" (`sumSet_zero_elim`) with every
member the proof point, and above `0` it is the set of tagged pairs
(`sumSet_elim`).  The tag domain `ω` sits in `univ w` for every `w ≥ 1`
(`omega_mem_univ_succ` + cumulativity), which is where the carrier's
formation lands (`sumSet_mem_univ`); at `w = 0` no bound is needed
(`sumSet_zero_mem_univZero`).

Everything here is over the bare `SetTheory` interface; no syntax.
-/

namespace ConLeche.SetTheory.Tower

universe u

variable {V : Type u} [SetTheory V]

open Classical in
/-- The fibre function over the numerals: `f i` at `vnat i`, junk off
the numerals. -/
noncomputable def natFibre (f : Nat → V) (k : V) : V :=
  if h : ∃ i, k = vnat i then f (Classical.choose h) else empty

theorem natFibre_vnat (f : Nat → V) (i : Nat) : natFibre f (vnat i) = f i := by
  unfold natFibre
  rw [dite_eq_left ⟨i, rfl⟩]
  congr 1
  exact (vnat_inj (Classical.choose_spec (⟨i, rfl⟩ : ∃ i', (vnat i : V) = vnat i'))).symm

/-- Every member of `ω` is a numeral, at which the fibre is the
named set. -/
theorem natFibre_of_mem (f : Nat → V) {k : V} (hk : k ∈ˢ (omega : V)) :
    ∃ i, k = vnat i ∧ natFibre f k = f i := by
  obtain ⟨i, rfl⟩ := mem_omega_iff.mp hk
  exact ⟨i, rfl, natFibre_vnat f i⟩

/-- **The tagged sum carrier.** -/
noncomputable def sumSet (w : Nat) (f : Nat → V) : V :=
  sigmaSet w omega (natFibre f)

/-- **The injection** of constructor `i`. -/
noncomputable def inj (i : Nat) (a : V) : V := spair (vnat i) a

/-! ## Laws -/

/-- **Intro** (graph regime): the injection of a fitting payload is in
the carrier. -/
theorem inj_mem {w : Nat} (hw : w ≠ 0) {f : Nat → V} {i : Nat} {a : V}
    (ha : a ∈ˢ f i) : inj i a ∈ˢ sumSet w f := by
  unfold inj sumSet
  refine spair_mem hw (vnat_mem_omega i) ?_
  rw [natFibre_vnat]
  exact ha

/-- **Intro** (squash regime): the carrier at `w = 0` holds the point
whenever some constructor's tower is inhabited. -/
theorem pt_mem_sumSet_zero {f : Nat → V} {i : Nat} {a : V} (ha : a ∈ˢ f i) :
    (pt : V) ∈ˢ sumSet 0 f := by
  unfold sumSet
  exact pt_mem_sigma (a := vnat i) (b := a) (vnat_mem_omega i)
    (by rw [natFibre_vnat]; exact ha)

/-- **Elim** (graph regime): every carrier member is the injection of
a fitting payload. -/
theorem sumSet_elim {w : Nat} (hw : w ≠ 0) {f : Nat → V} {x : V}
    (hx : x ∈ˢ sumSet w f) : ∃ i a, a ∈ˢ f i ∧ x = inj i a := by
  unfold sumSet at hx
  obtain ⟨k, a, hk, ha, -, hpos⟩ := mem_sigma_elim hx
  obtain ⟨i, rfl, hfib⟩ := natFibre_of_mem f hk
  rw [hfib] at ha
  exact ⟨i, a, ha, hpos hw⟩

/-- **Elim** (squash regime): a `w = 0` carrier member is the point,
and some constructor's tower is inhabited. -/
theorem sumSet_zero_elim {f : Nat → V} {x : V} (hx : x ∈ˢ sumSet 0 f) :
    x = pt ∧ ∃ i a, a ∈ˢ f i := by
  unfold sumSet at hx
  obtain ⟨k, a, hk, ha, hz, -⟩ := mem_sigma_elim hx
  obtain ⟨i, rfl, hfib⟩ := natFibre_of_mem f hk
  rw [hfib] at ha
  exact ⟨hz rfl, i, a, ha⟩

/-- **Tag disjointness and injectivity**: equal injections have equal
tags and payloads. -/
theorem inj_inj {i j : Nat} {a b : V} (h : inj i a = inj j b) : i = j ∧ a = b := by
  unfold inj at h
  have h1 := congrArg sfst h
  have h2 := congrArg ssnd h
  rw [sfst_spair, sfst_spair] at h1
  rw [ssnd_spair, ssnd_spair] at h2
  exact ⟨vnat_inj h1, h2⟩

/-- **Formation** (graph regime): with every tower in `univ w`, the
carrier is too — the tag domain `ω` sits in every `univ w` above `0`. -/
theorem sumSet_mem_univ {w : Nat} (hw : w ≠ 0) {f : Nat → V}
    (hf : ∀ i, f i ∈ˢ (univ w : V)) : sumSet w f ∈ˢ (univ w : V) := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have hω : (omega : V) ∈ˢ univ (w' + 1) := omega_mem_univ_succ w'
  have h := sigma_mem_univ (u := w' + 1) (v := w' + 1) (B := natFibre f) hω (fun k hk => by
    obtain ⟨i, rfl, hfib⟩ := natFibre_of_mem f hk
    rw [hfib]
    exact hf i)
  rwa [show Nat.max (w' + 1) (w' + 1) = w' + 1 from Nat.max_self _] at h

/-- **Formation** (squash regime), unconditional. -/
theorem sumSet_zero_mem_univZero (f : Nat → V) : sumSet 0 f ∈ˢ (univZero : V) := by
  unfold sumSet
  rw [sigmaSet_zero]
  exact truthVal_mem_univZero _

/-- Above `0` the carrier is strict: its members are pairs. -/
theorem strict_sumSet {w : Nat} (hw : w ≠ 0) (f : Nat → V) : Strict (sumSet w f) := by
  unfold sumSet
  rw [sigmaSet_pos hw]
  exact strict_sigmaPairs


/-! ## The complete API (task NOTERM, L1) -/

/-- **Membership** in both regimes. -/
theorem mem_sumSet_iff {w : Nat} {f : Nat → V} {x : V} :
    x ∈ˢ sumSet w f ↔ (w = 0 ∧ x = pt ∧ ∃ i a, a ∈ˢ f i) ∨
      (w ≠ 0 ∧ ∃ i a, a ∈ˢ f i ∧ x = inj i a) := by
  by_cases hw : w = 0
  · subst hw
    refine ⟨fun hx => Or.inl ⟨rfl, sumSet_zero_elim hx⟩, ?_⟩
    rintro (⟨-, rfl, i, a, ha⟩ | ⟨h, -⟩)
    · exact pt_mem_sumSet_zero ha
    · exact absurd rfl h
  · refine ⟨fun hx => Or.inr ⟨hw, sumSet_elim hw hx⟩, ?_⟩
    rintro (⟨h, -⟩ | ⟨-, i, a, ha, rfl⟩)
    · exact absurd h hw
    · exact inj_mem hw ha

/-- An injection is a pair, never the point. -/
theorem inj_ne_pt (i : Nat) (a : V) : inj i a ≠ (pt : V) := fun h =>
  pt_ne_kpair _ _ (by unfold inj at h; rw [spair_eq_kpair] at h; exact h.symm)
theorem ssnd_inj (i : Nat) (a : V) : ssnd (inj i a) = a := ssnd_spair _ _


/-! ## Degeneracy checks -/

/-- Zero constructors: the carrier is empty in the graph regime. -/
example {w : Nat} (hw : w ≠ 0) {x : V} (hx : x ∈ˢ sumSet w (fun _ => (empty : V))) : False := by
  obtain ⟨i, a, ha, -⟩ := sumSet_elim hw hx
  exact not_mem_empty a ha

/-- Two constructors: the two injections are distinct. -/
example (a b : V) : inj 0 a ≠ inj 1 b := fun h => by
  have := (inj_inj h).1
  omega

end ConLeche.SetTheory.Tower
