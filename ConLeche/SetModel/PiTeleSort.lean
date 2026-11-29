module

public import ConLeche.SetModel.PiTele
public import ConLeche.SetModel.Tower

@[expose] public section

/-!
# Telescopes ending in a universe: injectivity along fits (task NOTERM, L1)

A former's type is a telescope function space ending in a sort,
`piTele T fun _ => univ n`.  Two such values that are equal agree along a fit of either side:
a fit of the one is a fit of the other and the sorts are one (`piTele_univ_fitsS_of_eq`),
stage by stage the domains and the fibres are one (`piTele_univ_cons_eq`), and past a common
fit of two prefixes the tails are one (`piTele_univ_tail_eq`).  Off every fit nothing can be
said: a function space over an empty domain is the unit whatever its fibres
(`piTele_of_no_fit`).

These are the set-level forms of `towerEnds_mkPisAV`, `towerPath_of_spineFit`,
`spineFit_of_mkPisAV_eq`, `spineFit_iff_of_mkPisAV_eq`, `mkPisAV_cons_eq`, `mkPisAV_tail_eq`,
`mkPisAV_sort_eq_unitSet` and `IsTy_mkPisAV_sort` (`Semantics/Tower/TowerKit.lean`).
-/

namespace ConLeche.SetModel

open SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)

universe u

variable {V : Type u} [SetTheory V]

/-- **A telescope over a universe is a tower** of function spaces over it, at every argument. -/
theorem towerEnds_piTele_univ (w : Nat) : ∀ {n : Nat} (T : TeleS V n),
    TowerEnds n (piTele T fun _ => (univ w : V)) w
  | _, .nil => rfl
  | _, .cons _ T => ⟨_, _, rfl, fun a _ => towerEnds_piTele_univ w (T a)⟩

/-- A fit of a telescope over a universe is a path through its tower. -/
theorem towerPath_of_fitsS (w : Nat) : ∀ {n : Nat} {T : TeleS V n} {as : List V},
    FitsS T as → TowerPath n (piTele T fun _ => (univ w : V)) w
  | _, .nil, [], _ => .zero
  | _, .cons _ T, _ :: _, h =>
    .succ (fun x _ => towerEnds_piTele_univ w (T x)) h.1 (towerPath_of_fitsS w h.2)

/-- A telescope over a universe is a type. -/
theorem IsTy_piTele_univ (w : Nat) : ∀ {n : Nat} (T : TeleS V n),
    IsTy (piTele T fun _ => (univ w : V))
  | _, .nil => IsTy_univ w
  | _, .cons _ _ => IsTy_piV

/-- The first stage of two equal telescopes over universes, along a fit of the first. -/
private theorem piTele_univ_head {A A' : V} {n n' k : Nat} {T T' : V → TeleS V k}
    (h : piTele (.cons A T) (fun _ => (univ n : V)) = piTele (.cons A' T') fun _ => (univ n' : V))
    {vs : List V} (hfit : FitsS (.cons A T) vs) :
    piSet A (fun x => piTele (T x) fun _ => (univ n : V))
      = piSet A' (fun x => piTele (T' x) fun _ => (univ n' : V)) ∧
      ∀ x, x ∈ˢ A → ∃ y, y ∈ˢ piTele (T x) fun _ => (univ n : V) := by
  have hstrict := (towerPath_of_fitsS n hfit).strict
  rw [piTele_cons, piTele_cons] at h
  rw [piTele_cons] at hstrict
  have hB : ∀ x, x ∈ˢ A → ∃ y, y ∈ˢ piTele (T x) fun _ => (univ n : V) :=
    fun x _ => (towerEnds_piTele_univ n (T x)).nonempty
  have hne := piV_nonempty hB
  have h₁ := piV_eq_piSet_of hstrict hne
  have h₂ := piV_eq_piSet_of (h ▸ hstrict) (h ▸ hne)
  exact ⟨by rw [← h₁, ← h₂, h], hB⟩

/-- **Two equal telescopes over universes agree along a fit**: a fit of the one fits the
other, and the universes are one. -/
theorem piTele_univ_fitsS_of_eq : ∀ {n : Nat} {T T' : TeleS V n} {w w' : Nat} {as : List V},
    (piTele T fun _ => (univ w : V)) = (piTele T' fun _ => (univ w' : V)) →
    FitsS T as → FitsS T' as ∧ w = w'
  | _, .nil, .nil, _, _, [], h, _ => ⟨trivial, univ_injective h⟩
  | _, .cons A T, .cons A' T', w, w', v :: vs, h, hfit => by
    obtain ⟨hs, hB⟩ := piTele_univ_head h hfit
    obtain ⟨hv', hf⟩ := piSet_inj hs hB hfit.1
    obtain ⟨hrest, hn⟩ := piTele_univ_fitsS_of_eq hf hfit.2
    exact ⟨⟨hv', hrest⟩, hn⟩
  | _, .cons _ _, .cons _ _, _, _, [], _, hfit => hfit.elim

/-- **Two equal telescopes over universes have one set of fits**, and one universe where
there is a fit. -/
theorem piTele_univ_fitsS_iff {n : Nat} {T T' : TeleS V n} {w w' : Nat}
    (h : (piTele T fun _ => (univ w : V)) = (piTele T' fun _ => (univ w' : V))) (as : List V) :
    (FitsS T as ↔ FitsS T' as) ∧ (FitsS T as → w = w') :=
  ⟨⟨fun hf => (piTele_univ_fitsS_of_eq h hf).1, fun hf => (piTele_univ_fitsS_of_eq h.symm hf).1⟩,
   fun hf => (piTele_univ_fitsS_of_eq h hf).2⟩

/-- **Two equal telescopes over universes agree stage by stage** where the first has a fit:
their first domains are one, and so are their fibres over it. -/
theorem piTele_univ_cons_eq {A A' : V} {k : Nat} {T T' : V → TeleS V k} {w w' : Nat}
    (h : piTele (.cons A T) (fun _ => (univ w : V)) = piTele (.cons A' T') fun _ => (univ w' : V))
    {vs : List V} (hfit : FitsS (.cons A T) vs) :
    A = A' ∧ ∀ x, x ∈ˢ A →
      (piTele (T x) fun _ => (univ w : V)) = piTele (T' x) fun _ => (univ w' : V) := by
  obtain ⟨hs, hB⟩ := piTele_univ_head h hfit
  have hB' : ∀ x, x ∈ˢ A' → ∃ y, y ∈ˢ piTele (T' x) fun _ => (univ w' : V) :=
    fun x _ => (towerEnds_piTele_univ w' (T' x)).nonempty
  exact ⟨SetTheory.ext fun y => ⟨fun hy => (piSet_inj hs hB hy).1,
    fun hy => (piSet_inj hs.symm hB' hy).1⟩, fun x hx => (piSet_inj hs hB hx).2⟩

/-- **Two equal telescopes over universes agree past a common fit of their prefixes**: where a
fit of the rest exists the fibres agree stage by stage; where none exists on either side, both
rests are the unit. -/
theorem piTele_univ_tail_eq {m : Nat} : ∀ {n : Nat} {T T' : TeleS V n}
    {F F' : List V → TeleS V m} {w w' : Nat} {as : List V},
    (piTele (T.append F) fun _ => (univ w : V)) = (piTele (T'.append F') fun _ => (univ w' : V)) →
    FitsS T as → FitsS T' as →
    (piTele (F as) fun _ => (univ w : V)) = (piTele (F' as) fun _ => (univ w' : V))
  | _, .nil, .nil, _, _, _, _, [], h, _, _ => h
  | _, .cons A T, .cons A' T', F, F', w, w', v :: vs, h, hfit, hfit' => by
    have hv : (piTele ((T v).append fun bs => F (v :: bs)) fun _ => (univ w : V))
        = piTele ((T' v).append fun bs => F' (v :: bs)) fun _ => (univ w' : V) := by
      rw [TeleS.append_cons, TeleS.append_cons] at h
      by_cases hws : ∃ ws, FitsS ((T v).append fun bs => F (v :: bs)) ws
      · obtain ⟨ws, hws⟩ := hws
        exact (piTele_univ_cons_eq h (vs := v :: ws) ⟨hfit.1, hws⟩).2 v hfit.1
      · have hws' : ¬ ∃ ws, FitsS ((T' v).append fun bs => F' (v :: bs)) ws := by
          rintro ⟨ws, hw⟩
          have hfull : FitsS (TeleS.cons A' fun a => (T' a).append fun bs => F' (a :: bs))
              (v :: ws) := ⟨hfit'.1, hw⟩
          exact hws ⟨ws, (piTele_univ_fitsS_of_eq h.symm hfull).1.2⟩
        rw [piTele_of_no_fit _ fun ws h' => hws ⟨ws, h'⟩,
          piTele_of_no_fit _ fun ws h' => hws' ⟨ws, h'⟩]
    exact piTele_univ_tail_eq (T := T v) (T' := T' v) (F := fun bs => F (v :: bs))
      (F' := fun bs => F' (v :: bs)) hv hfit.2 hfit'.2
  | _, .cons _ _, .cons _ _, _, _, _, _, [], _, hfit, _ => hfit.elim

/-- A telescope over a universe that a walk reads above `0`, along a fit, is above `0`. -/
theorem univ_ne_zero_of_walk {n : Nat} {T : TeleS V n} {as : List V} {w w' : Nat}
    (hfit : FitsS T as) (ht : TowerEndsPt n (piTele T fun _ => (univ w : V)) w') (hw : w' ≠ 0) :
    w ≠ 0 :=
  (towerPath_of_fitsS w hfit).ne_zero ht hw

/-- **Off a fit, abstractions over two telescopes of one function space over universes agree**
(the cross-telescope form of `appList_lamTele_nofit`, task NOTERM sub-lane N): where the
telescopes have a fit they agree stage by stage (`piTele_univ_cons_eq`), so the applied
abstraction leaves both at the same argument; where they have none both abstractions are the
point. -/
theorem appList_lamTele_nofit_tele : ∀ {n : Nat} {T T' : TeleS V n} {w w' : Nat}
    {g g' : List V → V} {vs : List V},
    (piTele T fun _ => (univ w : V)) = (piTele T' fun _ => (univ w' : V)) →
    (∀ vs, FitsS T vs → g vs ≠ pt) → (∀ vs, FitsS T' vs → g' vs ≠ pt) →
    vs.length = n → ¬ FitsS T vs → appList (lamTele T g) vs = appList (lamTele T' g') vs
  | _, .nil, .nil, _, _, _, _, [], _, _, _, _, hn => absurd trivial hn
  | _, .nil, .nil, _, _, _, _, _ :: _, _, _, _, hl, _ => by simp at hl
  | _, .cons _ _, .cons _ _, _, _, _, _, [], _, _, _, hl, _ => by simp at hl
  | _, .cons A T, .cons A' T', w, w', g, g', a :: vs, h, hg, hg', hlen, hn => by
    by_cases hfit : ∃ ws, FitsS (.cons A T) ws
    · obtain ⟨ws, hws⟩ := hfit
      obtain ⟨hA, hT⟩ := piTele_univ_cons_eq h hws
      have hws' := (piTele_univ_fitsS_of_eq h hws).1
      subst hA
      have hne : lamTele (.cons A T) g ≠ pt := fun he => by
        have := appList_lamTele (.cons A T) (g := g) hws
        rw [he, appList_pt] at this
        exact hg ws hws this.symm
      have hne' : lamTele (.cons A T') g' ≠ pt := fun he => by
        have := appList_lamTele (.cons A T') (g := g') hws'
        rw [he, appList_pt] at this
        exact hg' ws hws' this.symm
      rw [lamTele_cons] at hne hne' ⊢
      rw [lamTele_cons, appList_cons, appList_cons]
      by_cases ha : a ∈ˢ A
      · rw [app_lamV ha, app_lamV ha]
        exact appList_lamTele_nofit_tele (hT a ha)
          (fun ws h => hg (a :: ws) ⟨ha, h⟩) (fun ws h => hg' (a :: ws) ⟨ha, h⟩)
          (by simpa using hlen) (fun h => hn ⟨ha, h⟩)
      · rw [lamV_eq_graph hne, lamV_eq_graph hne', app_graph_of_not_mem ha,
          app_graph_of_not_mem ha]
    · have hnf : ∀ ws, ¬ FitsS (.cons A T) ws := fun ws hw => hfit ⟨ws, hw⟩
      have hnf' : ∀ ws, ¬ FitsS (.cons A' T') ws := fun ws hw =>
        hfit ⟨ws, (piTele_univ_fitsS_of_eq h.symm hw).1⟩
      rw [lamTele_eq_pt_of _ (fun ws hw => absurd hw (hnf ws)),
        lamTele_eq_pt_of _ (fun ws hw => absurd hw (hnf' ws))]

end ConLeche.SetModel
