module

public import ConLeche.Kernel.CoreDefs
public import ConLeche.Verify.Shift
import ConLeche.Verify.Subst

public section

/-!
# Composing capture-avoiding substitutions

`Expr.instantiateLift` at closed values: how it composes with a lift and with another
`instantiateLift` at open values, and that it is `Expr.instantiateList` there.  The normalisation
of a loop's rule (`ConLeche/Cached/LoopSpec.lean`) substitutes open values under binders, and what
it does is read off the closed instances (`ConLeche/Verify/OpenLe.lean`).
-/

namespace ConLeche.Expr

/-- Values without loose bound variables. -/
@[expose] def ClosedVals (vs : List Expr) : Prop := ∀ v ∈ vs, v.looseBVarsBounded 0 = true

theorem looseBVarsBounded_le {e : Expr} {m n : Nat} (h : e.looseBVarsBounded m = true)
    (hle : m ≤ n) : e.looseBVarsBounded n = true := looseBVarsBounded_mono hle h

/-- A lift by nothing. -/
theorem liftLooseBVars_amount_zero : ∀ (e : Expr) (c : Nat), e.liftLooseBVars 0 c = e := by
  intro e
  induction e with
  | bvar i =>
    intro c
    simp only [liftLooseBVars]
    split <;> simp
  | _ => intro c; simp_all [liftLooseBVars]

/-- A lift inside a substitution at closed values comes out of it. -/
theorem instantiateLift_lift {vs : List Expr} (hv : ClosedVals vs) (k : Nat) :
    ∀ (e : Expr) (c : Nat), instantiateLift (liftLooseBVars k c e) vs (k + c) =
      liftLooseBVars k c (instantiateLift e vs c) := by
  intro e
  induction e with
  | bvar j =>
    intro c
    simp only [liftLooseBVars, instantiateLift]
    by_cases h₁ : j < c
    · rw [ite_eq_right (show ¬ j ≥ c by omega), ite_eq_left h₁, instantiateLift,
        ite_eq_left (by omega), liftLooseBVars, ite_eq_right (by omega)]
    · rw [ite_eq_left (show j ≥ c by omega), ite_eq_right h₁, instantiateLift,
        ite_eq_right (by omega)]
      by_cases h₂ : j - c < vs.length
      · rw [dite_eq_left (by omega), dite_eq_left h₂]
        have hc := hv _ (List.getElem_mem h₂)
        have he : j + k - (k + c) = j - c := by omega
        simp only [he]
        rw [liftLooseBVars_eq_self hc, liftLooseBVars_eq_self hc,
          liftLooseBVars_eq_self (looseBVarsBounded_le hc (Nat.zero_le _))]
      · rw [dite_eq_right (by omega), dite_eq_right h₂, liftLooseBVars, ite_eq_left (by omega)]
        congr 1; omega
  | _ => intro c; simp_all [liftLooseBVars, instantiateLift, Nat.add_assoc]

/-- **Two substitutions are one**: the outer values reach the inner values too. -/
theorem instantiateLift_instantiateLift {us : List Expr} (hu : ClosedVals us) (vs : List Expr) :
    ∀ (e : Expr) (c : Nat), instantiateLift (instantiateLift e vs c) us c =
      instantiateLift e (vs.map (instantiateLift · us) ++ us) c := by
  intro e
  induction e with
  | bvar j =>
    intro c
    simp only [instantiateLift]
    by_cases h₁ : j < c
    · rw [ite_eq_left h₁, ite_eq_left h₁, instantiateLift, ite_eq_left h₁]
    · rw [ite_eq_right h₁, ite_eq_right h₁]
      by_cases h₂ : j - c < vs.length
      · rw [dite_eq_left h₂, dite_eq_left (by simp; omega)]
        have := instantiateLift_lift hu c vs[j - c] 0
        rw [Nat.add_zero] at this
        rw [this, List.getElem_append_left (by simpa using h₂), List.getElem_map]
      · rw [dite_eq_right h₂, instantiateLift, ite_eq_right (by omega)]
        by_cases h₃ : j - vs.length - c < us.length
        · rw [dite_eq_left h₃, dite_eq_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp only [List.length_map]
          congr 2; omega
        · rw [dite_eq_right h₃, dite_eq_right (by simp; omega)]
          simp only [List.length_append, List.length_map]
          congr 1; omega
  | _ => intro c; simp_all [instantiateLift]

/-- At closed values, the substitution is `instantiateList`'s. -/
theorem instantiateLift_eq_instantiateList {vs : List Expr} (hv : ClosedVals vs) :
    ∀ (e : Expr) (c : Nat), instantiateLift e vs c = instantiateList e vs c := by
  intro e
  induction e with
  | bvar j =>
    intro c
    rw [instantiateLift, instantiateList]
    split
    · rfl
    · split
      · rename_i h
        have hc := hv _ (List.getElem_mem h)
        rw [liftLooseBVars_eq_self hc,
          instantiateList_eq_self (looseBVarsBounded_le hc (Nat.zero_le _))]
      · rfl
  | _ => intro c; simp_all [instantiateLift, instantiateList]

theorem instantiateLift_eq_self {vs : List Expr} {e : Expr} {c : Nat}
    (h : e.looseBVarsBounded c = true) : instantiateLift e vs c = e :=
  instantiateLift_of_bvarBound_le vs e c (looseBVarsBounded_iff.mp h)

/-- Values past a term's bound are not read. -/
theorem instantiateLift_append {vs us : List Expr} : ∀ {e : Expr} {c : Nat},
    e.looseBVarsBounded (c + vs.length) = true →
      instantiateLift e (vs ++ us) c = instantiateLift e vs c := by
  intro e
  induction e with
  | bvar j =>
    intro c h
    simp only [looseBVarsBounded, decide_eq_true_eq] at h
    simp only [instantiateLift]
    by_cases h₁ : j < c
    · rw [ite_eq_left h₁, ite_eq_left h₁]
    · have h₂ : j - c < vs.length := by omega
      rw [ite_eq_right h₁, ite_eq_right h₁, dite_eq_left h₂,
        dite_eq_left (by rw [List.length_append]; omega), List.getElem_append_left h₂]
  | lam ty b ih₁ ih₂ | forallE ty b ih₁ ih₂ =>
    intro c h
    simp only [looseBVarsBounded, Bool.and_eq_true] at h
    simp only [instantiateLift, ih₁ h.1,
      ih₂ (c := c + 1) (by rw [show c + 1 + vs.length = c + vs.length + 1 by omega]; exact h.2)]
  | letE ty v b ih₁ ih₂ ih₃ =>
    intro c h
    simp only [looseBVarsBounded, Bool.and_eq_true] at h
    simp only [instantiateLift, ih₁ h.1.1, ih₂ h.1.2,
      ih₃ (c := c + 1) (by rw [show c + 1 + vs.length = c + vs.length + 1 by omega]; exact h.2)]
  | _ => intro c h; simp_all [looseBVarsBounded, instantiateLift]

/-- The bound of an instance at closed values. -/
theorem looseBVarsBounded_instantiateLift {vs : List Expr} (hv : ClosedVals vs) :
    ∀ (e : Expr) (n c : Nat), e.looseBVarsBounded (c + vs.length + n) = true →
      (instantiateLift e vs c).looseBVarsBounded (c + n) = true := by
  intro e
  induction e with
  | bvar j =>
    intro n c h
    simp only [looseBVarsBounded, decide_eq_true_eq] at h
    rw [instantiateLift]
    split
    · simp only [looseBVarsBounded, decide_eq_true_eq]; omega
    · split
      · rename_i h₂
        have hc := hv _ (List.getElem_mem h₂)
        rw [liftLooseBVars_eq_self hc]
        exact looseBVarsBounded_le hc (Nat.zero_le _)
      · simp only [looseBVarsBounded, decide_eq_true_eq]; omega
  | lam ty b ih₁ ih₂ =>
    intro n c h
    simp only [looseBVarsBounded, Bool.and_eq_true, instantiateLift] at h ⊢
    exact ⟨ih₁ n c h.1, by
      have := ih₂ n (c + 1) (by rw [show c + 1 + vs.length + n = c + vs.length + n + 1 by omega]; exact h.2)
      rwa [show c + 1 + n = c + n + 1 by omega] at this⟩
  | forallE ty b ih₁ ih₂ =>
    intro n c h
    simp only [looseBVarsBounded, Bool.and_eq_true, instantiateLift] at h ⊢
    exact ⟨ih₁ n c h.1, by
      have := ih₂ n (c + 1) (by rw [show c + 1 + vs.length + n = c + vs.length + n + 1 by omega]; exact h.2)
      rwa [show c + 1 + n = c + n + 1 by omega] at this⟩
  | letE ty v b ih₁ ih₂ ih₃ =>
    intro n c h
    simp only [looseBVarsBounded, Bool.and_eq_true, instantiateLift] at h ⊢
    exact ⟨⟨ih₁ n c h.1.1, ih₂ n c h.1.2⟩, by
      have := ih₃ n (c + 1) (by rw [show c + 1 + vs.length + n = c + vs.length + n + 1 by omega]; exact h.2)
      rwa [show c + 1 + n = c + n + 1 by omega] at this⟩
  | _ => intro n c h; simp_all [looseBVarsBounded, instantiateLift]

theorem looseBVarsBounded_liftLooseBVars (a : Nat) : ∀ (e : Expr) (c k : Nat),
    e.looseBVarsBounded k = true → (liftLooseBVars a c e).looseBVarsBounded (k + a) = true := by
  intro e
  induction e with
  | bvar j =>
    intro c k h
    simp only [looseBVarsBounded, decide_eq_true_eq] at h
    simp only [liftLooseBVars]
    split <;> simp only [looseBVarsBounded, decide_eq_true_eq] <;> omega
  | lam ty b ih₁ ih₂ | forallE ty b ih₁ ih₂ =>
    intro c k h
    simp only [looseBVarsBounded, Bool.and_eq_true, liftLooseBVars] at h ⊢
    refine ⟨ih₁ c k h.1, ?_⟩
    have := ih₂ (c + 1) (k + 1) h.2
    rwa [show k + 1 + a = k + a + 1 by omega] at this
  | letE ty v b ih₁ ih₂ ih₃ =>
    intro c k h
    simp only [looseBVarsBounded, Bool.and_eq_true, liftLooseBVars] at h ⊢
    refine ⟨⟨ih₁ c k h.1.1, ih₂ c k h.1.2⟩, ?_⟩
    have := ih₃ (c + 1) (k + 1) h.2
    rwa [show k + 1 + a = k + a + 1 by omega] at this
  | _ => intro c k h; simp_all [looseBVarsBounded, liftLooseBVars]

/-- The bound of an instance at open values. -/
theorem looseBVarsBounded_instantiateLift_open {vs : List Expr} {k : Nat}
    (hv : ∀ v ∈ vs, v.looseBVarsBounded k = true) : ∀ (e : Expr) (c : Nat),
    e.looseBVarsBounded (c + vs.length + k) = true →
      (instantiateLift e vs c).looseBVarsBounded (c + k) = true := by
  intro e
  induction e with
  | bvar j =>
    intro c h
    simp only [looseBVarsBounded, decide_eq_true_eq] at h
    rw [instantiateLift]
    split
    · simp only [looseBVarsBounded, decide_eq_true_eq]; omega
    · split
      · rename_i h₂
        have := looseBVarsBounded_liftLooseBVars c _ 0 k (hv _ (List.getElem_mem h₂))
        rwa [Nat.add_comm] at this
      · simp only [looseBVarsBounded, decide_eq_true_eq]; omega
  | lam ty b ih₁ ih₂ | forallE ty b ih₁ ih₂ =>
    intro c h
    simp only [looseBVarsBounded, Bool.and_eq_true, instantiateLift] at h ⊢
    refine ⟨ih₁ c h.1, ?_⟩
    have := ih₂ (c + 1) (by rw [show c + 1 + vs.length + k = c + vs.length + k + 1 by omega]; exact h.2)
    rwa [show c + 1 + k = c + k + 1 by omega] at this
  | letE ty v b ih₁ ih₂ ih₃ =>
    intro c h
    simp only [looseBVarsBounded, Bool.and_eq_true, instantiateLift] at h ⊢
    refine ⟨⟨ih₁ c h.1.1, ih₂ c h.1.2⟩, ?_⟩
    have := ih₃ (c + 1) (by rw [show c + 1 + vs.length + k = c + vs.length + k + 1 by omega]; exact h.2)
    rwa [show c + 1 + k = c + k + 1 by omega] at this
  | _ => intro c h; simp_all [looseBVarsBounded, instantiateLift]

theorem bounded_mkAppN_iff {k : Nat} : ∀ {args : List Expr} {f : Expr},
    (mkAppN f args).looseBVarsBounded k = true ↔
      f.looseBVarsBounded k = true ∧ ∀ a ∈ args, a.looseBVarsBounded k = true
  | [], f => by simp [mkAppN]
  | a :: args, f => by
    rw [mkAppN, bounded_mkAppN_iff]; simp [looseBVarsBounded, and_assoc]

theorem WScoped_mkAppN_iff {d : Nat} : ∀ {args : List Expr} {f : Expr},
    WScoped d (mkAppN f args) ↔ WScoped d f ∧ ∀ a ∈ args, WScoped d a
  | [], f => by simp [mkAppN]
  | a :: args, f => by rw [mkAppN, WScoped_mkAppN_iff]; simp [WScoped, and_assoc]

theorem WScoped_liftLooseBVars {d : Nat} (k : Nat) : ∀ (e : Expr) (c : Nat),
    WScoped d (liftLooseBVars k c e) ↔ WScoped d e := by
  intro e
  induction e with
  | bvar j => intro c; simp only [liftLooseBVars]; split <;> simp [WScoped]
  | _ => intro c; simp_all [liftLooseBVars, WScoped]

/-- A term is well scoped if an instance is, and an instance is if term and values are. -/
theorem WScoped_instantiateLift {d : Nat} {vs : List Expr} (hv : ∀ v ∈ vs, WScoped d v) :
    ∀ (e : Expr) (c : Nat), WScoped d (instantiateLift e vs c) ↔ WScoped d e := by
  intro e
  induction e with
  | bvar j =>
    intro c
    simp only [instantiateLift]
    split
    · exact Iff.rfl
    · split
      · rename_i h
        rw [WScoped_liftLooseBVars]
        simp [WScoped, hv _ (List.getElem_mem h)]
      · simp [WScoped]
  | _ => intro c; simp_all [instantiateLift, WScoped]

theorem WScoped_of_instantiateLift {d : Nat} {vs : List Expr} :
    ∀ (e : Expr) (c : Nat), WScoped d (instantiateLift e vs c) → WScoped d e := by
  intro e
  induction e with
  | bvar j => intro c _; simp [WScoped]
  | _ => intro c h; simp_all [instantiateLift, WScoped]; try grind

theorem instantiateLift_mkAppN {vs : List Expr} {c : Nat} : ∀ (args : List Expr) (f : Expr),
    instantiateLift (mkAppN f args) vs c =
      mkAppN (instantiateLift f vs c) (args.map (instantiateLift · vs c))
  | [], _ => rfl
  | a :: args, f => by simp only [mkAppN, List.map_cons, instantiateLift_mkAppN args, instantiateLift]

/-! ## Open outer values -/

/-- Two lifts are one, where the outer cutoff is inside the inner amount. -/
theorem liftLooseBVars_liftLooseBVars {k c c₀ c₁ : Nat} (h₀ : c₁ ≤ c₀) (h₁ : c₀ ≤ c₁ + c) :
    ∀ (e : Expr) (m : Nat), liftLooseBVars k (c₀ + m) (liftLooseBVars c (c₁ + m) e) =
      liftLooseBVars (k + c) (c₁ + m) e := by
  intro e
  induction e with
  | bvar j =>
    intro m
    simp only [liftLooseBVars]
    by_cases h : j ≥ c₁ + m
    · rw [ite_eq_left h, ite_eq_left h, liftLooseBVars, ite_eq_left (by omega)]
      congr 1; omega
    · rw [ite_eq_right h, ite_eq_right h, liftLooseBVars, ite_eq_right (by omega)]
  | _ => intro m; simp_all [liftLooseBVars, Nat.add_assoc]

/-- A lift below the cursor comes out of a substitution, at open values too. -/
theorem instantiateLift_lift_open (vs : List Expr) (k c : Nat) : ∀ (e : Expr) (m : Nat),
    instantiateLift (liftLooseBVars k m e) vs (k + c + m) =
      liftLooseBVars k m (instantiateLift e vs (c + m)) := by
  intro e
  induction e with
  | bvar j =>
    intro m
    simp only [liftLooseBVars, instantiateLift]
    by_cases h₁ : j ≥ m
    · rw [ite_eq_left h₁, instantiateLift]
      by_cases h₂ : j < c + m
      · rw [ite_eq_left (by omega), ite_eq_left h₂, liftLooseBVars, ite_eq_left h₁]
      · rw [ite_eq_right (by omega), ite_eq_right h₂]
        by_cases h₃ : j - (c + m) < vs.length
        · rw [dite_eq_left (by omega), dite_eq_left h₃]
          have he : j + k - (k + c + m) = j - (c + m) := by omega
          simp only [he]
          have := liftLooseBVars_liftLooseBVars (k := k) (c := c + m) (c₀ := m) (c₁ := 0)
            (Nat.zero_le _) (by omega) vs[j - (c + m)] 0
          rw [Nat.add_zero, Nat.add_zero] at this
          simp only [this, Nat.add_assoc]
        · rw [dite_eq_right (by omega), dite_eq_right h₃, liftLooseBVars, ite_eq_left (by omega)]
          congr 1; omega
    · rw [ite_eq_right h₁, instantiateLift, ite_eq_left (by omega), ite_eq_left (by omega),
        liftLooseBVars, ite_eq_right h₁]
  | lam ty b ih₁ ih₂ | forallE ty b ih₁ ih₂ =>
    intro m
    simp only [liftLooseBVars, instantiateLift, ih₁]
    have := ih₂ (m + 1)
    rw [← Nat.add_assoc, ← Nat.add_assoc] at this
    rw [this]
  | letE ty v b ih₁ ih₂ ih₃ =>
    intro m
    simp only [liftLooseBVars, instantiateLift, ih₁, ih₂]
    have := ih₃ (m + 1)
    rw [← Nat.add_assoc, ← Nat.add_assoc] at this
    rw [this]
  | _ => intro m; simp_all [liftLooseBVars, instantiateLift]

/-- A substitution into an instance of a term that the inner values close goes into the values. -/
theorem instantiateLift_inner (us vs : List Expr) (c : Nat) : ∀ (e : Expr) (m : Nat),
    e.looseBVarsBounded (m + vs.length) = true →
      instantiateLift (instantiateLift e vs m) us (c + m) =
        instantiateLift e (vs.map (instantiateLift · us c)) m := by
  intro e
  induction e with
  | bvar j =>
    intro m h
    simp only [looseBVarsBounded, decide_eq_true_eq] at h
    simp only [instantiateLift]
    by_cases h₁ : j < m
    · rw [ite_eq_left h₁, ite_eq_left h₁, instantiateLift, ite_eq_left (by omega)]
    · have h₂ : j - m < vs.length := by omega
      rw [ite_eq_right h₁, ite_eq_right h₁, dite_eq_left h₂, dite_eq_left (by simpa using h₂),
        List.getElem_map]
      have := instantiateLift_lift_open us m c vs[j - m] 0
      rw [Nat.add_zero, Nat.add_zero] at this
      rw [Nat.add_comm c m]; exact this
  | lam ty b ih₁ ih₂ | forallE ty b ih₁ ih₂ =>
    intro m h
    simp only [looseBVarsBounded, Bool.and_eq_true] at h
    simp only [instantiateLift, ih₁ m h.1]
    have := ih₂ (m + 1) (by rw [show m + 1 + vs.length = m + vs.length + 1 by omega]; exact h.2)
    rw [← Nat.add_assoc] at this
    rw [this]
  | letE ty v b ih₁ ih₂ ih₃ =>
    intro m h
    simp only [looseBVarsBounded, Bool.and_eq_true] at h
    simp only [instantiateLift, ih₁ m h.1.1, ih₂ m h.1.2]
    have := ih₃ (m + 1) (by rw [show m + 1 + vs.length = m + vs.length + 1 by omega]; exact h.2)
    rw [← Nat.add_assoc] at this
    rw [this]
  | _ => intro m h; simp_all [looseBVarsBounded, instantiateLift]

/-- Two lifts at independent cutoffs commute. -/
theorem liftLooseBVars_comm (k m c : Nat) : ∀ (e : Expr) (t : Nat),
    liftLooseBVars k (c + m + t) (liftLooseBVars m t e) =
      liftLooseBVars m t (liftLooseBVars k (c + t) e) := by
  intro e
  induction e with
  | bvar j =>
    intro t
    simp only [liftLooseBVars]
    by_cases h₁ : j ≥ t
    · rw [ite_eq_left h₁, liftLooseBVars]
      by_cases h₂ : j ≥ c + t
      · rw [ite_eq_left (by omega), ite_eq_left h₂, liftLooseBVars, ite_eq_left (by omega)]
        congr 1; omega
      · rw [ite_eq_right (by omega), ite_eq_right h₂, liftLooseBVars, ite_eq_left h₁]
    · rw [ite_eq_right h₁, liftLooseBVars, ite_eq_right (by omega), ite_eq_right (by omega),
        liftLooseBVars, ite_eq_right h₁]
  | lam ty b ih₁ ih₂ | forallE ty b ih₁ ih₂ =>
    intro t
    have := ih₂ (t + 1)
    rw [← Nat.add_assoc, ← Nat.add_assoc] at this
    simp only [liftLooseBVars, ih₁, this]
  | letE ty v b ih₁ ih₂ ih₃ =>
    intro t
    have := ih₃ (t + 1)
    rw [← Nat.add_assoc, ← Nat.add_assoc] at this
    simp only [liftLooseBVars, ih₁, ih₂, this]
  | _ => intro t; simp_all [liftLooseBVars]

/-- A lift of an instance of a term that the values close goes into the values. -/
theorem liftLooseBVars_inner (vs : List Expr) (k c : Nat) : ∀ (e : Expr) (m : Nat),
    e.looseBVarsBounded (m + vs.length) = true →
      liftLooseBVars k (c + m) (instantiateLift e vs m) =
        instantiateLift e (vs.map (liftLooseBVars k c)) m := by
  intro e
  induction e with
  | bvar j =>
    intro m h
    simp only [looseBVarsBounded, decide_eq_true_eq] at h
    simp only [instantiateLift]
    by_cases h₁ : j < m
    · rw [ite_eq_left h₁, ite_eq_left h₁, liftLooseBVars, ite_eq_right (by omega)]
    · have h₂ : j - m < vs.length := by omega
      rw [ite_eq_right h₁, ite_eq_right h₁, dite_eq_left h₂, dite_eq_left (by simpa using h₂),
        List.getElem_map]
      exact liftLooseBVars_comm k m c vs[j - m] 0
  | lam ty b ih₁ ih₂ | forallE ty b ih₁ ih₂ =>
    intro m h
    simp only [looseBVarsBounded, Bool.and_eq_true] at h
    have := ih₂ (m + 1) (by rw [show m + 1 + vs.length = m + vs.length + 1 by omega]; exact h.2)
    rw [← Nat.add_assoc] at this
    simp only [instantiateLift, liftLooseBVars, ih₁ m h.1, this]
  | letE ty v b ih₁ ih₂ ih₃ =>
    intro m h
    simp only [looseBVarsBounded, Bool.and_eq_true] at h
    have := ih₃ (m + 1) (by rw [show m + 1 + vs.length = m + vs.length + 1 by omega]; exact h.2)
    rw [← Nat.add_assoc] at this
    simp only [instantiateLift, liftLooseBVars, ih₁ m h.1.1, ih₂ m h.1.2, this]
  | _ => intro m h; simp_all [looseBVarsBounded, instantiateLift, liftLooseBVars]

/-- Lifting past the binders of `F` and then substituting for them reads the outer values alone. -/
theorem instantiateLift_lift_append (F G : List Expr) (c : Nat) : ∀ (e : Expr) (m : Nat),
    instantiateLift (liftLooseBVars (c + F.length) m e) (F ++ G) (c + m) =
      liftLooseBVars c m (instantiateLift e G m) := by
  intro e
  induction e with
  | bvar j =>
    intro m
    simp only [liftLooseBVars, instantiateLift]
    by_cases h₁ : j ≥ m
    · rw [ite_eq_left h₁, ite_eq_right (by omega), instantiateLift, ite_eq_right (by omega)]
      by_cases h₂ : j - m < G.length
      · rw [dite_eq_left h₂, dite_eq_left (by rw [List.length_append]; omega),
          List.getElem_append_right (by omega)]
        have he : j + (c + F.length) - (c + m) - F.length = j - m := by omega
        have := liftLooseBVars_liftLooseBVars (k := c) (c := m) (c₀ := m) (c₁ := 0)
          (Nat.zero_le _) (by omega) G[j - m] 0
        rw [Nat.add_zero, Nat.add_zero] at this
        simp only [he, this]
      · rw [dite_eq_right h₂, dite_eq_right (by rw [List.length_append]; omega), liftLooseBVars,
          ite_eq_left (by omega)]
        rw [List.length_append]; congr 1; omega
    · rw [ite_eq_right h₁, ite_eq_left (by omega), instantiateLift, ite_eq_left (by omega),
        liftLooseBVars, ite_eq_right h₁]
  | lam ty b ih₁ ih₂ | forallE ty b ih₁ ih₂ =>
    intro m
    have := ih₂ (m + 1)
    rw [← Nat.add_assoc] at this
    simp only [liftLooseBVars, instantiateLift, ih₁, this]
  | letE ty v b ih₁ ih₂ ih₃ =>
    intro m
    have := ih₃ (m + 1)
    rw [← Nat.add_assoc] at this
    simp only [liftLooseBVars, instantiateLift, ih₁, ih₂, this]
  | _ => intro m; simp_all [liftLooseBVars, instantiateLift]

/-- **A substitution past `F`'s binders, then `F` and the outer values `G`**: one substitution, the
inner values at `G`. -/
theorem instantiateLift_past (vs F G : List Expr) : ∀ (e : Expr) (c : Nat),
    e.looseBVarsBounded (c + F.length + vs.length) = true →
      instantiateLift (instantiateLift e vs (c + F.length)) (F ++ G) c =
        instantiateLift e (F ++ vs.map (instantiateLift · G)) c := by
  intro e
  induction e with
  | bvar j =>
    intro c h
    simp only [looseBVarsBounded, decide_eq_true_eq] at h
    simp only [instantiateLift]
    by_cases h₁ : j < c + F.length
    · rw [ite_eq_left h₁, instantiateLift]
      by_cases h₂ : j < c
      · rw [ite_eq_left h₂, ite_eq_left h₂]
      · have h₃ : j - c < F.length := by omega
        rw [ite_eq_right h₂, ite_eq_right h₂, dite_eq_left (by rw [List.length_append]; omega),
          dite_eq_left (by rw [List.length_append]; omega), List.getElem_append_left h₃,
          List.getElem_append_left h₃]
    · have h₂ : j - (c + F.length) < vs.length := by omega
      rw [ite_eq_right h₁, dite_eq_left h₂, ite_eq_right (by omega),
        dite_eq_left (by rw [List.length_append, List.length_map]; omega),
        List.getElem_append_right (by omega), List.getElem_map]
      have he : j - c - F.length = j - (c + F.length) := by omega
      have := instantiateLift_lift_append F G c vs[j - (c + F.length)] 0
      rw [Nat.add_zero] at this
      simp only [he]
      exact this
  | lam ty b ih₁ ih₂ | forallE ty b ih₁ ih₂ =>
    intro c h
    simp only [looseBVarsBounded, Bool.and_eq_true] at h
    have := ih₂ (c + 1)
      (by rw [show c + 1 + F.length + vs.length = c + F.length + vs.length + 1 by omega]; exact h.2)
    rw [show c + 1 + F.length = c + F.length + 1 by omega] at this
    simp only [instantiateLift, ih₁ c h.1, this]
  | letE ty v b ih₁ ih₂ ih₃ =>
    intro c h
    simp only [looseBVarsBounded, Bool.and_eq_true] at h
    have := ih₃ (c + 1)
      (by rw [show c + 1 + F.length + vs.length = c + F.length + vs.length + 1 by omega]; exact h.2)
    rw [show c + 1 + F.length = c + F.length + 1 by omega] at this
    simp only [instantiateLift, ih₁ c h.1.1, ih₂ c h.1.2, this]
  | _ => intro c h; simp_all [looseBVarsBounded, instantiateLift]

/-! ## The values that are used -/

theorem hasLooseBVar_lift (k : Nat) : ∀ (e : Expr) (m j : Nat), e.hasLooseBVar (m + j) = true →
    (liftLooseBVars k m e).hasLooseBVar (m + k + j) = true := by
  intro e
  induction e with
  | bvar i =>
    intro m j h
    simp only [hasLooseBVar, beq_iff_eq] at h
    rw [liftLooseBVars, ite_eq_left (by omega)]
    simp only [hasLooseBVar, beq_iff_eq]; omega
  | lam t b ih₁ ih₂ | forallE t b ih₁ ih₂ =>
    intro m j h
    simp only [hasLooseBVar, Bool.or_eq_true, liftLooseBVars] at h ⊢
    refine h.imp (ih₁ m j) fun h => ?_
    have := ih₂ (m + 1) j (by rwa [show m + 1 + j = m + j + 1 by omega])
    rwa [show m + 1 + k + j = m + k + j + 1 by omega] at this
  | letE t v b ih₁ ih₂ ih₃ =>
    intro m j h
    simp only [hasLooseBVar, Bool.or_eq_true, liftLooseBVars] at h ⊢
    refine h.imp (Or.imp (ih₁ m j) (ih₂ m j)) fun h => ?_
    have := ih₃ (m + 1) j (by rwa [show m + 1 + j = m + j + 1 by omega])
    rwa [show m + 1 + k + j = m + k + j + 1 by omega] at this
  | app f a ih₁ ih₂ =>
    intro m j h
    simp only [hasLooseBVar, Bool.or_eq_true, liftLooseBVars] at h ⊢
    exact h.imp (ih₁ m j) (ih₂ m j)
  | proj sn i b ih => intro m j h; simp only [hasLooseBVar, liftLooseBVars] at h ⊢; exact ih m j h
  | _ => intro m j h; simp [hasLooseBVar] at h

/-- A value that is used brings its variables. -/
theorem hasLooseBVar_instantiateLift {vs : List Expr} {i j : Nat} {v : Expr} (hv : vs[i]? = some v)
    (hj : v.hasLooseBVar j = true) : ∀ (e : Expr) (c : Nat), e.hasLooseBVar (c + i) = true →
      (e.instantiateLift vs c).hasLooseBVar (c + j) = true := by
  obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp hv
  intro e
  induction e with
  | bvar n =>
    intro c h
    simp only [hasLooseBVar, beq_iff_eq] at h
    subst h
    rw [instantiateLift, ite_eq_right (by omega), dite_eq_left (by omega)]
    have he : c + i - c = i := by omega
    simp only [he, hv]
    have := hasLooseBVar_lift c v 0 j (by rwa [Nat.zero_add])
    rwa [Nat.zero_add] at this
  | lam t b ih₁ ih₂ | forallE t b ih₁ ih₂ =>
    intro c h
    simp only [hasLooseBVar, Bool.or_eq_true, instantiateLift] at h ⊢
    refine h.imp (ih₁ c) fun h => ?_
    have := ih₂ (c + 1) (by rwa [show c + 1 + i = c + i + 1 by omega])
    rwa [show c + 1 + j = c + j + 1 by omega] at this
  | letE t v b ih₁ ih₂ ih₃ =>
    intro c h
    simp only [hasLooseBVar, Bool.or_eq_true, instantiateLift] at h ⊢
    refine h.imp (Or.imp (ih₁ c) (ih₂ c)) fun h => ?_
    have := ih₃ (c + 1) (by rwa [show c + 1 + i = c + i + 1 by omega])
    rwa [show c + 1 + j = c + j + 1 by omega] at this
  | app f a ih₁ ih₂ =>
    intro c h
    simp only [hasLooseBVar, Bool.or_eq_true, instantiateLift] at h ⊢
    exact h.imp (ih₁ c) (ih₂ c)
  | proj sn n b ih => intro c h; simp only [hasLooseBVar, instantiateLift] at h ⊢; exact ih c h
  | _ => intro c h; simp [hasLooseBVar] at h

/-- A value that is used is scoped as the instance is. -/
theorem WScoped_value {d : Nat} {vs : List Expr} {i : Nat} {v : Expr} (hv : vs[i]? = some v) :
    ∀ (e : Expr) (c : Nat), e.hasLooseBVar (c + i) = true → WScoped d (e.instantiateLift vs c) →
      WScoped d v := by
  obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp hv
  intro e
  induction e with
  | bvar n =>
    intro c h hw
    simp only [hasLooseBVar, beq_iff_eq] at h
    subst h
    rw [instantiateLift, ite_eq_right (by omega), dite_eq_left (by omega), WScoped_liftLooseBVars] at hw
    have he : c + i - c = i := by omega
    simpa only [he, hv] using hw
  | lam t b ih₁ ih₂ | forallE t b ih₁ ih₂ =>
    intro c h hw
    simp only [hasLooseBVar, Bool.or_eq_true] at h
    simp only [instantiateLift, WScoped] at hw
    exact h.elim (fun h => ih₁ c h hw.1)
      fun h => ih₂ (c + 1) (by rwa [show c + 1 + i = c + i + 1 by omega]) hw.2
  | letE t v b ih₁ ih₂ ih₃ =>
    intro c h hw
    simp only [hasLooseBVar, Bool.or_eq_true] at h
    simp only [instantiateLift, WScoped] at hw
    exact h.elim (fun h => h.elim (fun h => ih₁ c h hw.1) fun h => ih₂ c h hw.2.1)
      fun h => ih₃ (c + 1) (by rwa [show c + 1 + i = c + i + 1 by omega]) hw.2.2
  | app f a ih₁ ih₂ =>
    intro c h hw
    simp only [hasLooseBVar, Bool.or_eq_true] at h
    simp only [instantiateLift, WScoped] at hw
    exact h.elim (fun h => ih₁ c h hw.1) fun h => ih₂ c h hw.2
  | proj sn n b ih =>
    intro c h hw
    simp only [hasLooseBVar] at h
    simp only [instantiateLift, WScoped] at hw
    exact ih c h hw
  | _ => intro c h; simp [hasLooseBVar] at h

theorem bounded_of_lift {k : Nat} : ∀ (e : Expr) (m n : Nat),
    (liftLooseBVars k m e).looseBVarsBounded (m + k + n) = true → e.looseBVarsBounded (m + n) = true := by
  intro e
  induction e with
  | bvar i =>
    intro m n h
    simp only [liftLooseBVars] at h
    split at h <;> simp only [looseBVarsBounded, decide_eq_true_eq] at h ⊢ <;> omega
  | lam t b ih₁ ih₂ | forallE t b ih₁ ih₂ =>
    intro m n h
    simp only [liftLooseBVars, looseBVarsBounded, Bool.and_eq_true] at h ⊢
    refine ⟨ih₁ m n h.1, ?_⟩
    have := ih₂ (m + 1) n (by rw [show m + 1 + k + n = m + k + n + 1 by omega]; exact h.2)
    rwa [show m + 1 + n = m + n + 1 by omega] at this
  | letE t v b ih₁ ih₂ ih₃ =>
    intro m n h
    simp only [liftLooseBVars, looseBVarsBounded, Bool.and_eq_true] at h ⊢
    refine ⟨⟨ih₁ m n h.1.1, ih₂ m n h.1.2⟩, ?_⟩
    have := ih₃ (m + 1) n (by rw [show m + 1 + k + n = m + k + n + 1 by omega]; exact h.2)
    rwa [show m + 1 + n = m + n + 1 by omega] at this
  | app f a ih₁ ih₂ =>
    intro m n h
    simp only [liftLooseBVars, looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨ih₁ m n h.1, ih₂ m n h.2⟩
  | proj sn i b ih => intro m n h; simp only [liftLooseBVars, looseBVarsBounded] at h ⊢; exact ih m n h
  | _ => intro m n _; rfl

/-- A value that is used is bounded as the instance is. -/
theorem bounded_value {vs : List Expr} {i : Nat} {v : Expr} (hv : vs[i]? = some v) :
    ∀ (e : Expr) (c n : Nat), e.hasLooseBVar (c + i) = true →
      (e.instantiateLift vs c).looseBVarsBounded (c + n) = true → v.looseBVarsBounded n = true := by
  obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp hv
  intro e
  induction e with
  | bvar m =>
    intro c n h hb
    simp only [hasLooseBVar, beq_iff_eq] at h
    subst h
    rw [instantiateLift, ite_eq_right (by omega), dite_eq_left (by omega)] at hb
    have he : c + i - c = i := by omega
    simp only [he, hv] at hb
    have := bounded_of_lift v 0 n (by rwa [Nat.zero_add])
    rwa [Nat.zero_add] at this
  | lam t b ih₁ ih₂ | forallE t b ih₁ ih₂ =>
    intro c n h hb
    simp only [hasLooseBVar, Bool.or_eq_true] at h
    simp only [instantiateLift, looseBVarsBounded, Bool.and_eq_true] at hb
    exact h.elim (fun h => ih₁ c n h hb.1)
      fun h => ih₂ (c + 1) n (by rwa [show c + 1 + i = c + i + 1 by omega])
        (by rw [show c + 1 + n = c + n + 1 by omega]; exact hb.2)
  | letE t v b ih₁ ih₂ ih₃ =>
    intro c n h hb
    simp only [hasLooseBVar, Bool.or_eq_true] at h
    simp only [instantiateLift, looseBVarsBounded, Bool.and_eq_true] at hb
    exact h.elim (fun h => h.elim (fun h => ih₁ c n h hb.1.1) fun h => ih₂ c n h hb.1.2)
      fun h => ih₃ (c + 1) n (by rwa [show c + 1 + i = c + i + 1 by omega])
        (by rw [show c + 1 + n = c + n + 1 by omega]; exact hb.2)
  | app f a ih₁ ih₂ =>
    intro c n h hb
    simp only [hasLooseBVar, Bool.or_eq_true] at h
    simp only [instantiateLift, looseBVarsBounded, Bool.and_eq_true] at hb
    exact h.elim (fun h => ih₁ c n h hb.1) fun h => ih₂ c n h hb.2
  | proj sn m b ih =>
    intro c n h hb
    simp only [hasLooseBVar] at h
    simp only [instantiateLift, looseBVarsBounded] at hb
    exact ih c n h hb
  | _ => intro c n h; simp [hasLooseBVar] at h

theorem hasLooseBVar_mkAppN {j : Nat} : ∀ {args : List Expr} {f : Expr},
    (mkAppN f args).hasLooseBVar j = true ↔
      f.hasLooseBVar j = true ∨ ∃ a ∈ args, a.hasLooseBVar j = true
  | [], f => by simp [mkAppN]
  | a :: args, f => by
    rw [mkAppN, hasLooseBVar_mkAppN]; simp [hasLooseBVar, or_assoc]

end ConLeche.Expr
