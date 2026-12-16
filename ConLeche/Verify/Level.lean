module

public import ConLeche.Kernel.Level

public section

/-!
# Soundness and completeness of the level operations

Levels are given semantics by evaluation into `Nat` under an assignment of
the parameters (`Level.eval`).  The results proved here:

* `eval_subst`: substitution is evaluation at the substituted assignment.
* `leq_iff`: `leq l r = true ↔ ∀ φ, eval φ l ≤ eval φ r`.
* `isEquiv_iff`: `isEquiv l r = true ↔ ∀ φ, eval φ l = eval φ r`, and
  `isEquivList_iff` pointwise.

Both directions hold: the comparison is complete (task #677).
-/

namespace ConLeche.Level

/-- The assignment corresponding to a parameter substitution. -/
@[expose] def substFn (φ : Name → Nat) : List Name → List Level → Name → Nat
  | k :: ks, v :: vs, n => if k = n then eval φ v else substFn φ ks vs n
  | _, _, n => φ n

theorem eval_subst_go (φ : Name → Nat) (ks : List Name) (vs : List Level) (n : Name) :
    eval φ (subst.go ks vs n) = substFn φ ks vs n := by
  fun_induction subst.go with grind [eval, substFn]

theorem eval_subst (φ : Name → Nat) (ks : List Name) (vs : List Level) (l : Level) :
    eval φ (subst ks vs l) = eval (substFn φ ks vs) l := by
  fun_induction subst with grind [eval, eval_subst_go]

/-! ## The guarded normal form (task #677)

`normAux` is exact (`evalNorm_normAux`), a domination is sound
(`Guarded.le_sound`), and pieces of a normal form that is bounded by
another at every assignment are each dominated (`normLe_complete`):
for a constant piece `k` at guard `g`, the assignment that is `1` on
`g` and `0` elsewhere; for a parameter piece `x + k`, the same with `x`
raised above every constant and offset of the other side.  Following
the separation theorem of Géran, "A Canonical Form for Universe Levels
in Impredicative Type Theory", in the form Lean4Lean (Mario Carneiro,
`Lean4Lean/Verify/Level.lean`, `NormLevel.separation`) proves it. -/

/-- The value of a piece. -/
def Guarded.eval (φ : Name → Nat) : Guarded → Nat
  | .const g k => if ∀ z ∈ g, φ z ≠ 0 then k else 0
  | .var g x k => if φ x ≠ 0 ∧ ∀ z ∈ g, φ z ≠ 0 then φ x + k else 0

/-- The value of a normal form: the maximum of its pieces. -/
def evalNorm (φ : Name → Nat) : List Guarded → Nat
  | [] => 0
  | t :: ts => Max.max (t.eval φ) (evalNorm φ ts)

theorem subsetNames_iff {a b : List Name} : subsetNames a b = true ↔ ∀ z ∈ a, z ∈ b := by
  simp [subsetNames]

theorem evalNorm_addConst (φ : Name → Nat) (g : List Name) (k : Nat) (acc : List Guarded) :
    evalNorm φ (addConst g k acc)
      = Max.max (evalNorm φ acc) (if ∀ z ∈ g, φ z ≠ 0 then k else 0) := by
  unfold addConst
  split
  · subst_vars; split <;> simp
  · simp only [evalNorm, Guarded.eval]; omega

theorem guard_addGuard (φ : Name → Nat) (x : Name) (g : List Name) :
    (∀ z ∈ addGuard x g, φ z ≠ 0) ↔ φ x ≠ 0 ∧ ∀ z ∈ g, φ z ≠ 0 := by
  unfold addGuard
  split
  · next h =>
    have hx : x ∈ g := by simpa using h
    exact ⟨fun H => ⟨H x hx, H⟩, fun H => H.2⟩
  · simp

/-- `normAux` adds exactly `l + k` at its guard. -/
theorem evalNorm_normAux (φ : Name → Nat) (l : Level) (g : List Name) (k : Nat)
    (acc : List Guarded) :
    evalNorm φ (normAux l g k acc)
      = Max.max (evalNorm φ acc) (if ∀ z ∈ g, φ z ≠ 0 then eval φ l + k else 0) := by
  fun_induction normAux l g k acc <;>
    simp only [evalNorm, Guarded.eval, evalNorm_addConst, eval, guard_addGuard, *] <;> grind

theorem evalNorm_norm (φ : Name → Nat) (l : Level) : evalNorm φ (norm l) = eval φ l := by
  simp [norm, evalNorm_normAux, evalNorm]

/-- A domination is sound. -/
theorem Guarded.le_sound {t t' : Guarded} (h : t.le t' = true) (φ : Name → Nat) :
    t.eval φ ≤ t'.eval φ := by
  cases t <;> cases t' <;>
    simp only [Guarded.le, Bool.and_eq_true, decide_eq_true_eq, subsetNames_iff,
      List.contains_iff_mem, List.mem_cons, beq_iff_eq, Bool.false_eq_true] at h <;>
    simp only [Guarded.eval]
  · obtain ⟨hk, hs⟩ := h
    split <;> split <;> grind
  · obtain ⟨⟨hk, hy⟩, hs⟩ := h
    split <;> split <;> grind
  · obtain ⟨⟨rfl, hk⟩, hs⟩ := h
    split <;> split <;> grind

theorem le_evalNorm_of_mem {t : Guarded} {ts : List Guarded} (h : t ∈ ts) (φ : Name → Nat) :
    t.eval φ ≤ evalNorm φ ts := by
  induction ts with
  | nil => cases h
  | cons t' ts ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [evalNorm]; omega
    · have := ih h; simp only [evalNorm]; omega

theorem exists_le_of_le_evalNorm {n : Nat} {φ : Name → Nat} :
    ∀ {ts : List Guarded}, 0 < n → n ≤ evalNorm φ ts → ∃ t ∈ ts, n ≤ t.eval φ
  | [], h0, h => by simp [evalNorm] at h; omega
  | t :: ts, h0, h => by
    simp only [evalNorm] at h
    by_cases ht : n ≤ t.eval φ
    · exact ⟨t, List.mem_cons_self, ht⟩
    · obtain ⟨t', h', hle⟩ := exists_le_of_le_evalNorm (φ := φ) (ts := ts) h0 (by omega)
      exact ⟨t', List.mem_cons_of_mem _ h', hle⟩

theorem normLe_sound {a b : List Guarded} (h : normLe a b = true) (φ : Name → Nat) :
    evalNorm φ a ≤ evalNorm φ b := by
  induction a with
  | nil => simp [evalNorm]
  | cons t a ih =>
    simp only [normLe, List.all_cons, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨t', ht', hle⟩, hrest⟩ := h
    have := Guarded.le_sound hle φ
    have := le_evalNorm_of_mem ht' φ
    have := ih hrest
    simp only [evalNorm]; omega

/-- The largest constant or offset of a normal form. -/
def bound : List Guarded → Nat
  | [] => 0
  | .const _ k :: ts => Max.max k (bound ts)
  | .var _ _ k :: ts => Max.max k (bound ts)

theorem le_bound_const {g : List Name} {k : Nat} {ts : List Guarded}
    (h : Guarded.const g k ∈ ts) : k ≤ bound ts := by
  induction ts with
  | nil => cases h
  | cons t ts ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [bound]; omega
    · have := ih h; cases t <;> simp only [bound] <;> omega

theorem le_bound_var {g : List Name} {x : Name} {k : Nat} {ts : List Guarded}
    (h : Guarded.var g x k ∈ ts) : k ≤ bound ts := by
  induction ts with
  | nil => cases h
  | cons t ts ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [bound]; omega
    · have := ih h; cases t <;> simp only [bound] <;> omega

/-- The normal form has no constant piece `0`. -/
def NoZero (ts : List Guarded) : Prop := ∀ g, Guarded.const g 0 ∉ ts

theorem NoZero.addConst {g : List Name} {k : Nat} {acc : List Guarded} (h : NoZero acc) :
    NoZero (addConst g k acc) := by
  intro g' hm
  unfold Level.addConst at hm
  split at hm
  · exact h g' hm
  · rcases List.mem_cons.mp hm with he | hm
    · cases he; omega
    · exact h g' hm

theorem noZero_normAux (l : Level) (g : List Name) (k : Nat) (acc : List Guarded)
    (h : NoZero acc) : NoZero (normAux l g k acc) := by
  fun_induction normAux l g k acc with
  | case1 => exact h.addConst
  | case2 _ _ _ _ ih => exact ih h
  | case3 _ _ _ _ _ ihu ihv => exact ihv (ihu h)
  | case4 x g k acc =>
    intro g' hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
    · exact h.addConst g' hm
  | case5 => exact h.addConst
  | case6 _ _ _ _ _ ihu ihv => exact ihv (ihu h)
  | case7 _ _ _ _ _ _ ih1 ih2 => exact ih2 (ih1 h)
  | case8 _ _ _ _ _ _ ih1 ih2 => exact ih2 (ih1 h)
  | case9 u x g k acc ih =>
    refine ih ?_
    intro g' hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
    · exact h.addConst g' hm

theorem noZero_norm (l : Level) : NoZero (norm l) :=
  noZero_normAux l [] 0 [] (fun _ h => nomatch h)

/-- Separation: a piece bounded by a normal form at every assignment is
dominated by one of its pieces. -/
theorem Guarded.exists_le {t : Guarded} (ht : ∀ g, t ≠ .const g 0) {b : List Guarded}
    (h : ∀ φ, t.eval φ ≤ evalNorm φ b) : ∃ t' ∈ b, t.le t' = true := by
  match t with
  | .const g k =>
    have hk : k ≠ 0 := fun e => ht g (by rw [e])
    let φ : Name → Nat := fun z => if z ∈ g then 1 else 0
    have hg : ∀ z ∈ g, φ z ≠ 0 := fun z hz => by simp [φ, hz]
    have h1 : k ≤ evalNorm φ b := by
      have := h φ; simp only [Guarded.eval, ite_eq_left hg] at this; exact this
    obtain ⟨t', ht', hle⟩ := exists_le_of_le_evalNorm (by omega) h1
    refine ⟨t', ht', ?_⟩
    have hsub : ∀ {h' : List Name}, (∀ z ∈ h', φ z ≠ 0) → ∀ z ∈ h', z ∈ g := by
      intro h' H z hz; have := H z hz; simp only [φ] at this; split at this <;> simp_all
    match t' with
    | .const h' m =>
      simp only [Guarded.eval] at hle
      split at hle
      · next H =>
        simp only [Guarded.le, Bool.and_eq_true, decide_eq_true_eq, subsetNames_iff]
        exact ⟨hle, hsub H⟩
      · omega
    | .var h' y m =>
      simp only [Guarded.eval] at hle
      split at hle
      · next H =>
        have hy : y ∈ g := hsub (h' := [y]) (by simpa using H.1) y (by simp)
        have hφy : φ y = 1 := by simp [φ, hy]
        simp only [Guarded.le, Bool.and_eq_true, decide_eq_true_eq, subsetNames_iff,
          List.contains_iff_mem]
        exact ⟨⟨by omega, hy⟩, hsub H.2⟩
      · omega
  | .var g x k =>
    let N := bound b + 2
    let φ : Name → Nat := fun z => if z = x then N else if z ∈ g then 1 else 0
    have hx : φ x = N := by simp [φ]
    have hg : ∀ z ∈ g, φ z ≠ 0 := fun z hz => by simp only [φ]; split <;> simp_all [N]
    have h1 : N + k ≤ evalNorm φ b := by
      have := h φ
      simp only [Guarded.eval, hx] at this
      rw [ite_eq_left ⟨by simp [N], hg⟩] at this; exact this
    obtain ⟨t', ht', hle⟩ := exists_le_of_le_evalNorm (by omega) h1
    refine ⟨t', ht', ?_⟩
    have hsub : ∀ {h' : List Name}, (∀ z ∈ h', φ z ≠ 0) → ∀ z ∈ h', z = x ∨ z ∈ g := by
      intro h' H z hz; have := H z hz; simp only [φ] at this
      split at this
      · exact .inl ‹_›
      · split at this <;> simp_all
    match t' with
    | .const h' m =>
      have := le_bound_const ht'
      simp only [Guarded.eval] at hle
      split at hle <;> omega
    | .var h' y m =>
      have hm := le_bound_var ht'
      simp only [Guarded.eval] at hle
      split at hle
      · next H =>
        by_cases hyx : y = x
        · subst hyx
          simp only [Guarded.le, Bool.and_eq_true, decide_eq_true_eq, subsetNames_iff,
            beq_self_eq_true, true_and, List.mem_cons]
          exact ⟨by omega, hsub H.2⟩
        · have : φ y ≤ 1 := by simp only [φ, ite_eq_right hyx]; split <;> omega
          omega
      · omega

theorem normLe_complete {a b : List Guarded} (ha : NoZero a)
    (h : ∀ φ, evalNorm φ a ≤ evalNorm φ b) : normLe a b = true := by
  simp only [normLe, List.all_eq_true, List.any_eq_true]
  intro t hta
  exact Guarded.exists_le (fun g e => ha g (e ▸ hta))
    (fun φ => Nat.le_trans (le_evalNorm_of_mem hta φ) (h φ))

/-- **Completeness and soundness of `leq`.** -/
theorem leq_iff {l r : Level} : leq l r = true ↔ ∀ φ, eval φ l ≤ eval φ r := by
  constructor
  · intro h φ
    simp only [leq, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [eq_of_beq h]; exact Nat.le_refl _
    · have := normLe_sound h φ; rwa [evalNorm_norm, evalNorm_norm] at this
  · intro h
    simp only [leq, Bool.or_eq_true]
    exact .inr (normLe_complete (noZero_norm l) fun φ => by
      rw [evalNorm_norm, evalNorm_norm]; exact h φ)

theorem leq_sound {l r : Level} (h : leq l r = true) : ∀ φ, eval φ l ≤ eval φ r :=
  leq_iff.mp h

/-- **Completeness and soundness of `isEquiv`.** -/
theorem isEquiv_iff {l r : Level} : isEquiv l r = true ↔ ∀ φ, eval φ l = eval φ r := by
  have key : (normLe (norm l) (norm r) && normLe (norm r) (norm l)) = true
      ↔ ∀ φ, eval φ l = eval φ r := by
    rw [Bool.and_eq_true]
    constructor
    · intro ⟨h1, h2⟩ φ
      have := normLe_sound h1 φ; have := normLe_sound h2 φ
      rw [evalNorm_norm, evalNorm_norm] at *; omega
    · intro h
      refine ⟨normLe_complete (noZero_norm l) fun φ => ?_,
        normLe_complete (noZero_norm r) fun φ => ?_⟩ <;>
        simp [evalNorm_norm, h φ]
  simp only [isEquiv, Bool.or_eq_true, key]
  constructor
  · rintro (h | h)
    · intro φ; rw [eq_of_beq h]
    · exact h
  · exact .inr

theorem isEquiv_sound {l r : Level} (h : isEquiv l r = true) : ∀ φ, eval φ l = eval φ r :=
  isEquiv_iff.mp h

/-- Syntactically equal levels are equivalent. -/
theorem isEquiv_of_beq {l r : Level} (h : (l == r) = true) : isEquiv l r = true := by
  simp [isEquiv, h]

/-- Pointwise evaluation equality of two level lists. -/
def EvalEqList (φ : Name → Nat) : List Level → List Level → Prop
  | [], [] => True
  | u :: us, v :: vs => eval φ u = eval φ v ∧ EvalEqList φ us vs
  | _, _ => False

/-- **Completeness and soundness of `isEquivList`.** -/
theorem isEquivList_iff : ∀ {us vs : List Level},
    isEquivList us vs = true ↔ ∀ φ, EvalEqList φ us vs
  | [], [] => by simp [isEquivList, EvalEqList]
  | u :: us, v :: vs => by
    simp only [isEquivList, Bool.and_eq_true, isEquiv_iff, isEquivList_iff, EvalEqList]
    exact ⟨fun ⟨h1, h2⟩ φ => ⟨h1 φ, h2 φ⟩, fun h => ⟨fun φ => (h φ).1, fun φ => (h φ).2⟩⟩
  | [], _ :: _ => by simp [isEquivList, EvalEqList]
  | _ :: _, [] => by simp [isEquivList, EvalEqList]

theorem isEquivList_sound {us vs : List Level} (h : isEquivList us vs = true) :
    ∀ φ, EvalEqList φ us vs :=
  isEquivList_iff.mp h

/-- Pointwise-equivalent substitutions induce the same assignment. -/
theorem substFn_congr {φ : Name → Nat} : ∀ {ks : List Name} {us vs : List Level},
    EvalEqList φ us vs → substFn φ ks us = substFn φ ks vs := by
  intro ks
  induction ks with
  | nil => intro us vs _; funext n; cases us <;> cases vs <;> simp [substFn]
  | cons k ks ih =>
    intro us vs h
    cases us with
    | nil =>
      cases vs with
      | nil => rfl
      | cons v vs => exact absurd h (by simp [EvalEqList])
    | cons u us =>
      cases vs with
      | nil => exact absurd h (by simp [EvalEqList])
      | cons v vs =>
        obtain ⟨hu, hrest⟩ : eval φ u = eval φ v ∧ EvalEqList φ us vs := h
        funext n
        simp only [substFn]
        split
        · exact hu
        · exact congrFun (ih hrest) n

/-- Evaluation reads the assignment only at the level's parameters. -/
theorem eval_ext {ps : List Name} : ∀ {u : Level}, u.allParamsDefined ps = true →
    ∀ {φ₁ φ₂ : Name → Nat}, (∀ p ∈ ps, φ₁ p = φ₂ p) → eval φ₁ u = eval φ₂ u := by
  intro u
  induction u with
  | zero => intro _ _ _ _; rfl
  | succ v ih => intro h φ₁ φ₂ hφ; simp only [eval, ih h hφ]
  | max a b iha ihb =>
    intro h φ₁ φ₂ hφ
    simp only [allParamsDefined, Bool.and_eq_true] at h
    simp only [eval, iha h.1 hφ, ihb h.2 hφ]
  | imax a b iha ihb =>
    intro h φ₁ φ₂ hφ
    simp only [allParamsDefined, Bool.and_eq_true] at h
    simp only [eval, iha h.1 hφ, ihb h.2 hφ]
  | param n =>
    intro h φ₁ φ₂ hφ
    exact hφ n (by simpa [allParamsDefined] using h)

/-- Substituting pre-substituted levels agrees with composing assignments,
at the substituted parameters. -/
theorem substFn_map_subst {φ : Name → Nat} {ks : List Name} {vs : List Level} :
    ∀ {ks' : List Name} {ws : List Level} {p : Name},
      ws.length = ks'.length → p ∈ ks' →
      substFn φ ks' (ws.map (subst ks vs)) p = substFn (substFn φ ks vs) ks' ws p := by
  intro ks'
  induction ks' with
  | nil => intro ws p _ hp; simp at hp
  | cons k ks' ih =>
    intro ws p hal hp
    cases ws with
    | nil => simp at hal
    | cons w ws =>
      simp only [List.map, substFn]
      split
      · exact eval_subst φ ks vs w
      · next hne =>
        refine ih (by simpa using hal) ?_
        rcases List.mem_cons.mp hp with rfl | h
        · exact absurd rfl hne
        · exact h

/-- Substituting a parameter list for itself is the identity assignment. -/
theorem substFn_map_param {φ : Name → Nat} :
    ∀ {ks : List Name} {p : Name}, substFn φ ks (ks.map .param) p = φ p := by
  intro ks
  induction ks with
  | nil => intro p; rfl
  | cons k ks ih =>
    intro p
    simp only [List.map, substFn]
    split
    · next h => rw [← h]; rfl
    · exact ih

/-- `substFn` only reads the assignment through the substituted levels'
parameters (given membership and alignment). -/
theorem substFn_ext {φ₁ φ₂ : Name → Nat} {ps : List Name}
    (hφ : ∀ p ∈ ps, φ₁ p = φ₂ p) :
    ∀ {ks' : List Name} {ws : List Level},
      (∀ u ∈ ws, u.allParamsDefined ps = true) → ws.length = ks'.length →
      ∀ p ∈ ks', substFn φ₁ ks' ws p = substFn φ₂ ks' ws p := by
  intro ks'
  induction ks' with
  | nil => intro ws _ _ p hp; simp at hp
  | cons k ks' ih =>
    intro ws hws hal p hp
    cases ws with
    | nil => simp at hal
    | cons w ws =>
      simp only [substFn]
      split
      · exact eval_ext (hws w (by simp)) hφ
      · next hne =>
        refine ih (fun u hu => hws u (by simp [hu])) (by simpa using hal) p ?_
        rcases List.mem_cons.mp hp with rfl | h
        · exact absurd rfl hne
        · exact h


/-! ## Substitution under pointwise-equal evaluations

The fact the same-head spine short-circuits need, and a statement
about levels alone. -/

/-- Level lists with pointwise equal evaluations are indistinguishable
to a substitution.  The checker compares levels with `Level.isEquiv`,
which is sound for `eval` and nothing stronger, so this is exactly the
form the spine short-circuit's soundness needs. -/
theorem substFn_of_evalEqList {φ : Name → Nat} :
    ∀ (ks : List Name) {us us' : List Level}, EvalEqList φ us us' →
      ∀ p, substFn φ ks us p = substFn φ ks us' p := by
  intro ks
  induction ks with
  | nil =>
    intro us us' h p
    cases us <;> cases us' <;> simp [substFn] <;> exact nomatch h
  | cons k ks ih =>
    intro us us' h p
    cases us with
    | nil => cases us' with
      | nil => rfl
      | cons _ _ => exact nomatch h
    | cons u uss => cases us' with
      | nil => exact nomatch h
      | cons u' uss' =>
        obtain ⟨h1, h2⟩ := h
        simp only [substFn]
        split
        · exact h1
        · exact ih h2 p

/-- A declaration read at its *own* level parameters is read at the
ambient assignment.  Every basis constant's type mentions its siblings
this way. -/
theorem substFn_param_self (φ : Name → Nat) :
    ∀ (ks : List Name), Level.substFn φ ks (ks.map Level.param) = φ := by
  intro ks
  induction ks with
  | nil => funext n; rfl
  | cons k ks ih =>
    funext n
    by_cases h : k = n
    · subst h; simp [Level.substFn, Level.eval]
    · simp only [List.map_cons, Level.substFn, ite_eq_right h]
      exact congrFun ih n

end ConLeche.Level
