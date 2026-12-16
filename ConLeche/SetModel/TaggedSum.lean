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

    sumSetL w fs  = sigmaSet w ω (finFibre fs) _
    sumSet w n f  = sigmaSet w ω (boundFibre n f) _
    inj i a       = spair (vnat i) a

`finFibre fs` is the first-order finite-list tag fibre over `ω`:
`fs[i]` at `vnat i` for `i < fs.length`, and `empty` everywhere else —
including at any non-standard element of `ω`.  `boundFibre n f` wraps
`finFibre` on `f 0, …, f (n - 1)`.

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
/-- Auxiliary indexed list lookup over numerals starting at `n`. -/
noncomputable def finFibreFrom (n : Nat) : List V → V → V
  | [], _ => empty
  | a :: rest, k => if k = vnat n then a else finFibreFrom (n + 1) rest k

/-- Finite-list tag fibre over `ω`: `fs[i]` at `vnat i` for `i < fs.length`,
and `empty` everywhere else (including all non-standard members of `ω`). -/
noncomputable def finFibre (fs : List V) (k : V) : V :=
  finFibreFrom 0 fs k

theorem finFibreFrom_vnat_lt : ∀ (n : Nat) (fs : List V) (i : Nat) (hi : i < fs.length),
    finFibreFrom n fs (vnat (n + i)) = fs[i]
  | _, [], _, hi => absurd hi (Nat.not_lt_zero _)
  | n, a :: _, 0, _ => by
    unfold finFibreFrom
    simp
  | n, a :: rest, i + 1, hi => by
    unfold finFibreFrom
    have hne : (vnat (n + (i + 1)) : V) ≠ vnat n := fun h => by
      have := vnat_inj h
      omega
    rw [ite_eq_right hne, show n + (i + 1) = (n + 1) + i from by omega]
    exact finFibreFrom_vnat_lt (n + 1) rest i (Nat.lt_of_succ_lt_succ hi)

theorem finFibre_vnat_lt (fs : List V) {i : Nat} (hi : i < fs.length) :
    finFibre fs (vnat i) = fs[i] := by
  simpa [finFibre] using finFibreFrom_vnat_lt 0 fs i hi

theorem finFibreFrom_cases : ∀ (n : Nat) (fs : List V) (k : V),
    (∃ i, ∃ (_ : i < fs.length), k = vnat (n + i) ∧ finFibreFrom n fs k = fs[i]) ∨
    ((∀ i, i < fs.length → k ≠ vnat (n + i)) ∧ finFibreFrom n fs k = empty)
  | _, [], _ => Or.inr ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩
  | n, a :: rest, k => by
    by_cases hk : k = vnat n
    · refine Or.inl ⟨0, Nat.zero_lt_succ _, by simpa using hk, ?_⟩
      unfold finFibreFrom
      exact ite_eq_left hk
    · have ih := finFibreFrom_cases (n + 1) rest k
      have hstep : finFibreFrom n (a :: rest) k = finFibreFrom (n + 1) rest k :=
        ite_eq_right hk
      rw [hstep]
      rcases ih with ⟨j, hj, hkj, hval⟩ | ⟨hno, hval⟩
      · refine Or.inl ⟨j + 1, Nat.succ_lt_succ hj, ?_, hval⟩
        rwa [show n + (j + 1) = (n + 1) + j from by omega]
      · refine Or.inr ⟨fun i hi => ?_, hval⟩
        cases i with
        | zero => simpa using hk
        | succ j =>
          rw [show n + (j + 1) = (n + 1) + j from by omega]
          exact hno j (Nat.lt_of_succ_lt_succ hi)

theorem finFibre_cases (fs : List V) (k : V) :
    (∃ i, ∃ (_ : i < fs.length), k = vnat i ∧ finFibre fs k = fs[i]) ∨
    ((∀ i, i < fs.length → k ≠ vnat i) ∧ finFibre fs k = empty) := by
  simpa [finFibre] using finFibreFrom_cases 0 fs k

theorem finFibre_empty_of_not_lt {fs : List V} {k : V}
    (h : ∀ i, i < fs.length → k ≠ vnat i) : finFibre fs k = empty := by
  rcases finFibre_cases fs k with ⟨i, hi, hki, _⟩ | ⟨_, hemp⟩
  · exact absurd hki (h i hi)
  · exact hemp

theorem finFibre_vnat_ge (fs : List V) {i : Nat} (hi : fs.length ≤ i) :
    finFibre fs (vnat i) = empty :=
  finFibre_empty_of_not_lt fun j hj h => by
    have := vnat_inj h
    omega

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.finFibreFrom_nil {p : Nat} (n : Nat)
    {K : (Fin p → V) → V} :
    DefFun p fun env => finFibreFrom n ([] : List V) (K env) :=
  DefFun.empty

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.finFibreFrom_cons {p : Nat} (n : Nat)
    {A : (Fin p → V) → V} {Rest : (Fin p → V) → List V} {K : (Fin p → V) → V}
    (hA : DefFun p A) (hR : DefFun p fun env => finFibreFrom (n + 1) (Rest env) (K env))
    (hK : DefFun p K) :
    DefFun p fun env => finFibreFrom n (A env :: Rest env) (K env) := by
  unfold finFibreFrom; fo_def

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.finFibreFrom_apply_list {p : Nat}
    (n : Nat) (fs : List ((Fin p → V) → V)) {K : (Fin p → V) → V}
    (hfs : ∀ f ∈ fs, DefFun p f) (hK : DefFun p K) :
    DefFun p fun env => finFibreFrom n (fs.map fun f => f env) (K env) := by
  induction fs generalizing n with
  | nil => exact DefFun.empty
  | cons f rest ih =>
    have hf := hfs f (.head _)
    have hrest := ih (n + 1) (fun g hg => hfs g (.tail _ hg))
    fo_def

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.finFibre_apply_list {p : Nat}
    (fs : List ((Fin p → V) → V)) {K : (Fin p → V) → V}
    (hfs : ∀ f ∈ fs, DefFun p f) (hK : DefFun p K) :
    DefFun p fun env => finFibre (fs.map fun f => f env) (K env) :=
  _root_.ConLeche.SetTheory.DefFun.finFibreFrom_apply_list 0 fs hfs hK

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.finFibreFrom_apply {p : Nat}
    (n : Nat) (fs : List V) {K : (Fin p → V) → V} (hK : DefFun p K) :
    DefFun p fun env => finFibreFrom n fs (K env) := by
  induction fs generalizing n with
  | nil => exact DefFun.empty
  | cons a rest ih =>
    have hrest := ih (n + 1)
    fo_def

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.finFibre_apply {p : Nat} (fs : List V)
    {K : (Fin p → V) → V} (hK : DefFun p K) :
    DefFun p fun env => finFibre fs (K env) :=
  _root_.ConLeche.SetTheory.DefFun.finFibreFrom_apply 0 fs hK

theorem defFun_finFibre (fs : List V) : DefFun 1 fun v => finFibre fs (v 0) := by
  fo_def

theorem hasSigmaPairs_finFibre (A : V) (fs : List V) : HasSigmaPairs A (finFibre fs) := by
  fo_def

theorem hasGraph_finFibre (A : V) (fs : List V) : HasGraph A (finFibre fs) := by
  fo_def

/-- Bounded tag fibre for `n` functions `f 0, …, f (n - 1)`, and `empty` elsewhere. -/
noncomputable def boundFibre (n : Nat) (f : Nat → V) (k : V) : V :=
  finFibre (List.ofFn fun i : Fin n => f i.val) k

theorem boundFibre_vnat_lt {n : Nat} (f : Nat → V) {i : Nat} (hi : i < n) :
    boundFibre n f (vnat i) = f i := by
  unfold boundFibre
  rw [finFibre_vnat_lt _ (by simp [hi]), List.getElem_ofFn]

theorem boundFibre_cases (n : Nat) (f : Nat → V) (k : V) :
    (∃ i, i < n ∧ k = vnat i ∧ boundFibre n f k = f i) ∨
    ((∀ i, i < n → k ≠ vnat i) ∧ boundFibre n f k = empty) := by
  unfold boundFibre
  rcases finFibre_cases (List.ofFn fun i : Fin n => f i.val) k with
    ⟨i, hi, hki, hval⟩ | ⟨hno, hemp⟩
  · simp only [List.length_ofFn] at hi
    rw [List.getElem_ofFn] at hval
    exact Or.inl ⟨i, hi, hki, hval⟩
  · refine Or.inr ⟨fun i hi => hno i (by simp [hi]), hemp⟩

theorem boundFibre_empty_of_not_lt {n : Nat} {f : Nat → V} {k : V}
    (h : ∀ i, i < n → k ≠ vnat i) : boundFibre n f k = empty := by
  rcases boundFibre_cases n f k with ⟨i, hi, hki, _⟩ | ⟨_, hemp⟩
  · exact absurd hki (h i hi)
  · exact hemp

theorem boundFibre_vnat_ge {n : Nat} (f : Nat → V) {i : Nat} (hi : n ≤ i) :
    boundFibre n f (vnat i) = empty :=
  boundFibre_empty_of_not_lt fun j hj h => by
    have := vnat_inj h
    omega

theorem boundFibre_congr {n : Nat} {f g : Nat → V} (h : ∀ i, i < n → f i = g i) (k : V) :
    boundFibre n f k = boundFibre n g k := by
  unfold boundFibre
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_ofFn] at h1
    simp only [List.getElem_ofFn]
    exact h i h1

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.boundFibre_apply {p : Nat} (n : Nat)
    {F : Nat → (Fin p → V) → V} {K : (Fin p → V) → V}
    (hF : ∀ i, i < n → DefFun p (F i)) (hK : DefFun p K) :
    DefFun p fun env => boundFibre n (fun i => F i env) (K env) := by
  have h := _root_.ConLeche.SetTheory.DefFun.finFibre_apply_list
    (List.ofFn fun i : Fin n => F i.val)
    (fun g hg => by
      obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_ofFn.mp hg
      exact hF i hi) hK
  refine h.congr fun env => ?_
  unfold boundFibre
  rw [List.map_ofFn]
  rfl

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.boundFibre_apply' {p : Nat} (n : Nat)
    {F : (Fin p → V) → Nat → V} {K : (Fin p → V) → V}
    (hF : ∀ i, i < n → DefFun p fun env => F env i) (hK : DefFun p K) :
    DefFun p fun env => boundFibre n (F env) (K env) :=
  _root_.ConLeche.SetTheory.DefFun.boundFibre_apply n (F := fun i env => F env i) hF hK

theorem defFun_boundFibre (n : Nat) (f : Nat → V) :
    DefFun 1 fun v => boundFibre n f (v 0) := by
  fo_def

theorem hasSigmaPairs_boundFibre (A : V) (n : Nat) (f : Nat → V) :
    HasSigmaPairs A (boundFibre n f) := by
  fo_def

theorem hasGraph_boundFibre (A : V) (n : Nat) (f : Nat → V) :
    HasGraph A (boundFibre n f) := by
  fo_def

/-- **The tagged sum carrier from a finite list of constructor towers.** -/
noncomputable def sumSetL (w : Nat) (fs : List V) : V :=
  sigmaSet w omega (finFibre fs)

/-- **The bounded tagged sum carrier** over `n` constructor towers `f 0, …, f (n - 1)`. -/
noncomputable def sumSet (w n : Nat) (f : Nat → V) : V :=
  sigmaSet w omega (boundFibre n f)

theorem sumSet_eq_sumSetL (w n : Nat) (f : Nat → V) :
    sumSet w n f = sumSetL w (List.ofFn fun i : Fin n => f i.val) := rfl

theorem sumSet_congr {w n : Nat} {f g : Nat → V} (h : ∀ i, i < n → f i = g i) :
    sumSet w n f = sumSet w n g := by
  unfold sumSet
  exact sigmaSet_congr fun k _ => boundFibre_congr h k

/-- **The injection** of constructor `i`. -/
noncomputable def inj (i : Nat) (a : V) : V := spair (vnat i) a

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.inj_apply {p : Nat} (i : Nat) {A : (Fin p → V) → V}
    (hA : DefFun p A) : DefFun p fun env => inj i (A env) := by
  unfold inj; fo_def

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.sumSetL_apply {p : Nat} (w : Nat)
    (fs : List ((Fin p → V) → V)) (hfs : ∀ f ∈ fs, DefFun p f) :
    DefFun p fun env => sumSetL w (fs.map fun f => f env) := by
  unfold sumSetL
  exact DefFun.sigmaSet_apply_curry w DefFun.omega_const
    ((_root_.ConLeche.SetTheory.DefFun.finFibre_apply_list (fs.map fun f w => f (ftail w))
      (fun g hg => by obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg; exact (hfs f hf).weaken)
      (DefFun.proj 0)).congr fun env => by simp [List.map_map, Function.comp_def])

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.sumSet_apply {p : Nat} (w n : Nat)
    {F : Nat → (Fin p → V) → V} (hF : ∀ i, i < n → DefFun p (F i)) :
    DefFun p fun env => sumSet w n (fun i => F i env) := by
  unfold sumSet; fo_def

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.sumSet_apply' {p : Nat} (w n : Nat)
    {F : (Fin p → V) → Nat → V} (hF : ∀ i, i < n → DefFun p fun env => F env i) :
    DefFun p fun env => sumSet w n (F env) :=
  _root_.ConLeche.SetTheory.DefFun.sumSet_apply w n (F := fun i env => F env i) hF

/-! ## Laws for `sumSetL` -/

/-- **Intro** (graph regime): the injection of a fitting payload is in `sumSetL`. -/
theorem inj_mem_sumSetL {w : Nat} (hw : w ≠ 0) {fs : List V} {i : Nat} (hi : i < fs.length)
    {a : V} (ha : a ∈ˢ fs[i]) : inj i a ∈ˢ sumSetL w fs := by
  unfold inj sumSetL
  refine spair_mem hw (vnat_mem_omega i) ?_
  rwa [finFibre_vnat_lt fs hi]

/-- **Intro** (squash regime): `sumSetL 0 fs` holds the point whenever some tower is inhabited. -/
theorem pt_mem_sumSetL_zero {fs : List V} {i : Nat} (hi : i < fs.length) {a : V}
    (ha : a ∈ˢ fs[i]) : (pt : V) ∈ˢ sumSetL 0 fs := by
  unfold sumSetL
  exact pt_mem_sigma (a := vnat i) (b := a) (vnat_mem_omega i)
    (by rwa [finFibre_vnat_lt fs hi])

/-- **Elim** (graph regime): every member of `sumSetL` is an injection of some `fs[i]`. -/
theorem sumSetL_elim {w : Nat} (hw : w ≠ 0) {fs : List V} {x : V}
    (hx : x ∈ˢ sumSetL w fs) : ∃ i, ∃ (_ : i < fs.length), ∃ a, a ∈ˢ fs[i] ∧ x = inj i a := by
  unfold sumSetL at hx
  obtain ⟨k, a, -, ha, -, hpos⟩ := mem_sigma_elim hx
  rcases finFibre_cases fs k with ⟨i, hi, rfl, hfib⟩ | ⟨_, hemp⟩
  · rw [hfib] at ha
    exact ⟨i, hi, a, ha, hpos hw⟩
  · rw [hemp] at ha
    exact absurd ha (not_mem_empty a)

/-- **Elim** (squash regime): a `w = 0` member is the point, and some `fs[i]` is inhabited. -/
theorem sumSetL_zero_elim {fs : List V} {x : V} (hx : x ∈ˢ sumSetL 0 fs) :
    x = pt ∧ ∃ i, ∃ (_ : i < fs.length), ∃ a, a ∈ˢ fs[i] := by
  unfold sumSetL at hx
  obtain ⟨k, a, -, ha, hz, -⟩ := mem_sigma_elim hx
  rcases finFibre_cases fs k with ⟨i, hi, rfl, hfib⟩ | ⟨_, hemp⟩
  · rw [hfib] at ha
    exact ⟨hz rfl, i, hi, a, ha⟩
  · rw [hemp] at ha
    exact absurd ha (not_mem_empty a)

/-- **Formation** (graph regime) for `sumSetL`. -/
theorem sumSetL_mem_univ {w : Nat} (hw : w ≠ 0) {fs : List V}
    (hf : ∀ a ∈ fs, a ∈ˢ (univ w : V)) : sumSetL w fs ∈ˢ (univ w : V) := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have hω : (omega : V) ∈ˢ univ (w' + 1) := omega_mem_univ_succ w'
  have h := sigma_mem_univ (u := w' + 1) (v := w' + 1) (B := finFibre fs)
    (hS := hasSigmaPairs_finFibre omega fs) hω
    (fun k _ => by
      rcases finFibre_cases fs k with ⟨i, hi, _, hfib⟩ | ⟨_, hemp⟩
      · rw [hfib]
        exact hf fs[i] (List.getElem_mem hi)
      · rw [hemp]
        exact empty_mem_univ (w' + 1))
  rwa [show Nat.max (w' + 1) (w' + 1) = w' + 1 from Nat.max_self _] at h

/-- **Formation** (squash regime), unconditional. -/
theorem sumSetL_zero_mem_univZero (fs : List V) : sumSetL 0 fs ∈ˢ (univZero : V) := by
  unfold sumSetL
  rw [sigmaSet_zero]
  exact truthVal_mem_univZero _

/-- Above `0` the list-tagged sum is strict. -/
theorem strict_sumSetL {w : Nat} (hw : w ≠ 0) (fs : List V) : Strict (sumSetL w fs) := by
  unfold sumSetL
  rw [sigmaSet_pos hw]
  exact strict_sigmaPairs

/-- A list-tagged sum is a type. -/
theorem IsTy_sumSetL (w : Nat) (fs : List V) : IsTy (sumSetL w fs) := by
  by_cases hw : w = 0
  · subst hw; exact Or.inl (sumSetL_zero_mem_univZero fs)
  · exact IsTy_of_strict (strict_sumSetL hw fs)

/-! ## Laws for `sumSet` -/

/-- **Intro** (graph regime): the injection of a fitting payload is in
the bounded carrier. -/
theorem inj_mem {w n : Nat} (hw : w ≠ 0) {f : Nat → V} {i : Nat} (hi : i < n) {a : V}
    (ha : a ∈ˢ f i) : inj i a ∈ˢ sumSet w n f := by
  unfold inj sumSet
  refine spair_mem hw (vnat_mem_omega i) ?_
  rwa [boundFibre_vnat_lt f hi]

/-- **Intro** (squash regime): the carrier at `w = 0` holds the point
whenever some constructor's tower is inhabited. -/
theorem pt_mem_sumSet_zero {n : Nat} {f : Nat → V} {i : Nat} (hi : i < n) {a : V}
    (ha : a ∈ˢ f i) : (pt : V) ∈ˢ sumSet 0 n f := by
  unfold sumSet
  exact pt_mem_sigma (a := vnat i) (b := a) (vnat_mem_omega i)
    (by rwa [boundFibre_vnat_lt f hi])

/-- **Elim** (graph regime): every carrier member is the injection of
a fitting payload below `n`. -/
theorem sumSet_elim {w n : Nat} (hw : w ≠ 0) {f : Nat → V} {x : V}
    (hx : x ∈ˢ sumSet w n f) : ∃ i a, i < n ∧ a ∈ˢ f i ∧ x = inj i a := by
  unfold sumSet at hx
  obtain ⟨k, a, -, ha, -, hpos⟩ := mem_sigma_elim hx
  rcases boundFibre_cases n f k with ⟨i, hi, rfl, hfib⟩ | ⟨_, hemp⟩
  · rw [hfib] at ha
    exact ⟨i, a, hi, ha, hpos hw⟩
  · rw [hemp] at ha
    exact absurd ha (not_mem_empty a)

/-- **Elim** (squash regime): a `w = 0` carrier member is the point,
and some constructor's tower below `n` is inhabited. -/
theorem sumSet_zero_elim {n : Nat} {f : Nat → V} {x : V} (hx : x ∈ˢ sumSet 0 n f) :
    x = pt ∧ ∃ i a, i < n ∧ a ∈ˢ f i := by
  unfold sumSet at hx
  obtain ⟨k, a, -, ha, hz, -⟩ := mem_sigma_elim hx
  rcases boundFibre_cases n f k with ⟨i, hi, rfl, hfib⟩ | ⟨_, hemp⟩
  · rw [hfib] at ha
    exact ⟨hz rfl, i, a, hi, ha⟩
  · rw [hemp] at ha
    exact absurd ha (not_mem_empty a)

/-- **Tag disjointness and injectivity**: equal injections have equal
tags and payloads. -/
theorem inj_inj {i j : Nat} {a b : V} (h : inj i a = inj j b) : i = j ∧ a = b := by
  unfold inj at h
  have h1 := congrArg sfst h
  have h2 := congrArg ssnd h
  rw [sfst_spair, sfst_spair] at h1
  rw [ssnd_spair, ssnd_spair] at h2
  exact ⟨vnat_inj h1, h2⟩

/-- **Formation** (graph regime): with every tower below `n` in `univ w`,
the carrier is too — the tag domain `ω` sits in every `univ w` above `0`,
and any non-standard `k ∈ˢ ω` evaluates to `empty ∈ˢ univ w`. -/
theorem sumSet_mem_univ {w n : Nat} (hw : w ≠ 0) {f : Nat → V}
    (hf : ∀ i, i < n → f i ∈ˢ (univ w : V)) : sumSet w n f ∈ˢ (univ w : V) := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have hω : (omega : V) ∈ˢ univ (w' + 1) := omega_mem_univ_succ w'
  have h := sigma_mem_univ (u := w' + 1) (v := w' + 1) (B := boundFibre n f)
    (hS := hasSigmaPairs_boundFibre omega n f) hω
    (fun k _ => by
      rcases boundFibre_cases n f k with ⟨i, hi, _, hfib⟩ | ⟨_, hemp⟩
      · rw [hfib]
        exact hf i hi
      · rw [hemp]
        exact empty_mem_univ (w' + 1))
  rwa [show Nat.max (w' + 1) (w' + 1) = w' + 1 from Nat.max_self _] at h

/-- **Formation** (squash regime), unconditional. -/
theorem sumSet_zero_mem_univZero (n : Nat) (f : Nat → V) :
    sumSet 0 n f ∈ˢ (univZero : V) := by
  unfold sumSet
  rw [sigmaSet_zero]
  exact truthVal_mem_univZero _

/-- Above `0` the carrier is strict: its members are pairs. -/
theorem strict_sumSet {w : Nat} (hw : w ≠ 0) (n : Nat) (f : Nat → V) :
    Strict (sumSet w n f) := by
  unfold sumSet
  rw [sigmaSet_pos hw]
  exact strict_sigmaPairs

/-- A tagged sum is a type: a truth value at squash, strict above. -/
theorem IsTy_sumSet (w n : Nat) (f : Nat → V) : IsTy (sumSet w n f) := by
  by_cases hw : w = 0
  · subst hw; exact Or.inl (sumSet_zero_mem_univZero n f)
  · exact IsTy_of_strict (strict_sumSet hw n f)

/-! ## The complete API (task NOTERM, L1) -/

/-- **Membership** in both regimes. -/
theorem mem_sumSet_iff {w n : Nat} {f : Nat → V} {x : V} :
    x ∈ˢ sumSet w n f ↔ (w = 0 ∧ x = pt ∧ ∃ i, i < n ∧ ∃ a, a ∈ˢ f i) ∨
      (w ≠ 0 ∧ ∃ i, i < n ∧ ∃ a, a ∈ˢ f i ∧ x = inj i a) := by
  by_cases hw : w = 0
  · subst hw
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨rfl, i, a, hi, ha⟩ := sumSet_zero_elim hx
      exact Or.inl ⟨rfl, rfl, i, hi, a, ha⟩
    · rintro (⟨-, rfl, i, hi, a, ha⟩ | ⟨h, -⟩)
      · exact pt_mem_sumSet_zero hi ha
      · exact absurd rfl h
  · refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨i, a, hi, ha, rfl⟩ := sumSet_elim hw hx
      exact Or.inr ⟨hw, i, hi, a, ha, rfl⟩
    · rintro (⟨h, -⟩ | ⟨-, i, hi, a, ha, rfl⟩)
      · exact absurd h hw
      · exact inj_mem hw hi ha

/-- **Level change above `0`**: the carrier reads its level through its regime only. -/
theorem sumSet_level {w w' : Nat} (hw : w ≠ 0) (hw' : w' ≠ 0) (n : Nat) (f : Nat → V) :
    sumSet w n f = sumSet w' n f := by
  unfold sumSet; rw [sigmaSet_pos hw, sigmaSet_pos hw']

/-- **Monotonicity** in the summands below `n`. -/
theorem sumSet_subset_mono {w n : Nat} {f f' : Nat → V} (h : ∀ i, i < n → f i ⊆ˢ f' i) :
    sumSet w n f ⊆ˢ sumSet w n f' := fun x hx => by
  rcases mem_sumSet_iff.mp hx with ⟨hw, rfl, i, hi, a, ha⟩ | ⟨hw, i, hi, a, ha, rfl⟩
  · rw [hw]; exact pt_mem_sumSet_zero hi (h i hi a ha)
  · exact inj_mem hw hi (h i hi a ha)

/-- An injection is a pair, never the point. -/
theorem inj_ne_pt (i : Nat) (a : V) : inj i a ≠ (pt : V) := fun h =>
  pt_ne_kpair _ _ (by unfold inj at h; rw [spair_eq_kpair] at h; exact h.symm)

/-- The tag and payload of an injection. -/
theorem sfst_inj (i : Nat) (a : V) : sfst (inj i a) = vnat i := sfst_spair _ _
theorem ssnd_inj (i : Nat) (a : V) : ssnd (inj i a) = a := ssnd_spair _ _

open Classical in
/-- **The case split on a tagged value**: branch `i` at the payload of `inj i a`, the point
off the injections. -/
noncomputable def caseV (fs : Nat → V → V) (x : V) : V :=
  if h : ∃ i a, x = inj i a then fs (Classical.choose h) (Classical.choose (Classical.choose_spec h))
  else pt

/-- **β for the case split.** -/
theorem caseV_inj (fs : Nat → V → V) (i : Nat) (a : V) : caseV fs (inj i a) = fs i a := by
  have hex : ∃ j b, inj i a = inj j b := ⟨i, a, rfl⟩
  unfold caseV
  rw [dite_eq_left hex]
  obtain ⟨h1, h2⟩ := inj_inj (Classical.choose_spec (Classical.choose_spec hex))
  rw [← h2]; exact congrArg (fs · a) h1.symm

/-- The case split off the injections is the point. -/
theorem caseV_of_not (fs : Nat → V → V) {x : V} (h : ¬ ∃ i a, x = inj i a) :
    caseV fs x = pt := by
  unfold caseV; rw [dite_eq_right h]

theorem caseV_pt (fs : Nat → V → V) : caseV fs (pt : V) = pt :=
  caseV_of_not fs fun ⟨i, a, h⟩ => inj_ne_pt i a h.symm

/-- **Typing of the case split**, above `0`: branch values in the motive at their
injections. -/
theorem caseV_mem {w n : Nat} (hw : w ≠ 0) {f : Nat → V} {fs : Nat → V → V} {B : V → V} {x : V}
    (hx : x ∈ˢ sumSet w n f) (hfs : ∀ i, i < n → ∀ a, a ∈ˢ f i → fs i a ∈ˢ B (inj i a)) :
    caseV fs x ∈ˢ B x := by
  obtain ⟨i, a, hi, ha, rfl⟩ := sumSet_elim hw hx
  rw [caseV_inj]; exact hfs i hi a ha

/-- The case split reads its branches on the summands only. -/
theorem caseV_congr {w n : Nat} (hw : w ≠ 0) {f : Nat → V} {fs fs' : Nat → V → V} {x : V}
    (hx : x ∈ˢ sumSet w n f) (h : ∀ i, i < n → ∀ a, a ∈ˢ f i → fs i a = fs' i a) :
    caseV fs x = caseV fs' x := by
  obtain ⟨i, a, hi, ha, rfl⟩ := sumSet_elim hw hx
  rw [caseV_inj, caseV_inj, h i hi a ha]

open Classical in
/-- Finite bounded case split over `0, …, n - 1`: `fs i (ssnd x)` when `x = inj i (ssnd x)`
for some `i < n`, and `pt` otherwise. First-order definable (`DefFun.caseVN_apply`) and agrees
with `caseV fs x` on injections with `i < n`. -/
noncomputable def caseVN : Nat → (Nat → V → V) → V → V
  | 0, _, _ => pt
  | n + 1, fs, x => if x = inj n (ssnd x) then fs n (ssnd x) else caseVN n fs x

theorem caseVN_inj : ∀ (n : Nat) (fs : Nat → V → V) {i : Nat}, i < n → ∀ (a : V),
    caseVN n fs (inj i a) = fs i a
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, fs, i, hi, a => by
    unfold caseVN
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · have hne : inj i a ≠ inj n (ssnd (inj i a)) := fun h => by
        have := (inj_inj h).1
        omega
      rw [ite_eq_right hne]
      exact caseVN_inj n fs hlt a
    · rw [ssnd_inj, ite_eq_left rfl]

theorem caseV_eq_caseVN {w n : Nat} (hw : w ≠ 0) {f : Nat → V} (fs : Nat → V → V) {x : V}
    (hx : x ∈ˢ sumSet w n f) : caseV fs x = caseVN n fs x := by
  obtain ⟨i, _, hi, _, rfl⟩ := sumSet_elim hw hx
  rw [caseV_inj, caseVN_inj n fs hi]

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.caseVN_apply {p : Nat} (n : Nat)
    {FS : Nat → (Fin (p + 1) → V) → V} {X : (Fin p → V) → V}
    (hFS : ∀ i, i < n → DefFun (p + 1) (FS i)) (hX : DefFun p X) :
    DefFun p fun env => caseVN n (fun i a => FS i (fcons a env)) (X env) := by
  induction n with
  | zero => exact DefFun.pt
  | succ n ih =>
    unfold caseVN
    have hFn : DefFun (p + 1) (FS n) := hFS n (Nat.lt_succ_self n)
    have hSn : DefFun p fun env => FS n (fcons (ssnd (X env)) env) :=
      DefFun.comp_fcons_curry (F := fun a env => FS n (fcons a env))
        (hFn.congr fun v => by rw [fcons_zero_ftail])
        (DefFun.ssnd_apply hX) DefFun.proj
    have hRec : DefFun p fun env => caseVN n (fun i a => FS i (fcons a env)) (X env) :=
      ih fun i hi => hFS i (Nat.lt_succ_of_lt hi)
    fo_def

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.caseVN_apply' {p : Nat} (n : Nat)
    {FS : (Fin p → V) → Nat → V → V} {X : (Fin p → V) → V}
    (hFS : ∀ i, i < n → DefFun (p + 1) fun v => FS (ftail v) i (v 0)) (hX : DefFun p X) :
    DefFun p fun env => caseVN n (FS env) (X env) :=
  (_root_.ConLeche.SetTheory.DefFun.caseVN_apply n (FS := fun i v => FS (ftail v) i (v 0)) hFS hX).congr
    fun _ => rfl

/-- **The injection at a level**: the point at `0`, the injection above (`injW`). -/
noncomputable def injAt (w i : Nat) (a : V) : V := if w = 0 then pt else inj i a

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.injAt_apply {p : Nat} (w i : Nat)
    {A : (Fin p → V) → V} (hA : DefFun p A) :
    DefFun p fun env => injAt w i (A env) := by
  unfold injAt
  by_cases hw : w = 0
  · simp only [hw, ↓reduceIte]; exact DefFun.pt
  · simp only [hw, ↓reduceIte]; exact DefFun.inj_apply i hA

theorem injAt_mem {w n : Nat} {f : Nat → V} {i : Nat} (hi : i < n) {a : V}
    (ha : a ∈ˢ f i) : injAt w i a ∈ˢ sumSet w n f := by
  unfold injAt
  split
  · next hw => subst hw; exact pt_mem_sumSet_zero hi ha
  · next hw => exact inj_mem hw hi ha

/-- A tagged sum is a strict type above `0`. -/
theorem IsTy_sumSet_strict {w : Nat} (hw : w ≠ 0) (n : Nat) (f : Nat → V) :
    Strict (sumSet w n f) ∧ IsTy (sumSet w n f) :=
  ⟨strict_sumSet hw n f, IsTy_sumSet w n f⟩

/-- **Formation** in both regimes: summands below `n` in `univ w`. -/
theorem sumSet_mem_univ' (w n : Nat) {f : Nat → V} (hf : ∀ i, i < n → f i ∈ˢ (univ w : V)) :
    sumSet w n f ∈ˢ (univ w : V) := by
  by_cases hw : w = 0
  · subst hw; rw [univ_zero]; exact sumSet_zero_mem_univZero n f
  · exact sumSet_mem_univ hw hf

/-! ## Degeneracy checks -/

/-- Zero constructors: the carrier is empty in the graph regime. -/
example {w : Nat} (hw : w ≠ 0) {x : V} (hx : x ∈ˢ sumSet w 0 (fun _ => (empty : V))) : False := by
  obtain ⟨i, _, hi, -⟩ := sumSet_elim hw hx
  exact Nat.not_lt_zero i hi

/-- Two constructors: the two injections are distinct. -/
example (a b : V) : inj 0 a ≠ inj 1 b := fun h => by
  have := (inj_inj h).1
  omega

end ConLeche.SetTheory.Tower
