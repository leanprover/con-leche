module

public import Std.Do.Triple.SpecLemmas
public import ConLeche.Cached.LoopSpec
import ConLeche.Verify.Cached.Grind
import ConLeche.Verify.LooseBVar
import Std.Data.HashMap.Lemmas

public section

/-!
# The parameters of a prefix

`prefixBVars` finds the loose bound variables of a prefix, and `renumber` numbers them as the
parameters: substituting them back gives the prefix again (`renumber_back`).
-/

namespace ConLeche.Cached

open ConLeche Expr

/-! ## The walk -/

abbrev VarsM := StateM (Std.HashMap (Expr × Nat) Unit × Std.HashMap Nat Unit)

/-- The visited nodes have their variables in the set. -/
@[expose] def VarsOK (m : Std.HashMap (Expr × Nat) Unit × Std.HashMap Nat Unit) : Prop :=
  ∀ (e : Expr) (d : Nat), m.1.contains (e, d) = true → ∀ j, e.hasLooseBVar (d + j) = true →
    m.2.contains j = true

/-- The walk of `e` at `d`: it keeps `VarsOK` and the set, and adds `e`'s variables, no others. -/
@[expose] def VarsStep (e : Expr) (d : Nat)
    (m m' : Std.HashMap (Expr × Nat) Unit × Std.HashMap Nat Unit) : Prop :=
  VarsOK m' ∧ (∀ j, m.2.contains j = true → m'.2.contains j = true) ∧
    (∀ j, e.hasLooseBVar (d + j) = true → m'.2.contains j = true) ∧
    ∀ j, m'.2.contains j = true → m.2.contains j = true ∨ e.hasLooseBVar (d + j) = true

/-- The cutoff and the visited test in front of a node's own walk. -/
theorem varsStep_enter {e : Expr} {d : Nat} {X : VarsM Unit}
    {m : Std.HashMap (Expr × Nat) Unit × Std.HashMap Nat Unit} (hm : VarsOK m)
    (hX : VarsStep e d m (X m).2) :
    VarsStep e d m ((if e.bvarB ≤ d then pure ()
      else get >>= fun s => if s.1.contains (e, d) = true then pure () else X : VarsM Unit) m).2 := by
  split
  · rename_i hc
    exact ⟨hm, fun _ h => h, fun j hj => by
      rw [Expr.hasLooseBVar_eq_false_of_bound _ _ (by rw [← Expr.bvarB_eq]; omega)] at hj
      exact absurd hj Bool.false_ne_true, fun _ h => .inl h⟩
  · show VarsStep e d m ((if m.1.contains (e, d) = true then pure () else X : VarsM Unit) m).2
    split
    · rename_i hv
      exact ⟨hm, fun _ h => h, hm e d hv, fun _ h => .inl h⟩
    · exact hX

/-- A visited node. -/
theorem VarsStep.visit {e : Expr} {d : Nat}
    {m m' : Std.HashMap (Expr × Nat) Unit × Std.HashMap Nat Unit} (h : VarsStep e d m m') :
    VarsStep e d m (m'.1.insert (e, d) (), m'.2) := by
  refine ⟨fun e' d' hv j hj => ?_, h.2.1, h.2.2⟩
  simp only [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hv
  rcases hv with ⟨rfl, rfl⟩ | hv
  · exact h.2.2.1 j hj
  · exact h.1 e' d' hv j hj

theorem looseBVarsGo_step : ∀ (e : Expr) (d : Nat)
    (m : Std.HashMap (Expr × Nat) Unit × Std.HashMap Nat Unit), VarsOK m →
    VarsStep e d m (looseBVarsGo e d m).2 := by
  intro e
  induction e with
  | bvar i =>
    intro d m hm
    rw [looseBVarsGo]
    by_cases hc : (Expr.bvar i).bvarB ≤ d
    · simp only [hc, ↓reduceIte]
      exact ⟨hm, fun _ h => h, fun j hj => by
        rw [Expr.hasLooseBVar_eq_false_of_bound _ _ (by rw [← Expr.bvarB_eq]; omega)] at hj
        exact absurd hj Bool.false_ne_true, fun _ h => .inl h⟩
    have hd : d ≤ i := by
      rw [Expr.bvarB_eq] at hc; simp only [Expr.bvarBound] at hc; omega
    refine varsStep_enter hm ?_
    show VarsStep _ d m (m.1, m.2.insert (i - d) ())
    refine ⟨fun e' d' hv j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · have := hm e' d' hv j hj
      simp [Std.HashMap.contains_insert, this]
    · simp [Std.HashMap.contains_insert, hj]
    · simp only [hasLooseBVar, beq_iff_eq] at hj
      simp [Std.HashMap.contains_insert]; left; omega
    · simp only [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq] at hj
      rcases hj with hj | hj
      · right; simp only [hasLooseBVar, beq_iff_eq]; omega
      · exact .inl hj
  | app f a ih₁ ih₂ =>
    intro d m hm
    rw [looseBVarsGo]
    refine varsStep_enter hm (VarsStep.visit (m' := (looseBVarsGo a d (looseBVarsGo f d m).2).2) ?_)
    have h₁ := ih₁ d m hm
    have h₂ := ih₂ d _ h₁.1
    refine ⟨h₂.1, fun j hj => h₂.2.1 j (h₁.2.1 j hj), fun j hj => ?_, fun j hj => ?_⟩
    · simp only [hasLooseBVar, Bool.or_eq_true] at hj
      exact hj.elim (fun h => h₂.2.1 j (h₁.2.2.1 j h)) (h₂.2.2.1 j)
    · simp only [hasLooseBVar, Bool.or_eq_true]
      rcases h₂.2.2.2 j hj with h | h
      · exact (h₁.2.2.2 j h).imp id .inl
      · exact .inr (.inr h)
  | lam t b ih₁ ih₂ | forallE t b ih₁ ih₂ =>
    intro d m hm
    rw [looseBVarsGo]
    refine varsStep_enter hm (VarsStep.visit (m' := (looseBVarsGo b (d + 1) (looseBVarsGo t d m).2).2) ?_)
    have h₁ := ih₁ d m hm
    have h₂ := ih₂ (d + 1) _ h₁.1
    refine ⟨h₂.1, fun j hj => h₂.2.1 j (h₁.2.1 j hj), fun j hj => ?_, fun j hj => ?_⟩
    · simp only [hasLooseBVar, Bool.or_eq_true] at hj
      exact hj.elim (fun h => h₂.2.1 j (h₁.2.2.1 j h))
        (fun h => h₂.2.2.1 j (by rwa [show d + 1 + j = d + j + 1 by omega]))
    · simp only [hasLooseBVar, Bool.or_eq_true]
      rcases h₂.2.2.2 j hj with h | h
      · exact (h₁.2.2.2 j h).imp id .inl
      · exact .inr (.inr (by rwa [show d + 1 + j = d + j + 1 by omega] at h))
  | letE t v b ih₁ ih₂ ih₃ =>
    intro d m hm
    rw [looseBVarsGo]
    refine varsStep_enter hm (VarsStep.visit
      (m' := (looseBVarsGo b (d + 1) (looseBVarsGo v d (looseBVarsGo t d m).2).2).2) ?_)
    have h₁ := ih₁ d m hm
    have h₂ := ih₂ d _ h₁.1
    have h₃ := ih₃ (d + 1) _ h₂.1
    refine ⟨h₃.1, fun j hj => h₃.2.1 j (h₂.2.1 j (h₁.2.1 j hj)), fun j hj => ?_, fun j hj => ?_⟩
    · simp only [hasLooseBVar, Bool.or_eq_true] at hj
      rcases hj with (h | h) | h
      · exact h₃.2.1 j (h₂.2.1 j (h₁.2.2.1 j h))
      · exact h₃.2.1 j (h₂.2.2.1 j h)
      · exact h₃.2.2.1 j (by rwa [show d + 1 + j = d + j + 1 by omega])
    · simp only [hasLooseBVar, Bool.or_eq_true]
      rcases h₃.2.2.2 j hj with h | h
      · rcases h₂.2.2.2 j h with h | h
        · exact (h₁.2.2.2 j h).imp id fun h => .inl (.inl h)
        · exact .inr (.inl (.inr h))
      · exact .inr (.inr (by rwa [show d + 1 + j = d + j + 1 by omega] at h))
  | proj sn i b ih =>
    intro d m hm
    rw [looseBVarsGo]
    refine varsStep_enter hm ?_
    have h := ih d m hm
    exact ⟨h.1, h.2.1, fun j hj => h.2.2.1 j (by simpa [hasLooseBVar] using hj),
      fun j hj => by simpa [hasLooseBVar] using h.2.2.2 j hj⟩
  | _ =>
    intro d m hm
    rw [looseBVarsGo.eq_def]
    exact varsStep_enter hm ⟨hm, fun _ h => h, fun j hj => by simp [hasLooseBVar] at hj,
      fun _ h => .inl h⟩

theorem prefixBVars_go : ∀ (pre : List Expr)
    (m : Std.HashMap (Expr × Nat) Unit × Std.HashMap Nat Unit), VarsOK m →
    let m' := ((pre.forM (looseBVarsGo · 0) : VarsM Unit) m).2
    VarsOK m' ∧ (∀ j, m.2.contains j = true → m'.2.contains j = true) ∧
      (∀ a ∈ pre, ∀ j, a.hasLooseBVar j = true → m'.2.contains j = true) ∧
      ∀ j, m'.2.contains j = true → m.2.contains j = true ∨ ∃ a ∈ pre, a.hasLooseBVar j = true
  | [], m, hm => ⟨hm, fun _ h => h, by simp, fun _ h => .inl h⟩
  | a :: pre, m, hm => by
    have h₁ := looseBVarsGo_step a 0 m hm
    have h₂ := prefixBVars_go pre _ h₁.1
    refine ⟨h₂.1, fun j hj => h₂.2.1 j (h₁.2.1 j hj), fun b hb j hj => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact h₂.2.1 j (h₁.2.2.1 j (by rwa [Nat.zero_add]))
      · exact h₂.2.2.1 b hb j hj
    · rcases h₂.2.2.2 j hj with h | ⟨b, hb, h⟩
      · rcases h₁.2.2.2 j h with h | h
        · exact .inl h
        · exact .inr ⟨a, .head _, by rwa [Nat.zero_add] at h⟩
      · exact .inr ⟨b, .tail _ hb, h⟩

theorem le_foldl_max {α : Type} (f : α → Nat) : ∀ (l : List α) (n : Nat),
    n ≤ l.foldl (fun n a => max n (f a)) n ∧ ∀ a ∈ l, f a ≤ l.foldl (fun n a => max n (f a)) n
  | [], n => ⟨Nat.le_refl _, by simp⟩
  | a :: l, n => by
    have h := le_foldl_max f l (max n (f a))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h.1, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Nat.le_trans (Nat.le_max_right _ _) h.1
    · exact h.2 b hb

/-- **`prefixBVars` has the loose variables of the prefix, each once.** -/
theorem prefixBVars_spec (pre : List Expr) : (prefixBVars pre).Nodup ∧
    (∀ a ∈ pre, ∀ j, a.hasLooseBVar j = true → j ∈ prefixBVars pre) ∧
    ∀ j ∈ prefixBVars pre, ∃ a ∈ pre, a.hasLooseBVar j = true := by
  have hb := (le_foldl_max Expr.bvarB pre 0).2
  unfold prefixBVars
  simp only
  split
  · rename_i h0
    refine ⟨List.nodup_nil, fun a ha j hj => ?_, by simp⟩
    have := hb a ha
    rw [Expr.hasLooseBVar_eq_false_of_bound _ _ (by rw [← Expr.bvarB_eq]; omega)] at hj
    exact nomatch hj
  · refine ⟨List.Pairwise.filter _ (List.pairwise_reverse.mpr (List.nodup_range.imp fun h => h.symm)), fun a ha j hj => ?_, fun j hj => ?_⟩
    rotate_left
    · have hc := (List.mem_filter.mp hj).2
      rcases (prefixBVars_go pre ({}, {}) (fun e d hv => by simp at hv)).2.2.2 j hc with h | h
      · simp at h
      · exact h
    have hgo := (prefixBVars_go pre ({}, {}) (fun e d hv => by simp at hv)).2.2.1 a ha j hj
    have hlt : j < a.bvarB := by
      apply Classical.byContradiction
      intro hn
      rw [Expr.hasLooseBVar_eq_false_of_bound _ _ (by rw [← Expr.bvarB_eq]; omega)] at hj
      exact nomatch hj
    refine List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_range.mpr ?_), hgo⟩
    exact Nat.lt_of_lt_of_le hlt (hb a ha)

/-! ## Renumbering -/

/-- A substitution of every loose variable for itself. -/
theorem instantiateLift_id {vs : List Expr} : ∀ (e : Expr) (d : Nat),
    (∀ j, e.hasLooseBVar (d + j) = true → vs[j]? = some (.bvar j)) → e.instantiateLift vs d = e := by
  intro e
  induction e with
  | bvar i =>
    intro d h
    rw [instantiateLift]
    split
    · rfl
    · have := h (i - d) (by simp [hasLooseBVar]; omega)
      obtain ⟨hl, hv⟩ := List.getElem?_eq_some_iff.mp this
      rw [dite_eq_left hl, hv, liftLooseBVars, ite_eq_left (Nat.zero_le _)]
      congr 1; omega
  | app f a ih₁ ih₂ =>
    intro d h; simp only [hasLooseBVar, Bool.or_eq_true] at h
    rw [instantiateLift, ih₁ d (fun j hj => h j (.inl hj)), ih₂ d (fun j hj => h j (.inr hj))]
  | lam t b ih₁ ih₂ | forallE t b ih₁ ih₂ =>
    intro d h; simp only [hasLooseBVar, Bool.or_eq_true] at h
    rw [instantiateLift, ih₁ d (fun j hj => h j (.inl hj)), ih₂ (d + 1)
      (fun j hj => h j (.inr (by rwa [show d + j + 1 = d + 1 + j by omega])))]
  | letE t v b ih₁ ih₂ ih₃ =>
    intro d h; simp only [hasLooseBVar, Bool.or_eq_true] at h
    rw [instantiateLift, ih₁ d (fun j hj => h j (.inl (.inl hj))),
      ih₂ d (fun j hj => h j (.inl (.inr hj))), ih₃ (d + 1)
      (fun j hj => h j (.inr (by rwa [show d + j + 1 = d + 1 + j by omega])))]
  | proj sn i b ih => intro d h; rw [instantiateLift, ih d (fun j hj => h j (by simpa [hasLooseBVar] using hj))]
  | _ => intro d _; rfl

/-- A term is bounded by what bounds its loose variables. -/
theorem bounded_of_loose {e : Expr} {n : Nat} (h : ∀ j, e.hasLooseBVar j = true → j < n) :
    e.looseBVarsBounded n = true := by
  have key : ∀ m, e.looseBVarsBounded (n + m) = true → e.looseBVarsBounded n = true := by
    intro m
    induction m with
    | zero => exact id
    | succ m ih =>
      intro hb
      refine ih (Expr.looseBVarsBounded_of_not_hasLooseBVar e hb ?_)
      cases hj : e.hasLooseBVar (n + m) with
      | false => rfl
      | true => have := h _ hj; omega
  exact key e.bvarBound (Expr.looseBVarsBounded_iff.mpr (Nat.le_add_left _ _))

theorem renumber_go : ∀ (ps : List Nat) (k q₀ : Nat) (vs : Array Expr), ps.Nodup →
    (∀ j ∈ ps, j < vs.size) →
    let ws := (ps.zipIdx q₀).foldl (fun vs (j, q) => vs.set! j (.mkBvar (k - 1 - q))) vs
    ws.size = vs.size ∧ (∀ (q j : Nat), ps[q]? = some j → ws[j]? = some (Expr.bvar (k - 1 - (q₀ + q)))) ∧
      ∀ j, j ∉ ps → ws[j]? = vs[j]?
  | [], k, q₀, vs, _, _ => ⟨rfl, by simp, by simp⟩
  | i :: ps, k, q₀, vs, hn, hlt => by
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    have ih := renumber_go ps k (q₀ + 1) (vs.set! i (.mkBvar (k - 1 - q₀))) hn
      (fun j hj => by simpa using hlt j (.tail _ hj))
    simp only [List.zipIdx_cons, List.foldl_cons]
    refine ⟨ih.1.trans (by simp), fun q j hq => ?_, fun j hj => ?_⟩
    · cases q with
      | zero =>
        obtain rfl := Option.some.inj hq
        rw [ih.2.2 i hi]
        have := hlt i (.head _)
        simp [this, Expr.mkBvar_eq]
      | succ q =>
        rw [ih.2.1 q j (by simpa using hq)]
        rw [show q₀ + 1 + q = q₀ + (q + 1) by omega]
    · simp only [List.mem_cons, not_or] at hj
      rw [ih.2.2 j hj.2]
      have : i ≠ j := fun h => hj.1 h.symm
      simp [this]

theorem renumber_get {ps : List Nat} (hn : ps.Nodup) {q j : Nat} (h : ps[q]? = some j) :
    (renumber ps)[j]? = some (.bvar (ps.length - 1 - q)) := by
  unfold renumber
  have hlt : ∀ j ∈ ps, j < (Array.replicate (ps.foldl max 0 + 1) (Expr.mkBvar 0)).size := fun j hj => by
    have := (le_foldl_max id ps 0).2 j hj
    simp only [id] at this
    rw [Array.size_replicate]
    exact Nat.lt_succ_of_le this
  have := (renumber_go ps ps.length 0 _ hn hlt).2.1 q j h
  simp only [Nat.zero_add] at this
  rw [Array.getElem?_toList]
  exact this

theorem set_foldl_all {P : Expr → Prop} {k : Nat} (hP : ∀ q, P (.mkBvar (k - 1 - q))) :
    ∀ (ps : List (Nat × Nat)) (vs : Array Expr), (∀ v ∈ vs.toList, P v) →
      ∀ v ∈ (ps.foldl (fun vs (j, q) => vs.set! j (.mkBvar (k - 1 - q))) vs).toList, P v
  | [], _, h => h
  | (j, q) :: ps, vs, h => set_foldl_all hP ps _ fun v hv => by
    simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at hv
    rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · exact h v hv
    · exact hP q

/-- The renumbered variables are variables, below the number of parameters if there are any. -/
theorem renumber_mem {ps : List Nat} {v : Expr} (h : v ∈ renumber ps) :
    ∃ n, v = .bvar n ∧ (ps ≠ [] → n < ps.length) := by
  refine set_foldl_all (P := fun v => ∃ n, v = .bvar n ∧ (ps ≠ [] → n < ps.length))
    (k := ps.length) (fun q => ⟨_, Expr.mkBvar_eq _, fun hn => ?_⟩) ps.zipIdx _ (fun v hv => ?_) v h
  · have := List.length_pos_iff.mpr hn; omega
  · simp only [Array.toList_replicate, List.mem_replicate] at hv
    exact ⟨0, by rw [hv.2, Expr.mkBvar_eq], fun hn => List.length_pos_iff.mpr hn⟩

/-- **The parameters, substituted back, give the prefix.** -/
theorem renumber_back {pre : List Expr} {a : Expr} (ha : a ∈ pre) :
    (a.instantiateLift (renumber (prefixBVars pre))).instantiateLift
      ((prefixBVars pre).map Expr.bvar).reverse = a := by
  obtain ⟨hn, hall, -⟩ := prefixBVars_spec pre
  have hbd : a.looseBVarsBounded (0 + (renumber (prefixBVars pre)).length) = true := by
    rw [Nat.zero_add]
    refine bounded_of_loose fun j hj => ?_
    obtain ⟨q, hq⟩ := List.getElem?_of_mem (hall a ha j hj)
    exact (List.getElem?_eq_some_iff.mp (renumber_get hn hq)).1
  have := instantiateLift_inner ((prefixBVars pre).map Expr.bvar).reverse
    (renumber (prefixBVars pre)) 0 a 0 hbd
  rw [Nat.add_zero] at this
  rw [this]
  refine instantiateLift_id a 0 fun j hj => ?_
  rw [Nat.zero_add] at hj
  obtain ⟨q, hq⟩ := List.getElem?_of_mem (hall a ha j hj)
  rw [List.getElem?_map, renumber_get hn hq]
  have hlt := (List.getElem?_eq_some_iff.mp hq).1
  simp only [Option.map_some, instantiateLift, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
    List.length_reverse, List.length_map, show (prefixBVars pre).length - 1 - q <
      (prefixBVars pre).length by omega, ↓reduceDIte, List.getElem_reverse, List.getElem_map]
  have hx : (prefixBVars pre).length - 1 - ((prefixBVars pre).length - 1 - q) = q := by omega
  simp only [hx, (List.getElem?_eq_some_iff.mp hq).2, liftLooseBVars, Nat.zero_le, ge_iff_le,
    ↓reduceIte, Nat.add_zero]

/-- **`abstractVars`** answers the variables, and the terms with them renumbered. -/
theorem abstractVars_spec (pre : Array Expr) : (abstractVars pre).1 = prefixBVars pre.toList ∧
    (abstractVars pre).2.toList = pre.toList.map (·.instantiateLift (renumber (prefixBVars pre.toList))) := by
  obtain ⟨hn, hall, hocc⟩ := prefixBVars_spec pre.toList
  have hid : (∀ a ∈ pre.toList, ∀ j, a.hasLooseBVar j = true →
      (renumber (prefixBVars pre.toList))[j]? = some (.bvar j)) →
      pre.toList = pre.toList.map (·.instantiateLift (renumber (prefixBVars pre.toList))) := fun h => by
    conv => lhs; rw [← List.map_id pre.toList]
    exact List.map_congr_left fun a ha =>
      (instantiateLift_id a 0 fun j hj => h a ha j (by rwa [Nat.zero_add] at hj)).symm
  have hnil : prefixBVars pre.toList = [] → ∀ a ∈ pre.toList, ∀ j, a.hasLooseBVar j = true → False :=
    fun h a ha j hj => by have := hall a ha j hj; rw [h] at this; exact nomatch this
  unfold abstractVars
  split
  · -- at most the variable `0`
    rename_i h1
    have hlt : ∀ a ∈ pre.toList, ∀ j, a.hasLooseBVar j = true → j = 0 := fun a ha j hj => by
      have hb := Array.all_eq_true_iff_forall_mem.mp h1 a (by simpa using ha)
      simp only [decide_eq_true_eq] at hb
      apply Classical.byContradiction
      intro h0
      rw [Expr.hasLooseBVar_eq_false_of_bound _ _ (by rw [← Expr.bvarB_eq]; omega)] at hj
      exact nomatch hj
    have hps : (if pre.any isOpen then [0] else []) = prefixBVars pre.toList := by
      cases hp : prefixBVars pre.toList with
      | nil =>
        refine ite_eq_right fun h => ?_
        obtain ⟨a, ha, ho'⟩ := Array.any_eq_true'.mp h
        have ho : a.looseBVarsBounded 0 = true := bounded_of_loose fun j hj =>
          absurd (hnil hp a (by simpa using ha) j hj) id
        simp only [isOpen, bne_iff_ne, ne_eq, Expr.bvarB_eq] at ho'
        exact ho' (Nat.le_zero.mp (Expr.looseBVarsBounded_iff.mp ho))
      | cons j ps =>
        rw [hp] at hn hocc
        have h0 : ∀ i ∈ j :: ps, i = 0 := fun i hi => by
          obtain ⟨a, ha, hi⟩ := hocc i hi; exact hlt a ha i hi
        obtain rfl := h0 j (.head _)
        obtain rfl : ps = [] := by
          cases ps with
          | nil => rfl
          | cons i ps =>
            obtain rfl := h0 i (.tail _ (.head _))
            simp at hn
        obtain ⟨a, ha, hj⟩ := hocc 0 (.head _)
        refine ite_eq_left (Array.any_eq_true'.mpr ⟨a, by simpa using ha, ?_⟩)
        simp only [isOpen, bne_iff_ne, ne_eq]
        intro h0
        rw [Expr.hasLooseBVar_eq_false_of_bound _ _ (by rw [← Expr.bvarB_eq]; omega)] at hj
        exact nomatch hj
    refine ⟨hps, hid fun a ha j hj => ?_⟩
    obtain rfl := hlt a ha j hj
    have hm := hall a ha 0 hj
    obtain ⟨q, hq⟩ := List.getElem?_of_mem hm
    have := renumber_get hn hq
    have hl : (prefixBVars pre.toList).length = 1 := by
      rw [← hps] at hm ⊢
      split at hm
      · rename_i h; rw [ite_eq_left h]; rfl
      · exact nomatch hm
    rw [this, hl]
    simp
  · simp only
    split
    · rename_i h
      have h := List.isEmpty_iff.mp h
      exact ⟨rfl, hid fun a ha j hj => (hnil h a ha j hj).elim⟩
    · refine ⟨rfl, ?_⟩
      rw [Array.toList_map]
      exact List.map_congr_left fun a _ => instantiateLiftC_spec _ _ _

end ConLeche.Cached
