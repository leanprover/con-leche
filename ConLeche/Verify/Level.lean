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
* `norm_eq_iff`: `norm l = norm r ↔ ∀ φ, eval φ l = eval φ r` — the
  normal form is canonical (task #678).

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

/-! ## The guarded normal form (tasks #677, #678)

A normal form is read as the maximum of its pieces (`evalNF`); every
operation on it is exact (`evalNF_union`, `evalNF_shift`,
`evalNF_imax`), so `normGo` is (`normGo_spec`, with the memo's
invariant `MemoOK`).  A domination is sound (`pieceLe_sound`), and
pieces of a normal form that is bounded by another at every assignment
are each dominated (`listLe_complete`): for a constant piece `k` at
guard `g`, the assignment that is `1` on `g` and `0` elsewhere; for a
parameter piece `x + k`, the same with `x` raised above every constant
and offset of the other side.  Following the separation theorem of
Géran, "A Canonical Form for Universe Levels in Impredicative Type
Theory", in the form Lean4Lean (Mario Carneiro,
`Lean4Lean/Verify/Level.lean`, `NormLevel.separation`) proves it. -/

/-- A guard holds: all its parameters are nonzero. -/
def Holds (φ : Name → Nat) (g : List Name) : Prop := ∀ z ∈ g, φ z ≠ 0

instance (φ : Name → Nat) (g : List Name) : Decidable (Holds φ g) :=
  inferInstanceAs (Decidable (∀ z ∈ g, φ z ≠ 0))

/-- The value of a piece. -/
def pieceEval (φ : Name → Nat) : Key → Nat → Nat
  | (g, none), k => if Holds φ g then k else 0
  | (g, some x), k => if φ x ≠ 0 ∧ Holds φ g then φ x + k else 0

/-- The value of a list of pieces: their maximum. -/
def evalList (φ : Name → Nat) : List (Key × Nat) → Nat
  | [] => 0
  | p :: ps => Max.max (pieceEval φ p.1 p.2) (evalList φ ps)

/-- The value of a normal form. -/
def evalNF (φ : Name → Nat) (m : NF) : Nat := evalList φ m.toList

theorem evalList_le_iff {φ : Name → Nat} {n : Nat} :
    ∀ {l : List (Key × Nat)}, evalList φ l ≤ n ↔ ∀ p ∈ l, pieceEval φ p.1 p.2 ≤ n
  | [] => by simp [evalList]
  | p :: ps => by
    rw [evalList, Nat.max_le, evalList_le_iff (l := ps)]
    simp only [List.mem_cons, forall_eq_or_imp]

theorem evalNF_le_iff {φ : Name → Nat} {n : Nat} {m : NF} :
    evalNF φ m ≤ n ↔ ∀ key k, m[key]? = some k → pieceEval φ key k ≤ n := by
  simp only [evalNF, evalList_le_iff]
  constructor
  · intro h key k hk
    exact h (key, k) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hk)
  · intro h p hp
    exact h p.1 p.2 (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp)

theorem eq_of_le_iff {a b : Nat} (h : ∀ n, a ≤ n ↔ b ≤ n) : a = b :=
  Nat.le_antisymm ((h b).mpr (Nat.le_refl _)) ((h a).mp (Nat.le_refl _))

theorem evalNF_empty (φ : Name → Nat) : evalNF φ NF.empty = 0 := by
  simp [NF.empty, evalNF, evalList]

theorem pieceEval_max (φ : Name → Nat) (key : Key) (a b : Nat) :
    pieceEval φ key (Nat.max a b) = Max.max (pieceEval φ key a) (pieceEval φ key b) := by
  obtain ⟨g, _ | x⟩ := key <;> simp only [pieceEval] <;> split <;> simp <;> omega

theorem evalNF_insertMax (φ : Name → Nat) (m : NF) (key : Key) (k : Nat) :
    evalNF φ (NF.insertMax m key k) = Max.max (evalNF φ m) (pieceEval φ key k) := by
  refine eq_of_le_iff fun n => ?_
  simp only [Nat.max_le, evalNF_le_iff, NF.insertMax, Std.HashMap.getElem?_alter]
  constructor
  · intro h
    refine ⟨fun key' k' hk => ?_, ?_⟩
    · by_cases he : key = key'
      · subst he
        have := h key (Nat.max k' k) (by simp [hk])
        rw [pieceEval_max] at this; exact (Nat.max_le.mp this).1
      · exact h key' k' (by simp [he, hk])
    · cases hm : m[key]? with
      | none => exact h key k (by simp [hm])
      | some k' =>
        have := h key (Nat.max k' k) (by simp [hm])
        rw [pieceEval_max] at this; exact (Nat.max_le.mp this).2
  · intro ⟨h1, h2⟩ key' k' hk
    by_cases he : key = key'
    · subst he
      simp only [beq_self_eq_true, ite_true] at hk
      cases hm : m[key]? with
      | none => simp only [hm, Option.some.injEq] at hk; subst hk; exact h2
      | some k'' =>
        simp only [hm, Option.some.injEq] at hk
        rw [← hk, pieceEval_max]; exact Nat.max_le.mpr ⟨h1 key k'' hm, h2⟩
    · simp only [beq_iff_eq, he, ite_false] at hk
      exact h1 key' k' hk

/-- Inserting a list of pieces, each key mapped by `e`. -/
theorem evalNF_foldl_insertMax (φ : Name → Nat) (e : Key → Key) :
    ∀ (l : List (Key × Nat)) (a : NF),
      evalNF φ (l.foldl (fun acc p => NF.insertMax acc (e p.1) p.2) a)
        = Max.max (evalNF φ a) (evalList φ (l.map fun p => (e p.1, p.2)))
  | [], a => by simp [evalList]
  | p :: ps, a => by
    simp only [List.foldl_cons, List.map_cons, evalList, evalNF_foldl_insertMax φ e ps,
      evalNF_insertMax]
    omega

theorem evalNF_union (φ : Name → Nat) (a b : NF) :
    evalNF φ (NF.union a b) = Max.max (evalNF φ a) (evalNF φ b) := by
  have := evalNF_foldl_insertMax φ id b.toList a
  simp only [id] at this
  simpa [NF.union, Std.HashMap.fold_eq_foldl_toList, evalNF] using this

theorem pieceEval_add_le {φ : Name → Nat} {key : Key} {k s n : Nat} (hs : s ≤ n) :
    pieceEval φ key (k + s) ≤ n ↔ pieceEval φ key k ≤ n - s := by
  obtain ⟨g, _ | x⟩ := key <;> simp only [pieceEval]
  all_goals split <;> omega

theorem evalNF_shift (φ : Name → Nat) (m : NF) (s : Nat) :
    evalNF φ (NF.shift m s) = evalNF φ m + s := by
  rw [NF.shift, evalNF_insertMax]
  refine eq_of_le_iff fun n => ?_
  have hs : pieceEval φ ([], none) s = s := by simp [pieceEval, Holds]
  rw [hs, Nat.max_le, evalNF_le_iff]
  constructor
  · intro ⟨h, hsn⟩
    have : evalNF φ m ≤ n - s := evalNF_le_iff.mpr fun key k hk =>
      (pieceEval_add_le hsn).mp (h key (k + s) (by simp [Std.HashMap.getElem?_map, hk]))
    omega
  · intro h
    have hsn : s ≤ n := by omega
    have hm : evalNF φ m ≤ n - s := by omega
    refine ⟨fun key k' hk => ?_, hsn⟩
    simp only [Std.HashMap.getElem?_map, Option.map_eq_some_iff] at hk
    obtain ⟨k, hk, rfl⟩ := hk
    exact (pieceEval_add_le hsn).mpr (evalNF_le_iff.mp hm key k hk)

theorem mem_guardUnion {z : Name} : ∀ {a b : List Name}, z ∈ guardUnion a b ↔ z ∈ a ∨ z ∈ b := by
  intro a b
  fun_induction guardUnion a b <;> simp_all <;> grind

theorem holds_guardUnion {φ : Name → Nat} {a b : List Name} :
    Holds φ (guardUnion a b) ↔ Holds φ a ∧ Holds φ b := by
  simp only [Holds, mem_guardUnion]; grind

theorem holds_erase {φ : Name → Nat} {y : Name} {g : List Name} :
    (φ y ≠ 0 ∧ Holds φ (g.erase y)) ↔ (φ y ≠ 0 ∧ Holds φ g) := by
  simp only [Holds]
  constructor
  · intro ⟨hy, h⟩
    refine ⟨hy, fun z hz => ?_⟩
    by_cases hzy : z = y
    · subst hzy; exact hy
    · exact h z ((List.mem_erase_of_ne hzy).mpr hz)
  · intro ⟨hy, h⟩
    exact ⟨hy, fun z hz => h z (List.mem_of_mem_erase hz)⟩

theorem pieceEval_extKey (φ : Name → Nat) (c : List Name) (key : Key) (k : Nat) :
    pieceEval φ (extKey c key) k = if Holds φ c then pieceEval φ key k else 0 := by
  obtain ⟨g, _ | y⟩ := key
  · simp only [extKey, pieceEval]
    have h := holds_guardUnion (φ := φ) (a := c) (b := g)
    split <;> split <;> (try split) <;> grind
  · simp only [extKey, pieceEval]
    have h := holds_erase (φ := φ) (y := y) (g := guardUnion c g)
    rw [holds_guardUnion] at h
    split <;> split <;> (try split) <;> grind

theorem evalList_extKey (φ : Name → Nat) (c : List Name) :
    ∀ l : List (Key × Nat), evalList φ (l.map fun p => (extKey c p.1, p.2))
      = if Holds φ c then evalList φ l else 0
  | [] => by simp [evalList]
  | p :: ps => by
    simp only [List.map_cons, evalList, evalList_extKey φ c ps, pieceEval_extKey]
    split <;> simp

theorem evalNF_extend (φ : Name → Nat) (c : List Name) (u acc : NF) :
    evalNF φ (NF.extend c u acc)
      = Max.max (evalNF φ acc) (if Holds φ c then evalNF φ u else 0) := by
  rw [NF.extend, Std.HashMap.fold_eq_foldl_toList, evalNF_foldl_insertMax, evalList_extKey]
  rfl

/-- One of the conditions holds. -/
def AnyHolds (φ : Name → Nat) (cs : List (List Name)) : Prop := ∃ c ∈ cs, Holds φ c

instance (φ : Name → Nat) (cs : List (List Name)) : Decidable (AnyHolds φ cs) :=
  inferInstanceAs (Decidable (∃ c ∈ cs, Holds φ c))

theorem subsetNames_iff {a b : List Name} : subsetNames a b = true ↔ ∀ z ∈ a, z ∈ b := by
  simp [subsetNames]

theorem anyHolds_addCond {φ : Name → Nat} {c : List Name} {cs : List (List Name)} :
    AnyHolds φ (addCond c cs) ↔ Holds φ c ∨ AnyHolds φ cs := by
  unfold addCond AnyHolds
  split
  · next h =>
    simp only [List.any_eq_true, subsetNames_iff] at h
    obtain ⟨c', hc', hsub⟩ := h
    exact ⟨.inr, fun H => H.elim (fun hc => ⟨c', hc', fun z hz => hc z (hsub z hz)⟩) id⟩
  · simp only [List.mem_cons, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff]
    constructor
    · rintro ⟨c', rfl | ⟨hc', _⟩, h⟩
      · exact .inl h
      · exact .inr ⟨c', hc', h⟩
    · rintro (h | ⟨c', hc', h⟩)
      · exact ⟨c, .inl rfl, h⟩
      · by_cases hs : subsetNames c c' = true
        · rw [subsetNames_iff] at hs
          exact ⟨c, .inl rfl, fun z hz => h z (hs z hz)⟩
        · exact ⟨c', .inr ⟨hc', hs⟩, h⟩

theorem condOf_holds (φ : Name → Nat) (key : Key) (k : Nat) :
    (∃ c, condOf key k = some c ∧ Holds φ c) ↔ pieceEval φ key k ≠ 0 := by
  obtain ⟨g, _ | x⟩ := key
  · simp only [condOf, pieceEval]
    by_cases hk : k = 0
    · subst hk; simp
    · by_cases hg : Holds φ g
      · simp only [hk, hg, ↓reduceIte]; exact ⟨fun _ => hk, fun _ => ⟨g, rfl, hg⟩⟩
      · simp only [hk, hg, ↓reduceIte]
        exact ⟨fun ⟨c, hc, h⟩ => absurd (Option.some.inj hc ▸ h) hg, fun h => absurd rfl h⟩
  · simp only [condOf, pieceEval, Option.some.injEq, exists_eq_left', holds_guardUnion]
    have : Holds φ [x] ↔ φ x ≠ 0 := by simp [Holds]
    rw [this]
    split
    · next h => exact ⟨fun _ => by omega, fun _ => h⟩
    · next h => exact ⟨fun h' => absurd h' h, fun h' => absurd rfl h'⟩

theorem evalList_ne_zero {φ : Name → Nat} :
    ∀ {l : List (Key × Nat)}, evalList φ l ≠ 0 ↔ ∃ p ∈ l, pieceEval φ p.1 p.2 ≠ 0
  | [] => by simp [evalList]
  | p :: ps => by
    simp only [evalList, List.mem_cons, exists_eq_or_imp, ← evalList_ne_zero (l := ps)]
    omega

theorem anyHolds_conds (φ : Name → Nat) (v : NF) :
    AnyHolds φ (NF.conds v) ↔ evalNF φ v ≠ 0 := by
  have key : ∀ (l : List (Key × Nat)) (cs : List (List Name)),
      AnyHolds φ (l.foldl (fun cs p => addCondOf cs p.1 p.2) cs) ↔ AnyHolds φ cs ∨ ∃ p ∈ l, pieceEval φ p.1 p.2 ≠ 0 := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih =>
      intro cs
      rw [List.foldl_cons, ih]
      simp only [List.mem_cons, exists_eq_or_imp, ← condOf_holds φ p.1 p.2]
      unfold addCondOf
      cases condOf p.1 p.2 with
      | none => simp
      | some c =>
        simp only [anyHolds_addCond, Option.some.injEq, exists_eq_left']
        simp only [or_assoc, or_comm]
  rw [NF.conds, Std.HashMap.fold_eq_foldl_toList, key, evalNF, evalList_ne_zero]
  simp [AnyHolds]

theorem evalNF_foldl_extend (φ : Name → Nat) (u : NF) :
    ∀ (cs : List (List Name)) (acc : NF),
      evalNF φ (cs.foldl (fun acc c => NF.extend c u acc) acc)
        = Max.max (evalNF φ acc) (if AnyHolds φ cs then evalNF φ u else 0)
  | [], acc => by simp [AnyHolds]
  | c :: cs, acc => by
    simp only [List.foldl_cons, evalNF_foldl_extend φ u cs, evalNF_extend, AnyHolds,
      List.mem_cons, exists_eq_or_imp]
    by_cases h1 : Holds φ c <;> by_cases h2 : ∃ a ∈ cs, Holds φ a <;> simp [h1, h2] <;> omega

theorem evalNF_imax (φ : Name → Nat) (u v : NF) :
    evalNF φ (NF.imax u v)
      = if evalNF φ v = 0 then 0 else Max.max (evalNF φ u) (evalNF φ v) := by
  rw [NF.imax, evalNF_foldl_extend]
  have := anyHolds_conds φ v
  by_cases h : evalNF φ v = 0
  · simp only [h, ite_true]; split <;> simp_all
  · simp only [h, ite_false, ite_eq_left_iff.mpr (fun H => absurd (this.mpr h) H)]
    omega

/-! ### No constant piece `0` -/

/-- No constant key holds the offset `0`. -/
def NoZero (m : NF) : Prop := ∀ g, m[((g, none) : Key)]? ≠ some 0

theorem noZero_empty : NoZero NF.empty := by simp [NF.empty, NoZero]

theorem NoZero.insertMax {m : NF} (hm : NoZero m) {key : Key} {k : Nat}
    (hk : key.2 = none → k ≠ 0) : NoZero (NF.insertMax m key k) := by
  intro g
  simp only [NF.insertMax, Std.HashMap.getElem?_alter]
  split
  · next he =>
    have he : key = (g, none) := by simpa using he
    have := hm g
    subst he
    cases h : m[((g, none) : Key)]? <;> simp_all <;> omega
  · exact hm g

theorem NoZero.foldl_insertMax {e : Key → Key} (he : ∀ key, (e key).2 = key.2) :
    ∀ {l : List (Key × Nat)} {a : NF}, NoZero a →
      (∀ p ∈ l, p.1.2 = none → p.2 ≠ 0) →
      NoZero (l.foldl (fun acc p => NF.insertMax acc (e p.1) p.2) a)
  | [], _, ha, _ => ha
  | p :: ps, _, ha, hl => by
    simp only [List.foldl_cons]
    refine NoZero.foldl_insertMax he (ha.insertMax fun h => hl p (List.mem_cons_self) ?_)
      fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rwa [he] at h

theorem NoZero.toList {m : NF} (hm : NoZero m) : ∀ p ∈ m.toList, p.1.2 = none → p.2 ≠ 0 := by
  rintro ⟨⟨g, x⟩, k⟩ hp hx
  simp only at hx; subst hx
  intro hk; subst hk
  exact hm g (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp)

theorem NoZero.union {a b : NF} (ha : NoZero a) (hb : NoZero b) : NoZero (NF.union a b) := by
  rw [NF.union, Std.HashMap.fold_eq_foldl_toList]
  exact NoZero.foldl_insertMax (e := id) (fun _ => rfl) ha hb.toList

theorem NoZero.extend {c : List Name} {u acc : NF} (hu : NoZero u) (ha : NoZero acc) :
    NoZero (NF.extend c u acc) := by
  rw [NF.extend, Std.HashMap.fold_eq_foldl_toList]
  refine NoZero.foldl_insertMax (e := extKey c) ?_ ha hu.toList
  rintro ⟨g, _ | y⟩ <;> rfl

theorem NoZero.imax {u v : NF} (hu : NoZero u) (hv : NoZero v) : NoZero (NF.imax u v) := by
  rw [NF.imax]
  suffices ∀ (cs : List (List Name)) (acc : NF), NoZero acc →
      NoZero (cs.foldl (fun acc c => NF.extend c u acc) acc) from this _ _ hv
  intro cs
  induction cs with
  | nil => exact fun _ h => h
  | cons c cs ih => exact fun _ h => ih _ (hu.extend h)

theorem NoZero.shift {m : NF} {s : Nat} (hs : s ≠ 0) :
    NoZero (NF.shift m s) := by
  refine NoZero.insertMax (fun g => ?_) (fun _ => hs)
  simp only [Std.HashMap.getElem?_map]
  cases m[((g, none) : Key)]? <;> simp; omega

/-! ### The walk -/

/-- Every memoised normal form is exact for its level. -/
def MemoOK (memo : Memo) : Prop :=
  ∀ (l : Level) (r : NF), memo[l]? = some r → NoZero r ∧ ∀ φ, evalNF φ r = eval φ l

/-- What `normGo l pre` computes: `l`, or `imax u l` where `pre` is the
normal form of `u`. -/
def preEval (φ : Name → Nat) : Option NF → Level → Nat
  | none, l => eval φ l
  | some a, l => if eval φ l = 0 then 0 else Max.max (evalNF φ a) (eval φ l)

theorem MemoOK.insert {memo : Memo} (hm : MemoOK memo) {l : Level} {r : NF} (hr : NoZero r)
    (he : ∀ φ, evalNF φ r = eval φ l) : MemoOK (memo.insert l r) := by
  intro l' r' h
  rw [Std.HashMap.getElem?_insert] at h
  split at h
  · next hl =>
    have hl : l = l' := by simpa using hl
    subst hl; cases h; exact ⟨hr, he⟩
  · exact hm l' r' h

theorem normGo_spec (l : Level) (pre : Option NF) (memo : Memo) (hm : MemoOK memo)
    (hpre : ∀ a, pre = some a → NoZero a) :
    MemoOK (normGo l pre memo).2 ∧ NoZero (normGo l pre memo).1
      ∧ ∀ φ, evalNF φ (normGo l pre memo).1 = preEval φ pre l := by
  induction l, pre, memo using normGo.induct with
  | case1 memo r v w b memo1 h ihv ihw =>
    rw [normGo.eq_1, h]
    obtain ⟨hm1, hb, hbe⟩ := h ▸ ihv hm (by simp)
    obtain ⟨hm2, hz, he⟩ := ihw hm1 (by
      rintro a ⟨⟩; exact (hpre r rfl).union hb)
    refine ⟨hm2, hz, fun φ => ?_⟩
    rw [he φ]
    simp only [preEval, eval, evalNF_union, hbe φ]
    split <;> split <;> omega
  | case2 l memo r b memo1 h hl ihl =>
    rw [normGo.eq_2 l memo r hl, h]
    obtain ⟨hm1, hb, hbe⟩ := h ▸ ihl hm (by simp)
    refine ⟨hm1, (hpre r rfl).imax hb, fun φ => ?_⟩
    simp only [evalNF_imax, preEval, hbe φ]
  | case3 memo =>
    rw [normGo.eq_3]
    exact ⟨hm, noZero_empty, fun φ => by simp [evalNF_empty, preEval, eval]⟩
  | case4 memo x =>
    rw [normGo.eq_4]
    refine ⟨hm, noZero_empty.insertMax (by simp), fun φ => ?_⟩
    simp only [evalNF_insertMax, evalNF_empty, preEval, eval, pieceEval, Holds]
    by_cases h : φ x = 0 <;> simp [h]
  | case5 memo u b memo1 h ihu =>
    rw [normGo.eq_5, h]
    obtain ⟨hm1, hb, hbe⟩ := h ▸ ihu hm (by simp)
    exact ⟨hm1, NoZero.shift (by omega), fun φ => by simp [evalNF_shift, preEval, eval, hbe φ]⟩
  | case6 memo u v hs a memo1 hu b memo2 hv ihu ihv =>
    rw [normGo.eq_6, ite_eq_left hs, hu]
    simp only [hv]
    obtain ⟨hm1, ha, hae⟩ := hu ▸ ihu hm (by simp)
    obtain ⟨hm2, hb, hbe⟩ := hv ▸ ihv hm1 (by simp)
    exact ⟨hm2, ha.union hb, fun φ => by
      simp [evalNF_union, hae φ, hbe φ, eval, preEval] at *⟩
  | case7 memo u v hs r h =>
    rw [normGo.eq_6, ite_eq_right hs, h]
    obtain ⟨hr, he⟩ := hm _ _ h
    exact ⟨hm, hr, he⟩
  | case8 memo u v hs a memo1 hu b memo2 hv hn ihu ihv =>
    rw [normGo.eq_6, ite_eq_right hs, hn, hu]
    simp only [hv]
    obtain ⟨hm1, ha, hae⟩ := hu ▸ ihu hm (by simp)
    obtain ⟨hm2, hb, hbe⟩ := hv ▸ ihv hm1 (by simp)
    have he : ∀ φ, evalNF φ (NF.union a b) = eval φ (u.max v) := fun φ => by
      simp [evalNF_union, hae φ, hbe φ, eval, preEval] at *
    exact ⟨hm2.insert (ha.union hb) he, ha.union hb, he⟩
  | case9 memo u v hs a memo1 hu ihu ihv =>
    rw [normGo.eq_7, ite_eq_left hs, hu]
    obtain ⟨hm1, ha, hae⟩ := hu ▸ ihu hm (by simp)
    obtain ⟨hm2, hr, hre⟩ := ihv hm1 (by rintro a' ⟨⟩; exact ha)
    exact ⟨hm2, hr, fun φ => by rw [hre φ]; simp only [preEval, eval, hae φ]⟩
  | case10 memo u v hs r h =>
    rw [normGo.eq_7, ite_eq_right hs, h]
    obtain ⟨hr, he⟩ := hm _ _ h
    exact ⟨hm, hr, he⟩
  | case11 memo u v hs a memo1 hu r memo2 hv hn ihu ihv =>
    rw [normGo.eq_7, ite_eq_right hs, hn, hu]
    simp only [hv]
    obtain ⟨hm1, ha, hae⟩ := hu ▸ ihu hm (by simp)
    obtain ⟨hm2, hr, hre⟩ := hv ▸ ihv hm1 (by rintro a' ⟨⟩; exact ha)
    have he : ∀ φ, evalNF φ r = eval φ (u.imax v) := fun φ => by
      rw [hre φ]; simp only [preEval, eval, hae φ]
    exact ⟨hm2.insert hr he, hr, he⟩

/-! ### Separation -/

/-- A domination is sound. -/
theorem pieceLe_sound {key key' : Key} {k m : Nat} (h : pieceLe key k key' m = true)
    (φ : Name → Nat) : pieceEval φ key k ≤ pieceEval φ key' m := by
  obtain ⟨g, _ | x⟩ := key <;> obtain ⟨h', _ | y⟩ := key' <;>
    simp only [pieceLe, Bool.and_eq_true, decide_eq_true_eq, subsetNames_iff,
      List.contains_iff_mem, List.mem_cons, beq_iff_eq, Bool.false_eq_true] at h <;>
    simp only [pieceEval]
  · obtain ⟨hk, hs⟩ := h
    split <;> split <;> (simp only [Holds] at *; grind)
  · obtain ⟨⟨hk, hy⟩, hs⟩ := h
    split <;> split <;> (simp only [Holds] at *; grind)
  · obtain ⟨⟨rfl, hk⟩, hs⟩ := h
    split <;> split <;> (simp only [Holds] at *; grind)

theorem le_evalList_of_mem {p : Key × Nat} {ps : List (Key × Nat)} (h : p ∈ ps)
    (φ : Name → Nat) : pieceEval φ p.1 p.2 ≤ evalList φ ps :=
  evalList_le_iff.mp (Nat.le_refl _) p h

theorem exists_le_of_le_evalList {n : Nat} {φ : Name → Nat} :
    ∀ {ps : List (Key × Nat)}, 0 < n → n ≤ evalList φ ps → ∃ p ∈ ps, n ≤ pieceEval φ p.1 p.2
  | [], h0, h => by simp [evalList] at h; omega
  | p :: ps, h0, h => by
    simp only [evalList] at h
    by_cases hp : n ≤ pieceEval φ p.1 p.2
    · exact ⟨p, List.mem_cons_self, hp⟩
    · obtain ⟨p', h', hle⟩ := exists_le_of_le_evalList (φ := φ) (ps := ps) h0 (by omega)
      exact ⟨p', List.mem_cons_of_mem _ h', hle⟩

/-- Every piece of `a` is dominated by a piece of `b`, on lists. -/
def listLe (a b : List (Key × Nat)) : Bool :=
  a.all fun p => b.any fun q => pieceLe p.1 p.2 q.1 q.2

theorem normLe_eq (a b : NF) : normLe a b = listLe a.toList b.toList := by
  simp [normLe, listLe, ← Std.HashMap.all_toList, ← Std.HashMap.any_toList]

theorem listLe_sound {a b : List (Key × Nat)} (h : listLe a b = true) (φ : Name → Nat) :
    evalList φ a ≤ evalList φ b := by
  refine evalList_le_iff.mpr fun p hp => ?_
  simp only [listLe, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨q, hq, hle⟩ := h p hp
  exact Nat.le_trans (pieceLe_sound hle φ) (le_evalList_of_mem hq φ)

/-- The largest offset of a list of pieces. -/
def bound : List (Key × Nat) → Nat
  | [] => 0
  | p :: ps => Max.max p.2 (bound ps)

theorem le_bound {p : Key × Nat} {ps : List (Key × Nat)} (h : p ∈ ps) : p.2 ≤ bound ps := by
  induction ps with
  | nil => cases h
  | cons q ps ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [bound]; omega
    · have := ih h; simp only [bound]; omega

/-- Separation: a piece bounded by a list of pieces at every assignment is
dominated by one of them. -/
theorem exists_pieceLe {key : Key} {k : Nat} (hk : key.2 = none → k ≠ 0)
    {b : List (Key × Nat)} (h : ∀ φ, pieceEval φ key k ≤ evalList φ b) :
    ∃ q ∈ b, pieceLe key k q.1 q.2 = true := by
  obtain ⟨g, _ | x⟩ := key
  · have hk : k ≠ 0 := hk rfl
    let φ : Name → Nat := fun z => if z ∈ g then 1 else 0
    have hg : Holds φ g := fun z hz => by simp [φ, hz]
    have h1 : k ≤ evalList φ b := by
      have := h φ; simp only [pieceEval, ite_eq_left hg] at this; exact this
    obtain ⟨⟨⟨h', y⟩, m⟩, hq, hle⟩ := exists_le_of_le_evalList (by omega) h1
    refine ⟨_, hq, ?_⟩
    have hsub : ∀ {h' : List Name}, Holds φ h' → ∀ z ∈ h', z ∈ g := by
      intro h' H z hz; have := H z hz; simp only [φ] at this; split at this <;> simp_all
    cases y with
    | none =>
      simp only [pieceEval] at hle
      split at hle
      · next H =>
        simp only [pieceLe, Bool.and_eq_true, decide_eq_true_eq, subsetNames_iff]
        exact ⟨hle, hsub H⟩
      · omega
    | some y =>
      simp only [pieceEval] at hle
      split at hle
      · next H =>
        have hy : y ∈ g := hsub (h' := [y]) (by simpa [Holds] using H.1) y (by simp)
        have hφy : φ y = 1 := by simp [φ, hy]
        simp only [pieceLe, Bool.and_eq_true, decide_eq_true_eq, subsetNames_iff,
          List.contains_iff_mem]
        exact ⟨⟨by omega, hy⟩, hsub H.2⟩
      · omega
  · let N := bound b + 2
    let φ : Name → Nat := fun z => if z = x then N else if z ∈ g then 1 else 0
    have hx : φ x = N := by simp [φ]
    have hg : Holds φ g := fun z hz => by simp only [φ]; split <;> simp_all [N]
    have h1 : N + k ≤ evalList φ b := by
      have := h φ
      simp only [pieceEval, hx] at this
      rw [ite_eq_left ⟨by simp [N], hg⟩] at this; exact this
    obtain ⟨⟨⟨h', y⟩, m⟩, hq, hle⟩ := exists_le_of_le_evalList (by omega) h1
    refine ⟨_, hq, ?_⟩
    have hm := le_bound hq
    simp only at hm
    have hsub : ∀ {h' : List Name}, Holds φ h' → ∀ z ∈ h', z = x ∨ z ∈ g := by
      intro h' H z hz; have := H z hz; simp only [φ] at this
      split at this
      · exact .inl ‹_›
      · split at this <;> simp_all
    cases y with
    | none =>
      simp only [pieceEval] at hle
      split at hle <;> omega
    | some y =>
      simp only [pieceEval] at hle
      split at hle
      · next H =>
        by_cases hyx : y = x
        · subst hyx
          simp only [pieceLe, Bool.and_eq_true, decide_eq_true_eq, subsetNames_iff,
            beq_self_eq_true, true_and, List.mem_cons]
          exact ⟨by omega, hsub H.2⟩
        · have : φ y ≤ 1 := by simp only [φ, ite_eq_right hyx]; split <;> omega
          omega
      · omega

theorem listLe_complete {a b : List (Key × Nat)} (ha : ∀ p ∈ a, p.1.2 = none → p.2 ≠ 0)
    (h : ∀ φ, evalList φ a ≤ evalList φ b) : listLe a b = true := by
  simp only [listLe, List.all_eq_true, List.any_eq_true]
  intro p hp
  exact exists_pieceLe (ha p hp) fun φ => Nat.le_trans (le_evalList_of_mem hp φ) (h φ)

/-! ### The comparison -/

theorem normGo_none (l : Level) {memo : Memo} (hm : MemoOK memo) :
    MemoOK (normGo l none memo).2 ∧ NoZero (normGo l none memo).1
      ∧ ∀ φ, evalNF φ (normGo l none memo).1 = eval φ l :=
  normGo_spec l none memo hm (by simp)

theorem memoOK_empty : MemoOK Memo.empty := by simp [Memo.empty, MemoOK]

/-- Two normal forms, exact for `l` and `r`: `normLe` decides `≤`. -/
theorem normLe_iff {l r : Level} {a b : NF} (ha : NoZero a) (hae : ∀ φ, evalNF φ a = eval φ l)
    (hbe : ∀ φ, evalNF φ b = eval φ r) :
    normLe a b = true ↔ ∀ φ, eval φ l ≤ eval φ r := by
  rw [normLe_eq]
  constructor
  · intro h φ
    have := listLe_sound h φ
    rwa [← evalNF, ← evalNF, hae, hbe] at this
  · intro h
    exact listLe_complete ha.toList fun φ => by
      rw [← evalNF, ← evalNF, hae, hbe]; exact h φ

/-! ### The cheap stage -/

/-- The value of a list of offset bases: their maximum. -/
def evalFlat (φ : Name → Nat) : Flat → Nat
  | [] => 0
  | e :: fs => Max.max (eval φ e.1 + e.2) (evalFlat φ fs)

theorem evalFlat_le_iff {φ : Name → Nat} {n : Nat} :
    ∀ {fs : Flat}, evalFlat φ fs ≤ n ↔ ∀ e ∈ fs, eval φ e.1 + e.2 ≤ n
  | [] => by simp [evalFlat]
  | e :: fs => by
    rw [evalFlat, Nat.max_le, evalFlat_le_iff (fs := fs)]
    simp only [List.mem_cons, forall_eq_or_imp]

theorem le_evalFlat_of_mem {φ : Name → Nat} {e : Level × Nat} {fs : Flat} (h : e ∈ fs) :
    eval φ e.1 + e.2 ≤ evalFlat φ fs :=
  evalFlat_le_iff.mp (Nat.le_refl _) e h

theorem evalFlat_flatIns (φ : Name → Nat) (e : Level × Nat) :
    ∀ fs : Flat, evalFlat φ (flatIns e fs) = Max.max (eval φ e.1 + e.2) (evalFlat φ fs)
  | [] => by simp [flatIns, evalFlat]
  | f :: fs => by
    simp only [flatIns]
    split
    · next h =>
      have h := eq_of_beq h
      simp only [evalFlat, h]
      have : eval φ f.1 + Nat.max f.2 e.2
          = Max.max (eval φ f.1 + f.2) (eval φ f.1 + e.2) := by
        simp only [Nat.max_def, Max.max]; split <;> split <;> omega
      rw [this]; omega
    · split
      · simp only [evalFlat]; try omega
      · simp only [evalFlat, evalFlat_flatIns φ e fs]; try omega

theorem evalFlat_flatUnion (φ : Name → Nat) (a b : Flat) :
    evalFlat φ (flatUnion a b) = Max.max (evalFlat φ a) (evalFlat φ b) := by
  unfold flatUnion
  induction b generalizing a with
  | nil => simp [evalFlat]
  | cons e es ih => simp only [List.foldl_cons, ih, evalFlat_flatIns, evalFlat]; omega

theorem evalFlat_flatPrune (φ : Name → Nat) (fs : Flat) :
    evalFlat φ (flatPrune fs) = evalFlat φ fs := by
  simp only [flatPrune]
  split
  · next h =>
    -- every constant is at most `c`, and some other piece reaches `c`
    have hc : ∀ e ∈ fs, (e.1 == .zero) = true →
        e.2 ≤ fs.foldl (fun c e => if e.1 == .zero then Nat.max c e.2 else c) 0 := by
      have key : ∀ (l : Flat) (c₀ : Nat), c₀ ≤ l.foldl
          (fun c e => if e.1 == .zero then Nat.max c e.2 else c) c₀ ∧
          ∀ e ∈ l, (e.1 == .zero) = true →
            e.2 ≤ l.foldl (fun c e => if e.1 == .zero then Nat.max c e.2 else c) c₀ := by
        intro l
        induction l with
        | nil => intro c₀; simp
        | cons e es ih =>
          intro c₀
          simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
          by_cases hz : (e.1 == .zero) = true
          · obtain ⟨h1, h2⟩ := ih (Nat.max c₀ e.2)
            simp only [hz, ite_true]
            exact ⟨Nat.le_trans (Nat.le_max_left _ _) h1,
              fun _ => Nat.le_trans (Nat.le_max_right _ _) h1, h2⟩
          · obtain ⟨h1, h2⟩ := ih c₀
            simp only [hz]
            exact ⟨h1, fun h => absurd h (by simp), h2⟩
      exact (key fs 0).2
    obtain ⟨g, hg, hgc⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hgc
    refine eq_of_le_iff fun n => ?_
    rw [evalFlat_le_iff, evalFlat_le_iff]
    constructor
    · intro H e he
      by_cases hz : (e.1 == .zero) = true
      · have hgn := H g (List.mem_filter.mpr ⟨hg, by simp [hgc.1]⟩)
        have := hc e he hz
        rw [eq_of_beq hz]; simp only [eval]; omega
      · exact H e (List.mem_filter.mpr ⟨he, by simpa using hz⟩)
    · exact fun H e he => H e (List.mem_filter.mp he).1
  · rfl

theorem evalFlat_flatSucc (φ : Name → Nat) (fs : Flat) :
    evalFlat φ (flatSucc fs) = evalFlat φ fs + 1 := by
  unfold flatSucc
  split
  · next h => simp only [List.isEmpty_iff] at h; subst h; simp [evalFlat, eval]
  · next h =>
    have key : ∀ (fs : Flat), fs ≠ [] →
        evalFlat φ (fs.map fun e => (e.1, e.2 + 1)) = evalFlat φ fs + 1 := by
      intro fs
      induction fs with
      | nil => intro h; exact absurd rfl h
      | cons e es ih =>
        intro _
        cases es with
        | nil => simp [evalFlat]; omega
        | cons e' es' =>
          simp only [List.map_cons] at ih ⊢
          simp only [evalFlat] at ih ⊢
          rw [ih (by simp)]; omega
    exact key fs (by simpa using h)

theorem eval_addOffset (φ : Name → Nat) (b : Level) : ∀ k, eval φ (addOffset b k) = eval φ b + k
  | 0 => rfl
  | k + 1 => by simp only [addOffset, eval, eval_addOffset φ b k]; omega

theorem eval_flatToLevel (φ : Name → Nat) : ∀ fs : Flat, eval φ (flatToLevel fs) = evalFlat φ fs
  | [] => rfl
  | [(b, k)] => by simp [flatToLevel, evalFlat, eval_addOffset]
  | (b, k) :: f :: fs => by
    simp only [flatToLevel, eval, eval_addOffset, eval_flatToLevel φ (f :: fs), evalFlat]

/-- The cheap reading is exact. -/
theorem evalFlat_flat (φ : Name → Nat) : ∀ l : Level, evalFlat φ (flat l) = eval φ l
  | .zero => rfl
  | .param x => by simp [flat, evalFlat, eval]
  | .succ u => by simp only [flat, evalFlat_flatSucc, evalFlat_flat φ u, eval]
  | .max a b => by
    simp only [flat]
    split
    · next h => rw [evalFlat_flat φ a, eval, ← eq_of_beq h]; omega
    · rw [evalFlat_flatPrune, evalFlat_flatUnion, evalFlat_flat φ a, evalFlat_flat φ b, eval]
  | .imax a b => by
    have ha := evalFlat_flat φ a
    have hb := evalFlat_flat φ b
    simp only [flat, eval]
    rw [← ha, ← hb]
    clear ha hb
    generalize flat a = fa
    generalize flat b = fb
    split
    · next h =>
      obtain ⟨e, he, hk⟩ := List.any_eq_true.mp h
      have hle : eval φ e.1 + e.2 ≤ evalFlat φ fb := le_evalFlat_of_mem he
      simp only [bne_iff_ne, ne_eq] at hk
      have hb0 : evalFlat φ fb ≠ 0 := by omega
      rw [evalFlat_flatPrune, evalFlat_flatUnion, ite_eq_right hb0]
    · split
      · next h => simp only [List.isEmpty_iff] at h; subst h; simp [evalFlat]
      · split
        · next h =>
          simp only [List.isEmpty_iff] at h; subst h
          simp only [evalFlat]; split <;> omega
        · split
          · next h =>
            have h := eq_of_beq h; subst h
            split <;> omega
          · simp only [evalFlat, eval, eval_flatToLevel]; omega

theorem flatLe_sound {a b : Flat} (h : flatLe a b = true) (φ : Name → Nat) :
    evalFlat φ a ≤ evalFlat φ b := by
  refine evalFlat_le_iff.mpr fun e he => ?_
  obtain ⟨f, hf, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp h e he)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hle
  have := le_evalFlat_of_mem (φ := φ) hf
  rcases hle with ⟨h1 | h1, hk⟩
  · rw [eq_of_beq h1]; omega
  · rw [eq_of_beq h1]; simp only [eval]; omega

theorem flat_sound_le {l r : Level} (h : flatLe (flat l) (flat r) = true) (φ : Name → Nat) :
    eval φ l ≤ eval φ r := by
  have := flatLe_sound h φ
  rwa [evalFlat_flat, evalFlat_flat] at this

theorem flat_sound_eq {l r : Level} (h : (flat l == flat r) = true) (φ : Name → Nat) :
    eval φ l = eval φ r := by
  rw [← evalFlat_flat φ l, ← evalFlat_flat φ r, eq_of_beq h]

/-! ### Simple levels -/

/-- The value of a simple level, read off its view. -/
theorem eval_simple {φ : Name → Nat} : ∀ {l : Level}, isSimple l = true →
    eval φ l = (match (simpleView l).1 with | some x => φ x | none => 0) + (simpleView l).2
  | .zero, _ => rfl
  | .param _, _ => rfl
  | .succ u, h => by
    simp only [isSimple] at h
    simp only [eval, simpleView, eval_simple h]; omega

theorem simpleLe_iff {l r : Level} (hl : isSimple l = true) (hr : isSimple r = true) :
    simpleLe l r = true ↔ ∀ φ, eval φ l ≤ eval φ r := by
  simp only [simpleLe]
  conv => rhs; intro φ; rw [eval_simple hl, eval_simple hr]
  generalize simpleView l = vl, simpleView r = vr
  obtain ⟨_ | x, k⟩ := vl <;> obtain ⟨_ | y, m⟩ := vr <;>
    simp only [decide_eq_true_eq, Bool.false_eq_true, false_iff, Bool.and_eq_true,
      beq_iff_eq, Nat.zero_add]
  · exact ⟨fun h _ => h, fun h => h fun _ => 0⟩
  · exact ⟨fun h _ => by omega, fun h => by simpa using h fun _ => 0⟩
  · intro h; have := h fun _ => m + 1; omega
  · constructor
    · rintro ⟨rfl, h⟩ φ; omega
    · intro h
      by_cases hxy : x = y
      · subst hxy; exact ⟨rfl, by have := h fun _ => 0; simpa using this⟩
      · have := h fun z => if z = x then m + 1 else 0
        simp [Ne.symm hxy] at this; omega

theorem simpleView_inj : ∀ {l r : Level}, isSimple l = true → isSimple r = true →
    simpleView l = simpleView r → l = r
  | .zero, .zero, _, _, _ => rfl
  | .param _, .param _, _, _, h => by simp only [simpleView, Prod.mk.injEq] at h; rw [Option.some.inj h.1]
  | .succ u, .succ v, hl, hr, h => by
    simp only [isSimple] at hl hr
    simp only [simpleView, Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    rw [simpleView_inj hl hr (Prod.ext h.1 h.2)]
  | .zero, .param _, _, _, h => by simp [simpleView] at h
  | .param _, .zero, _, _, h => by simp [simpleView] at h
  | .succ _, .zero, _, _, h => by simp [simpleView] at h
  | .zero, .succ _, _, _, h => by simp [simpleView] at h
  | .succ _, .param _, _, _, h => by simp [simpleView] at h
  | .param _, .succ _, _, _, h => by simp [simpleView] at h

/-- Simple levels equal at every assignment are equal. -/
theorem eq_of_simple {l r : Level} (hl : isSimple l = true) (hr : isSimple r = true)
    (h : ∀ φ, eval φ l = eval φ r) : l = r := by
  have h1 := (simpleLe_iff hl hr).mpr fun φ => Nat.le_of_eq (h φ)
  have h2 := (simpleLe_iff hr hl).mpr fun φ => Nat.le_of_eq (h φ).symm
  refine simpleView_inj hl hr ?_
  simp only [simpleLe] at h1 h2
  revert h1 h2
  obtain ⟨_ | x, k⟩ := simpleView l <;> obtain ⟨_ | y, m⟩ := simpleView r <;>
    simp only [decide_eq_true_eq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq,
      false_imp_iff, Prod.mk.injEq] <;> intros <;> simp_all <;> omega

theorem leqNF_iff {l r : Level} : leqNF l r = true ↔ ∀ φ, eval φ l ≤ eval φ r := by
  obtain ⟨hm, ha, hae⟩ := normGo_none l memoOK_empty
  obtain ⟨-, -, hbe⟩ := normGo_none r hm
  unfold leqNF
  split
  · next hs =>
    simp only [Bool.and_eq_true] at hs
    exact simpleLe_iff hs.1 hs.2
  · exact normLe_iff ha hae hbe

/-- **Completeness and soundness of `leq`.** -/
theorem leq_iff {l r : Level} : leq l r = true ↔ ∀ φ, eval φ l ≤ eval φ r := by
  simp only [leq, Bool.or_eq_true, leqNF_iff]
  constructor
  · rintro ((h | h) | h)
    · intro φ; rw [eq_of_beq h]; exact Nat.le_refl _
    · exact flat_sound_le h
    · exact h
  · exact .inr

theorem leq_sound {l r : Level} (h : leq l r = true) : ∀ φ, eval φ l ≤ eval φ r :=
  leq_iff.mp h

/-! ### Canonicity (task #678)

Guards are sorted by `nameLt` without duplicates, and a parameter
piece's parameter is not in its guard (`Canon`), so a key is determined
by the set it stands for.  Two minimised normal forms that are equal at
every assignment are then equal maps (`minimize_ext`): every piece of
one is dominated by a piece of the other, and back, and the only piece
of a minimised form that dominates one of its pieces is that piece. -/

theorem nameCmp_swap : ∀ a b : Name, nameCmp b a = (nameCmp a b).swap
  | .anonymous, .anonymous => rfl
  | .anonymous, .str .. => rfl
  | .anonymous, .num .. => rfl
  | .str .., .anonymous => rfl
  | .num .., .anonymous => rfl
  | .str .., .num .. => rfl
  | .num .., .str .. => rfl
  | .str p s, .str q t => by
    simp only [nameCmp, nameCmp_swap p q, Ordering.swap_then]
    rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := t) (b := s)]
  | .num p n, .num q m => by
    simp only [nameCmp, nameCmp_swap p q, Ordering.swap_then]
    rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := m) (b := n)]

theorem nameCmp_eq_iff : ∀ {a b : Name}, nameCmp a b = .eq ↔ a = b
  | .anonymous, .anonymous => by simp [nameCmp]
  | .anonymous, .str .. => by simp [nameCmp]
  | .anonymous, .num .. => by simp [nameCmp]
  | .str .., .anonymous => by simp [nameCmp]
  | .num .., .anonymous => by simp [nameCmp]
  | .str .., .num .. => by simp [nameCmp]
  | .num .., .str .. => by simp [nameCmp]
  | .str p s, .str q t => by
    simp only [nameCmp, Ordering.then_eq_eq, nameCmp_eq_iff (a := p) (b := q),
      Std.LawfulEqCmp.compare_eq_iff_eq, Name.str.injEq]
  | .num p n, .num q m => by
    simp only [nameCmp, Ordering.then_eq_eq, nameCmp_eq_iff (a := p) (b := q),
      Std.LawfulEqCmp.compare_eq_iff_eq, Name.num.injEq]

theorem nameCmp_trans {a b c : Name} : nameCmp a b = .lt → nameCmp b c = .lt →
    nameCmp a c = .lt := by
  induction a generalizing b c with
  | anonymous => cases b <;> cases c <;> simp [nameCmp]
  | str p s ih =>
    cases b <;> cases c <;> simp only [nameCmp, reduceCtorEq, imp_self, implies_true,
      false_implies]
    case str.str.str q t r u =>
      simp only [Ordering.then_eq_lt]
      intro h1 h2
      rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
      · exact .inl (ih h1 h2)
      · rw [nameCmp_eq_iff.mp h2] at h1; exact .inl h1
      · rw [nameCmp_eq_iff.mp h1]; exact .inl h2
      · rw [nameCmp_eq_iff.mp h1, nameCmp_eq_iff.mp h2]
        exact .inr ⟨nameCmp_eq_iff.mpr rfl, Std.TransCmp.lt_trans h1' h2'⟩
  | num p n ih =>
    cases b <;> cases c <;> simp only [nameCmp, reduceCtorEq, imp_self, implies_true,
      false_implies, imp_false]
    case num.num.num q m r k =>
      simp only [Ordering.then_eq_lt]
      intro h1 h2
      rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
      · exact .inl (ih h1 h2)
      · rw [nameCmp_eq_iff.mp h2] at h1; exact .inl h1
      · rw [nameCmp_eq_iff.mp h1]; exact .inl h2
      · rw [nameCmp_eq_iff.mp h1, nameCmp_eq_iff.mp h2]
        exact .inr ⟨nameCmp_eq_iff.mpr rfl, Std.TransCmp.lt_trans h1' h2'⟩

theorem nameLt_irrefl (a : Name) : nameLt a a = false := by
  simp [nameLt, nameCmp_eq_iff.mpr rfl]

theorem nameLt_trans {a b c : Name} (h1 : nameLt a b = true) (h2 : nameLt b c = true) :
    nameLt a c = true := by
  simp only [nameLt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
    UInt64.lt_iff_toNat_lt] at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact .inl (by omega)
  · exact .inl (by rw [← h2]; exact h1)
  · exact .inl (by rw [h1]; exact h2)
  · exact .inr ⟨h1.trans h2, nameCmp_trans h1' h2'⟩

theorem nameLt_total {a b : Name} (h : a ≠ b) : nameLt a b = true ∨ nameLt b a = true := by
  simp only [nameLt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
    UInt64.lt_iff_toNat_lt]
  have hne : nameCmp a b ≠ .eq := fun e => h (nameCmp_eq_iff.mp e)
  have hs := nameCmp_swap a b
  by_cases hh : a.hashData = b.hashData
  · cases hc : nameCmp a b
    · exact .inl (.inr ⟨hh, rfl⟩)
    · exact absurd hc hne
    · rw [hc] at hs; exact .inr (.inr ⟨hh.symm, hs⟩)
  · have : a.hashData.toNat ≠ b.hashData.toNat := fun e => hh (UInt64.toNat_inj.mp e)
    omega

/-- A guard in canonical order: sorted by `nameLt`, no duplicates. -/
def Sorted (g : List Name) : Prop := g.Pairwise fun a b => nameLt a b = true

theorem Sorted.not_mem_erase {g : List Name} (h : Sorted g) (y : Name) : y ∉ g.erase y := by
  have hnd : g.Nodup := h.imp fun {a b} hab e => by subst e; simp [nameLt_irrefl] at hab
  exact hnd.not_mem_erase

theorem Sorted.erase {g : List Name} (h : Sorted g) (y : Name) : Sorted (g.erase y) :=
  h.sublist (List.erase_sublist)

theorem sorted_guardUnion {a b : List Name} (ha : Sorted a) (hb : Sorted b) :
    Sorted (guardUnion a b) := by
  fun_induction guardUnion a b with
  | case1 => exact hb
  | case2 => exact ha
  | case3 x xs y ys hxy ih =>
    have hxy : x = y := by simpa using hxy
    subst hxy
    simp only [Sorted, List.pairwise_cons] at ha hb ⊢
    refine ⟨fun z hz => ?_, ih ha.2 hb.2⟩
    rcases mem_guardUnion.mp hz with hz | hz
    · exact ha.1 z hz
    · exact hb.1 z hz
  | case4 x xs y ys _ hlt ih =>
    have hb' := hb
    simp only [Sorted, List.pairwise_cons] at ha hb ⊢
    refine ⟨fun z hz => ?_, ih ha.2 hb'⟩
    rcases mem_guardUnion.mp hz with hz | hz
    · exact ha.1 z hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact hlt
      · exact nameLt_trans hlt (hb.1 z hz)
  | case5 x xs y ys hxy hlt ih =>
    have ha' := ha
    have hyx : nameLt y x = true := by
      have hne : x ≠ y := by simpa using hxy
      rcases nameLt_total hne with h | h
      · simp_all
      · exact h
    simp only [Sorted, List.pairwise_cons] at ha hb ⊢
    refine ⟨fun z hz => ?_, ih ha' hb.2⟩
    rcases mem_guardUnion.mp hz with hz | hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact hyx
      · exact nameLt_trans hyx (ha.1 z hz)
    · exact hb.1 z hz

/-- Sorted guards with the same members are equal. -/
theorem Sorted.ext : ∀ {a b : List Name}, Sorted a → Sorted b → (∀ z, z ∈ a ↔ z ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | x :: _, [], _, _, h => absurd ((h x).mp (List.mem_cons_self)) (by simp)
  | [], y :: _, _, _, h => absurd ((h y).mpr (List.mem_cons_self)) (by simp)
  | x :: xs, y :: ys, ha, hb, h => by
    simp only [Sorted, List.pairwise_cons] at ha hb
    have hxy : x = y := by
      refine Classical.byContradiction fun hne => ?_
      have hx : x ∈ ys := by
        rcases List.mem_cons.mp ((h x).mp List.mem_cons_self) with e | e
        · exact absurd e hne
        · exact e
      have hy : y ∈ xs := by
        rcases List.mem_cons.mp ((h y).mpr List.mem_cons_self) with e | e
        · exact absurd e.symm hne
        · exact e
      have := nameLt_trans (ha.1 y hy) (hb.1 x hx)
      simp [nameLt_irrefl] at this
    subst hxy
    refine congrArg _ (Sorted.ext ha.2 hb.2 fun z => ?_)
    have hz := h z
    simp only [List.mem_cons] at hz
    constructor
    · intro hz'
      have hne : z ≠ x := fun e => by
        subst e; have := ha.1 _ hz'; simp [nameLt_irrefl] at this
      exact (hz.mp (.inr hz')).resolve_left hne
    · intro hz'
      have hne : z ≠ x := fun e => by
        subst e; have := hb.1 _ hz'; simp [nameLt_irrefl] at this
      exact (hz.mpr (.inr hz')).resolve_left hne

/-- A key in canonical form. -/
def KeyOK : Key → Prop
  | (g, none) => Sorted g
  | (g, some x) => Sorted g ∧ x ∉ g

/-- Every key of the map is canonical. -/
def Canon (m : NF) : Prop := ∀ key k, m[key]? = some k → KeyOK key

theorem canon_empty : Canon NF.empty := by simp [NF.empty, Canon]

theorem Canon.insertMax {m : NF} (hm : Canon m) {key : Key} {k : Nat} (hk : KeyOK key) :
    Canon (NF.insertMax m key k) := by
  intro key' k' h
  simp only [NF.insertMax, Std.HashMap.getElem?_alter] at h
  split at h
  · next he => have : key = key' := by simpa using he
               exact this ▸ hk
  · exact hm key' k' h

theorem Canon.foldl_insertMax {e : Key → Key} :
    ∀ {l : List (Key × Nat)} {a : NF}, Canon a → (∀ p ∈ l, KeyOK (e p.1)) →
      Canon (l.foldl (fun acc p => NF.insertMax acc (e p.1) p.2) a)
  | [], _, ha, _ => ha
  | p :: ps, _, ha, hl => by
    simp only [List.foldl_cons]
    exact Canon.foldl_insertMax (ha.insertMax (hl p List.mem_cons_self))
      fun q hq => hl q (List.mem_cons_of_mem _ hq)

theorem Canon.toList {m : NF} (hm : Canon m) : ∀ p ∈ m.toList, KeyOK p.1 :=
  fun p hp => hm p.1 p.2 (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp)

theorem Canon.union {a b : NF} (ha : Canon a) (hb : Canon b) : Canon (NF.union a b) := by
  rw [NF.union, Std.HashMap.fold_eq_foldl_toList]
  exact Canon.foldl_insertMax (e := id) ha hb.toList

theorem keyOK_extKey {c : List Name} (hc : Sorted c) : ∀ {key : Key}, KeyOK key →
    KeyOK (extKey c key)
  | (_, none), hk => sorted_guardUnion hc hk
  | (_, some y), hk => ⟨(sorted_guardUnion hc hk.1).erase y,
      (sorted_guardUnion hc hk.1).not_mem_erase y⟩

theorem Canon.extend {c : List Name} (hc : Sorted c) {u acc : NF} (hu : Canon u)
    (ha : Canon acc) : Canon (NF.extend c u acc) := by
  rw [NF.extend, Std.HashMap.fold_eq_foldl_toList]
  exact Canon.foldl_insertMax ha fun p hp => keyOK_extKey hc (hu.toList p hp)

theorem Canon.shift {m : NF} (hm : Canon m) (s : Nat) : Canon (NF.shift m s) := by
  refine Canon.insertMax (fun key k h => ?_) (List.Pairwise.nil : Sorted [])
  simp only [Std.HashMap.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨k', h, -⟩ := h
  exact hm key k' h

theorem sorted_condOf {key : Key} {k : Nat} {c : List Name} (hk : KeyOK key)
    (h : condOf key k = some c) : Sorted c := by
  obtain ⟨g, _ | x⟩ := key
  · simp only [condOf] at h; split at h
    · cases h
    · cases h; exact hk
  · simp only [condOf, Option.some.injEq] at h
    subst h
    exact sorted_guardUnion (List.pairwise_singleton _ _) hk.1

theorem sorted_conds {v : NF} (hv : Canon v) : ∀ c ∈ NF.conds v, Sorted c := by
  have key : ∀ (l : List (Key × Nat)) (cs : List (List Name)), (∀ p ∈ l, KeyOK p.1) →
      (∀ c ∈ cs, Sorted c) → ∀ c ∈ l.foldl (fun cs p => addCondOf cs p.1 p.2) cs,
        Sorted c := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons p ps ih =>
      intro cs hl hcs
      refine ih _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) ?_
      intro c hc
      simp only [addCondOf] at hc
      split at hc
      · next c' h =>
        simp only [addCond] at hc
        split at hc
        · exact hcs c hc
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact sorted_condOf (hl p List.mem_cons_self) h
          · exact hcs c (List.mem_filter.mp hc).1
      · exact hcs c hc
  rw [NF.conds, Std.HashMap.fold_eq_foldl_toList]
  exact key _ _ hv.toList (by simp)

theorem Canon.imax {u v : NF} (hu : Canon u) (hv : Canon v) : Canon (NF.imax u v) := by
  rw [NF.imax]
  suffices ∀ (cs : List (List Name)), (∀ c ∈ cs, Sorted c) → ∀ (acc : NF), Canon acc →
      Canon (cs.foldl (fun acc c => NF.extend c u acc) acc) from
    this _ (sorted_conds hv) _ hv
  intro cs
  induction cs with
  | nil => exact fun _ _ h => h
  | cons c cs ih =>
    exact fun hcs _ h => ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))
      _ (Canon.extend (hcs c List.mem_cons_self) hu h)

/-- Every memoised normal form is canonical in its keys. -/
def MemoCanon (memo : Memo) : Prop := ∀ (l : Level) (r : NF), memo[l]? = some r → Canon r

theorem normGo_canon (l : Level) (pre : Option NF) (memo : Memo) (hm : MemoCanon memo)
    (hpre : ∀ a, pre = some a → Canon a) :
    MemoCanon (normGo l pre memo).2 ∧ Canon (normGo l pre memo).1 := by
  induction l, pre, memo using normGo.induct with
  | case1 memo r v w b memo1 h ihv ihw =>
    rw [normGo.eq_1, h]
    obtain ⟨hm1, hb⟩ := h ▸ ihv hm (by simp)
    exact ihw hm1 (by rintro a ⟨⟩; exact (hpre r rfl).union hb)
  | case2 l memo r b memo1 h hl ihl =>
    rw [normGo.eq_2 l memo r hl, h]
    obtain ⟨hm1, hb⟩ := h ▸ ihl hm (by simp)
    exact ⟨hm1, (hpre r rfl).imax hb⟩
  | case3 memo => rw [normGo.eq_3]; exact ⟨hm, canon_empty⟩
  | case4 memo x =>
    rw [normGo.eq_4]
    exact ⟨hm, canon_empty.insertMax ⟨List.Pairwise.nil, List.not_mem_nil⟩⟩
  | case5 memo u b memo1 h ihu =>
    rw [normGo.eq_5, h]
    obtain ⟨hm1, hb⟩ := h ▸ ihu hm (by simp)
    exact ⟨hm1, hb.shift 1⟩
  | case6 memo u v hs a memo1 hu b memo2 hv ihu ihv =>
    rw [normGo.eq_6, ite_eq_left hs, hu]
    simp only [hv]
    obtain ⟨hm1, ha⟩ := hu ▸ ihu hm (by simp)
    obtain ⟨hm2, hb⟩ := hv ▸ ihv hm1 (by simp)
    exact ⟨hm2, ha.union hb⟩
  | case7 memo u v hs r h => rw [normGo.eq_6, ite_eq_right hs, h]; exact ⟨hm, hm _ _ h⟩
  | case8 memo u v hs a memo1 hu b memo2 hv hn ihu ihv =>
    rw [normGo.eq_6, ite_eq_right hs, hn, hu]
    simp only [hv]
    obtain ⟨hm1, ha⟩ := hu ▸ ihu hm (by simp)
    obtain ⟨hm2, hb⟩ := hv ▸ ihv hm1 (by simp)
    refine ⟨fun l' r' h' => ?_, ha.union hb⟩
    rw [Std.HashMap.getElem?_insert] at h'
    split at h'
    · cases h'; exact ha.union hb
    · exact hm2 l' r' h'
  | case9 memo u v hs a memo1 hu ihu ihv =>
    rw [normGo.eq_7, ite_eq_left hs, hu]
    obtain ⟨hm1, ha⟩ := hu ▸ ihu hm (by simp)
    exact ihv hm1 (by rintro a' ⟨⟩; exact ha)
  | case10 memo u v hs r h => rw [normGo.eq_7, ite_eq_right hs, h]; exact ⟨hm, hm _ _ h⟩
  | case11 memo u v hs a memo1 hu r memo2 hv hn ihu ihv =>
    rw [normGo.eq_7, ite_eq_right hs, hn, hu]
    simp only [hv]
    obtain ⟨hm1, ha⟩ := hu ▸ ihu hm (by simp)
    obtain ⟨hm2, hr⟩ := hv ▸ ihv hm1 (by rintro a' ⟨⟩; exact ha)
    refine ⟨fun l' r' h' => ?_, hr⟩
    rw [Std.HashMap.getElem?_insert] at h'
    split at h'
    · cases h'; exact hr
    · exact hm2 l' r' h'

/-! ### Minimisation -/

theorem pieceLe_refl (key : Key) (k : Nat) : pieceLe key k key k = true := by
  obtain ⟨g, _ | x⟩ := key <;> simp +contextual [pieceLe, subsetNames]

/-- Domination at every assignment is `pieceLe` (separation on one piece). -/
theorem pieceLe_complete {key key' : Key} {k k' : Nat} (hk : key.2 = none → k ≠ 0)
    (h : ∀ φ, pieceEval φ key k ≤ pieceEval φ key' k') : pieceLe key k key' k' = true := by
  obtain ⟨q, hq, hle⟩ := exists_pieceLe hk (b := [(key', k')]) fun φ => by
    simp only [evalList]; have := h φ; omega
  simp only [List.mem_singleton] at hq
  subst hq; exact hle

theorem pieceLe_trans {key key' key'' : Key} {k k' k'' : Nat} (hk : key.2 = none → k ≠ 0)
    (h1 : pieceLe key k key' k' = true) (h2 : pieceLe key' k' key'' k'' = true) :
    pieceLe key k key'' k'' = true :=
  pieceLe_complete hk fun φ => Nat.le_trans (pieceLe_sound h1 φ) (pieceLe_sound h2 φ)

/-- Mutually dominating canonical pieces are equal. -/
theorem pieceLe_antisymm {key key' : Key} {k k' : Nat} (hk : KeyOK key) (hk' : KeyOK key')
    (h1 : pieceLe key k key' k' = true) (h2 : pieceLe key' k' key k = true) :
    key = key' ∧ k = k' := by
  obtain ⟨g, _ | x⟩ := key <;> obtain ⟨h, _ | y⟩ := key' <;>
    simp only [pieceLe, Bool.and_eq_true, decide_eq_true_eq, subsetNames_iff,
      List.contains_iff_mem, List.mem_cons, beq_iff_eq, Bool.false_eq_true,
      KeyOK] at h1 h2 hk hk'
  · obtain ⟨hkk, hs1⟩ := h1
    obtain ⟨hkk', hs2⟩ := h2
    refine ⟨?_, by omega⟩
    rw [Sorted.ext hk hk' fun z => ⟨hs2 z, hs1 z⟩]
  · obtain ⟨⟨rfl, hkk⟩, hs1⟩ := h1
    obtain ⟨⟨-, hkk'⟩, hs2⟩ := h2
    refine ⟨?_, by omega⟩
    have : g = h := Sorted.ext hk.1 hk'.1 fun z => by
      constructor
      · intro hz
        rcases hs2 z hz with rfl | hz'
        · exact absurd hz hk.2
        · exact hz'
      · intro hz
        rcases hs1 z hz with rfl | hz'
        · exact absurd hz hk'.2
        · exact hz'
    rw [this]

theorem length_filter_lt {α : Type} {P Q : α → Bool} : ∀ {L : List α},
    (∀ x ∈ L, P x = true → Q x = true) → ∀ y ∈ L, Q y = true → P y = false →
      (L.filter P).length < (L.filter Q).length
  | [], _, _, hy, _, _ => nomatch hy
  | x :: xs, hPQ, y, hy, hQ, hP => by
    have mono : ∀ {L : List α}, (∀ x ∈ L, P x = true → Q x = true) →
        (L.filter P).length ≤ (L.filter Q).length := by
      intro L h
      induction L with
      | nil => simp
      | cons z zs ih =>
        have := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
        simp only [List.filter_cons]
        have hz := h z List.mem_cons_self
        split <;> split <;> simp_all <;> omega
    have hxs : ∀ w ∈ xs, P w = true → Q w = true := fun w hw => hPQ w (List.mem_cons_of_mem _ hw)
    rcases List.mem_cons.mp hy with rfl | hy'
    · have := mono hxs
      simp only [List.filter_cons, hQ, hP]
      simp; omega
    · have := length_filter_lt hxs y hy' hQ hP
      simp only [List.filter_cons]
      have hx := hPQ x List.mem_cons_self
      split <;> split <;> simp_all <;> omega

theorem getElem?_minimize {m : NF} {key : Key} {k : Nat} :
    (NF.minimize m)[key]? = some k ↔ m[key]? = some k ∧
      ∀ key' k', m[key']? = some k' → key' ≠ key → pieceLe key k key' k' = false := by
  have hf : (NF.minimize m)[key]? = (m.filter (NF.undominated m))[key]? := by
    unfold NF.minimize
    split
    · next hall =>
      rw [Std.HashMap.getElem?_filter']
      cases h : m[key]? with
      | none => rfl
      | some k' =>
        have := (Std.HashMap.all_eq_true_iff_forall_mem_getElem.mp hall) key
          (Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [h]))
        rw [Std.HashMap.getElem_eq_get_getElem?] at this
        simp only [h, Option.get_some] at this
        simp [Option.filter, this]
    · rfl
  rw [hf]
  simp only [NF.undominated, Std.HashMap.getElem?_filter', Option.filter_eq_some_iff,
    Bool.not_eq_true', ← Std.HashMap.any_toList, List.any_eq_false,
    Std.HashMap.mem_toList_iff_getElem?_eq_some, Bool.and_eq_true, bne_iff_ne, ne_eq,
    not_and, Bool.not_eq_true, Prod.forall]

theorem minimize_sub {m : NF} {key : Key} {k : Nat} (h : (NF.minimize m)[key]? = some k) :
    m[key]? = some k := (getElem?_minimize.mp h).1

/-- Every piece is dominated by an undominated one. -/
theorem exists_max {m : NF} (hz : NoZero m) (hc : Canon m) {key : Key} {k : Nat}
    (h : m[key]? = some k) :
    ∃ key' k', (NF.minimize m)[key']? = some k' ∧ pieceLe key k key' k' = true := by
  let above (key : Key) (k : Nat) : Key × Nat → Bool := fun q => q.1 != key && pieceLe key k q.1 q.2
  suffices ∀ n key k, m[key]? = some k → (m.toList.filter (above key k)).length < n →
      ∃ key' k', (NF.minimize m)[key']? = some k' ∧ pieceLe key k key' k' = true from
    this _ key k h (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro key k h hn
    have hnz : key.2 = none → k ≠ 0 := by
      intro hn0 hk0; obtain ⟨g, x⟩ := key; simp only at hn0; subst hn0 hk0; exact hz g h
    by_cases hd : ∃ key' k', m[key']? = some k' ∧ key' ≠ key ∧ pieceLe key k key' k' = true
    · obtain ⟨key', k', h', hne, hle⟩ := hd
      have hlt : (m.toList.filter (above key' k')).length
          < (m.toList.filter (above key k)).length := by
        refine length_filter_lt (fun q hq hP => ?_) (key', k')
          (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h') ?_ ?_
        · simp only [above, Bool.and_eq_true, bne_iff_ne, ne_eq] at hP ⊢
          have hq' := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hq
          refine ⟨fun e => ?_, pieceLe_trans hnz hle hP.2⟩
          have : q.2 = k := by rw [e] at hq'; rw [hq'] at h; cases h; rfl
          have hle' := hP.2
          rw [e, this] at hle'
          exact hne (pieceLe_antisymm (hc _ _ h') (hc _ _ h) hle' hle).1
        · simp [above, hne, hle]
        · simp [above]
      obtain ⟨key'', k'', hmin, hle'⟩ := ih key' k' h' (by omega)
      exact ⟨key'', k'', hmin, pieceLe_trans hnz hle hle'⟩
    · refine ⟨key, k, getElem?_minimize.mpr ⟨h, fun key' k' h' hne => ?_⟩, pieceLe_refl _ _⟩
      cases hb : pieceLe key k key' k'
      · rfl
      · exact absurd ⟨key', k', h', hne, hb⟩ hd

theorem evalNF_minimize {m : NF} (hz : NoZero m) (hc : Canon m) (φ : Name → Nat) :
    evalNF φ (NF.minimize m) = evalNF φ m := by
  refine eq_of_le_iff fun n => ?_
  rw [evalNF_le_iff, evalNF_le_iff]
  constructor
  · intro H key k h
    obtain ⟨key', k', hmin, hle⟩ := exists_max hz hc h
    exact Nat.le_trans (pieceLe_sound hle φ) (H key' k' hmin)
  · exact fun H key k h => H key k (minimize_sub h)

theorem minimize_some {a b : NF} (hza : NoZero a) (hca : Canon a) (hzb : NoZero b)
    (hcb : Canon b) (hab : ∀ φ, evalNF φ a = evalNF φ b) {key : Key} {k : Nat}
    (h : (NF.minimize a)[key]? = some k) : (NF.minimize b)[key]? = some k := by
  obtain ⟨ha, hmax⟩ := getElem?_minimize.mp h
  have hnz : key.2 = none → k ≠ 0 := by
    intro hn0 hk0; obtain ⟨g, x⟩ := key; simp only at hn0; subst hn0 hk0; exact hza g ha
  -- a piece of `b` above `(key, k)`, and an undominated one above it
  obtain ⟨q, hq, hle⟩ := exists_pieceLe hnz (b := b.toList) fun φ => by
    rw [← evalNF, ← hab]; exact evalNF_le_iff.mp (Nat.le_refl _) key k ha
  have hq' := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hq
  obtain ⟨key2, k2, hmin2, hle2⟩ := exists_max hzb hcb hq'
  have h2 := minimize_sub hmin2
  have hnz2 : key2.2 = none → k2 ≠ 0 := by
    intro hn0 hk0; obtain ⟨g, x⟩ := key2; simp only at hn0; subst hn0 hk0; exact hzb g h2
  -- and a piece of `a` above that
  obtain ⟨q', hq'', hle3⟩ := exists_pieceLe hnz2 (b := a.toList) fun φ => by
    rw [← evalNF, hab]; exact evalNF_le_iff.mp (Nat.le_refl _) key2 k2 h2
  have hq3 := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hq''
  have h13 := pieceLe_trans hnz (pieceLe_trans hnz hle hle2) hle3
  have hkey : q'.1 = key := by
    refine Classical.byContradiction fun hne => ?_
    rw [hmax q'.1 q'.2 hq3 hne] at h13; cases h13
  have hk : q'.2 = k := by rw [hkey] at hq3; rw [hq3] at ha; cases ha; rfl
  rw [hkey, hk] at hle3
  obtain ⟨e1, e2⟩ := pieceLe_antisymm (hcb _ _ h2) (hca _ _ ha) hle3
    (pieceLe_trans hnz hle hle2)
  rw [← e1, ← e2]; exact hmin2

/-- Minimised normal forms equal at every assignment are equal maps. -/
theorem minimize_ext {a b : NF} (hza : NoZero a) (hca : Canon a) (hzb : NoZero b)
    (hcb : Canon b) (hab : ∀ φ, evalNF φ a = evalNF φ b) (key : Key) :
    (NF.minimize a)[key]? = (NF.minimize b)[key]? := by
  cases ha : (NF.minimize a)[key]? with
  | some k => rw [minimize_some hza hca hzb hcb hab ha]
  | none =>
    cases hb : (NF.minimize b)[key]? with
    | none => rfl
    | some k =>
      rw [minimize_some hzb hcb hza hca (fun φ => (hab φ).symm) hb] at ha; cases ha

theorem canon_eq_iff_equiv {a b : NF} :
    NF.canon a = NF.canon b ↔ Std.HashMap.Equiv (NF.minimize a) (NF.minimize b) := by
  constructor
  · intro h
    exact ⟨Std.ExtDHashMap.exact (congrArg Std.ExtHashMap.inner h)⟩
  · intro h
    exact congrArg Std.ExtHashMap.mk (Std.ExtDHashMap.sound h.1)

/-- Two normal forms, exact for `l` and `r`, have equal canonical forms
exactly when `l` and `r` are equal at every assignment. -/
theorem canon_eq_iff {l r : Level} {a b : NF} (hza : NoZero a) (hca : Canon a)
    (hzb : NoZero b) (hcb : Canon b) (hae : ∀ φ, evalNF φ a = eval φ l)
    (hbe : ∀ φ, evalNF φ b = eval φ r) :
    NF.canon a = NF.canon b ↔ ∀ φ, eval φ l = eval φ r := by
  constructor
  · intro h φ
    have hk : ∀ key, (NF.minimize a)[key]? = (NF.minimize b)[key]? := fun _ =>
      (canon_eq_iff_equiv.mp h).getElem?_eq
    have : evalNF φ (NF.minimize a) = evalNF φ (NF.minimize b) :=
      eq_of_le_iff fun n => by simp only [evalNF_le_iff, hk]
    rw [← hae, ← hbe, ← evalNF_minimize hza hca, ← evalNF_minimize hzb hcb, this]
  · intro h
    exact canon_eq_iff_equiv.mpr <| Std.HashMap.Equiv.of_forall_getElem?_eq
      (minimize_ext hza hca hzb hcb fun φ => by rw [hae, hbe, h])

/-! ### The canonical form -/

theorem normGo_all (l : Level) {memo : Memo} (hm : MemoOK memo) (hc : MemoCanon memo) :
    (MemoOK (normGo l none memo).2 ∧ MemoCanon (normGo l none memo).2)
      ∧ NoZero (normGo l none memo).1 ∧ Canon (normGo l none memo).1
      ∧ ∀ φ, evalNF φ (normGo l none memo).1 = eval φ l :=
  have h1 := normGo_none l hm
  have h2 := normGo_canon l none memo hc (by simp)
  ⟨⟨h1.1, h2.1⟩, h1.2.1, h2.2, h1.2.2⟩

theorem memoCanon_empty : MemoCanon Memo.empty := by simp [Memo.empty, MemoCanon]

/-- **The normal form is canonical**: equal exactly for levels equal at
every assignment. -/
theorem norm_eq_iff {l r : Level} : norm l = norm r ↔ ∀ φ, eval φ l = eval φ r := by
  obtain ⟨-, ha, hca, hae⟩ := normGo_all l memoOK_empty memoCanon_empty
  obtain ⟨-, hb, hcb, hbe⟩ := normGo_all r memoOK_empty memoCanon_empty
  exact canon_eq_iff ha hca hb hcb hae hbe

/-! ### The zero test -/

end ConLeche.Level

namespace ConLeche.PropWhen

/-! The readout of the zero-ness datum is sound. -/


private theorem beq_zero_and (x y : Nat) :
    ((x == 0) && (y == 0)) = (Max.max x y == 0) := by
  cases hx : x == 0 <;> cases hy : y == 0 <;> simp_all <;> omega

theorem zeronessOf_sound (φ : Name → Nat) :
    ∀ l : Level, (Level.zeronessOf l).holds φ = (Level.eval φ l == 0)
  | .zero => by simp [Level.zeronessOf, Level.eval]
  | .succ l => by simp [Level.zeronessOf, Level.eval]
  | .param n => by simp [Level.zeronessOf, Level.eval]
  | .max a b => by
    rw [Level.zeronessOf, holds_inter, zeronessOf_sound φ a,
      zeronessOf_sound φ b, beq_zero_and]
    rfl
  | .imax a b => by
    rw [Level.zeronessOf, zeronessOf_sound φ b]
    show _ = ((if Level.eval φ b = 0 then 0
      else Max.max (Level.eval φ a) (Level.eval φ b)) == 0)
    by_cases hb : Level.eval φ b = 0
    · simp [hb]
    · have hm : ¬ Max.max (Level.eval φ a) (Level.eval φ b) = 0 := by
        omega
      have h1 : (Level.eval φ b == 0) = false := by simpa using hb
      have h2 : (Max.max (Level.eval φ a) (Level.eval φ b) == 0) = false :=
        by simpa using hm
      rw [h1, ite_eq_right hb, h2]

end ConLeche.PropWhen

namespace ConLeche.Level

/-- A level zero at every valuation is seen to be: its zero-ness datum needs no
parameter to vanish. -/
theorem isAlwaysZero_of_eval {s : Level} (h : ∀ ψ : Name → Nat, Level.eval ψ s = 0) :
    s.isAlwaysZero = true := by
  have hh : ∀ ψ : Name → Nat, (Level.zeronessOf s).holds ψ = true := fun ψ => by
    rw [PropWhen.zeronessOf_sound, h ψ]; rfl
  unfold Level.isAlwaysZero
  generalize Level.zeronessOf s = pw at hh
  cases pw with
  | never => exact nomatch hh (fun _ => 0)
  | ifAllZero ps =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      have := hh (fun _ => 1)
      simp [PropWhen.holds] at this

theorem isAlwaysZero_iff {s : Level} : s.isAlwaysZero = true ↔ ∀ φ, eval φ s = 0 := by
  refine ⟨fun h φ => ?_, isAlwaysZero_of_eval⟩
  have hs := PropWhen.zeronessOf_sound φ s
  unfold Level.isAlwaysZero at h
  split at h
  · next he => rw [he] at hs; simpa [PropWhen.holds] using hs.symm
  · cases h

theorem isEquivNF_sound {l r : Level} (h : isEquivNF l r = true) :
    ∀ φ, eval φ l = eval φ r := by
  obtain ⟨⟨hm, hmc⟩, ha, hca, hae⟩ := normGo_all l memoOK_empty memoCanon_empty
  obtain ⟨-, hb, hcb, hbe⟩ := normGo_all r hm hmc
  have key := canon_eq_iff ha hca hb hcb hae hbe
  unfold isEquivNF at h
  split at h
  · rw [isAlwaysZero_iff] at h; simpa [eval] using h
  · simp only [Bool.and_eq_true, beq_iff_eq, key] at h
    exact h.2

/-- Levels equal at every assignment are syntactically equal or equal
by the canonical forms. -/
theorem isEquivNF_complete {l r : Level} (h : ∀ φ, eval φ l = eval φ r) :
    l = r ∨ isEquivNF l r = true := by
  obtain ⟨⟨hm, hmc⟩, ha, hca, hae⟩ := normGo_all l memoOK_empty memoCanon_empty
  obtain ⟨-, hb, hcb, hbe⟩ := normGo_all r hm hmc
  have key := canon_eq_iff ha hca hb hcb hae hbe
  unfold isEquivNF
  split
  · exact .inr (isAlwaysZero_iff.mpr fun φ => by simpa [eval] using h φ)
  · cases hs : (isSimple l && isSimple r)
    · refine .inr ?_
      simp only [Bool.not_false, Bool.true_and, beq_iff_eq, key]
      exact h
    · simp only [Bool.and_eq_true] at hs
      exact .inl (eq_of_simple hs.1 hs.2 h)

/-- **Completeness and soundness of `isEquiv`.** -/
theorem isEquiv_iff {l r : Level} : isEquiv l r = true ↔ ∀ φ, eval φ l = eval φ r := by
  simp only [isEquiv, Bool.or_eq_true]
  constructor
  · rintro ((h | h) | h)
    · intro φ; rw [eq_of_beq h]
    · exact flat_sound_eq h
    · exact isEquivNF_sound h
  · intro h
    rcases isEquivNF_complete h with h' | h'
    · exact .inl (.inl (by rw [h']; exact beq_self_eq_true r))
    · exact .inr h'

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
