module

public import ConLeche.SetModel.Ops
public import ConLeche.SetTheory.DefTactic

@[expose] public section

/-!
# Truth-value chains (task NOTERM, L1)

The set-level home of the propositions the inductive tier spells as `Term` chains: a list of
equations holding (`eqsTruth`, the index equations `eqChainAV`/`idxEqAV`/`iotaEqsAV`/
`holeEqsAV`), a list of propositions holding (`allTruth`, the conjunctions `andAV`/
`andChainAV`).  Each is one `truthVal`, so its API is `truthVal`'s: a truth value
(`_mem_univZero`, in every universe), a type, and the point is a member exactly when the
proposition holds (`pt_mem_…_iff`).  The bridges from the chains' set forms — a `Prop`-level
pair (`sigmaSet 0`), a negation (`piV P (fun _ => ∅)`), an implication chain over `eqv` — are
the `sigmaSet_zero_truth`/`piV_empty_eq`/`eqChainV_eq` lemmas.
-/

namespace ConLeche.SetModel

open SetTheory

universe u

variable {V : Type u} [SetTheory V]

/-! ## Truth values -/

/-- A truth value is a type. -/
theorem IsTy_truthVal (p : Prop) : IsTy (truthVal p : V) := Or.inl (truthVal_mem_univZero p)

/-- The point is a member of a truth value exactly when it holds. -/
theorem pt_mem_truthVal_iff {p : Prop} : (pt : V) ∈ˢ truthVal p ↔ p :=
  ⟨of_mem_truthVal, pt_mem_truthVal⟩

/-- **Every truth value is the truth value of its being inhabited.** -/
theorem eq_truthVal_of_mem_univZero {P : V} (hP : P ∈ˢ (univZero : V)) :
    P = truthVal ((pt : V) ∈ˢ P) := by
  refine SetTheory.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · have := eq_pt_of_mem_univZero hP hz
    subst this
    exact pt_mem_truthVal hz
  · obtain ⟨hp, rfl⟩ := mem_truthVal.mp hz
    exact hp

/-- An inhabited truth value holds the point. -/
theorem pt_mem_of_mem_univZero {P x : V} (hP : P ∈ˢ (univZero : V)) (hx : x ∈ˢ P) :
    (pt : V) ∈ˢ P := eq_pt_of_mem_univZero hP hx ▸ hx

/-- **The `Prop`-level pair of two truth values is their conjunction.** -/
theorem sigmaSet_zero_truth {P : V} {Q : V → V} {hS : HasSigmaPairs P Q}
    (hP : P ∈ˢ (univZero : V)) (hQ : ∀ x, x ∈ˢ P → Q x ∈ˢ (univZero : V)) :
    sigmaSet 0 P Q hS = truthVal ((pt : V) ∈ˢ P ∧ (pt : V) ∈ˢ Q pt) := by
  rw [sigmaSet_zero]
  refine truthVal_congr ⟨fun ⟨x, hx, y, hy⟩ => ?_, fun ⟨h1, h2⟩ => ⟨pt, h1, pt, h2⟩⟩
  have hxp := eq_pt_of_mem_univZero hP hx
  subst hxp
  exact ⟨hx, pt_mem_of_mem_univZero (hQ _ hx) hy⟩

/-- **A function space into `∅` is the negation.** -/
theorem piV_empty_eq (P : V) : (piV P fun _ => (empty : V)) = truthVal (∀ x, ¬ x ∈ˢ P) := by
  rw [piV_eq_zero fun _ _ => empty_mem_univZero', piR_zero]
  exact truthVal_congr ⟨fun h x hx => by obtain ⟨y, hy⟩ := h x hx; exact not_mem_empty y hy,
    fun h x hx => absurd hx (h x)⟩
where
  empty_mem_univZero' : (empty : V) ∈ˢ (univZero : V) := univ_zero (V := V) ▸ empty_mem_univ 0

/-- A function space of a truth value into a truth value is the implication. -/
theorem piV_truth_eq {P Q : V} (hP : P ∈ˢ (univZero : V)) (hQ : Q ∈ˢ (univZero : V)) :
    (piV P fun _ => Q) = truthVal ((pt : V) ∈ˢ P → (pt : V) ∈ˢ Q) := by
  rw [piV_eq_zero fun _ _ => hQ, piR_zero]
  refine truthVal_congr ⟨fun h hp => ?_, fun h x hx => ⟨pt, h (pt_mem_of_mem_univZero hP hx)⟩⟩
  obtain ⟨y, hy⟩ := h pt hp
  exact pt_mem_of_mem_univZero hQ hy

/-! ## Lists of propositions -/

/-- **The truth value of every proposition of a list holding.** -/
noncomputable def allTruth (ps : List Prop) : V := truthVal (∀ p ∈ ps, p)

theorem allTruth_nil : (allTruth [] : V) = unitSet := truthVal_eq_unitSet fun _ h => nomatch h

theorem allTruth_cons (p : Prop) (ps : List Prop) :
    (allTruth (p :: ps) : V) = truthVal (p ∧ ∀ q ∈ ps, q) := by
  unfold allTruth
  exact truthVal_congr ⟨fun h => ⟨h p List.mem_cons_self, fun q hq => h q (List.mem_cons_of_mem _ hq)⟩,
    fun ⟨h1, h2⟩ q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ h1) (h2 q)⟩

theorem allTruth_append (ps qs : List Prop) :
    (allTruth (ps ++ qs) : V) = truthVal ((∀ p ∈ ps, p) ∧ ∀ q ∈ qs, q) := by
  unfold allTruth
  exact truthVal_congr ⟨fun h => ⟨fun p hp => h p (List.mem_append_left _ hp),
    fun q hq => h q (List.mem_append_right _ hq)⟩,
    fun ⟨h1, h2⟩ p hp => (List.mem_append.mp hp).elim (h1 p) (h2 p)⟩

theorem allTruth_mem_univZero (ps : List Prop) : (allTruth ps : V) ∈ˢ (univZero : V) :=
  truthVal_mem_univZero _

theorem allTruth_mem_univ (ps : List Prop) (w : Nat) : (allTruth ps : V) ∈ˢ (univ w : V) :=
  truthVal_mem_univ_all _ w

theorem IsTy_allTruth (ps : List Prop) : IsTy (allTruth ps : V) := IsTy_truthVal _

theorem pt_mem_allTruth_iff {ps : List Prop} : (pt : V) ∈ˢ allTruth ps ↔ ∀ p ∈ ps, p :=
  pt_mem_truthVal_iff

theorem mem_allTruth {ps : List Prop} {x : V} (hx : x ∈ˢ allTruth ps) : x = pt ∧ ∀ p ∈ ps, p :=
  ⟨eq_pt_of_mem_truthVal hx, of_mem_truthVal hx⟩

@[fo_def] theorem DefFun.allTruth_map_apply {α : Type _} {k : Nat} (l : List α)
    {R : α → (Fin k → V) → Prop} (hR : ∀ x ∈ l, DefRel k (R x)) :
    DefFun k fun env => (allTruth (l.map fun x => R x env) : V) :=
  DefFun.truthVal_apply ((DefRel.listForall l hR).congr fun _ =>
    ⟨fun h p hp => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact h x hx,
     fun h x hx => h _ (List.mem_map.mpr ⟨x, hx, rfl⟩)⟩)

@[fo_def] theorem DefFun.allTruth_map_range_apply {k : Nat} (n : Nat)
    {R : Nat → (Fin k → V) → Prop} (hR : ∀ i, i < n → DefRel k (R i)) :
    DefFun k fun env => (allTruth ((List.range n).map fun i => R i env) : V) :=
  DefFun.allTruth_map_apply (List.range n) fun i hi => hR i (List.mem_range.mp hi)

/-! ## Equations -/

/-- **The truth value of two value lists being equal** (the index equations). -/
noncomputable def eqsTruth (as bs : List V) : V := truthVal (as = bs)

/-- At equal lengths, the lists' equality is the equations' conjunction, position by
position. -/
theorem eqsTruth_eq_zip {as bs : List V} (hl : as.length = bs.length) :
    eqsTruth as bs = truthVal (∀ p ∈ as.zip bs, p.1 = p.2) := by
  unfold eqsTruth
  refine truthVal_congr ⟨fun h p hp => ?_, fun h => ?_⟩
  · subst h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    simp
  · apply List.ext_getElem hl
    intro i h1 h2
    have := h (as[i], bs[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
    exact this

theorem eqsTruth_nil : eqsTruth ([] : List V) [] = unitSet := truthVal_eq_unitSet rfl

theorem eqsTruth_cons (a b : V) (as bs : List V) :
    eqsTruth (a :: as) (b :: bs) = truthVal (a = b ∧ as = bs) := by
  unfold eqsTruth; exact truthVal_congr List.cons_eq_cons

theorem eqsTruth_append {as bs cs ds : List V} (hl : as.length = cs.length) :
    eqsTruth (as ++ bs) (cs ++ ds) = truthVal (as = cs ∧ bs = ds) := by
  unfold eqsTruth; exact truthVal_congr (List.append_inj_iff hl)
where
  List.append_inj_iff {as bs cs ds : List V} (hl : as.length = cs.length) :
      as ++ bs = cs ++ ds ↔ as = cs ∧ bs = ds :=
    ⟨fun h => List.append_inj h hl, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

theorem eqsTruth_mem_univZero (as bs : List V) : eqsTruth as bs ∈ˢ (univZero : V) :=
  truthVal_mem_univZero _

theorem eqsTruth_mem_univ (as bs : List V) (w : Nat) : eqsTruth as bs ∈ˢ (univ w : V) :=
  truthVal_mem_univ_all _ w

theorem IsTy_eqsTruth (as bs : List V) : IsTy (eqsTruth as bs) := IsTy_truthVal _

theorem pt_mem_eqsTruth_iff {as bs : List V} : (pt : V) ∈ˢ eqsTruth as bs ↔ as = bs :=
  pt_mem_truthVal_iff

theorem mem_eqsTruth {as bs : List V} {x : V} (hx : x ∈ˢ eqsTruth as bs) : x = pt ∧ as = bs :=
  ⟨eq_pt_of_mem_truthVal hx, of_mem_truthVal hx⟩

@[fo_def] theorem DefFun.eqsTruth_apply {k n : Nat} {L1 L2 : (Fin k → V) → List V}
    (h1 : DefList k n L1) (h2 : DefList k n L2) :
    DefFun k fun env => eqsTruth (L1 env) (L2 env) := by
  refine DefFun.truthVal_apply ((DefRel.finForall_lt (n := n) fun i hi =>
    DefRel.eq_apply (h1.getD i hi) (h2.getD i hi)).congr fun env => ?_)
  constructor
  · intro h
    refine List.ext_getElem (by rw [h1.length env, h2.length env]) fun i hi1 hi2 => ?_
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi2] using h i (by rw [← h1.length env]; exact hi1)
  · intro h i _
    rw [h]

/-- **The implication chain of equations into `∅`** (the set form of `eqChainAV`):
`(e₀ = ı₀) → (e₁ = ı₁) → … → ∅`. -/
noncomputable def eqChainV : List (V × V) → V
  | [] => empty
  | (a, b) :: r => piV (eqv a b) fun _ => eqChainV r

theorem eqChainV_mem_univZero : ∀ eqs : List (V × V), eqChainV eqs ∈ˢ (univZero : V)
  | [] => univ_zero (V := V) ▸ empty_mem_univ 0
  | (a, b) :: r => by
    show (piV (eqv a b) fun _ => eqChainV r) ∈ˢ _
    rw [piV_eq_zero fun _ _ => eqChainV_mem_univZero r]
    exact piR_zero_mem_univZero

/-- **The chain is the truth value of some equation failing.** -/
theorem eqChainV_eq : ∀ eqs : List (V × V),
    eqChainV eqs = truthVal (¬ ∀ p ∈ eqs, p.1 = p.2)
  | [] => (truthVal_eq_empty fun h => h fun _ hp => nomatch hp).symm
  | (a, b) :: r => by
    show (piV (eqv a b) fun _ => eqChainV r) = _
    rw [piV_truth_eq (eqv_mem_univZero a b) (eqChainV_mem_univZero r), eqChainV_eq r]
    unfold eqv
    refine truthVal_congr ⟨fun h hall => ?_, fun h hab => ?_⟩
    · exact of_mem_truthVal (h (pt_mem_truthVal (hall (a, b) List.mem_cons_self)))
        fun p hp => hall p (List.mem_cons_of_mem _ hp)
    · refine pt_mem_truthVal fun hall => h ?_
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact of_mem_truthVal hab
      · exact hall p hp'

/-- **The negated chain is the equations' conjunction** (the set form of `idxEqAV`). -/
theorem piV_eqChainV_empty (eqs : List (V × V)) :
    (piV (eqChainV eqs) fun _ => (empty : V)) = truthVal (∀ p ∈ eqs, p.1 = p.2) := by
  rw [piV_empty_eq, eqChainV_eq]
  refine truthVal_congr ⟨fun h => Classical.byContradiction fun hn => h pt (pt_mem_truthVal hn),
    fun h x hx => of_mem_truthVal hx h⟩

/-- **`pt` inhabits a function space whose fibres are inhabited truth values** (the
canonical proof of a ∀ over propositions). -/
theorem pt_mem_piV_truth {A : V} {B : V → V} {hS : HasSigmaPairs A B}
    (h : ∀ x, x ∈ˢ A → B x ∈ˢ (univZero : V) ∧ (pt : V) ∈ˢ B x) :
    (pt : V) ∈ˢ piV A B hS := by
  rw [piV_eq_zero fun x hx => (h x hx).1]
  exact pt_mem_piR_zero_of fun x hx => (h x hx).2

/-- **Two mutually inverse implications identify their propositions** (`propext` on sets). -/
theorem prop_eq_of_impls {A B f g : V} (hA : A ∈ˢ (univ 0 : V)) (hB : B ∈ˢ (univ 0 : V))
    (hf : f ∈ˢ piV A fun _ => B) (hg : g ∈ˢ piV B fun _ => A) : A = B := by
  refine prop_ext hA hB (fun hptA => ?_) (fun hptB => ?_)
  · have h1 := app_mem_piV hf hptA
    rwa [mem_univ_zero hB h1] at h1
  · have h1 := app_mem_piV hg hptB
    rwa [mem_univ_zero hA h1] at h1

end ConLeche.SetModel
