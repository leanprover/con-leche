module

public import ConLeche.SetTheory.Derive.Univ
@[expose] public section

namespace ConLeche.SetTheory

universe u

variable {V : Type u} [SetTheory V]

structure GraphRecKit (ℓ : Nat) (U : V) (R : Type u) where
  /-- `u` decodes as `d`. -/
  Dec : V → R → Prop
  /-- the recursive calls' majors at a decoding -/
  pred : R → V
  /-- the bound: the conclusion at the major -/
  B : V → V
  /-- the step: the rule's right-hand side at a decoding, the `ih`s read off `g` -/
  st : R → V → V

structure GraphRecKit.Sound {ℓ : Nat} {U : V} {R : Type u} (K : GraphRecKit ℓ U R) : Prop where
  hpred : ∀ u, u ∈ˢ U → ∀ d, K.Dec u d → K.pred d ⊆ˢ U
  hB : ∀ u, u ∈ˢ U → K.B u ∈ˢ (univ ℓ : V)
  hst : ∀ u, u ∈ˢ U → ∀ d, K.Dec u d → ∀ g,
    (∀ j, j ∈ˢ K.pred d → app g j ∈ˢ K.B j) → K.st d g ∈ˢ K.B u
  huniq : ∀ u, u ∈ˢ U → ∀ d d', K.Dec u d → K.Dec u d' →
    d = d' ∨ ∀ v v', v ∈ˢ K.B u → v' ∈ˢ K.B u → v = v'
  ind : ∀ P : V → Prop,
    (∀ u, u ∈ˢ U → (∃ d, K.Dec u d ∧ ∀ j, j ∈ˢ K.pred d → P j) → P u) → ∀ u, u ∈ˢ U → P u

/-- `huniq` from unique decodings (regimes WF and SQ). -/
theorem huniq_of_dec {R : Type u} {U : V} {Dec : V → R → Prop} {B : V → V}
    (h : ∀ u, u ∈ˢ U → ∀ d d', Dec u d → Dec u d' → d = d') :
    ∀ u, u ∈ˢ U → ∀ d d', Dec u d → Dec u d' →
      d = d' ∨ ∀ v v', v ∈ˢ B u → v' ∈ˢ B u → v = v' :=
  fun u hu d d' hd hd' => Or.inl (h u hu d d' hd hd')

/-- `huniq` from a propositional bound (regime IND, `ℓ = 0`). -/
theorem huniq_of_prop {R : Type u} {U : V} {Dec : V → R → Prop} {B : V → V}
    (h : ∀ u, u ∈ˢ U → B u ∈ˢ (univ 0 : V)) :
    ∀ u, u ∈ˢ U → ∀ d d', Dec u d → Dec u d' →
      d = d' ∨ ∀ v v', v ∈ˢ B u → v' ∈ˢ B u → v = v' :=
  fun u hu _ _ _ _ => Or.inr fun _ _ hv hv' =>
    (eq_pt_of_mem_univZero (univ_zero (V := V) ▸ h u hu) hv).trans
      (eq_pt_of_mem_univZero (univ_zero (V := V) ▸ h u hu) hv').symm

namespace GraphRecKit

variable {ℓ : Nat} {U : V} {R : Type u} (K : GraphRecKit ℓ U R)

inductive Eval : V → V → Prop
  | step {u : V} {d : R} {f : V → V} :
    u ∈ˢ U → K.Dec u d → (∀ j, j ∈ˢ K.pred d → Eval j (f j)) →
    Eval u (K.st d (graph f (K.pred d)))

theorem Eval.mem (s : K.Sound) {u v : V} (h : K.Eval u v) : v ∈ˢ K.B u := by
  induction h with
  | step hu hd _ ih =>
    apply s.hst _ hu _ hd
    intro j hj
    rw [app_graph hj]
    exact ih j hj

theorem Eval.unique (s : K.Sound) {u v w : V} (h : K.Eval u v) (h' : K.Eval u w) : v = w := by
  induction h generalizing w with
  | @step u d f hu hd hf ih =>
    cases h' with
    | @step _ e g _ he hg =>
      rcases s.huniq u hu d e hd he with rfl | hs
      · exact congrArg (K.st d) (graph_congr fun j hj => ih j hj (hg j hj))
      · exact hs _ _ (Eval.mem K s (.step hu hd hf)) (Eval.mem K s (.step hu he hg))

noncomputable def recAt (u : V) : V :=
  open Classical in
  if h : ∃ v, K.Eval u v then h.choose else pt

theorem eval_recAt (s : K.Sound) : ∀ u, u ∈ˢ U → K.Eval u (K.recAt u) := by
  refine s.ind (fun u => K.Eval u (K.recAt u)) ?_
  intro u hu ⟨d, hd, ih⟩
  have h : ∃ v, K.Eval u v := ⟨_, .step (f := K.recAt) hu hd ih⟩
  rw [recAt, dite_eq_left h]
  exact h.choose_spec

theorem rec_mem_B (s : K.Sound) {u : V} (hu : u ∈ˢ U) : K.recAt u ∈ˢ K.B u :=
  Eval.mem K s (K.eval_recAt s u hu)

theorem rec_eq (s : K.Sound) {u : V} {d : R} (hu : u ∈ˢ U) (hd : K.Dec u d) :
    K.recAt u = K.st d (graph K.recAt (K.pred d)) :=
  Eval.unique K s (K.eval_recAt s u hu)
    (.step hu hd fun j hj => K.eval_recAt s j (s.hpred u hu d hd j hj))

end GraphRecKit

end ConLeche.SetTheory
