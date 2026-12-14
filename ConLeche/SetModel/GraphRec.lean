module

public import ConLeche.SetTheory.Derive.Univ
@[expose] public section

namespace ConLeche.SetTheory

universe u

variable {V : Type u} [SetTheory V]

variable {ι : Type u}

structure Branches (ι R : Type u) where
  Pos : R → Type u
  child : (d : R) → Pos d → ι

structure IndexedContainer (ι R : Type u) extends Branches ι R where
  /-- `u` decodes as `d`. -/
  Dec : ι → R → Prop

def IndexedContainer.Induction {R : Type u} (C : IndexedContainer ι R) (U : ι → Prop) : Prop :=
  ∀ P : ι → Prop,
    (∀ u, U u → (∃ d, C.Dec u d ∧ ∀ p, U (C.child d p) → P (C.child d p)) → P u) →
    ∀ u, U u → P u

structure FamilyRecursor (V : Type u) (ℓ : Nat) (U : ι → Prop) (R : Type u)
    extends IndexedContainer ι R where
  /-- the bound: the conclusion at the major -/
  B : ι → V
  /-- the step: the rule's right-hand side at a decoding, the `ih`s read off `g` -/
  st : (d : R) → (Pos d → V) → V

variable {ℓ : Nat} {U : ι → Prop} {R : Type u}

structure FamilyRecursor.Sound (K : FamilyRecursor V ℓ U R) : Prop where
  hB : ∀ u, U u → K.B u ∈ˢ (univ ℓ : V)
  closed : ∀ u, U u → ∀ d, K.Dec u d → ∀ p, U (K.child d p)
  hst : ∀ u, U u → ∀ d, K.Dec u d → ∀ g,
    (∀ p, g p ∈ˢ K.B (K.child d p)) → K.st d g ∈ˢ K.B u
  huniq : ∀ u, U u → ∀ d d', K.Dec u d → K.Dec u d' →
    d = d' ∨ ∀ v v', v ∈ˢ K.B u → v' ∈ˢ K.B u → v = v'
  ind : K.Induction U

namespace FamilyRecursor

variable (K : FamilyRecursor V ℓ U R)

inductive Eval : ι → V → Prop
  | step {u : ι} {d : R} {f : K.Pos d → V} :
    U u → K.Dec u d → (∀ p, Eval (K.child d p) (f p)) → Eval u (K.st d f)

theorem Eval.mem (s : K.Sound) {u : ι} {v : V} (h : K.Eval u v) : v ∈ˢ K.B u := by
  induction h with
  | step hu hd _ ih => exact s.hst _ hu _ hd _ ih

theorem Eval.unique (s : K.Sound) {u : ι} {v w : V} (h : K.Eval u v) (h' : K.Eval u w) : v = w := by
  induction h generalizing w with
  | @step u d f hu hd hf ih =>
    cases h' with
    | @step _ e g _ he hg =>
      rcases s.huniq u hu d e hd he with rfl | hs
      · exact congrArg (K.st d) (funext fun p => ih p (hg p))
      · exact hs _ _ (Eval.mem K s (.step hu hd hf)) (Eval.mem K s (.step hu he hg))

noncomputable def recAt (u : ι) : V :=
  open Classical in
  if h : ∃ v, K.Eval u v then h.choose else pt

theorem eval_recAt (s : K.Sound) : ∀ u, U u → K.Eval u (K.recAt u) := by
  refine s.ind (fun u => K.Eval u (K.recAt u)) ?_
  intro u hu ⟨d, hd, ih⟩
  have h : ∃ v, K.Eval u v :=
    ⟨_, .step (f := fun p => K.recAt (K.child d p)) hu hd fun p => ih p (s.closed u hu d hd p)⟩
  rw [recAt, dite_eq_left h]
  exact h.choose_spec

theorem rec_mem_B (s : K.Sound) {u : ι} (hu : U u) : K.recAt u ∈ˢ K.B u :=
  Eval.mem K s (K.eval_recAt s u hu)

noncomputable def foldStep (d : R) : V :=
  K.st d fun p => K.recAt (K.child d p)

theorem rec_eq (s : K.Sound) {u : ι} {d : R} (hu : U u) (hd : K.Dec u d) :
    K.recAt u = K.foldStep d :=
  Eval.unique K s (K.eval_recAt s u hu)
    (.step hu hd fun p => K.eval_recAt s _ (s.closed u hu d hd p))

end FamilyRecursor

end ConLeche.SetTheory
