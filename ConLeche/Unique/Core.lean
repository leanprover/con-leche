module

public import ConLeche.SetTheory.Derive.Univ

public section

/-!
# Two algebras with eliminators are isomorphic (task #643, the abstract core)

The set-level heart of the uniqueness theorem, with no syntax.  A **signature** `Sig` describes
an inductive family as the checker's positivity walk leaves it: classes `c < K` (the block's
members and, at a nested block, its auxiliary container classes), each with its index
tuples `I c` (a predicate on lists of values); constructors `j < nC c`, each with its
*shapes* `S c j` (the tuples of its ordinary fields, as lists), a result index `res c j s`,
and recursive fields `r < nR c j`, each a family over the position tuples `P c j s r` landing in class `tg c j r` at index `ix c j s r a`.

An **algebra** `Alg` over a signature has carriers `X c i` and constructor maps
`ctor c j s rv`, the recursive fields given as functions `rv r` on their positions.  It has an
**eliminator at level `ℓ`** (`Alg.ElimAt`) when every motive into `univ ℓ` and every typed
family of minor premises have a recursor computing by the ι equations.

The theorem (`iso`): two algebras over one signature, each with eliminators at `0` and at a
level `w` holding the other's carriers, are related by the least constructor-respecting
relation `Rel`, and on every fibre `Rel` is the graph of a bijection.  The proof is the
initiality argument: the recursor at the motive "the other carrier" and the minors "the
other constructor" gives `f`, symmetrically `g`, and the recursor at `Prop` motives
(induction) shows `g ∘ f` and `f ∘ g` the identity.  No well-foundedness is used.  The same
induction shows a recursor unique given its ι equations (`rec_unique`).
-/

namespace ConLeche.Unique

open ConLeche.SetTheory

universe u

/-- **A signature**: classes with index tuples, constructors with shapes, result indices and
recursive fields (see the module docstring). -/
structure Sig (V : Type u) where
  /-- the number of classes -/
  K : Nat
  /-- class `c`'s index tuples -/
  I : Nat → List V → Prop
  /-- class `c`'s constructor count -/
  nC : Nat → Nat
  /-- constructor `(c, j)`'s shapes: the tuples of its ordinary fields -/
  S : Nat → Nat → List V → Prop
  /-- constructor `(c, j)`'s result index at a shape -/
  res : Nat → Nat → List V → List V
  /-- constructor `(c, j)`'s recursive field count -/
  nR : Nat → Nat → Nat
  /-- recursive field `r`'s positions at a shape -/
  P : Nat → Nat → List V → Nat → List V → Prop
  /-- recursive field `r`'s class -/
  tg : Nat → Nat → Nat → Nat
  /-- recursive field `r`'s index at a shape and a position -/
  ix : Nat → Nat → List V → Nat → List V → List V

variable {V : Type u} [SetTheory V]

namespace Sig

variable (G : Sig V)

/-- **A signature is well formed**: result indices are indices, recursive fields land at
classes and at their indices. -/
structure WF : Prop where
  res_mem : ∀ c j s, c < G.K → j < G.nC c → G.S c j s → G.I c (G.res c j s)
  tg_lt : ∀ c j r, c < G.K → j < G.nC c → r < G.nR c j → G.tg c j r < G.K
  ix_mem : ∀ c j s r a, c < G.K → j < G.nC c → G.S c j s → r < G.nR c j →
    G.P c j s r a → G.I (G.tg c j r) (G.ix c j s r a)

/-- Recursive field values `rv` lie in the carriers `X` at their positions. -/
@[expose] def RecOk (X : Nat → List V → V) (c j : Nat) (s : List V) (rv : Nat → List V → V) : Prop :=
  ∀ r, r < G.nR c j → ∀ a, G.P c j s r a → rv r a ∈ˢ X (G.tg c j r) (G.ix c j s r a)

/-- Two families of recursive field values agree at their positions. -/
@[expose] def Agree (c j : Nat) (s : List V) (rv rv' : Nat → List V → V) : Prop :=
  ∀ r, r < G.nR c j → ∀ a, G.P c j s r a → rv r a = rv' r a

end Sig

/-- **An algebra** over a signature: carriers and constructor maps. -/
structure Alg (G : Sig V) where
  /-- class `c`'s carrier at index `i` -/
  X : Nat → List V → V
  /-- constructor `(c, j)` at a shape and recursive field values -/
  ctor : Nat → Nat → List V → (Nat → List V → V) → V

namespace Alg

variable {G : Sig V} (A : Alg G)

/-- **The constructors are typed and read the recursive fields at their positions only.** -/
structure Ok : Prop where
  ctor_mem : ∀ c j s rv, c < G.K → j < G.nC c → G.S c j s → G.RecOk A.X c j s rv →
    A.ctor c j s rv ∈ˢ A.X c (G.res c j s)
  ctor_congr : ∀ c j s rv rv', G.Agree c j s rv rv' → A.ctor c j s rv = A.ctor c j s rv'

/-- **Minor premises** for the motive `F`: typed, and reading the recursive fields and the
inductive hypotheses at their positions only. -/
structure Minors (F : Nat → List V → V → V)
    (mn : Nat → Nat → List V → (Nat → List V → V) → (Nat → List V → V) → V) : Prop where
  mem : ∀ c j s rv ih, c < G.K → j < G.nC c → G.S c j s → G.RecOk A.X c j s rv →
    (∀ r, r < G.nR c j → ∀ a, G.P c j s r a →
      ih r a ∈ˢ F (G.tg c j r) (G.ix c j s r a) (rv r a)) →
    mn c j s rv ih ∈ˢ F c (G.res c j s) (A.ctor c j s rv)
  congr : ∀ c j s rv rv' ih ih', G.Agree c j s rv rv' → G.Agree c j s ih ih' →
    mn c j s rv ih = mn c j s rv' ih'

/-- **A recursor** for the motive `F` and the minors `mn`: typed, computing by the ι
equations. -/
structure IsRec (F : Nat → List V → V → V)
    (mn : Nat → Nat → List V → (Nat → List V → V) → (Nat → List V → V) → V)
    (rec : Nat → List V → V → V) : Prop where
  mem : ∀ c, c < G.K → ∀ i, G.I c i → ∀ x, x ∈ˢ A.X c i → rec c i x ∈ˢ F c i x
  iota : ∀ c j s rv, c < G.K → j < G.nC c → G.S c j s → G.RecOk A.X c j s rv →
    rec c (G.res c j s) (A.ctor c j s rv) =
      mn c j s rv (fun r a => rec (G.tg c j r) (G.ix c j s r a) (rv r a))

/-- **An eliminator at level `ℓ`**: every motive into `univ ℓ` and every family of minor
premises has a recursor. -/
@[expose] def ElimAt (ℓ : Nat) : Prop :=
  ∀ (F : Nat → List V → V → V) (mn : Nat → Nat → List V → (Nat → List V → V) → (Nat → List V → V) → V),
    (∀ c, c < G.K → ∀ i, G.I c i → ∀ x, x ∈ˢ A.X c i → F c i x ∈ˢ (univ ℓ : V)) →
    A.Minors F mn → ∃ rec, A.IsRec F mn rec

variable {A}

/-- **Induction**, from the eliminator at `0`: the recursor at the motive
`truthVal (Q c i x)`. -/
theorem ind (h0 : A.ElimAt 0) (Q : Nat → List V → V → Prop)
    (step : ∀ c j s rv, c < G.K → j < G.nC c → G.S c j s → G.RecOk A.X c j s rv →
      (∀ r, r < G.nR c j → ∀ a, G.P c j s r a →
        Q (G.tg c j r) (G.ix c j s r a) (rv r a)) →
      Q c (G.res c j s) (A.ctor c j s rv)) :
    ∀ c, c < G.K → ∀ i, G.I c i → ∀ x, x ∈ˢ A.X c i → Q c i x := by
  obtain ⟨rec, hrec⟩ := h0 (fun c i x => truthVal (Q c i x)) (fun _ _ _ _ _ => pt)
    (fun _ _ _ _ _ _ => univ_zero (V := V) ▸ truthVal_mem_univZero _)
    ⟨fun c j s rv ih hc hj hs hrv hih =>
      pt_mem_truthVal (step c j s rv hc hj hs hrv fun r hr a ha => of_mem_truthVal (hih r hr a ha)),
     fun _ _ _ _ _ _ _ _ _ => rfl⟩
  exact fun c hc i hi x hx => of_mem_truthVal (hrec.mem c hc i hi x hx)

/-- **Every member of a carrier is a constructor application.** -/
theorem cases (h0 : A.ElimAt 0) {c : Nat} (hc : c < G.K) {i : List V}
    (hi : G.I c i) {x : V} (hx : x ∈ˢ A.X c i) :
    ∃ j s rv, j < G.nC c ∧ G.S c j s ∧ G.RecOk A.X c j s rv ∧ i = G.res c j s ∧
      x = A.ctor c j s rv :=
  ind h0 (fun c i x => ∃ j s rv, j < G.nC c ∧ G.S c j s ∧ G.RecOk A.X c j s rv ∧
      i = G.res c j s ∧ x = A.ctor c j s rv)
    (fun _ j s rv _ hj hs hrv _ => ⟨j, s, rv, hj, hs, hrv, rfl, rfl⟩) c hc i hi x hx

/-- **A recursor is unique** given its ι equations (by induction). -/
theorem rec_unique (h0 : A.ElimAt 0) {F : Nat → List V → V → V}
    {mn : Nat → Nat → List V → (Nat → List V → V) → (Nat → List V → V) → V} (hmn : A.Minors F mn)
    {rec₁ rec₂ : Nat → List V → V → V} (h₁ : A.IsRec F mn rec₁) (h₂ : A.IsRec F mn rec₂) :
    ∀ c, c < G.K → ∀ i, G.I c i → ∀ x, x ∈ˢ A.X c i → rec₁ c i x = rec₂ c i x :=
  ind h0 (fun c i x => rec₁ c i x = rec₂ c i x) fun c j s rv hc hj hs hrv ih => by
    rw [h₁.iota c j s rv hc hj hs hrv, h₂.iota c j s rv hc hj hs hrv]
    exact hmn.congr c j s rv rv _ _ (fun _ _ _ _ => rfl) ih

end Alg

/-! ## The relation and the theorem -/

/-- **The least constructor-respecting relation** between two algebras over one signature: it
relates `A.ctor c j s rv` to `B.ctor c j s rv'` — the same constructor at the same ordinary
fields — whenever the recursive fields are related at every position. -/
inductive Rel {G : Sig V} (A B : Alg G) : Nat → List V → V → V → Prop
  | mk {c j : Nat} {s : List V} {rv rv' : Nat → List V → V} :
    c < G.K → j < G.nC c → G.S c j s → G.RecOk A.X c j s rv → G.RecOk B.X c j s rv' →
    (∀ r, r < G.nR c j → ∀ a, G.P c j s r a →
      Rel A B (G.tg c j r) (G.ix c j s r a) (rv r a) (rv' r a)) →
    Rel A B c (G.res c j s) (A.ctor c j s rv) (B.ctor c j s rv')

/-- **`R` is the graph of a bijection from `X` onto `Y`.** -/
structure IsBij (R : V → V → Prop) (X Y : V) : Prop where
  dom : ∀ x y, R x y → x ∈ˢ X ∧ y ∈ˢ Y
  total : ∀ x, x ∈ˢ X → ∃ y, R x y
  onto : ∀ y, y ∈ˢ Y → ∃ x, R x y
  func : ∀ x y y', R x y → R x y' → y = y'
  inj : ∀ x x' y, R x y → R x' y → x = x'

section Iso

variable {G : Sig V} {A B : Alg G} {w : Nat}

/-- **The comparison map** of `A` into `B`: the recursor of `A` at the motive `B.X` and the
minors `B.ctor`. -/
theorem exists_hom (hA : A.ElimAt w) (hB : B.Ok)
    (hXB : ∀ c, c < G.K → ∀ i, G.I c i → B.X c i ∈ˢ (univ w : V)) :
    ∃ f, A.IsRec (fun c i _ => B.X c i) (fun c j s _ ih => B.ctor c j s ih) f :=
  hA _ _ (fun c hc i hi _ _ => hXB c hc i hi)
    ⟨fun c j s _ ih hc hj hs _ hih => hB.ctor_mem c j s ih hc hj hs hih,
     fun c j s _ _ _ _ _ hih => hB.ctor_congr c j s _ _ hih⟩

/-- The comparison map's typing and ι equation, unfolded. -/
theorem hom_recOk (hW : G.WF) {f : Nat → List V → V → V}
    (hf : A.IsRec (fun c i _ => B.X c i) (fun c j s _ ih => B.ctor c j s ih) f)
    {c j : Nat} {s : List V} {rv : Nat → List V → V} (hc : c < G.K) (hj : j < G.nC c)
    (hs : G.S c j s) (hrv : G.RecOk A.X c j s rv) :
    G.RecOk B.X c j s (fun r a => f (G.tg c j r) (G.ix c j s r a) (rv r a)) :=
  fun r hr a ha => hf.mem _ (hW.tg_lt c j r hc hj hr) _ (hW.ix_mem c j s r a hc hj hs hr ha) _
    (hrv r hr a ha)

/-- **The comparison map is a left inverse**: `g ∘ f = id` on `A`'s carriers. -/
theorem hom_left_inv (hW : G.WF) (hA0 : A.ElimAt 0) (hAo : A.Ok)
    {f g : Nat → List V → V → V}
    (hf : A.IsRec (fun c i _ => B.X c i) (fun c j s _ ih => B.ctor c j s ih) f)
    (hg : B.IsRec (fun c i _ => A.X c i) (fun c j s _ ih => A.ctor c j s ih) g) :
    ∀ c, c < G.K → ∀ i, G.I c i → ∀ x, x ∈ˢ A.X c i → g c i (f c i x) = x :=
  Alg.ind hA0 (fun c i x => g c i (f c i x) = x) fun c j s rv hc hj hs hrv ih => by
    rw [hf.iota c j s rv hc hj hs hrv, hg.iota c j s _ hc hj hs (hom_recOk hW hf hc hj hs hrv)]
    exact hAo.ctor_congr c j s _ _ ih

/-- **`Rel` is the graph of the comparison map**, one direction: every member is related to
its image. -/
theorem rel_of_hom (hW : G.WF) (hA0 : A.ElimAt 0) {f : Nat → List V → V → V}
    (hf : A.IsRec (fun c i _ => B.X c i) (fun c j s _ ih => B.ctor c j s ih) f) :
    ∀ c, c < G.K → ∀ i, G.I c i → ∀ x, x ∈ˢ A.X c i → Rel A B c i x (f c i x) :=
  Alg.ind hA0 (fun c i x => Rel A B c i x (f c i x)) fun c j s rv hc hj hs hrv ih => by
    rw [hf.iota c j s rv hc hj hs hrv]
    exact Rel.mk hc hj hs hrv (hom_recOk hW hf hc hj hs hrv) ih

/-- **`Rel` is the graph of the comparison map**, the other direction. -/
theorem hom_of_rel (hAo : A.Ok) (hBo : B.Ok) {f : Nat → List V → V → V}
    (hf : A.IsRec (fun c i _ => B.X c i) (fun c j s _ ih => B.ctor c j s ih) f) :
    ∀ {c : Nat} {i : List V} {x y : V}, Rel A B c i x y → x ∈ˢ A.X c i ∧ y = f c i x := by
  intro c i x y h
  induction h with
  | @mk c j s rv rv' hc hj hs hrv hrv' _ ih =>
    refine ⟨hAo.ctor_mem c j s rv hc hj hs hrv, ?_⟩
    rw [hf.iota c j s rv hc hj hs hrv]
    exact hBo.ctor_congr c j s _ _ fun r hr a ha => (ih r hr a ha).2

/-- **The uniqueness theorem, abstractly.**  Two algebras over a well-formed signature, each
with eliminators at `0` and at a level `w` holding the other's carriers: on every fibre the
least constructor-respecting relation is the graph of a bijection. -/
theorem iso (hW : G.WF) (hAo : A.Ok) (hBo : B.Ok) (hA0 : A.ElimAt 0) (hB0 : B.ElimAt 0)
    (hAw : A.ElimAt w) (hBw : B.ElimAt w)
    (hXA : ∀ c, c < G.K → ∀ i, G.I c i → A.X c i ∈ˢ (univ w : V))
    (hXB : ∀ c, c < G.K → ∀ i, G.I c i → B.X c i ∈ˢ (univ w : V)) :
    ∀ c, c < G.K → ∀ i, G.I c i → IsBij (Rel A B c i) (A.X c i) (B.X c i) := by
  obtain ⟨f, hf⟩ := exists_hom hAw hBo hXB
  obtain ⟨g, hg⟩ := exists_hom hBw hAo hXA
  have gf := hom_left_inv hW hA0 hAo hf hg
  have fg := hom_left_inv hW hB0 hBo hg hf
  intro c hc i hi
  refine ⟨fun x y h => ?_, fun x hx => ⟨_, rel_of_hom hW hA0 hf c hc i hi x hx⟩,
    fun y hy => ?_, fun x y y' h h' => ?_, fun x x' y h h' => ?_⟩
  · obtain ⟨hx, rfl⟩ := hom_of_rel hAo hBo hf h
    exact ⟨hx, hf.mem c hc i hi x hx⟩
  · refine ⟨g c i y, ?_⟩
    have := rel_of_hom hW hA0 hf c hc i hi _ (hg.mem c hc i hi y hy)
    rwa [fg c hc i hi y hy] at this
  · rw [(hom_of_rel hAo hBo hf h).2, (hom_of_rel hAo hBo hf h').2]
  · obtain ⟨hx, rfl⟩ := hom_of_rel hAo hBo hf h
    obtain ⟨hx', he⟩ := hom_of_rel hAo hBo hf h'
    rw [← gf c hc i hi x hx, ← gf c hc i hi x' hx', he]

end Iso

end ConLeche.Unique
