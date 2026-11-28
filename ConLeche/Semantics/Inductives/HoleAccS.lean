module

public import ConLeche.SetModel.TeleAccS
public import ConLeche.Semantics.Eval

@[expose] public section

/-!
# Monotonicity and accessibility in the holes, on values (task NOTERM, L5 Nest)

The value form of `Semantics/Inductives/{HoleMono, HoleAcc}.lean`.  There a reading was a
`Term` interpreted at a de Bruijn frame, and a binder shifted every frame position.  Here:

* a **frame** is a free-variable valuation `σ : Nat → V`, indexed by LEVEL (the positivity walk
  opens every binder at a free variable, so the parameters, the holes, the container frames'
  holes and the walked fields each keep one level);
* a **reading** is a function of the frame, `a : (Nat → V) → V` (at a walked `Expr` `e`:
  `fun σ => eval M φ σ ρ₀ e`, `NestPosAccS.lean`);
* **under a binder** opened at level `d` the frames are `setF σ d x` (`FrameRelS.under`,
  `FrameRelS.underBoth`), so no position shifts: the admissible items stay the same set
  (`shiftQ`, `Occ.down`, `holds_cons_down` and `liftM` go), a relation agreeing off the holes
  agrees off the same holes one binder down, and a bound reading some positions reads the same
  positions plus the bound one (`InvOnF.pi`);
* a **Π** reads `piF d D B σ = piV (D σ) fun x => B (setF σ d x)`, `B` the reading of the body
  opened at level `d` (`eval_open`); a **hole application** reads `holeAppF h es σ = appList
  (σ h) (es.map (fun e => e σ))`.

| case | monotone | accessible | bound | the point |
|---|---|---|---|---|
| a hole-free reading | `ConstOnF.monoOnF` | `ConstOnF.accOnF` | `∅` | `ConstOnF.ptOnF` |
| the `whnf` step | `MonoOnF.of_eqOn` | `AccOnF.of_eqOn` | the reduct's | `PtOnF.of_eqOn` |
| Π, hole-free domain | `MonoOnF.pi` | `AccOnF.pi` | `piBoundF` | `PtOnF.pi` |
| a hole at hole-free arguments | `MonoOnF.holeApp` | `AccOnF.holeApp` | `{pt}` | `PtOnF.holeApp` |

The items, smallness and guards are `SetModel/TeleAccS.lean`'s (`OccS`, `SmallAtS`); an item
names a frame LEVEL here (`HoldsF`), a member there (`HoldsS`); `TeleAccF.lean` maps one to
the other.
-/

namespace ConLeche.Sem

open SetTheory ConLeche.SetModel

universe u

variable {V : Type u} [SetTheory V]

/-! ## Frame relations -/

/-- A relation between two frames. -/
abbrev FrameRelS (V : Type u) := (Nat → V) → (Nat → V) → Prop

namespace FrameRelS

/-- Related frames agree off the levels `P` (the holes). -/
def AgreesOff (R : FrameRelS V) (P : Nat → Prop) : Prop :=
  ∀ σ σ', R σ σ' → ∀ l, ¬ P l → σ l = σ' l

/-- **Under a binder opened at level `d`** of domain `A`: the same value at both frames, a
member of the first frame's domain (the monotonicity relation). -/
def under (R : FrameRelS V) (d : Nat) (A : (Nat → V) → V) : FrameRelS V :=
  fun τ τ' => ∃ x σ σ', τ = setF σ d x ∧ τ' = setF σ' d x ∧ R σ σ' ∧ x ∈ˢ A σ

/-- **Under a binder opened at level `d`**, the value in the domain at both frames (the
accessibility relation). -/
def underBoth (R : FrameRelS V) (d : Nat) (A : (Nat → V) → V) : FrameRelS V :=
  fun τ τ' => ∃ x σ σ', τ = setF σ d x ∧ τ' = setF σ' d x ∧ R σ σ' ∧ x ∈ˢ A σ ∧ x ∈ˢ A σ'

/-- A symmetric relation. -/
def Symm (R : FrameRelS V) : Prop := ∀ σ σ', R σ σ' → R σ' σ

/-- Inclusion of relations. -/
def Sub (R R' : FrameRelS V) : Prop := ∀ σ σ', R σ σ' → R' σ σ'

omit [SetTheory V] in
theorem setF_agree {σ σ' : Nat → V} {P : Nat → Prop} (h : ∀ l, ¬ P l → σ l = σ' l)
    (d : Nat) (x : V) : ∀ l, ¬ P l → setF σ d x l = setF σ' d x l := by
  intro l hl
  unfold setF
  split
  · rfl
  · exact h l hl

theorem AgreesOff.under {R : FrameRelS V} {P : Nat → Prop} (h : R.AgreesOff P) (d : Nat)
    (A : (Nat → V) → V) : (R.under d A).AgreesOff P := by
  rintro _ _ ⟨x, σ, σ', rfl, rfl, hR, -⟩
  exact setF_agree (h σ σ' hR) d x

theorem AgreesOff.underBoth {R : FrameRelS V} {P : Nat → Prop} (h : R.AgreesOff P) (d : Nat)
    (A : (Nat → V) → V) : (R.underBoth d A).AgreesOff P := by
  rintro _ _ ⟨x, σ, σ', rfl, rfl, hR, -, -⟩
  exact setF_agree (h σ σ' hR) d x

theorem Symm.underBoth {R : FrameRelS V} (h : R.Symm) (d : Nat) (A : (Nat → V) → V) :
    (R.underBoth d A).Symm := by
  rintro _ _ ⟨x, σ, σ', rfl, rfl, hR, hx, hx'⟩
  exact ⟨x, σ', σ, rfl, rfl, h σ σ' hR, hx', hx⟩

theorem Sub.underBoth {R R' : FrameRelS V} (h : R.Sub R') (d : Nat) (A : (Nat → V) → V) :
    (R.underBoth d A).Sub (R'.underBoth d A) := by
  rintro _ _ ⟨x, σ, σ', rfl, rfl, hR, hx, hx'⟩
  exact ⟨x, σ, σ', rfl, rfl, h σ σ' hR, hx, hx'⟩

theorem Sub.under {R R' : FrameRelS V} (h : R.Sub R') (d : Nat) (A : (Nat → V) → V) :
    (R.under d A).Sub (R'.under d A) := by
  rintro _ _ ⟨x, σ, σ', rfl, rfl, hR, hx⟩
  exact ⟨x, σ, σ', rfl, rfl, h σ σ' hR, hx⟩

end FrameRelS

/-! ## The readings of the two cases with structure -/

/-- **A Π's reading**: the domain's reading and the opened body's at the bound level. -/
noncomputable def piF (d : Nat) (D B : (Nat → V) → V) : (Nat → V) → V :=
  fun σ => piV (D σ) fun x => B (setF σ d x)

/-- **A hole application's reading**: the frame's value at level `h` applied to the arguments'
readings. -/
noncomputable def holeAppF (h : Nat) (es : List ((Nat → V) → V)) : (Nat → V) → V :=
  fun σ => appList (σ h) (es.map (fun e => e σ))

/-! ## Monotonicity -/

/-- **Positive**: the reading grows along the relation. -/
def MonoOnF (R : FrameRelS V) (a : (Nat → V) → V) : Prop := ∀ σ σ', R σ σ' → a σ ⊆ˢ a σ'

/-- **Hole-free**: the reading is the same at related frames. -/
def ConstOnF (R : FrameRelS V) (a : (Nat → V) → V) : Prop := ∀ σ σ', R σ σ' → a σ = a σ'

/-- **The reading reads only the levels `Mp`.** -/
def InvOnF (Mp : Nat → Prop) (a : (Nat → V) → V) : Prop :=
  ∀ σ σ' : Nat → V, (∀ l, Mp l → σ l = σ' l) → a σ = a σ'

/-- **The hole order at level `h`**: at related frames the hole's values, applied to any `n`
arguments, grow. -/
def HoleOnF (R : FrameRelS V) (h n : Nat) : Prop :=
  ∀ σ σ', R σ σ' → ∀ as : List V, as.length = n → appList (σ h) as ⊆ˢ appList (σ' h) as

omit [SetTheory V] in
theorem InvOnF.mono {Mp Mp' : Nat → Prop} {a : (Nat → V) → V} (h : InvOnF Mp a)
    (hM : ∀ l, Mp l → Mp' l) : InvOnF Mp' a :=
  fun σ σ' hag => h σ σ' fun l hl => hag l (hM l hl)

omit [SetTheory V] in
theorem InvOnF.const (Mp : Nat → Prop) (c : V) : InvOnF Mp (fun _ : Nat → V => c) :=
  fun _ _ _ => rfl

omit [SetTheory V] in
/-- **`const`**: a reading reading no hole is hole-free (the old `ConstOn.of_noBVar`). -/
theorem ConstOnF.of_invOnF {R : FrameRelS V} {P : Nat → Prop} (hR : R.AgreesOff P)
    {a : (Nat → V) → V} (h : InvOnF (fun l => ¬ P l) a) : ConstOnF R a :=
  fun σ σ' hr => h σ σ' (hR σ σ' hr)

theorem ConstOnF.monoOnF {R : FrameRelS V} {a : (Nat → V) → V} (h : ConstOnF R a) :
    MonoOnF R a :=
  fun σ σ' hR => by rw [h σ σ' hR]; exact Subset.refl _

omit [SetTheory V] in
theorem ConstOnF.anti {R R' : FrameRelS V} {a : (Nat → V) → V} (h : ConstOnF R a)
    (hs : R'.Sub R) : ConstOnF R' a :=
  fun σ σ' hR => h σ σ' (hs σ σ' hR)

/-- **The `whnf` step**: a term whose reading is a positive reduct's, at every frame of the
domain `P` the relation lives in, is positive. -/
theorem MonoOnF.of_eqOn {R : FrameRelS V} {P : (Nat → V) → Prop}
    (hdom : ∀ σ σ', R σ σ' → P σ ∧ P σ') {a b : (Nat → V) → V}
    (heq : ∀ σ, P σ → a σ = b σ) (hb : MonoOnF R b) : MonoOnF R a := by
  intro σ σ' hR
  rw [heq σ (hdom σ σ' hR).1, heq σ' (hdom σ σ' hR).2]
  exact hb σ σ' hR

/-- **`pi`**: a Π with a hole-free domain and a positive codomain is positive, its fibres types
at both frames. -/
theorem MonoOnF.pi {R : FrameRelS V} {d : Nat} {D B : (Nat → V) → V} (hD : ConstOnF R D)
    (hB : MonoOnF (R.under d D) B)
    (hT : ∀ σ σ', R σ σ' → (∀ x, x ∈ˢ D σ → IsTy (B (setF σ d x))) ∧
      (∀ x, x ∈ˢ D σ' → IsTy (B (setF σ' d x)))) :
    MonoOnF R (piF d D B) := by
  intro σ σ' hR
  show piV (D σ) _ ⊆ˢ piV (D σ') _
  rw [← hD σ σ' hR]
  exact piV_subset_mono (fun x hx => hB _ _ ⟨x, σ, σ', rfl, rfl, hR, hx⟩) (hT σ σ' hR).1
    fun x hx => (hT σ σ' hR).2 x (hD σ σ' hR ▸ hx)

/-- The hole order survives a binder opened at another level. -/
theorem HoleOnF.under {R : FrameRelS V} {h n : Nat} (hh : HoleOnF R h n) {d : Nat}
    (hd : h ≠ d) (A : (Nat → V) → V) : HoleOnF (R.under d A) h n := by
  rintro _ _ ⟨x, σ, σ', rfl, rfl, hR, -⟩ as has
  simp only [setF, hd, ↓reduceIte]
  exact hh σ σ' hR as has

/-- **`holeApp`**: a hole applied to hole-free arguments, at its full arity, is positive. -/
theorem MonoOnF.holeApp {R : FrameRelS V} {h : Nat} {es : List ((Nat → V) → V)}
    (hh : HoleOnF R h es.length) (hes : ∀ e ∈ es, ConstOnF R e) :
    MonoOnF R (holeAppF h es) := by
  intro σ σ' hR
  show appList _ _ ⊆ˢ appList _ _
  have hmap : es.map (fun e => e σ) = es.map (fun e => e σ') := List.map_congr_left fun e he => hes e he σ σ' hR
  rw [hmap]
  exact hh σ σ' hR _ (by simp)

/-! ## Accessibility -/

/-- **The frame holds the item**: the value lies in the frame's value at the item's level
applied to its spine. -/
def HoldsF (σ : Nat → V) (o : OccS V) : Prop := o.2.2 ∈ˢ appList (σ o.1) o.2.1

/-- **Accessible along `R` with bound `A`, admissible items `Q`, at the level `w`** (the old
`AccOn`, on a reading): a small member of the reading at a frame of the relation has a support
of admissible held items, indexed by a subset of the bound, and lies in the reading at every
related frame holding them. -/
def AccOnF (w : Nat) (Q : Nat → Nat → Prop) (R : FrameRelS V) (A : (Nat → V) → V)
    (a : (Nat → V) → V) : Prop :=
  ∀ σ σ₀, R σ σ₀ → ∀ x, SmallAtS w x → x ∈ˢ a σ →
    ∃ (B : V) (g : V → OccS V), B ⊆ˢ A σ ∧ (∀ b, b ∈ˢ B → AdmS Q (g b) ∧ HoldsF σ (g b)) ∧
      ∀ σ', R σ σ' → (∀ b, b ∈ˢ B → HoldsF σ' (g b)) → x ∈ˢ a σ'

/-- **The bound is a set of the level** at every frame of the relation. -/
def SizeOnF (w : Nat) (R : FrameRelS V) (A : (Nat → V) → V) : Prop :=
  ∀ σ σ₀, R σ σ₀ → SmallAtS w (A σ)

/-- **The point is stable** along the relation. -/
def PtOnF (R : FrameRelS V) (a : (Nat → V) → V) : Prop :=
  ∀ σ σ', R σ σ' → (pt : V) ∈ˢ a σ → (pt : V) ∈ˢ a σ'

/-- **Point-free holes**: an admissible level, applied at its arity, never holds the point. -/
def PtFreeOnF (Q : Nat → Nat → Prop) (R : FrameRelS V) : Prop :=
  ∀ σ σ₀, R σ σ₀ → ∀ (i : Nat) (vs : List V), Q i vs.length → ¬ (pt : V) ∈ˢ appList (σ i) vs

/-- **A Π's fibres are types** at both frames of every related pair. -/
def FibTyOnF (R : FrameRelS V) (d : Nat) (D B : (Nat → V) → V) : Prop :=
  ∀ σ σ', R σ σ' → (∀ x, x ∈ˢ D σ → IsTy (B (setF σ d x))) ∧
    (∀ x, x ∈ˢ D σ' → IsTy (B (setF σ' d x)))

/-! ### Antitonicity in the relation -/

theorem AccOnF.anti {w : Nat} {Q : Nat → Nat → Prop} {R R' : FrameRelS V}
    {A a : (Nat → V) → V} (h : AccOnF w Q R A a) (hs : R'.Sub R) : AccOnF w Q R' A a := by
  intro σ σ₀ hR x hxw hx
  obtain ⟨B, g, hB, hg, ht⟩ := h σ σ₀ (hs σ σ₀ hR) x hxw hx
  exact ⟨B, g, hB, hg, fun σ' hR' hh => ht σ' (hs σ σ' hR') hh⟩

theorem SizeOnF.anti {w : Nat} {R R' : FrameRelS V} {A : (Nat → V) → V} (h : SizeOnF w R A)
    (hs : R'.Sub R) : SizeOnF w R' A :=
  fun σ σ₀ hR => h σ σ₀ (hs σ σ₀ hR)

theorem PtOnF.anti {R R' : FrameRelS V} {a : (Nat → V) → V} (h : PtOnF R a)
    (hs : R'.Sub R) : PtOnF R' a :=
  fun σ σ' hR => h σ σ' (hs σ σ' hR)

theorem PtFreeOnF.anti {Q : Nat → Nat → Prop} {R R' : FrameRelS V} (h : PtFreeOnF Q R)
    (hs : R'.Sub R) : PtFreeOnF Q R' :=
  fun σ σ₀ hR => h σ σ₀ (hs σ σ₀ hR)

theorem AccOnF.congrQ {w : Nat} {Q Q' : Nat → Nat → Prop} (hQ : ∀ i n, Q i n ↔ Q' i n)
    {R : FrameRelS V} {A a : (Nat → V) → V} (h : AccOnF w Q R A a) : AccOnF w Q' R A a := by
  intro σ σ₀ hR x hxw hx
  obtain ⟨B, g, hB, hg, hs⟩ := h σ σ₀ hR x hxw hx
  exact ⟨B, g, hB, fun b hb => ⟨(hQ _ _).mp (hg b hb).1, (hg b hb).2⟩, hs⟩

theorem PtFreeOnF.congrQ {Q Q' : Nat → Nat → Prop} (hQ : ∀ i n, Q i n ↔ Q' i n)
    {R : FrameRelS V} (h : PtFreeOnF Q R) : PtFreeOnF Q' R :=
  fun σ σ₀ hR i vs hq => h σ σ₀ hR i vs ((hQ _ _).mpr hq)

/-! ### Binders -/

/-- **Point-freeness survives a binder** opened at a level no admissible item names. -/
theorem PtFreeOnF.underBoth {Q : Nat → Nat → Prop} {R : FrameRelS V} (h : PtFreeOnF Q R)
    {d : Nat} (hQd : ∀ i n, Q i n → i ≠ d) (A : (Nat → V) → V) :
    PtFreeOnF Q (R.underBoth d A) := by
  rintro _ _ ⟨x, σ, σ₀, rfl, rfl, hR, -, -⟩ i vs hQ
  simp only [setF, hQd i _ hQ, ↓reduceIte]
  exact h σ σ₀ hR i vs hQ

/-- An item at another level than the bound one is held alike under the binder. -/
theorem holdsF_setF {σ : Nat → V} {d : Nat} {x : V} {o : OccS V} (h : o.1 ≠ d) :
    HoldsF (setF σ d x) o ↔ HoldsF σ o := by
  unfold HoldsF; simp only [setF, h, ↓reduceIte]

/-! ### The cases -/

theorem SizeOnF.const {w : Nat} {R : FrameRelS V} {c : V} (hc : c ∈ˢ (tg w : V)) :
    SizeOnF w R (fun _ => c) := fun _ _ _ _ => hc

/-- **A hole-free reading** is accessible with the empty bound. -/
theorem ConstOnF.accOnF {w : Nat} {Q : Nat → Nat → Prop} {R : FrameRelS V}
    {a : (Nat → V) → V} (h : ConstOnF R a) : AccOnF w Q R (fun _ => empty) a := by
  intro σ σ₀ _ x _ hx
  refine ⟨empty, fun _ => (0, [], empty), Subset.refl _,
    fun b hb => absurd hb (not_mem_empty b), fun σ' hR' _ => ?_⟩
  rw [← h σ σ' hR']
  exact hx

/-- **The `whnf` step.** -/
theorem AccOnF.of_eqOn {w : Nat} {Q : Nat → Nat → Prop} {R : FrameRelS V}
    {P : (Nat → V) → Prop} (hdom : ∀ σ σ', R σ σ' → P σ ∧ P σ') {A a b : (Nat → V) → V}
    (heq : ∀ σ, P σ → a σ = b σ) (hb : AccOnF w Q R A b) : AccOnF w Q R A a := by
  intro σ σ₀ hR x hxw hx
  rw [heq σ (hdom σ σ₀ hR).1] at hx
  obtain ⟨B, g, hB, hg, hs⟩ := hb σ σ₀ hR x hxw hx
  exact ⟨B, g, hB, hg, fun σ' hR' h' => by rw [heq σ' (hdom σ σ' hR').2]; exact hs σ' hR' h'⟩

/-- Skolemisation of supports over a set. -/
theorem skolem_occS {S : V} {Q : V → V → (V → OccS V) → Prop}
    (h : ∀ a, a ∈ˢ S → ∃ B g, Q a B g) :
    ∃ (Bf : V → V) (gf : V → V → OccS V), ∀ a, a ∈ˢ S → Q a (Bf a) (gf a) := by
  classical
  refine ⟨fun a => if h' : a ∈ˢ S then Classical.choose (h a h') else empty,
    fun a => if h' : a ∈ˢ S then Classical.choose (Classical.choose_spec (h a h'))
      else fun _ => (0, [], empty), fun a ha => ?_⟩
  simp only [dite_eq_left ha]
  exact Classical.choose_spec (Classical.choose_spec (h a ha))

/-- A small function's domain and values are small. -/
theorem small_of_mem_piSetS {w : Nat} (hw : w ≠ 0) {D f : V} {F : V → V}
    (hf : f ∈ˢ piSet D F) (hfw : f ∈ˢ (tg w : V)) :
    D ∈ˢ (tg w : V) ∧ ∀ d, d ∈ˢ D → app f d ∈ˢ (tg w : V) := by
  have hU := tg_isTGUniverse (V := V) hw
  have hpair : ∀ d, d ∈ˢ D → kpair d (app f d) ∈ˢ f := by
    intro d hd
    rw [← eq_graph_app_of_mem_piSet hf]
    exact mem_graph.mpr ⟨d, hd, by rw [eq_graph_app_of_mem_piSet hf]⟩
  have hkp : ∀ d, d ∈ˢ D → kpair d (app f d) ∈ˢ (tg w : V) :=
    fun d hd => hU.transitive hfw (hpair d hd)
  refine ⟨?_, fun d hd => ?_⟩
  · refine hU.mem_of_subset_mem (hU.sUnion_mem (hU.sUnion_mem hfw)) fun d hd => ?_
    exact mem_sUnion.mpr ⟨sing d, mem_sUnion.mpr ⟨kpair d (app f d), hpair d hd,
      mem_upair_left _ _⟩, mem_sing.mpr rfl⟩
  · exact hU.transitive (hU.transitive (hkp d hd) (mem_upair_right _ _)) (mem_upair_right _ _)

/-- The point is small. -/
theorem SmallAtS.pt (w : Nat) : SmallAtS w (pt : V) := fun hw =>
  (tg_isTGUniverse hw).transitive (unitSet_mem_tg w) pt_mem_unitSet

theorem SmallAtS.zero (x : V) : SmallAtS 0 x := fun h => absurd rfl h

/-- **The bound of a Π**: the glued bounds of the body over the domain, where the domain is
small. -/
noncomputable def piBoundF (w d : Nat) (D Bb : (Nat → V) → V) (σ : Nat → V) : V :=
  open Classical in
  if SmallAtS w (D σ) then sigmaPairs (D σ) fun x => Bb (setF σ d x) else empty

/-- **Π over a hole-free domain** (the old `AccOn.pi`): the support of a member over a small
domain is the glued supports of its values (no admissible item names the bound level, `hQd`);
a member over a domain that is not small is the point, whose membership needs no item. -/
theorem AccOnF.pi {w : Nat} {Q : Nat → Nat → Prop} {R : FrameRelS V} {d : Nat}
    (hQd : ∀ i n, Q i n → i ≠ d) {D B : (Nat → V) → V} (hD : ConstOnF R D)
    {Bb : (Nat → V) → V} (hB : AccOnF w Q (R.underBoth d D) Bb B)
    (hT : FibTyOnF R d D B) (hP : w ≠ 0 → PtOnF (R.underBoth d D) B) :
    AccOnF w Q R (piBoundF w d D Bb) (piF d D B) := by
  intro σ σ₀ hR f hfw hf
  change f ∈ˢ piV (D σ) _ at hf
  have hTy0 : ∀ x, x ∈ˢ D σ → IsTy (B (setF σ d x)) := (hT σ σ₀ hR).1
  have hTy : ∀ σ', R σ σ' → ∀ x, x ∈ˢ D σ → IsTy (B (setF σ' d x)) :=
    fun σ' hR' x hx => (hT σ σ' hR').2 x (hD σ σ' hR' ▸ hx)
  by_cases hDw' : ¬ SmallAtS w (D σ)
  · have hw : w ≠ 0 := fun h0 => hDw' (h0 ▸ SmallAtS.zero _)
    have hfp : f = pt := Classical.byContradiction fun hfp =>
      hDw' fun hw' => (small_of_mem_piSetS hw' (mem_piSet_of_mem_piV hf hfp) (hfw hw')).1
    subst hfp
    refine ⟨empty, fun _ => (0, [], empty), fun b hb => absurd hb (not_mem_empty b),
      fun b hb => absurd hb (not_mem_empty b), fun σ' hR' _ => ?_⟩
    show (pt : V) ∈ˢ piV (D σ') _
    rw [← hD σ σ' hR']
    refine (pt_mem_piV_iff (hTy σ' hR')).mpr fun x hx => ?_
    exact hP hw (setF σ d x) (setF σ' d x) ⟨x, σ, σ', rfl, rfl, hR', hx, hD σ σ' hR' ▸ hx⟩
      ((pt_mem_piV_iff hTy0).mp hf x hx)
  have hDw : SmallAtS w (D σ) := Classical.not_not.mp hDw'
  have happw : ∀ x, x ∈ˢ D σ → SmallAtS w (app f x) := by
    intro x hx hw
    by_cases hfp : f = pt
    · rw [hfp, app_pt]; exact SmallAtS.pt w hw
    · exact (small_of_mem_piSetS hw (mem_piSet_of_mem_piV hf hfp) (hfw hw)).2 x hx
  obtain ⟨Bf, gf, hsk⟩ := skolem_occS (S := D σ)
    (Q := fun x B' g => B' ⊆ˢ Bb (setF σ d x) ∧
      (∀ b, b ∈ˢ B' → AdmS Q (g b) ∧ HoldsF (setF σ d x) (g b)) ∧
      ∀ τ', R.underBoth d D (setF σ d x) τ' → (∀ b, b ∈ˢ B' → HoldsF τ' (g b)) →
        app f x ∈ˢ B τ')
    fun x hx => hB (setF σ d x) (setF σ₀ d x) ⟨x, σ, σ₀, rfl, rfl, hR, hx, hD σ σ₀ hR ▸ hx⟩ _
      (happw x hx) (app_mem_piV hf hx)
  have hne : ∀ x, x ∈ˢ D σ → ∀ b, b ∈ˢ Bf x → (gf x b).1 ≠ d :=
    fun x hx b hb => hQd _ _ ((hsk x hx).2.1 b hb).1
  refine ⟨sigmaPairs (D σ) Bf, fun p => gf (sfst p) (ssnd p), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, b, hb, rfl⟩ := mem_sigmaPairs.mp hp
    unfold piBoundF
    rw [ite_eq_left hDw]
    exact mem_sigmaPairs.mpr ⟨x, hx, b, (hsk x hx).1 b hb, rfl⟩
  · intro p hp
    obtain ⟨x, hx, b, hb, rfl⟩ := mem_sigmaPairs.mp hp
    simp only [sfst_kpair, ssnd_kpair]
    obtain ⟨hQ, hH⟩ := (hsk x hx).2.1 b hb
    exact ⟨hQ, (holdsF_setF (hne x hx b hb)).mp hH⟩
  · intro σ' hR' h'
    show f ∈ˢ piV (D σ') _
    rw [← hD σ σ' hR']
    refine mem_piV_of_app hf hTy0 (hTy σ' hR') fun x hx => ?_
    refine (hsk x hx).2.2 (setF σ' d x) ⟨x, σ, σ', rfl, rfl, hR', hx, hD σ σ' hR' ▸ hx⟩
      fun b hb => ?_
    have := h' (kpair x b) (mem_sigmaPairs.mpr ⟨x, hx, b, hb, rfl⟩)
    simp only [sfst_kpair, ssnd_kpair] at this
    exact (holdsF_setF (hne x hx b hb)).mpr this

/-- The Π bound is a set of the level. -/
theorem SizeOnF.pi {w : Nat} {R : FrameRelS V} {d : Nat} {D : (Nat → V) → V}
    (hD : ConstOnF R D) {Bb : (Nat → V) → V} (hB : SizeOnF w (R.underBoth d D) Bb) :
    SizeOnF w R (piBoundF w d D Bb) := by
  intro σ σ₀ hR hw
  unfold piBoundF
  split
  · rename_i hDw
    exact (tg_isTGUniverse hw).sigmaPairs_mem (hDw hw) fun x hx =>
      hB (setF σ d x) (setF σ₀ d x) ⟨x, σ, σ₀, rfl, rfl, hR, hx, hD σ σ₀ hR ▸ hx⟩ hw
  · exact empty_mem_tg w

/-- **A member hole at its full arity, at hole-free arguments.** -/
theorem AccOnF.holeApp {w : Nat} {Q : Nat → Nat → Prop} {R : FrameRelS V} {h : Nat}
    {es : List ((Nat → V) → V)} (hQ : Q h es.length) (hes : ∀ e ∈ es, ConstOnF R e) :
    AccOnF w Q R (fun _ => unitSet) (holeAppF h es) := by
  intro σ σ₀ _ x _ hx
  have hx' : HoldsF σ (h, es.map (fun e => e σ), x) := hx
  refine ⟨unitSet, fun _ => (h, es.map (fun e => e σ), x), Subset.refl _,
    fun _ _ => ⟨by unfold AdmS; simpa using hQ, hx'⟩, fun σ' hR' h' => ?_⟩
  have hmap : es.map (fun e => e σ) = es.map (fun e => e σ') :=
    List.map_congr_left fun e he => hes e he σ σ' hR'
  have := h' pt pt_mem_unitSet
  unfold HoldsF at this
  show x ∈ˢ appList _ _
  rw [← hmap]
  exact this

theorem ConstOnF.ptOnF {R : FrameRelS V} {a : (Nat → V) → V} (h : ConstOnF R a) : PtOnF R a :=
  fun σ σ' hR hp => h σ σ' hR ▸ hp

theorem PtOnF.of_eqOn {R : FrameRelS V} {P : (Nat → V) → Prop}
    (hdom : ∀ σ σ', R σ σ' → P σ ∧ P σ') {a b : (Nat → V) → V}
    (heq : ∀ σ, P σ → a σ = b σ) (hb : PtOnF R b) : PtOnF R a := by
  intro σ σ' hR hp
  rw [heq σ' (hdom σ σ' hR).2]
  rw [heq σ (hdom σ σ' hR).1] at hp
  exact hb σ σ' hR hp

/-- **A Π over a hole-free domain** carries the point as its body does. -/
theorem PtOnF.pi {R : FrameRelS V} {d : Nat} {D B : (Nat → V) → V} (hD : ConstOnF R D)
    (hT : FibTyOnF R d D B) (hB : PtOnF (R.underBoth d D) B) : PtOnF R (piF d D B) := by
  intro σ σ' hR hp
  change (pt : V) ∈ˢ piV (D σ) _ at hp
  show (pt : V) ∈ˢ piV (D σ') _
  rw [← hD σ σ' hR]
  refine (pt_mem_piV_iff fun x hx => (hT σ σ' hR).2 x (hD σ σ' hR ▸ hx)).mpr fun x hx => ?_
  exact hB (setF σ d x) (setF σ' d x) ⟨x, σ, σ', rfl, rfl, hR, hx, hD σ σ' hR ▸ hx⟩
    ((pt_mem_piV_iff (hT σ σ' hR).1).mp hp x hx)

/-- **A hole at its full arity** never holds the point, so it carries it vacuously. -/
theorem PtOnF.holeApp {Q : Nat → Nat → Prop} {R : FrameRelS V} (hfree : PtFreeOnF Q R)
    {h : Nat} {es : List ((Nat → V) → V)} (hQ : Q h es.length) : PtOnF R (holeAppF h es) := by
  intro σ σ' hR hp
  change (pt : V) ∈ˢ appList (σ h) (es.map (fun e => e σ)) at hp
  exact absurd hp (hfree σ σ' hR h (es.map (fun e => e σ)) (by simpa using hQ))

/-- **The Π bound reads what its domain and its body's bound read, but the bound level.** -/
theorem InvOnF.pi {w d : Nat} {Mp : Nat → Prop} {D Bb : (Nat → V) → V} (hD : InvOnF Mp D)
    (hB : InvOnF (fun l => l = d ∨ Mp l) Bb) : InvOnF Mp (piBoundF w d D Bb) := by
  intro σ σ' hag
  have hD' : D σ = D σ' := hD σ σ' hag
  have hb : ∀ x, Bb (setF σ d x) = Bb (setF σ' d x) := by
    intro x
    refine hB _ _ fun l hl => ?_
    unfold setF
    split
    · rfl
    · exact hag l (hl.resolve_left ‹_›)
  unfold piBoundF
  rw [hD']
  simp only [hb]

end ConLeche.Sem
