module

public import ConLeche.SetModel.PiTele
public import ConLeche.SetTheory.Derive.Tg

@[expose] public section

/-!
# A field telescope over holes, accessible with ONE bound (task NOTERM, L5 Block)

The value form of `Semantics/Inductives/{HoleAcc, TeleAcc}.lean`.  There a constructor's
fields were `Term`s read at a de Bruijn frame holding the parameters, the holes and the earlier
fields, and accessibility was a relation between frames.  On values (`LfpDatumS`) the fields are
read at the parameters, a list of HOLE values and the earlier fields' values, so:

* a **telescope** is a flat family of domains `Dom l pre hs` (level `l`, the earlier fields'
  values `pre`, the holes `hs`), and its value telescope `teleOfDom` (`FitsS` over it is the
  telescope fit);
* an **item** is a member, an index list and a value: the hole list holds it when the value lies
  in the member's hole applied to the list (`HoldsS`); there are no frame positions to shift;
* the **relation** is on hole lists (`HoleRel`); under a field of value `a` the earlier values
  are the same at both hole lists, so the relation one level down only adds that `a` lies in the
  field's domain at both (`TeleAccS`'s last clause);
* **ordinary slots** (`ord l`): a field whose domain reads neither the holes nor a non-ordinary
  earlier field (`TAgrS`); the telescope's bound unions over an ordinary field's values and reads
  a non-ordinary field at a junk value (`teleBoundS`), so it reads no hole (`teleBoundS_agr`).

The kit's theorem (`teleBoundS_support`, the old `teleBound_support`): a fitting field list's
support lies in the telescope's bound, its items are admissible and held, and it carries the fit
to every related hole list holding the items.
-/

namespace ConLeche.SetModel
open SetTheory

universe u

variable {V : Type u} [SetTheory V]

/-! ## Items, smallness, guards -/

/-- A support item: a member, an index list, a value. -/
abbrev OccS (V : Type u) := Nat × List V × V

/-- **The holes hold the item**: the value lies in the member's hole applied to the list. -/
def HoldsS (hs : List V) (o : OccS V) : Prop := o.2.2 ∈ˢ appList (hs.getD o.1 empty) o.2.1

/-- The admissible items: at the members and list lengths `Q`. -/
def AdmS (Q : Nat → Nat → Prop) (o : OccS V) : Prop := Q o.1 o.2.1.length

/-- **Small at the level**: a member of `tg w` at a `Type`-valued level; nothing at `0`. -/
def SmallAtS (w : Nat) (x : V) : Prop := w ≠ 0 → x ∈ˢ (tg w : V)

/-- A set of the level, else `∅`. -/
noncomputable def smallGuard (w : Nat) (S : V) : V :=
  open Classical in if SmallAtS w S then S else empty

theorem smallGuard_mem {w : Nat} (hw : w ≠ 0) (S : V) : smallGuard w S ∈ˢ (tg w : V) := by
  unfold smallGuard
  split
  · rename_i h; exact h hw
  · exact empty_mem_tg w

theorem smallGuard_eq {w : Nat} {S : V} (h : SmallAtS w S) : smallGuard w S = S := by
  unfold smallGuard; rw [ite_eq_left h]

/-- The tagged union: `X` under the tag `∅`, `Y` under `{pt}`. -/
noncomputable def tagUnion (X Y : V) : V :=
  binUnion (image (kpair empty) X) (image (kpair unitSet) Y)

theorem tagUnion_mem {w : Nat} (hw : w ≠ 0) {X Y : V} (hX : X ∈ˢ (tg w : V))
    (hY : Y ∈ˢ (tg w : V)) : tagUnion X Y ∈ˢ (tg w : V) := by
  have hU := tg_isTGUniverse (V := V) hw
  have he : (empty : V) ∈ˢ (tg w : V) := empty_mem_tg w
  have hu : (unitSet : V) ∈ˢ (tg w : V) := unitSet_mem_tg w
  exact hU.binUnion_mem he
    (hU.image_mem hX fun x hx => hU.kpair_mem he he (hU.transitive hX hx))
    (hU.image_mem hY fun y hy => hU.kpair_mem he hu (hU.transitive hY hy))

theorem kpair_empty_mem_tagUnion {X Y b : V} (hb : b ∈ˢ X) : kpair empty b ∈ˢ tagUnion X Y :=
  mem_binUnion.mpr (Or.inl (mem_image.mpr ⟨b, hb, rfl⟩))

theorem kpair_unit_mem_tagUnion {X Y b : V} (hb : b ∈ˢ Y) : kpair unitSet b ∈ˢ tagUnion X Y :=
  mem_binUnion.mpr (Or.inr (mem_image.mpr ⟨b, hb, rfl⟩))

/-! ## Accessibility of a domain along a relation on hole lists -/

/-- A relation between hole lists. -/
abbrev HoleRel (V : Type u) := List V → List V → Prop

/-- **Accessible along `R` with bound `A`, admissible items `Q`, at the level `w`**: a small
member of the domain at related holes has a support — items indexed by a subset of the bound,
admissible and held — and lies in the domain at every related hole list holding the items. -/
def AccOnS (w : Nat) (Q : Nat → Nat → Prop) (R : HoleRel V) (A : List V → V)
    (D : List V → V) : Prop :=
  ∀ hs hs₀, R hs hs₀ → ∀ x, SmallAtS w x → x ∈ˢ D hs →
    ∃ (B : V) (g : V → OccS V), B ⊆ˢ A hs ∧ (∀ b, b ∈ˢ B → AdmS Q (g b) ∧ HoldsS hs (g b)) ∧
      ∀ hs', R hs hs' → (∀ b, b ∈ˢ B → HoldsS hs' (g b)) → x ∈ˢ D hs'

/-- **The bound is a set of the level** at every hole list of the relation. -/
def SizeOnS (w : Nat) (R : HoleRel V) (A : List V → V) : Prop :=
  ∀ hs hs₀, R hs hs₀ → SmallAtS w (A hs)

/-- **Point-free holes**: an admissible member, applied at its arity, never holds the point. -/
def PtFreeOnS (Q : Nat → Nat → Prop) (R : HoleRel V) : Prop :=
  ∀ hs hs₀, R hs hs₀ → ∀ (t : Nat) (vs : List V), Q t vs.length →
    ¬ (pt : V) ∈ˢ appList (hs.getD t empty) vs

/-! ## Flat telescopes -/

/-- **The value telescope of a flat family of domains** from level `l` at the earlier values
`pre`. -/
noncomputable def teleOfDom (Dom : Nat → List V → List V → V) (hs : List V) :
    Nat → (n : Nat) → List V → ConLeche.SetTheory.Tower.TeleS V n
  | _, 0, _ => .nil
  | l, n + 1, pre => .cons (Dom l pre hs) fun a => teleOfDom Dom hs (l + 1) n (pre ++ [a])

/-- **Every field accessible under the earlier ones**, with its own bound `Af l pre` of the
level, its domain small. -/
def TeleAccS (w : Nat) (Af : Nat → List V → List V → V) (Q : Nat → Nat → Prop)
    (Dom : Nat → List V → List V → V) : Nat → (n : Nat) → List V → HoleRel V → Prop
  | _, 0, _, _ => True
  | l, n + 1, pre, R => AccOnS w Q R (Af l pre) (Dom l pre) ∧ SizeOnS w R (Af l pre) ∧
      (∀ hs hs₀, R hs hs₀ → SmallAtS w (Dom l pre hs)) ∧
      ∀ a, TeleAccS w Af Q Dom (l + 1) n (pre ++ [a])
        (fun hs hs' => R hs hs' ∧ a ∈ˢ Dom l pre hs ∧ a ∈ˢ Dom l pre hs')

/-! ## The telescope's bound -/

/-- **The telescope's bound** (see the module docstring). -/
noncomputable def teleBoundS (w : Nat) (ord : Nat → Bool) (Af : Nat → List V → List V → V)
    (Dom : Nat → List V → List V → V) (hs : List V) : Nat → Nat → List V → V
  | _, 0, _ => empty
  | l, n + 1, pre => tagUnion (smallGuard w (Af l pre hs))
      (if ord l = true then
        sUnion (image (fun a => teleBoundS w ord Af Dom hs (l + 1) n (pre ++ [a]))
          (smallGuard w (Dom l pre hs)))
      else teleBoundS w ord Af Dom hs (l + 1) n (pre ++ [empty]))

theorem teleBoundS_mem {w : Nat} (hw : w ≠ 0) (ord : Nat → Bool)
    (Af : Nat → List V → List V → V) (Dom : Nat → List V → List V → V) (hs : List V) :
    ∀ (l n : Nat) (pre : List V), teleBoundS w ord Af Dom hs l n pre ∈ˢ (tg w : V)
  | _, 0, _ => empty_mem_tg w
  | l, n + 1, pre => by
    unfold teleBoundS
    refine tagUnion_mem hw (smallGuard_mem hw _) ?_
    split
    · exact (tg_isTGUniverse hw).famUnion_mem (smallGuard_mem hw _) fun a _ =>
        teleBoundS_mem hw ord Af Dom hs (l + 1) n _
    · exact teleBoundS_mem hw ord Af Dom hs (l + 1) n _

/-- **Earlier values agreeing at the ordinary slots.** -/
def TAgrS (ord : Nat → Bool) (pre pre' : List V) : Prop :=
  pre.length = pre'.length ∧ ∀ i, i < pre.length → ord i = true → pre.getD i empty = pre'.getD i empty

theorem TAgrS.snoc {ord : Nat → Bool} {pre pre' : List V} (h : TAgrS ord pre pre')
    {a b : V} (hab : ord pre.length = true → a = b) : TAgrS ord (pre ++ [a]) (pre' ++ [b]) := by
  refine ⟨by simp [h.1], fun i hi ho => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i pre.length with hlt | hge
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [← h.1]; exact hlt), ← List.getD_eq_getElem?_getD,
      ← List.getD_eq_getElem?_getD]
    exact h.2 i hlt ho
  · have hi' : i = pre.length := by omega
    subst hi'
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [h.1]; exact Nat.le_refl _), h.1, Nat.sub_self]
    simpa using hab ho

/-- **The telescope's bound reads no hole and no non-ordinary slot**, when no field's own bound
does and no ordinary field's domain does. -/
theorem teleBoundS_agr {w : Nat} {ord : Nat → Bool} {Af : Nat → List V → List V → V}
    {Dom : Nat → List V → List V → V}
    (hAf : ∀ l pre pre' hs hs', pre.length = l → TAgrS ord pre pre' → Af l pre hs = Af l pre' hs')
    (hF : ∀ l, ord l = true → ∀ pre pre' hs hs', pre.length = l → TAgrS ord pre pre' →
      Dom l pre hs = Dom l pre' hs') :
    ∀ (l n : Nat) (pre pre' : List V) (hs hs' : List V), pre.length = l → TAgrS ord pre pre' →
      teleBoundS w ord Af Dom hs l n pre = teleBoundS w ord Af Dom hs' l n pre'
  | _, 0, _, _, _, _, _, _ => rfl
  | l, n + 1, pre, pre', hs, hs', hl, h => by
    unfold teleBoundS
    rw [hAf l pre pre' hs hs' hl h]
    congr 1
    split
    · rename_i ho
      rw [hF l ho pre pre' hs hs' hl h]
      congr 1
      refine image_congr fun a _ => ?_
      exact teleBoundS_agr hAf hF (l + 1) n _ _ hs hs' (by simp [hl]) (h.snoc fun _ => rfl)
    · exact teleBoundS_agr hAf hF (l + 1) n _ _ hs hs' (by simp [hl]) (h.snoc fun _ => rfl)

/-! ## The support of a fitting field list -/

/-- **A fitting field list's support** (see the module docstring).  The hole list must be
related to itself. -/
theorem teleBoundS_support {w : Nat} {ord : Nat → Bool} {Af : Nat → List V → List V → V}
    {Q : Nat → Nat → Prop} {Dom : Nat → List V → List V → V}
    (hAf : ∀ l pre pre' hs hs', pre.length = l → TAgrS ord pre pre' → Af l pre hs = Af l pre' hs')
    (hF : ∀ l, ord l = true → ∀ pre pre' hs hs', pre.length = l → TAgrS ord pre pre' →
      Dom l pre hs = Dom l pre' hs') :
    ∀ (l n : Nat) (pre : List V) (R : HoleRel V), pre.length = l →
      TeleAccS w Af Q Dom l n pre R → ∀ hs, R hs hs → ∀ fs,
      ConLeche.SetTheory.Tower.FitsS (teleOfDom Dom hs l n pre) fs →
      ∃ (B : V) (g : V → OccS V), B ⊆ˢ teleBoundS w ord Af Dom hs l n pre ∧
        (∀ b, b ∈ˢ B → AdmS Q (g b) ∧ HoldsS hs (g b)) ∧
        ∀ hs', R hs hs' → (∀ b, b ∈ˢ B → HoldsS hs' (g b)) →
          ConLeche.SetTheory.Tower.FitsS (teleOfDom Dom hs' l n pre) fs
  | _, 0, _, _, _, _, hs, _, fs, hfit => by
    refine ⟨empty, fun _ => (0, [], empty), fun b hb => absurd hb (not_mem_empty b),
      fun b hb => absurd hb (not_mem_empty b), fun _ _ _ => ?_⟩
    cases fs with
    | nil => trivial
    | cons _ _ => exact hfit.elim
  | l, n + 1, pre, R, hl, hP, hs, hRs, fs, hfit => by
    obtain ⟨hacc, hsz, hdom, hrest⟩ := hP
    cases fs with
    | nil => exact hfit.elim
    | cons a fs =>
    obtain ⟨ha, hfit'⟩ := hfit
    have haw : SmallAtS w a := fun hw => (tg_isTGUniverse hw).transitive (hdom hs hs hRs hw) ha
    obtain ⟨B0, g0, hB0, hg0, hs0⟩ := hacc hs hs hRs a haw ha
    have hRa : R hs hs ∧ a ∈ˢ Dom l pre hs ∧ a ∈ˢ Dom l pre hs := ⟨hRs, ha, ha⟩
    obtain ⟨B1, g1, hB1, hg1, hs1⟩ :=
      teleBoundS_support hAf hF (l + 1) n (pre ++ [a]) _ (by simp [hl]) (hrest a) hs hRa fs hfit'
    classical
    refine ⟨tagUnion B0 B1, fun p => if sfst p = empty then g0 (ssnd p) else g1 (ssnd p),
      ?_, ?_, ?_⟩
    · intro p hp
      unfold teleBoundS
      rcases mem_binUnion.mp hp with hp | hp
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
        refine kpair_empty_mem_tagUnion ?_
        rw [smallGuard_eq (hsz hs hs hRs)]
        exact hB0 b hb
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
        refine kpair_unit_mem_tagUnion ?_
        split
        · refine mem_sUnion.mpr ⟨_, mem_image.mpr ⟨a, ?_, rfl⟩, hB1 b hb⟩
          rw [smallGuard_eq (hdom hs hs hRs)]
          exact ha
        · rename_i ho
          have hagr : TAgrS ord (pre ++ [a]) (pre ++ [empty]) :=
            TAgrS.snoc ⟨rfl, fun _ _ _ => rfl⟩ fun h => absurd (hl ▸ h) (by simpa using ho)
          rw [← teleBoundS_agr hAf hF (l + 1) n _ _ hs hs (by simp [hl]) hagr]
          exact hB1 b hb
    · intro p hp
      rcases mem_binUnion.mp hp with hp | hp
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
        simp only [sfst_kpair, ssnd_kpair, ite_true]
        exact hg0 b hb
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
        simp only [sfst_kpair, ssnd_kpair, ite_eq_right (unitSet_ne_empty (V := V))]
        exact hg1 b hb
    · intro hs' hR' hheld
      have ha' : a ∈ˢ Dom l pre hs' := hs0 hs' hR' fun b hb => by
        have := hheld (kpair empty b) (kpair_empty_mem_tagUnion hb)
        simpa only [sfst_kpair, ssnd_kpair, ite_true] using this
      refine ⟨ha', hs1 hs' ⟨hR', ha, ha'⟩ fun b hb => ?_⟩
      have := hheld (kpair unitSet b) (kpair_unit_mem_tagUnion hb)
      simpa only [sfst_kpair, ssnd_kpair, ite_eq_right (unitSet_ne_empty (V := V))] using this

/-! ## Every telescope is flat (task NOTERM, L5 Nest: addition) -/

/-- **The domain a telescope reaches after the values `pre`** (`empty` past its binders). -/
noncomputable def TeleS.domOf : {n : Nat} → ConLeche.SetTheory.Tower.TeleS V n → List V → V
  | _, .nil, _ => empty
  | _, .cons A _, [] => A
  | _, .cons _ T, a :: as => TeleS.domOf (T a) as

/-- **A telescope is the flat telescope of its own domains** (`teleOfDom` at `domOf`): at the
level `pre.length`, a family whose domains after `pre` are `T`'s. -/
theorem teleEq_teleOfDom_domOf (F : List V → ConLeche.SetTheory.Tower.TeleS V N)
    (hs : List V) :
    ∀ {n : Nat} (T : ConLeche.SetTheory.Tower.TeleS V n) (pre : List V),
      (∀ as, TeleS.domOf (F hs) (pre ++ as) = TeleS.domOf T as) →
      ConLeche.SetTheory.Tower.TeleEq
        (teleOfDom (fun _ pre hs => TeleS.domOf (F hs) pre) hs pre.length n pre) T
  | _, .nil, _, _ => trivial
  | _, .cons A T, pre, h => by
    refine ⟨by simpa [TeleS.domOf] using h [], fun a _ => ?_⟩
    have := teleEq_teleOfDom_domOf F hs (T a) (pre ++ [a]) fun as => by
      rw [List.append_assoc]; exact h (a :: as)
    simpa using this

/-- **The flat telescope of a telescope family's domains is the family** (`fitAcc_holes`'s `hT`
by construction). -/
theorem teleEq_domOf (F : List V → ConLeche.SetTheory.Tower.TeleS V N) (hs : List V) :
    ConLeche.SetTheory.Tower.TeleEq (F hs)
      (teleOfDom (fun _ pre hs => TeleS.domOf (F hs) pre) hs 0 N []) :=
  ConLeche.SetTheory.Tower.TeleEq.symm
    (teleEq_teleOfDom_domOf F hs (F hs) [] fun _ => by rw [List.nil_append])

end ConLeche.SetModel
