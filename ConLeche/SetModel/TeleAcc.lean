module

public import ConLeche.SetModel.PiTele

@[expose] public section

/-!
# Bounds for a field telescope over holes

* an **item** is a member, an index list and a value: the hole list holds it when the value lies
  in the member's hole applied to the list (`HoldsS`); there are no frame positions to shift;
* **ordinary slots** (`ord l`): a field whose domain reads neither the holes nor a non-ordinary
  earlier field (`TAgr`); the telescope's bound unions over an ordinary field's values and reads
  a non-ordinary field at a junk value (`teleBound`).
-/

namespace ConLeche.SetModel
open SetTheory

universe u

variable {V : Type u} [SetTheory V]

/-! ## Items, smallness, guards -/

/-- A support item: a member, an index list, a value. -/
abbrev Occ (V : Type u) := Nat × List V × V

/-- **The holes hold the item**: the value lies in the member's hole applied to the list. -/
def HoldsS (hs : List V) (o : Occ V) : Prop := o.2.2 ∈ˢ appList (hs.getD o.1 empty) o.2.1

/-- The admissible items: at the members and list lengths `Q`. -/
def AdmS (Q : Nat → Nat → Prop) (o : Occ V) : Prop := Q o.1 o.2.1.length

/-- **Small at the level**: a member of `tg w` at a `Type`-valued level; nothing at `0`. -/
def SmallAt (w : Nat) (x : V) : Prop := w ≠ 0 → x ∈ˢ (tg w : V)

/-- A set of the level, else `∅`. -/
noncomputable def smallGuard (w : Nat) (S : V) : V :=
  open Classical in if SmallAt w S then S else empty

theorem smallGuard_mem {w : Nat} (hw : w ≠ 0) (S : V) : smallGuard w S ∈ˢ (tg w : V) := by
  unfold smallGuard
  split
  · rename_i h; exact h hw
  · exact empty_mem_tg w

theorem smallGuard_eq {w : Nat} {S : V} (h : SmallAt w S) : smallGuard w S = S := by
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

/-! ## The telescope's bound -/

/-- **The telescope's bound** (see the module docstring). -/
noncomputable def teleBound (w : Nat) (ord : Nat → Bool) (Af : Nat → List V → List V → V)
    (Dom : Nat → List V → List V → V) (hs : List V) : Nat → Nat → List V → V
  | _, 0, _ => empty
  | l, n + 1, pre => tagUnion (smallGuard w (Af l pre hs))
      (if ord l = true then
        sUnion (image (fun a => teleBound w ord Af Dom hs (l + 1) n (pre ++ [a]))
          (smallGuard w (Dom l pre hs)))
      else teleBound w ord Af Dom hs (l + 1) n (pre ++ [empty]))

theorem teleBoundS_mem {w : Nat} (hw : w ≠ 0) (ord : Nat → Bool)
    (Af : Nat → List V → List V → V) (Dom : Nat → List V → List V → V) (hs : List V) :
    ∀ (l n : Nat) (pre : List V), teleBound w ord Af Dom hs l n pre ∈ˢ (tg w : V)
  | _, 0, _ => empty_mem_tg w
  | l, n + 1, pre => by
    unfold teleBound
    refine tagUnion_mem hw (smallGuard_mem hw _) ?_
    split
    · exact (tg_isTGUniverse hw).famUnion_mem (smallGuard_mem hw _) fun a _ =>
        teleBoundS_mem hw ord Af Dom hs (l + 1) n _
    · exact teleBoundS_mem hw ord Af Dom hs (l + 1) n _

/-- **Earlier values agreeing at the ordinary slots.** -/
def TAgr (ord : Nat → Bool) (pre pre' : List V) : Prop :=
  pre.length = pre'.length ∧ ∀ i, i < pre.length → ord i = true → pre.getD i empty = pre'.getD i empty

theorem TAgr.snoc {ord : Nat → Bool} {pre pre' : List V} (h : TAgr ord pre pre')
    {a b : V} (hab : ord pre.length = true → a = b) : TAgr ord (pre ++ [a]) (pre' ++ [b]) := by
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

end ConLeche.SetModel
