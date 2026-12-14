module

public import ConLeche.SetModel.Access
public import ConLeche.SetModel.GraphRec
public import ConLeche.SetModel.PiTele

public section

/-!
# The generated recursor family's classes and steps on values (task NOTERM, L5 Class)

The value-level home of `ClassRecKit.lean`, `ClassGenStep.lean` and `ClassGenUniq.lean`.  With
set-valued leaves most of those files go:

* `graphKitR` is `famKit` (`SetModel/RecFam.lean`), `graphRecPre_coreR` (the candidate tuple
  through `famCandG`, the chain frame, `iotaEqsAV`) is `RecFam.leaf` with `leaf_mem` /
  `leaf_iota`; `genUniq` is `TgtCls.huniq` (`TargetClasses.lean`); the `ih` shape's chain
  reading (`interp_ihShape_congr`, `genIhs_hihRead`, `IhDatumBelow`) has nothing to read: the
  recursors are the model's constants, never chain variables;
* **the member classes** are one clause at one frame: `TgtCls.single` at the block's datum, the
  recursor's level assignment and the prefix's first `nP` values (`memberCls`,
  `memberCls_ok`); member and outside classes together are `tgtClsOf` (`TargetClassS.lean`);
* what stays is the generated rule's SHAPE on values: an `ih` (`GenIh`: its callee, its own
  telescope, its index and major arguments as functions of the telescope's values), the
  generated calls (`genCall`, `GenFam.call`), an `ih`'s value at a function (`genIhVal`, the old
  `genIhAV` read at `genF g`), the generated step (`genStep`: the minor applied to the fields
  and the `ih` values, the old `genRb0`);
* `genStepS_mem` — the generated step's typing from the minor
  premise's typing (the old `genHstepG`/`genHstep`, with no `lamTower_mem_piTower`, no
  `consList` frame and no lift).
-/

namespace ConLeche.Model
open ConLeche.SetModel SetTheory
open ConLeche.SetTheory (InTup IsTy_of_mem_univ)
open ConLeche.SetTheory.Tower (TeleS FitsS)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 2. The generated rule's shape on values -/

/-- **A generated `ih`** at a rule's frame: its callee class, its own telescope, its index and
major arguments at the telescope's values. -/
structure GenIh (V : Type w) where
  t : Nat
  n : Nat
  tele : TeleS V n
  is : List V → List V
  x : List V → V

structure GenPosition (fields : List (GenIh V)) where
  field : GenIh V
  mem : field ∈ fields
  args : List V
  fit : FitsS field.tele args

/-- **The generated calls** (`genIhCallAt`): decoding `(c, j, fs)` calls the tagged major of
every `ih`'s callee at every fit of the `ih`'s telescope. -/
@[expose] def genCall (ihd : Nat → Nat → List V → List (GenIh V)) (tupOf : Nat → List V → V) :
    ConLeche.SetTheory.Branches (Nat × V × V) (Nat × Nat × List V) where
  Pos d := GenPosition (ihd d.1 d.2.1 d.2.2)
  child _ p := (p.field.t, tupOf p.field.t (p.field.is p.args), p.field.x p.args)

/-- **An `ih`'s value at the function `g`**: the abstraction over its telescope of `g` at the
callee's tagged major. -/
@[expose] noncomputable def genIhVal {fields : List (GenIh V)} (g : GenPosition fields → V)
    (q : {q // q ∈ fields}) : V :=
  open Classical in
  lamTele q.val.tele fun bs => if h : FitsS q.val.tele bs then g ⟨q.val, q.property, bs, h⟩
    else ConLeche.SetTheory.pt

/-- **The generated step** (`genRb0`): the decoding's minor `mn c j` applied to the fields and
the `ih` values. -/
@[expose] noncomputable def genStep (mn : Nat → Nat → V) (ihd : Nat → Nat → List V → List (GenIh V))
    (e : Nat × Nat × List V) (g : GenPosition (ihd e.1 e.2.1 e.2.2) → V) : V :=
  appList (mn e.1 e.2.1) (e.2.2 ++ (ihd e.1 e.2.1 e.2.2).attach.map (genIhVal g))

/-! ## 3. `hstep` at the generated family -/

section Step

variable {K ℓ : Nat} {Is Cr : Nat → V} {F : Nat → V → V → V} {tupOf : Nat → List V → V}
  {ihd : Nat → Nat → List V → List (GenIh V)}

/-- **famKit's `hstep` at the generated step**: at a decoding `(c, j, fs)` of index `i`, a minor
whose typing lands it, applied to the fields and to values of the `ih` binders' types, in the
motive at the constructed element (`hminor`: the minor premise's own type) — every `ih` calling
majors of the classes (`hcall`). -/
theorem genStepS_mem {mn : Nat → Nat → V} {injX : Nat → Nat → List V → V}
    (hF : ∀ c, c < K → ∀ i, i ∈ˢ Is c → ∀ x, x ∈ˢ app (Cr c) i → F c i x ∈ˢ (univ ℓ : V))
    {c j : Nat} {i : V} {fs : List V}
    (hcall : ∀ q ∈ ihd c j fs, q.t < K ∧
      ∀ bs, FitsS q.tele bs → InTup K Is Cr (q.t, tupOf q.t (q.is bs), q.x bs))
    (hminor : ∀ hs : List V, hs.length = (ihd c j fs).length →
      (∀ (l : Nat) (q : GenIh V) (h : V), (ihd c j fs)[l]? = some q → hs[l]? = some h →
        h ∈ˢ piTele q.tele fun bs => F q.t (tupOf q.t (q.is bs)) (q.x bs)) →
      appList (mn c j) (fs ++ hs) ∈ˢ F c i (injX c j fs))
    {g : GenPosition (ihd c j fs) → V} (hg : ∀ p,
      let v := (genCall ihd tupOf).child (c, j, fs) p
      g p ∈ˢ F v.1 v.2.1 v.2.2) :
    genStep mn ihd (c, j, fs) g ∈ˢ F c i (injX c j fs) := by
  refine hminor _ (by simp) fun l q h hq hh => ?_
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hq
  rw [List.getElem?_eq_getElem (by simpa using hl), Option.some.injEq] at hh
  subst h
  rw [List.getElem_map, List.getElem_attach, genIhVal]
  have hf := (hcall _ (List.getElem_mem hl)).2
  refine lamTele_mem _ (fun bs hbs => ?_) ?_
  · rw [dite_eq_left hbs]
    exact hg _
  intro bs hbs
  have ⟨ht, hi, hx⟩ := hf bs hbs
  exact IsTy_of_mem_univ (hF _ ht _ hi _ hx)

end Step

end ConLeche.Model
