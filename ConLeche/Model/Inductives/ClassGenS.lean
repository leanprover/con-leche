module

public import ConLeche.Model.Inductives.TargetClassesS

public section

/-!
# The generated recursor family's classes and steps on values (task NOTERM, L5 Class)

The value-level home of `ClassRecKit.lean`, `ClassGenStep.lean` and `ClassGenUniq.lean`.  With
set-valued leaves most of those files go:

* `graphKitR` is `famKit` (`SetModel/RecFam.lean`), `graphRecPre_coreR` (the candidate tuple
  through `famCandG`, the chain frame, `iotaEqsAV`) is `RecFamS.leaf` with `leaf_mem` /
  `leaf_iota`; `genUniq` is `TgtClsS.huniq` (`TargetClassesS.lean`); the `ih` shape's chain
  reading (`interp_ihShape_congr`, `genIhs_hihRead`, `IhDatumBelow`) has nothing to read: the
  recursors are the model's constants, never chain variables;
* **the member classes** are one clause at one frame: `TgtClsS.single` at the block's datum, the
  recursor's level assignment and the prefix's first `nP` values (`memberCls`,
  `memberCls_ok`); member and outside classes together are `tgtClsOf` (`TargetClassS.lean`);
* what stays is the generated rule's SHAPE on values: an `ih` (`GenIhS`: its callee, its own
  telescope, its index and major arguments as functions of the telescope's values), the
  generated calls (`genCallS`, famKit's `call`), an `ih`'s value at a graph (`genIhVal`, the old
  `genIhAV` read at `genF g`), the generated step (`genStepS`: the minor applied to the fields
  and the `ih` values, the old `genRb0`);
* `genIhVal_mem` and `genStepS_mem` — famKit's `hstep` at the generated family from the minor
  premise's typing (the old `genHstepG`/`genHstep`, with no `lamTower_mem_piTower`, no
  `consList` frame and no lift);
* `genIhVal_graph` — at the recursor's graph an `ih`'s value is the recursor leaf applied
  (`GenIotaRowsS`'s right-hand-side row, the old `hchain`).
-/

namespace ConLeche.Model
open ConLeche.SetModel SetTheory
open ConLeche.SetTheory (GraphRecKit tagged unionSet mem_unionSet tagged_mem_unionSet tagged_inj
  IsTy_of_mem_univ)
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Name)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The member classes -/

/-- **A plain block's member classes**: class `c` is member `c` of the block's datum at the
recursor's level assignment and the prefix's first `nP` values. -/
@[expose] def memberCls (D : LfpDatumS V) (ψ : Name → Nat) (G : Nat → List V → Prop) :
    TgtClsS V :=
  TgtClsS.single D ψ (fun xs => xs.take D.nP) id G

/-- **The member classes are clauses.** -/
theorem memberCls_ok {M : Name → List Nat → V} {D : LfpDatumS V} (hcl : LfpClauseS M D)
    (ψ : Name → Nat) (G : Nat → List V → Prop) {K : Nat} (hK : K ≤ D.k) :
    (memberCls D ψ G).Ok M K :=
  ⟨fun _ _ => hcl, fun _ hc => Nat.lt_of_lt_of_le hc hK⟩

/-! ## 2. The generated rule's shape on values -/

/-- **A generated `ih`** at a rule's frame: its callee class, its own telescope, its index and
major arguments at the telescope's values. -/
structure GenIhS (V : Type w) where
  t : Nat
  n : Nat
  tele : TeleS V n
  is : List V → List V
  x : List V → V

/-- **The generated calls** (`genIhCallAt`): decoding `(c, j, fs)` calls the tagged major of
every `ih`'s callee at every fit of the `ih`'s telescope. -/
@[expose] def genCallS (ihd : Nat → Nat → List V → List (GenIhS V)) (tupOf : Nat → List V → V) :
    Nat → Nat → List V → V → Prop :=
  fun c j fs v => ∃ q ∈ ihd c j fs, ∃ bs, FitsS q.tele bs ∧ v = tagged q.t (tupOf q.t (q.is bs)) (q.x bs)

/-- **An `ih`'s value at the graph `g`**: the abstraction over its telescope of `g` at the
callee's tagged major. -/
@[expose] noncomputable def genIhVal (tupOf : Nat → List V → V) (g : V) (q : GenIhS V) : V :=
  lamTele q.tele fun bs => app g (tagged q.t (tupOf q.t (q.is bs)) (q.x bs))

/-- **The generated step** (`genRb0`): the decoding's minor `mn c j` applied to the fields and
the `ih` values. -/
@[expose] noncomputable def genStepS (mn : Nat → Nat → V) (ihd : Nat → Nat → List V → List (GenIhS V))
    (tupOf : Nat → List V → V) : Nat × Nat × List V → V → V :=
  fun e g => appList (mn e.1 e.2.1) (e.2.2 ++ (ihd e.1 e.2.1 e.2.2).map (genIhVal tupOf g))

/-! ## 3. `hstep` at the generated family -/

section Step

variable {K ℓ : Nat} {Is Cr : Nat → V} {F : Nat → V → V → V} {tupOf : Nat → List V → V}
  {ihd : Nat → Nat → List V → List (GenIhS V)}

/-- **An `ih`'s value lies in its binder's type** (the callee's motive over the `ih`'s
telescope), where every call it makes is a major of the classes and the graph lands in the
motive at every predecessor. -/
theorem genIhVal_mem
    (hF : ∀ c, c < K → ∀ i, i ∈ˢ Is c → ∀ x, x ∈ˢ app (Cr c) i → F c i x ∈ˢ (univ ℓ : V))
    {c j : Nat} {fs : List V} {q : GenIhS V} (hq : q ∈ ihd c j fs) (ht : q.t < K)
    (hcall : ∀ bs, FitsS q.tele bs → tagged q.t (tupOf q.t (q.is bs)) (q.x bs) ∈ˢ unionSet K Is Cr)
    {g : V} (hg : ∀ v, v ∈ˢ famPred (K := K) Is Cr (genCallS ihd tupOf) (c, j, fs) →
      app g v ∈ˢ famMot K F v) :
    genIhVal tupOf g q ∈ˢ piTele q.tele fun bs => F q.t (tupOf q.t (q.is bs)) (q.x bs) := by
  refine lamTele_mem q.tele (fun bs hbs => ?_) fun bs hbs => ?_
  · have hv := hg _ (mem_famPred.mpr ⟨hcall bs hbs, q, hq, bs, hbs, rfl⟩)
    rwa [famMot_tagged ht] at hv
  · obtain ⟨c', hc', i', hi', x', hx', heq⟩ := mem_unionSet.mp (hcall bs hbs)
    obtain ⟨rfl, rfl, rfl⟩ := tagged_inj heq
    exact IsTy_of_mem_univ (hF _ hc' _ hi' _ hx')

/-- **famKit's `hstep` at the generated step**: at a decoding `(c, j, fs)` of index `i`, a minor
whose typing lands it, applied to the fields and to values of the `ih` binders' types, in the
motive at the constructed element (`hminor`: the minor premise's own type) — every `ih` calling
majors of the classes (`hcall`). -/
theorem genStepS_mem {mn : Nat → Nat → V} {injX : Nat → Nat → List V → V}
    (hF : ∀ c, c < K → ∀ i, i ∈ˢ Is c → ∀ x, x ∈ˢ app (Cr c) i → F c i x ∈ˢ (univ ℓ : V))
    {c j : Nat} {i : V} {fs : List V}
    (hcall : ∀ q ∈ ihd c j fs, q.t < K ∧
      ∀ bs, FitsS q.tele bs → tagged q.t (tupOf q.t (q.is bs)) (q.x bs) ∈ˢ unionSet K Is Cr)
    (hminor : ∀ hs : List V, hs.length = (ihd c j fs).length →
      (∀ (l : Nat) (q : GenIhS V) (h : V), (ihd c j fs)[l]? = some q → hs[l]? = some h →
        h ∈ˢ piTele q.tele fun bs => F q.t (tupOf q.t (q.is bs)) (q.x bs)) →
      appList (mn c j) (fs ++ hs) ∈ˢ F c i (injX c j fs))
    {g : V} (hg : ∀ v, v ∈ˢ famPred (K := K) Is Cr (genCallS ihd tupOf) (c, j, fs) →
      app g v ∈ˢ famMot K F v) :
    genStepS mn ihd tupOf (c, j, fs) g ∈ˢ F c i (injX c j fs) := by
  refine hminor _ (List.length_map _) fun l q h hq hh => ?_
  rw [List.getElem?_map, hq, Option.map_some, Option.some.injEq] at hh
  subst hh
  have hmem : q ∈ ihd c j fs := List.mem_of_getElem? hq
  exact genIhVal_mem hF hmem (hcall q hmem).1 (hcall q hmem).2 hg

end Step

/-! ## 4. The `ih` values at the recursor's graph -/

/-- **At the recursor's graph an `ih`'s value is the callee's leaf applied** (the right-hand
side's row of `GenIotaRowsS`): where every fit of the `ih`'s telescope makes the prefix, the
index arguments and the major fit the callee's telescope, and the tagged major is a
predecessor. -/
theorem genIhVal_graph {ℓ K : Nat} {R : Type w} {nT : Nat → Nat} (F : RecFamS V ℓ K R nT)
    {xs : List V} {P : V} (q : GenIhS V) (hx : xs.length = F.rP q.t)
    (hfit : ∀ bs, FitsS q.tele bs → FitsS (F.T q.t) (xs ++ q.is bs ++ [q.x bs]))
    (hpred : ∀ bs, FitsS q.tele bs → tagged q.t (F.tupOf q.t (q.is bs)) (q.x bs) ∈ˢ P) :
    genIhVal F.tupOf (graph (fun v => (F.kit xs).recAt v) P) q =
      lamTele q.tele fun bs => appList (F.leaf q.t) (xs ++ q.is bs ++ [q.x bs]) := by
  refine lamTele_congr q.tele fun bs hbs => ?_
  rw [app_graph (hpred bs hbs), RecFamS.leaf_fold hx (hfit bs hbs)]

end ConLeche.Model
