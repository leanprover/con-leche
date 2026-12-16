module

public import ConLeche.Model.Inductives.TargetClasses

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
  generated calls (`genCall`, famKit's `call`), an `ih`'s value at a graph (`genIhVal`, the old
  `genIhAV` read at `genF g`), the generated step (`genStep`: the minor applied to the fields
  and the `ih` values, the old `genRb0`);
* `genIhVal_mem` and `genStepS_mem` — famKit's `hstep` at the generated family from the minor
  premise's typing (the old `genHstepG`/`genHstep`, with no `lamTower_mem_piTower`, no
  `consList` frame and no lift);
* `genIhVal_graph` — at the recursor's graph an `ih`'s value is the recursor leaf applied
  (`GenIotaRows`'s right-hand-side row, the old `hchain`).
-/

namespace ConLeche.Model
open ConLeche.SetModel SetTheory
open ConLeche.SetTheory (GraphRecKit tagged unionSet mem_unionSet tagged_mem_unionSet tagged_inj
  IsTy_of_mem_univ)
open ConLeche.SetTheory.Tower (TeleS FitsS HasTele HasListFun DefTeleS DefListFun)
open ConLeche (Name)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The member classes -/

/-- **A plain block's member classes**: class `c` is member `c` of the block's datum at the
recursor's level assignment and the prefix's first `nP` values. -/
@[expose] def memberCls (D : LfpDatum V) (ψ : Name → Nat) (G : Nat → List V → Prop) :
    TgtCls V :=
  TgtCls.single D ψ (fun xs => xs.take D.nP) id G

/-- **The member classes are clauses.** -/
theorem memberCls_ok {M : Name → List Nat → V} {D : LfpDatum V} (hcl : LfpClause M D)
    (ψ : Name → Nat) (G : Nat → List V → Prop) {K : Nat} (hK : K ≤ D.k) :
    (memberCls D ψ G).Ok M K :=
  ⟨fun _ _ => hcl, fun _ hc => Nat.lt_of_lt_of_le hc hK⟩

/-! ## 2. The generated rule's shape on values -/

/-- **A generated `ih`** at a rule's frame: its callee class, its own telescope, its index and
major arguments at the telescope's values, together with their first-order definability
witnesses. -/
structure GenIh (V : Type w) [SetTheory V] where
  t : Nat
  n : Nat
  tele : TeleS V n
  is : List V → List V
  x : List V → V
  tele_def : HasTele tele
  is_len : ∀ bs, (is bs).length = (is []).length
  is_def : DefList n (is []).length fun v => is (List.ofFn v)
  x_def : HasListFun n x

private theorem list_ofFn_getD_eq' {n : Nat} {L : List V} (hL : L.length = n) :
    (List.ofFn fun i : Fin n => L.getD i.val empty) = L := by
  apply List.ext_getElem (by simp [hL])
  intro i _ h2
  simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some]

@[fo_def] theorem _root_.ConLeche.SetTheory.Tower.DefTeleS.genIh_tele {k : Nat} (q : GenIh V) :
    DefTeleS k q.n fun _ => q.tele :=
  DefTeleS.const q.tele_def

@[fo_def] theorem _root_.ConLeche.SetTheory.DefList.genIh_is {k : Nat} (q : GenIh V)
    {L : (Fin k → V) → List V} (hL : DefList k q.n L) :
    DefList k (q.is []).length fun env => q.is (L env) := by
  refine ⟨fun env => q.is_len (L env), fun i hi => ?_⟩
  have hget := (q.is_def.getD i hi).comp fun j => hL.getD j.val j.isLt
  exact hget.congr fun env => by rw [list_ofFn_getD_eq' (hL.length env)]

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.genIh_x {k : Nat} (q : GenIh V)
    {L : (Fin k → V) → List V} (hL : DefList k q.n L) :
    DefFun k fun env => q.x (L env) :=
  DefListFun.apply_defList (DefListFun.const q.x_def) hL

/-- **The generated calls** (`genIhCallAt`): decoding `(c, j, fs)` calls the tagged major of
every `ih`'s callee at every fit of the `ih`'s telescope. -/
@[expose] def genCall (ihd : Nat → Nat → List V → List (GenIh V)) (tupOf : Nat → List V → V) :
    Nat → Nat → List V → V → Prop :=
  fun c j fs v => ∃ q ∈ ihd c j fs, ∃ bs, FitsS q.tele bs ∧ v = tagged q.t (tupOf q.t (q.is bs)) (q.x bs)

/-- **An `ih`'s value at the graph `g`**: the abstraction over its telescope of `g` at the
callee's tagged major. -/
@[expose] noncomputable def genIhVal (tupOf : Nat → List V → V) (g : V) (q : GenIh V)
    (htup : HasListFun (q.is []).length (tupOf q.t) := by
      exact DefListFun.of_defList fun _ _ _ _ hL => by fo_def) : V :=
  lamTele q.tele (fun bs => app g (tagged q.t (tupOf q.t (q.is bs)) (q.x bs))) q.tele_def
    (DefListFun.of_defList fun _ _ L _ hL => by
      have htup' := DefListFun.apply_defList (DefListFun.const htup) (DefList.genIh_is q hL)
      fo_def [htup'])

/-- **The generated step** (`genRb0`): the decoding's minor `mn c j` applied to the fields and
the `ih` values. -/
@[expose] noncomputable def genStep (mn : Nat → Nat → V) (ihd : Nat → Nat → List V → List (GenIh V))
    (tupOf : Nat → List V → V)
    (htup : ∀ c n, HasListFun n (tupOf c) := by
      intro _ _; exact DefListFun.of_defList fun _ _ _ _ hL => by fo_def) :
    Nat × Nat × List V → V → V :=
  fun e g => appList (mn e.1 e.2.1)
    (e.2.2 ++ (ihd e.1 e.2.1 e.2.2).map fun q => genIhVal tupOf g q (htup q.t (q.is []).length))

/-! ## 3. `hstep` at the generated family -/

section Step

variable {K ℓ : Nat} {Is Cr : Nat → V} {F : Nat → V → V → V} {tupOf : Nat → List V → V}
  {ihd : Nat → Nat → List V → List (GenIh V)}

/-- **An `ih`'s value lies in its binder's type** (the callee's motive over the `ih`'s
telescope), where every call it makes is a major of the classes and the graph lands in the
motive at every predecessor. -/
theorem genIhVal_mem
    (hF : ∀ c, c < K → ∀ i, i ∈ˢ Is c → ∀ x, x ∈ˢ app (Cr c) i → F c i x ∈ˢ (univ ℓ : V))
    {c j : Nat} {fs : List V} {q : GenIh V} (hq : q ∈ ihd c j fs) (ht : q.t < K)
    {htup : HasListFun (q.is []).length (tupOf q.t)}
    {hB : HasListFun q.n fun bs => F q.t (tupOf q.t (q.is bs)) (q.x bs)}
    (hcall : ∀ bs, FitsS q.tele bs → tagged q.t (tupOf q.t (q.is bs)) (q.x bs) ∈ˢ unionSet K Is Cr)
    {g : V} (hg : ∀ v, v ∈ˢ unionSet K Is Cr → genCall ihd tupOf c j fs v →
      app g v ∈ˢ famMot K F v) :
    genIhVal tupOf g q htup ∈ˢ
      piTele q.tele (fun bs => F q.t (tupOf q.t (q.is bs)) (q.x bs)) q.tele_def hB := by
  refine lamTele_mem q.tele (fun bs hbs => ?_) fun bs hbs => ?_
  · have hv := hg _ (hcall bs hbs) ⟨q, hq, bs, hbs, rfl⟩
    rwa [famMot_tagged ht] at hv
  · obtain ⟨c', hc', i', hi', x', hx', heq⟩ := mem_unionSet.mp (hcall bs hbs)
    obtain ⟨rfl, rfl, rfl⟩ := tagged_inj heq
    exact IsTy_of_mem_univ (hF _ hc' _ hi' _ hx')

/-- **famKit's `hstep` at the generated step**: at a decoding `(c, j, fs)` of index `i`, a minor
whose typing lands it, applied to the fields and to values of the `ih` binders' types, in the
motive at the constructed element (`hminor`: the minor premise's own type) — every `ih` calling
majors of the classes (`hcall`). -/
theorem genStepS_mem {mn : Nat → Nat → V} {injX : Nat → Nat → List V → V}
    (htup : ∀ c n, HasListFun n (tupOf c))
    (hB : ∀ q : GenIh V, HasListFun q.n fun bs => F q.t (tupOf q.t (q.is bs)) (q.x bs))
    (hF : ∀ c, c < K → ∀ i, i ∈ˢ Is c → ∀ x, x ∈ˢ app (Cr c) i → F c i x ∈ˢ (univ ℓ : V))
    {c j : Nat} {i : V} {fs : List V}
    (hcall : ∀ q ∈ ihd c j fs, q.t < K ∧
      ∀ bs, FitsS q.tele bs → tagged q.t (tupOf q.t (q.is bs)) (q.x bs) ∈ˢ unionSet K Is Cr)
    (hminor : ∀ hs : List V, hs.length = (ihd c j fs).length →
      (∀ (l : Nat) (q : GenIh V) (h : V), (ihd c j fs)[l]? = some q → hs[l]? = some h →
        h ∈ˢ piTele q.tele (fun bs => F q.t (tupOf q.t (q.is bs)) (q.x bs)) q.tele_def (hB q)) →
      appList (mn c j) (fs ++ hs) ∈ˢ F c i (injX c j fs))
    {g : V} (hg : ∀ v, v ∈ˢ unionSet K Is Cr → genCall ihd tupOf c j fs v →
      app g v ∈ˢ famMot K F v) :
    genStep mn ihd tupOf htup (c, j, fs) g ∈ˢ F c i (injX c j fs) := by
  refine hminor _ (List.length_map _) fun l q h hq hh => ?_
  rw [List.getElem?_map, hq, Option.map_some, Option.some.injEq] at hh
  subst hh
  have hmem : q ∈ ihd c j fs := List.mem_of_getElem? hq
  exact genIhVal_mem hF hmem (hcall q hmem).1 (hcall q hmem).2 hg

end Step

/-! ## 4. The `ih` values at the recursor's graph -/

/-- **At the recursor's graph an `ih`'s value is the callee's leaf applied** (the right-hand
side's row of `GenIotaRows`): where every fit of the `ih`'s telescope makes the prefix, the
index arguments and the major fit the callee's telescope, and the tagged major is a
predecessor. -/
theorem genIhVal_graph {ℓ K : Nat} {nT : Nat → Nat} (F : RecFam V ℓ K nT)
    {xs : List V} {P : V} (q : GenIh V) (ht : q.t < K) (hx : xs.length = F.rP q.t)
    (htup : HasListFun (q.is []).length (F.tupOf q.t))
    (hfit : ∀ bs, FitsS q.tele bs → FitsS (F.T q.t) (xs ++ q.is bs ++ [q.x bs]))
    (hpred : ∀ bs, FitsS q.tele bs → tagged q.t (F.tupOf q.t (q.is bs)) (q.x bs) ∈ˢ P) :
    genIhVal F.tupOf (graph (fun v => (F.kit xs).recAt v) P) q htup =
      lamTele q.tele (fun bs => appList (F.leaf q.t) (xs ++ q.is bs ++ [q.x bs]))
        q.tele_def (DefListFun.of_defList fun _ _ _ _ hL => by fo_def) := by
  refine lamTele_congr q.tele fun bs hbs => ?_
  rw [app_graph (hpred bs hbs), RecFam.leaf_fold ht hx (hfit bs hbs)]

end ConLeche.Model
