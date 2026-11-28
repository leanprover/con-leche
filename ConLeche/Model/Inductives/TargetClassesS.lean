module

public import ConLeche.Model.Env.LfpS
public import ConLeche.SetModel.RecFam

public section

/-!
# The recursor's classes on values (task NOTERM, wave B, L5 Target)

The value-level home of `TargetClasses.lean` (`tgtClsD`/`tgtClsψ`/`tgtClsFr`/`tgtClsM`,
`tgtClsIs`/`tgtClsCr`/`tgtClsInj`/`tgtClsU`/`tgtClsNIdx`/`tgtClsTup`/`tgtClsFit`), of
`ClassGenUniq.genUniq` and of the class induction's interface (`TgtClassIndG`,
`TargetClassRows.lean`), in the shape `famKit` (`SetModel/RecFam.lean`) reads.

Every recursor class `c` is ONE recorded lfp clause (`LfpDatumS`, `Model/Env/LfpS.lean`) read at
a level assignment `ψ c`, a parameter list `ps c xs` (a function of the recursor's prefix spine
`xs`) and a component `m c` (`TgtClsS`):

* a MEMBER major's class is the block's own datum at the recursor's `ψ`, the prefix's first `nP`
  values (`xs.take nP`) and the member;
* an OUTSIDE major `I.{lvls} ds` is the recorded block holding `I` (`TgtOutClsS`,
  `TargetClassS.lean`) at `Level.assign lps (lvls.map (Level.eval ψ))`, the parameters
  `ds.map (eval M ψ (prefixVal xs) ρ₀)` (the major's parameter expressions over the prefix's
  free variables `0 ..< rP`, read at the prefix spine — the old key frame `keyFrame
  (tgtOutDsa …)`, with no reading and no shift) and the member.

The class's index set is the clause's, guarded by the class's guard `G c xs` (the prefix fit)
and by the parameters' fit (`Live`); the carrier, the injections and the decoding fit (the hole
fit at the carrier) are the clause's.  The rows here need only the clauses (`TgtClsS.Ok`):

* `mem_Is`, `Is_cases`, `tupOf_mem_Is` — the index set;
* `former_eq`, `split_of_former` — a major of the class's former is a major of the class
  (RecFamS's `hsplit`, from the clause's `leaf`);
* `ctor_eq`, `inj_mem`, `dec_of_fit` — a fitting constructor spine is a decoding (the clause's
  `ctor` and the fixed point);
* `dec_of_mem` — every major decodes (`carrier_case`);
* `huniq` — `famKit`'s uniqueness row (`genUniq`);
* `ClassInd` — `famKit`'s induction row, as an interface (`TgtClassIndG`); `classInd_single` —
  it at classes of ONE clause at ONE frame (a plain block's member classes), from the clause's
  carrier induction (`lfpClauseS_induction`) and a landing premise for the calls;
* `kitAt` — the kit at a prefix spine, `huniq` filled in.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory (GraphRecKit tagged unionSet mem_unionSet tagged_mem_unionSet tagged_inj
  InTupleSpace TupleLe lfpTuple_induction sepTuple sepTuple_mem sepTuple_le mem_app_sepTuple_imp
  huniq_of_dec huniq_of_prop)
open ConLeche.SetTheory.Tower (TeleS FitsS towerSet mkTower ptAt projList towerSet_elim
  towerSet_zero_elim ptAt_mkTower_mem ptAt_pos ptAt_zero projS_pt projS_mkTower)
open ConLeche.SetTheory (eq_pt_of_mem_univZero univ_zero)
open ConLeche (Name)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The clause's carrier induction -/

/-- **Induction over a clause's carrier** (`lfpTuple_induction` through the fibre law): a
property of the carrier's elements that holds of every injection of a hole fit at a tuple below
the carrier whose elements have it, holds everywhere. -/
theorem lfpClauseS_induction {M : Name → List Nat → V} {D : LfpDatumS V} (h : LfpClauseS M D)
    {ψ : Name → Nat} {ps : List V} (hp : FitsS (D.params ψ) ps) (P : Nat → V → V → Prop)
    (hP : ∀ Y, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) Y →
      TupleLe D.N (D.idx ψ ps) Y (D.carrier ψ ps) →
      (∀ n, n < D.N → ∀ t, t ∈ˢ D.idx ψ ps n → ∀ y, y ∈ˢ app (Y n) t → P n t y) →
      ∀ c, c < D.N → ∀ t, t ∈ˢ D.idx ψ ps c → ∀ j fs, D.HFits ψ ps Y t c j fs →
        P c t (D.inj ψ c j fs)) :
    ∀ c, c < D.N → ∀ t, t ∈ˢ D.idx ψ ps c → ∀ x, x ∈ˢ app (D.carrier ψ ps c) t → P c t x := by
  refine lfpTuple_induction (h.closed hp) (h.mono hp) (h.maps ψ ps hp) P
    fun c hc t ht x hx => ?_
  obtain ⟨j, fs, hf, rfl⟩ := (h.fibre ψ ps hp _ (sepTuple_mem _ _ _ _ _) c hc t ht x).mp hx
  exact hP _ (sepTuple_mem _ _ _ _ _) (sepTuple_le _ _ _ _ _)
    (fun n _ t ht y hy => (mem_app_sepTuple_imp ht hy).2) c hc t ht j fs hf

/-! ## 2. The class data -/

/-- **The recursor's classes, on values**: class `c` is the recorded clause `D c` at the level
assignment `ψ c`, at the parameters `ps c xs` (the prefix spine `xs` read), at component `m c`;
its guard at a prefix spine is `G c xs`. -/
structure TgtClsS (V : Type w) where
  /-- class `c`'s recorded datum -/
  D : Nat → LfpDatumS V
  /-- class `c`'s level assignment -/
  ψ : Nat → Name → Nat
  /-- class `c`'s component -/
  m : Nat → Nat
  /-- class `c`'s parameters at the prefix spine -/
  ps : Nat → List V → List V
  /-- class `c`'s guard at the prefix spine -/
  G : Nat → List V → Prop

namespace TgtClsS

variable (C : TgtClsS V)

/-- **Class `c` is live** at the prefix spine `xs`: guarded, its parameters fit its block. -/
@[expose] def Live (xs : List V) (c : Nat) : Prop :=
  C.G c xs ∧ FitsS ((C.D c).params (C.ψ c)) (C.ps c xs)

/-- Class `c`'s index telescope at the prefix spine `xs`. -/
@[expose] def ids (xs : List V) (c : Nat) : TeleS V ((C.D c).nIdx (C.m c)) :=
  (C.D c).ids (C.m c) (C.ψ c) (C.ps c xs)

/-- Class `c`'s index-tuple sort. -/
@[expose] def u (c : Nat) : Nat := (C.D c).u (C.m c) (C.ψ c)

/-- Class `c`'s index count. -/
@[expose] def nIdx (c : Nat) : Nat := (C.D c).nIdx (C.m c)

/-- Class `c`'s constructor count. -/
@[expose] def nCt (c : Nat) : Nat := (C.D c).nctors (C.m c)

/-- **Class `c`'s index set** (`tgtClsIs`): the clause's at a live class, empty otherwise. -/
@[expose] noncomputable def Is (xs : List V) (c : Nat) : V :=
  open Classical in
  if C.Live xs c then (C.D c).idx (C.ψ c) (C.ps c xs) (C.m c) else empty

/-- **Class `c`'s carrier** (`tgtClsCr`). -/
@[expose] noncomputable def Cr (xs : List V) (c : Nat) : V :=
  (C.D c).carrier (C.ψ c) (C.ps c xs) (C.m c)

/-- Class `c`'s injection (`tgtClsInj`). -/
@[expose] noncomputable def injX (c j : Nat) (fs : List V) : V :=
  (C.D c).inj (C.ψ c) (C.m c) j fs

/-- Class `c`'s index tuple of an index spine (`tgtClsTup`). -/
@[expose] noncomputable def tupOf (c : Nat) (is : List V) : V := ptAt (C.u c) (mkTower is)

/-- **The decoding fit at class `c`** (`tgtClsFit`): the clause's hole fit at the carrier. -/
@[expose] def fit (xs : List V) (c : Nat) (i : V) (j : Nat) (fs : List V) : Prop :=
  (C.D c).HFits (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs)) i (C.m c) j fs

/-- **The classes are clauses**: each of the first `K` classes' data is a recorded clause in
the model `M`, its component a member. -/
structure Ok (M : Name → List Nat → V) (K : Nat) : Prop where
  cl : ∀ c, c < K → LfpClauseS M (C.D c)
  mem : ∀ c, c < K → C.m c < (C.D c).k

variable {C}

theorem Ok.lt_N {M : Name → List Nat → V} {K : Nat} (h : C.Ok M K) {c : Nat} (hc : c < K) :
    C.m c < (C.D c).N :=
  Nat.lt_of_lt_of_le (h.mem c hc) (h.cl c hc).kN

/-! ### The index set -/

theorem Is_of {xs : List V} {c : Nat} (hl : C.Live xs c) :
    C.Is xs c = (C.D c).idx (C.ψ c) (C.ps c xs) (C.m c) := by
  classical
  rw [Is, ite_eq_left hl]

theorem Is_of_not {xs : List V} {c : Nat} (hl : ¬ C.Live xs c) : C.Is xs c = empty := by
  classical
  rw [Is, ite_eq_right hl]

theorem mem_Is {xs : List V} {c : Nat} {i : V} :
    i ∈ˢ C.Is xs c ↔ C.Live xs c ∧ i ∈ˢ towerSet (C.u c) (C.ids xs c) := by
  by_cases hl : C.Live xs c
  · rw [Is_of hl]; exact ⟨fun h => ⟨hl, h⟩, fun h => h.2⟩
  · rw [Is_of_not hl]
    exact ⟨fun h => absurd h (not_mem_empty i), fun h => absurd h.1 hl⟩

/-- A class with an index is live. -/
theorem live_of_mem_Is {xs : List V} {c : Nat} {i : V} (hi : i ∈ˢ C.Is xs c) : C.Live xs c :=
  (mem_Is.mp hi).1

/-- An index of a class is in its clause's index set. -/
theorem idx_of_mem_Is {xs : List V} {c : Nat} {i : V} (hi : i ∈ˢ C.Is xs c) :
    i ∈ˢ (C.D c).idx (C.ψ c) (C.ps c xs) (C.m c) := by
  rw [← Is_of (live_of_mem_Is hi)]; exact hi

/-- **A fitting index spine's tuple is an index** of a live class. -/
theorem tupOf_mem_Is {xs : List V} {c : Nat} {is : List V} (hl : C.Live xs c)
    (his : FitsS (C.ids xs c) is) : C.tupOf c is ∈ˢ C.Is xs c :=
  mem_Is.mpr ⟨hl, ptAt_mkTower_mem his⟩

/-- **Every index is the tuple of a fitting index spine** (the spine recovered from the tuple,
`isOfW`). -/
theorem Is_cases {xs : List V} {c : Nat} {i : V} (hi : i ∈ˢ C.Is xs c) :
    C.Live xs c ∧ ∃ is, FitsS (C.ids xs c) is ∧ i = C.tupOf c is := by
  obtain ⟨hl, hi⟩ := mem_Is.mp hi
  refine ⟨hl, ?_⟩
  by_cases hu : C.u c = 0
  · rw [hu] at hi
    obtain ⟨rfl, is, his⟩ := towerSet_zero_elim _ hi
    exact ⟨is, his, by rw [tupOf, hu]; rfl⟩
  · obtain ⟨hfit, heq⟩ := towerSet_elim hu _ hi
    exact ⟨_, hfit, by rw [tupOf, ptAt_pos hu]; exact heq⟩

/-! ### Majors of the class's former -/

/-- **The class's former at its parameters and a fitting index spine is its carrier's fibre**
(the clause's `leaf`). -/
theorem former_eq {M : Name → List Nat → V} {K : Nat} (h : C.Ok M K) {c : Nat} (hc : c < K)
    {xs : List V} (hl : C.Live xs c) {is : List V} (his : FitsS (C.ids xs c) is) :
    appList (M ((C.D c).member (C.m c)) ((C.D c).lps.map (C.ψ c))) (C.ps c xs ++ is)
      = app (C.Cr xs c) (C.tupOf c is) :=
  (h.cl c hc).leaf _ (h.mem c hc) _ _ _ hl.2 his

/-- **A major of the class's former is a major of the class** (`RecFamS.hsplit`, the old
`GenClsSplit` at the class): its index tuple is an index, the major in the carrier there. -/
theorem split_of_former {M : Name → List Nat → V} {K : Nat} (h : C.Ok M K) {c : Nat} (hc : c < K)
    {xs : List V} (hl : C.Live xs c) {is : List V} (his : FitsS (C.ids xs c) is) {x : V}
    (hx : x ∈ˢ appList (M ((C.D c).member (C.m c)) ((C.D c).lps.map (C.ψ c))) (C.ps c xs ++ is)) :
    C.tupOf c is ∈ˢ C.Is xs c ∧ x ∈ˢ app (C.Cr xs c) (C.tupOf c is) :=
  ⟨tupOf_mem_Is hl his, by rw [← former_eq h hc hl his]; exact hx⟩

/-! ### Decodings -/

/-- **A decoding's injection is in the carrier.** -/
theorem inj_mem {M : Name → List Nat → V} {K : Nat} (h : C.Ok M K) {c : Nat} (hc : c < K)
    {xs : List V} {i : V} (hi : i ∈ˢ C.Is xs c) {j : Nat} {fs : List V}
    (hf : C.fit xs c i j fs) : C.injX c j fs ∈ˢ app (C.Cr xs c) i :=
  (h.cl c hc).inj_mem (live_of_mem_Is hi).2 (h.lt_N hc) (idx_of_mem_Is hi) hf

/-- **A fitting constructor spine reads to the injection** (the clause's `ctor`): constructor
`j` of class `c` at the class's parameters and a decoding fit. -/
theorem ctor_eq {M : Name → List Nat → V} {K : Nat} (h : C.Ok M K) {c : Nat} (hc : c < K)
    {xs : List V} {i : V} (hi : i ∈ˢ C.Is xs c) {j : Nat} {fs : List V}
    (hf : C.fit xs c i j fs) :
    appList (M ((C.D c).ctorName (C.m c) j) ((C.D c).lps.map (C.ψ c))) (C.ps c xs ++ fs)
      = C.injX c j fs :=
  (h.cl c hc).ctor _ (h.lt_N hc) j _ _ _ _ (live_of_mem_Is hi).2 (idx_of_mem_Is hi) hf

/-- **A decoding fit is a decoding** of the tagged injection, a major of the classes' union. -/
theorem dec_of_fit {M : Name → List Nat → V} {K : Nat} (h : C.Ok M K) {c : Nat} (hc : c < K)
    {xs : List V} {i : V} (hi : i ∈ˢ C.Is xs c) {j : Nat} {fs : List V}
    (hf : C.fit xs c i j fs) :
    famDec (K := K) (C.Is xs) C.injX C.nCt (C.fit xs) (tagged c i (C.injX c j fs)) (c, j, fs) ∧
      tagged c i (C.injX c j fs) ∈ˢ unionSet K (C.Is xs) (C.Cr xs) :=
  ⟨⟨hc, hf.1, i, hi, hf, rfl⟩, tagged_mem_unionSet hc hi (inj_mem h hc hi hf)⟩

/-- At a telescope of `Prop` domains every fitting value is the point. -/
theorem eq_pt_of_fitsS_teleIn_zero : ∀ {n : Nat} {T : TeleS V n} {as : List V},
    TeleIn 0 T → FitsS T as → ∀ a ∈ as, a = pt
  | _, .nil, [], _, _, _, ha => nomatch ha
  | _, .cons _ B, b :: bs, hT, hf, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact eq_pt_of_mem_univZero (univ_zero (V := V) ▸ (TeleIn_cons.mp hT).1) hf.1
    · exact eq_pt_of_fitsS_teleIn_zero ((TeleIn_cons.mp hT).2 b hf.1) hf.2 a ha

/-- **A constructor's fields at the carrier's holes decode** (the old decoding row `hdec`, on
the clause): at a live class, fields fitting constructor `j`'s field telescope at the holes of
the carrier hole-fit it at the tuple of the result indices, an index of the class. -/
theorem fit_of_fields {M : Name → List Nat → V} {K : Nat} (h : C.Ok M K) {c : Nat} (hc : c < K)
    {xs : List V} (hl : C.Live xs c) {j : Nat} (hj : j < C.nCt c) {fs : List V}
    (hfs : FitsS ((C.D c).fields (C.ψ c) (C.m c) j (C.ps c xs)
      ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs)))) fs) :
    C.fit xs c (C.tupOf c ((C.D c).resIdx (C.ψ c) (C.m c) j (C.ps c xs)
        ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs))) fs)) j fs ∧
      C.tupOf c ((C.D c).resIdx (C.ψ c) (C.m c) j (C.ps c xs)
        ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs))) fs)
        ∈ˢ C.Is xs c := by
  have hri := (h.cl c hc).resIdxFit _ _ hl.2 _ (h.lt_N hc) j hj fs hfs
  refine ⟨⟨hj, hfs, hri.length_eq, fun l hl' => ?_⟩, tupOf_mem_Is hl hri⟩
  have hlen := hri.length_eq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  by_cases hu : C.u c = 0
  · have h0 : TeleIn 0 (C.ids xs c) := by
      have := (h.cl c hc).idxOk _ _ hl.2 _ (h.lt_N hc); rw [← hu]; exact this
    rw [tupOf, hu, ptAt_zero, projS_pt]
    exact eq_pt_of_fitsS_teleIn_zero h0 hri _ (List.getElem_mem _)
  · rw [tupOf, ptAt_pos hu, projS_mkTower]

/-- **Every major decodes** (the clause's case analysis at the fixed point). -/
theorem dec_of_mem {M : Name → List Nat → V} {K : Nat} (h : C.Ok M K) {xs : List V} {v : V}
    (hv : v ∈ˢ unionSet K (C.Is xs) (C.Cr xs)) :
    ∃ e, famDec (K := K) (C.Is xs) C.injX C.nCt (C.fit xs) v e := by
  obtain ⟨c, hc, i, hi, x, hx, rfl⟩ := mem_unionSet.mp hv
  obtain ⟨j, fs, hf, rfl⟩ :=
    (h.cl c hc).carrier_case (live_of_mem_Is hi).2 (h.lt_N hc) (idx_of_mem_Is hi) hx
  exact ⟨(c, j, fs), hc, hf.1, i, hi, hf, rfl⟩

/-! ### Uniqueness -/

/-- **`famKit`'s `huniq` at the classes** (`genUniq`): two decodings of a major are equal, or
the motive's value there is a subsingleton.  At `ℓ = 0` the motive is a truth value (`hF`); at
a class of nonzero width the clause's injection is injective (`mkInj`); at a `Prop`-valued class
under a large eliminator the premise `hlic` (fits at one index tuple coincide: the elimination
guard's criterion). -/
theorem huniq {M : Name → List Nat → V} {K : Nat} (h : C.Ok M K) {xs : List V} {ℓ : Nat}
    {F : Nat → V → V → V}
    (hF : ∀ c, c < K → ∀ i, i ∈ˢ C.Is xs c → ∀ x, x ∈ˢ app (C.Cr xs c) i →
      F c i x ∈ˢ (univ ℓ : V))
    (hlic : ℓ ≠ 0 → ∀ c, c < K → (C.D c).w (C.ψ c) = 0 → ∀ i, i ∈ˢ C.Is xs c →
      ∀ j fs j' fs', C.fit xs c i j fs → C.fit xs c i j' fs' → j = j' ∧ fs = fs') :
    ∀ v, v ∈ˢ unionSet K (C.Is xs) (C.Cr xs) → ∀ e e',
      famDec (K := K) (C.Is xs) C.injX C.nCt (C.fit xs) v e →
      famDec (K := K) (C.Is xs) C.injX C.nCt (C.fit xs) v e' →
      e = e' ∨ ∀ y y', y ∈ˢ famMot K F v → y' ∈ˢ famMot K F v → y = y' := by
  by_cases hℓ : ℓ = 0
  · refine huniq_of_prop fun v hv => ?_
    obtain ⟨c, hc, i, hi, x, hx, rfl⟩ := mem_unionSet.mp hv
    rw [famMot_tagged hc, ← hℓ]; exact hF c hc i hi x hx
  refine huniq_of_dec fun v _ e e' he he' => ?_
  obtain ⟨c, j, fs⟩ := e
  obtain ⟨c', j', fs'⟩ := e'
  obtain ⟨hc, -, i, hi, hf, rfl⟩ := he
  obtain ⟨-, -, i', hi', hf', heq⟩ := he'
  obtain ⟨rfl, rfl, hinjE⟩ := tagged_inj heq
  suffices hj : j = j' ∧ fs = fs' by rw [hj.1, hj.2]
  by_cases hw : (C.D c).w (C.ψ c) = 0
  · exact hlic hℓ c hc hw i hi j fs j' fs' hf hf'
  · exact (h.cl c hc).mkInj _ hw (C.m c) (h.lt_N hc) j fs j' fs' hf.1 hf'.1
      hf.2.1.length_eq hf'.2.1.length_eq hinjE

/-! ## 3. The class induction -/

/-- **The induction over the classes' majors at a call relation** (`TgtClassIndG` on values, at
one prefix spine): `famKit`'s `hind`. -/
@[expose] def ClassInd (C : TgtClsS V) (K : Nat) (call : Nat → Nat → List V → V → Prop)
    (xs : List V) : Prop :=
  ∀ P : V → Prop,
    (∀ v, v ∈ˢ unionSet K (C.Is xs) (C.Cr xs) →
      (∃ e, famDec (K := K) (C.Is xs) C.injX C.nCt (C.fit xs) v e ∧
        ∀ y, y ∈ˢ famPred (K := K) (C.Is xs) (C.Cr xs) call e → P y) → P v) →
    ∀ v, v ∈ˢ unionSet K (C.Is xs) (C.Cr xs) → P v

/-- **Classes of one clause at one frame** (a plain block's member classes): every class is
the datum `D` at `ψ`, at the parameters `ps xs`, at its own component `m c`. -/
@[expose] def single (D : LfpDatumS V) (ψ : Name → Nat) (ps : List V → List V) (m : Nat → Nat)
    (G : Nat → List V → Prop) : TgtClsS V :=
  ⟨fun _ => D, fun _ => ψ, m, fun _ => ps, G⟩

/-- **The class induction at classes of one clause** (lfp induction): where every call of a
decoding whose fields hole-fit at a tuple `Y` below the carrier (the hole tuple of the
induction) lands, tagged at a live class, in `Y`'s component of its class. -/
theorem classInd_single {M : Name → List Nat → V} {D : LfpDatumS V} {ψ : Name → Nat}
    {ps : List V → List V} {m : Nat → Nat} {G : Nat → List V → Prop} {K : Nat}
    (h : (single D ψ ps m G).Ok M K) {call : Nat → Nat → List V → V → Prop} {xs : List V}
    (hland : ∀ Y, InTupleSpace (D.w ψ) D.N (D.idx ψ (ps xs)) Y →
      TupleLe D.N (D.idx ψ (ps xs)) Y (D.carrier ψ (ps xs)) →
      ∀ c, c < K → (single D ψ ps m G).Live xs c → ∀ t, t ∈ˢ D.idx ψ (ps xs) (m c) →
      ∀ j fs, D.HFits ψ (ps xs) Y t (m c) j fs →
      ∀ v, v ∈ˢ famPred (K := K) ((single D ψ ps m G).Is xs) ((single D ψ ps m G).Cr xs)
          call (c, j, fs) →
        ∃ c' t' y, c' < K ∧ (single D ψ ps m G).Live xs c' ∧ t' ∈ˢ D.idx ψ (ps xs) (m c') ∧
          y ∈ˢ app (Y (m c')) t' ∧ v = tagged c' t' y) :
    (single D ψ ps m G).ClassInd K call xs := by
  intro P hstep v hv
  obtain ⟨c0, hc0, i0, hi0, x0, hx0, rfl⟩ := mem_unionSet.mp hv
  have hp : FitsS (D.params ψ) (ps xs) := (live_of_mem_Is hi0).2
  have hcl : LfpClauseS M D := h.cl c0 hc0
  let Pm : Nat → V → V → Prop := fun n t y =>
    ∀ c, c < K → m c = n → (single D ψ ps m G).Live xs c → P (tagged c t y)
  have hind := lfpClauseS_induction hcl hp Pm fun Y hY hle hYP n _ t ht j fs hf => by
    intro c hc hmc hl
    subst hmc
    have hfC : (single D ψ ps m G).fit xs c t j fs :=
      hcl.fitsMono ψ (ps xs) hp Y _ hY (ConLeche.SetTheory.lfpTuple_mem _ _ _ _) hle _
        (h.lt_N hc) t j fs hf
    have hti : t ∈ˢ (single D ψ ps m G).Is xs c := by
      rw [Is_of hl]; exact ht
    obtain ⟨hdec, hmem⟩ := dec_of_fit h hc hti hfC
    refine hstep _ hmem ⟨_, hdec, fun y hy => ?_⟩
    obtain ⟨c', t', y', hc', hl', ht', hy', rfl⟩ := hland Y hY hle c hc hl t ht j fs hf y hy
    exact hYP (m c') (h.lt_N hc') t' ht' y' hy' c' hc' rfl hl'
  exact hind (m c0) (h.lt_N hc0) i0 (idx_of_mem_Is hi0) x0 hx0 c0 hc0 rfl (live_of_mem_Is hi0)

/-! ## 4. The kit at a prefix spine -/

/-- **The graph kit at the classes** (`famKit`), at the prefix spine `xs`: `huniq` from the
clauses, the step's typing `hstep`, the motive's typing `hF` and the class induction `hind`
given. -/
@[expose] noncomputable def kitAt (C : TgtClsS V) {M : Name → List Nat → V} {K : Nat}
    (h : C.Ok M K) (ℓ : Nat) (xs : List V) (call : Nat → Nat → List V → V → Prop)
    (F : Nat → V → V → V) (st : Nat × Nat × List V → V → V)
    (hF : ∀ c, c < K → ∀ i, i ∈ˢ C.Is xs c → ∀ x, x ∈ˢ app (C.Cr xs c) i →
      F c i x ∈ˢ (univ ℓ : V))
    (hstep : ∀ c, c < K → ∀ j, j < C.nCt c → ∀ (i : V) (fs : List V),
      i ∈ˢ C.Is xs c → C.fit xs c i j fs → ∀ g : V,
      (∀ v, v ∈ˢ famPred (K := K) (C.Is xs) (C.Cr xs) call (c, j, fs) →
        app g v ∈ˢ famMot K F v) →
      st (c, j, fs) g ∈ˢ F c i (C.injX c j fs))
    (hlic : ℓ ≠ 0 → ∀ c, c < K → (C.D c).w (C.ψ c) = 0 → ∀ i, i ∈ˢ C.Is xs c →
      ∀ j fs j' fs', C.fit xs c i j fs → C.fit xs c i j' fs' → j = j' ∧ fs = fs')
    (hind : C.ClassInd K call xs) :
    GraphRecKit ℓ (unionSet K (C.Is xs) (C.Cr xs)) (Nat × Nat × List V) :=
  famKit ℓ (C.Is xs) (C.Cr xs) C.injX C.nCt (C.fit xs) call F st hF hstep
    (huniq h hF hlic) hind

end TgtClsS

end ConLeche.Model
