module

public import ConLeche.Model.Env.Lfp
public import ConLeche.SetModel.RecFam

public section

/-!
# The recursor's classes on values (task NOTERM, wave B, L5 Target)

The value-level home of `TargetClasses.lean` (`tgtClsD`/`tgtClsψ`/`tgtClsFr`/`tgtClsM`,
`tgtClsIs`/`tgtClsCr`/`tgtClsInj`/`tgtClsU`/`tgtClsNIdx`/`tgtClsTup`/`tgtClsFit`), of
`ClassGenUniq.genUniq` and of the class induction's interface (`TgtClassIndG`,
`TargetClassRows.lean`), in the shape `famKit` (`SetModel/RecFam.lean`) reads.

Every recursor class `c` is ONE recorded lfp clause (`LfpDatum`, `Model/Env/Lfp.lean`) read at
a level assignment `ψ c`, a parameter list `ps c xs` (a function of the recursor's prefix spine
`xs`) and a component `m c` (`TgtCls`):

* a MEMBER major's class is the block's own datum at the recursor's `ψ`, the prefix's first `nP`
  values (`xs.take nP`) and the member;
* an OUTSIDE major `I.{lvls} ds` is the recorded block holding `I` (`TgtOutCls`,
  `TargetClassS.lean`) at `Level.assign lps (lvls.map (Level.eval ψ))`, the parameters
  `ds.map (eval M ψ (prefixVal xs) ρ₀)` (the major's parameter expressions over the prefix's
  free variables `0 ..< rP`, read at the prefix spine — the old key frame `keyFrame
  (tgtOutDsa …)`, with no reading and no shift) and the member.

The class's index set is the clause's, guarded by the class's guard `G c xs` (the prefix fit)
and by the parameters' fit (`Live`); the carrier, the injections and the decoding fit (the hole
fit at the carrier) are the clause's.  The rows here need only the clauses (`TgtCls.Ok`):

* `mem_Is`, `Is_cases`, `tupOf_mem_Is` — the index set;
* `former_eq`, `split_of_former` — a major of the class's former is a major of the class
  (RecFamS's `hsplit`, from the clause's `leaf`);
* `ctor_eq`, `inj_mem`, `dec_of_fit` — a fitting constructor spine is a decoding (the clause's
  `ctor` and the fixed point);
* `dec_of_mem` — every major decodes (`carrier_case`);
* `huniq` — `famKit`'s uniqueness row (`genUniq`);
* `ClassInd` — `famKit`'s induction row, as an interface (`TgtClassIndG`); `classInd_single` —
  it at classes of ONE clause at ONE frame (a plain block's member classes), from the clause's
  carrier induction (`LfpClause.induction`) and a landing premise for the calls;
* `kitAt` — the kit at a prefix spine, `huniq` filled in.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory (GraphRecKit tagged unionSet mem_unionSet tagged_mem_unionSet tagged_inj
  InTupleSpace TupleLe huniq_of_dec huniq_of_prop)
open ConLeche.SetTheory.Tower (TeleS FitsS towerSet mkTower ptAt projS projList DefTeleS towerSet_elim
  towerSet_zero_elim ptAt_mkTower_mem ptAt_pos ptAt_zero projS_pt projS_mkTower)
open ConLeche.SetTheory (eq_pt_of_mem_univZero univ_zero)
open ConLeche (Name)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The class data -/

/-- **The recursor's classes, on values**: class `c` is the recorded clause `D c` at the level
assignment `ψ c`, at the parameters `ps c xs` (the prefix spine `xs` read), at component `m c`;
its guard at a prefix spine is `G c xs`. -/
structure TgtCls (V : Type w) [SetTheory V] where
  /-- class `c`'s recorded datum -/
  D : Nat → LfpDatum V
  /-- class `c`'s level assignment -/
  ψ : Nat → Name → Nat
  /-- class `c`'s component -/
  m : Nat → Nat
  /-- class `c`'s parameters at the prefix spine -/
  ps : Nat → List V → List V
  /-- class `c`'s guard at the prefix spine -/
  G : Nat → List V → Prop

namespace TgtCls

variable (C : TgtCls V)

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

/-- Class `c`'s constructor `j`'s field count. -/
@[expose] def nF (c j : Nat) : Nat := (C.D c).nF (C.m c) j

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
  cl : ∀ c, c < K → LfpClause M (C.D c)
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

/-- **A major of the class's former is a major of the class** (`RecFam.hsplit`, the old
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
  · intro v hv _ _ _ _
    obtain ⟨c, hc, i, hi, x, hx, rfl⟩ := mem_unionSet.mp hv
    have hF0 : F c i x ∈ˢ (univZero : V) := by
      have := hF c hc i hi x hx
      rwa [hℓ, univ_zero] at this
    exact Or.inr fun y y' hy hy' => by
      rw [famMot_tagged hc] at hy hy'
      exact (eq_pt_of_mem_univZero hF0 hy).trans (eq_pt_of_mem_univZero hF0 hy').symm
  refine fun v _ e e' he he' => Or.inl ?_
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

/-! ## 2. First-order definability of the class data -/

/-- Constant proposition as a `DefRel`. -/
private theorem defRel_const {p : Nat} (P : Prop) : DefRel (V := V) p fun _ => P := by
  by_cases h : P
  · exact (DefRel.true (V := V)).congr fun _ => ⟨fun _ => h, fun _ => trivial⟩
  · exact (DefRel.false (V := V)).congr fun _ => ⟨fun hf => False.elim hf, fun hp => h hp⟩

private theorem list_ofFn_getD_eq {n : Nat} {L : List V} (hL : L.length = n) :
    (List.ofFn fun i : Fin n => L.getD i.val empty) = L := by
  apply List.ext_getElem (by simp [hL])
  intro i _ h2
  simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some]

/-- **First-order definability of `TgtCls`** for prefix length `rP` and `K` classes:
each class's parameter list has fixed length `(C.D c).nP` and is `DefList rP`, and its
guard is `DefRel rP`. -/
structure Def (C : TgtCls V) (rP K : Nat) : Prop where
  ps_len : ∀ c, c < K → ∀ xs, xs.length = rP → (C.ps c xs).length = (C.D c).nP
  ps_def : ∀ c, c < K → DefList rP ((C.D c).nP) fun v => C.ps c (List.ofFn v)
  G_def : ∀ c, c < K → DefRel rP fun v => C.G c (List.ofFn v)

/-- Constructor injections are first-order definable (requires no `Def` hypothesis). -/
theorem hinj_def (C : TgtCls V) (K : Nat) :
    ∀ c, c < K → ∀ j, j < C.nCt c → DefFun (C.nF c j) fun fs => C.injX c j (List.ofFn fs) := by
  intro c _ j _
  exact DefFun.lfpDatum_inj (C.D c) (C.ψ c) (C.m c) j (DefList.ofFn fun i => DefFun.proj i)

/-- At a fixed prefix spine `xs`, `C.fit xs` is first-order definable. -/
theorem hfit_def_at (C : TgtCls V) (K : Nat) (xs : List V) :
    ∀ c, c < K → ∀ j, j < C.nCt c →
      DefRelCtx fun q : V × (Fin (C.nF c j) → V) => C.fit xs c q.1 j (List.ofFn q.2) := by
  intro c _ j _
  unfold DefRelCtx fit LfpDatum.HFits
  dsimp only [DefCtx.arity, DefCtx.decode]
  let hs : List V := (C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs))
  have hHsLen : hs.length = (C.D c).k := by simp [hs, LfpDatum.holes]
  have hHs : DefList (1 + C.nF c j) (C.D c).k fun _ => hs :=
    hHsLen ▸ DefList.const hs
  have hFs : DefList (1 + C.nF c j) (C.nF c j) fun v => List.ofFn (fdrop (k := 1) (p := C.nF c j) v) :=
    DefList.ofFn (V := V) fun idx => DefFun.fdrop_proj (k := 1) (p := C.nF c j) idx
  have h1 : DefRel (1 + C.nF c j) fun _ => j < (C.D c).nctors (C.m c) := defRel_const (V := V) _
  have h2 : DefRel (1 + C.nF c j) fun v =>
      FitsS ((C.D c).fields (C.ψ c) (C.m c) j (C.ps c xs) hs) (List.ofFn (fdrop v)) :=
    ConLeche.SetTheory.Tower.DefRel.fitsS_apply (DefTeleS.lfpDatum_fields_constPs (C.D c) (C.ψ c) (C.m c) j (C.ps c xs) hHs) hFs
  have h3 : DefRel (1 + C.nF c j) fun v =>
      ((C.D c).resIdx (C.ψ c) (C.m c) j (C.ps c xs) hs (List.ofFn (fdrop v))).length =
        (C.D c).nIdx (C.m c) :=
    (defRel_const (V := V) (((C.D c).resIdx (C.ψ c) (C.m c) j [] [] []).length = (C.D c).nIdx (C.m c))).congr
      fun v => by rw [(C.D c).resIdx_len (C.ψ c) (C.m c) j (C.ps c xs) hs (List.ofFn (fdrop v))]
  have h4 : DefRel (1 + C.nF c j) fun v =>
      ∀ l, l < (C.D c).nIdx (C.m c) →
        ((C.D c).resIdx (C.ψ c) (C.m c) j (C.ps c xs) hs (List.ofFn (fdrop v))).getD l empty =
          projS l (ftake v 0) :=
    DefRel.finForall_lt fun l _ => DefRel.eq_apply
      (DefFun.lfpDatum_resIdx_getD_constPs (C.D c) (C.ψ c) (C.m c) j l (C.ps c xs) hHs hFs)
      (ConLeche.SetTheory.Tower.DefFun.projS_apply l (DefFun.ftake_proj 0))
  exact (h1.and (h2.and (h3.and h4))).congr fun _ => Iff.rfl

theorem Def.ps_apply {rP K p : Nat} {C : TgtCls V} (hDef : C.Def rP K)
    {c : Nat} (hc : c < K) {Xs : (Fin p → V) → List V} (hXs : DefList p rP Xs) :
    DefList p ((C.D c).nP) fun env => C.ps c (Xs env) := by
  refine ⟨fun env => hDef.ps_len c hc (Xs env) (hXs.length env), fun i hi => ?_⟩
  have hps := (hDef.ps_def c hc).getD i hi
  exact (hps.comp fun j => hXs.getD j.val j.isLt).congr fun env => by
    rw [list_ofFn_getD_eq (hXs.length env)]

theorem Def.G_apply {rP K p : Nat} {C : TgtCls V} (hDef : C.Def rP K)
    {c : Nat} (hc : c < K) {Xs : (Fin p → V) → List V} (hXs : DefList p rP Xs) :
    DefRel p fun env => C.G c (Xs env) :=
  ((hDef.G_def c hc).comp fun j => hXs.getD j.val j.isLt).congr fun env => by
    rw [list_ofFn_getD_eq (hXs.length env)]

theorem Def.live_apply {rP K p : Nat} {C : TgtCls V} (hDef : C.Def rP K)
    {c : Nat} (hc : c < K) {Xs : (Fin p → V) → List V} (hXs : DefList p rP Xs) :
    DefRel p fun env => C.Live (Xs env) c :=
  DefRel.and (hDef.G_apply hc hXs)
    (ConLeche.SetTheory.Tower.DefRel.fitsS_apply
      (ConLeche.SetTheory.Tower.DefTeleS.lfpDatum_params (C.D c) (C.ψ c))
      (hDef.ps_apply hc hXs))

theorem Def.is_apply {rP K p : Nat} {C : TgtCls V} (hDef : C.Def rP K)
    {c : Nat} (hc : c < K) {Xs : (Fin p → V) → List V} (hXs : DefList p rP Xs) :
    DefFun p fun env => C.Is (Xs env) c := by
  unfold Is
  exact DefFun.ite (hDef.live_apply hc hXs)
    (DefFun.lfpDatum_idx (C.D c) (C.ψ c) (hDef.ps_apply hc hXs) (C.m c))
    DefFun.empty

theorem Def.cr_apply {rP K p : Nat} {C : TgtCls V} {M : Name → List Nat → V}
    (hOk : C.Ok M K) (hDef : C.Def rP K)
    {c : Nat} (hc : c < K) {Xs : (Fin p → V) → List V} (hXs : DefList p rP Xs) :
    DefFun p fun env => C.Cr (Xs env) c := by
  unfold Cr
  exact DefFun.lfpDatum_carrier (C.D c) (C.ψ c) (hDef.ps_apply hc hXs) (hOk.lt_N hc)

theorem Def.fit_apply {rP K p : Nat} {C : TgtCls V} {M : Name → List Nat → V}
    (hOk : C.Ok M K) (hDef : C.Def rP K)
    {c : Nat} (hc : c < K) {j : Nat} (_hj : j < C.nCt c)
    {Xs : (Fin p → V) → List V} (hXs : DefList p rP Xs) :
    DefRelCtx fun q : (Fin p → V) × V × (Fin (C.nF c j) → V) =>
      C.fit (Xs q.1) c q.2.1 j (List.ofFn q.2.2) := by
  unfold DefRelCtx fit LfpDatum.HFits
  dsimp only [DefCtx.arity, DefCtx.decode]
  let qlen := p + (1 + C.nF c j)
  have hXs' : DefList qlen rP fun v => Xs (ftake v) :=
    ⟨fun v => hXs.length (ftake v), fun i hi => (hXs.getD i hi).comp fun idx => DefFun.ftake_proj idx⟩
  have hPs : DefList qlen (C.D c).nP fun v => C.ps c (Xs (ftake v)) := hDef.ps_apply hc hXs'
  have hHs : DefList qlen (C.D c).k fun v =>
      (C.D c).holes (C.ψ c) (C.ps c (Xs (ftake v))) ((C.D c).carrier (C.ψ c) (C.ps c (Xs (ftake v)))) :=
    DefList.lfpDatum_holes (C.D c) (C.ψ c) hPs fun m hm =>
      DefFun.lfpDatum_carrier (C.D c) (C.ψ c) hPs (Nat.lt_of_lt_of_le hm (hOk.cl c hc).kN)
  have hFs : DefList qlen (C.nF c j) fun v =>
      List.ofFn (fdrop (k := 1) (p := C.nF c j) (fdrop (k := p) (p := 1 + C.nF c j) v)) :=
    DefList.ofFn (V := V) fun idx =>
      (DefFun.fdrop_proj (V := V) (k := 1) (p := C.nF c j) idx).comp fun idx' =>
        DefFun.fdrop_proj (k := p) (p := 1 + C.nF c j) idx'
  have h1 : DefRel qlen fun _ => j < (C.D c).nctors (C.m c) := defRel_const (V := V) _
  have h2 : DefRel qlen fun v =>
      FitsS ((C.D c).fields (C.ψ c) (C.m c) j (C.ps c (Xs (ftake v)))
        ((C.D c).holes (C.ψ c) (C.ps c (Xs (ftake v))) ((C.D c).carrier (C.ψ c) (C.ps c (Xs (ftake v))))))
        (List.ofFn (fdrop (fdrop v))) :=
    ConLeche.SetTheory.Tower.DefRel.fitsS_apply (DefTeleS.lfpDatum_fields (C.D c) (C.ψ c) (C.m c) j hPs hHs) hFs
  have h3 : DefRel qlen fun v =>
      ((C.D c).resIdx (C.ψ c) (C.m c) j (C.ps c (Xs (ftake v)))
        ((C.D c).holes (C.ψ c) (C.ps c (Xs (ftake v))) ((C.D c).carrier (C.ψ c) (C.ps c (Xs (ftake v)))))
        (List.ofFn (fdrop (fdrop v)))).length = (C.D c).nIdx (C.m c) :=
    (defRel_const (V := V) (((C.D c).resIdx (C.ψ c) (C.m c) j [] [] []).length = (C.D c).nIdx (C.m c))).congr
      fun v => by rw [(C.D c).resIdx_len (C.ψ c) (C.m c) j (C.ps c (Xs (ftake v)))]
  have h4 : DefRel qlen fun v =>
      ∀ l, l < (C.D c).nIdx (C.m c) →
        ((C.D c).resIdx (C.ψ c) (C.m c) j (C.ps c (Xs (ftake v)))
          ((C.D c).holes (C.ψ c) (C.ps c (Xs (ftake v))) ((C.D c).carrier (C.ψ c) (C.ps c (Xs (ftake v)))))
          (List.ofFn (fdrop (fdrop v)))).getD l empty =
            projS l (ftake (fdrop v) 0) :=
    DefRel.finForall_lt fun l _ => DefRel.eq_apply
      (DefFun.lfpDatum_resIdx_getD (C.D c) (C.ψ c) (C.m c) j l hPs hHs hFs)
      (ConLeche.SetTheory.Tower.DefFun.projS_apply l ((DefFun.ftake_proj 0).comp fun idx => DefFun.fdrop_proj idx))
  exact (h1.and (h2.and (h3.and h4))).congr fun v => by
    dsimp only [ftake]
    rfl

/-! ## 3. The class induction -/

/-- **The induction over the classes' majors at a call relation** (`TgtClassIndG` on values, at
one prefix spine): `famKit`'s `hind` (guarded by `HasSep (unionSet K (C.Is xs) (C.Cr xs)) P`). -/
@[expose] def ClassInd (C : TgtCls V) (K : Nat) (call : Nat → Nat → List V → V → Prop)
    (xs : List V) : Prop :=
  ∀ P : V → Prop, HasSep (unionSet K (C.Is xs) (C.Cr xs)) P →
    (∀ v, v ∈ˢ unionSet K (C.Is xs) (C.Cr xs) →
      (∃ e, famDec (K := K) (C.Is xs) C.injX C.nCt (C.fit xs) v e ∧
        ∀ y, y ∈ˢ unionSet K (C.Is xs) (C.Cr xs) → call e.1 e.2.1 e.2.2 y → P y) → P v) →
    ∀ v, v ∈ˢ unionSet K (C.Is xs) (C.Cr xs) → P v

/-- **Classes of one clause at one frame** (a plain block's member classes): every class is
the datum `D` at `ψ`, at the parameters `ps xs`, at its own component `m c`. -/
@[expose] def single (D : LfpDatum V) (ψ : Name → Nat) (ps : List V → List V) (m : Nat → Nat)
    (G : Nat → List V → Prop) : TgtCls V :=
  ⟨fun _ => D, fun _ => ψ, m, fun _ => ps, G⟩

/-- **The class induction at classes of one clause** (lfp induction): where every call of a
decoding whose fields hole-fit at a tuple `Y` below the carrier (the hole tuple of the
induction) lands, tagged at a live class, in `Y`'s component of its class. -/
theorem classInd_single {M : Name → List Nat → V} {D : LfpDatum V} {ψ : Name → Nat}
    {ps : List V → List V} {m : Nat → Nat} {G : Nat → List V → Prop} {K : Nat}
    (h : (single D ψ ps m G).Ok M K) {call : Nat → Nat → List V → V → Prop} {xs : List V}
    (hland : ∀ Y, InTupleSpace (D.w ψ) D.N (D.idx ψ (ps xs)) Y →
      TupleLe D.N (D.idx ψ (ps xs)) Y (D.carrier ψ (ps xs)) →
      ∀ c, c < K → (single D ψ ps m G).Live xs c → ∀ t, t ∈ˢ D.idx ψ (ps xs) (m c) →
      ∀ j fs, D.HFits ψ (ps xs) Y t (m c) j fs →
      ∀ v, v ∈ˢ unionSet K ((single D ψ ps m G).Is xs) ((single D ψ ps m G).Cr xs) →
        call c j fs v →
        ∃ c' t' y, c' < K ∧ (single D ψ ps m G).Live xs c' ∧ t' ∈ˢ D.idx ψ (ps xs) (m c') ∧
          y ∈ˢ app (Y (m c')) t' ∧ v = tagged c' t' y) :
    (single D ψ ps m G).ClassInd K call xs := by
  intro P hSep hstep v hv
  obtain ⟨c0, hc0, i0, hi0, x0, hx0, rfl⟩ := mem_unionSet.mp hv
  have hp : FitsS (D.params ψ) (ps xs) := (live_of_mem_Is hi0).2
  have hcl : LfpClause M D := h.cl c0 hc0
  let S : V := sep (unionSet K ((single D ψ ps m G).Is xs) ((single D ψ ps m G).Cr xs)) P hSep
  let Pm : Nat → V → V → Prop := fun n t y =>
    ∀ c, c < K → m c = n → (single D ψ ps m G).Live xs c → tagged c t y ∈ˢ S
  have hPm_def : ∀ n, n < D.N → DefRel 2 fun v => Pm n (v 0) (v 1) := fun n _ => by
    refine DefRel.finForall_lt fun c _ => ?_
    by_cases hmc : m c = n ∧ (single D ψ ps m G).Live xs c
    · have htagged : DefRel 2 fun v => tagged c (v 0) (v 1) ∈ˢ S := by fo_def
      exact htagged.congr fun v =>
        ⟨fun h _ _ => h, fun h => h hmc.1 hmc.2⟩
    · exact (DefRel.true (V := V)).congr fun v =>
        ⟨fun _ h1 h2 => absurd ⟨h1, h2⟩ hmc, fun _ => trivial⟩
  have hind := hcl.induction hp Pm hPm_def fun Y hY hle hYP n _ t ht j fs hf => by
    intro c hc hmc hl
    subst hmc
    have hfC : (single D ψ ps m G).fit xs c t j fs :=
      hcl.fitsMono ψ (ps xs) hp Y _ hY (ConLeche.SetTheory.lfpTuple_mem _ _ _ _) hle _
        (h.lt_N hc) t j fs hf
    have hti : t ∈ˢ (single D ψ ps m G).Is xs c := by
      rw [Is_of hl]; exact ht
    obtain ⟨hdec, hmem⟩ := dec_of_fit h hc hti hfC
    refine mem_sep.mpr ⟨hmem, hstep _ hmem ⟨_, hdec, fun y hyU hcy => ?_⟩⟩
    obtain ⟨c', t', y', hc', hl', ht', hy', rfl⟩ := hland Y hY hle c hc hl t ht j fs hf y hyU hcy
    exact (mem_sep.mp (hYP (m c') (h.lt_N hc') t' ht' y' hy' c' hc' rfl hl')).2
  exact (mem_sep.mp (hind (m c0) (h.lt_N hc0) i0 (idx_of_mem_Is hi0) x0 hx0
    c0 hc0 rfl (live_of_mem_Is hi0))).2

/-! ## 4. The kit and raw recursor at a prefix spine -/

/-- **The graph kit at the classes** (`famKit`), at the prefix spine `xs`: `huniq` from the
clauses, the step's typing `hstep`, the motive's typing `hF` and the class induction `hind`
given. -/
@[expose] noncomputable def kitAt (C : TgtCls V) {M : Name → List Nat → V} {K : Nat}
    (h : C.Ok M K) (ℓ : Nat) (xs : List V) (call : Nat → Nat → List V → V → Prop)
    (F : Nat → V → V → V) (st : Nat × Nat × List V → V → V)
    (hcall_def : ∀ c, c < K → ∀ j, j < C.nCt c →
      DefRelCtx fun q : (Fin (C.nF c j) → V) × V => call c j (List.ofFn q.1) q.2)
    (hF_def : ∀ c, c < K → DefFunCtx fun q : V × V => F c q.1 q.2)
    (hst_def : ∀ c, c < K → ∀ j, j < C.nCt c →
      DefFunCtx fun q : (Fin (C.nF c j) → V) × V => st (c, j, List.ofFn q.1) q.2)
    (hF : ∀ c, c < K → ∀ i, i ∈ˢ C.Is xs c → ∀ x, x ∈ˢ app (C.Cr xs c) i →
      F c i x ∈ˢ (univ ℓ : V))
    (hstep : ∀ c, c < K → ∀ j, j < C.nCt c → ∀ (i : V) (fs : List V),
      i ∈ˢ C.Is xs c → C.fit xs c i j fs → ∀ g : V,
      (∀ v, v ∈ˢ unionSet K (C.Is xs) (C.Cr xs) → call c j fs v →
        app g v ∈ˢ famMot K F v) →
      st (c, j, fs) g ∈ˢ F c i (C.injX c j fs))
    (hlic : ℓ ≠ 0 → ∀ c, c < K → (C.D c).w (C.ψ c) = 0 → ∀ i, i ∈ˢ C.Is xs c →
      ∀ j fs j' fs', C.fit xs c i j fs → C.fit xs c i j' fs' → j = j' ∧ fs = fs')
    (hind : C.ClassInd K call xs) :
    GraphRecKit ℓ (unionSet K (C.Is xs) (C.Cr xs)) :=
  famKit ℓ (C.Is xs) (C.Cr xs) C.injX C.nCt C.nF (C.fit xs) call F st
    (C.hinj_def K) (C.hfit_def_at K xs) hcall_def hF_def hst_def
    (fun _ _ _ _ _ _ _ hf => hf.2.1.length_eq)
    hF hstep (huniq h hF hlic)
    (fun P hSep hst u hu => hind P hSep hst u hu)

/-- **Proof-free first-order evaluation of the class kit's recursor** at prefix spine `xs`. -/
@[expose] noncomputable def rawAt (C : TgtCls V) (K ℓ : Nat) (xs : List V)
    (call : Nat → Nat → List V → V → Prop)
    (F : Nat → V → V → V) (st : Nat × Nat × List V → V → V)
    (hcall_def : ∀ c, c < K → ∀ j, j < C.nCt c →
      DefRelCtx fun q : (Fin (C.nF c j) → V) × V => call c j (List.ofFn q.1) q.2)
    (hF_def : ∀ c, c < K → DefFunCtx fun q : V × V => F c q.1 q.2)
    (hst_def : ∀ c, c < K → ∀ j, j < C.nCt c →
      DefFunCtx fun q : (Fin (C.nF c j) → V) × V => st (c, j, List.ofFn q.1) q.2)
    (u : V) : V :=
  famRecAtRaw (K := K) ℓ (C.Is xs) (C.Cr xs) C.injX C.nCt C.nF (C.fit xs) call F st
    (C.hinj_def K) (C.hfit_def_at K xs) hcall_def hF_def hst_def u

theorem rawAt_eq_kitAt (C : TgtCls V) {M : Name → List Nat → V} {K : Nat}
    (h : C.Ok M K) (ℓ : Nat) (xs : List V) (call : Nat → Nat → List V → V → Prop)
    (F : Nat → V → V → V) (st : Nat × Nat × List V → V → V)
    (hcall_def : ∀ c, c < K → ∀ j, j < C.nCt c →
      DefRelCtx fun q : (Fin (C.nF c j) → V) × V => call c j (List.ofFn q.1) q.2)
    (hF_def : ∀ c, c < K → DefFunCtx fun q : V × V => F c q.1 q.2)
    (hst_def : ∀ c, c < K → ∀ j, j < C.nCt c →
      DefFunCtx fun q : (Fin (C.nF c j) → V) × V => st (c, j, List.ofFn q.1) q.2)
    (hF : ∀ c, c < K → ∀ i, i ∈ˢ C.Is xs c → ∀ x, x ∈ˢ app (C.Cr xs c) i →
      F c i x ∈ˢ (univ ℓ : V))
    (hstep : ∀ c, c < K → ∀ j, j < C.nCt c → ∀ (i : V) (fs : List V),
      i ∈ˢ C.Is xs c → C.fit xs c i j fs → ∀ g : V,
      (∀ v, v ∈ˢ unionSet K (C.Is xs) (C.Cr xs) → call c j fs v →
        app g v ∈ˢ famMot K F v) →
      st (c, j, fs) g ∈ˢ F c i (C.injX c j fs))
    (hlic : ℓ ≠ 0 → ∀ c, c < K → (C.D c).w (C.ψ c) = 0 → ∀ i, i ∈ˢ C.Is xs c →
      ∀ j fs j' fs', C.fit xs c i j fs → C.fit xs c i j' fs' → j = j' ∧ fs = fs')
    (hind : C.ClassInd K call xs) (u : V) :
    C.rawAt K ℓ xs call F st hcall_def hF_def hst_def u =
      (C.kitAt h ℓ xs call F st hcall_def hF_def hst_def hF hstep hlic hind).recAt u :=
  rfl

theorem _root_.ConLeche.SetTheory.DefFun.tgtCls_rawAt_apply {p rP K ℓ : Nat}
    {C : TgtCls V} {M : Name → List Nat → V} (hOk : C.Ok M K) (hDef : C.Def rP K)
    {Xs : (Fin p → V) → List V} (hXs : DefList p rP Xs)
    {call : (Fin p → V) → Nat → Nat → List V → V → Prop}
    {F : (Fin p → V) → Nat → V → V → V}
    {st : (Fin p → V) → Nat × Nat × List V → V → V}
    {hcall_def : ∀ env, ∀ c, c < K → ∀ j, j < C.nCt c →
      DefRelCtx fun q : (Fin (C.nF c j) → V) × V => call env c j (List.ofFn q.1) q.2}
    {hF_def : ∀ env, ∀ c, c < K → DefFunCtx fun q : V × V => F env c q.1 q.2}
    {hst_def : ∀ env, ∀ c, c < K → ∀ j, j < C.nCt c →
      DefFunCtx fun q : (Fin (C.nF c j) → V) × V => st env (c, j, List.ofFn q.1) q.2}
    (hcallP : ∀ c, c < K → ∀ j, j < C.nCt c →
      DefRelCtx fun q : (Fin p → V) × (Fin (C.nF c j) → V) × V =>
        call q.1 c j (List.ofFn q.2.1) q.2.2)
    (hFP : ∀ c, c < K → DefFunCtx fun q : (Fin p → V) × V × V => F q.1 c q.2.1 q.2.2)
    (hstP : ∀ c, c < K → ∀ j, j < C.nCt c →
      DefFunCtx fun q : (Fin p → V) × (Fin (C.nF c j) → V) × V =>
        st q.1 (c, j, List.ofFn q.2.1) q.2.2)
    {U : (Fin p → V) → V} (hU : DefFun p U) :
    DefFun p fun env =>
      C.rawAt K ℓ (Xs env) (call env) (F env) (st env)
        (hcall_def env) (hF_def env) (hst_def env) (U env) :=
  DefFun.famRecAtRaw_apply
    (hIs := fun _ hc => hDef.is_apply hc hXs)
    (hCr := fun _ hc => hDef.cr_apply hOk hc hXs)
    (hfitP := fun _ hc _ hj => hDef.fit_apply hOk hc hj hXs)
    hcallP hFP hstP hU

theorem _root_.ConLeche.SetTheory.DefFun.tgtCls_tupOf_apply {k n : Nat}
    (C : TgtCls V) (c : Nat) {L : (Fin k → V) → List V} (hL : DefList k n L) :
    DefFun k fun env => C.tupOf c (L env) := by
  unfold TgtCls.tupOf
  exact ConLeche.SetTheory.Tower.DefFun.ptAt_apply (C.u c)
    (ConLeche.SetTheory.Tower.DefFun.mkTower_apply hL)

attribute [fo_def] ConLeche.SetTheory.DefFun.tgtCls_tupOf_apply

end TgtCls

end ConLeche.Model
