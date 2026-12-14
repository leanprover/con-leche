module

public import ConLeche.SetTheory.Derive.Sigma

@[expose] public section

/-!
# The uniform tuple model: unit-terminated pair towers (agent/tuple-model)

The semantic carrier construction for directly-installed structures
(DESIGN.md, "AMENDMENT — the uniform tuple model"): every qualifying
structure's carrier is the **right-nested pair tower with unit
terminator**

    towerSet w ⟨F₀, …, F_{n−1}⟩ = F₀ ⋉ (F₁ ⋉ (… ⋉ (F_{n−1} ⋉ unitSetAt w)))

(each `⋉` a `sigmaSet w`, dependency right-nested along the field
telescope), the constructor is the uniform tupler `mkTower`, and the
semantic projection family is ONE definition depending only on the
index:

    projS i = sfst ∘ ssnd^i        (structure-independent)

The unit terminator is what buys index-only uniformity: with a bare
tail the last field would be read by `ssnd^{n−1}` (no `sfst`), making
the family depend on the arity — i.e. on the structure.  It also
gives the 0/1-field degeneracies for free (`n = 0`: the carrier is
the unit `unitSetAt w`, in the graph regime members exactly `∅ =
mkTower []`; `n = 1`: members are `spair a ∅` and `projS 0 = sfst` is
lawful).  The terminator is `{∅}`/`∅` rather than `{pt}`/`pt` (task
#342 C) so that a carrier never contains the proof point; `∅` is no
pair, so the destructors read it as they read `pt`.

**ProjCoherence by uniform tupling**: the constructor is one
instantiation-independent function with global left inverses
(`kpair_inj` iterated), so the parked study's boundary predicate is
discharged by representation — tier form `mkTower_inj`, proved through
the iota law alone.

**Projections need no zero-ness datum — `pt` is separate from pairs** (user refinement,
2026-09-04): the interface keeps the proof point apart from every
Kuratowski pair (`pt_ne_kpair`, the `Derive/Pt.lean` selection
principle, surfaced as `sfst_pt`/`ssnd_pt`; the task-#109 pt-freshness
battery is the systematic form), so the destructors fix `pt` and
`projS i pt = pt` holds outright.  A `Prop` structure's element
denotes `pt` and its proof fields denote `pt`, so projection-of-`pt`
is the *correct* answer by proof irrelevance — iota and membership
hold with one uniform `projS`, no per-structure variant.  The squash
membership law carries the proof-field premise `PropS` (every field
set a truth value — the levelwise `structSort = 0 → field sort = 0`
bound); that is not a datum on the projection but the per-use
legality the checker's own `infer_proj` Prop restriction discharges.
The two regimes are disjoint by the same separation: graph-regime
members of a nonempty tower are pairs, never `pt` (`pt_ne_kpair`),
squash members are exactly `pt`.

Everything here is over the bare `SetTheory` interface; no syntax, no
environment.  Kernel wiring is out of scope (post-B4; see the DESIGN
handoff record).
-/

namespace ConLeche.SetTheory.Tower

universe u

/-- A dependent field-set telescope over `V`, indexed by its length:
field `i`'s set may depend on the values of fields `0..i−1`. -/
inductive TeleS (V : Type u) : Nat → Type u where
  | nil : TeleS V 0
  | cons {n : Nat} (A : V) (B : V → TeleS V n) : TeleS V (n + 1)

variable {V : Type u} [SetTheory V]

/-- `FitsS T as`: the value list `as` fits the telescope `T` — right
length, each value in its field's set at the earlier values. -/
def FitsS : {n : Nat} → TeleS V n → List V → Prop
  | _, .nil, [] => True
  | _, .nil, _ :: _ => False
  | _, .cons _ _, [] => False
  | _, .cons A B, a :: as => a ∈ˢ A ∧ FitsS (B a) as

/-! ## The tower with a terminal set (task NOTERM, L1) -/

/-- **The tuple tower with a terminal set `Q`**: the right-nested `sigmaSet w` over the
telescope, ending in `Q` at the values.  `towerSet w T` is the terminal unit
by definition; a payload with a trailing proposition (an index equation) is the
terminal truth value. -/
noncomputable def towerSetQ (w : Nat) {n : Nat} : TeleS V n → (List V → V) → V
  | .nil => fun Q => Q []
  | .cons A B => fun Q => sigmaSet w A fun a => towerSetQ w (B a) fun as => Q (a :: as)

/-- The tupler with a terminal value. -/
noncomputable def mkTowerQ (as : List V) (q : V) : V := as.foldr spair q

@[simp] theorem towerSetQ_nil (w : Nat) (Q : List V → V) : towerSetQ w (.nil : TeleS V 0) Q = Q [] :=
  rfl
theorem towerSetQ_cons (w : Nat) {n : Nat} (A : V) (B : V → TeleS V n) (Q : List V → V) :
    towerSetQ w (.cons A B) Q = sigmaSet w A fun a => towerSetQ w (B a) fun as => Q (a :: as) :=
  rfl

@[simp] theorem mkTowerQ_nil (q : V) : mkTowerQ [] q = q := rfl
theorem mkTowerQ_cons (a : V) (as : List V) (q : V) :
    mkTowerQ (a :: as) q = spair a (mkTowerQ as q) := rfl

/-- The carrier: the right-nested `sigmaSet w` tower over the
telescope, terminated by the unit at level `w` (`unitSetAt w`: `{pt}`
at `0`, `{∅}` above — task #342 C). -/
noncomputable def towerSet (w : Nat) {n : Nat} (T : TeleS V n) : V :=
  towerSetQ w T fun _ => unitSetAt w

/-- The uniform tupler: the right-nested Kuratowski pair tower with
`∅` (the sole member of the positive-level unit `unitSetAt (w+1)`) as
terminator.  The tupler is read only in the graph regime (`w ≠ 0`); a
squash-regime member is `pt` outright. -/
noncomputable def mkTower (as : List V) : V := mkTowerQ as empty

/-- **The uniform semantic projection family**: `projS i = sfst ∘
ssnd^i`.  One definition for every structure and every index. -/
noncomputable def projS : Nat → V → V
  | 0, x => sfst x
  | i + 1, x => projS i (ssnd x)

/-- The first-`n` projection tuple of a value. -/
noncomputable def projList : Nat → V → List V
  | 0, _ => []
  | n + 1, x => sfst x :: projList n (ssnd x)

/-- The `i`-th field set of a telescope at a prefix valuation
(`empty` out of range — never consumed in range). -/
noncomputable def teleNth : {n : Nat} → TeleS V n → Nat → List V → V
  | _, .nil, _, _ => empty
  | _, .cons A _, 0, _ => A
  | _, .cons _ B, i + 1, a :: as => teleNth (B a) i as
  | _, .cons _ _, _ + 1, [] => empty

/-- `BoundS w T`: every field set lives in `univ w`, hereditarily —
the formation premise (per-field sorts `≤ w` via cumulativity). -/
def BoundS (w : Nat) : {n : Nat} → TeleS V n → Prop
  | _, .nil => True
  | _, .cons A B => A ∈ˢ (univ w : V) ∧ ∀ a, a ∈ˢ A → BoundS w (B a)

/-! ## Auxiliary lemmas -/

theorem FitsS.length_eq : ∀ {n} {T : TeleS V n} {as : List V},
    FitsS T as → as.length = n
  | _, .nil, [], _ => rfl
  | _, .cons _ _, _ :: _, h =>
    congrArg Nat.succ (FitsS.length_eq h.2)

theorem projList_mkTower : ∀ (n : Nat) (as : List V), as.length = n →
    projList n (mkTower as) = as
  | 0, [], _ => rfl
  | n + 1, a :: as, h => by
    show sfst (spair a (mkTower as)) :: projList n (ssnd (spair a (mkTower as)))
      = a :: as
    rw [sfst_spair, ssnd_spair, projList_mkTower n as (Nat.succ.inj h)]

theorem projList_pt : ∀ n : Nat, projList n (pt : V) = List.replicate n pt
  | 0 => rfl
  | n + 1 => by
    show sfst (pt : V) :: projList n (ssnd (pt : V)) = pt :: List.replicate n pt
    rw [sfst_pt, ssnd_pt, projList_pt n]

/-- `projS` fixes `pt`: the interface's pt-vs-pair separation
(`sfst_pt`/`ssnd_pt`, from `pt_ne_kpair`) makes projection-of-`pt`
return `pt` — the correct proof-field answer, with no separate
`Prop`-structure variant. -/
theorem projS_pt : ∀ i : Nat, projS i (pt : V) = pt
  | 0 => sfst_pt
  | i + 1 => by rw [projS, ssnd_pt, projS_pt i]

/-- `FitsS` reads off `teleNth` membership: each fitting value is in
its field's set at the earlier values. -/
theorem fitsS_mem_teleNth : ∀ {n} {T : TeleS V n} {as : List V},
    (hf : FitsS T as) → ∀ (i : Nat) (h : i < n),
    as[i]'(FitsS.length_eq hf ▸ h) ∈ˢ teleNth T i (as.take i)
  | _, .cons _ _, _ :: _, hf, 0, _ => hf.1
  | _, .cons _ B, a :: as, hf, i + 1, h =>
    fitsS_mem_teleNth (T := B a) (as := as) hf.2 i (Nat.lt_of_succ_lt_succ h)

/-! ### The "point at level `0`" wrapper -/

/-- **The value at a level**: the point at `0`, `x` above (what `tupW`, `injW` and `unitAt`
each spell). -/
noncomputable def ptAt (w : Nat) (x : V) : V := if w = 0 then pt else x

theorem ptAt_zero (x : V) : ptAt 0 x = (pt : V) := rfl
theorem ptAt_pos {w : Nat} (hw : w ≠ 0) (x : V) : ptAt w x = x := ite_eq_right hw

/-- `ptAt` of a member of a set that holds the point at `0`. -/
theorem ptAt_mem {w : Nat} {S x : V} (h0 : w = 0 → (pt : V) ∈ˢ S) (hx : w ≠ 0 → x ∈ˢ S) :
    ptAt w x ∈ˢ S := by
  by_cases hw : w = 0
  · rw [hw, ptAt_zero]; exact h0 hw
  · rw [ptAt_pos hw]; exact hx hw

theorem mem_towerSetQ {w n : Nat} {T : TeleS V n} {Q : List V → V} {x : V}
    (hQ : w = 0 → ∀ as, FitsS T as → Q as ∈ˢ (univZero : V)) :
    x ∈ˢ towerSetQ w T Q ↔ ∃ as q, FitsS T as ∧ q ∈ˢ Q as ∧ x = ptAt w (mkTowerQ as q) := by
  induction T generalizing Q x with
  | nil =>
    have he (q : V) (hq : q ∈ˢ Q []) : q = ptAt w q := by
      by_cases hw : w = 0
      · subst w
        exact eq_pt_of_mem_univZero (hQ rfl [] trivial) hq
      · exact (ptAt_pos hw q).symm
    refine ⟨fun hx => ⟨[], x, trivial, hx, he x hx⟩, ?_⟩
    rintro ⟨as, q, hf, hq, rfl⟩
    cases as with
    | nil => rwa [mkTowerQ_nil, ← he q hq]
    | cons => exact hf.elim
  | cons A B ih =>
    have step (a : V) (ha : a ∈ˢ A) (y : V) :=
      ih a (x := y) (Q := fun as => Q (a :: as)) fun hw as hf => hQ hw (a :: as) ⟨ha, hf⟩
    rw [towerSetQ_cons]
    constructor
    · intro hx
      have ⟨a, y, ha, hy, hz, hp⟩ := mem_sigma_elim hx
      obtain ⟨as, q, hf, hq, rfl⟩ := (step a ha y).mp hy
      refine ⟨a :: as, q, ⟨ha, hf⟩, hq, ?_⟩
      by_cases hw : w = 0
      · subst w; exact hz rfl
      · simpa [ptAt_pos hw, mkTowerQ_cons] using hp hw
    · rintro ⟨as, q, hf, hq, rfl⟩
      cases as with
      | nil => exact hf.elim
      | cons a as =>
        have hy := (step a hf.1 _).mpr ⟨as, q, hf.2, hq, rfl⟩
        by_cases hw : w = 0
        · subst w; exact pt_mem_sigma hf.1 hy
        · rw [ptAt_pos hw] at hy ⊢
          exact spair_mem hw hf.1 hy

/-- **Membership in the tower with a terminal set**: the point at level `0` exactly when some
fit and terminal value exist (the terminal values truth values there), above `0` a tupled fit
and terminal value. -/
theorem mem_towerSetQ_iff {w n : Nat} {T : TeleS V n} {Q : List V → V} {x : V}
    (hQ : w = 0 → ∀ as, FitsS T as → Q as ∈ˢ (univZero : V)) :
    x ∈ˢ towerSetQ w T Q ↔
      (w = 0 ∧ x = pt ∧ ∃ as q, FitsS T as ∧ q ∈ˢ Q as) ∨
      (w ≠ 0 ∧ ∃ as q, FitsS T as ∧ q ∈ˢ Q as ∧ x = mkTowerQ as q) := by
  rw [mem_towerSetQ hQ]
  by_cases hw : w = 0
  · simp [hw, ptAt, and_comm, and_assoc, and_left_comm]
  · simp [hw, ptAt]

/-- Above `0`, the tower with a terminal set is its tupled fits. -/
theorem mem_towerSetQ_pos {w : Nat} (hw : w ≠ 0) {n : Nat} {T : TeleS V n} {Q : List V → V}
    {x : V} : x ∈ˢ towerSetQ w T Q ↔ ∃ as q, FitsS T as ∧ q ∈ˢ Q as ∧ x = mkTowerQ as q := by
  rw [mem_towerSetQ_iff fun h => absurd h hw]
  exact ⟨fun h => h.resolve_left (fun h' => hw h'.1) |>.2, fun h => Or.inr ⟨hw, h⟩⟩

/-- **Intro**, above `0`. -/
theorem mkTowerQ_mem {w : Nat} (hw : w ≠ 0) {n : Nat} {T : TeleS V n} {Q : List V → V}
    {as : List V} {q : V} (has : FitsS T as) (hq : q ∈ˢ Q as) :
    mkTowerQ as q ∈ˢ towerSetQ w T Q :=
  (mem_towerSetQ_pos hw).mpr ⟨as, q, has, hq, rfl⟩

theorem mem_towerSet {w n : Nat} {T : TeleS V n} {x : V} :
    x ∈ˢ towerSet w T ↔ ∃ as, FitsS T as ∧ x = ptAt w (mkTower as) := by
  unfold towerSet
  rw [mem_towerSetQ (fun hw _ _ => by subst w; rw [← univ_zero]; exact unitSetAt_mem_univ 0)]
  by_cases hw : w = 0
  · simp [mem_unitSetAt_iff, hw, ptAt]
  · simp [mem_unitSetAt_iff, unitAt_pos hw, mkTower]

/-- **The tupled fit at a level is a member of the tower.** -/
theorem ptAt_mkTower_mem {w n : Nat} {T : TeleS V n} {as : List V} (has : FitsS T as) :
    ptAt w (mkTower as) ∈ˢ towerSet w T :=
  mem_towerSet.mpr ⟨as, has, rfl⟩

/-! ## The law families (frozen in the DESIGN amendment) -/

/-- **Intro** (graph regime): a fitting tuple's tower is in the
carrier. -/
theorem mkTower_mem {w n : Nat} (hw : w ≠ 0) {T : TeleS V n} {as : List V}
    (hf : FitsS T as) : mkTower as ∈ˢ towerSet w T :=
  mem_towerSet.mpr ⟨as, hf, (ptAt_pos hw _).symm⟩

/-- **Intro** (squash regime): the carrier at `w = 0` is the truth
value of fittability. -/
theorem pt_mem_tower {n : Nat} {T : TeleS V n} {as : List V}
    (hf : FitsS T as) : (pt : V) ∈ˢ towerSet 0 T :=
  ptAt_mkTower_mem (w := 0) hf

/-- **Iota — UNCONDITIONAL**: no membership premise, no level.  The
checker's `.proj`/`mk` reduction is denotation-sound with no typing of
the fields at all. -/
theorem projS_mkTower : ∀ (i : Nat) (as : List V) (h : i < as.length),
    projS i (mkTower as) = as[i]
  | 0, a :: as, _ => by
    show sfst (spair a (mkTower as)) = a
    exact sfst_spair a (mkTower as)
  | i + 1, a :: as, h => by
    show projS i (ssnd (spair a (mkTower as))) = as[i]'(Nat.lt_of_succ_lt_succ h)
    rw [ssnd_spair]
    exact projS_mkTower i as (Nat.lt_of_succ_lt_succ h)

/-- A field projection of a point-terminated tower, `getD`-form. -/
theorem projS_mkTower_getD {fs : List V} {i : Nat} (hi : i < fs.length) :
    projS i (mkTower (fs ++ [pt])) = fs.getD i pt := by
  rw [projS_mkTower i (fs ++ [pt]) (by simp; omega), List.getElem_append_left hi,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **Eta + elim** (graph regime): every carrier member IS the tower
of its own projections, and those projections fit the telescope. -/
theorem towerSet_elim {w : Nat} (hw : w ≠ 0) {n : Nat} (T : TeleS V n) {x : V}
    (hx : x ∈ˢ towerSet w T) : FitsS T (projList n x) ∧ x = mkTower (projList n x) := by
  obtain ⟨as, hf, rfl⟩ := mem_towerSet.mp hx
  rw [ptAt_pos hw, projList_mkTower n as hf.length_eq]
  exact ⟨hf, rfl⟩

/-- **Elim** (squash regime): a `w = 0` carrier member is `pt`, and
some tuple fits. -/
theorem towerSet_zero_elim {n : Nat} (T : TeleS V n) {x : V} (hx : x ∈ˢ towerSet 0 T) :
    x = pt ∧ ∃ as, FitsS T as := by
  have ⟨as, hf, he⟩ := mem_towerSet.mp hx
  exact ⟨he, as, hf⟩

/-- **Coherence by uniform tupling**: `ProjCoh` holds by
representation — equal towers of equal arity have equal components.
Proved through the iota law alone (`kpair_inj` iterated). -/
theorem mkTower_inj {as bs : List V} (hlen : as.length = bs.length)
    (h : mkTower as = mkTower bs) : as = bs := by
  apply List.ext_getElem hlen
  intro i h1 h2
  rw [← projS_mkTower i as h1, ← projS_mkTower i bs h2, h]

/-! ### Typing, congruence, level -/

/-- **Formation**: domains and terminal sets in `univ w`. -/
theorem towerSetQ_mem_univ {w n : Nat} (T : TeleS V n) {Q : List V → V}
    (hb : BoundS w T) (hQ : ∀ as, FitsS T as → Q as ∈ˢ (univ w : V)) :
    towerSetQ w T Q ∈ˢ (univ w : V) := by
  induction T generalizing Q with
  | nil => exact hQ [] trivial
  | cons A B ih =>
    rw [towerSetQ_cons]
    have h := sigma_mem_univ (u := w) (v := w) hb.1
      (fun a ha => ih a (hb.2 a ha) (Q := fun as => Q (a :: as)) fun as hf => hQ (a :: as) ⟨ha, hf⟩)
    rwa [show Nat.max w w = w from Nat.max_self w] at h

/-- **Formation**: the carrier lives at the structure's own level,
given the per-field bound (cumulativity is applied by the consumer
when a field's sort is `< w`). -/
theorem towerSet_mem_univ {w n : Nat} (T : TeleS V n) (hb : BoundS w T) :
    towerSet w T ∈ˢ (univ w : V) :=
  towerSetQ_mem_univ T hb fun _ _ => unitSetAt_mem_univ w

/-- **Formation, squash regime — UNCONDITIONAL**: at `w = 0` the
carrier is a truth value with no field bounds at all (`sigmaSet 0`
truncates whatever its arguments are), so definitely-`Prop`
structures with arbitrary-sorted data fields (`Exists`) still get a
lawful carrier; only their *projections* wait on `PropS`. -/
theorem towerSet_zero_mem_univZero : ∀ {n} (T : TeleS V n),
    towerSet 0 T ∈ˢ (univZero : V)
  | _, .nil => univ_zero (V := V) ▸ unitSetAt_mem_univ 0
  | _, .cons _ B => by
    show sigmaSet 0 _ (fun a => towerSet 0 (B a)) ∈ˢ (univZero : V)
    rw [sigmaSet_zero]
    exact truthVal_mem_univZero _

/-- **The 0-field degeneracy**: the empty tower is the unit at its
level — hence unit-likeness and, at `w = 0`, the correct truth value
`⟦True⟧`. -/
theorem towerSet_nil {w : Nat} : towerSet w (.nil : TeleS V 0) = unitSetAt w := by
  rfl

/-! ## Telescope algebra: appending, splitting fits -/

/-- **A telescope followed by a dependent one**: the parameters `T`, then the fields
`F as` at the parameters' values `as`.  The length index is `m + n` (fields first), so the
`cons` clause reduces definitionally. -/
def TeleS.append {m : Nat} : {n : Nat} → TeleS V n → (List V → TeleS V m) → TeleS V (m + n)
  | _, .nil, F => F []
  | _, .cons A T, F => .cons A fun a => TeleS.append (T a) fun as => F (a :: as)

omit [SetTheory V] in
@[simp] theorem TeleS.append_nil {m : Nat} (F : List V → TeleS V m) :
    TeleS.append TeleS.nil F = F [] := rfl
omit [SetTheory V] in
theorem TeleS.append_cons {m n : Nat} (A : V) (T : V → TeleS V n) (F : List V → TeleS V m) :
    TeleS.append (.cons A T) F = .cons A fun a => TeleS.append (T a) fun as => F (a :: as) := rfl

/-- **A fit of an append is a fit of each part.** -/
theorem FitsS_append {m : Nat} : ∀ {n : Nat} (T : TeleS V n) (F : List V → TeleS V m)
    {as bs : List V}, as.length = n →
    (FitsS (T.append F) (as ++ bs) ↔ FitsS T as ∧ FitsS (F as) bs)
  | _, .nil, F, [], bs, _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | _, .cons A T, F, a :: as, bs, h => by
    show (a ∈ˢ A ∧ FitsS (TeleS.append (T a) fun as => F (a :: as)) (as ++ bs)) ↔
      (a ∈ˢ A ∧ FitsS (T a) as) ∧ FitsS (F (a :: as)) bs
    rw [FitsS_append (T a) (fun as => F (a :: as)) (by simpa using h)]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- The value at position `i` of a fit lies in the `i`-th domain at the earlier values
(`getD` form of `fitsS_mem_teleNth`). -/
theorem FitsS.getD_mem {n : Nat} {T : TeleS V n} {as : List V} (h : FitsS T as) {i : Nat}
    (hi : i < n) (d : V) : as.getD i d ∈ˢ teleNth T i (as.take i) := by
  have hl := h.length_eq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ hi), Option.getD_some]
  exact fitsS_mem_teleNth h i hi

/-- **A fit of length `n + 1` is a fit of its initial part followed by its last value.** -/
theorem FitsS.eq_dropLast {n : Nat} {T : TeleS V (n + 1)} {as : List V} (h : FitsS T as) :
    as = as.dropLast ++ [as.getLastD pt] := by
  have hl := h.length_eq
  have key : ∀ bs : List V, bs ≠ [] → bs = bs.dropLast ++ [bs.getLastD pt] := by
    intro bs hbs
    induction bs with
    | nil => exact absurd rfl hbs
    | cons b bs ih =>
      cases bs with
      | nil => rfl
      | cons c cs =>
        have := ih (List.cons_ne_nil _ _)
        simp only [List.dropLast_cons_cons, List.getLastD_cons, List.cons_append] at this ⊢
        exact congrArg (b :: ·) this
  exact key as (by rintro rfl; simp at hl)


/-- **Two telescopes agree along fits**: equal first domains, and agreeing continuations at
every member of it.  What two readings of one stored telescope satisfy. -/
def TeleEq : {n : Nat} → TeleS V n → TeleS V n → Prop
  | _, .nil, .nil => True
  | _, .cons A T, .cons A' T' => A = A' ∧ ∀ a, a ∈ˢ A → TeleEq (T a) (T' a)

theorem TeleEq_cons {n : Nat} {A A' : V} {T T' : V → TeleS V n} :
    TeleEq (.cons A T) (.cons A' T') ↔ A = A' ∧ ∀ a, a ∈ˢ A → TeleEq (T a) (T' a) := Iff.rfl

theorem TeleEq.refl : ∀ {n : Nat} (T : TeleS V n), TeleEq T T
  | _, .nil => trivial
  | _, .cons _ T => TeleEq_cons.mpr ⟨rfl, fun a _ => TeleEq.refl (T a)⟩

theorem TeleEq.symm : ∀ {n : Nat} {T T' : TeleS V n}, TeleEq T T' → TeleEq T' T
  | _, .nil, .nil, _ => trivial
  | _, .cons _ _, .cons _ _, h => by
    obtain ⟨rfl, h'⟩ := TeleEq_cons.mp h
    exact TeleEq_cons.mpr ⟨rfl, fun a ha => (h' a ha).symm⟩

/-- Agreeing telescopes have the same fits. -/
theorem TeleEq.fitsS_iff : ∀ {n : Nat} {T T' : TeleS V n}, TeleEq T T' →
    ∀ {as : List V}, FitsS T as ↔ FitsS T' as
  | _, .nil, .nil, _, _ => Iff.rfl
  | _, .cons _ _, .cons _ _, _, [] => Iff.rfl
  | _, .cons _ T, .cons _ T', h, a :: as => by
    obtain ⟨rfl, h'⟩ := TeleEq_cons.mp h
    show (a ∈ˢ _ ∧ FitsS (T a) as) ↔ (a ∈ˢ _ ∧ FitsS (T' a) as)
    exact ⟨fun ⟨ha, hf⟩ => ⟨ha, ((h' a ha).fitsS_iff).mp hf⟩,
      fun ⟨ha, hf⟩ => ⟨ha, ((h' a ha).fitsS_iff).mpr hf⟩⟩

/-! ## Degeneracy checks (build-time regressions) -/

/-- `n = 1`: the terminator makes `projS 0 = sfst` lawful — the sole
field of a one-field tower reads back. -/
example (a : V) : projS 0 (mkTower [a]) = a :=
  projS_mkTower 0 [a] (by simp)

/-- `n = 2`: both indices read back through the one uniform family. -/
example (a b : V) : projS 0 (mkTower [a, b]) = a ∧ projS 1 (mkTower [a, b]) = b :=
  ⟨projS_mkTower 0 [a, b] (by simp), projS_mkTower 1 [a, b] (by simp)⟩

/-- `n = 0`: the empty tower's sole member is `mkTower []` (graph
regime). -/
example {w : Nat} (hw : w ≠ 0) {x : V} (hx : x ∈ˢ towerSet w (.nil : TeleS V 0)) :
    x = mkTower [] :=
  (towerSet_elim hw .nil hx).2

end ConLeche.SetTheory.Tower
