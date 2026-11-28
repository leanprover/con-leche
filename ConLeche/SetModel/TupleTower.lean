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

/-- The carrier: the right-nested `sigmaSet w` tower over the
telescope, terminated by the unit at level `w` (`unitSetAt w`: `{pt}`
at `0`, `{∅}` above — task #342 C). -/
noncomputable def towerSet (w : Nat) : {n : Nat} → TeleS V n → V
  | _, .nil => unitSetAt w
  | _, .cons A B => sigmaSet w A (fun a => towerSet w (B a))

/-- The uniform tupler: the right-nested Kuratowski pair tower with
`∅` (the sole member of the positive-level unit `unitSetAt (w+1)`) as
terminator.  The tupler is read only in the graph regime (`w ≠ 0`); a
squash-regime member is `pt` outright. -/
noncomputable def mkTower : List V → V
  | [] => empty
  | a :: as => spair a (mkTower as)

/-- **The uniform semantic projection family**: `projS i = sfst ∘
ssnd^i`.  One definition for every structure and every index. -/
noncomputable def projS : Nat → V → V
  | 0, x => sfst x
  | i + 1, x => projS i (ssnd x)

/-- The first-`n` projection tuple of a value. -/
noncomputable def projList : Nat → V → List V
  | 0, _ => []
  | n + 1, x => sfst x :: projList n (ssnd x)

/-- The `k`-fold second projection (task #210 Part A): the tuple tower
below `k` leading pair components — `projS (i + k) x = projS i (dropS k
x)`, so a projection table with offset `k` reads its fields off
`dropS k` of the subject (`k = 1` at the fixpoint route's tagged
tower, whose first component is the constructor tag). -/
noncomputable def dropS : Nat → V → V
  | 0, x => x
  | k + 1, x => dropS k (ssnd x)

theorem projS_add_dropS : ∀ (i k : Nat) (x : V), projS (i + k) x = projS i (dropS k x)
  | _, 0, _ => rfl
  | i, k + 1, x => by
    show projS (i + k) (ssnd x) = projS i (dropS k (ssnd x))
    exact projS_add_dropS i k (ssnd x)

theorem dropS_pt : ∀ k : Nat, dropS k (pt : V) = pt
  | 0 => rfl
  | k + 1 => by show dropS k (ssnd pt) = pt; rw [ssnd_pt, dropS_pt k]

/-- The `i`-th field set of a telescope at a prefix valuation
(`empty` out of range — never consumed in range). -/
noncomputable def teleNth : {n : Nat} → TeleS V n → Nat → List V → V
  | _, .nil, _, _ => empty
  | _, .cons A _, 0, _ => A
  | _, .cons _ B, i + 1, a :: as => teleNth (B a) i as
  | _, .cons _ _, _ + 1, [] => empty

/-- `PropS T`: every field set is a truth value, hereditarily — the
levelwise `structSort = 0 → field sort = 0` bound, telescope-side. -/
def PropS : {n : Nat} → TeleS V n → Prop
  | _, .nil => True
  | _, .cons A B => A ∈ˢ (univZero : V) ∧ ∀ a, a ∈ˢ A → PropS (B a)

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

theorem projList_length : ∀ (n : Nat) (x : V), (projList n x).length = n
  | 0, _ => rfl
  | n + 1, x => congrArg Nat.succ (projList_length n (ssnd x))

theorem projList_get : ∀ (n i : Nat) (x : V) (h : i < n),
    (projList n x)[i]'((projList_length n x).symm ▸ h) = projS i x
  | _ + 1, 0, _, _ => rfl
  | n + 1, i + 1, x, h =>
    projList_get n i (ssnd x) (Nat.lt_of_succ_lt_succ h)

theorem projList_take : ∀ (n i : Nat) (x : V), i ≤ n →
    (projList n x).take i = projList i x
  | _, 0, _, _ => rfl
  | n + 1, i + 1, x, h => by
    show sfst x :: (projList n (ssnd x)).take i = sfst x :: projList i (ssnd x)
    rw [projList_take n i (ssnd x) (Nat.le_of_succ_le_succ h)]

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

/-- `PropS` forces every fitting value to `pt`, so the all-`pt` list
fits whenever anything does. -/
theorem fitsS_replicate_of_prop : ∀ {n} {T : TeleS V n} {as : List V},
    PropS T → FitsS T as → FitsS T (List.replicate n pt)
  | _, .nil, [], _, _ => trivial
  | _, .cons _ B, a :: as, hP, hf => by
    have ha : a = pt := eq_pt_of_mem_univZero hP.1 hf.1
    show (pt : V) ∈ˢ _ ∧ FitsS (B pt) (List.replicate _ pt)
    exact ⟨ha ▸ hf.1, ha ▸ fitsS_replicate_of_prop (hP.2 a hf.1) hf.2⟩

/-! ## The law families (frozen in the DESIGN amendment) -/

/-- **Intro** (graph regime): a fitting tuple's tower is in the
carrier. -/
theorem mkTower_mem {w : Nat} (hw : w ≠ 0) :
    ∀ {n} {T : TeleS V n} {as : List V},
    FitsS T as → mkTower as ∈ˢ towerSet w T
  | _, .nil, [], _ => by
    show (empty : V) ∈ˢ unitSetAt w
    rw [← unitAt_pos hw]; exact unitAt_mem_unitSetAt w
  | _, .cons _ B, a :: _, hf =>
    spair_mem hw hf.1 (mkTower_mem hw (T := B a) hf.2)

/-- **Intro** (squash regime): the carrier at `w = 0` is the truth
value of fittability. -/
theorem pt_mem_tower : ∀ {n} {T : TeleS V n} {as : List V},
    FitsS T as → (pt : V) ∈ˢ towerSet 0 T
  | _, .nil, [], _ => by
    show (pt : V) ∈ˢ unitSetAt 0
    rw [unitSetAt_zero]; exact pt_mem_unitSet
  | _, .cons _ B, a :: _, hf =>
    pt_mem_sigma hf.1 (pt_mem_tower (T := B a) hf.2)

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

/-- The projection list of a point-terminated tower is the fields'
prefix (task #210: the fixpoint route's constructor payload). -/
theorem projList_mkTower_take {fs : List V} {i : Nat} (hi : i ≤ fs.length) :
    projList i (mkTower (fs ++ [pt])) = fs.take i := by
  have h1 : projList (fs.length + 1) (mkTower (fs ++ [pt])) = fs ++ [pt] := projList_mkTower _ _ (by simp)
  have h2 := projList_take (fs.length + 1) i (mkTower (fs ++ [pt])) (by omega)
  rw [h1, List.take_append_of_le_length hi] at h2
  exact h2.symm

/-- A field projection of a point-terminated tower, `getD`-form. -/
theorem projS_mkTower_getD {fs : List V} {i : Nat} (hi : i < fs.length) :
    projS i (mkTower (fs ++ [pt])) = fs.getD i pt := by
  rw [projS_mkTower i (fs ++ [pt]) (by simp; omega), List.getElem_append_left hi,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **Eta + elim** (graph regime): every carrier member IS the tower
of its own projections, and those projections fit the telescope. -/
theorem towerSet_elim {w : Nat} (hw : w ≠ 0) :
    ∀ {n} (T : TeleS V n) {x : V}, x ∈ˢ towerSet w T →
    FitsS T (projList n x) ∧ x = mkTower (projList n x)
  | _, .nil, x, hx => ⟨trivial, by
    have := mem_unitSetAt_iff.mp hx
    rwa [unitAt_pos hw] at this⟩
  | _, .cons A B, x, hx => by
    obtain ⟨a, b, ha, hb, -, hpos⟩ :=
      mem_sigma_elim (A := A) (B := fun a => towerSet w (B a)) hx
    have hx' : x = spair a b := hpos hw
    subst hx'
    obtain ⟨hfit, heta⟩ := towerSet_elim hw (B a) hb
    constructor
    · show sfst (spair a b) ∈ˢ A ∧ FitsS (B (sfst (spair a b)))
        (projList _ (ssnd (spair a b)))
      rw [sfst_spair, ssnd_spair]
      exact ⟨ha, hfit⟩
    · show spair a b
        = spair (sfst (spair a b)) (mkTower (projList _ (ssnd (spair a b))))
      rw [sfst_spair, ssnd_spair, ← heta]

/-- **Elim** (squash regime): a `w = 0` carrier member is `pt`, and
some tuple fits. -/
theorem towerSet_zero_elim : ∀ {n} (T : TeleS V n) {x : V},
    x ∈ˢ towerSet 0 T → x = pt ∧ ∃ as, FitsS T as
  | _, .nil, x, hx => ⟨by
    have := mem_unitSetAt_iff.mp hx
    rwa [unitAt_zero] at this, [], trivial⟩
  | _, .cons A B, x, hx => by
    obtain ⟨a, b, ha, hb, hz, -⟩ :=
      mem_sigma_elim (A := A) (B := fun a => towerSet 0 (B a)) hx
    obtain ⟨-, as, hfit⟩ := towerSet_zero_elim (B a) hb
    exact ⟨hz rfl, a :: as, ha, hfit⟩

/-- **Membership** (graph regime): the `i`-th projection lands in the
`i`-th field set at the earlier projections. -/
theorem projS_mem {w : Nat} (hw : w ≠ 0) {n} {T : TeleS V n} {x : V}
    (hx : x ∈ˢ towerSet w T) (i : Nat) (h : i < n) :
    projS i x ∈ˢ teleNth T i (projList i x) := by
  obtain ⟨hfit, -⟩ := towerSet_elim hw T hx
  have hm := fitsS_mem_teleNth hfit i h
  rw [projList_take n i x (Nat.le_of_lt h)] at hm
  rw [← projList_get n i x h]
  exact hm

/-- **Membership** (squash regime): the SAME statement, with the
proof-field premise `PropS` in place of `w ≠ 0` — every member is
`pt`, `projS` fixes it, and every truth-value field set at the
all-`pt` prefix contains it (proof irrelevance, semantically). -/
theorem projS_mem_zero {n} {T : TeleS V n} {x : V} (hP : PropS T)
    (hx : x ∈ˢ towerSet 0 T) (i : Nat) (h : i < n) :
    projS i x ∈ˢ teleNth T i (projList i x) := by
  obtain ⟨rfl, as, hfit⟩ := towerSet_zero_elim T hx
  have hrep := fitsS_replicate_of_prop hP hfit
  have hm := fitsS_mem_teleNth hrep i h
  rw [List.take_replicate, Nat.min_eq_left (Nat.le_of_lt h),
    List.getElem_replicate] at hm
  rw [projS_pt, projList_pt]
  exact hm

/-- **Coherence by uniform tupling**: `ProjCoh` holds by
representation — equal towers of equal arity have equal components.
Proved through the iota law alone (`kpair_inj` iterated). -/
theorem mkTower_inj {as bs : List V} (hlen : as.length = bs.length)
    (h : mkTower as = mkTower bs) : as = bs := by
  apply List.ext_getElem hlen
  intro i h1 h2
  rw [← projS_mkTower i as h1, ← projS_mkTower i bs h2, h]

/-- **Formation**: the carrier lives at the structure's own level,
given the per-field bound (cumulativity is applied by the consumer
when a field's sort is `< w`). -/
theorem towerSet_mem_univ {w : Nat} : ∀ {n} (T : TeleS V n),
    BoundS w T → towerSet w T ∈ˢ (univ w : V)
  | _, .nil, _ => unitSetAt_mem_univ w
  | _, .cons A B, hb => by
    simp only [towerSet]
    have h := sigma_mem_univ (u := w) (v := w) hb.1
      (fun a ha => towerSet_mem_univ (B a) (hb.2 a ha))
    rwa [show Nat.max w w = w from Nat.max_self w] at h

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

theorem FitsS.append {m n : Nat} {T : TeleS V n} {F : List V → TeleS V m} {as bs : List V}
    (ha : FitsS T as) (hb : FitsS (F as) bs) : FitsS (T.append F) (as ++ bs) :=
  (FitsS_append T F ha.length_eq).mpr ⟨ha, hb⟩

/-- **Splitting a fit of an append** at the first part's length. -/
theorem FitsS.split {m : Nat} : ∀ {n : Nat} {T : TeleS V n} {F : List V → TeleS V m}
    {cs : List V}, FitsS (T.append F) cs →
    FitsS T (cs.take n) ∧ FitsS (F (cs.take n)) (cs.drop n) ∧ cs = cs.take n ++ cs.drop n
  | _, .nil, _, cs, h => ⟨trivial, by simpa using h, by simp⟩
  | _, .cons A T, F, [], h => h.elim
  | n + 1, .cons A T, F, c :: cs, h => by
    obtain ⟨hc, h'⟩ := h
    obtain ⟨h1, h2, -⟩ := FitsS.split (T := T c) (F := fun as => F (c :: as)) h'
    exact ⟨⟨hc, h1⟩, h2, by simp⟩

/-- A fit of an append, split into its two parts. -/
theorem FitsS.split_exists {m n : Nat} {T : TeleS V n} {F : List V → TeleS V m} {cs : List V}
    (h : FitsS (T.append F) cs) :
    ∃ as bs, cs = as ++ bs ∧ FitsS T as ∧ FitsS (F as) bs :=
  let ⟨h1, h2, h3⟩ := h.split
  ⟨_, _, h3, h1, h2⟩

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


/-! ## The tower with a terminal set (task NOTERM, L1) -/

/-- **The tuple tower with a terminal set `Q`**: the right-nested `sigmaSet w` over the
telescope, ending in `Q` at the values.  `towerSet w T` is the terminal unit
(`towerSet_eq_towerSetQ`); a payload with a trailing proposition (an index equation) is the
terminal truth value. -/
noncomputable def towerSetQ (w : Nat) : {n : Nat} → TeleS V n → (List V → V) → V
  | _, .nil, Q => Q []
  | _, .cons A B, Q => sigmaSet w A fun a => towerSetQ w (B a) fun as => Q (a :: as)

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

theorem towerSet_eq_towerSetQ (w : Nat) : ∀ {n : Nat} (T : TeleS V n),
    towerSet w T = towerSetQ w T fun _ => unitSetAt w
  | _, .nil => rfl
  | _, .cons A B => by
    show sigmaSet w A _ = sigmaSet w A _
    congr 1; funext a; exact towerSet_eq_towerSetQ w (B a)

theorem mkTower_eq_mkTowerQ : ∀ as : List V, mkTower as = mkTowerQ as empty
  | [] => rfl
  | a :: as => by rw [mkTowerQ_cons, ← mkTower_eq_mkTowerQ as]; rfl

/-- **Membership in the tower with a terminal set**: the point at level `0` exactly when some
fit and terminal value exist (the terminal values truth values there), above `0` a tupled fit
and terminal value. -/
theorem mem_towerSetQ_iff {w : Nat} : ∀ {n : Nat} {T : TeleS V n} {Q : List V → V} {x : V},
    (w = 0 → ∀ as, FitsS T as → Q as ∈ˢ (univZero : V)) →
    (x ∈ˢ towerSetQ w T Q ↔
      (w = 0 ∧ x = pt ∧ ∃ as q, FitsS T as ∧ q ∈ˢ Q as) ∨
      (w ≠ 0 ∧ ∃ as q, FitsS T as ∧ q ∈ˢ Q as ∧ x = mkTowerQ as q))
  | _, .nil, Q, x, hQ => by
    rw [towerSetQ_nil]
    by_cases hw : w = 0
    · have hQ0 := hQ hw [] trivial
      refine ⟨fun hx => Or.inl ⟨hw, eq_pt_of_mem_univZero hQ0 hx, [], x, trivial, hx⟩, ?_⟩
      rintro (⟨-, rfl, as, q, has, hq⟩ | ⟨hw', -⟩)
      · cases as with
        | nil => rwa [eq_pt_of_mem_univZero hQ0 hq] at hq
        | cons => exact has.elim
      · exact absurd hw hw'
    · refine ⟨fun hx => Or.inr ⟨hw, [], x, trivial, hx, rfl⟩, ?_⟩
      rintro (⟨hw', -⟩ | ⟨-, as, q, has, hq, rfl⟩)
      · exact absurd hw' hw
      · cases as with
        | nil => exact hq
        | cons => exact has.elim
  | _, .cons A B, Q, x, hQ => by
    have ih : ∀ a, a ∈ˢ A → ∀ y : V, (y ∈ˢ towerSetQ w (B a) fun as => Q (a :: as)) ↔
        ((w = 0 ∧ y = pt ∧ ∃ as q, FitsS (B a) as ∧ q ∈ˢ Q (a :: as)) ∨
          (w ≠ 0 ∧ ∃ as q, FitsS (B a) as ∧ q ∈ˢ Q (a :: as) ∧ y = mkTowerQ as q)) :=
      fun a ha y => mem_towerSetQ_iff fun hw as has => hQ hw (a :: as) ⟨ha, has⟩
    rw [towerSetQ_cons]
    constructor
    · intro hx
      obtain ⟨a, y, ha, hy, h0, hpos⟩ := mem_sigma_elim hx
      rcases (ih a ha y).mp hy with ⟨hw, -, as, q, has, hq⟩ | ⟨hw, as, q, has, hq, rfl⟩
      · exact Or.inl ⟨hw, h0 hw, a :: as, q, ⟨ha, has⟩, hq⟩
      · exact Or.inr ⟨hw, a :: as, q, ⟨ha, has⟩, hq, hpos hw⟩
    · rintro (⟨rfl, rfl, as', q, has', hq⟩ | ⟨hw, as', q, has', hq, rfl⟩)
      · cases as' with
        | nil => exact has'.elim
        | cons a as =>
          obtain ⟨ha, has⟩ := has'
          exact pt_mem_sigma ha ((ih a ha pt).mpr (Or.inl ⟨rfl, rfl, as, q, has, hq⟩))
      · cases as' with
        | nil => exact has'.elim
        | cons a as =>
          obtain ⟨ha, has⟩ := has'
          exact spair_mem hw ha ((ih a ha _).mpr (Or.inr ⟨hw, as, q, has, hq, rfl⟩))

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

/-- **Intro**, at `0`: the point, at a fit and a terminal value. -/
theorem pt_mem_towerSetQ_zero : ∀ {n : Nat} {T : TeleS V n} {Q : List V → V} {as : List V}
    {q : V}, (∀ as, FitsS T as → Q as ∈ˢ (univZero : V)) → FitsS T as → q ∈ˢ Q as →
    (pt : V) ∈ˢ towerSetQ 0 T Q := by
  intro n T Q as q hQ has hq
  exact (mem_towerSetQ_iff fun _ => hQ).mpr (Or.inl ⟨rfl, rfl, as, q, has, hq⟩)

/-- The projections of a tupled value with a terminal value. -/
theorem projS_mkTowerQ : ∀ (i : Nat) (as : List V) (q : V) (h : i < as.length),
    projS i (mkTowerQ as q) = as[i]
  | 0, a :: as, q, _ => sfst_spair a (mkTowerQ as q)
  | i + 1, a :: as, q, h => by
    show projS i (ssnd (spair a (mkTowerQ as q))) = as[i]'(Nat.lt_of_succ_lt_succ h)
    rw [ssnd_spair]; exact projS_mkTowerQ i as q _

/-- Dropping the tupled values reaches the terminal value. -/
theorem dropS_mkTowerQ : ∀ (as : List V) (q : V), dropS as.length (mkTowerQ as q) = q
  | [], _ => rfl
  | a :: as, q => by
    show dropS as.length (ssnd (spair a (mkTowerQ as q))) = q
    rw [ssnd_spair]; exact dropS_mkTowerQ as q

/-- **`dropS` past a prefix of a tuple** is the tuple of the rest. -/
theorem dropS_mkTower_append (as bs : List V) :
    dropS as.length (mkTower (as ++ bs)) = mkTower bs := by
  rw [mkTower_eq_mkTowerQ, mkTowerQ, List.foldr_append, ← mkTowerQ, dropS_mkTowerQ,
    mkTower_eq_mkTowerQ]; rfl

/-- `dropS` at a length. -/
theorem dropS_mkTower {k : Nat} {as bs : List V} (h : as.length = k) :
    dropS k (mkTower (as ++ bs)) = mkTower bs := h ▸ dropS_mkTower_append as bs

/-- A field past a prefix. -/
theorem projS_mkTower_append (i : Nat) (as bs : List V) (h : i < bs.length) :
    projS (i + as.length) (mkTower (as ++ bs)) = bs[i] := by
  rw [projS_add_dropS, dropS_mkTower_append, projS_mkTower]

/-! ### Typing, congruence, level -/

/-- **Formation**: domains and terminal sets in `univ w`. -/
theorem towerSetQ_mem_univ {w : Nat} : ∀ {n : Nat} (T : TeleS V n) {Q : List V → V},
    BoundS w T → (∀ as, FitsS T as → Q as ∈ˢ (univ w : V)) → towerSetQ w T Q ∈ˢ (univ w : V)
  | _, .nil, _, _, hQ => hQ [] trivial
  | _, .cons A B, Q, hb, hQ => by
    rw [towerSetQ_cons]
    have h := sigma_mem_univ (u := w) (v := w) hb.1
      (fun a ha => towerSetQ_mem_univ (B a) (hb.2 a ha) fun as has => hQ (a :: as) ⟨ha, has⟩)
    rwa [show Nat.max w w = w from Nat.max_self w] at h

/-- At `0` a tower with at least one stage is a truth value, unconditionally. -/
theorem towerSetQ_zero_mem_univZero {n : Nat} (A : V) (B : V → TeleS V n) (Q : List V → V) :
    towerSetQ 0 (.cons A B) Q ∈ˢ (univZero : V) := by
  rw [towerSetQ_cons, sigmaSet_zero]; exact truthVal_mem_univZero _

/-- A tower with a terminal set is a type where its terminal sets are. -/
theorem IsTy_towerSetQ (w : Nat) : ∀ {n : Nat} (T : TeleS V n) {Q : List V → V},
    (∀ as, FitsS T as → IsTy (Q as)) → IsTy (towerSetQ w T Q)
  | _, .nil, _, hQ => hQ [] trivial
  | _, .cons A B, _, _ => by
    rw [towerSetQ_cons]; exact IsTy_of_Fib (Fib_sigmaSet w A _)

/-- A tower is a type. -/
theorem IsTy_towerSet (w : Nat) {n : Nat} (T : TeleS V n) : IsTy (towerSet w T) := by
  rw [towerSet_eq_towerSetQ]
  exact IsTy_towerSetQ w T fun _ _ => IsTy_of_Fib (Fib_unitSetAt w)

/-- **Congruence**: agreeing telescopes and terminal sets agreeing on the fits give one tower. -/
theorem towerSetQ_congr (w : Nat) : ∀ {n : Nat} {T T' : TeleS V n} {Q Q' : List V → V},
    TeleEq T T' → (∀ as, FitsS T as → Q as = Q' as) → towerSetQ w T Q = towerSetQ w T' Q'
  | _, .nil, .nil, _, _, _, h => h [] trivial
  | _, .cons _ B, .cons _ B', Q, Q', hTT, h => by
    obtain ⟨rfl, hT⟩ := TeleEq_cons.mp hTT
    rw [towerSetQ_cons, towerSetQ_cons]
    exact sigma_congr fun a ha => towerSetQ_congr w (hT a ha) fun as has => h (a :: as) ⟨ha, has⟩

theorem towerSet_congr (w : Nat) {n : Nat} {T T' : TeleS V n} (h : TeleEq T T') :
    towerSet w T = towerSet w T' := by
  rw [towerSet_eq_towerSetQ, towerSet_eq_towerSetQ]
  exact towerSetQ_congr w h fun _ _ => rfl

/-- **Level change above `0`**: a tower reads its level only through its regime. -/
theorem towerSetQ_level {w w' : Nat} (hw : w ≠ 0) (hw' : w' ≠ 0) : ∀ {n : Nat} (T : TeleS V n)
    (Q : List V → V), towerSetQ w T Q = towerSetQ w' T Q
  | _, .nil, _ => rfl
  | _, .cons A B, Q => by
    rw [towerSetQ_cons, towerSetQ_cons, sigmaSet_pos hw, sigmaSet_pos hw']
    exact sigmaPairs_congr fun a _ => towerSetQ_level hw hw' (B a) _

theorem towerSet_level {w w' : Nat} (hw : w ≠ 0) (hw' : w' ≠ 0) {n : Nat} (T : TeleS V n) :
    towerSet w T = towerSet w' T := by
  rw [towerSet_eq_towerSetQ, towerSet_eq_towerSetQ, towerSetQ_level hw hw',
    unitSetAt_pos hw, unitSetAt_pos hw']

/-! ### The "point at level `0`" wrapper -/

/-- **The value at a level**: the point at `0`, `x` above (what `tupW`, `injW` and `unitAt`
each spell). -/
noncomputable def ptAt (w : Nat) (x : V) : V := if w = 0 then pt else x

theorem ptAt_zero (x : V) : ptAt 0 x = (pt : V) := rfl
theorem ptAt_pos {w : Nat} (hw : w ≠ 0) (x : V) : ptAt w x = x := ite_eq_right hw

theorem unitAt_eq_ptAt (w : Nat) : (unitAt w : V) = ptAt w empty := rfl

/-- `ptAt` of a member of a set that holds the point at `0`. -/
theorem ptAt_mem {w : Nat} {S x : V} (h0 : w = 0 → (pt : V) ∈ˢ S) (hx : w ≠ 0 → x ∈ˢ S) :
    ptAt w x ∈ˢ S := by
  by_cases hw : w = 0
  · rw [hw, ptAt_zero]; exact h0 hw
  · rw [ptAt_pos hw]; exact hx hw

/-- **The tupled fit at a level is a member of the tower.** -/
theorem ptAt_mkTower_mem {w n : Nat} {T : TeleS V n} {as : List V} (has : FitsS T as) :
    ptAt w (mkTower as) ∈ˢ towerSet w T :=
  ptAt_mem (fun h => h ▸ pt_mem_tower has) fun hw => mkTower_mem hw has

/-! ### The non-dependent telescope -/

/-- **The constant telescope** of the sets `F s, …, F (s + n - 1)`: what the non-dependent
pair towers (`ndTowerSet`) range over. -/
def ndTele (F : Nat → V) : Nat → (n : Nat) → TeleS V n
  | _, 0 => .nil
  | s, n + 1 => .cons (F s) fun _ => ndTele F (s + 1) n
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
