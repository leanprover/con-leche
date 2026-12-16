module

public import ConLeche.SetModel.PiTele
public import ConLeche.SetModel.VList

@[expose] public section

/-!
# A field telescope over holes, accessible with ONE bound (task NOTERM, L5 Block)

The value form of `Semantics/Inductives/{HoleAcc, TeleAcc}.lean`.  There a constructor's
fields were `Term`s read at a de Bruijn frame holding the parameters, the holes and the earlier
fields, and accessibility was a relation between frames.  On values (`LfpDatum`) the fields are
read at the parameters, a list of HOLE values and the earlier fields' values, so:

* a **telescope** is a flat family of domains `Dom l pre hs` (level `l`, the earlier fields'
  values `pre`, the holes `hs`), and its value telescope `teleOfDom` (`FitsS` over it is the
  telescope fit);
* an **item** is a member, an index list and a value encoded as `occEncItem i vs y : V`; the hole
  list holds it when the value lies in the member's hole applied to the list (`HoldsEncS`); there
  are no frame positions to shift;
* the **relation** is on hole lists (`HoleRel`); under a field of value `a` the earlier values
  are the same at both hole lists, so the relation one level down only adds that `a` lies in the
  field's domain at both (`TeleAcc`'s last clause);
* **ordinary slots** (`ord l`): a field whose domain reads neither the holes nor a non-ordinary
  earlier field (`TAgr`); the telescope's bound unions over an ordinary field's values and reads
  a non-ordinary field at a junk value (`teleBound`), so it reads no hole (`teleBoundS_agr`).

The kit's theorem (`teleBoundS_support`, the old `teleBound_support`): a fitting field list's
set-level support graph `g ∈ˢ piSet B (fun _ => S)` has `B ⊆ˢ teleBound`, its items are
admissible and held with non-`pt` prefixes, and it carries the fit to every related hole list
holding the items.
-/

namespace ConLeche.SetModel
open SetTheory

universe u

variable {V : Type u} [SetTheory V]

/-! ## Application paths and first-order encoded support items -/

/-- The effective domain set of `f`: empty if `f = pt`, otherwise `sUnion (sUnion f)`, which
contains every `v` with `app f v ≠ ∅`. -/
noncomputable def domSet (f : V) : V :=
  open Classical in if f = pt then empty else sUnion (sUnion f)

@[fo_def] theorem DefFun.domSet_apply {k : Nat} {F : (Fin k → V) → V} (hF : DefFun k F) :
    DefFun k fun env => domSet (F env) := by
  unfold domSet; fo_def

theorem ne_pt_of_mem_domSet {f v : V} (hv : v ∈ˢ domSet f) : f ≠ pt := by
  intro hpt
  unfold domSet at hv
  rw [ite_eq_left hpt] at hv
  exact not_mem_empty v hv

theorem mem_domSet_of_app_ne_empty {f v : V} (hf : f ≠ pt) (ha : app f v ≠ empty) :
    v ∈ˢ domSet f := by
  unfold domSet
  rw [ite_eq_right hf]
  have hex : ∃ y, kpair v y ∈ˢ f := by
    refine Classical.byContradiction fun hne => ha ?_
    exact app_eq_empty_of_not_mem hf fun y hy => hne ⟨y, hy⟩
  obtain ⟨y, hy⟩ := hex
  exact mem_sUnion.mpr ⟨sing v, mem_sUnion.mpr ⟨kpair v y, hy, mem_upair_left _ _⟩,
    mem_sing.mpr rfl⟩

/-- Non-`pt` prefix condition along an `appList` spine. -/
def NoPtPrefix (f : V) : List V → Prop
  | [] => True
  | v :: vs => f ≠ pt ∧ NoPtPrefix (app f v) vs

theorem appList_eq_pt_of_not_noPtPrefix : ∀ {f : V} {vs : List V},
    ¬ NoPtPrefix f vs → appList f vs = pt
  | _, [], h => absurd trivial h
  | f, v :: vs, h => by
    unfold NoPtPrefix at h
    by_cases hf : f = pt
    · subst hf
      rw [appList_cons, app_pt]
      exact appList_pt vs
    · rw [appList_cons]
      exact appList_eq_pt_of_not_noPtPrefix fun hrest => h ⟨hf, hrest⟩

/-- Right-nested Kuratowski encoding of `(vs, y)` in `V`. -/
noncomputable def encSpineY (vs : List V) (y : V) : V :=
  vpairChain vs (kpair empty y)

theorem encSpineY_inj : ∀ {vs₁ vs₂ : List V} {y₁ y₂ : V},
    vs₁.length = vs₂.length → encSpineY vs₁ y₁ = encSpineY vs₂ y₂ → vs₁ = vs₂ ∧ y₁ = y₂ :=
  fun hlen h =>
    let ⟨hvs, hkp⟩ := vpairChain_inj hlen h
    ⟨hvs, (kpair_inj hkp).2⟩

@[fo_def] theorem DefFun.encSpineY_list {k n : Nat}
    {L : (Fin k → V) → List V} {Y : (Fin k → V) → V}
    (hL : DefList k n L) (hY : DefFun k Y) :
    DefFun k fun env => encSpineY (L env) (Y env) := by
  unfold encSpineY; fo_def

/-- First-order Kuratowski encoding of a support item `(i, vs, y)` in `V`. -/
noncomputable def occEncItem (i : Nat) (vs : List V) (y : V) : V :=
  kpair (vnat i) (kpair (vnat vs.length) (encSpineY vs y))

theorem occEncItem_inj {i₁ i₂ : Nat} {vs₁ vs₂ : List V} {y₁ y₂ : V}
    (h : occEncItem i₁ vs₁ y₁ = occEncItem i₂ vs₂ y₂) :
    i₁ = i₂ ∧ vs₁ = vs₂ ∧ y₁ = y₂ := by
  obtain ⟨hi, hrest⟩ := kpair_inj h
  obtain ⟨hlen, hsp⟩ := kpair_inj hrest
  have hi' := vnat_inj hi
  have hlen' := vnat_inj hlen
  obtain ⟨hvs, hy⟩ := encSpineY_inj hlen' hsp
  exact ⟨hi', hvs, hy⟩

@[fo_def] theorem DefFun.occEncItem_apply {k n : Nat} (i : Nat)
    {L : (Fin k → V) → List V} {Y : (Fin k → V) → V}
    (hL : DefList k n L) (hY : DefFun k Y) :
    DefFun k fun env => occEncItem i (L env) (Y env) := by
  unfold occEncItem
  exact (DefFun.kpair_apply (DefFun.const (vnat i))
    (DefFun.kpair_apply (DefFun.const (vnat n)) (DefFun.encSpineY_list hL hY))).congr
    fun env => by rw [hL.length env]

/-- Shifts an encoded item `occEncItem (i + 1) vs y` down by `1` to `occEncItem i vs y`. -/
noncomputable def downOcc (o : V) : V :=
  open Classical in
  if h : ExistsUnique fun r => ∃ k rest, k ∈ˢ (omega : V) ∧ o = kpair (vsucc k) rest ∧ r = kpair k rest
  then Classical.choose h else empty

theorem downOcc_occEncItem (i : Nat) (vs : List V) (y : V) :
    downOcc (occEncItem (i + 1) vs y) = occEncItem i vs y := by
  unfold downOcc occEncItem
  rw [show (vnat (i + 1) : V) = vsucc (vnat i) from rfl]
  have hex : ExistsUnique fun r =>
      ∃ k rest, k ∈ˢ (omega : V) ∧ kpair (vsucc (vnat i)) (kpair (vnat vs.length) (encSpineY vs y)) =
        kpair (vsucc k) rest ∧ r = kpair k rest := by
    refine ⟨kpair (vnat i) (kpair (vnat vs.length) (encSpineY vs y)),
      ⟨vnat i, _, vnat_mem_omega i, rfl, rfl⟩, ?_⟩
    rintro r ⟨k, rest, -, heq, rfl⟩
    obtain ⟨hk, hr⟩ := kpair_inj heq
    rw [vsucc_inj hk, hr]
  rw [dite_eq_left hex]
  exact hex.unique (Classical.choose_spec hex).1 ⟨vnat i, _, vnat_mem_omega i, rfl, rfl⟩

@[fo_def] theorem DefFun.downOcc_apply {k : Nat} {O : (Fin k → V) → V} (hO : DefFun k O) :
    DefFun k fun env => downOcc (O env) := by
  unfold downOcc; fo_def

/-- Shifts an encoded item `occEncItem i vs y` (`n ≤ i`) down by `n` to `occEncItem (i - n) vs y`. -/
noncomputable def shiftOccTag : Nat → V → V
  | 0, o => o
  | n + 1, o => downOcc (shiftOccTag n o)

theorem shiftOccTag_occEncItem : ∀ {n i : Nat}, n ≤ i → ∀ (vs : List V) (y : V),
    shiftOccTag n (occEncItem i vs y) = occEncItem (i - n) vs y
  | 0, _, _, vs, y => by simp [shiftOccTag]
  | n + 1, 0, h, _, _ => absurd h (Nat.not_succ_le_zero _)
  | n + 1, i + 1, h, vs, y => by
    unfold shiftOccTag
    rw [shiftOccTag_occEncItem (by omega) vs y]
    rw [show i + 1 - n = (i - n) + 1 by omega, downOcc_occEncItem]
    simp only [Nat.succ_sub_succ_eq_sub]

@[fo_def] theorem DefFun.shiftOccTag_apply {k : Nat} :
    ∀ (n : Nat) {O : (Fin k → V) → V}, DefFun k O → DefFun k fun env => shiftOccTag n (O env)
  | 0, _, hO => hO
  | n + 1, _, hO => by unfold shiftOccTag; fo_def [DefFun.shiftOccTag_apply n hO]

/-- Evaluates an `encSpineY`-encoded spine of fixed length `n` starting from `f`. -/
noncomputable def evalSpineY (f s : V) (n : Nat) : V :=
  vpairFoldApp f s n

theorem evalSpineY_encSpineY : ∀ (f : V) (vs : List V) (y : V),
    evalSpineY f (encSpineY vs y) vs.length = appList f vs :=
  fun f vs y => vpairFoldApp_vpairChain f vs (kpair empty y)

@[fo_def] theorem DefFun.evalSpineY_apply {k : Nat} :
    ∀ (n : Nat) {F S : (Fin k → V) → V}, DefFun k F → DefFun k S →
      DefFun k fun env => evalSpineY (F env) (S env) n :=
  fun n _ _ hF hS => DefFun.vpairFoldApp_apply n hF hS

/-- Extracts the value `y` from `encSpineY vs y` of fixed length `n`. -/
noncomputable def lastVal (s : V) (n : Nat) : V :=
  ssnd (vpairDrop n s)

theorem lastVal_encSpineY : ∀ (vs : List V) (y : V),
    lastVal (encSpineY vs y) vs.length = y := fun vs y => by
  unfold lastVal encSpineY
  rw [vpairDrop_vpairChain, ssnd_kpair]

@[fo_def] theorem DefFun.lastVal_apply {k : Nat} :
    ∀ (n : Nat) {S : (Fin k → V) → V}, DefFun k S →
      DefFun k fun env => lastVal (S env) n :=
  fun n _ hS => DefFun.ssnd_apply (DefFun.vpairDrop_apply n hS)

/-- First-order check that `s` has the `encSpineY` shape for length `n`. -/
def isSpineY (s : V) (n : Nat) : Prop :=
  isVpairChain (fun t => ∃ y, t = kpair empty y) s n

theorem isSpineY_encSpineY : ∀ (vs : List V) (y : V), isSpineY (encSpineY vs y) vs.length :=
  fun vs y => isVpairChain_vpairChain vs ⟨y, rfl⟩

theorem isSpineY_elim : ∀ {n : Nat} {s : V}, isSpineY s n →
    ∃ vs y, vs.length = n ∧ s = encSpineY vs y := fun hs => by
  obtain ⟨vs, _, hlen, ⟨y, rfl⟩, rfl⟩ := isVpairChain_elim hs
  exact ⟨vs, y, hlen, rfl⟩

@[fo_def] theorem DefRel.isSpineY_apply {k : Nat} :
    ∀ (n : Nat) {S : (Fin k → V) → V}, DefFun k S →
      DefRel k fun env => isSpineY (S env) n :=
  fun n _ hS => DefRel.isVpairChain_apply (by fo_def) n hS

/-- Internal `n`-step application paths along non-`pt` intermediate graphs,
paired with its `DefFun 1` witness. -/
noncomputable def appPathsDef : (n : Nat) → { F : V → V // DefFun 1 fun v => F (v 0) }
  | 0 =>
    ⟨fun f => image (kpair empty) f (by fo_def), by fo_def⟩
  | n + 1 =>
    let rec_ := appPathsDef n
    ⟨fun f => sigmaPairs (domSet f) (fun v => rec_.val (app f v)) (by fo_def [rec_.property]),
     by fo_def [rec_.property]⟩

/-- The set of encoded `(vs, y)` with `vs.length = n`, non-`pt` prefixes of `f`,
and `y ∈ˢ appList f vs`. -/
noncomputable def AppPaths (f : V) (n : Nat) : V :=
  (appPathsDef n).val f

@[fo_def] theorem defFun_appPaths (n : Nat) : DefFun (V := V) 1 fun v => AppPaths (v 0) n :=
  (appPathsDef n).property

@[fo_def] theorem DefFun.appPaths_apply {k : Nat} (n : Nat) {F : (Fin k → V) → V} (hF : DefFun k F) :
    DefFun k fun env => AppPaths (F env) n := by
  fo_def [defFun_appPaths]

theorem mem_appPaths_iff : ∀ {n : Nat} {f p : V},
    p ∈ˢ AppPaths f n ↔
      ∃ vs y, vs.length = n ∧ p = encSpineY vs y ∧ NoPtPrefix f vs ∧ y ∈ˢ appList f vs
  | 0, f, p => by
    unfold AppPaths appPathsDef
    rw [mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨[], y, rfl, rfl, trivial, hy⟩
    · rintro ⟨vs, y, hlen, rfl, -, hy⟩
      cases vs with
      | nil => exact ⟨y, hy, rfl⟩
      | cons _ _ => simp at hlen
  | n + 1, f, p => by
    unfold AppPaths appPathsDef
    dsimp only
    rw [mem_sigmaPairs]
    constructor
    · rintro ⟨v, hv, q, hq, rfl⟩
      have hne : f ≠ pt := ne_pt_of_mem_domSet hv
      obtain ⟨vs, y, hlen, rfl, hnp, hy⟩ := mem_appPaths_iff.mp hq
      exact ⟨v :: vs, y, by simpa using hlen, rfl, ⟨hne, hnp⟩, hy⟩
    · rintro ⟨vs, y, hlen, rfl, hnp, hy⟩
      cases vs with
      | nil => simp at hlen
      | cons v vs =>
        obtain ⟨hf, hnp'⟩ := hnp
        have hne_app : app f v ≠ empty := by
          intro h0
          change y ∈ˢ appList (app f v) vs at hy
          rw [h0, appList_empty] at hy
          exact not_mem_empty y hy
        have hv : v ∈ˢ domSet f := mem_domSet_of_app_ne_empty hf hne_app
        have hq : encSpineY vs y ∈ˢ AppPaths (app f v) n :=
          mem_appPaths_iff.mpr ⟨vs, y, by simpa using hlen, rfl, hnp', hy⟩
        exact ⟨v, hv, encSpineY vs y, hq, rfl⟩

/-- **Set-valued occurrence space** at frame `σ`, position `i`, arity `n`:
all `occEncItem i vs y` with `vs.length = n`, `NoPtPrefix (σ i) vs`, and
`y ∈ˢ appList (σ i) vs`. -/
noncomputable def GraphOccs (σ : Nat → V) (i n : Nat) : V :=
  image (fun p => kpair (vnat i) (kpair (vnat n) p)) (AppPaths (σ i) n) (by fo_def)

theorem mem_graphOccs_iff {σ : Nat → V} {i n : Nat} {o : V} :
    o ∈ˢ GraphOccs σ i n ↔
      ∃ vs y, vs.length = n ∧ o = occEncItem i vs y ∧ NoPtPrefix (σ i) vs ∧ y ∈ˢ appList (σ i) vs := by
  unfold GraphOccs
  rw [mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨vs, y, hlen, rfl, hnp, hy⟩ := mem_appPaths_iff.mp hp
    exact ⟨vs, y, hlen, by unfold occEncItem; rw [hlen], hnp, hy⟩
  · rintro ⟨vs, y, hlen, rfl, hnp, hy⟩
    refine ⟨encSpineY vs y, mem_appPaths_iff.mpr ⟨vs, y, hlen, rfl, hnp, hy⟩, ?_⟩
    unfold occEncItem; rw [hlen]

theorem occEncItem_mem_graphOccs {σ : Nat → V} {i : Nat} {vs : List V} {y : V}
    (hnp : NoPtPrefix (σ i) vs) (hy : y ∈ˢ appList (σ i) vs) :
    occEncItem i vs y ∈ˢ GraphOccs σ i vs.length :=
  mem_graphOccs_iff.mpr ⟨vs, y, rfl, rfl, hnp, hy⟩

/-- Finite union of `GraphOccs σ i n` over a finite list of admissible `(i, n)` pairs. -/
noncomputable def occSpaceQ (σ : Nat → V) : List (Nat × Nat) → V
  | [] => empty
  | p :: qs => binUnion (GraphOccs σ p.1 p.2) (occSpaceQ σ qs)

theorem mem_occSpaceQ_iff {σ : Nat → V} {o : V} :
    ∀ {qs : List (Nat × Nat)}, o ∈ˢ occSpaceQ σ qs ↔ ∃ p ∈ qs, o ∈ˢ GraphOccs σ p.1 p.2
  | [] => by
    unfold occSpaceQ
    exact ⟨fun h => absurd h (not_mem_empty o), fun ⟨_, hp, _⟩ => by cases hp⟩
  | p :: qs => by
    unfold occSpaceQ
    rw [mem_binUnion, mem_occSpaceQ_iff]
    constructor
    · rintro (h | ⟨q, hq, ho⟩)
      · exact ⟨p, by simp, h⟩
      · exact ⟨q, by simp [hq], ho⟩
    · rintro ⟨q, hq, ho⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inl ho
      · exact Or.inr ⟨q, hq, ho⟩

theorem occSpaceQ_congr {σ₁ σ₂ : Nat → V} :
    ∀ {qs : List (Nat × Nat)}, (∀ p ∈ qs, σ₁ p.1 = σ₂ p.1) → occSpaceQ σ₁ qs = occSpaceQ σ₂ qs
  | [], _ => rfl
  | p :: qs, h => by
    unfold occSpaceQ
    have hp := h p (by simp)
    have hrest := occSpaceQ_congr (qs := qs) fun q hq => h q (by simp [hq])
    rw [hrest]
    congr 1
    simp only [GraphOccs]
    exact image_ext (congrArg (fun x => AppPaths x p.2) hp) fun _ _ => rfl

/-- Set-valued occurrence space at a hole list `hs` over a finite list of `(i, n)` pairs. -/
noncomputable def occSpaceQS (hs : List V) (qs : List (Nat × Nat)) : V :=
  occSpaceQ (fun i => hs.getD i empty) qs

theorem mem_occSpaceQS_iff {hs : List V} {qs : List (Nat × Nat)} {o : V} :
    o ∈ˢ occSpaceQS hs qs ↔ ∃ p ∈ qs, o ∈ˢ GraphOccs (fun i => hs.getD i empty) p.1 p.2 :=
  mem_occSpaceQ_iff

/-! ## Items, held predicates, smallness, guards -/

/-- A support item: a member, an index list, a value. -/
abbrev Occ (V : Type u) := Nat × List V × V

/-- **The holes hold the item**: the value lies in the member's hole applied to the list. -/
def HoldsS (hs : List V) (o : Occ V) : Prop := o.2.2 ∈ˢ appList (hs.getD o.1 empty) o.2.1

/-- First-order held item predicate on encoded `e : V` at hole list `hs`. -/
def HoldsEncS (hs : List V) (e : V) : Prop :=
  ∃ i vs y, e = occEncItem i vs y ∧ y ∈ˢ appList (hs.getD i empty) vs

/-- First-order non-`pt` held item predicate on encoded `e : V` at hole list `hs`. -/
def HoldsNonPtS (hs : List V) (e : V) : Prop :=
  ∃ i vs y, e = occEncItem i vs y ∧ NoPtPrefix (hs.getD i empty) vs ∧
    y ∈ˢ appList (hs.getD i empty) vs

/-- The admissible items: at the members and list lengths `Q`. -/
def AdmS (Q : Nat → Nat → Prop) (o : Occ V) : Prop := Q o.1 o.2.1.length

/-- First-order admissible item predicate on encoded `o : V`. -/
def AdmItem (Q : Nat → Nat → Prop) (o : V) : Prop :=
  ∃ i vs y, o = occEncItem i vs y ∧ Q i vs.length

theorem admItem_congrQ {Q Q' : Nat → Nat → Prop} (hQ : ∀ i n, Q i n ↔ Q' i n) {o : V} :
    AdmItem Q o ↔ AdmItem Q' o :=
  ⟨fun ⟨i, vs, y, heq, hq⟩ => ⟨i, vs, y, heq, (hQ i vs.length).mp hq⟩,
   fun ⟨i, vs, y, heq, hq⟩ => ⟨i, vs, y, heq, (hQ i vs.length).mpr hq⟩⟩

theorem occEncItem_mem_occSpaceQS {hs : List V} {Q : Nat → Nat → Prop} {qs : List (Nat × Nat)}
    (hqs : ∀ i n, Q i n ↔ (i, n) ∈ qs) {o : V}
    (hA : AdmItem Q o) (hH : HoldsNonPtS hs o) : o ∈ˢ occSpaceQS hs qs := by
  obtain ⟨i, vs, y, rfl, hq⟩ := hA
  obtain ⟨i', vs', y', heq, hnp, hy⟩ := hH
  obtain ⟨rfl, rfl, rfl⟩ := occEncItem_inj heq
  exact mem_occSpaceQS_iff.mpr ⟨(i, vs.length), (hqs i vs.length).mp hq,
    occEncItem_mem_graphOccs (σ := fun j => hs.getD j empty) hnp hy⟩

/-- Finite listing witness for admissible `(position, arity)` pairs. -/
def FinQ (Q : Nat → Nat → Prop) : Prop :=
  ∃ qs : List (Nat × Nat), ∀ i n, Q i n ↔ (i, n) ∈ qs

theorem FinQ.congr {Q Q' : Nat → Nat → Prop} (hQ : ∀ i n, Q i n ↔ Q' i n)
    (h : FinQ Q) : FinQ Q' := by
  obtain ⟨qs, hqs⟩ := h
  exact ⟨qs, fun i n => (hQ i n).symm.trans (hqs i n)⟩

/-- First-order check that `o` is a valid `(i, n)` item held at `f`. -/
def HoldsAt (f : V) (i n : Nat) (o : V) : Prop :=
  ∃ s, o = kpair (vnat i) (kpair (vnat n) s) ∧ isSpineY s n ∧ lastVal s n ∈ˢ evalSpineY f s n

theorem holdsAt_iff {f : V} {i n : Nat} {o : V} :
    HoldsAt f i n o ↔ ∃ vs y, vs.length = n ∧ o = occEncItem i vs y ∧ y ∈ˢ appList f vs := by
  constructor
  · rintro ⟨s, rfl, hsp, hy⟩
    obtain ⟨vs, y, hlen, rfl⟩ := isSpineY_elim hsp
    rw [← hlen, lastVal_encSpineY, evalSpineY_encSpineY] at hy
    refine ⟨vs, y, hlen, ?_, hy⟩
    unfold occEncItem; rw [hlen]
  · rintro ⟨vs, y, rfl, rfl, hy⟩
    refine ⟨encSpineY vs y, rfl, isSpineY_encSpineY vs y, ?_⟩
    rw [lastVal_encSpineY, evalSpineY_encSpineY]
    exact hy

@[fo_def] theorem DefRel.holdsAt_apply {k : Nat} (i n : Nat) {F O : (Fin k → V) → V}
    (hF : DefFun k F) (hO : DefFun k O) :
    DefRel k fun env => HoldsAt (F env) i n (O env) := by
  unfold HoldsAt; fo_def

/-- Finite disjunction of `HoldsAt` over a concrete list `qs : List (Nat × Nat)`. -/
def HoldsQ (σ : Nat → V) : List (Nat × Nat) → V → Prop
  | [], _ => False
  | p :: qs, o => HoldsAt (σ p.1) p.1 p.2 o ∨ HoldsQ σ qs o

theorem holdsQ_iff {σ : Nat → V} {o : V} :
    ∀ {qs : List (Nat × Nat)},
      HoldsQ σ qs o ↔ AdmItem (fun i n => (i, n) ∈ qs) o ∧ ∃ i vs y, o = occEncItem i vs y ∧ y ∈ˢ appList (σ i) vs
  | [] => by
    unfold HoldsQ AdmItem
    exact ⟨False.elim, fun ⟨⟨_, _, _, _, hm⟩, _⟩ => by cases hm⟩
  | p :: qs => by
    unfold HoldsQ
    rw [holdsAt_iff, holdsQ_iff]
    constructor
    · rintro (⟨vs, y, hlen, rfl, hy⟩ | ⟨⟨i, vs, y, rfl, hq⟩, hH⟩)
      · exact ⟨⟨p.1, vs, y, rfl, by simp [hlen]⟩, ⟨p.1, vs, y, rfl, hy⟩⟩
      · exact ⟨⟨i, vs, y, rfl, by simp [hq]⟩, hH⟩
    · rintro ⟨⟨i, vs, y, rfl, hmem⟩, ⟨i', vs', y', heq, hy⟩⟩
      obtain ⟨rfl, rfl, rfl⟩ := occEncItem_inj heq
      simp only [List.mem_cons] at hmem
      rcases hmem with hEq | hmem
      · obtain ⟨rfl, hlen'⟩ := Prod.mk.inj hEq
        exact Or.inl ⟨vs, y, hlen', rfl, hy⟩
      · exact Or.inr ⟨⟨i, vs, y, rfl, hmem⟩, ⟨i, vs, y, rfl, hy⟩⟩

@[fo_def] theorem DefRel.holdsQ_frame {k : Nat} {σ : (Fin k → V) → Nat → V} {O : (Fin k → V) → V}
    (hσ : DefFrame k σ) (hO : DefFun k O) :
    ∀ qs : List (Nat × Nat), DefRel k fun env => HoldsQ (σ env) qs (O env)
  | [] => by unfold HoldsQ; fo_def
  | p :: qs => by unfold HoldsQ; exact (DefRel.holdsAt_apply p.1 p.2 (hσ.slot p.1) hO).or (DefRel.holdsQ_frame hσ hO qs)

/-- **Small at the level**: a member of `tg w` at a `Type`-valued level; nothing at `0`. -/
def SmallAt (w : Nat) (x : V) : Prop := w ≠ 0 → x ∈ˢ (tg w : V)

theorem SmallAt.pt (w : Nat) : SmallAt w (pt : V) := fun hw =>
  (tg_isGrothendieck hw).transitive (unitSet_mem_tg w) pt_mem_unitSet

theorem SmallAt.zero (x : V) : SmallAt 0 x := fun h => absurd rfl h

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

@[fo_def] theorem DefFun.smallGuard_apply {k : Nat} (w : Nat) {S : (Fin k → V) → V}
    (hS : DefFun k S) : DefFun k fun env => smallGuard w (S env) := by
  fo_def [smallGuard, SmallAt]

/-- The tagged union: `X` under the tag `∅`, `Y` under `{pt}`. -/
noncomputable def tagUnion (X Y : V) : V :=
  binUnion (image (kpair empty) X (by fo_def)) (image (kpair unitSet) Y (by fo_def))

theorem tagUnion_mem {w : Nat} (hw : w ≠ 0) {X Y : V} (hX : X ∈ˢ (tg w : V))
    (hY : Y ∈ˢ (tg w : V)) : tagUnion X Y ∈ˢ (tg w : V) := by
  have hU := tg_isGrothendieck (V := V) hw
  have he : (empty : V) ∈ˢ (tg w : V) := empty_mem_tg w
  have hu : (unitSet : V) ∈ˢ (tg w : V) := unitSet_mem_tg w
  exact hU.binUnion_mem
    (hU.image_mem hX (fun x hx => hU.kpair_mem he (hU.transitive hX hx)) _ (by fo_def))
    (hU.image_mem hY (fun y hy => hU.kpair_mem hu (hU.transitive hY hy)) _ (by fo_def))

@[fo_def] theorem DefFun.tagUnion_apply {k : Nat} {X Y : (Fin k → V) → V}
    (hX : DefFun k X) (hY : DefFun k Y) : DefFun k fun env => tagUnion (X env) (Y env) := by
  unfold tagUnion; fo_def

theorem kpair_empty_mem_tagUnion {X Y b : V} (hb : b ∈ˢ X) : kpair empty b ∈ˢ tagUnion X Y :=
  mem_binUnion.mpr (Or.inl (mem_image.mpr ⟨b, hb, rfl⟩))

theorem kpair_unit_mem_tagUnion {X Y b : V} (hb : b ∈ˢ Y) : kpair unitSet b ∈ˢ tagUnion X Y :=
  mem_binUnion.mpr (Or.inr (mem_image.mpr ⟨b, hb, rfl⟩))

/-! ## Accessibility of a domain along a relation on hole lists -/

/-- A relation between hole lists. -/
abbrev HoleRel (V : Type u) := List V → List V → Prop

/-- **`pt`-stability along holes on hole lists**: when an `appList` spine hits `pt` at `hs`,
`hs'` holds every member of `pt`. -/
def HoleRel.PtHitStable (Q : Nat → Nat → Prop) (R : HoleRel V) : Prop :=
  ∀ hs hs', R hs hs' → ∀ i vs, Q i vs.length → ¬ NoPtPrefix (hs.getD i empty) vs →
    (pt : V) ⊆ˢ appList (hs'.getD i empty) vs

/-- **Accessible along `R` with bound `A`, admissible items `Q`, at the level `w`**: a small
member of the domain at related holes has a set-level support graph `g ∈ˢ piSet B (fun _ => S)`
whose items are indexed by a subset `B ⊆ˢ A hs`, admissible and held with non-`pt` prefixes, and
lies in the domain at every related hole list holding the items. -/
def AccOn (w : Nat) (Q : Nat → Nat → Prop) (R : HoleRel V) (A : List V → V)
    (D : List V → V) : Prop :=
  ∀ hs hs₀, R hs hs₀ → ∀ x, SmallAt w x → x ∈ˢ D hs →
    ∃ (B g : V), B ⊆ˢ A hs ∧
      (∀ b, b ∈ˢ B → ∃ i vs y, app g b = occEncItem i vs y ∧ Q i vs.length ∧
        y ∈ˢ appList (hs.getD i empty) vs ∧ NoPtPrefix (hs.getD i empty) vs) ∧
      (∃ S, g ∈ˢ piSet B (fun _ => S)) ∧
      ∀ hs', R hs hs' → (∀ b, b ∈ˢ B → HoldsEncS hs' (app g b)) → x ∈ˢ D hs'

/-- **The bound is a set of the level** at every hole list of the relation. -/
def SizeOn (w : Nat) (R : HoleRel V) (A : List V → V) : Prop :=
  ∀ hs hs₀, R hs hs₀ → SmallAt w (A hs)

/-- **Point-free holes**: an admissible member, applied at its arity, never holds the point. -/
def PtFreeOn (Q : Nat → Nat → Prop) (R : HoleRel V) : Prop :=
  ∀ hs hs₀, R hs hs₀ → ∀ (t : Nat) (vs : List V), Q t vs.length →
    ¬ (pt : V) ∈ˢ appList (hs.getD t empty) vs

/-! ## Flat telescopes -/

/-- **The value telescope of a flat family of domains** from level `l` at the earlier values
`pre`. -/
noncomputable def teleOfDom (Dom : Nat → List V → List V → V) (hs : List V) :
    Nat → (n : Nat) → List V → ConLeche.SetTheory.Tower.TeleS V n
  | _, 0, _ => .nil
  | l, n + 1, pre => .cons (Dom l pre hs) fun a => teleOfDom Dom hs (l + 1) n (pre ++ [a])

@[fo_def] theorem DefTeleS.teleOfDom {k nH : Nat} {Dom : Nat → List V → List V → V}
    {Hs : (Fin k → V) → List V} (hHs : DefList k nH Hs)
    (hDom : ∀ l (m : Nat) (Pre Hs' : (Fin m → V) → List V),
      DefList m l Pre → DefList m nH Hs' → DefFun m fun env => Dom l (Pre env) (Hs' env)) :
    ∀ (l n : Nat) {Pre : (Fin k → V) → List V}, DefList k l Pre →
      ConLeche.SetTheory.Tower.DefTeleS k n fun env => teleOfDom Dom (Hs env) l n (Pre env)
  | _, 0, _, _ => trivial
  | l, n + 1, Pre, hPre => by
    refine ⟨(hDom l k Pre Hs hPre hHs).congr (fun _ => rfl), ?_⟩
    have hHs' : DefList (k + 1) nH (fun v => Hs (ftail v)) :=
      ⟨fun v => hHs.length (ftail v),
       fun i hi => (hHs.getD i hi).comp fun j => DefFun.proj j.succ⟩
    have hPre' : DefList (k + 1) (l + 1) (fun v => Pre (ftail v) ++ [v 0]) :=
      DefList.append
        ⟨fun v => hPre.length (ftail v),
         fun i hi => (hPre.getD i hi).comp fun j => DefFun.proj j.succ⟩
        (DefList.cons (DefFun.proj 0) DefList.nil)
    exact DefTeleS.teleOfDom hHs' hDom (l + 1) n hPre'

/-- **Every field accessible under the earlier ones**, with its own bound `Af l pre` of the
level, its domain small. -/
def TeleAcc (w : Nat) (Af : Nat → List V → List V → V) (Q : Nat → Nat → Prop)
    (Dom : Nat → List V → List V → V) : Nat → (n : Nat) → List V → HoleRel V → Prop
  | _, 0, _, _ => True
  | l, n + 1, pre, R => AccOn w Q R (Af l pre) (Dom l pre) ∧ SizeOn w R (Af l pre) ∧
      (∀ hs hs₀, R hs hs₀ → SmallAt w (Dom l pre hs)) ∧
      ∀ a, TeleAcc w Af Q Dom (l + 1) n (pre ++ [a])
        (fun hs hs' => R hs hs' ∧ a ∈ˢ Dom l pre hs ∧ a ∈ˢ Dom l pre hs')

/-! ## The telescope's bound -/

/-- **The telescope's bound** (see the module docstring). -/
noncomputable def teleBound (w : Nat) (ord : Nat → Bool) (Af : Nat → List V → List V → V)
    (Dom : Nat → List V → List V → V) (hs : List V) : Nat → Nat → List V → V
  | _, 0, _ => empty
  | l, n + 1, pre =>
      open Classical in
      tagUnion (smallGuard w (Af l pre hs))
        (if ord l = true then
          let S := smallGuard w (Dom l pre hs)
          let G := fun a => teleBound w ord Af Dom hs (l + 1) n (pre ++ [a])
          if hImg : HasImage G S then
            if _hGr : HasGraph S G then sUnion (image G S hImg) else empty
          else empty
        else teleBound w ord Af Dom hs (l + 1) n (pre ++ [empty]))

theorem teleBoundS_mem {w : Nat} (hw : w ≠ 0) (ord : Nat → Bool)
    (Af : Nat → List V → List V → V) (Dom : Nat → List V → List V → V) (hs : List V) :
    ∀ (l n : Nat) (pre : List V), teleBound w ord Af Dom hs l n pre ∈ˢ (tg w : V)
  | _, 0, _ => empty_mem_tg w
  | l, n + 1, pre => by
    unfold teleBound
    refine tagUnion_mem hw (smallGuard_mem hw _) ?_
    split
    · dsimp only
      split
      · rename_i hImg
        split
        · rename_i hGr
          exact (tg_isGrothendieck hw).famUnion_mem (smallGuard_mem hw _)
            (fun a _ => teleBoundS_mem hw ord Af Dom hs (l + 1) n _) hImg hGr
        · exact empty_mem_tg w
      · exact empty_mem_tg w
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

private theorem teleBound_dite_congr {S₁ S₂ : V} {G₁ G₂ : V → V}
    (hS : S₁ = S₂) (hG : ∀ a, G₁ a = G₂ a) :
    (open Classical in
      if hImg : HasImage G₁ S₁ then
        if _hGr : HasGraph S₁ G₁ then sUnion (image G₁ S₁ hImg) else empty
      else empty) =
    (open Classical in
      if hImg : HasImage G₂ S₂ then
        if _hGr : HasGraph S₂ G₂ then sUnion (image G₂ S₂ hImg) else empty
      else empty) := by
  subst hS
  have hImg_iff : HasImage G₁ S₁ ↔ HasImage G₂ S₁ :=
    ⟨fun h => h.congr fun a _ => hG a, fun h => h.congr fun a _ => (hG a).symm⟩
  have hGr_iff : HasGraph S₁ G₁ ↔ HasGraph S₁ G₂ :=
    ⟨fun h => HasImage.congr (fun a _ => congrArg (kpair a) (hG a)) h,
     fun h => HasImage.congr (fun a _ => congrArg (kpair a) (hG a).symm) h⟩
  by_cases hI₁ : HasImage G₁ S₁
  · have hI₂ : HasImage G₂ S₁ := hImg_iff.mp hI₁
    rw [dite_eq_left hI₁, dite_eq_left hI₂]
    by_cases hG₁ : HasGraph S₁ G₁
    · have hG₂ : HasGraph S₁ G₂ := hGr_iff.mp hG₁
      rw [dite_eq_left hG₁, dite_eq_left hG₂]
      exact congrArg sUnion (image_congr fun a _ => hG a)
    · have hG₂ : ¬ HasGraph S₁ G₂ := fun h => hG₁ (hGr_iff.mpr h)
      rw [dite_eq_right hG₁, dite_eq_right hG₂]
  · have hI₂ : ¬ HasImage G₂ S₁ := fun h => hI₁ (hImg_iff.mpr h)
    rw [dite_eq_right hI₁, dite_eq_right hI₂]

/-- **The telescope's bound reads no hole and no non-ordinary slot**, when no field's own bound
does and no ordinary field's domain does. -/
theorem teleBoundS_agr {w : Nat} {ord : Nat → Bool} {Af : Nat → List V → List V → V}
    {Dom : Nat → List V → List V → V}
    (hAf : ∀ l pre pre' hs hs', pre.length = l → TAgr ord pre pre' → Af l pre hs = Af l pre' hs')
    (hF : ∀ l, ord l = true → ∀ pre pre' hs hs', pre.length = l → TAgr ord pre pre' →
      Dom l pre hs = Dom l pre' hs') :
    ∀ (l n : Nat) (pre pre' : List V) (hs hs' : List V), pre.length = l → TAgr ord pre pre' →
      teleBound w ord Af Dom hs l n pre = teleBound w ord Af Dom hs' l n pre'
  | _, 0, _, _, _, _, _, _ => rfl
  | l, n + 1, pre, pre', hs, hs', hl, h => by
    unfold teleBound
    rw [hAf l pre pre' hs hs' hl h]
    congr 1
    split
    · rename_i ho
      exact teleBound_dite_congr
        (by rw [hF l ho pre pre' hs hs' hl h])
        (fun a => teleBoundS_agr hAf hF (l + 1) n _ _ hs hs' (by simp [hl]) (h.snoc fun _ => rfl))
    · exact teleBoundS_agr hAf hF (l + 1) n _ _ hs hs' (by simp [hl]) (h.snoc fun _ => rfl)

@[fo_def] theorem DefFun.teleBound_apply {k w nH : Nat} {ord : Nat → Bool}
    {Af Dom : Nat → List V → List V → V}
    (hAf : ∀ l (m : Nat) (Pre Hs : (Fin m → V) → List V),
      DefList m l Pre → DefList m nH Hs → DefFun m fun env => Af l (Pre env) (Hs env))
    (hDom : ∀ l, ord l = true → ∀ (m : Nat) (Pre Hs : (Fin m → V) → List V),
      DefList m l Pre → DefList m nH Hs → DefFun m fun env => Dom l (Pre env) (Hs env)) :
    ∀ (l n : Nat) {Pre Hs : (Fin k → V) → List V},
      DefList k l Pre → DefList k nH Hs →
      DefFun k fun env => teleBound w ord Af Dom (Hs env) l n (Pre env)
  | _, 0, _, _, _, _ => by unfold teleBound; exact DefFun.empty
  | l, n + 1, Pre, Hs, hPre, hHs => by
    have hAfl : DefFun k fun env => Af l (Pre env) (Hs env) := hAf l k Pre Hs hPre hHs
    by_cases ho : ord l = true
    · have hDoml : DefFun k fun env => Dom l (Pre env) (Hs env) := hDom l ho k Pre Hs hPre hHs
      have hHs' : DefList (k + 1) nH (fun v => Hs (ftail v)) :=
        ⟨fun v => hHs.length (ftail v),
         fun i hi => (hHs.getD i hi).comp fun j => DefFun.proj j.succ⟩
      have hPre' : DefList (k + 1) (l + 1) (fun v => Pre (ftail v) ++ [v 0]) :=
        DefList.append
          ⟨fun v => hPre.length (ftail v),
           fun i hi => (hPre.getD i hi).comp fun j => DefFun.proj j.succ⟩
          (DefList.cons (DefFun.proj 0) DefList.nil)
      have hRec : DefFun (k + 1) fun v =>
          teleBound w ord Af Dom (Hs (ftail v)) (l + 1) n (Pre (ftail v) ++ [v 0]) :=
        DefFun.teleBound_apply hAf hDom (l + 1) n hPre' hHs'
      have hImgAll : ∀ env : Fin k → V,
          HasImage (fun a => teleBound w ord Af Dom (Hs env) (l + 1) n (Pre env ++ [a]))
            (smallGuard w (Dom l (Pre env) (Hs env))) := fun env =>
        hasImage_of_defFun1
          ((hRec.comp (Gs := fun i v => fcons (v 0) env i) fun i => by
            cases i using Fin.cases with
            | zero => exact DefFun.proj 0
            | succ j => exact DefFun.const (env j)).congr fun v => by
            rw [ftail_fcons]; rfl) _
      have hGrAll : ∀ env : Fin k → V,
          HasGraph (smallGuard w (Dom l (Pre env) (Hs env)))
            (fun a => teleBound w ord Af Dom (Hs env) (l + 1) n (Pre env ++ [a])) := fun env =>
        hasGraph_of_defFun1
          ((hRec.comp (Gs := fun i v => fcons (v 0) env i) fun i => by
            cases i using Fin.cases with
            | zero => exact DefFun.proj 0
            | succ j => exact DefFun.const (env j)).congr fun v => by
            rw [ftail_fcons]; rfl)
      refine (by fo_def [hAfl, hDoml, hRec] : DefFun k fun env =>
        tagUnion (smallGuard w (Af l (Pre env) (Hs env)))
          (sUnion (image (fun a => teleBound w ord Af Dom (Hs env) (l + 1) n (Pre env ++ [a]))
            (smallGuard w (Dom l (Pre env) (Hs env))) (hImgAll env)))).congr fun env => ?_
      simp only [teleBound]
      rw [ite_eq_left ho, dite_eq_left (hImgAll env), dite_eq_left (hGrAll env)]
    · have hPre' : DefList k (l + 1) (fun env => Pre env ++ [empty]) :=
        DefList.append hPre (DefList.cons DefFun.empty DefList.nil)
      have hRec : DefFun k fun env =>
          teleBound w ord Af Dom (Hs env) (l + 1) n (Pre env ++ [empty]) :=
        DefFun.teleBound_apply hAf hDom (l + 1) n hPre' hHs
      refine (by fo_def [hAfl, hRec] : DefFun k fun env =>
        tagUnion (smallGuard w (Af l (Pre env) (Hs env)))
          (teleBound w ord Af Dom (Hs env) (l + 1) n (Pre env ++ [empty]))).congr fun env => ?_
      simp only [teleBound]
      rw [ite_eq_right ho]

theorem DefFun.teleBound_fixedHs {k w : Nat} {ord : Nat → Bool}
    {Af Dom : Nat → List V → List V → V} (hs : List V)
    (hAf : ∀ l (m : Nat) (Pre : (Fin m → V) → List V),
      DefList m l Pre → DefFun m fun env => Af l (Pre env) hs)
    (hDom : ∀ l, ord l = true → ∀ (m : Nat) (Pre : (Fin m → V) → List V),
      DefList m l Pre → DefFun m fun env => Dom l (Pre env) hs) :
    ∀ (l n : Nat) {Pre : (Fin k → V) → List V},
      DefList k l Pre → DefFun k fun env => teleBound w ord Af Dom hs l n (Pre env)
  | _, 0, _, _ => by unfold teleBound; exact DefFun.empty
  | l, n + 1, Pre, hPre => by
    have hAfl : DefFun k fun env => Af l (Pre env) hs := hAf l k Pre hPre
    by_cases ho : ord l = true
    · have hDoml : DefFun k fun env => Dom l (Pre env) hs := hDom l ho k Pre hPre
      have hPre' : DefList (k + 1) (l + 1) (fun v => Pre (ftail v) ++ [v 0]) :=
        DefList.append
          ⟨fun v => hPre.length (ftail v),
           fun i hi => (hPre.getD i hi).comp fun j => DefFun.proj j.succ⟩
          (DefList.cons (DefFun.proj 0) DefList.nil)
      have hRec : DefFun (k + 1) fun v =>
          teleBound w ord Af Dom hs (l + 1) n (Pre (ftail v) ++ [v 0]) :=
        DefFun.teleBound_fixedHs hs hAf hDom (l + 1) n hPre'
      have hImgAll : ∀ env : Fin k → V,
          HasImage (fun a => teleBound w ord Af Dom hs (l + 1) n (Pre env ++ [a]))
            (smallGuard w (Dom l (Pre env) hs)) := fun env =>
        hasImage_of_defFun1
          ((hRec.comp (Gs := fun i v => fcons (v 0) env i) fun i => by
            cases i using Fin.cases with
            | zero => exact DefFun.proj 0
            | succ j => exact DefFun.const (env j)).congr fun v => by
            rw [ftail_fcons]; rfl) _
      have hGrAll : ∀ env : Fin k → V,
          HasGraph (smallGuard w (Dom l (Pre env) hs))
            (fun a => teleBound w ord Af Dom hs (l + 1) n (Pre env ++ [a])) := fun env =>
        hasGraph_of_defFun1
          ((hRec.comp (Gs := fun i v => fcons (v 0) env i) fun i => by
            cases i using Fin.cases with
            | zero => exact DefFun.proj 0
            | succ j => exact DefFun.const (env j)).congr fun v => by
            rw [ftail_fcons]; rfl)
      refine (by fo_def [hAfl, hDoml, hRec] : DefFun k fun env =>
        tagUnion (smallGuard w (Af l (Pre env) hs))
          (sUnion (image (fun a => teleBound w ord Af Dom hs (l + 1) n (Pre env ++ [a]))
            (smallGuard w (Dom l (Pre env) hs)) (hImgAll env)))).congr fun env => ?_
      simp only [teleBound]
      rw [ite_eq_left ho, dite_eq_left (hImgAll env), dite_eq_left (hGrAll env)]
    · have hPre' : DefList k (l + 1) (fun env => Pre env ++ [empty]) :=
        DefList.append hPre (DefList.cons DefFun.empty DefList.nil)
      have hRec : DefFun k fun env =>
          teleBound w ord Af Dom hs (l + 1) n (Pre env ++ [empty]) :=
        DefFun.teleBound_fixedHs hs hAf hDom (l + 1) n hPre'
      refine (by fo_def [hAfl, hRec] : DefFun k fun env =>
        tagUnion (smallGuard w (Af l (Pre env) hs))
          (teleBound w ord Af Dom hs (l + 1) n (Pre env ++ [empty]))).congr fun env => ?_
      simp only [teleBound]
      rw [ite_eq_right ho]

/-! ## The support of a fitting field list -/

/-- **A fitting field list's support** (see the module docstring).  The hole list must be
related to itself. -/
theorem teleBoundS_support {w : Nat} {ord : Nat → Bool} {Af : Nat → List V → List V → V}
    {Q : Nat → Nat → Prop} {Dom : Nat → List V → List V → V}
    (hAf : ∀ l pre pre' hs hs', pre.length = l → TAgr ord pre pre' → Af l pre hs = Af l pre' hs')
    (hF : ∀ l, ord l = true → ∀ pre pre' hs hs', pre.length = l → TAgr ord pre pre' →
      Dom l pre hs = Dom l pre' hs')
    (hAf_def : ∀ l hs' (m : Nat) (Pre : (Fin m → V) → List V),
      DefList m l Pre → DefFun m fun env => Af l (Pre env) hs')
    (hDom_def : ∀ l, ord l = true → ∀ hs' (m : Nat) (Pre : (Fin m → V) → List V),
      DefList m l Pre → DefFun m fun env => Dom l (Pre env) hs') :
    ∀ (l n : Nat) (pre : List V) (R : HoleRel V), pre.length = l →
      TeleAcc w Af Q Dom l n pre R → ∀ hs, R hs hs → ∀ fs,
      ConLeche.SetTheory.Tower.FitsS (teleOfDom Dom hs l n pre) fs →
      ∃ (B g : V), B ⊆ˢ teleBound w ord Af Dom hs l n pre ∧
        (∀ b, b ∈ˢ B → ∃ i vs y, app g b = occEncItem i vs y ∧ Q i vs.length ∧
          y ∈ˢ appList (hs.getD i empty) vs ∧ NoPtPrefix (hs.getD i empty) vs) ∧
        (∃ S, g ∈ˢ piSet B (fun _ => S)) ∧
        ∀ hs', R hs hs' → (∀ b, b ∈ˢ B → HoldsEncS hs' (app g b)) →
          ConLeche.SetTheory.Tower.FitsS (teleOfDom Dom hs' l n pre) fs
  | _, 0, _, _, _, _, hs, _, fs, hfit => by
    refine ⟨empty, graph (fun _ => empty) empty, fun b hb => absurd hb (not_mem_empty b),
      fun b hb => absurd hb (not_mem_empty b),
      ⟨empty, graph_mem_piSet fun _ hb => absurd hb (not_mem_empty _)⟩, fun _ _ _ => ?_⟩
    cases fs with
    | nil => trivial
    | cons _ _ => exact hfit.elim
  | l, n + 1, pre, R, hl, hP, hs, hRs, fs, hfit => by
    obtain ⟨hacc, hsz, hdom, hrest⟩ := hP
    cases fs with
    | nil => exact hfit.elim
    | cons a fs =>
    obtain ⟨ha, hfit'⟩ := hfit
    have haw : SmallAt w a := fun hw => (tg_isGrothendieck hw).transitive (hdom hs hs hRs hw) ha
    obtain ⟨B0, g0, hB0, hg0items, ⟨S0, hg0⟩, hs0⟩ := hacc hs hs hRs a haw ha
    have hRa : R hs hs ∧ a ∈ˢ Dom l pre hs ∧ a ∈ˢ Dom l pre hs := ⟨hRs, ha, ha⟩
    obtain ⟨B1, g1, hB1, hg1items, ⟨S1, hg1⟩, hs1⟩ :=
      teleBoundS_support hAf hF hAf_def hDom_def (l + 1) n (pre ++ [a]) _ (by simp [hl])
        (hrest a) hs hRa fs hfit'
    classical
    let B := tagUnion B0 B1
    let g := graph (fun p => if sfst p = empty then app g0 (ssnd p) else app g1 (ssnd p)) B
    let S := binUnion S0 S1
    refine ⟨B, g, ?_, ?_, ⟨S, graph_mem_piSet fun p hp => ?_⟩, ?_⟩
    · intro p hp
      unfold teleBound
      rcases mem_binUnion.mp hp with hp | hp
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
        refine kpair_empty_mem_tagUnion ?_
        rw [smallGuard_eq (hsz hs hs hRs)]
        exact hB0 b hb
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
        refine kpair_unit_mem_tagUnion ?_
        split
        · have hPre1 : DefList 1 (l + 1) (fun v => pre ++ [v 0]) := by
            simpa only [← hl] using DefList.append (DefList.const pre) (DefList.cons (DefFun.proj 0) DefList.nil)
          have hRec : DefFun 1 fun v => teleBound w ord Af Dom hs (l + 1) n (pre ++ [v 0]) :=
            DefFun.teleBound_fixedHs hs (fun l' => hAf_def l' hs) (fun l' ho => hDom_def l' ho hs)
              (l + 1) n hPre1
          have hImg : HasImage (fun x => teleBound w ord Af Dom hs (l + 1) n (pre ++ [x]))
              (smallGuard w (Dom l pre hs)) := hasImage_of_defFun1 hRec _
          have hGr : HasGraph (smallGuard w (Dom l pre hs))
              (fun x => teleBound w ord Af Dom hs (l + 1) n (pre ++ [x])) :=
            hasGraph_of_defFun1 hRec
          rw [dite_eq_left hImg, dite_eq_left hGr]
          refine mem_sUnion.mpr ⟨_, mem_image.mpr ⟨a, ?_, rfl⟩, hB1 b hb⟩
          rw [smallGuard_eq (hdom hs hs hRs)]
          exact ha
        · rename_i ho
          have hagr : TAgr ord (pre ++ [a]) (pre ++ [empty]) :=
            TAgr.snoc ⟨rfl, fun _ _ _ => rfl⟩ fun h => absurd (hl ▸ h) (by simpa using ho)
          rw [← teleBoundS_agr hAf hF (l + 1) n _ _ hs hs (by simp [hl]) hagr]
          exact hB1 b hb
    · intro p hp
      dsimp only [g]
      rw [app_graph hp]
      rcases mem_binUnion.mp hp with hp | hp
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
        simp only [sfst_kpair, ssnd_kpair, ite_true]
        exact hg0items b hb
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
        simp only [sfst_kpair, ssnd_kpair, ite_eq_right (unitSet_ne_empty (V := V))]
        exact hg1items b hb
    · rcases mem_binUnion.mp hp with hp | hp
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
        simp only [sfst_kpair, ssnd_kpair, ite_true]
        exact mem_binUnion.mpr (Or.inl (app_mem_of_mem_piSet hg0 hb))
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
        simp only [sfst_kpair, ssnd_kpair, ite_eq_right (unitSet_ne_empty (V := V))]
        exact mem_binUnion.mpr (Or.inr (app_mem_of_mem_piSet hg1 hb))
    · intro hs' hR' hheld
      have ha' : a ∈ˢ Dom l pre hs' := hs0 hs' hR' fun b hb => by
        have h1 := hheld (kpair empty b) (kpair_empty_mem_tagUnion hb)
        dsimp only [g] at h1
        rwa [app_graph (kpair_empty_mem_tagUnion hb), sfst_kpair, ssnd_kpair, ite_eq_left rfl] at h1
      refine ⟨ha', hs1 hs' ⟨hR', ha, ha'⟩ fun b hb => ?_⟩
      have h1 := hheld (kpair unitSet b) (kpair_unit_mem_tagUnion hb)
      dsimp only [g] at h1
      rwa [app_graph (kpair_unit_mem_tagUnion hb), sfst_kpair, ssnd_kpair,
        ite_eq_right (unitSet_ne_empty (V := V))] at h1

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
