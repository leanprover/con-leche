module

public import ConLeche.SetModel.TupleTower
public import ConLeche.SetModel.Ops

@[expose] public section

/-!
# Iterated dependent functions over a telescope (task NOTERM, the first shared construction)

`piTele T B` and `lamTele T g` are `piV`/`lamV` iterated over a value telescope
`T : TeleS V n` (`SetModel/TupleTower.lean`), with the one fit predicate `FitsS`.  They are
the set-level home of what the tree spells today as `Term`s and re-proves per feature:
`mkPisAV`/`mkLamsAV` (`Semantics/Tower/TowerKit.lean`, ~450 uses), `lamTowerA`,
`holeFam`, and the five fit currencies `FitsS`/`SpineFit`/`TeleFit`/`TeleFitPA`/
`TeleSkipFit` (`_tmp/noterm/RECIPE.md` §5).

The API: the clause equations; typing (`IsTy_piTele`, `piTele_mem_univ` at a telescope of
types in one universe, `TeleIn`); introduction (`lamTele_mem`); elimination along a fit
(`appList_mem`) with the application clauses it meets on the way (`spineOk_of_mem`, at a
telescope of types, `TeleTy`); β along a fit (`appList_lamTele`); congruence on fits
(`piTele_congr`, `lamTele_congr`); and the fit's own algebra (`FitsS_cons`).
-/

namespace ConLeche.SetModel

open SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth fitsS_mem_teleNth TeleEq TeleEq_cons)

universe u

variable {V : Type u} [SetTheory V]

/-- `f v₁ … vₙ` on values. -/
noncomputable def appList (f : V) (as : List V) : V := as.foldl SetTheory.app f

@[simp] theorem appList_nil (f : V) : appList f [] = f := rfl
@[simp] theorem appList_cons (f a : V) (as : List V) :
    appList f (a :: as) = appList (SetTheory.app f a) as := rfl

/-- The dependent function space over a telescope, ending in the family `B` of the values. -/
noncomputable def piTele : {n : Nat} → TeleS V n → (List V → V) → V
  | _, .nil, B => B []
  | _, .cons A T, B => piV A fun a => piTele (T a) fun as => B (a :: as)

/-- The abstraction over a telescope of the body `g` of the values. -/
noncomputable def lamTele : {n : Nat} → TeleS V n → (List V → V) → V
  | _, .nil, g => g []
  | _, .cons A T, g => lamV A fun a => lamTele (T a) fun as => g (a :: as)

/-- Every domain of the telescope is a type, along every fitting prefix. -/
def TeleTy : {n : Nat} → TeleS V n → Prop
  | _, .nil => True
  | _, .cons A T => IsTy A ∧ ∀ a, a ∈ˢ A → TeleTy (T a)

/-- Every domain of the telescope lies in the universe `w`, along every fitting prefix. -/
def TeleIn (w : Nat) : {n : Nat} → TeleS V n → Prop
  | _, .nil => True
  | _, .cons A T => A ∈ˢ (univ w : V) ∧ ∀ a, a ∈ˢ A → TeleIn w (T a)

/-- **The application clauses along a spine**: each step's function applies to its argument. -/
def SpineOk : V → List V → Prop
  | _, [] => True
  | f, a :: as => AppliesTo f a ∧ SpineOk (SetTheory.app f a) as

@[simp] theorem piTele_nil (B : List V → V) : piTele TeleS.nil B = B [] := rfl
theorem piTele_cons {n : Nat} (A : V) (T : V → TeleS V n) (B : List V → V) :
    piTele (.cons A T) B = piV A fun a => piTele (T a) fun as => B (a :: as) := rfl
@[simp] theorem lamTele_nil (g : List V → V) : lamTele TeleS.nil g = g [] := rfl
theorem lamTele_cons {n : Nat} (A : V) (T : V → TeleS V n) (g : List V → V) :
    lamTele (.cons A T) g = lamV A fun a => lamTele (T a) fun as => g (a :: as) := rfl

@[simp] theorem FitsS_nil_nil : FitsS (V := V) TeleS.nil [] := trivial
theorem FitsS_cons {n : Nat} {A : V} {T : V → TeleS V n} {a : V} {as : List V} :
    FitsS (.cons A T) (a :: as) ↔ a ∈ˢ A ∧ FitsS (T a) as := Iff.rfl

theorem TeleTy_cons {n : Nat} {A : V} {T : V → TeleS V n} :
    TeleTy (.cons A T) ↔ IsTy A ∧ ∀ a, a ∈ˢ A → TeleTy (T a) := Iff.rfl
theorem TeleIn_cons {w n : Nat} {A : V} {T : V → TeleS V n} :
    TeleIn w (.cons A T) ↔ A ∈ˢ (univ w : V) ∧ ∀ a, a ∈ˢ A → TeleIn w (T a) := Iff.rfl

omit [SetTheory V] in
/-- The empty telescope is the only one of length `0`. -/
theorem TeleS.eq_nil : ∀ (T : TeleS V 0), T = .nil
  | .nil => rfl

/-- A fit has the telescope's length. -/
theorem FitsS.length : ∀ {n : Nat} {T : TeleS V n} {as : List V}, FitsS T as → as.length = n
  | _, .nil, [], _ => rfl
  | _, .cons _ _, _ :: _, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff]; exact FitsS.length h.2

/-! ## Typing -/

/-- **A telescope's function space is a type** where its codomain is one on the fits. -/
theorem IsTy_piTele : ∀ {n : Nat} (T : TeleS V n) {B : List V → V},
    (∀ as, FitsS T as → IsTy (B as)) → IsTy (piTele T B)
  | _, .nil, _, h => h [] trivial
  | _, .cons _ _, _, _ => IsTy_piV

/-- **Introduction**: body values in the codomain on every fit abstract into the function
space. -/
theorem lamTele_mem : ∀ {n : Nat} (T : TeleS V n) {g B : List V → V},
    (∀ as, FitsS T as → g as ∈ˢ B as) → (∀ as, FitsS T as → IsTy (B as)) →
    lamTele T g ∈ˢ piTele T B
  | _, .nil, _, _, hg, _ => hg [] trivial
  | _, .cons A T, g, B, hg, hB => by
    rw [lamTele_cons, piTele_cons]
    exact lamV_mem (fun a ha => lamTele_mem (T a)
        (fun as h => hg (a :: as) (FitsS_cons.mpr ⟨ha, h⟩))
        (fun as h => hB (a :: as) (FitsS_cons.mpr ⟨ha, h⟩)))
      (fun a ha => IsTy_piTele (T a) fun as h => hB (a :: as) (FitsS_cons.mpr ⟨ha, h⟩))

/-- **Elimination along a fit**: a member of the function space applied to a fitting spine lies
in the codomain at the spine. -/
theorem appList_mem : ∀ {n : Nat} (T : TeleS V n) {B : List V → V} {f : V} {as : List V},
    f ∈ˢ piTele T B → FitsS T as → appList f as ∈ˢ B as
  | _, .nil, _, _, [], hf, _ => hf
  | _, .cons A T, B, f, a :: as, hf, h => by
    obtain ⟨ha, hfit⟩ := FitsS_cons.mp h
    rw [piTele_cons] at hf
    exact appList_mem (T a) (B := fun as => B (a :: as)) (app_mem_piV hf ha) hfit

/-- **The application clauses along a fit**: at a telescope of types, a member of the
function space applies to every fitting spine, step by step. -/
theorem spineOk_of_mem : ∀ {n : Nat} (T : TeleS V n) {B : List V → V} {f : V} {as : List V},
    f ∈ˢ piTele T B → TeleTy T → FitsS T as → SpineOk f as
  | _, .nil, _, _, [], _, _, _ => trivial
  | _, .cons A T, B, f, a :: as, hf, hTT, h => by
    obtain ⟨ha, hfit⟩ := FitsS_cons.mp h
    obtain ⟨hA, hT⟩ := TeleTy_cons.mp hTT
    rw [piTele_cons] at hf
    exact ⟨appliesTo_of_mem_piV hf hA ha,
      spineOk_of_mem (T a) (B := fun as => B (a :: as)) (app_mem_piV hf ha) (hT a ha) hfit⟩

/-- **β along a fit**: the abstraction applied to a fitting spine is the body at it. -/
theorem appList_lamTele : ∀ {n : Nat} (T : TeleS V n) {g : List V → V} {as : List V},
    FitsS T as → appList (lamTele T g) as = g as
  | _, .nil, _, [], _ => rfl
  | _, .cons A T, g, a :: as, h => by
    obtain ⟨ha, hfit⟩ := FitsS_cons.mp h
    rw [lamTele_cons, appList_cons, app_lamV ha]
    exact appList_lamTele (T a) (g := fun as => g (a :: as)) hfit

/-! ## Congruence -/

/-- The function space reads its codomain on the fits only. -/
theorem piTele_congr : ∀ {n : Nat} (T : TeleS V n) {B B' : List V → V},
    (∀ as, FitsS T as → B as = B' as) → piTele T B = piTele T B'
  | _, .nil, _, _, h => h [] trivial
  | _, .cons A T, B, B', h => by
    rw [piTele_cons, piTele_cons]
    exact piV_congr fun a ha => piTele_congr (T a) fun as hf =>
      h (a :: as) (FitsS_cons.mpr ⟨ha, hf⟩)

/-- The abstraction reads its body on the fits only. -/
theorem lamTele_congr : ∀ {n : Nat} (T : TeleS V n) {g g' : List V → V},
    (∀ as, FitsS T as → g as = g' as) → lamTele T g = lamTele T g'
  | _, .nil, _, _, h => h [] trivial
  | _, .cons A T, g, g', h => by
    rw [lamTele_cons, lamTele_cons]
    exact lamV_congr fun a ha => lamTele_congr (T a) fun as hf =>
      h (a :: as) (FitsS_cons.mpr ⟨ha, hf⟩)

/-! ## The universe hierarchy -/

/-- **Formation in the universes**: domains in `univ w`, codomain in `univ v` on the fits;
the function space lies in `univ (imax w v)` (the `imax` rule, iterated: it is stable). -/
theorem piTele_mem_univ {w v : Nat} : ∀ {n : Nat} (T : TeleS V (n + 1)) {B : List V → V},
    TeleIn w T → (∀ as, FitsS T as → B as ∈ˢ (univ v : V)) →
    piTele T B ∈ˢ (univ (if v = 0 then 0 else Nat.max w v) : V)
  | 0, .cons A T, B, hTI, hB => by
    obtain ⟨hA, -⟩ := TeleIn_cons.mp hTI
    rw [piTele_cons]
    refine piV_mem_univ hA fun a ha => ?_
    rw [TeleS.eq_nil (T a), piTele_nil]
    exact hB [a] (FitsS_cons.mpr ⟨ha, by rw [TeleS.eq_nil (T a)]; trivial⟩)
  | n + 1, .cons A T, B, hTI, hB => by
    obtain ⟨hA, hT⟩ := TeleIn_cons.mp hTI
    rw [piTele_cons]
    have h := piV_mem_univ (v := if v = 0 then 0 else Nat.max w v) hA fun a ha =>
      piTele_mem_univ (T a) (hT a ha) (fun as hf => hB (a :: as) (FitsS_cons.mpr ⟨ha, hf⟩))
    by_cases hv : v = 0
    · simpa [hv] using h
    · have hne : Nat.max w v ≠ 0 := fun h0 => hv (Nat.le_zero.mp (h0 ▸ Nat.le_max_right w v))
      have hmm : Nat.max w (Nat.max w v) = Nat.max w v := by
        simp only [Nat.max_def]; split <;> (try split) <;> omega
      simpa [hv, hne, hmm] using h

/-- The domains of a telescope in one universe are types. -/
theorem TeleIn.teleTy {w : Nat} : ∀ {n : Nat} {T : TeleS V n}, TeleIn w T → TeleTy T
  | _, .nil, _ => trivial
  | _, .cons _ _, h =>
    TeleTy_cons.mpr ⟨IsTy_of_mem_univ (TeleIn_cons.mp h).1,
      fun a ha => ((TeleIn_cons.mp h).2 a ha).teleTy⟩

/-- `f v₁ … vₙ` along a concatenation. -/
theorem appList_append (f : V) (as bs : List V) :
    appList f (as ++ bs) = appList (appList f as) bs := by
  simp [appList, List.foldl_append]

/-- The application clauses along a concatenation. -/
theorem SpineOk_append : ∀ (f : V) (as bs : List V),
    SpineOk f (as ++ bs) ↔ SpineOk f as ∧ SpineOk (appList f as) bs
  | _, [], _ => by simp [SpineOk]
  | f, a :: as, bs => by
    rw [List.cons_append]
    show (AppliesTo f a ∧ SpineOk (SetTheory.app f a) (as ++ bs)) ↔
      (AppliesTo f a ∧ SpineOk (SetTheory.app f a) as) ∧ SpineOk (appList f (a :: as)) bs
    rw [SpineOk_append (SetTheory.app f a) as bs, appList_cons]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- **The function space over an append is the nested one.** -/
theorem piTele_append {m : Nat} : ∀ {n : Nat} (T : TeleS V n) (F : List V → TeleS V m)
    (B : List V → V),
    piTele (T.append F) B = piTele T fun as => piTele (F as) fun bs => B (as ++ bs)
  | _, .nil, _, _ => rfl
  | _, .cons A T, F, B => by
    rw [TeleS.append_cons, piTele_cons, piTele_cons]
    congr 1; funext a
    exact piTele_append (T a) (fun as => F (a :: as)) (fun as => B (a :: as))

/-- **The abstraction over an append is the nested one.** -/
theorem lamTele_append {m : Nat} : ∀ {n : Nat} (T : TeleS V n) (F : List V → TeleS V m)
    (g : List V → V),
    lamTele (T.append F) g = lamTele T fun as => lamTele (F as) fun bs => g (as ++ bs)
  | _, .nil, _, _ => rfl
  | _, .cons A T, F, g => by
    rw [TeleS.append_cons, lamTele_cons, lamTele_cons]
    congr 1; funext a
    exact lamTele_append (T a) (fun as => F (a :: as)) (fun as => g (a :: as))

theorem TeleTy_append {m : Nat} : ∀ {n : Nat} (T : TeleS V n) (F : List V → TeleS V m),
    TeleTy (T.append F) ↔ TeleTy T ∧ ∀ as, FitsS T as → TeleTy (F as)
  | _, .nil, F => by simp [TeleS.append, TeleTy]; exact ⟨fun h as has => by
      cases as with | nil => exact h | cons => exact has.elim, fun h => h [] trivial⟩
  | _, .cons A T, F => by
    rw [TeleS.append_cons, TeleTy_cons, TeleTy_cons]
    constructor
    · rintro ⟨hA, hT⟩
      refine ⟨⟨hA, fun a ha => ((TeleTy_append (T a) _).mp (hT a ha)).1⟩, fun as has => ?_⟩
      cases as with
      | nil => exact has.elim
      | cons a as =>
        obtain ⟨ha, has⟩ := FitsS_cons.mp has
        exact ((TeleTy_append (T a) _).mp (hT a ha)).2 as has
    · rintro ⟨⟨hA, hT⟩, hF⟩
      exact ⟨hA, fun a ha => (TeleTy_append (T a) _).mpr
        ⟨hT a ha, fun as has => hF (a :: as) (FitsS_cons.mpr ⟨ha, has⟩)⟩⟩

theorem TeleIn_append {w m : Nat} : ∀ {n : Nat} (T : TeleS V n) (F : List V → TeleS V m),
    TeleIn w (T.append F) ↔ TeleIn w T ∧ ∀ as, FitsS T as → TeleIn w (F as)
  | _, .nil, F => by simp [TeleS.append, TeleIn]; exact ⟨fun h as has => by
      cases as with | nil => exact h | cons => exact has.elim, fun h => h [] trivial⟩
  | _, .cons A T, F => by
    rw [TeleS.append_cons, TeleIn_cons, TeleIn_cons]
    constructor
    · rintro ⟨hA, hT⟩
      refine ⟨⟨hA, fun a ha => ((TeleIn_append (T a) _).mp (hT a ha)).1⟩, fun as has => ?_⟩
      cases as with
      | nil => exact has.elim
      | cons a as =>
        obtain ⟨ha, has⟩ := FitsS_cons.mp has
        exact ((TeleIn_append (T a) _).mp (hT a ha)).2 as has
    · rintro ⟨⟨hA, hT⟩, hF⟩
      exact ⟨hA, fun a ha => (TeleIn_append (T a) _).mpr
        ⟨hT a ha, fun as has => hF (a :: as) (FitsS_cons.mpr ⟨ha, has⟩)⟩⟩

/-! ## Two fits of one telescope of types, compared off the point -/

/-- **Two fits of one telescope of types that agree wherever neither side is the point are
equal**: position by position, under equal earlier values, the two values lie in one type
(`IsTy.eq_of_ne_pt`).  The fragment's `FitsVals_eq_of_cond`. -/
theorem _root_.ConLeche.SetTheory.Tower.FitsS.eq_of_cond : ∀ {n : Nat} {T : TeleS V n} {as bs : List V},
    TeleTy T → FitsS T as → FitsS T bs →
    (∀ p ∈ as.zip bs, p.1 ≠ pt → p.2 ≠ pt → p.1 = p.2) → as = bs
  | _, .nil, [], [], _, _, _, _ => rfl
  | _, .cons A T, a :: as, b :: bs, hT, ha, hb, h => by
    obtain ⟨hA, hT'⟩ := TeleTy_cons.mp hT
    have hab : a = b := hA.eq_of_ne_pt ha.1 hb.1 (h (a, b) List.mem_cons_self)
    subst hab
    rw [ConLeche.SetTheory.Tower.FitsS.eq_of_cond (hT' a ha.1) ha.2 hb.2 fun p hp => h p (List.mem_cons_of_mem _ hp)]

/-- `FitsS.eq_of_cond` positionwise. -/
theorem _root_.ConLeche.SetTheory.Tower.FitsS.eq_of_cond_getD {n : Nat} {T : TeleS V n} {as bs : List V}
    (hT : TeleTy T) (ha : FitsS T as) (hb : FitsS T bs)
    (h : ∀ i, i < n → as.getD i pt ≠ pt → bs.getD i pt ≠ pt → as.getD i pt = bs.getD i pt) :
    as = bs := by
  refine FitsS.eq_of_cond hT ha hb fun p hp => ?_
  obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp
  have hla := ha.length_eq
  have hlb := hb.length_eq
  simp only [List.length_zip] at hi
  have hia : i < as.length := by omega
  have hib : i < bs.length := by omega
  have hp' : p = (as[i], bs[i]) := by rw [← hpi, List.getElem_zip]
  subst hp'
  have := h i (by omega)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia,
    List.getElem?_eq_getElem hib] using this

/-! ## Telescopes that agree along fits -/

/-- **Agreeing telescopes and codomains agreeing on the fits give one function space.** -/
theorem piTele_congr_tele : ∀ {n : Nat} {T T' : TeleS V n} {B B' : List V → V},
    TeleEq T T' → (∀ as, FitsS T as → B as = B' as) → piTele T B = piTele T' B'
  | _, .nil, .nil, _, _, _, h => h [] trivial
  | _, .cons _ T, .cons _ T', B, B', hTT, h => by
    obtain ⟨rfl, hT⟩ := TeleEq_cons.mp hTT
    rw [piTele_cons, piTele_cons]
    exact piV_congr fun a ha => piTele_congr_tele (hT a ha) fun as hf =>
      h (a :: as) (FitsS_cons.mpr ⟨ha, hf⟩)

theorem lamTele_congr_tele : ∀ {n : Nat} {T T' : TeleS V n} {g g' : List V → V},
    TeleEq T T' → (∀ as, FitsS T as → g as = g' as) → lamTele T g = lamTele T' g'
  | _, .nil, .nil, _, _, _, h => h [] trivial
  | _, .cons _ T, .cons _ T', g, g', hTT, h => by
    obtain ⟨rfl, hT⟩ := TeleEq_cons.mp hTT
    rw [lamTele_cons, lamTele_cons]
    exact lamV_congr fun a ha => lamTele_congr_tele (hT a ha) fun as hf =>
      h (a :: as) (FitsS_cons.mpr ⟨ha, hf⟩)

/-! ## η, the empty telescope's space, `Prop` codomains -/

/-- **η along a telescope**: a member of the function space whose codomain is a type on the
fits is the abstraction of its applications. -/
theorem lamTele_eta : ∀ {n : Nat} (T : TeleS V n) {B : List V → V} {f : V},
    f ∈ˢ piTele T B → (∀ as, FitsS T as → IsTy (B as)) → lamTele T (appList f) = f
  | _, .nil, _, _, _, _ => rfl
  | _, .cons A T, B, f, hf, hB => by
    rw [lamTele_cons]
    rw [piTele_cons] at hf
    have hfib : ∀ a, a ∈ˢ A → (lamTele (T a) fun as => appList f (a :: as)) = SetTheory.app f a :=
      fun a ha => lamTele_eta (T a) (B := fun as => B (a :: as)) (app_mem_piV hf ha)
        fun as h => hB (a :: as) (FitsS_cons.mpr ⟨ha, h⟩)
    rw [lamV_congr hfib]
    exact lamV_eta hf fun a ha => IsTy_piTele (T a) fun as h => hB (a :: as) (FitsS_cons.mpr ⟨ha, h⟩)

/-- **A telescope with no fit has the unit function space**: its first domain is empty, or
every fibre over it is again such a space, a truth value. -/
theorem piTele_of_no_fit : ∀ {n : Nat} (T : TeleS V n) {B : List V → V},
    (∀ as, ¬ FitsS T as) → piTele T B = unitSet
  | _, .nil, _, h => absurd trivial (h [])
  | _, .cons A T, B, h => by
    have hB : ∀ a, a ∈ˢ A → piTele (T a) (fun as => B (a :: as)) = unitSet :=
      fun a ha => piTele_of_no_fit (T a) fun as has => h (a :: as) (FitsS_cons.mpr ⟨ha, has⟩)
    rw [piTele_cons, piV_eq_zero fun a ha => by rw [hB a ha]; exact mem_univZero.mpr fun _ h => h,
      piR_zero]
    exact truthVal_eq_unitSet fun a ha => ⟨pt, by rw [hB a ha]; exact pt_mem_unitSet⟩

/-- **A telescope's function space into truth values is a truth value** (impredicativity,
iterated), whatever the domains. -/
theorem piTele_mem_univZero_of : ∀ {n : Nat} (T : TeleS V n) {B : List V → V},
    (∀ as, FitsS T as → B as ∈ˢ (univZero : V)) → piTele T B ∈ˢ (univZero : V)
  | _, .nil, _, h => h [] trivial
  | _, .cons A T, B, h => by
    rw [piTele_cons, piV_eq_zero fun a ha => piTele_mem_univZero_of (T a) fun as has =>
      h (a :: as) (FitsS_cons.mpr ⟨ha, has⟩)]
    exact piR_zero_mem_univZero

/-- **The point is a member of a telescope's function space of types** exactly when it is a
member of the codomain at every fit. -/
theorem pt_mem_piTele_iff : ∀ {n : Nat} (T : TeleS V n) {B : List V → V},
    (∀ as, FitsS T as → IsTy (B as)) →
    ((pt : V) ∈ˢ piTele T B ↔ ∀ as, FitsS T as → (pt : V) ∈ˢ B as)
  | _, .nil, B, _ => ⟨fun h as has => by cases as with
      | nil => exact h | cons => exact has.elim, fun h => h [] trivial⟩
  | _, .cons A T, B, hB => by
    rw [piTele_cons, pt_mem_piV_iff fun a ha =>
      IsTy_piTele (T a) fun as has => hB (a :: as) (FitsS_cons.mpr ⟨ha, has⟩)]
    constructor
    · intro h as has
      cases as with
      | nil => exact has.elim
      | cons a as =>
        obtain ⟨ha, has⟩ := FitsS_cons.mp has
        exact ((pt_mem_piTele_iff (T a) fun bs hbs => hB (a :: bs) (FitsS_cons.mpr ⟨ha, hbs⟩)).mp
          (h a ha)) as has
    · intro h a ha
      exact (pt_mem_piTele_iff (T a) fun bs hbs => hB (a :: bs) (FitsS_cons.mpr ⟨ha, hbs⟩)).mpr
        fun bs hbs => h (a :: bs) (FitsS_cons.mpr ⟨ha, hbs⟩)

/-- **Monotonicity**: a function space over a telescope grows with codomains of types. -/
theorem piTele_subset_mono : ∀ {n : Nat} (T : TeleS V n) {B B' : List V → V},
    (∀ as, FitsS T as → B as ⊆ˢ B' as) → (∀ as, FitsS T as → IsTy (B as)) →
    (∀ as, FitsS T as → IsTy (B' as)) → piTele T B ⊆ˢ piTele T B'
  | _, .nil, _, _, h, _, _ => h [] trivial
  | _, .cons A T, B, B', h, hB, hB' => by
    rw [piTele_cons, piTele_cons]
    refine piV_subset_mono (fun a ha => piTele_subset_mono (T a)
      (fun as has => h (a :: as) (FitsS_cons.mpr ⟨ha, has⟩))
      (fun as has => hB (a :: as) (FitsS_cons.mpr ⟨ha, has⟩))
      (fun as has => hB' (a :: as) (FitsS_cons.mpr ⟨ha, has⟩)))
      (fun a ha => IsTy_piTele (T a) fun as has => hB (a :: as) (FitsS_cons.mpr ⟨ha, has⟩))
      (fun a ha => IsTy_piTele (T a) fun as has => hB' (a :: as) (FitsS_cons.mpr ⟨ha, has⟩))

/-- **Transport of a member along codomains that are types** (`mem_piV_of_app`, iterated). -/
theorem mem_piTele_of_app : ∀ {n : Nat} (T : TeleS V n) {B₀ B : List V → V} {f : V},
    f ∈ˢ piTele T B₀ → (∀ as, FitsS T as → IsTy (B₀ as)) → (∀ as, FitsS T as → IsTy (B as)) →
    (∀ as, FitsS T as → appList f as ∈ˢ B as) → f ∈ˢ piTele T B
  | _, .nil, _, _, _, _, _, _, h => h [] trivial
  | _, .cons A T, B₀, B, f, hf, hB₀, hB, h => by
    rw [piTele_cons] at hf ⊢
    refine mem_piV_of_app hf
      (fun a ha => IsTy_piTele (T a) fun as has => hB₀ (a :: as) (FitsS_cons.mpr ⟨ha, has⟩))
      (fun a ha => IsTy_piTele (T a) fun as has => hB (a :: as) (FitsS_cons.mpr ⟨ha, has⟩))
      fun a ha => mem_piTele_of_app (T a) (app_mem_piV hf ha)
        (fun as has => hB₀ (a :: as) (FitsS_cons.mpr ⟨ha, has⟩))
        (fun as has => hB (a :: as) (FitsS_cons.mpr ⟨ha, has⟩))
        fun as has => h (a :: as) (FitsS_cons.mpr ⟨ha, has⟩)

/-- **A telescope in a universe is bounded** there (`TeleIn` and `BoundS` are one predicate;
task NOTERM, L5 Block). -/
theorem TeleIn.boundS {w : Nat} : ∀ {n : Nat} {T : TeleS V n}, TeleIn w T →
    ConLeche.SetTheory.Tower.BoundS w T
  | _, .nil, _ => trivial
  | _, .cons _ _, h => ⟨h.1, fun a ha => TeleIn.boundS (h.2 a ha)⟩

/-- **Extensionality along a telescope**: two members of one function space whose codomain is a
type on the fits, agreeing on every fit, are equal (task NOTERM, L5 Block; the old
`eq_of_mem_mkPisAV_pos`). -/
theorem eq_of_mem_piTele {n : Nat} (T : TeleS V n) {B : List V → V} {f g : V}
    (hf : f ∈ˢ piTele T B) (hg : g ∈ˢ piTele T B) (hB : ∀ as, FitsS T as → IsTy (B as))
    (h : ∀ as, FitsS T as → appList f as = appList g as) : f = g := by
  rw [← lamTele_eta T hf hB, ← lamTele_eta T hg hB]
  exact lamTele_congr T h

/-! ## An abstraction off its fits (task NOTERM, L5 Block; the old `holeFam_foldl_*`) -/

theorem appList_pt : ∀ (vs : List V), appList (pt : V) vs = pt
  | [] => rfl
  | v :: vs => by rw [appList_cons, app_pt]; exact appList_pt vs

theorem appList_empty : ∀ (vs : List V), appList (empty : V) vs = empty
  | [] => rfl
  | v :: vs => by rw [appList_cons, app_empty]; exact appList_empty vs

/-- **An abstraction applied to a list of its arity** computes at a fit and is junk otherwise:
`∅` where a graph is applied off its domain, the point where a level is. -/
theorem appList_lamTele_full : ∀ {n : Nat} (T : TeleS V n) (g : List V → V) {vs : List V},
    vs.length = n →
      (FitsS T vs ∧ appList (lamTele T g) vs = g vs) ∨
        (¬ FitsS T vs ∧ (appList (lamTele T g) vs = empty ∨ appList (lamTele T g) vs = pt))
  | _, .nil, _, [], _ => Or.inl ⟨trivial, rfl⟩
  | _, .nil, _, _ :: _, h => by simp at h
  | _, .cons _ _, _, [], h => by simp at h
  | _, .cons A T, g, a :: vs, h => by
    rw [lamTele_cons, appList_cons]
    by_cases ha : a ∈ˢ A
    · rw [app_lamV ha]
      rcases appList_lamTele_full (T a) (fun as => g (a :: as)) (vs := vs) (by simpa using h) with
        ⟨hf, he⟩ | ⟨hn, he⟩
      · exact Or.inl ⟨FitsS_cons.mpr ⟨ha, hf⟩, he⟩
      · exact Or.inr ⟨fun hf => hn (FitsS_cons.mp hf).2, he⟩
    · refine Or.inr ⟨fun hf => ha (FitsS_cons.mp hf).1, ?_⟩
      by_cases hp : lamV A (fun x => lamTele (T x) fun as => g (x :: as)) = pt
      · rw [hp, app_pt]; exact Or.inr (appList_pt vs)
      · rw [lamV_eq_graph hp, app_graph_of_not_mem ha]; exact Or.inl (appList_empty vs)

/-- **Where an abstraction is the point**: with bodies never the point on the fits, an
abstraction is the point exactly when no list fits — alike for any two such bodies. -/
theorem lamTele_eq_pt_iff : ∀ {n : Nat} (T : TeleS V n) {g g' : List V → V},
    (∀ vs, FitsS T vs → g vs ≠ pt) → (∀ vs, FitsS T vs → g' vs ≠ pt) →
    (lamTele T g = pt ↔ lamTele T g' = pt)
  | _, .nil, _, _, hg, hg' => ⟨fun h => absurd h (hg [] trivial), fun h => absurd h (hg' [] trivial)⟩
  | _, .cons A T, g, g', hg, hg' => by
    rw [lamTele_cons, lamTele_cons]
    have key : ∀ x, x ∈ˢ A → ((lamTele (T x) fun as => g (x :: as)) = pt ↔
        (lamTele (T x) fun as => g' (x :: as)) = pt) := fun x hx =>
      lamTele_eq_pt_iff (T x) (fun vs hvs => hg (x :: vs) (FitsS_cons.mpr ⟨hx, hvs⟩))
        (fun vs hvs => hg' (x :: vs) (FitsS_cons.mpr ⟨hx, hvs⟩))
    constructor
    · intro h
      refine lamV_eq_pt fun x hx => (key x hx).mp ?_
      exact Classical.byContradiction fun hne => lamV_ne_pt_of hx hne h
    · intro h
      refine lamV_eq_pt fun x hx => (key x hx).mpr ?_
      exact Classical.byContradiction fun hne => lamV_ne_pt_of hx hne h

/-- **Off a fit an abstraction's value does not depend on its bodies** (as long as they are
never the point on the fits). -/
theorem appList_lamTele_nofit : ∀ {n : Nat} (T : TeleS V n) {g g' : List V → V} {vs : List V},
    (∀ vs, FitsS T vs → g vs ≠ pt) → (∀ vs, FitsS T vs → g' vs ≠ pt) →
    vs.length = n → ¬ FitsS T vs → appList (lamTele T g) vs = appList (lamTele T g') vs
  | _, .nil, _, _, [], _, _, _, hn => absurd trivial hn
  | _, .nil, _, _, _ :: _, _, _, h, _ => by simp at h
  | _, .cons _ _, _, _, [], _, _, h, _ => by simp at h
  | _, .cons A T, g, g', a :: vs, hg, hg', hlen, hn => by
    have hpt := lamTele_eq_pt_iff (.cons A T) hg hg'
    rw [lamTele_cons, lamTele_cons] at hpt ⊢
    rw [appList_cons, appList_cons]
    by_cases ha : a ∈ˢ A
    · rw [app_lamV ha, app_lamV ha]
      exact appList_lamTele_nofit (T a) (fun ws hws => hg (a :: ws) (FitsS_cons.mpr ⟨ha, hws⟩))
        (fun ws hws => hg' (a :: ws) (FitsS_cons.mpr ⟨ha, hws⟩)) (by simpa using hlen)
        fun h => hn (FitsS_cons.mpr ⟨ha, h⟩)
    · by_cases hp : lamV A (fun x => lamTele (T x) fun as => g (x :: as)) = pt
      · rw [hp, hpt.mp hp, app_pt]
      · have hp' := fun h => hp (hpt.mpr h)
        rw [lamV_eq_graph hp, lamV_eq_graph hp', app_graph_of_not_mem ha,
          app_graph_of_not_mem ha]

/-- **An abstraction whose bodies are the point on the fits is the point** (task NOTERM, L5
Struct: a `Prop`-valued constructor's leaf). -/
theorem lamTele_eq_pt_of : ∀ {n : Nat} (T : TeleS V n) {g : List V → V},
    (∀ vs, FitsS T vs → g vs = pt) → lamTele T g = pt
  | _, .nil, _, h => h [] trivial
  | _, .cons _ T, g, h => by
    rw [lamTele_cons]
    exact lamV_eq_pt fun x hx =>
      lamTele_eq_pt_of (T x) fun vs hvs => h (x :: vs) (FitsS_cons.mpr ⟨hx, hvs⟩)

/-- An abstraction over a telescope of length `0` is its body at the empty list. -/
theorem lamTele_of_len_zero : ∀ {n : Nat} (T : TeleS V n) (g : List V → V), n = 0 →
    lamTele T g = g []
  | _, .nil, _, _ => rfl
  | _, .cons _ _, _, h => absurd h (Nat.succ_ne_zero _)

/-- The empty list fits a telescope of length `0`. -/
theorem FitsS_nil_of_len_zero : ∀ {n : Nat} (T : TeleS V n), n = 0 → FitsS T []
  | _, .nil, _ => trivial
  | _, .cons _ _, h => absurd h (Nat.succ_ne_zero _)

/-- **A spine applying a member of a telescope function space, to a value off the point, fits the
telescope** (task NOTERM, L5 Cont: the old `spineFit_of_wellDenoted_mkAppN_pi`): at every step
the function is no point (the point applies to the point), so it is a graph over the domain and
the argument lies in it. -/
theorem fitsS_of_spineOk : ∀ {n : Nat} {T : TeleS V n} {B : List V → V} {f : V} {as : List V},
    f ∈ˢ piTele T B → SpineOk f as → appList f as ≠ pt → as.length = n → FitsS T as
  | _, .nil, _, _, [], _, _, _, _ => trivial
  | _, .nil, _, _, _ :: _, _, _, _, h => by simp at h
  | _, .cons _ _, _, _, [], _, _, _, h => by simp at h
  | _, .cons A T, B, f, a :: as, hf, ⟨hap, hsp⟩, hne, hl => by
    rw [piTele_cons] at hf
    have hfp : f ≠ pt := fun h => hne (by rw [h, appList_cons, app_pt, appList_pt])
    have ha : a ∈ˢ A := hap.mem (mem_piSet_of_mem_piV hf hfp)
    refine FitsS_cons.mpr ⟨ha, fitsS_of_spineOk (app_mem_piV hf ha) hsp ?_ (by simpa using hl)⟩
    rwa [appList_cons] at hne

end ConLeche.SetModel
