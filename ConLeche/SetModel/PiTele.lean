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
open ConLeche.SetTheory.Tower (TeleS FitsS)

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

end ConLeche.SetModel
