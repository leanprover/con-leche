module

public import ConLeche.Model.Env.LawsS

public section

/-!
# Telescope bounds from sort rows, on values (task NOTERM, L5 Sum/Fix)

The value half of `Model/Inductives/FixKit.lean`'s `idxOk_of` and `teleBound_walk` and of
`SumKit.lean`'s `FieldsBoundSrc`/`fieldsBoundSrc_of_frame`.  The old walks opened the stored
telescope binder by binder, read each domain at the frame of the earlier ones (`Sat`) and
graded it by the sort claim (`ClaimsAt.sortRow`).  On values a telescope is `evalTele`, and the
claims' contribution is one **row** per binder: the domain read under every fit of the earlier
binders lies in a universe (the form of `TowerRowsAtS`).  From the rows:

* **the telescope is small** (`teleIn_evalTele_of_rows`, `TeleIn`): the former's index
  telescope in the index-tuple universe `idxUnivS` (the join of the index sorts, the old
  `idxUniv`; `TeleIn.mono` crosses the join), a constructor's fields in the block's universe
  (the clause's `fieldsOk`);
* **the unsourced fields are proofs** (`fieldsSrcS_evalTele_of_rows`, `FieldsSrcS`): at a large
  eliminating `Prop` family every field that is not literally an index lies in `univ 0` (the
  old `CtorDataI.srcProp`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Expr Name Level)

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}

/-! ## The universe join -/

/-- The index-tuple universe: the join of the index binders' sorts (`FixKit`'s `idxUniv`). -/
@[expose] def idxUnivS (ψ : Name → Nat) (isorts : List Level) : Nat :=
  (isorts.map (Level.eval ψ)).foldl max 0

theorem le_foldl_max' : ∀ (l : List Nat) (a x : Nat), x ∈ l ∨ x ≤ a → x ≤ l.foldl max a
  | [], _, _, h => h.resolve_left (by simp)
  | y :: l, a, x, h => by
    simp only [List.foldl_cons]
    refine le_foldl_max' l (max a y) x ?_
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (Nat.le_max_right a x)
      · exact Or.inl h
    · exact Or.inr (Nat.le_trans h (Nat.le_max_left a y))

theorem le_idxUnivS {ψ : Name → Nat} {isorts : List Level} {s : Level} (h : s ∈ isorts) :
    s.eval ψ ≤ idxUnivS ψ isorts :=
  le_foldl_max' _ 0 _ (Or.inl (List.mem_map.mpr ⟨s, h, rfl⟩))

/-- A telescope small in a universe is small in every larger one. -/
theorem TeleIn.mono {w₁ w₂ : Nat} (h : w₁ ≤ w₂) :
    ∀ {n : Nat} {T : TeleS V n}, TeleIn w₁ T → TeleIn w₂ T
  | _, .nil, _ => trivial
  | _, .cons _ _, hT => ⟨univ_mono h _ hT.1, fun a ha => TeleIn.mono h (hT.2 a ha)⟩

/-! ## The walk -/

theorem piDom_zero_forallE (A B : Expr) : piDom 0 (.forallE A B) = A := rfl
theorem piDom_succ_forallE (k : Nat) (A B : Expr) : piDom (k + 1) (.forallE A B) = piDom k B :=
  rfl

/-- **A telescope whose every domain lies in `univ u` along the fits is small.** -/
theorem teleIn_evalTele_of_rows {u : Nat} : ∀ (n : Nat) {ρ : Nat → V} {e : Expr},
    (e.stripPis n).isSome = true →
    (∀ k, k < n → ∀ zs : List V, FitsS (evalTele M φ σ k ρ e) zs →
      eval M φ σ (pushList zs ρ) (piDom k e) ∈ˢ (univ u : V)) →
    TeleIn u (evalTele M φ σ n ρ e)
  | 0, _, _, _, _ => trivial
  | n + 1, ρ, .forallE A B, hs, hrow => by
    simp only [ConLeche.Expr.stripPis, Option.isSome_map] at hs
    refine ⟨hrow 0 (by omega) [] trivial, fun a ha => ?_⟩
    exact teleIn_evalTele_of_rows n hs fun k hk zs hzs =>
      hrow (k + 1) (by omega) (a :: zs) ⟨ha, hzs⟩
  | _ + 1, _, .bvar _, hs, _ | _ + 1, _, .fvar _ _, hs, _ | _ + 1, _, .sort _, hs, _
  | _ + 1, _, .const _ _, hs, _ | _ + 1, _, .app _ _, hs, _ | _ + 1, _, .lam _ _, hs, _
  | _ + 1, _, .letE _ _ _, hs, _ | _ + 1, _, .lit _, hs, _ | _ + 1, _, .proj _ _ _, hs, _ => by
    simp [ConLeche.Expr.stripPis] at hs

/-- **Rows at varying sorts bounded by `u`** give a telescope small in `univ u` (the index
telescope in `idxUnivS`, the fields in the block's universe). -/
theorem teleIn_evalTele_of_sortRows {u : Nat} (n : Nat) {ρ : Nat → V} {e : Expr}
    (hs : (e.stripPis n).isSome = true) (s : Nat → Nat) (hs_le : ∀ k, k < n → s k ≤ u)
    (hrow : ∀ k, k < n → ∀ zs : List V, FitsS (evalTele M φ σ k ρ e) zs →
      eval M φ σ (pushList zs ρ) (piDom k e) ∈ˢ (univ (s k) : V)) :
    TeleIn u (evalTele M φ σ n ρ e) :=
  teleIn_evalTele_of_rows n hs fun k hk zs hzs => univ_mono (hs_le k hk) _ (hrow k hk zs hzs)

/-! ## The sourced fields -/

/-- **The unsourced fields are proofs** (`FieldsBoundSrc`): along every fit, a domain whose
source is `none` (no index it literally is) lies in `univ 0`. -/
@[expose] def FieldsSrcS : {n : Nat} → TeleS V n → List (Option Nat) → Prop
  | _, .nil, _ => True
  | _, .cons _ _, [] => True
  | _, .cons A B, s :: ss => (s = none → A ∈ˢ (univ 0 : V)) ∧ ∀ a, a ∈ˢ A → FieldsSrcS (B a) ss

/-- **The sourced-field bound from rows.** -/
theorem fieldsSrcS_evalTele_of_rows : ∀ (n : Nat) {ρ : Nat → V} {e : Expr}
    (srcs : List (Option Nat)), (e.stripPis n).isSome = true →
    (∀ k, k < n → srcs[k]? = some none → ∀ zs : List V, FitsS (evalTele M φ σ k ρ e) zs →
      eval M φ σ (pushList zs ρ) (piDom k e) ∈ˢ (univ 0 : V)) →
    FieldsSrcS (evalTele M φ σ n ρ e) srcs
  | 0, _, _, _, _, _ => trivial
  | n + 1, ρ, .forallE A B, [], hs, _ => trivial
  | n + 1, ρ, .forallE A B, s :: ss, hs, hrow => by
    simp only [ConLeche.Expr.stripPis, Option.isSome_map] at hs
    refine ⟨fun h => hrow 0 (by omega) (by simp [h]) [] trivial, fun a ha => ?_⟩
    exact fieldsSrcS_evalTele_of_rows n ss hs fun k hk hk' zs hzs =>
      hrow (k + 1) (by omega) (by simpa using hk') (a :: zs) ⟨ha, hzs⟩
  | _ + 1, _, .bvar _, _, hs, _ | _ + 1, _, .fvar _ _, _, hs, _ | _ + 1, _, .sort _, _, hs, _
  | _ + 1, _, .const _ _, _, hs, _ | _ + 1, _, .app _ _, _, hs, _ | _ + 1, _, .lam _ _, _, hs, _
  | _ + 1, _, .letE _ _ _, _, hs, _ | _ + 1, _, .lit _, _, hs, _
  | _ + 1, _, .proj _ _ _, _, hs, _ => by
    simp [ConLeche.Expr.stripPis] at hs

/-- A sourced-field bound is a statement about the fits only: it crosses an equal telescope. -/
theorem FieldsSrcS.of_teleEq : ∀ {n : Nat} {T T' : TeleS V n} {srcs : List (Option Nat)},
    ConLeche.SetTheory.Tower.TeleEq T T' → FieldsSrcS T srcs → FieldsSrcS T' srcs
  | _, .nil, .nil, _, _, _ => trivial
  | _, .cons _ _, .cons _ _, [], _, _ => trivial
  | _, .cons _ _, .cons _ _, _ :: _, he, h => by
    obtain ⟨hA, hB⟩ := ConLeche.SetTheory.Tower.TeleEq_cons.mp he
    subst hA
    exact ⟨h.1, fun a ha => FieldsSrcS.of_teleEq (hB a ha) (h.2 a ha)⟩

end ConLeche.Model
