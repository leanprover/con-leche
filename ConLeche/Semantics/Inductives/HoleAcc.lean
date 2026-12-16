module

public import ConLeche.SetModel.TeleAcc
public import ConLeche.Semantics.Eval
import ConLeche.SetModel.DefTactic

@[expose] public section

/-!
# Monotonicity and accessibility in the holes, on values (task NOTERM, L5 Nest)

The value form of `Semantics/Inductives/{HoleMono, HoleAcc}.lean`.  There a reading was a
`Term` interpreted at a de Bruijn frame, and a binder shifted every frame position.  Here:

* a **frame** is a free-variable valuation `σ : Nat → V`, indexed by LEVEL (the positivity walk
  opens every binder at a free variable, so the parameters, the holes, the container frames'
  holes and the walked fields each keep one level);
* a **reading** is a function of the frame, `a : (Nat → V) → V` (at a walked `Expr` `e`:
  `fun σ => eval M φ σ ρ₀ e`, `NestPosAcc.lean`);
* **under a binder** opened at level `d` the frames are `setF σ d x` (`FrameRel.under`,
  `FrameRel.underBoth`), so no position shifts: the admissible items stay the same set
  (`shiftQ`, `Occ.down`, `holds_cons_down` and `liftM` go), a relation agreeing off the holes
  agrees off the same holes one binder down, and a bound reading some positions reads the same
  positions plus the bound one (`InvOnF.pi`);
* a **Π** reads `piF d D B σ = piV (D σ) fun x => B (setF σ d x)`, `B` the reading of the body
  opened at level `d` (`eval_open`); a **hole application** reads `holeAppF h es σ = appList
  (σ h) (es.map (fun e => e σ))`.

| case | monotone | accessible | bound | the point |
|---|---|---|---|---|
| a hole-free reading | `ConstOnF.monoOnF` | `ConstOnF.accOnF` | `∅` | `ConstOnF.ptOnF` |
| the `whnf` step | `MonoOnF.of_eqOn` | `AccOnF.of_eqOn` | the reduct's | `PtOnF.of_eqOn` |
| Π, hole-free domain | `MonoOnF.pi` | `AccOnF.pi` | `piBoundF` | `PtOnF.pi` |
| a hole at hole-free arguments | `MonoOnF.holeApp` | `AccOnF.holeApp` | `{pt}` | `PtOnF.holeApp` |

Supports in `AccOnF` are set-level graphs `g ∈ˢ piSet B (fun _ => S)` encoding `(i, vs, y)` via
`occEncItem`, and `AccOnF.pi` uses first-order `piSet_choose` Skolemization over `FrameRel.Def`,
`FinQ`, and `DefBound`.
-/

namespace ConLeche.Sem

open SetTheory ConLeche.SetModel

universe u

variable {V : Type u} [SetTheory V]

/-! ## Frame patching and definable bounds -/

/-- Replace the first `d` slots of `tail` with `xs : Fin d → V`. -/
def patch (d : Nat) (xs : Fin d → V) (tail : Nat → V) : Nat → V :=
  fun l => if h : l < d then xs ⟨l, h⟩ else tail l

/-- Prepend `n` slots `xs : Fin n → V` before `ρ` (shifting `ρ` up by `n`). -/
def prepend {n : Nat} (xs : Fin n → V) (ρ : Nat → V) : Nat → V :=
  fun i => if h : i < n then xs ⟨i, h⟩ else ρ (i - n)

omit [SetTheory V] in
theorem patch_self (d : Nat) (σ : Nat → V) :
    patch d (fun i : Fin d => σ i.val) σ = σ := by
  funext l
  by_cases hl : l < d
  · simp [patch, hl]
  · simp [patch, hl]

omit [SetTheory V] in
theorem setF_patch_self (dep d : Nat) (σ : Nat → V) (x : V) :
    setF σ d x =
      patch (max dep (d + 1))
        (fun i : Fin (max dep (d + 1)) => if i.val = d then x else σ i.val) σ := by
  funext l
  by_cases hld : l = d
  · rw [hld]
    have hlt : d < max dep (d + 1) := by omega
    simp [setF, patch, hlt]
  · by_cases hl : l < max dep (d + 1)
    · simp [setF, patch, hld, hl]
    · simp [setF, patch, hld, hl]

omit [SetTheory V] in
theorem setF_patch (dep d : Nat) (xs : Fin dep → V) (σ : Nat → V) (x : V) :
    setF (patch dep xs σ) d x =
      patch (max dep (d + 1))
        (fun i : Fin (max dep (d + 1)) =>
          if i.val = d then x else if h : i.val < dep then xs ⟨i.val, h⟩ else σ i.val)
        σ := by
  funext l
  by_cases hld : l = d
  · rw [hld]
    have hlt : d < max dep (d + 1) := by omega
    simp [setF, patch, hlt]
  · by_cases hlM : l < max dep (d + 1)
    · simp [setF, patch, hld, hlM]
    · have hldep : ¬ l < dep := by omega
      simp [setF, patch, hld, hlM, hldep]

/-- **Definable bound** at depth `d`: `xs ↦ A (patch d xs tail)` is `DefFun d` for every
`tail : Nat → V`. -/
def DefBound (d : Nat) (A : (Nat → V) → V) : Prop :=
  ∀ tail : Nat → V, DefFun d fun xs => A (patch d xs tail)

theorem DefBound.const (d : Nat) (c : V) : DefBound d (fun _ => c) :=
  fun _ => DefFun.const c

theorem DefBound.mono {d1 d2 : Nat} {A : (Nat → V) → V}
    (hle : d1 ≤ d2) (hA : DefBound d2 A) : DefBound d1 A := by
  intro tail
  let Gs : Fin d2 → (Fin d1 → V) → V := fun j xs =>
    if hj : j.val < d1 then xs ⟨j.val, hj⟩ else tail j.val
  have hGs : ∀ j, DefFun d1 (Gs j) := fun j => by
    dsimp only [Gs]; split; exact DefFun.proj _; exact DefFun.const _
  refine ((hA tail).comp hGs).congr fun xs => ?_
  congr 1; funext i
  by_cases hi1 : i < d1
  · simp [patch, hi1, Nat.lt_of_lt_of_le hi1 hle, Gs]
  · by_cases hi2 : i < d2
    · simp [patch, hi1, hi2, Gs]
    · simp [patch, hi1, hi2]

theorem DefBound.defFun1_setF {dep : Nat} {A : (Nat → V) → V} (hA : DefBound dep A)
    (σ : Nat → V) {d : Nat} (hd : d < dep) : DefFun 1 fun v => A (setF σ d (v 0)) := by
  let Gs : Fin dep → (Fin 1 → V) → V := fun j v =>
    if j.val = d then v 0 else σ j.val
  have hGs : ∀ j, DefFun 1 (Gs j) := fun j => by
    dsimp only [Gs]; split; exact DefFun.proj 0; exact DefFun.const _
  refine ((hA σ).comp hGs).congr fun v => ?_
  congr 1; funext l
  by_cases hl : l < dep
  · simp [setF, patch, hl, Gs]
  · have hne : l ≠ d := by omega
    simp [setF, patch, hl, hne]

theorem DefBound.defFun1_setF_max {dep : Nat} {A : (Nat → V) → V} {d : Nat}
    (hA : DefBound (max dep (d + 1)) A) (σ : Nat → V) :
    DefFun 1 fun v => A (setF σ d (v 0)) :=
  hA.defFun1_setF σ (by omega)

theorem DefBound.comp_frame {d m : Nat} {A : (Nat → V) → V} (hA : DefBound d A)
    {σ : (Fin m → V) → Nat → V} (hσ : DefFrame m σ)
    {tail : Nat → V} (htail : ∀ env l, d ≤ l → σ env l = tail l) :
    DefFun m fun env => A (σ env) := by
  refine ((hA tail).comp (Gs := fun i env => σ env i.val) fun i => hσ.slot i.val).congr fun env => ?_
  congr 1; funext l
  by_cases hl : l < d
  · simp [patch, hl]
  · simp [patch, hl, htail env l (Nat.le_of_not_lt hl)]

/-! ## Frame relations -/

/-- A relation between two frames. -/
abbrev FrameRel (V : Type u) := (Nat → V) → (Nat → V) → Prop

namespace FrameRel

/-- Related frames agree off the levels `P` (the holes). -/
def AgreesOff (R : FrameRel V) (P : Nat → Prop) : Prop :=
  ∀ σ σ', R σ σ' → ∀ l, ¬ P l → σ l = σ' l

/-- Related frames agree at all slots `≥ d`. -/
def AgreesAbove (d : Nat) (R : FrameRel V) : Prop :=
  ∀ σ σ', R σ σ' → ∀ j, d ≤ j → σ j = σ' j

/-- **Under a binder opened at level `d`** of domain `A`: the same value at both frames, a
member of the first frame's domain (the monotonicity relation). -/
def under (R : FrameRel V) (d : Nat) (A : (Nat → V) → V) : FrameRel V :=
  fun τ τ' => ∃ x σ σ', τ = setF σ d x ∧ τ' = setF σ' d x ∧ R σ σ' ∧ x ∈ˢ A σ

/-- **Under a binder opened at level `d`**, the value in the domain at both frames (the
accessibility relation). -/
def underBoth (R : FrameRel V) (d : Nat) (A : (Nat → V) → V) : FrameRel V :=
  fun τ τ' => ∃ x σ σ', τ = setF σ d x ∧ τ' = setF σ' d x ∧ R σ σ' ∧ x ∈ˢ A σ ∧ x ∈ˢ A σ'

/-- A symmetric relation. -/
def Symm (R : FrameRel V) : Prop := ∀ σ σ', R σ σ' → R σ' σ

/-- Inclusion of relations. -/
def Sub (R R' : FrameRel V) : Prop := ∀ σ σ', R σ σ' → R' σ σ'

omit [SetTheory V] in
theorem setF_agree {σ σ' : Nat → V} {P : Nat → Prop} (h : ∀ l, ¬ P l → σ l = σ' l)
    (d : Nat) (x : V) : ∀ l, ¬ P l → setF σ d x l = setF σ' d x l := by
  intro l hl
  unfold setF
  split
  · rfl
  · exact h l hl

theorem AgreesOff.under {R : FrameRel V} {P : Nat → Prop} (h : R.AgreesOff P) (d : Nat)
    (A : (Nat → V) → V) : (R.under d A).AgreesOff P := by
  rintro _ _ ⟨x, σ, σ', rfl, rfl, hR, -⟩
  exact setF_agree (h σ σ' hR) d x

theorem AgreesOff.underBoth {R : FrameRel V} {P : Nat → Prop} (h : R.AgreesOff P) (d : Nat)
    (A : (Nat → V) → V) : (R.underBoth d A).AgreesOff P := by
  rintro _ _ ⟨x, σ, σ', rfl, rfl, hR, -, -⟩
  exact setF_agree (h σ σ' hR) d x

theorem AgreesAbove.underBoth {dep : Nat} {R : FrameRel V} (h : R.AgreesAbove dep) (d : Nat)
    (A : (Nat → V) → V) : (R.underBoth d A).AgreesAbove (max dep (d + 1)) := by
  rintro _ _ ⟨x, σ, σ', rfl, rfl, hR, -, -⟩ j hj
  have hne : j ≠ d := by omega
  simp only [setF, hne, ↓reduceIte]
  exact h σ σ' hR j (by omega)

theorem Symm.underBoth {R : FrameRel V} (h : R.Symm) (d : Nat) (A : (Nat → V) → V) :
    (R.underBoth d A).Symm := by
  rintro _ _ ⟨x, σ, σ', rfl, rfl, hR, hx, hx'⟩
  exact ⟨x, σ', σ, rfl, rfl, h σ σ' hR, hx', hx⟩

theorem Sub.underBoth {R R' : FrameRel V} (h : R.Sub R') (d : Nat) (A : (Nat → V) → V) :
    (R.underBoth d A).Sub (R'.underBoth d A) := by
  rintro _ _ ⟨x, σ, σ', rfl, rfl, hR, hx, hx'⟩
  exact ⟨x, σ, σ', rfl, rfl, h σ σ' hR, hx, hx'⟩

theorem Sub.under {R R' : FrameRel V} (h : R.Sub R') (d : Nat) (A : (Nat → V) → V) :
    (R.under d A).Sub (R'.under d A) := by
  rintro _ _ ⟨x, σ, σ', rfl, rfl, hR, hx⟩
  exact ⟨x, σ, σ', rfl, rfl, h σ σ' hR, hx⟩

/-- **First-order finite-support definability of `R` at depth `d`**: `R` agrees at slots `≥ d`
and is a `DefRel (2 * d)` predicate on the first `d` slots for any `tail : Nat → V`. -/
def Def (d : Nat) (R : FrameRel V) : Prop :=
  R.AgreesAbove d ∧
    ∀ tail : Nat → V,
      DefRelCtx fun p : (Fin d → V) × (Fin d → V) => R (patch d p.1 tail) (patch d p.2 tail)

theorem Def.congr {d : Nat} {R R' : FrameRel V} (h : R.Def d)
    (heq : ∀ σ σ', R σ σ' ↔ R' σ σ') : R'.Def d :=
  ⟨fun σ σ' hr => h.1 σ σ' ((heq σ σ').mpr hr),
   fun tail => (h.2 tail).congr fun _ => heq _ _⟩

/-- A fixed base frame `σ₀` is finite-support definable at every depth `d`. -/
theorem Def.eq_const (d : Nat) (σ₀ : Nat → V) :
    Def d (fun σ σ' : Nat → V => σ = σ₀ ∧ σ' = σ₀) := by
  refine ⟨fun _ _ ⟨h1, h2⟩ j _ => by rw [h1, h2], fun tail => ?_⟩
  by_cases htail : ∀ j, d ≤ j → tail j = σ₀ j
  · refine (by fo_def : DefRelCtx fun p : (Fin d → V) × (Fin d → V) =>
        (∀ i : Fin d, p.1 i = σ₀ i.val) ∧ ∀ i : Fin d, p.2 i = σ₀ i.val).congr fun p => ?_
    have hside : ∀ (xs : Fin d → V), (∀ i : Fin d, xs i = σ₀ i.val) ↔ patch d xs tail = σ₀ :=
      fun xs => ⟨fun h => funext fun j => by
          by_cases hj : j < d
          · simp [patch, hj, h ⟨j, hj⟩]
          · simp [patch, hj, htail j (Nat.le_of_not_lt hj)],
        fun h i => by simpa [patch, i.isLt] using congrFun h i.val⟩
    exact and_congr (hside p.1) (hside p.2)
  · refine (by fo_def : DefRelCtx fun _ : (Fin d → V) × (Fin d → V) => False).congr fun _ =>
      ⟨False.elim, fun ⟨h1, _⟩ => htail fun j hj => by
        simpa [patch, Nat.not_lt_of_ge hj] using congrFun h1 j⟩

/-- Restricting a definable relation by a definable frame predicate preserves definability. -/
theorem Def.restrict {d : Nat} {R : FrameRel V} (hR : R.Def d) {T : (Nat → V) → Prop}
    (hT : ∀ tail : Nat → V, DefRel d fun xs => T (patch d xs tail)) :
    Def d (fun σ σ' => R σ σ' ∧ T σ ∧ T σ') := by
  refine ⟨fun σ σ' hr => hR.1 σ σ' hr.1, fun tail => ?_⟩
  fo_def [hR.2 tail, hT tail]

/-- `R.underBoth d A` is definable at depth `max dep (d + 1)` when `d ≤ dep`, `R` is `Def dep`,
`A` is `DefBound dep`, `R` is preserved by clearing slot `d`, and `A` ignores slot `d`. -/
theorem Def.underBoth {dep d : Nat} {R : FrameRel V} (hR : R.Def dep) (hd : d ≤ dep)
    {A : (Nat → V) → V} (hA : DefBound dep A)
    (hRd : ∀ σ σ', R σ σ' → R (setF σ d empty) (setF σ' d empty))
    (hAd : ∀ σ, A (setF σ d empty) = A σ) :
    (R.underBoth d A).Def (max dep (d + 1)) := by
  refine ⟨hR.1.underBoth d A, fun tail => ?_⟩
  let M := max dep (d + 1)
  let tail' : Nat → V := fun l => if l = d then empty else tail l
  have hclear : ∀ xs : Fin M → V,
      setF (patch M xs tail) d empty =
        patch dep (fun i : Fin dep => if i.val = d then empty else xs ⟨i.val, by omega⟩) tail' := by
    intro xs; funext l
    by_cases hld : l = d
    · rw [hld]
      by_cases hdep : d < dep
      · simp [setF, patch, hdep]
      · simp [setF, patch, hdep, tail']
    · by_cases hdep : l < dep
      · have hlM : l < M := by omega
        simp [setF, patch, hld, hdep, hlM]
      · have hlM : ¬ l < M := by omega
        simp [setF, patch, hld, hdep, hlM, tail']
  have hdef : DefRel (M + M) fun v =>
      (ftake v) ⟨d, by omega⟩ = (fdrop v) ⟨d, by omega⟩ ∧
      R (patch dep (fun i : Fin dep => if i.val = d then empty else (ftake v) ⟨i.val, by omega⟩) tail')
        (patch dep (fun i : Fin dep => if i.val = d then empty else (fdrop v) ⟨i.val, by omega⟩) tail') ∧
      (ftake v) ⟨d, by omega⟩ ∈ˢ
        A (patch dep (fun i : Fin dep => if i.val = d then empty else (ftake v) ⟨i.val, by omega⟩) tail') ∧
      (fdrop v) ⟨d, by omega⟩ ∈ˢ
        A (patch dep (fun i : Fin dep => if i.val = d then empty else (fdrop v) ⟨i.val, by omega⟩) tail') := by
    let T1 : (Fin (M + M) → V) → (Fin dep → V) := fun v i =>
      if i.val = d then empty else (ftake v) ⟨i.val, by omega⟩
    let T2 : (Fin (M + M) → V) → (Fin dep → V) := fun v i =>
      if i.val = d then empty else (fdrop v) ⟨i.val, by omega⟩
    have hT1 : ∀ i : Fin dep, DefFun (M + M) fun v => T1 v i := fun i => by
      dsimp only [T1]; split; exact DefFun.empty; exact DefFun.ftake_proj _
    have hT2 : ∀ i : Fin dep, DefFun (M + M) fun v => T2 v i := fun i => by
      dsimp only [T2]; split; exact DefFun.empty; exact DefFun.fdrop_proj _
    have hRdef' : DefRel (M + M) fun v => R (patch dep (T1 v) tail') (patch dep (T2 v) tail') :=
      DefRelCtx.comp (α := (Fin dep → V) × (Fin dep → V)) (hR.2 tail')
        (T := fun v => (T1 v, T2 v)) (fun idx => by fo_def [hT1, hT2])
    have hA1 : DefFun (M + M) fun v => A (patch dep (T1 v) tail') :=
      DefFun.comp_tuple (hA tail') hT1
    have hA2 : DefFun (M + M) fun v => A (patch dep (T2 v) tail') :=
      DefFun.comp_tuple (hA tail') hT2
    fo_def [hRdef', hA1, hA2]
  change DefRelCtx fun p : (Fin M → V) × (Fin M → V) =>
    R.underBoth d A (patch M p.1 tail) (patch M p.2 tail)
  unfold DefRelCtx; dsimp only [DefCtx.arity, DefCtx.decode]
  refine hdef.congr fun v => ?_
  have hdM : d < M := by omega
  have h1d : patch M (ftake v) tail d = (ftake v) ⟨d, hdM⟩ := by simp [patch, hdM]
  have h2d : patch M (fdrop v) tail d = (fdrop v) ⟨d, hdM⟩ := by simp [patch, hdM]
  rw [← hclear (ftake v), ← hclear (fdrop v)]
  constructor
  · rintro ⟨heqd, hR', hx, hx'⟩
    refine ⟨(ftake v) ⟨d, hdM⟩, setF (patch M (ftake v) tail) d empty,
      setF (patch M (fdrop v) tail) d empty, ?_, ?_, hR', hx, heqd ▸ hx'⟩
    · funext l; by_cases hl : l = d
      · subst hl; rw [setF_same, h1d]
      · simp [setF, hl]
    · funext l; by_cases hl : l = d
      · subst hl; rw [setF_same, h2d, heqd]
      · simp [setF, hl]
  · rintro ⟨x, σ, σ', hτ, hτ', hR', hx, hx'⟩
    have hxd : (ftake v) ⟨d, hdM⟩ = x := by
      have := congrFun hτ d; rwa [h1d, setF_same] at this
    have hxd' : (fdrop v) ⟨d, hdM⟩ = x := by
      have := congrFun hτ' d; rwa [h2d, setF_same] at this
    have hset1 : setF (patch M (ftake v) tail) d empty = setF σ d empty := by
      rw [hτ]; funext l; by_cases hl : l = d <;> simp [setF, hl]
    have hset2 : setF (patch M (fdrop v) tail) d empty = setF σ' d empty := by
      rw [hτ']; funext l; by_cases hl : l = d <;> simp [setF, hl]
    refine ⟨hxd.trans hxd'.symm, ?_, ?_, ?_⟩
    · rw [hset1, hset2]; exact hRd σ σ' hR'
    · rw [hset1, hAd, hxd]; exact hx
    · rw [hset2, hAd, hxd']; exact hx'

/-- Dropping `k` leading positions preserves finite-support definability. -/
theorem Def.drop {d k : Nat} {R : FrameRel V} (hdef : R.Def (d + k)) :
    Def d fun σ σ' => ∃ ρ ρ', R ρ ρ' ∧
      σ = (fun i => ρ (i + k)) ∧ σ' = (fun i => ρ' (i + k)) := by
  refine ⟨fun _ _ ⟨ρ, ρ', hr, h1, h2⟩ j hj => by
      subst h1 h2; exact hdef.1 ρ ρ' hr (j + k) (by omega), fun tail => ?_⟩
  let tail' : Nat → V := fun j => if j < k then empty else tail (j - k)
  have hdrop : ∀ (a : Fin k → V) (b : Fin d → V),
      (fun i => patch (d + k) (fun j : Fin (d + k) =>
        if hj : j.val < k then a ⟨j.val, hj⟩ else b ⟨j.val - k, by omega⟩) tail' (i + k)) =
        patch d b tail := fun a b => funext fun i => by
    by_cases hi : i < d
    · simp [patch, hi, show i + k < d + k by omega, show ¬ i + k < k by omega]
    · simp only [patch, hi, show ¬ i + k < d + k by omega, ↓reduceDIte, tail',
        show ¬ i + k < k by omega, Nat.add_sub_cancel]
      rfl
  have hrec : ∀ (ρ : Nat → V) (b : Fin d → V), (fun i => ρ (i + k)) = patch d b tail →
      ρ = patch (d + k) (fun j : Fin (d + k) =>
        if hj : j.val < k then ρ j.val else b ⟨j.val - k, by omega⟩) tail' := fun ρ b heq => by
    funext i
    by_cases hik : i < k
    · simp [patch, show i < d + k by omega, hik]
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + k := ⟨i - k, by omega⟩
      have hm := congrFun heq m
      by_cases hmd : m < d
      · simp only [patch, hmd, show m + k < d + k by omega, hik, ↓reduceDIte,
          Nat.add_sub_cancel] at hm ⊢; exact hm
      · simp only [patch, hmd, show ¬ m + k < d + k by omega, ↓reduceDIte, tail', hik,
          Nat.add_sub_cancel] at hm ⊢; exact hm
  refine (by
      unfold DefRelCtx; dsimp only [DefCtx.arity, DefCtx.decode]
      refine DefRel.exists_fin_curry (DefRel.exists_fin_curry ?_)
      refine DefRelCtx.comp (α := (Fin (d + k) → V) × (Fin (d + k) → V)) (hdef.2 tail') (T := fun w =>
        (fun j : Fin (d + k) => if hj : j.val < k then ftake (fdrop w) ⟨j.val, hj⟩ else ftake (fdrop (fdrop w)) ⟨j.val - k, by omega⟩,
         fun j : Fin (d + k) => if hj : j.val < k then ftake w ⟨j.val, hj⟩ else fdrop (fdrop (fdrop w)) ⟨j.val - k, by omega⟩)) ?_
      intro idx; fo_def : DefRelCtx fun p : (Fin d → V) × (Fin d → V) =>
      ∃ a : Fin k → V, ∃ a' : Fin k → V,
        R (patch (d + k) (fun j : Fin (d + k) => if hj : j.val < k then a ⟨j.val, hj⟩ else p.1 ⟨j.val - k, by omega⟩) tail')
          (patch (d + k) (fun j : Fin (d + k) => if hj : j.val < k then a' ⟨j.val, hj⟩ else p.2 ⟨j.val - k, by omega⟩) tail')).congr fun p =>
    ⟨fun ⟨a, a', hr⟩ => ⟨_, _, hr, (hdrop a p.1).symm, (hdrop a' p.2).symm⟩,
     fun ⟨ρ, ρ', hr, h1, h2⟩ => ⟨fun i => ρ i.val, fun i => ρ' i.val, by
       rw [← hrec ρ p.1 h1.symm, ← hrec ρ' p.2 h2.symm]; exact hr⟩⟩

/-- Extending a finite-support definable relation `R₀` at depth `d₀` by `n` prepended slots
governed by a definable side condition `Side ρ xs` on each side. -/
theorem Def.extend {d0 n : Nat} {R₀ : FrameRel V} (hR₀ : R₀.Def d0)
    (Side : (Nat → V) → (Fin n → V) → Prop)
    (hSide : ∀ tail : Nat → V,
      DefRelCtx fun p : (Fin d0 → V) × (Fin n → V) => Side (patch d0 p.1 tail) p.2) :
    Def (d0 + n) fun σ σ' => ∃ ρ ρ', R₀ ρ ρ' ∧ ∃ xs xs' : Fin n → V,
      Side ρ xs ∧ Side ρ' xs' ∧ σ = prepend xs ρ ∧ σ' = prepend xs' ρ' := by
  have hsplit : ∀ (tail : Nat → V) (p : Fin (d0 + n) → V),
      patch (d0 + n) p tail =
        prepend (fun i : Fin n => p ⟨i.val, by omega⟩)
          (patch d0 (fun i : Fin d0 => p ⟨n + i.val, by omega⟩) (fun m => tail (n + m))) :=
    fun tail p => by
      funext k
      by_cases hkn : k < n
      · simp [patch, prepend, hkn, show k < d0 + n by omega]
      · by_cases hkd : k < d0 + n
        · simp only [patch, prepend, hkn, hkd, show k - n < d0 by omega, ↓reduceDIte]
          exact congrArg p (Fin.ext (by dsimp; omega))
        · simp only [patch, prepend, hkn, hkd, show ¬ k - n < d0 by omega, ↓reduceDIte]
          congr 1; omega
  have hrec : ∀ (tail : Nat → V) (p : Fin (d0 + n) → V) (xs : Fin n → V) (ρ : Nat → V),
      patch (d0 + n) p tail = prepend xs ρ →
      xs = (fun i : Fin n => p ⟨i.val, by omega⟩) ∧
        ρ = patch d0 (fun i : Fin d0 => p ⟨n + i.val, by omega⟩) (fun m => tail (n + m)) :=
    fun tail p xs ρ h =>
      ⟨funext fun i => by
        simpa [patch, prepend, i.isLt, show i.val < d0 + n by omega] using (congrFun h i.val).symm,
       funext fun m => by
         have hm := congrFun h (n + m)
         simp only [prepend, show ¬ n + m < n by omega, Nat.add_sub_cancel_left, ↓reduceDIte] at hm
         by_cases hmd : m < d0
         · simpa [patch, hmd, show n + m < d0 + n by omega] using hm.symm
         · simpa [patch, hmd, show ¬ n + m < d0 + n by omega] using hm.symm⟩
  refine ⟨fun _ _ ⟨ρ, ρ', hr, xs, xs', _, _, h1, h2⟩ j hj => by
      subst h1 h2
      simp only [prepend, show ¬ j < n by omega, ↓reduceDIte]
      exact hR₀.1 ρ ρ' hr (j - n) (by omega), fun tail => ?_⟩
  let tail' : Nat → V := fun m => tail (n + m)
  refine (by fo_def [hR₀.2 tail', hSide tail'] :
      DefRelCtx fun p : (Fin (d0 + n) → V) × (Fin (d0 + n) → V) =>
        R₀ (patch d0 (fun i : Fin d0 => p.1 ⟨n + i.val, by omega⟩) tail')
           (patch d0 (fun i : Fin d0 => p.2 ⟨n + i.val, by omega⟩) tail') ∧
        Side (patch d0 (fun i : Fin d0 => p.1 ⟨n + i.val, by omega⟩) tail')
             (fun i : Fin n => p.1 ⟨i.val, by omega⟩) ∧
        Side (patch d0 (fun i : Fin d0 => p.2 ⟨n + i.val, by omega⟩) tail')
             (fun i : Fin n => p.2 ⟨i.val, by omega⟩)).congr fun p =>
    ⟨fun ⟨hr, hs1, hs2⟩ => ⟨_, _, hr, _, _, hs1, hs2, hsplit tail p.1, hsplit tail p.2⟩,
     fun ⟨ρ, ρ', hr, xs, xs', hs1, hs2, h1, h2⟩ =>
       let ⟨hx1, hρ1⟩ := hrec tail p.1 xs ρ h1
       let ⟨hx2, hρ2⟩ := hrec tail p.2 xs' ρ' h2
       ⟨hρ1 ▸ hρ2 ▸ hr, hx1 ▸ hρ1 ▸ hs1, hx2 ▸ hρ2 ▸ hs2⟩⟩

/-- **`pt`-stability along holes**: when an `appList` spine hits `pt` at `σ`, `σ'` holds every
member of `pt`. -/
def PtHitStable (Q : Nat → Nat → Prop) (R : FrameRel V) : Prop :=
  ∀ σ σ', R σ σ' → ∀ i vs, Q i vs.length → ¬ NoPtPrefix (σ i) vs → (pt : V) ⊆ˢ appList (σ' i) vs

theorem PtHitStable.anti {Q : Nat → Nat → Prop} {R R' : FrameRel V} (h : R.PtHitStable Q)
    (hs : R'.Sub R) : R'.PtHitStable Q :=
  fun σ σ' hr => h σ σ' (hs σ σ' hr)

theorem PtHitStable.congrQ {Q Q' : Nat → Nat → Prop} (hQ : ∀ i n, Q i n ↔ Q' i n)
    {R : FrameRel V} (h : R.PtHitStable Q) : R.PtHitStable Q' :=
  fun σ σ' hr i vs hq hnp => h σ σ' hr i vs ((hQ _ _).mpr hq) hnp

theorem PtHitStable.underBoth {Q : Nat → Nat → Prop} {R : FrameRel V} (h : R.PtHitStable Q)
    {d : Nat} (hQd : ∀ i n, Q i n → i ≠ d) (A : (Nat → V) → V) :
    (R.underBoth d A).PtHitStable Q := by
  rintro _ _ ⟨x, σ, σ', rfl, rfl, hR, -, -⟩ i vs hQ hnp
  simp only [setF, hQd i _ hQ, ↓reduceIte] at hnp ⊢
  exact h σ σ' hR i vs hQ hnp

end FrameRel

/-! ## The readings of the two cases with structure -/

/-- **A Π's reading**: the domain's reading and the opened body's at the bound level. -/
noncomputable def piF (d : Nat) (D B : (Nat → V) → V) : (Nat → V) → V :=
  open Classical in
  fun σ => if h : HasSigmaPairs (D σ) (fun x => B (setF σ d x))
    then piV (D σ) (fun x => B (setF σ d x)) h else empty

theorem piF_eq {d : Nat} {D B : (Nat → V) → V} {σ : Nat → V}
    (h : HasSigmaPairs (D σ) (fun x => B (setF σ d x))) :
    piF d D B σ = piV (D σ) (fun x => B (setF σ d x)) h := by
  unfold piF; exact dite_eq_left h

/-- **A hole application's reading**: the frame's value at level `h` applied to the arguments'
readings. -/
noncomputable def holeAppF (h : Nat) (es : List ((Nat → V) → V)) : (Nat → V) → V :=
  fun σ => appList (σ h) (es.map (fun e => e σ))

/-! ## Monotonicity -/

/-- **Positive**: the reading grows along the relation. -/
def MonoOnF (R : FrameRel V) (a : (Nat → V) → V) : Prop := ∀ σ σ', R σ σ' → a σ ⊆ˢ a σ'

/-- **Hole-free**: the reading is the same at related frames. -/
def ConstOnF (R : FrameRel V) (a : (Nat → V) → V) : Prop := ∀ σ σ', R σ σ' → a σ = a σ'

/-- **The reading reads only the levels `Mp`.** -/
def InvOnF (Mp : Nat → Prop) (a : (Nat → V) → V) : Prop :=
  ∀ σ σ' : Nat → V, (∀ l, Mp l → σ l = σ' l) → a σ = a σ'

/-- **The hole order at level `h`**: at related frames the hole's values, applied to any `n`
arguments, grow. -/
def HoleOnF (R : FrameRel V) (h n : Nat) : Prop :=
  ∀ σ σ', R σ σ' → ∀ as : List V, as.length = n → appList (σ h) as ⊆ˢ appList (σ' h) as

omit [SetTheory V] in
theorem InvOnF.mono {Mp Mp' : Nat → Prop} {a : (Nat → V) → V} (h : InvOnF Mp a)
    (hM : ∀ l, Mp l → Mp' l) : InvOnF Mp' a :=
  fun σ σ' hag => h σ σ' fun l hl => hag l (hM l hl)

omit [SetTheory V] in
theorem InvOnF.const (Mp : Nat → Prop) (c : V) : InvOnF Mp (fun _ : Nat → V => c) :=
  fun _ _ _ => rfl

omit [SetTheory V] in
/-- **`const`**: a reading reading no hole is hole-free (the old `ConstOn.of_noBVar`). -/
theorem ConstOnF.of_invOnF {R : FrameRel V} {P : Nat → Prop} (hR : R.AgreesOff P)
    {a : (Nat → V) → V} (h : InvOnF (fun l => ¬ P l) a) : ConstOnF R a :=
  fun σ σ' hr => h σ σ' (hR σ σ' hr)

theorem ConstOnF.monoOnF {R : FrameRel V} {a : (Nat → V) → V} (h : ConstOnF R a) :
    MonoOnF R a :=
  fun σ σ' hR => by rw [h σ σ' hR]; exact Subset.refl _

omit [SetTheory V] in
theorem ConstOnF.anti {R R' : FrameRel V} {a : (Nat → V) → V} (h : ConstOnF R a)
    (hs : R'.Sub R) : ConstOnF R' a :=
  fun σ σ' hR => h σ σ' (hs σ σ' hR)

/-- **The `whnf` step**: a term whose reading is a positive reduct's, at every frame of the
domain `P` the relation lives in, is positive. -/
theorem MonoOnF.of_eqOn {R : FrameRel V} {P : (Nat → V) → Prop}
    (hdom : ∀ σ σ', R σ σ' → P σ ∧ P σ') {a b : (Nat → V) → V}
    (heq : ∀ σ, P σ → a σ = b σ) (hb : MonoOnF R b) : MonoOnF R a := by
  intro σ σ' hR
  rw [heq σ (hdom σ σ' hR).1, heq σ' (hdom σ σ' hR).2]
  exact hb σ σ' hR

/-- **`pi`**: a Π with a hole-free domain and a positive codomain is positive, its fibres types
at both frames. -/
theorem MonoOnF.pi {R : FrameRel V} {d : Nat} {D B : (Nat → V) → V} (hD : ConstOnF R D)
    (hS : ∀ σ σ', R σ σ' →
      HasSigmaPairs (D σ) (fun x => B (setF σ d x)) ∧
      HasSigmaPairs (D σ') (fun x => B (setF σ' d x)))
    (hB : MonoOnF (R.under d D) B)
    (hT : ∀ σ σ', R σ σ' → (∀ x, x ∈ˢ D σ → IsTy (B (setF σ d x))) ∧
      (∀ x, x ∈ˢ D σ' → IsTy (B (setF σ' d x)))) :
    MonoOnF R (piF d D B) := by
  intro σ σ' hR
  rw [piF_eq (hS σ σ' hR).1, piF_eq (hS σ σ' hR).2,
    piV_ext (hD σ σ' hR).symm fun _ _ => rfl]
  exact piV_subset_mono (fun x hx => hB _ _ ⟨x, σ, σ', rfl, rfl, hR, hx⟩) (hT σ σ' hR).1
    fun x hx => (hT σ σ' hR).2 x (hD σ σ' hR ▸ hx)

/-- The hole order survives a binder opened at another level. -/
theorem HoleOnF.under {R : FrameRel V} {h n : Nat} (hh : HoleOnF R h n) {d : Nat}
    (hd : h ≠ d) (A : (Nat → V) → V) : HoleOnF (R.under d A) h n := by
  rintro _ _ ⟨x, σ, σ', rfl, rfl, hR, -⟩ as has
  simp only [setF, hd, ↓reduceIte]
  exact hh σ σ' hR as has

/-- **`holeApp`**: a hole applied to hole-free arguments, at its full arity, is positive. -/
theorem MonoOnF.holeApp {R : FrameRel V} {h : Nat} {es : List ((Nat → V) → V)}
    (hh : HoleOnF R h es.length) (hes : ∀ e ∈ es, ConstOnF R e) :
    MonoOnF R (holeAppF h es) := by
  intro σ σ' hR
  show appList _ _ ⊆ˢ appList _ _
  have hmap : es.map (fun e => e σ) = es.map (fun e => e σ') := List.map_congr_left fun e he => hes e he σ σ' hR
  rw [hmap]
  exact hh σ σ' hR _ (by simp)

/-! ## Accessibility -/

/-- **The frame holds the item** (`Occ V` view): the value lies in the frame's value at the
item's level applied to its spine. -/
def HoldsF (σ : Nat → V) (o : Occ V) : Prop := o.2.2 ∈ˢ appList (σ o.1) o.2.1

/-- First-order held item predicate on encoded `o : V` at frame `σ`. -/
def HoldsEncF (σ : Nat → V) (o : V) : Prop :=
  ∃ i vs y, o = occEncItem i vs y ∧ y ∈ˢ appList (σ i) vs

/-- First-order non-`pt` held item predicate on encoded `o : V` at frame `σ`. -/
def HoldsNonPtF (σ : Nat → V) (o : V) : Prop :=
  ∃ i vs y, o = occEncItem i vs y ∧ NoPtPrefix (σ i) vs ∧ y ∈ˢ appList (σ i) vs

/-- **Accessible along `R` with bound `A`, admissible items `Q`, at the level `w`**: a small
member of the reading at a frame of the relation has a set-level support graph
`g ∈ˢ piSet B (fun _ => S)` of admissible held items with non-`pt` prefixes, indexed by a subset
`B ⊆ˢ A σ`, and lies in the reading at every related frame holding them. -/
def AccOnF (w : Nat) (Q : Nat → Nat → Prop) (R : FrameRel V) (A : (Nat → V) → V)
    (a : (Nat → V) → V) : Prop :=
  ∀ σ σ₀, R σ σ₀ → ∀ x, SmallAt w x → x ∈ˢ a σ →
    ∃ (B g : V), B ⊆ˢ A σ ∧
      (∃ S : V, g ∈ˢ piSet B (fun _ => S)) ∧
      (∀ b, b ∈ˢ B → ∃ i vs y, app g b = occEncItem i vs y ∧ Q i vs.length ∧
        y ∈ˢ appList (σ i) vs ∧ NoPtPrefix (σ i) vs) ∧
      ∀ σ', R σ σ' → (∀ b, b ∈ˢ B → HoldsEncF σ' (app g b)) → x ∈ˢ a σ'

/-- **The bound is a set of the level** at every frame of the relation. -/
def SizeOnF (w : Nat) (R : FrameRel V) (A : (Nat → V) → V) : Prop :=
  ∀ σ σ₀, R σ σ₀ → SmallAt w (A σ)

/-- **The point is stable** along the relation. -/
def PtOnF (R : FrameRel V) (a : (Nat → V) → V) : Prop :=
  ∀ σ σ', R σ σ' → (pt : V) ∈ˢ a σ → (pt : V) ∈ˢ a σ'

/-- **Point-free holes**: an admissible level, applied at its arity, never holds the point. -/
def PtFreeOnF (Q : Nat → Nat → Prop) (R : FrameRel V) : Prop :=
  ∀ σ σ₀, R σ σ₀ → ∀ (i : Nat) (vs : List V), Q i vs.length → ¬ (pt : V) ∈ˢ appList (σ i) vs

/-- **A Π's fibres are types** at both frames of every related pair. -/
def FibTyOnF (R : FrameRel V) (d : Nat) (D B : (Nat → V) → V) : Prop :=
  ∀ σ σ', R σ σ' → (∀ x, x ∈ˢ D σ → IsTy (B (setF σ d x))) ∧
    (∀ x, x ∈ˢ D σ' → IsTy (B (setF σ' d x)))

/-! ### Antitonicity in the relation -/

theorem AccOnF.anti {w : Nat} {Q : Nat → Nat → Prop} {R R' : FrameRel V}
    {A a : (Nat → V) → V} (h : AccOnF w Q R A a) (hs : R'.Sub R) : AccOnF w Q R' A a := by
  intro σ σ₀ hR x hxw hx
  obtain ⟨B, g, hB, hg, hitems, ht⟩ := h σ σ₀ (hs σ σ₀ hR) x hxw hx
  exact ⟨B, g, hB, hg, hitems, fun σ' hR' hh => ht σ' (hs σ σ' hR') hh⟩

theorem SizeOnF.anti {w : Nat} {R R' : FrameRel V} {A : (Nat → V) → V} (h : SizeOnF w R A)
    (hs : R'.Sub R) : SizeOnF w R' A :=
  fun σ σ₀ hR => h σ σ₀ (hs σ σ₀ hR)

theorem PtOnF.anti {R R' : FrameRel V} {a : (Nat → V) → V} (h : PtOnF R a)
    (hs : R'.Sub R) : PtOnF R' a :=
  fun σ σ' hR => h σ σ' (hs σ σ' hR)

theorem PtFreeOnF.anti {Q : Nat → Nat → Prop} {R R' : FrameRel V} (h : PtFreeOnF Q R)
    (hs : R'.Sub R) : PtFreeOnF Q R' :=
  fun σ σ₀ hR => h σ σ₀ (hs σ σ₀ hR)

theorem AccOnF.congrQ {w : Nat} {Q Q' : Nat → Nat → Prop} (hQ : ∀ i n, Q i n ↔ Q' i n)
    {R : FrameRel V} {A a : (Nat → V) → V} (h : AccOnF w Q R A a) : AccOnF w Q' R A a := by
  intro σ σ₀ hR x hxw hx
  obtain ⟨B, g, hB, hg, hitems, hs⟩ := h σ σ₀ hR x hxw hx
  refine ⟨B, g, hB, hg, fun b hb => ?_, hs⟩
  obtain ⟨i, vs, y, heq, hq, hy, hnp⟩ := hitems b hb
  exact ⟨i, vs, y, heq, (hQ _ _).mp hq, hy, hnp⟩

theorem PtFreeOnF.congrQ {Q Q' : Nat → Nat → Prop} (hQ : ∀ i n, Q i n ↔ Q' i n)
    {R : FrameRel V} (h : PtFreeOnF Q R) : PtFreeOnF Q' R :=
  fun σ σ₀ hR i vs hq => h σ σ₀ hR i vs ((hQ _ _).mpr hq)

/-! ### Binders -/

/-- **Point-freeness survives a binder** opened at a level no admissible item names. -/
theorem PtFreeOnF.underBoth {Q : Nat → Nat → Prop} {R : FrameRel V} (h : PtFreeOnF Q R)
    {d : Nat} (hQd : ∀ i n, Q i n → i ≠ d) (A : (Nat → V) → V) :
    PtFreeOnF Q (R.underBoth d A) := by
  rintro _ _ ⟨x, σ, σ₀, rfl, rfl, hR, -, -⟩ i vs hQ
  simp only [setF, hQd i _ hQ, ↓reduceIte]
  exact h σ σ₀ hR i vs hQ

/-- An item at another level than the bound one is held alike under the binder. -/
theorem holdsF_setF {σ : Nat → V} {d : Nat} {x : V} {o : Occ V} (h : o.1 ≠ d) :
    HoldsF (setF σ d x) o ↔ HoldsF σ o := by
  unfold HoldsF; simp only [setF, h, ↓reduceIte]

/-! ### The cases -/

theorem SizeOnF.const {w : Nat} {R : FrameRel V} {c : V} (hc : c ∈ˢ (tg w : V)) :
    SizeOnF w R (fun _ => c) := fun _ _ _ _ => hc

/-- **A hole-free reading** is accessible with the empty bound. -/
theorem ConstOnF.accOnF {w : Nat} {Q : Nat → Nat → Prop} {R : FrameRel V}
    {a : (Nat → V) → V} (h : ConstOnF R a) : AccOnF w Q R (fun _ => empty) a := by
  intro σ σ₀ _ x _ hx
  refine ⟨empty, graph (fun _ => empty) empty, Subset.refl _,
    ⟨empty, graph_mem_piSet fun _ hb => absurd hb (not_mem_empty _)⟩,
    fun b hb => absurd hb (not_mem_empty b), fun σ' hR' _ => ?_⟩
  rw [← h σ σ' hR']
  exact hx

/-- **The `whnf` step.** -/
theorem AccOnF.of_eqOn {w : Nat} {Q : Nat → Nat → Prop} {R : FrameRel V}
    {P : (Nat → V) → Prop} (hdom : ∀ σ σ', R σ σ' → P σ ∧ P σ') {A a b : (Nat → V) → V}
    (heq : ∀ σ, P σ → a σ = b σ) (hb : AccOnF w Q R A b) : AccOnF w Q R A a := by
  intro σ σ₀ hR x hxw hx
  rw [heq σ (hdom σ σ₀ hR).1] at hx
  obtain ⟨B, g, hB, hg, hitems, hs⟩ := hb σ σ₀ hR x hxw hx
  exact ⟨B, g, hB, hg, hitems, fun σ' hR' h' => by rw [heq σ' (hdom σ σ' hR').2]; exact hs σ' hR' h'⟩

/-- First-order Skolemization over `S` returning `DefFun 1` selectors `(Bf, gf)`
with `B' ⊆ˢ A d` (`A` definable over `S`) and `g' ∈ˢ piSet B' (fun _ => U)`. -/
private theorem skolem_occ_fo {S U : V} {A : V → V} (hA : DefFun 1 fun v => A (v 0))
    {Q : V → V → V → Prop} (hQ : DefRel 3 fun v => Q (v 0) (v 1) (v 2))
    (h : ∀ d, d ∈ˢ S →
      ∃ B g, B ⊆ˢ A d ∧ g ∈ˢ piSet B (fun _ => U) ∧ Q d B g) :
    ∃ (Bf gf : V → V),
      (DefFun 1 fun v => Bf (v 0)) ∧
      (DefFun 1 fun v => gf (v 0)) ∧
      ∀ d, d ∈ˢ S →
        Bf d ⊆ˢ A d ∧
        gf d ∈ˢ piSet (Bf d) (fun _ => U) ∧
        Q d (Bf d) (gf d) := by
  let P_sp : V → V := fun d => sigmaPairs (power (A d)) (fun B => piSet B (fun _ => U))
  let Slice : V → V := fun d => sep (P_sp d) (fun p => ∃ B g, p = kpair B g ∧ Q d B g)
  have hSlice_sig : HasSigmaPairs S Slice := by fo_def [hQ, hA]
  have hSlice_ne : ∀ d, d ∈ˢ S → ∃ p, p ∈ˢ Slice d := fun d hd => by
    obtain ⟨B, g, hBA, hg, hQd⟩ := h d hd
    exact ⟨kpair B g, mem_sep.mpr ⟨mem_sigmaPairs.mpr ⟨B, mem_power.mpr hBA, g, hg, rfl⟩,
      B, g, rfl, hQd⟩⟩
  obtain ⟨c, hc_mem⟩ := piSet_choose hSlice_sig hSlice_ne
  refine ⟨fun d => sfst (app c d), fun d => ssnd (app c d), by fo_def, by fo_def, fun d hd => ?_⟩
  have hc_mem' : app c d ∈ˢ Slice d := app_mem_of_mem_piSet hc_mem hd
  obtain ⟨hp_sp, B, g, hkp, hQd⟩ := mem_sep.mp hc_mem'
  obtain ⟨B', hB', g', hg', hkp'⟩ := mem_sigmaPairs.mp hp_sp
  rw [hkp] at hkp'
  obtain ⟨rfl, rfl⟩ := kpair_inj hkp'
  dsimp only
  simp only [hkp, sfst_kpair, ssnd_kpair]
  exact ⟨mem_power.mp hB', hg', hQd⟩

/-- A small function's domain and values are small. -/
theorem small_of_mem_piSet {w : Nat} (hw : w ≠ 0) {D f : V} {F : V → V}
    {hS : HasSigmaPairs D F} (hf : f ∈ˢ piSet D F hS)
    (hfw : f ∈ˢ (tg w : V)) : D ∈ˢ (tg w : V) ∧ ∀ d, d ∈ˢ D → app f d ∈ˢ (tg w : V) := by
  have hU := tg_isGrothendieck (V := V) hw
  have hpair : ∀ d, d ∈ˢ D → kpair d (app f d) ∈ˢ f := by
    intro d hd
    rw [← eq_graph_app_of_mem_piSet hf]
    exact mem_graph.mpr ⟨d, hd, by rw [eq_graph_app_of_mem_piSet hf]⟩
  have hkp : ∀ d, d ∈ˢ D → kpair d (app f d) ∈ˢ (tg w : V) :=
    fun d hd => hU.transitive hfw (hpair d hd)
  refine ⟨?_, fun d hd => ?_⟩
  · refine hU.mem_of_subset_mem (hU.sUnion_mem (hU.sUnion_mem hfw)) fun d hd => ?_
    exact mem_sUnion.mpr ⟨sing d, mem_sUnion.mpr ⟨kpair d (app f d), hpair d hd,
      mem_upair_left _ _⟩, mem_sing.mpr rfl⟩
  · exact hU.transitive (hU.transitive (hkp d hd) (mem_upair_right _ _)) (mem_upair_right _ _)

/-- **The bound of a Π**: the glued bounds of the body over the domain, where the domain is
small and has `HasSigmaPairs`. -/
noncomputable def piBoundF (w d : Nat) (D Bb : (Nat → V) → V) (σ : Nat → V) : V :=
  open Classical in
  if h : SmallAt w (D σ) ∧ HasSigmaPairs (D σ) (fun x => Bb (setF σ d x))
  then sigmaPairs (D σ) (fun x => Bb (setF σ d x)) h.2 else empty

theorem DefBound.piBoundF {dep d w : Nat} {D Bb : (Nat → V) → V}
    (hD : DefBound dep D) (hB : DefBound (max dep (d + 1)) Bb) :
    DefBound dep (piBoundF w d D Bb) := by
  intro tail
  let M := max dep (d + 1)
  let Gs : Fin M → (Fin (dep + 1) → V) → V := fun i v =>
    if i.val = d then v 0 else if h : i.val < dep then (ftail v) ⟨i.val, h⟩ else tail i.val
  have hGs : ∀ i : Fin M, DefFun (dep + 1) (Gs i) := fun i => by
    dsimp only [Gs]
    split
    · exact DefFun.proj 0
    · split
      · exact DefFun.comp_tuple (DefFun.proj _) fun j => DefFun.proj j.succ
      · exact DefFun.const _
  have hB' : DefFun (dep + 1) fun v => Bb (setF (patch dep (ftail v) tail) d (v 0)) := by
    refine ((hB tail).comp hGs).congr fun v => ?_
    congr 1
    exact (setF_patch dep d (ftail v) tail (v 0)).symm
  have hS : ∀ xs : Fin dep → V,
      HasSigmaPairs (D (patch dep xs tail)) (fun x => Bb (setF (patch dep xs tail) d x)) :=
    fun xs => hasSigmaPairs_of_defFun1
      ((hB'.comp (Gs := fun i v => fcons (v 0) xs i) fun i => by
        cases i using Fin.cases with
        | zero => exact DefFun.proj 0
        | succ j => exact DefFun.const (xs j)).congr fun v => by
        rw [ftail_fcons]; rfl)
  open Classical in
  refine DefFun.congr (F := fun xs =>
      if SmallAt w (D (patch dep xs tail))
      then sigmaPairs (D (patch dep xs tail)) (fun x => Bb (setF (patch dep xs tail) d x)) (hS xs)
      else empty)
    (by fo_def [SmallAt, hD tail, hB']) fun xs => ?_
  unfold ConLeche.Sem.piBoundF
  by_cases hs : SmallAt w (D (patch dep xs tail))
  · rw [ite_eq_left hs, dite_eq_left ⟨hs, hS xs⟩]
  · rw [ite_eq_right hs, dite_eq_right (fun h => hs h.1)]

/-- **Π over a hole-free domain** (first-order `piSet_choose` Skolemization): uses finite
`(i, n)` listing `hQfin`, finite-support definability `hRdef` at depth `dep`, and `DefBound`
for `B` and `Bb` at `max dep (d + 1)`. -/
theorem AccOnF.pi {w dep : Nat} {Q : Nat → Nat → Prop} {R : FrameRel V} {d : Nat}
    (hQd : ∀ i n, Q i n → i ≠ d) (hQfin : FinQ Q) (hRdef : R.Def dep)
    {D B : (Nat → V) → V} (hD : ConstOnF R D) (hBdef : DefBound (max dep (d + 1)) B)
    {Bb : (Nat → V) → V} (hBbdef : DefBound (max dep (d + 1)) Bb)
    (hB : AccOnF w Q (R.underBoth d D) Bb B)
    (hT : FibTyOnF R d D B) (hP : w ≠ 0 → PtOnF (R.underBoth d D) B) :
    AccOnF w Q R (piBoundF w d D Bb) (piF d D B) := by
  intro σ σ₀ hR f hfw hf
  have hS_B_σ : HasSigmaPairs (D σ) (fun x => B (setF σ d x)) :=
    hasSigmaPairs_of_defFun1 (hBdef.defFun1_setF_max σ)
  have hS_B : ∀ σ', R σ σ' → HasSigmaPairs (D σ') (fun x => B (setF σ' d x)) := fun σ' _ =>
    hasSigmaPairs_of_defFun1 (hBdef.defFun1_setF_max σ')
  rw [piF_eq hS_B_σ] at hf
  have hTy0 : ∀ x, x ∈ˢ D σ → IsTy (B (setF σ d x)) := (hT σ σ₀ hR).1
  have hTy : ∀ σ', R σ σ' → ∀ x, x ∈ˢ D σ → IsTy (B (setF σ' d x)) :=
    fun σ' hR' x hx => (hT σ σ' hR').2 x (hD σ σ' hR' ▸ hx)
  by_cases hDw' : ¬ SmallAt w (D σ)
  · have hw : w ≠ 0 := fun h0 => hDw' (h0 ▸ SmallAt.zero _)
    have hfp : f = pt := Classical.byContradiction fun hfp =>
      hDw' fun hw' => (small_of_mem_piSet hw' (mem_piSet_of_mem_piV hf hfp) (hfw hw')).1
    subst hfp
    refine ⟨empty, graph (fun _ => empty) empty,
      fun b hb => absurd hb (not_mem_empty b),
      ⟨empty, graph_mem_piSet fun _ hb => absurd hb (not_mem_empty _)⟩,
      fun b hb => absurd hb (not_mem_empty b), fun σ' hR' _ => ?_⟩
    rw [piF_eq (hS_B σ' hR'), piV_ext (hD σ σ' hR').symm fun _ _ => rfl]
    refine (pt_mem_piV_iff (hTy σ' hR')).mpr fun x hx => ?_
    exact hP hw (setF σ d x) (setF σ' d x) ⟨x, σ, σ', rfl, rfl, hR', hx, hD σ σ' hR' ▸ hx⟩
      ((pt_mem_piV_iff hTy0).mp hf x hx)
  have hDw : SmallAt w (D σ) := Classical.not_not.mp hDw'
  have happw : ∀ x, x ∈ˢ D σ → SmallAt w (app f x) := by
    intro x hx hw
    by_cases hfp : f = pt
    · rw [hfp, app_pt]; exact SmallAt.pt w hw
    · exact (small_of_mem_piSet hw (mem_piSet_of_mem_piV hf hfp) (hfw hw)).2 x hx
  obtain ⟨qs, hqs⟩ := hQfin
  let U_occ : V := occSpaceQ σ qs
  have hU_occ : ∀ x, occSpaceQ (setF σ d x) qs = U_occ := fun x => by
    refine occSpaceQ_congr fun p hp => ?_
    have hne : p.1 ≠ d := hQd p.1 p.2 ((hqs p.1 p.2).mpr hp)
    simp [setF, hne]
  let Qsk : V → V → V → Prop := fun x B' g' =>
    (∀ b, b ∈ˢ B' → HoldsQ (setF σ d x) qs (app g' b)) ∧
    ∀ xs : Fin dep → V, R σ (patch dep xs σ) →
      (∀ b, b ∈ˢ B' → HoldsQ (setF (patch dep xs σ) d x) qs (app g' b)) →
      app f x ∈ˢ B (setF (patch dep xs σ) d x)
  have hQsk_def : DefRel 3 fun v => Qsk (v 0) (v 1) (v 2) := by
    let M := max dep (d + 1)
    have hσ_eq : σ = patch dep (fun j : Fin dep => σ j.val) σ := (patch_self dep σ).symm
    have hFrame1 : DefFrame (1 + 3) fun w => setF σ d (w 1) :=
      DefFrame.setF_apply d (DefFrame.const σ) (DefFun.proj 1)
    have hFrame2 : DefFrame (1 + (dep + 3)) fun w =>
        setF (patch dep (ftake (fdrop w)) σ) d (w 1) := by
      refine ⟨fun l => ?_⟩
      by_cases hld : l = d
      · subst hld; exact (DefFun.proj 1).congr fun w => (setF_same _ _ _).symm
      · by_cases hldep : l < dep
        · exact (DefFun.comp_tuple (DefFun.ftake_proj ⟨l, hldep⟩)
            (fun j => DefFun.fdrop_proj j)).congr fun w => by
              simp [setF, patch, hld, hldep]
        · exact (DefFun.const (σ l)).congr fun w => by
            simp [setF, patch, hld, hldep]
    have hB_comp : DefFun (dep + 3) fun w =>
        B (setF (patch dep (ftake w) σ) d (w (Fin.mk dep (Nat.lt_add_of_pos_right (by omega))))) := by
      let Gs : Fin M → (Fin (dep + 3) → V) → V := fun i w =>
        if i.val = d then w ⟨dep, by omega⟩
        else if h : i.val < dep then ftake w ⟨i.val, h⟩
        else σ i.val
      have hGs : ∀ i : Fin M, DefFun (dep + 3) (Gs i) := fun i => by
        dsimp only [Gs]
        split
        · exact DefFun.proj _
        · split
          · exact DefFun.ftake_proj _
          · exact DefFun.const _
      refine ((hBdef σ).comp hGs).congr fun w => ?_
      congr 1
      exact (setF_patch dep d (ftake w) σ _).symm
    have hR_comp : DefRel (dep + 3) fun w =>
        R (patch dep (fun j : Fin dep => σ j.val) σ) (patch dep (ftake w) σ) :=
      DefRelCtx.comp (α := (Fin dep → V) × (Fin dep → V)) (hRdef.2 σ)
        (T := fun w => (fun j : Fin dep => σ j.val, ftake w))
        (fun idx => by fo_def)
    have hHold1 : DefRel 3 fun v =>
        ∀ b, b ∈ˢ v 1 → HoldsQ (setF σ d (v 0)) qs (app (v 2) b) := by
      refine DefRel.bForall_curry (DefFun.proj 1) ?_
      exact (DefRel.holdsQ_frame hFrame1 (DefFun.app_apply (DefFun.proj 3) (DefFun.proj 0)) qs).congr
        fun w => Iff.rfl
    have hHold2 : DefRel (dep + 3) fun w =>
        ∀ b, b ∈ˢ w ⟨dep + 1, by omega⟩ →
          HoldsQ (setF (patch dep (ftake w) σ) d (w ⟨dep, by omega⟩)) qs
            (app (w ⟨dep + 2, by omega⟩) b) := by
      refine DefRel.bForall_curry (DefFun.proj (k := dep + 3) ⟨dep + 1, by omega⟩) ?_
      have hFrame2' : DefFrame (dep + 3 + 1) fun v =>
          setF (patch dep (ftake (ftail v)) σ) d (ftail v ⟨dep, by omega⟩) := by
        refine ⟨fun l => ?_⟩
        by_cases hld : l = d
        · rw [hld]
          exact ((DefFun.proj (k := dep + 3) ⟨dep, by omega⟩).comp fun j => DefFun.proj j.succ).congr
            fun v => (setF_same _ _ _).symm
        · by_cases hldep : l < dep
          · exact (DefFun.comp_tuple (DefFun.ftake_proj ⟨l, hldep⟩)
              (fun j => DefFun.proj j.succ)).congr fun v => by
                simp [setF, patch, hld, hldep]
          · exact (DefFun.const (σ l)).congr fun v => by
              simp [setF, patch, hld, hldep]
      have hApp' : DefFun (dep + 3 + 1) fun v =>
          app (ftail v ⟨dep + 2, by omega⟩) (v 0) :=
        DefFun.app_apply
          ((DefFun.proj (V := V) (k := dep + 3) ⟨dep + 2, by omega⟩).comp fun j =>
            DefFun.proj j.succ)
          (DefFun.proj 0)
      exact DefRel.holdsQ_frame hFrame2' hApp' qs
    have hAll : DefRel 3 fun v =>
        ∀ xs : Fin dep → V,
          R (patch dep (fun j : Fin dep => σ j.val) σ) (patch dep xs σ) →
          (∀ b, b ∈ˢ v 1 → HoldsQ (setF (patch dep xs σ) d (v 0)) qs (app (v 2) b)) →
          app f (v 0) ∈ˢ B (setF (patch dep xs σ) d (v 0)) := by
      refine DefRel.forall_fin_curry ?_
      have h1 : DefRel (dep + 3) fun w =>
          R (patch dep (fun j : Fin dep => σ j.val) σ) (patch dep (ftake w) σ) := hR_comp
      have h2 : DefRel (dep + 3) fun w =>
          ∀ b, b ∈ˢ (fdrop w) 1 →
            HoldsQ (setF (patch dep (ftake w) σ) d ((fdrop w) 0)) qs (app ((fdrop w) 2) b) :=
        hHold2.congr fun w => Iff.rfl
      have h3 : DefRel (dep + 3) fun w =>
          app f ((fdrop w) 0) ∈ˢ B (setF (patch dep (ftake w) σ) d ((fdrop w) 0)) :=
        DefRel.mem_apply (DefFun.app_apply (DefFun.const f) (DefFun.fdrop_proj 0)) hB_comp
      exact DefRel.imp h1 (DefRel.imp h2 h3)
    refine (hHold1.and hAll).congr fun v => ?_
    simp only [Qsk, ← hσ_eq]
  obtain ⟨Bf, gf, hBf_def, hgf_def, hsk⟩ :=
    skolem_occ_fo (S := D σ) (U := U_occ) (A := fun x => Bb (setF σ d x))
      (hBbdef.defFun1_setF_max σ) hQsk_def fun x hx => by
        obtain ⟨B', g', hB'sub, ⟨U', hg'⟩, hitems, hs⟩ :=
          hB (setF σ d x) (setF σ₀ d x) ⟨x, σ, σ₀, rfl, rfl, hR, hx, hD σ σ₀ hR ▸ hx⟩ _
            (happw x hx) (app_mem_piV hf hx)
        have hg'_occ : g' ∈ˢ piSet B' (fun _ => U_occ) := by
          rw [← eq_graph_app_of_mem_piSet hg']
          refine graph_mem_piSet fun b hb => ?_
          rw [← hU_occ x]
          obtain ⟨i, vs, y, heq, hq, hy, hnp⟩ := hitems b hb
          rw [heq]
          exact mem_occSpaceQ_iff.mpr ⟨(i, vs.length), (hqs i vs.length).mp hq,
            occEncItem_mem_graphOccs hnp hy⟩
        refine ⟨B', g', hB'sub, hg'_occ, fun b hb => ?_, fun xs hRxs hheld => ?_⟩
        · obtain ⟨i, vs, y, heq, hq, hy, _⟩ := hitems b hb
          rw [heq]
          exact holdsQ_iff.mpr
            ⟨⟨i, vs, y, rfl, (hqs i vs.length).mp hq⟩, ⟨i, vs, y, rfl, hy⟩⟩
        · refine hs (setF (patch dep xs σ) d x)
            ⟨x, σ, patch dep xs σ, rfl, rfl, hRxs, hx, hD σ (patch dep xs σ) hRxs ▸ hx⟩
            fun b hb => ?_
          exact (holdsQ_iff.mp (hheld b hb)).2
  let B_tot := sigmaPairs (D σ) Bf
  let g_tot := graph (fun p => app (gf (sfst p)) (ssnd p)) B_tot
  refine ⟨B_tot, g_tot, ?_, ⟨U_occ, graph_mem_piSet fun p hp => ?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, b, hb, rfl⟩ := mem_sigmaPairs.mp hp
    unfold piBoundF
    have hS_pi : HasSigmaPairs (D σ) (fun x => Bb (setF σ d x)) :=
      hasSigmaPairs_of_defFun1 (hBbdef.defFun1_setF_max σ)
    rw [dite_eq_left ⟨hDw, hS_pi⟩]
    exact mem_sigmaPairs.mpr ⟨x, hx, b, (hsk x hx).1 b hb, rfl⟩
  · obtain ⟨x, hx, b, hb, rfl⟩ := mem_sigmaPairs.mp hp
    rw [sfst_kpair, ssnd_kpair]
    exact app_mem_of_mem_piSet (hsk x hx).2.1 hb
  · intro p hp
    obtain ⟨x, hx, b, hb, rfl⟩ := mem_sigmaPairs.mp hp
    dsimp only [g_tot]
    rw [app_graph hp, sfst_kpair, ssnd_kpair]
    have hocc : app (gf x) b ∈ˢ U_occ := app_mem_of_mem_piSet (hsk x hx).2.1 hb
    rw [mem_occSpaceQ_iff] at hocc
    obtain ⟨⟨i, n⟩, hin, hgo⟩ := hocc
    obtain ⟨vs, y, hlen, heq_o, hnp, hy⟩ := mem_graphOccs_iff.mp hgo
    exact ⟨i, vs, y, heq_o, (hqs i vs.length).mpr (hlen ▸ hin), hy, hnp⟩
  · intro σ' hR' h'
    rw [piF_eq (hS_B σ' hR'), piV_ext (hD σ σ' hR').symm fun _ _ => rfl]
    refine mem_piV_of_app hf hTy0 (hTy σ' hR') fun x hx => ?_
    let xs : Fin dep → V := fun j => σ' j.val
    have hσ'_eq : patch dep xs σ = σ' := by
      funext k
      by_cases hk : k < dep
      · simp [patch, xs, hk]
      · simp only [patch, hk, ↓reduceDIte]
        exact hRdef.1 σ σ' hR' k (by omega)
    have hres := (hsk x hx).2.2.2 xs (hσ'_eq ▸ hR') fun b hb => ?_
    · rwa [hσ'_eq] at hres
    have hp_mem : kpair x b ∈ˢ B_tot := mem_sigmaPairs.mpr ⟨x, hx, b, hb, rfl⟩
    have hitem := h' (kpair x b) hp_mem
    dsimp only [g_tot] at hitem
    rw [app_graph hp_mem, sfst_kpair, ssnd_kpair] at hitem
    have hocc : app (gf x) b ∈ˢ U_occ := app_mem_of_mem_piSet (hsk x hx).2.1 hb
    rw [mem_occSpaceQ_iff] at hocc
    obtain ⟨⟨i, n⟩, hin, hgo⟩ := hocc
    obtain ⟨vs, y, hlen, heq_o, -, -⟩ := mem_graphOccs_iff.mp hgo
    obtain ⟨i', vs', y', heq', hy'⟩ := hitem
    obtain ⟨rfl, rfl, rfl⟩ := occEncItem_inj (heq_o.symm.trans heq')
    rw [heq_o]
    have hne : i ≠ d := hQd i vs.length ((hqs i vs.length).mpr (hlen ▸ hin))
    refine holdsQ_iff.mpr ⟨⟨i, vs, y, rfl, hlen ▸ hin⟩, ⟨i, vs, y, rfl, ?_⟩⟩
    rw [hσ'_eq]
    simpa [setF, hne] using hy'

/-- The Π bound is a set of the level. -/
theorem SizeOnF.pi {w : Nat} {R : FrameRel V} {d : Nat} {D : (Nat → V) → V}
    (hD : ConstOnF R D) {Bb : (Nat → V) → V} (hB : SizeOnF w (R.underBoth d D) Bb) :
    SizeOnF w R (piBoundF w d D Bb) := by
  intro σ σ₀ hR hw
  unfold piBoundF
  split
  · rename_i hDw
    exact (tg_isGrothendieck hw).sigmaPairs_mem (hDw.1 hw) (fun x hx =>
      hB (setF σ d x) (setF σ₀ d x) ⟨x, σ, σ₀, rfl, rfl, hR, hx, hD σ σ₀ hR ▸ hx⟩ hw) hDw.2
  · exact empty_mem_tg w

/-- **A member hole at its full arity, at hole-free arguments.**
Non-`pt` spines use the singleton occurrence graph `{occEncItem h vs x}`;
`pt`-hitting spines are dropped with `B = ∅` via `FrameRel.PtHitStable`. -/
theorem AccOnF.holeApp {w : Nat} {Q : Nat → Nat → Prop} {R : FrameRel V} {h : Nat}
    {es : List ((Nat → V) → V)} (hQ : Q h es.length) (hes : ∀ e ∈ es, ConstOnF R e)
    (hRhit : R.PtHitStable Q) :
    AccOnF w Q R (fun _ => unitSet) (holeAppF h es) := by
  intro σ σ₀ _ x _ hx
  change x ∈ˢ appList (σ h) (es.map (fun e => e σ)) at hx
  let vs := es.map (fun e => e σ)
  have hQvs : Q h vs.length := by simpa [vs] using hQ
  by_cases hnp : NoPtPrefix (σ h) vs
  · let o := occEncItem h vs x
    let g := graph (fun _ => o) unitSet
    refine ⟨unitSet, g, Subset.refl _,
      ⟨GraphOccs σ h vs.length, graph_mem_piSet fun _ _ => occEncItem_mem_graphOccs hnp hx⟩,
      fun b hb => ?_, fun σ' hR' h' => ?_⟩
    · rw [app_graph hb]
      exact ⟨h, vs, x, rfl, hQvs, hx, hnp⟩
    · show x ∈ˢ appList (σ' h) (es.map (fun e => e σ'))
      have hmap : vs = es.map (fun e => e σ') :=
        List.map_congr_left fun e he => hes e he σ σ' hR'
      rw [← hmap]
      have hi := h' pt pt_mem_unitSet
      dsimp only [g] at hi
      rw [app_graph pt_mem_unitSet] at hi
      obtain ⟨i', vs', y', heq, hy'⟩ := hi
      obtain ⟨rfl, rfl, rfl⟩ := occEncItem_inj heq
      exact hy'
  · let g : V := graph (fun _ => empty) empty
    refine ⟨empty, g, empty_subset _,
      ⟨empty, graph_mem_piSet fun _ hb => absurd hb (not_mem_empty _)⟩,
      fun b hb => absurd hb (not_mem_empty b), fun σ' hR' _ => ?_⟩
    show x ∈ˢ appList (σ' h) (es.map (fun e => e σ'))
    have hmap : vs = es.map (fun e => e σ') :=
      List.map_congr_left fun e he => hes e he σ σ' hR'
    rw [← hmap]
    have hpt : appList (σ h) vs = pt := appList_eq_pt_of_not_noPtPrefix hnp
    rw [hpt] at hx
    exact hRhit σ σ' hR' h vs hQvs hnp x hx

theorem ConstOnF.ptOnF {R : FrameRel V} {a : (Nat → V) → V} (h : ConstOnF R a) : PtOnF R a :=
  fun σ σ' hR hp => h σ σ' hR ▸ hp

theorem PtOnF.of_eqOn {R : FrameRel V} {P : (Nat → V) → Prop}
    (hdom : ∀ σ σ', R σ σ' → P σ ∧ P σ') {a b : (Nat → V) → V}
    (heq : ∀ σ, P σ → a σ = b σ) (hb : PtOnF R b) : PtOnF R a := by
  intro σ σ' hR hp
  rw [heq σ' (hdom σ σ' hR).2]
  rw [heq σ (hdom σ σ' hR).1] at hp
  exact hb σ σ' hR hp

/-- **A Π over a hole-free domain** carries the point as its body does. -/
theorem PtOnF.pi {R : FrameRel V} {d : Nat} {D B : (Nat → V) → V} (hD : ConstOnF R D)
    (hS : ∀ σ σ', R σ σ' →
      HasSigmaPairs (D σ) (fun x => B (setF σ d x)) ∧
      HasSigmaPairs (D σ') (fun x => B (setF σ' d x)))
    (hT : FibTyOnF R d D B) (hB : PtOnF (R.underBoth d D) B) : PtOnF R (piF d D B) := by
  intro σ σ' hR hp
  rw [piF_eq (hS σ σ' hR).1] at hp
  rw [piF_eq (hS σ σ' hR).2, piV_ext (hD σ σ' hR).symm fun _ _ => rfl]
  refine (pt_mem_piV_iff fun x hx => (hT σ σ' hR).2 x (hD σ σ' hR ▸ hx)).mpr fun x hx => ?_
  exact hB (setF σ d x) (setF σ' d x) ⟨x, σ, σ', rfl, rfl, hR, hx, hD σ σ' hR ▸ hx⟩
    ((pt_mem_piV_iff (hT σ σ' hR).1).mp hp x hx)

/-- **A hole at its full arity** never holds the point, so it carries it vacuously. -/
theorem PtOnF.holeApp {Q : Nat → Nat → Prop} {R : FrameRel V} (hfree : PtFreeOnF Q R)
    {h : Nat} {es : List ((Nat → V) → V)} (hQ : Q h es.length) : PtOnF R (holeAppF h es) := by
  intro σ σ' hR hp
  change (pt : V) ∈ˢ appList (σ h) (es.map (fun e => e σ)) at hp
  exact absurd hp (hfree σ σ' hR h (es.map (fun e => e σ)) (by simpa using hQ))

/-- **The Π bound reads what its domain and its body's bound read, but the bound level.** -/
theorem InvOnF.pi {w d : Nat} {Mp : Nat → Prop} {D Bb : (Nat → V) → V} (hD : InvOnF Mp D)
    (hB : InvOnF (fun l => l = d ∨ Mp l) Bb) : InvOnF Mp (piBoundF w d D Bb) := by
  intro σ σ' hag
  have hD' : D σ = D σ' := hD σ σ' hag
  have hb : ∀ x, Bb (setF σ d x) = Bb (setF σ' d x) := by
    intro x
    refine hB _ _ fun l hl => ?_
    unfold setF
    split
    · rfl
    · exact hag l (hl.resolve_left ‹_›)
  unfold piBoundF
  by_cases h1 : SmallAt w (D σ) ∧ HasSigmaPairs (D σ) (fun x => Bb (setF σ d x))
  · have h2 : SmallAt w (D σ') ∧ HasSigmaPairs (D σ') (fun x => Bb (setF σ' d x)) :=
      ⟨hD' ▸ h1.1, h1.2.ext hD' fun x _ => hb x⟩
    rw [dite_eq_left h1, dite_eq_left h2]
    exact sigmaPairs_ext hD' fun x _ => hb x
  · have h2 : ¬ (SmallAt w (D σ') ∧ HasSigmaPairs (D σ') (fun x => Bb (setF σ' d x))) := by
      rintro ⟨hs, hsig⟩
      exact h1 ⟨hD' ▸ hs, hsig.ext hD'.symm fun x _ => (hb x).symm⟩
    rw [dite_eq_right h1, dite_eq_right h2]

end ConLeche.Sem
