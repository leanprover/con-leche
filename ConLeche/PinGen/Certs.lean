module

import all Init.Data.Nat.Gcd
import all Init.Data.Nat.Bitwise.Basic
@[expose] public section

/-!
# Certificate theorems for the pin-certified Nat operations (elab-time)

The characterization certificates of the pin-certified WF-recursive
`Nat` operations, elaborated against the ambient *toolchain* prelude,
where `Nat.div`/`Nat.mod`/… are the real operations.  The *statements*
fix the pinned spellings: guards via the already-certified `Nat.ble`
(never the `Nat.le`/`Nat.lt` `Prop` inductives), numerals via
`Nat.succ`/`Nat.zero` (never `OfNat`), so the model-side consumption
rides the existing `NatOps` literal semantics.

The proofs are written with *controlled* dependencies: no `simp`, no
`decide` — the core lemmas (`Nat.mod_eq` …) are proved with simp steps
whose terms mention `eq_true`/`and_self` and hence `Iff`/`propext`,
which do not exist in the export stream before `Nat.mod`.  Everything
below reduces to `Eq`-rewriting, `Nat`/`Decidable` case analysis, and
prefix-present arithmetic lemmas.  (Constants that are *definitions*
outside the stream prefix are inlined by the generator; a non-prefix
*inductive* aborts the build.)

This module is part of the elab-time pin generator
(`ConLeche/PinGen.lean`); nothing in it is used by the checker at
runtime.  It is deliberately *not* a `module`: the proofs unfold core
definition bodies (`eq_def`, `rfl`-iota) that the module system hides,
and the early stream positions of `Nat.land`/`Nat.lor`/`Nat.xor` (in
the `Init.Prelude` region, before `HAnd`/`AndOp`/`testBit` even exist)
rule out the public bitwise lemma API.  It is built ahead of
`ConLeche/Kernel/NatOpPins.lean` as its own Lake target
(`ConLechePinCerts`, wired via `extraDepTargets`), and the generator
loads it by name into its full-view environment.
-/

namespace ConLeche.PinGen

/- THE DEPRECATED `if_pos`/`if_neg`/`dif_pos`/`dif_neg` (task #328).
Lean v4.34.0-rc2 renamed them `ite_eq_left`/`ite_eq_right`/
`dite_eq_left`/`dite_eq_right` and kept the old names as deprecated
aliases.  This file keeps the OLD spellings on purpose: it is shared by
every pinner (`pinners/*/`), the new names do not exist on v4.33.0, and
the certificate blobs cite these constants by name — respelling them
would change every committed dump.  So the linter is silenced here, and
only here. -/
set_option linter.deprecated false

/-! ## Support lemmas for `Nat.div`/`Nat.mod` -/

/-- One-step unfolding of the fuel-recursive worker (the auto-generated
`eq_def`, coerced through the definitional match reduction at `succ`). -/
private theorem divGoStep (y : Nat) (hy : 0 < y) (f x : Nat)
    (h : x < Nat.succ f) :
    Nat.div.go y hy (Nat.succ f) x h =
      dite (y ≤ x)
        (fun hle => Nat.succ (Nat.div.go y hy f (x - y)
          (Nat.div_rec_fuel_lemma hy hle h)))
        (fun _ => 0) :=
  Nat.div.go.eq_def y hy (Nat.succ f) x h

private theorem modGoStep (y : Nat) (hy : 0 < y) (f x : Nat)
    (h : x < Nat.succ f) :
    Nat.modCore.go y hy (Nat.succ f) x h =
      dite (y ≤ x)
        (fun hle => Nat.modCore.go y hy f (x - y)
          (Nat.div_rec_fuel_lemma hy hle h))
        (fun _ => x) :=
  Nat.modCore.go.eq_def y hy (Nat.succ f) x h

private theorem divGoFuelCongr (y : Nat) (hy : 0 < y) :
    ∀ (f1 x : Nat) (h1 : x < f1) (f2 : Nat) (h2 : x < f2),
      Nat.div.go y hy f1 x h1 = Nat.div.go y hy f2 x h2 := by
  intro f1
  induction f1 with
  | zero => intro x h1 f2 h2; exact absurd h1 (Nat.not_succ_le_zero x)
  | succ f1 ih =>
    intro x h1 f2 h2
    cases f2 with
    | zero => exact absurd h2 (Nat.not_succ_le_zero x)
    | succ f2 =>
      rw [divGoStep, divGoStep]
      match Nat.decLe y x with
      | .isTrue hle =>
        rw [dif_pos hle, dif_pos hle]
        exact congrArg Nat.succ (ih _ _ _ _)
      | .isFalse hnle => rw [dif_neg hnle, dif_neg hnle]

private theorem modGoFuelCongr (y : Nat) (hy : 0 < y) :
    ∀ (f1 x : Nat) (h1 : x < f1) (f2 : Nat) (h2 : x < f2),
      Nat.modCore.go y hy f1 x h1 = Nat.modCore.go y hy f2 x h2 := by
  intro f1
  induction f1 with
  | zero => intro x h1 f2 h2; exact absurd h1 (Nat.not_succ_le_zero x)
  | succ f1 ih =>
    intro x h1 f2 h2
    cases f2 with
    | zero => exact absurd h2 (Nat.not_succ_le_zero x)
    | succ f2 =>
      rw [modGoStep, modGoStep]
      match Nat.decLe y x with
      | .isTrue hle =>
        rw [dif_pos hle, dif_pos hle]
        exact ih _ _ _ _
      | .isFalse hnle => rw [dif_neg hnle, dif_neg hnle]

/-- The dispatcher, unfolded (the auto-generated `eq_def`). -/
private theorem divUnfold (x y : Nat) :
    Nat.div x y =
      dite (0 < y)
        (fun hy => Nat.div.go y hy (Nat.succ x) x (Nat.lt_succ_self x))
        (fun _ => Nat.zero) :=
  Nat.div.eq_def x y

private theorem modCoreUnfold (x y : Nat) :
    Nat.modCore x y =
      dite (0 < y)
        (fun hy => Nat.modCore.go y hy (Nat.succ x) x (Nat.lt_succ_self x))
        (fun _ => x) :=
  Nat.modCore.eq_def x y

/-- `Nat.mod` agrees with `Nat.modCore` (the dispatcher's `x`-match and
`≤`-test collapse against `modCore`'s own tests). -/
private theorem modEqModCore (x y : Nat) (hy : 0 < y) :
    Nat.mod x y = Nat.modCore x y := by
  cases x with
  | zero =>
    show Nat.zero = Nat.modCore Nat.zero y
    rw [modCoreUnfold, dif_pos hy, modGoStep,
      dif_neg (fun hle => absurd (Nat.lt_of_lt_of_le hy hle) (Nat.lt_irrefl Nat.zero))]
  | succ n =>
    show ite (y ≤ Nat.succ n) (Nat.modCore (Nat.succ n) y) (Nat.succ n) = _
    match Nat.decLe y (Nat.succ n) with
    | .isTrue hle => rw [if_pos hle]
    | .isFalse hnle =>
      rw [if_neg hnle, modCoreUnfold, dif_pos hy, modGoStep, dif_neg hnle]

/-! ## The `Nat.div`/`Nat.mod` certificate theorems -/

theorem modRecCert : ∀ (x y : Nat), Nat.ble y x = Bool.true →
    Nat.ble (Nat.succ Nat.zero) y = Bool.true →
    Nat.mod x y = Nat.mod (Nat.sub x y) y := by
  intro x y hyx h1y
  have hy : 0 < y := Nat.le_of_ble_eq_true h1y
  have hxy : y ≤ x := Nat.le_of_ble_eq_true hyx
  rw [modEqModCore x y hy, modEqModCore (Nat.sub x y) y hy,
    modCoreUnfold, modCoreUnfold, dif_pos hy, dif_pos hy,
    modGoStep, dif_pos hxy]
  exact modGoFuelCongr y hy _ _ _ _ _

theorem modBaseGtCert : ∀ (x y : Nat), Nat.ble y x = Bool.false →
    Nat.mod x y = x := by
  intro x y hf
  have hnle : ¬ (y ≤ x) := fun h =>
    Bool.noConfusion ((Nat.ble_eq_true_of_le h).symm.trans hf)
  cases x with
  | zero => rfl
  | succ n =>
    show ite (y ≤ Nat.succ n) (Nat.modCore (Nat.succ n) y) (Nat.succ n) = _
    rw [if_neg hnle]

theorem modBaseZeroCert : ∀ (x y : Nat),
    Nat.ble (Nat.succ Nat.zero) y = Bool.false →
    Nat.mod x y = x := by
  intro x y hf
  have hny : ¬ (0 < y) := fun h =>
    Bool.noConfusion ((Nat.ble_eq_true_of_le h).symm.trans hf)
  cases x with
  | zero => rfl
  | succ n =>
    show ite (y ≤ Nat.succ n) (Nat.modCore (Nat.succ n) y) (Nat.succ n) = _
    match Nat.decLe y (Nat.succ n) with
    | .isTrue hle => rw [if_pos hle, modCoreUnfold, dif_neg hny]
    | .isFalse hnle => rw [if_neg hnle]

theorem divRecCert : ∀ (x y : Nat), Nat.ble y x = Bool.true →
    Nat.ble (Nat.succ Nat.zero) y = Bool.true →
    Nat.div x y = Nat.succ (Nat.div (Nat.sub x y) y) := by
  intro x y hyx h1y
  have hy : 0 < y := Nat.le_of_ble_eq_true h1y
  have hxy : y ≤ x := Nat.le_of_ble_eq_true hyx
  rw [divUnfold, divUnfold, dif_pos hy, dif_pos hy, divGoStep, dif_pos hxy]
  exact congrArg Nat.succ (divGoFuelCongr y hy _ _ _ _ _)

theorem divBaseGtCert : ∀ (x y : Nat), Nat.ble y x = Bool.false →
    Nat.div x y = Nat.zero := by
  intro x y hf
  have hnle : ¬ (y ≤ x) := fun h =>
    Bool.noConfusion ((Nat.ble_eq_true_of_le h).symm.trans hf)
  rw [divUnfold]
  match Nat.decLt 0 y with
  | .isTrue hy => rw [dif_pos hy, divGoStep, dif_neg hnle]
  | .isFalse hny => rw [dif_neg hny]

theorem divBaseZeroCert : ∀ (x y : Nat),
    Nat.ble (Nat.succ Nat.zero) y = Bool.false →
    Nat.div x y = Nat.zero := by
  intro x y hf
  have hny : ¬ (0 < y) := fun h =>
    Bool.noConfusion ((Nat.ble_eq_true_of_le h).symm.trans hf)
  rw [divUnfold, dif_neg hny]

/-! ## `funext`-free unfolding of `WellFounded.Nat.fix`

The WF-recursive operations (`gcd`, the bit operations) compile to
`WellFounded.Nat.fix`, a *fuel*-structural recursor (`fix.go` recurses
on `Nat` fuel and calls `F x (fun y hy => go f y …)`).  The stock
unfolding `WellFounded.Nat.fix_eq` equates `F x g₁ = F x g₂` for an
*opaque* `F` and therefore needs `funext` — whose proof drags in the
`Quot` primitives, which a dependency-sliced stream need not declare
before the operation (task #113: cert residuals must lie in the
operation's own dependency cone).  For each *concrete* body the
recursive occurrences are first-order applications, so a pointwise
congruence hypothesis (`hF`) replaces `funext`: the per-op `hF` proofs
go through the `Decidable` case split of the body's `dite`s
(`dcongr`), never through function extensionality. -/

private theorem dcongr {c : Prop} [inst : Decidable c] {γ : Sort u}
    {t1 t2 : c → γ} {e1 e2 : ¬c → γ}
    (ht : ∀ h, t1 h = t2 h) (he : ∀ h, e1 h = e2 h) :
    dite c t1 e1 = dite c t2 e2 := by
  cases inst with
  | isTrue h => exact ht h
  | isFalse h => exact he h

private theorem natFixGoCongr {α : Sort u} {motive : α → Sort v}
    (h : α → Nat)
    (F : (x : α) → ((y : α) → InvImage Nat.lt h y x → motive y) → motive x)
    (hF : ∀ (x : α) (g1 g2 : (y : α) → InvImage Nat.lt h y x → motive y),
      (∀ y p, g1 y p = g2 y p) → F x g1 = F x g2) :
    ∀ (f1 : Nat) (x : α) (h1 : h x < f1) (f2 : Nat) (h2 : h x < f2),
      WellFounded.Nat.fix.go h F f1 x h1 =
        WellFounded.Nat.fix.go h F f2 x h2 := by
  intro f1
  induction f1 with
  | zero => intro x h1 f2 h2; exact absurd h1 (Nat.not_succ_le_zero (h x))
  | succ f1 ih =>
    intro x h1 f2 h2
    cases f2 with
    | zero => exact absurd h2 (Nat.not_succ_le_zero (h x))
    | succ f2 => exact hF x _ _ (fun y p => ih y _ f2 _)

/-- Since lean4#17478 `WellFounded.Nat.fix h F x` is an outer `Nat.rec` on the fuel
`Nat.eager (h x + 1)` whose steps drop the decrease proof, falling back to
`fix.go h F (h x + 1)` at zero; every stage of it equals that fallback. -/
private theorem natFixRecGo {α : Sort u} {motive : α → Sort v}
    (h : α → Nat)
    (F : (x : α) → ((y : α) → InvImage Nat.lt h y x → motive y) → motive x)
    (hF : ∀ (x : α) (g1 g2 : (y : α) → InvImage Nat.lt h y x → motive y),
      (∀ y p, g1 y p = g2 y p) → F x g1 = F x g2) :
    ∀ (n : Nat) (x : α),
      Nat.rec (motive := fun _ => (x : α) → motive x)
          (fun x => WellFounded.Nat.fix.go h F (h x + 1) x (Nat.lt_succ_self _))
          (fun _ ih x => F x (fun y _ => ih y)) n x =
        WellFounded.Nat.fix.go h F (h x + 1) x (Nat.lt_succ_self _) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    exact hF x _ _ (fun y p => (ih y).trans (natFixGoCongr h F hF _ y _ (h x) _))

/-- The first alternative is the body before lean4#17478 (`fix.go` on the eager fuel), the
second the body after it (see `natFixRecGo`). -/
private theorem natFixUnfold {α : Sort u} {motive : α → Sort v}
    (h : α → Nat)
    (F : (x : α) → ((y : α) → InvImage Nat.lt h y x → motive y) → motive x)
    (hF : ∀ (x : α) (g1 g2 : (y : α) → InvImage Nat.lt h y x → motive y),
      (∀ y p, g1 y p = g2 y p) → F x g1 = F x g2) (x : α) :
    WellFounded.Nat.fix h F x = F x (fun y _ => WellFounded.Nat.fix h F y) := by
  first
  | show WellFounded.Nat.fix.go h F (WellFounded.Nat.eager (h x + 1)) x _ = _
    refine Eq.trans
      (natFixGoCongr h F hF _ x _ (Nat.succ (h x)) (Nat.lt_succ_self _)) ?_
    exact hF x _ _ (fun y p => natFixGoCongr h F hF (h x) y _ _ _)
  | refine (natFixRecGo h F hF (WellFounded.Nat.eager (h x + 1)) x).trans ?_
    exact hF x _ _ (fun y p => (natFixGoCongr h F hF (h x) y _ _ _).trans
      (natFixRecGo h F hF (WellFounded.Nat.eager (h y + 1)) y).symm)

private theorem bleOneFalse {x : Nat}
    (h : Nat.ble (Nat.succ Nat.zero) x = Bool.false) : x = 0 := by
  cases x with
  | zero => rfl
  | succ n => exact Bool.noConfusion h

private theorem bleOneTrue {x : Nat}
    (h : Nat.ble (Nat.succ Nat.zero) x = Bool.true) : x ≠ 0 :=
  fun hz => by rw [hz] at h; exact Bool.noConfusion h

/-! ## The `Nat.gcd` certificate theorems

`Nat.gcd` compiles to `WellFounded.Nat.fix` over the packed `PSigma`
argument; its one-step unfolding comes from `natFixUnfold` (the stock
`Nat.gcd_succ`/`Nat.gcd_zero_left` go through the auto-generated
`gcd.eq_def`, whose proof mentions `funext`). -/

private theorem gcdUnfold (x y : Nat) :
    Nat.gcd x y = if x = 0 then y else Nat.gcd (Nat.mod y x) x := by
  delta Nat.gcd Nat.gcd._unary
  refine Eq.trans (natFixUnfold _ _ ?hF (PSigma.mk (β := fun _ : Nat => Nat) x y)) ?_
  case hF =>
    intro z g1 g2 hg
    cases z with
    | mk n m => exact dcongr (fun _ => rfl) (fun _ => by rw [hg])
  exact rfl

theorem gcdRecCert : ∀ (x y : Nat),
    Nat.ble (Nat.succ Nat.zero) x = Bool.true →
    Nat.gcd x y = Nat.gcd (Nat.mod y x) x := by
  intro x y h1x
  rw [gcdUnfold, if_neg (bleOneTrue h1x)]

theorem gcdBaseCert : ∀ (x y : Nat),
    Nat.ble (Nat.succ Nat.zero) x = Bool.false →
    Nat.gcd x y = y := by
  intro x y h1x
  rw [gcdUnfold, if_pos (bleOneFalse h1x)]

/-! ## The `Nat.shiftLeft`/`Nat.shiftRight` certificate theorems

Both are structurally recursive on the second argument; the guarded
recurrences reduce to the defining iota equations. -/

theorem shiftLeftRecCert : ∀ (x y : Nat),
    Nat.ble (Nat.succ Nat.zero) y = Bool.true →
    Nat.shiftLeft x y =
      Nat.shiftLeft (Nat.mul (Nat.succ (Nat.succ Nat.zero)) x)
        (Nat.sub y (Nat.succ Nat.zero)) := by
  intro x y h1y
  cases y with
  | zero => exact Bool.noConfusion h1y
  | succ m => rfl

theorem shiftLeftBaseCert : ∀ (x y : Nat),
    Nat.ble (Nat.succ Nat.zero) y = Bool.false →
    Nat.shiftLeft x y = x := by
  intro x y h1y
  cases y with
  | zero => rfl
  | succ m => exact Bool.noConfusion h1y

theorem shiftRightRecCert : ∀ (x y : Nat),
    Nat.ble (Nat.succ Nat.zero) y = Bool.true →
    Nat.shiftRight x y =
      Nat.div (Nat.shiftRight x (Nat.sub y (Nat.succ Nat.zero)))
        (Nat.succ (Nat.succ Nat.zero)) := by
  intro x y h1y
  cases y with
  | zero => exact Bool.noConfusion h1y
  | succ m => rfl

theorem shiftRightBaseCert : ∀ (x y : Nat),
    Nat.ble (Nat.succ Nat.zero) y = Bool.false →
    Nat.shiftRight x y = x := by
  intro x y h1y
  cases y with
  | zero => rfl
  | succ m => exact Bool.noConfusion h1y

/-! ## The `Nat.land`/`Nat.lor`/`Nat.xor` certificate theorems

The three bit operations are `Nat.bitwise` at `and`/`or`/`bne`.  The
pinned recurrences characterize the operation *arithmetically* — the
combined bit is `(x%2)*(y%2)` for `and`, `x%2 + y%2 - (x%2)*(y%2)` for
`or`, `(x%2 + y%2) % 2` for `bne` — so the statements mention only
already-certified ground (`add`/`sub`/`mul`/`div`/`mod`), never `Bool`
combinators or `ite`.  The recurrences hold for *all* `x`; the
statements keep the `ble` guard for uniformity with the rest of the
family (the guard is what drives the model-side strong induction).

These operations sit in the `Init.Prelude` region of the stream —
before `HAnd`/`AndOp`, `testBit`, `Trans`, `Lean.RArray` (hence before
everything `omega`/`calc`/the public bitwise API would drag in) — so
the proofs work from `Nat.bitwise.eq_def` and elementary `Nat`
arithmetic only. -/

/-- The one-step unfolding of `Nat.bitwise`, via the `funext`-free
`natFixUnfold` (the auto-generated `Nat.bitwise.eq_def`'s proof
mentions `Subsingleton`, which does not exist in the stream at the bit
operations' `Init.Prelude`-region install points, and
`WellFounded.Nat.fix_eq` mentions `funext`, which a dependency-sliced
stream need not declare; `delta` bypasses the equation compiler). -/
private theorem bitwiseUnfold (f : Bool → Bool → Bool) (x y : Nat) :
    Nat.bitwise f x y =
      if x = 0 then (if f false true = true then y else 0)
      else if y = 0 then (if f true false = true then x else 0)
      else
        if f (decide (x % 2 = 1)) (decide (y % 2 = 1)) = true
        then Nat.bitwise f (x / 2) (y / 2) + Nat.bitwise f (x / 2) (y / 2) + 1
        else Nat.bitwise f (x / 2) (y / 2) + Nat.bitwise f (x / 2) (y / 2) := by
  delta Nat.bitwise Nat.bitwise._unary
  refine Eq.trans (natFixUnfold _ _ ?hF (PSigma.mk (β := fun _ : Nat => Nat) x y)) ?_
  case hF =>
    intro z g1 g2 hg
    cases z with
    | mk n m =>
      refine dcongr (fun _ => rfl) (fun _ => ?_)
      refine dcongr (fun _ => rfl) (fun _ => ?_)
      exact congrArg
        (fun r => if f (decide (n % 2 = 1)) (decide (m % 2 = 1)) = true
          then r + r + 1 else r + r)
        (hg ⟨n / 2, m / 2⟩ _)
  exact rfl

private theorem bitwiseStep (f : Bool → Bool → Bool) (x y : Nat)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    Nat.bitwise f x y =
      (if f (decide (x % 2 = 1)) (decide (y % 2 = 1)) = true
       then Nat.bitwise f (x / 2) (y / 2) + Nat.bitwise f (x / 2) (y / 2) + 1
       else Nat.bitwise f (x / 2) (y / 2) + Nat.bitwise f (x / 2) (y / 2)) := by
  rw [bitwiseUnfold f x y, if_neg hx, if_neg hy]

private theorem bitwiseZeroLeft (f : Bool → Bool → Bool) (y : Nat) :
    Nat.bitwise f 0 y = if f false true = true then y else 0 := by
  rw [bitwiseUnfold, if_pos rfl]

private theorem bitwiseZeroRight (f : Bool → Bool → Bool) (x : Nat)
    (hx : x ≠ 0) :
    Nat.bitwise f x 0 = if f true false = true then x else 0 := by
  rw [bitwiseUnfold, if_neg hx, if_pos rfl]

/-- `v + v = 2 * v` at prefix level. -/
private theorem twoMul (v : Nat) : v + v = 2 * v :=
  (Nat.two_mul v).symm

/-- `2 * (v / 2) + v % 2 = v` at prefix level. -/
private theorem divAddMod (v : Nat) : 2 * (v / 2) + v % 2 = v :=
  Nat.div_add_mod v 2

theorem landRecCert : ∀ (x y : Nat),
    Nat.ble (Nat.succ Nat.zero) x = Bool.true →
    Nat.land x y =
      Nat.add
        (Nat.mul (Nat.succ (Nat.succ Nat.zero))
          (Nat.land (Nat.div x (Nat.succ (Nat.succ Nat.zero)))
            (Nat.div y (Nat.succ (Nat.succ Nat.zero)))))
        (Nat.mul (Nat.mod x (Nat.succ (Nat.succ Nat.zero)))
          (Nat.mod y (Nat.succ (Nat.succ Nat.zero)))) := by
  intro x y h1x
  have hx := bleOneTrue h1x
  show Nat.bitwise and x y =
    2 * Nat.bitwise and (x / 2) (y / 2) + (x % 2) * (y % 2)
  by_cases hy : y = 0
  · subst hy
    rw [bitwiseZeroRight and x hx, Nat.zero_div]
    have hres : Nat.bitwise and (x / 2) 0 = 0 := by
      by_cases hz : x / 2 = 0
      · rw [hz, bitwiseZeroLeft]
        exact rfl
      · rw [bitwiseZeroRight and _ hz]
        exact rfl
    rw [hres]
    exact rfl
  · rw [bitwiseStep and x y hx hy]
    rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy2 | hy2 <;>
      rw [hx2, hy2, twoMul] <;> exact rfl

theorem landBaseCert : ∀ (x y : Nat),
    Nat.ble (Nat.succ Nat.zero) x = Bool.false →
    Nat.land x y = Nat.zero := by
  intro x y h1x
  have hx := bleOneFalse h1x
  subst hx
  show Nat.bitwise and 0 y = 0
  rw [bitwiseZeroLeft]
  exact rfl

theorem lorRecCert : ∀ (x y : Nat),
    Nat.ble (Nat.succ Nat.zero) x = Bool.true →
    Nat.lor x y =
      Nat.add
        (Nat.mul (Nat.succ (Nat.succ Nat.zero))
          (Nat.lor (Nat.div x (Nat.succ (Nat.succ Nat.zero)))
            (Nat.div y (Nat.succ (Nat.succ Nat.zero)))))
        (Nat.sub
          (Nat.add (Nat.mod x (Nat.succ (Nat.succ Nat.zero)))
            (Nat.mod y (Nat.succ (Nat.succ Nat.zero))))
          (Nat.mul (Nat.mod x (Nat.succ (Nat.succ Nat.zero)))
            (Nat.mod y (Nat.succ (Nat.succ Nat.zero))))) := by
  intro x y h1x
  have hx := bleOneTrue h1x
  show Nat.bitwise or x y =
    2 * Nat.bitwise or (x / 2) (y / 2) + (x % 2 + y % 2 - (x % 2) * (y % 2))
  by_cases hy : y = 0
  · subst hy
    rw [bitwiseZeroRight or x hx, Nat.zero_div]
    have hres : Nat.bitwise or (x / 2) 0 = x / 2 := by
      by_cases hz : x / 2 = 0
      · rw [hz, bitwiseZeroLeft]
        exact rfl
      · rw [bitwiseZeroRight or _ hz]
        exact rfl
    rw [hres]
    show x = 2 * (x / 2) + x % 2
    exact (divAddMod x).symm
  · rw [bitwiseStep or x y hx hy]
    rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy2 | hy2 <;>
      rw [hx2, hy2, twoMul] <;> exact rfl

theorem lorBaseCert : ∀ (x y : Nat),
    Nat.ble (Nat.succ Nat.zero) x = Bool.false →
    Nat.lor x y = y := by
  intro x y h1x
  have hx := bleOneFalse h1x
  subst hx
  show Nat.bitwise or 0 y = y
  rw [bitwiseZeroLeft]
  exact rfl

theorem xorRecCert : ∀ (x y : Nat),
    Nat.ble (Nat.succ Nat.zero) x = Bool.true →
    Nat.xor x y =
      Nat.add
        (Nat.mul (Nat.succ (Nat.succ Nat.zero))
          (Nat.xor (Nat.div x (Nat.succ (Nat.succ Nat.zero)))
            (Nat.div y (Nat.succ (Nat.succ Nat.zero)))))
        (Nat.mod
          (Nat.add (Nat.mod x (Nat.succ (Nat.succ Nat.zero)))
            (Nat.mod y (Nat.succ (Nat.succ Nat.zero))))
          (Nat.succ (Nat.succ Nat.zero))) := by
  intro x y h1x
  have hx := bleOneTrue h1x
  show Nat.bitwise bne x y =
    2 * Nat.bitwise bne (x / 2) (y / 2) + (x % 2 + y % 2) % 2
  by_cases hy : y = 0
  · subst hy
    rw [bitwiseZeroRight bne x hx, Nat.zero_div]
    have hres : Nat.bitwise bne (x / 2) 0 = x / 2 := by
      by_cases hz : x / 2 = 0
      · rw [hz, bitwiseZeroLeft]
        exact rfl
      · rw [bitwiseZeroRight bne _ hz]
        exact rfl
    rw [hres]
    have hmm : (x % 2) % 2 = x % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;> rw [hx2]
    show x = 2 * (x / 2) + (x % 2 + 0) % 2
    rw [Nat.add_zero, hmm]
    exact (divAddMod x).symm
  · rw [bitwiseStep bne x y hx hy]
    rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy2 | hy2 <;>
      rw [hx2, hy2, twoMul] <;> exact rfl

theorem xorBaseCert : ∀ (x y : Nat),
    Nat.ble (Nat.succ Nat.zero) x = Bool.false →
    Nat.xor x y = y := by
  intro x y h1x
  have hx := bleOneFalse h1x
  subst hx
  show Nat.bitwise bne 0 y = y
  rw [bitwiseZeroLeft]
  exact rfl

/-! ## The UTF-8 certificates of the string literal (task #657)

A string literal means `String.ofByteArray` of its UTF-8 bytes and the proof point; for that
pair to be a member of `String` the model needs `ByteArray.IsValidUTF8` of the bytes.  These six
theorems give it: the empty byte list is valid, and a valid list stays valid when one
character's encoding (one of the five ranges of `String.utf8EncodeChar`, the code point `n`
bounded by `Nat.ble`) is put in front.  Their statements are hand-pinned in
`ConLeche/Kernel/Checker.lean` (`strCertStmts`) and read only `ByteArray.IsValidUTF8`,
`ByteArray.mk`, `Array.mk`, `List`, `UInt8`, `UInt8.ofNat` and the certified `Nat` operations;
the checker checks them at `String`'s install.  The proofs exhibit the character
`Char.ofNatAux n _` and use only `String`'s dependency cone.  The one toolchain difference
(`List.utf8Encode` is `⟨⟨…⟩⟩` from lean4 master 2026-11, the `List.toByteArray` push loop
before) is `utf8EncCons`'s two alternatives. -/

theorem utf8AppendNil {α : Type} (l : List α) : List.append l [] = l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem utf8AppendAssoc {α : Type} (a b c : List α) :
    List.append (List.append a b) c = List.append a (List.append b c) := by
  induction a with
  | nil => rfl
  | cons x a ih => exact congrArg (List.cons x) ih

theorem utf8ConcatEq {α : Type} (l : List α) (b : α) : l.concat b = List.append l [b] := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem utf8LoopEq (xs : List UInt8) : ∀ r : ByteArray,
    (List.toByteArray.loop xs r).data.toList = List.append r.data.toList xs := by
  induction xs with
  | nil => intro r; exact (utf8AppendNil _).symm
  | cons b xs ih =>
    intro r
    exact Eq.trans (ih (r.push b))
      (Eq.trans (congrArg (fun x => List.append x xs) (utf8ConcatEq r.data.toList b))
        (utf8AppendAssoc _ _ _))

theorem utf8EncCons (c : Char) (m : List Char) :
    (List.utf8Encode (c :: m)).data.toList =
      List.append (String.utf8EncodeChar c) (List.utf8Encode m).data.toList := by
  first
  | exact rfl
  | exact Eq.trans (utf8LoopEq _ ByteArray.empty)
      (congrArg (List.append (String.utf8EncodeChar c)) (utf8LoopEq _ ByteArray.empty).symm)

theorem utf8ConsChar {l : List UInt8} (c : Char) (bs : List UInt8)
    (hc : String.utf8EncodeChar c = bs) :
    ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk l)) →
    ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk (List.append bs l))) :=
  fun h => match h with
  | .intro m hm =>
    .intro (c :: m)
      (Eq.trans
        (congrArg (fun x => ByteArray.mk (Array.mk (List.append x l))) hc.symm)
        (Eq.trans
          (congrArg (fun y => ByteArray.mk (Array.mk (List.append (String.utf8EncodeChar c) y)))
            (congrArg (fun b => b.data.toList) hm))
          (congrArg (fun y => ByteArray.mk (Array.mk y)) (utf8EncCons c m).symm)))

theorem utf8LeOf (a b : Nat) (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

theorem utf8NotLe (n k : Nat) (h : Nat.ble (Nat.succ k) n = true) : ¬ n ≤ k :=
  fun h' => Nat.not_succ_le_self k (Nat.le_trans (Nat.le_of_ble_eq_true h) h')

theorem utf8EmptyCert : ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk (@List.nil UInt8))) :=
  .intro [] rfl

theorem utf8Cert1 : ∀ (n : Nat) (l : List UInt8), Nat.ble n (nat_lit 127) = true →
    ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk l)) →
    ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk (List.cons (UInt8.ofNat n) l))) :=
  fun n _ h1 => utf8ConsChar (Char.ofNatAux n (Or.inl (Nat.lt_of_le_of_lt (utf8LeOf _ _ h1)
      (Nat.le_of_ble_eq_true rfl)))) [UInt8.ofNat n] (if_pos (utf8LeOf _ _ h1))

theorem utf8Cert2 : ∀ (n : Nat) (l : List UInt8), Nat.ble (nat_lit 128) n = true →
    Nat.ble n (nat_lit 2047) = true →
    ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk l)) →
    ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk
      (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div n (nat_lit 64)) (nat_lit 32)) (nat_lit 192)))
        (List.cons (UInt8.ofNat (Nat.add (Nat.mod n (nat_lit 64)) (nat_lit 128))) l)))) :=
  fun n _ h1 h2 => utf8ConsChar (Char.ofNatAux n (Or.inl (Nat.lt_of_le_of_lt (utf8LeOf _ _ h2)
      (Nat.le_of_ble_eq_true rfl)))) _
    (Eq.trans (if_neg (utf8NotLe n 127 h1)) (if_pos (utf8LeOf _ _ h2)))

theorem utf8Cert3a : ∀ (n : Nat) (l : List UInt8), Nat.ble (nat_lit 2048) n = true →
    Nat.ble n (nat_lit 55295) = true →
    ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk l)) →
    ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk
      (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div n (nat_lit 4096)) (nat_lit 16)) (nat_lit 224)))
        (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div n (nat_lit 64)) (nat_lit 64)) (nat_lit 128)))
          (List.cons (UInt8.ofNat (Nat.add (Nat.mod n (nat_lit 64)) (nat_lit 128))) l))))) :=
  fun n _ h1 h2 => utf8ConsChar (Char.ofNatAux n (Or.inl (Nat.lt_of_le_of_lt (utf8LeOf _ _ h2)
      (Nat.le_of_ble_eq_true rfl)))) _
    (Eq.trans (if_neg (utf8NotLe n 127 (Nat.ble_eq_true_of_le
        (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (utf8LeOf _ _ h1)))))
      (Eq.trans (if_neg (utf8NotLe n 2047 h1))
        (if_pos (Nat.le_trans (utf8LeOf _ _ h2) (Nat.le_of_ble_eq_true rfl)))))

theorem utf8Cert3b : ∀ (n : Nat) (l : List UInt8), Nat.ble (nat_lit 57344) n = true →
    Nat.ble n (nat_lit 65535) = true →
    ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk l)) →
    ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk
      (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div n (nat_lit 4096)) (nat_lit 16)) (nat_lit 224)))
        (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div n (nat_lit 64)) (nat_lit 64)) (nat_lit 128)))
          (List.cons (UInt8.ofNat (Nat.add (Nat.mod n (nat_lit 64)) (nat_lit 128))) l))))) :=
  fun n _ h1 h2 => utf8ConsChar (Char.ofNatAux n (Or.inr ⟨utf8LeOf _ _ h1,
      Nat.lt_of_le_of_lt (utf8LeOf _ _ h2) (Nat.le_of_ble_eq_true rfl)⟩)) _
    (Eq.trans (if_neg (utf8NotLe n 127 (Nat.ble_eq_true_of_le
        (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (utf8LeOf _ _ h1)))))
      (Eq.trans (if_neg (utf8NotLe n 2047 (Nat.ble_eq_true_of_le
          (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (utf8LeOf _ _ h1)))))
        (if_pos (utf8LeOf _ _ h2))))

theorem utf8Cert4 : ∀ (n : Nat) (l : List UInt8), Nat.ble (nat_lit 65536) n = true →
    Nat.ble n (nat_lit 1114111) = true →
    ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk l)) →
    ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk
      (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div n (nat_lit 262144)) (nat_lit 8)) (nat_lit 240)))
        (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div n (nat_lit 4096)) (nat_lit 64)) (nat_lit 128)))
          (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div n (nat_lit 64)) (nat_lit 64)) (nat_lit 128)))
            (List.cons (UInt8.ofNat (Nat.add (Nat.mod n (nat_lit 64)) (nat_lit 128))) l)))))) :=
  fun n _ h1 h2 =>
  have g : ∀ k, Nat.ble k (nat_lit 65535) = true → Nat.ble (Nat.succ k) n = true :=
    fun _ hk => Nat.ble_eq_true_of_le
      (Nat.le_trans (Nat.succ_le_succ (utf8LeOf _ _ hk)) (utf8LeOf _ _ h1))
  utf8ConsChar (Char.ofNatAux n (Or.inr ⟨Nat.le_trans (Nat.le_of_ble_eq_true rfl) (utf8LeOf _ _ h1),
      Nat.lt_of_le_of_lt (utf8LeOf _ _ h2) (Nat.le_of_ble_eq_true rfl)⟩)) _
    (Eq.trans (if_neg (utf8NotLe n 127 (g 127 rfl)))
      (Eq.trans (if_neg (utf8NotLe n 2047 (g 2047 rfl))) (if_neg (utf8NotLe n 65535 (g 65535 rfl)))))

/-! ## The `String.ofList` and `Char.ofNat` certificates of the old string-literal rule (task #662)

The old string-literal rule spells a literal `String.ofList` of its characters, `Char.ofNat` of
each code point.  Each of the two names is certified at its own install, over its own dependency
cone.  `String.ofList`'s six certificates are stated for a general character `c`, its code point
read through the projections `c.val.toBitVec.toFin.val` (`code`): the empty list encodes to no
bytes, and a character whose code point lies in one of the five ranges of
`String.utf8EncodeChar` (bounded by `Nat.ble`, as in the UTF-8 certificates above) puts its
encoding in front of the rest's bytes (`utf8EncCons`; `String`/`ByteArray`/`Array` structure η
with proof irrelevance closes).  `Char.ofNat`'s two give back the code point on the valid ranges.
Their proofs never name `Char.ofNat`: `charOfNatCode` is stated over the `dite` of its value, so
the certificate's own statement is reached only by the final comparison, and a nonstandard
`Char.ofNat` fails it instead of a step inside the proof. -/

local notation:max "code(" c ")" => Fin.val (BitVec.toFin (UInt32.toBitVec (Char.val c)))

theorem ofListStrCongr (s : String) (b : ByteArray) (e : s.toByteArray = b)
    (h : ByteArray.IsValidUTF8 b) : s = String.ofByteArray b h :=
  @Eq.rec ByteArray s.toByteArray
    (fun b _ => ∀ h : ByteArray.IsValidUTF8 b, s = String.ofByteArray b h)
    (fun _ => rfl) b e h

theorem ofListCons (c : Char) (l : List Char) (t bs : List UInt8)
    (h' : ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk t)))
    (heq : String.ofList l = String.ofByteArray (ByteArray.mk (Array.mk t)) h')
    (hc : String.utf8EncodeChar c = bs)
    (h : ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk (List.append bs t)))) :
    String.ofList (List.cons c l) =
      String.ofByteArray (ByteArray.mk (Array.mk (List.append bs t))) h :=
  ofListStrCongr _ _
    (congrArg (fun y => ByteArray.mk (Array.mk y))
      (Eq.trans (utf8EncCons c l)
        (Eq.trans
          (congrArg (fun x => List.append x (List.utf8Encode l).data.toList) hc)
          (congrArg (List.append bs)
            (congrArg (fun s => s.toByteArray.data.toList) heq)))) :
      (String.ofList (List.cons c l)).toByteArray =
        ByteArray.mk (Array.mk (List.append bs t)))
    h

theorem ofListNilCert : ∀ (h : ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk (@List.nil UInt8)))),
    String.ofList (@List.nil Char) = String.ofByteArray (ByteArray.mk (Array.mk (@List.nil UInt8))) h :=
  fun h => ofListStrCongr _ _ rfl h

theorem ofListCert1 : ∀ (c : Char) (l : List Char) (t : List UInt8)
    (h' : ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk t))),
    String.ofList l = String.ofByteArray (ByteArray.mk (Array.mk t)) h' →
    Nat.ble code(c) (nat_lit 127) = true →
    ∀ (h : ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk (List.cons (UInt8.ofNat code(c)) t)))),
    String.ofList (List.cons c l) =
      String.ofByteArray (ByteArray.mk (Array.mk (List.cons (UInt8.ofNat code(c)) t))) h :=
  fun c l t h' heq h1 h => ofListCons c l t [UInt8.ofNat code(c)] h' heq (if_pos (utf8LeOf _ _ h1)) h

theorem ofListCert2 : ∀ (c : Char) (l : List Char) (t : List UInt8)
    (h' : ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk t))),
    String.ofList l = String.ofByteArray (ByteArray.mk (Array.mk t)) h' →
    Nat.ble (nat_lit 128) code(c) = true →
    Nat.ble code(c) (nat_lit 2047) = true →
    ∀ (h : ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk
      (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div code(c) (nat_lit 64)) (nat_lit 32)) (nat_lit 192)))
        (List.cons (UInt8.ofNat (Nat.add (Nat.mod code(c) (nat_lit 64)) (nat_lit 128))) t))))),
    String.ofList (List.cons c l) =
      String.ofByteArray (ByteArray.mk (Array.mk
        (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div code(c) (nat_lit 64)) (nat_lit 32)) (nat_lit 192)))
          (List.cons (UInt8.ofNat (Nat.add (Nat.mod code(c) (nat_lit 64)) (nat_lit 128))) t)))) h :=
  fun c l t h' heq h1 h2 h => ofListCons c l t _ h' heq
    (Eq.trans (if_neg (utf8NotLe code(c) 127 h1)) (if_pos (utf8LeOf _ _ h2))) h

theorem ofListCert3a : ∀ (c : Char) (l : List Char) (t : List UInt8)
    (h' : ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk t))),
    String.ofList l = String.ofByteArray (ByteArray.mk (Array.mk t)) h' →
    Nat.ble (nat_lit 2048) code(c) = true →
    Nat.ble code(c) (nat_lit 55295) = true →
    ∀ (h : ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk
      (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div code(c) (nat_lit 4096)) (nat_lit 16)) (nat_lit 224)))
        (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div code(c) (nat_lit 64)) (nat_lit 64)) (nat_lit 128)))
          (List.cons (UInt8.ofNat (Nat.add (Nat.mod code(c) (nat_lit 64)) (nat_lit 128))) t)))))),
    String.ofList (List.cons c l) =
      String.ofByteArray (ByteArray.mk (Array.mk
        (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div code(c) (nat_lit 4096)) (nat_lit 16)) (nat_lit 224)))
          (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div code(c) (nat_lit 64)) (nat_lit 64)) (nat_lit 128)))
            (List.cons (UInt8.ofNat (Nat.add (Nat.mod code(c) (nat_lit 64)) (nat_lit 128))) t))))) h :=
  fun c l t h' heq h1 h2 h => ofListCons c l t _ h' heq
    (Eq.trans (if_neg (utf8NotLe code(c) 127 (Nat.ble_eq_true_of_le
        (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (utf8LeOf _ _ h1)))))
      (Eq.trans (if_neg (utf8NotLe code(c) 2047 h1))
        (if_pos (Nat.le_trans (utf8LeOf _ _ h2) (Nat.le_of_ble_eq_true rfl))))) h

theorem ofListCert3b : ∀ (c : Char) (l : List Char) (t : List UInt8)
    (h' : ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk t))),
    String.ofList l = String.ofByteArray (ByteArray.mk (Array.mk t)) h' →
    Nat.ble (nat_lit 57344) code(c) = true →
    Nat.ble code(c) (nat_lit 65535) = true →
    ∀ (h : ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk
      (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div code(c) (nat_lit 4096)) (nat_lit 16)) (nat_lit 224)))
        (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div code(c) (nat_lit 64)) (nat_lit 64)) (nat_lit 128)))
          (List.cons (UInt8.ofNat (Nat.add (Nat.mod code(c) (nat_lit 64)) (nat_lit 128))) t)))))),
    String.ofList (List.cons c l) =
      String.ofByteArray (ByteArray.mk (Array.mk
        (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div code(c) (nat_lit 4096)) (nat_lit 16)) (nat_lit 224)))
          (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div code(c) (nat_lit 64)) (nat_lit 64)) (nat_lit 128)))
            (List.cons (UInt8.ofNat (Nat.add (Nat.mod code(c) (nat_lit 64)) (nat_lit 128))) t))))) h :=
  fun c l t h' heq h1 h2 h => ofListCons c l t _ h' heq
    (Eq.trans (if_neg (utf8NotLe code(c) 127 (Nat.ble_eq_true_of_le
        (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (utf8LeOf _ _ h1)))))
      (Eq.trans (if_neg (utf8NotLe code(c) 2047 (Nat.ble_eq_true_of_le
          (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (utf8LeOf _ _ h1)))))
        (if_pos (utf8LeOf _ _ h2)))) h

theorem ofListCert4 : ∀ (c : Char) (l : List Char) (t : List UInt8)
    (h' : ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk t))),
    String.ofList l = String.ofByteArray (ByteArray.mk (Array.mk t)) h' →
    Nat.ble (nat_lit 65536) code(c) = true →
    Nat.ble code(c) (nat_lit 1114111) = true →
    ∀ (h : ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk
      (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div code(c) (nat_lit 262144)) (nat_lit 8)) (nat_lit 240)))
        (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div code(c) (nat_lit 4096)) (nat_lit 64)) (nat_lit 128)))
          (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div code(c) (nat_lit 64)) (nat_lit 64)) (nat_lit 128)))
            (List.cons (UInt8.ofNat (Nat.add (Nat.mod code(c) (nat_lit 64)) (nat_lit 128))) t))))))),
    String.ofList (List.cons c l) =
      String.ofByteArray (ByteArray.mk (Array.mk
        (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div code(c) (nat_lit 262144)) (nat_lit 8)) (nat_lit 240)))
          (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div code(c) (nat_lit 4096)) (nat_lit 64)) (nat_lit 128)))
            (List.cons (UInt8.ofNat (Nat.add (Nat.mod (Nat.div code(c) (nat_lit 64)) (nat_lit 64)) (nat_lit 128)))
              (List.cons (UInt8.ofNat (Nat.add (Nat.mod code(c) (nat_lit 64)) (nat_lit 128))) t)))))) h :=
  fun c l t h' heq h1 _h2 h =>
  have g : ∀ k, Nat.ble k (nat_lit 65535) = true → Nat.ble (Nat.succ k) code(c) = true :=
    fun _ hk => Nat.ble_eq_true_of_le
      (Nat.le_trans (Nat.succ_le_succ (utf8LeOf _ _ hk)) (utf8LeOf _ _ h1))
  ofListCons c l t _ h' heq
    (Eq.trans (if_neg (utf8NotLe code(c) 127 (g 127 rfl)))
      (Eq.trans (if_neg (utf8NotLe code(c) 2047 (g 2047 rfl)))
        (if_neg (utf8NotLe code(c) 65535 (g 65535 rfl)))))
    h

/-- `Char.ofNat`'s value at a valid code point, over the `dite` it is: the code point back.  Its
statement does not name `Char.ofNat`; the instance and the other branch are its value's. -/
theorem charOfNatCode (n : Nat) (hv : Nat.isValidChar n) {inst : Decidable (Nat.isValidChar n)}
    (e : ¬ Nat.isValidChar n → Char) :
    code(@dite Char (Nat.isValidChar n) inst (fun h => Char.ofNatAux n h) e) = n :=
  congrArg (fun c => code(c)) (@dif_pos (Nat.isValidChar n) inst hv Char _ e)

theorem charOfNatCert1 : ∀ (n : Nat), Nat.ble n (nat_lit 55295) = true →
    code(Char.ofNat n) = n :=
  fun n h1 => charOfNatCode n
    (Or.inl (Nat.lt_of_le_of_lt (utf8LeOf _ _ h1) (Nat.le_of_ble_eq_true rfl))) _

theorem charOfNatCert2 : ∀ (n : Nat), Nat.ble (nat_lit 57344) n = true →
    Nat.ble n (nat_lit 1114111) = true → code(Char.ofNat n) = n :=
  fun n h1 h2 => charOfNatCode n
    (Or.inr ⟨utf8LeOf _ _ h1,
      Nat.lt_of_le_of_lt (utf8LeOf _ _ h2) (Nat.le_of_ble_eq_true rfl)⟩) _

end ConLeche.PinGen
