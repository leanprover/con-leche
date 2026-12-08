module

import ConLeche.Kernel.TypeChecker
import ConLeche.Verify.Shift
import ConLeche.Verify.PropRead
import ConLeche.Verify.EnvWF
import ConLeche.Verify.InstLevels
public import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Knot
import ConLeche.Verify.KnotInduct
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Abstract
import ConLeche.Verify.InstSpine
import ConLeche.Verify.IotaReduct
public section

/-!
# Depth invariance of the checker core

The checker core threads a binder depth, used only to name freshly
opened `fvar`s.  This module proves that every entry point's *result*
is independent of the ambient depth, for inputs well-scoped at both
depths — the theorem that justifies memoizing the executed knot
(`ConLeche/Cached/CoreC.lean`) under depth-free keys.

The proof is a bisimulation: a run at depth `d` on `e` is matched
against the run at depth `d + 1` on `shiftFrom p e` (all `fvar`s at
indices `≥ p` bumped by one, `p ≤ d` the shift point); the two runs
step in lock-step, results relating by the shift.  One claim per core
entry point, over an arbitrary record (`ShiftClaims r`), one helper lemma
per record-parameterized body helper (against that record), one fixpoint
induction at the knot (`shiftClaims`, `knot_induct_le` with two-point
admissibility).  Setting `p := d` and shrinking with `shiftFrom_eq_self`
turns the bisimulation into
`whnfCore mode eager env (d+1) e = whnfCore mode eager env d e` for `e` scoped at
`d`, and chaining walks any two well-scoped depths
(`whnfCore_depth_inv` and friends).
-/

namespace ConLeche

variable {mode : CheckMode} {eager : Bool}

open Expr Lean.Order

/-! ## `Except` bind relators -/

/-- Relate two `CheckM` binds: scrutinees related by a value map,
continuations pointwise by a result map. -/
private theorem bind_rel {α α' β β' : Type} {x : CheckM α} {x' : CheckM α'}
    {g : α → CheckM β} {g' : α' → CheckM β'} (σx : α → α') (σ : β → β')
    (hx : x' = x.map σx)
    (hg : ∀ a, x = .ok a → g' (σx a) = (g a).map σ) :
    x' >>= g' = (x >>= g).map σ := by
  subst hx
  cases x with
  | error err => rfl
  | ok a => exact hg a rfl

/-- `bind_rel` with an unchanged scrutinee. -/
private theorem bind_rel_eq {α β β' : Type} {x x' : CheckM α}
    {g : α → CheckM β} {g' : α → CheckM β'} (σ : β → β')
    (hx : x' = x)
    (hg : ∀ a, x = .ok a → g' a = (g a).map σ) :
    x' >>= g' = (x >>= g).map σ := by
  subst hx
  cases x' with
  | error err => rfl
  | ok a => exact hg a rfl

/-- Relate two `CheckM` binds with equal results (the `Bool`-valued
claims): scrutinees related by a value map, continuations equal. -/
private theorem bind_congr {α α' β : Type} {x : CheckM α} {x' : CheckM α'}
    {g : α → CheckM β} {g' : α' → CheckM β} (σx : α → α')
    (hx : x' = x.map σx)
    (hg : ∀ a, x = .ok a → g' (σx a) = g a) :
    x' >>= g' = x >>= g := by
  subst hx
  cases x with
  | error err => rfl
  | ok a => exact hg a rfl

/-- `bind_congr` with an unchanged scrutinee. -/
private theorem bind_congr_eq {α β : Type} {x x' : CheckM α}
    {g g' : α → CheckM β}
    (hx : x' = x)
    (hg : ∀ a, x = .ok a → g' a = g a) :
    x' >>= g' = x >>= g := by
  subst hx
  cases x' with
  | error err => rfl
  | ok a => exact hg a rfl

@[local simp]
private theorem map_ok {α β : Type} (σ : α → β) (a : α) :
    (Except.ok a : CheckM α).map σ = .ok (σ a) := rfl

/-- Congruence for `if` with a common condition. -/
private theorem ite_congr' {α : Sort _} {c : Prop} [Decidable c]
    {x y x' y' : α} (hx : c → x' = x) (hy : ¬ c → y' = y) :
    (if c then x' else y') = (if c then x else y) := by
  split
  next h => exact hx h
  next h => exact hy h

/-- Congruence for `if` with a common condition, under a result map. -/
private theorem ite_rel {β β' : Type} {c : Prop} [Decidable c]
    {x' y' : CheckM β'} {x y : CheckM β} (σ : β → β')
    (hx : c → x' = x.map σ) (hy : ¬ c → y' = y.map σ) :
    (if c then x' else y') = (if c then x else y).map σ := by
  split
  next h => exact hx h
  next h => exact hy h

/-! ## Small shift facts about the checker's syntactic helpers -/

/-- The index of a shifted `fvar`. -/
private def shiftIdx (p i : Nat) : Nat := if p ≤ i then i + 1 else i

/-- The annotation of a shifted `fvar`. -/
private def shiftTy (p i : Nat) (ty : Expr) : Expr :=
  if p ≤ i then shiftFrom p ty else ty

/-- `shiftFrom` on an `fvar`, in constructor-headed form (so that
`match`es on shifted scrutinees reduce). -/
private theorem shiftFrom_fvar (p idx : Nat) (ty : Expr) :
    shiftFrom p (.fvar idx ty) =
      .fvar (shiftIdx p idx) (shiftTy p idx ty) := by
  by_cases h : p ≤ idx <;>
    simp [shiftFrom, shiftIdx, shiftTy, h, ge_iff_le]

private theorem shiftIdx_beq (p i j : Nat) :
    (shiftIdx p i == shiftIdx p j) = (i == j) := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [beq_iff_eq, beq_iff_eq]
  simp only [shiftIdx]
  by_cases hi : p ≤ i <;> by_cases hj : p ≤ j <;>
    simp only [hi, hj, ite_true, ite_false] <;> omega

/-- Shifting a freshly opened `fvar` at depth `d ≥ p`. -/
private theorem shiftFrom_fvar_ge {p d : Nat} (h : p ≤ d)
    (ty : Expr) :
    shiftFrom p (.fvar d ty) = .fvar (d + 1) (shiftFrom p ty) := by
  simp [shiftFrom, ge_iff_le, h]

/-- `shiftFrom` distributes over `app` (definitional; a targeted simp
lemma that leaves `fvar` leaves to `shiftFrom_fvar`). -/
private theorem shiftFrom_app (p : Nat) (f a : Expr) :
    shiftFrom p (.app f a) = .app (shiftFrom p f) (shiftFrom p a) := rfl

/-- `getD` with the (shift-invariant) `bvar 0` default commutes with
mapping the shift. -/
private theorem getD_map_shiftFrom (p : Nat) :
    ∀ (l : List Expr) (n : Nat),
      (l.map (shiftFrom p)).getD n (.bvar 0) =
        shiftFrom p (l.getD n (.bvar 0)) := by
  intro l
  induction l with
  | nil => intro n; rfl
  | cons x xs ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => simpa [List.getD] using ih n

/-- `isCtorApp` only reads head constants, which shifting preserves. -/
private theorem isCtorApp_shiftFrom {env : Env} (p : Nat) (e : Expr) :
    isCtorApp env (shiftFrom p e) = isCtorApp env e := by
  unfold isCtorApp
  rw [getAppFn_shiftFrom]
  generalize e.getAppFn = f
  cases f <;> try rfl
  case fvar => rw [shiftFrom_fvar]

/-- `isNatSuccApp` only reads the head constant, which shifting preserves. -/
private theorem isNatSuccApp_shiftFrom (p : Nat) (e : Expr) :
    (shiftFrom p e).isNatSuccApp = e.isNatSuccApp := by
  cases e with
  | app f a =>
    rw [shiftFrom_app]
    cases f with
    | const n us => cases us <;> rfl
    | fvar => rw [shiftFrom_fvar]; rfl
    | _ => rfl
  | fvar => rw [shiftFrom_fvar]; rfl
  | _ => rfl

/-- `rawNatLit?` only reads literal and constant heads, which shifting
preserves. -/
private theorem rawNatLit?_shiftFrom (p : Nat) (e : Expr) :
    rawNatLit? (shiftFrom p e) = rawNatLit? e := by
  cases e <;> try rfl
  case fvar => rw [shiftFrom_fvar]; rfl

private theorem rawByteLit?_shiftFrom (p : Nat) (e : Expr) :
    rawByteLit? (shiftFrom p e) = rawByteLit? e := by
  cases e <;> try rfl
  case fvar => rw [shiftFrom_fvar]; rfl

private theorem isLit_shiftFrom {p : Nat} {e : Expr} :
    (shiftFrom p e).isLit = e.isLit := by
  cases e <;> first | rfl | (rw [shiftFrom_fvar]; done) | (rw [shiftFrom_fvar]; rfl)

/-- The constructor form of a literal is closed, hence shift-fixed. -/
private theorem shiftFrom_natLitToConstructor (p n : Nat) :
    shiftFrom p (natLitToConstructor n) = natLitToConstructor n := by
  cases n <;> rfl

/-- The literal-major conversion commutes with the shift. -/
private theorem litToCtorIfNat_shiftFrom {env : Env} (p : Nat) (e : Expr) :
    litToCtorIfNat env (shiftFrom p e) = shiftFrom p (litToCtorIfNat env e) := by
  match e with
  | .lit (.natVal n) =>
    show litToCtorIfNat env (.lit (.natVal n)) = _
    rw [litToCtorIfNat]
    split
    · rw [shiftFrom_natLitToConstructor]
    · rfl
  | .lit (.strVal _) | .lit (.byteArrayVal _) => rfl
  | .bvar _ | .sort _ | .const _ _ | .app _ _
  | .lam _ _ | .forallE _ _ | .letE _ _ _ | .proj _ _ _ => rfl
  | .fvar idx ty => simp [litToCtorIfNat, shiftFrom_fvar]

/-- Delta-unfolding commutes with the shift (stored values are closed
by `EnvWF`). -/
private theorem unfoldDefinition_shiftFrom {env : Env} (henv : EnvWF env)
    (p : Nat) (e : Expr) :
    unfoldDefinition env (shiftFrom p e) =
      (unfoldDefinition env e).map (shiftFrom p) := by
  unfold unfoldDefinition
  rw [getAppFn_shiftFrom]
  cases hfn : e.getAppFn <;> try rfl
  case fvar => rw [shiftFrom_fvar]; rfl
  case const n us =>
  simp only [shiftFrom]
  cases hf : env.find? n with
  | none => rfl
  | some ci =>
    cases ci <;> try rfl
    case defnInfo cv value hint =>
      dsimp only
      split
      · have hval : (value.instantiateLevelParams cv.levelParams
            us).hasFvar = false := by
          obtain ⟨-, -, -, -, hvalwf, -⟩ := henv.consts _ (Env.find?_mem hf)
          obtain ⟨hvc, -, -, -⟩ := hvalwf cv value hint rfl
          rw [hasFvar_instantiateLevelParams]
          exact hvc
        rw [getAppArgs_shiftFrom, Option.map_some]
        rw [show Expr.mkAppN
            (value.instantiateLevelParams cv.levelParams us)
            (e.getAppArgs.map (shiftFrom p)) =
          shiftFrom p (Expr.mkAppN
            (value.instantiateLevelParams cv.levelParams us)
            e.getAppArgs) from by
          rw [shiftFrom_mkAppN, shiftFrom_eq_self_of_not_hasFvar hval]]
      · rfl

/-- `headHint` only reads a head constant's name, which shifting
preserves. -/
private theorem headHint_shiftFrom {env : Env} (p : Nat) (e : Expr) :
    headHint env (shiftFrom p e) = headHint env e := by
  unfold headHint
  rw [getAppFn_shiftFrom]
  generalize e.getAppFn = f
  cases f <;> try rfl
  case fvar => rw [shiftFrom_fvar]

/-- The lazy-delta *decision* only reads the head constant and its
level count, which shifting preserves (task #106). -/
private theorem unfoldableHead_shiftFrom {env : Env} (p : Nat) (e : Expr) :
    unfoldableHead env (shiftFrom p e) = unfoldableHead env e := by
  unfold unfoldableHead
  rw [getAppFn_shiftFrom]
  generalize e.getAppFn = f
  cases f <;> try rfl
  case fvar => rw [shiftFrom_fvar]

/-- The same-head test only reads app shapes and head constants, which
shifting preserves. -/
private theorem sameConstHeads_shiftFrom (p : Nat) (a b : Expr) :
    sameConstHeads (shiftFrom p a) (shiftFrom p b) = sameConstHeads a b := by
  cases a <;> cases b <;>
    try (first
      | rfl
      | (simp only [shiftFrom_fvar]; rfl))
  case app.app f₁ x₁ f₂ x₂ =>
    show sameConstHeads (.app (shiftFrom p f₁) (shiftFrom p x₁))
      (.app (shiftFrom p f₂) (shiftFrom p x₂)) = _
    unfold sameConstHeads
    dsimp only
    rw [getAppFn_shiftFrom, getAppFn_shiftFrom]
    generalize f₁.getAppFn = g₁
    generalize f₂.getAppFn = g₂
    cases g₁ <;> cases g₂ <;> (try simp only [shiftFrom_fvar]) <;> rfl

/-- Peeling a `∀`-telescope along arguments commutes with the shift. -/
private theorem piResidual_shiftFrom {p : Nat} :
    ∀ (as : List Expr) (t : Expr),
      piResidual (shiftFrom p t) (as.map (shiftFrom p)) =
        (piResidual t as).map (shiftFrom p)
  | [], t => rfl
  | a :: as, t => by
    cases t <;> try rfl
    case fvar => simp only [shiftFrom]; split <;> rfl
    case forallE ty body =>
      show piResidual ((shiftFrom p body).instantiate1 (shiftFrom p a))
        (as.map (shiftFrom p)) = _
      rw [← shiftFrom_instantiate1_gen]
      exact piResidual_shiftFrom as _

/-! ## The bisimulation claims

Stated over an arbitrary record `r` of the core's entry points: the
claims are tied at the knot by fixpoint induction (`shiftClaims`), whose
steps see an approximation of the knot.  The approximation lies below the
knot, so its scoping (`CoreFns.Scoped`, which the walks read) is the knot's,
not a claim of the induction. -/

/-- A slot of shape depth → term (`whnf`, `infer`, `inferIO`) commutes
with the fvar shift. -/
@[expose] def ExprShift (f : Nat → Expr → CheckM Expr) : Prop :=
  ∀ {p d : Nat}, p ≤ d → ∀ {e : Expr}, WScoped d e →
    f (d + 1) (shiftFrom p e) = (f d e).map (shiftFrom p)

/-- `whnfCore`'s slot (cheap flag first) commutes with the fvar shift. -/
@[expose] def WhnfCoreShift (f : Bool → Nat → Expr → CheckM Expr) : Prop :=
  ∀ {c : Bool} {p d : Nat}, p ≤ d → ∀ {e : Expr}, WScoped d e →
    f c (d + 1) (shiftFrom p e) = (f c d e).map (shiftFrom p)

/-- A definitional-equality slot is invariant under the fvar shift. -/
@[expose] def DefEqShift (f : Nat → Expr → Expr → CheckM Bool) : Prop :=
  ∀ {p d : Nat}, p ≤ d → ∀ {a b : Expr}, WScoped d a → WScoped d b →
    f (d + 1) (shiftFrom p a) (shiftFrom p b) = f d a b

/-- A slot of shape depth → term preserves well-scopedness. -/
@[expose] def ExprScoped (f : Nat → Expr → CheckM Expr) : Prop :=
  ∀ {d : Nat} {e e' : Expr}, f d e = .ok e' → WScoped d e → WScoped d e'

/-- `whnfCore`'s slot preserves well-scopedness. -/
@[expose] def WhnfCoreScoped (f : Bool → Nat → Expr → CheckM Expr) : Prop :=
  ∀ {c : Bool} {d : Nat} {e e' : Expr}, f c d e = .ok e' → WScoped d e → WScoped d e'

/-- The record's term-valued slots preserve well-scopedness (the walks
below read the scoping of every intermediate result). -/
structure CoreFns.Scoped (r : CoreFns) : Prop where
  wsCore : WhnfCoreScoped r.whnfCore
  wsWhnf : ExprScoped r.whnf
  wsInfer : ExprScoped r.infer
  wsIO : ExprScoped r.inferIO

/-- All entry-point bisimulation claims of a record, with its scoping. -/
structure ShiftClaims (r : CoreFns) : Prop extends CoreFns.Scoped r where
  whnfCore : WhnfCoreShift r.whnfCore
  whnf : ExprShift r.whnf
  infer : ExprShift r.infer
  defeq : DefEqShift r.defeq
  /-- the eager slot (task #353): the eager tower's `defeq` -/
  defeqE : DefEqShift r.defeqE
  inferIO : ExprShift r.inferIO

/-! ## Helper bodies

Every record-parameterized helper commutes with the shift, given the
entry-point claims of its record (the helpers only call the record's
entry points; the list helpers recurse structurally). -/

/-- An `eagerReduce _ _` application stays one under the shift (its
head is a constant, which the shift fixes). -/
theorem isEagerReduce_shiftFrom {p : Nat} {e : Expr} :
    (shiftFrom p e).isEagerReduce = e.isEagerReduce := by
  match e with
  | .app (.app f x) y =>
    cases f <;> first
      | rfl
      | (simp only [shiftFrom]; split <;> rfl)
  | .app (.fvar i t) y => simp only [shiftFrom]; split <;> rfl
  | .app (.bvar _) _ | .app (.sort _) _ | .app (.const _ _) _ | .app (.lam _ _) _
  | .app (.forallE _ _) _ | .app (.letE _ _ _) _ | .app (.lit _) _
  | .app (.proj _ _ _) _ => rfl
  | .fvar i t => simp only [shiftFrom]; split <;> rfl
  | .bvar _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _
  | .lit _ | .proj _ _ _ => rfl

section Helpers

variable {env : Env} {r : CoreFns}

private theorem ensureSort_shift (_henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {e : Expr}
    (hw : WScoped d e) :
    ensureSort r env (d + 1) (shiftFrom p e) =
      ensureSort r env d e := by
  simp only [ensureSort]
  refine bind_congr _ (ih.whnf hpd hw) ?_
  intro w _
  cases w <;> try rfl
  case fvar => rw [shiftFrom_fvar]

private theorem reduceNat_shift (_henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {e : Expr}
    (hw : WScoped d e) :
    reduceNat r env (d + 1) (shiftFrom p e) =
      (reduceNat r env d e).map
        (Option.map (shiftFrom p)) := by
  match e with
  | .bvar _ | .fvar _ _ | .sort _ | .lam _ _ | .forallE _ _
  | .letE _ _ _ | .lit _ | .proj _ _ _ | .const _ _ =>
    first
    | rfl
    | (simp only [shiftFrom_fvar]; rfl)
  | .app f a =>
    have hwfa : WScoped d f ∧ WScoped d a := by simpa only [WScoped] using hw
    match f with
    | .bvar _ | .fvar _ _ | .sort _ | .lam _ _ | .forallE _ _
    | .letE _ _ _ | .lit _ | .proj _ _ _ =>
      first
      | rfl
      | (simp only [shiftFrom_app, shiftFrom_fvar]; rfl)
    | .const c us =>
      match us with
      | _ :: _ => rfl
      | [] =>
        show reduceNat _ env (d + 1) (.app (.const c []) (shiftFrom p a)) = _
        simp only [reduceNat]
        refine ite_rel _ (fun _ => ?_) (fun _ => ?_)
        · refine bind_rel _ _ (ih.whnf hpd hwfa.2) ?_
          intro w _
          rw [rawNatLit?_shiftFrom]
          cases rawNatLit? w <;> rfl
        · refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
          refine bind_rel _ _ (ih.whnf hpd hwfa.2) ?_
          intro w _
          rw [rawByteLit?_shiftFrom]
          cases rawByteLit? w <;> try rfl
          cases byteLitStored env <;> rfl
    | .app g b =>
      have hwgb : WScoped d g ∧ WScoped d b := by
        simpa only [WScoped] using hwfa.1
      match g with
      | .bvar _ | .fvar _ _ | .sort _ | .lam _ _ | .forallE _ _
      | .letE _ _ _ | .lit _ | .proj _ _ _ | .app _ _ =>
        first
        | rfl
        | (simp only [shiftFrom_app, shiftFrom_fvar]; rfl)
      | .const c us =>
        match us with
        | _ :: _ => rfl
        | [] =>
          show reduceNat _ env (d + 1)
            (.app (.app (.const c []) (shiftFrom p b)) (shiftFrom p a)) = _
          simp only [reduceNat]
          refine ite_rel _ (fun _ => ?_) (fun _ => ?_)
          rotate_left
          · refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
            refine bind_rel _ _ (ih.whnf hpd hwgb.2) ?_
            intro w₁ _
            rw [rawByteLit?_shiftFrom]
            cases rawByteLit? w₁ with
            | none => rfl
            | some ba =>
              refine bind_rel _ _ (ih.whnf hpd hwfa.2) ?_
              intro w₂ _
              rw [rawNatLit?_shiftFrom]
              cases rawNatLit? w₂ <;> try rfl
              cases byteLitStored env <;> rfl
          · -- first argument first; the second only behind a literal (D15)
            refine bind_rel _ _ (ih.whnf hpd hwgb.2) ?_
            intro w₁ _
            rw [rawNatLit?_shiftFrom]
            cases rawNatLit? w₁ with
            | none => rfl
            | some n₁ =>
              refine bind_rel _ _ (ih.whnf hpd hwfa.2) ?_
              intro w₂ _
              rw [rawNatLit?_shiftFrom]
              cases rawNatLit? w₂ with
              | none => rfl
              | some n₂ =>
                dsimp only
                cases hres : natOpResult c n₁ n₂ with
                | none => rfl
                | some r =>
                  rcases natOpResult_shape hres with ⟨n', rfl⟩ | ⟨bn, rfl⟩ <;>
                    rfl

/-- `reduceNat_shift` under the defeq-side fvar guard: the pruned
branch is `pure none` on both sides. -/
private theorem reduceNatIf_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {e : Expr}
    (hw : WScoped d e) (g : Bool) :
    (if g then reduceNat r env (d + 1) (shiftFrom p e)
      else pure none) =
      (if g then reduceNat r env d e
        else (pure none : CheckM (Option Expr))).map
        (Option.map (shiftFrom p)) := by
  cases g
  · rfl
  · exact reduceNat_shift henv ih hpd hw

/-- A `some` result of the guarded fold always comes from `reduceNat`
itself (the pruned branch returns `none`). -/
private theorem reduceNatIf_some {g : Bool} {x : CheckM (Option Expr)}
    {a : Expr} (h : (if g then x else pure none) = .ok (some a)) :
    x = .ok (some a) := by
  cases g
  · exact absurd h (by simp [pure, Except.pure])
  · exact h

/-- Shifting keeps the head's kind (task #342 L18). -/
private theorem ioNeutral_shiftFrom (p : Nat) (e : Expr) :
    (shiftFrom p e).ioNeutral = e.ioNeutral := by
  unfold Expr.ioNeutral
  rw [getAppFn_shiftFrom]
  cases e.getAppFn <;> try rfl
  case fvar idx ty =>
    simp only [shiftFrom]
    by_cases h : idx ≥ p <;> simp [h]

/-- Shifting keeps a ∀ a ∀ (task #342 L18). -/
private theorem isForallE_shiftFrom (p : Nat) (e : Expr) :
    (shiftFrom p e).isForallE = e.isForallE := by
  cases e <;> try rfl
  case fvar idx ty => simp only [shiftFrom]; split <;> rfl

private theorem iotaCertsFull_shift (_henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) :
    ∀ {args : List Expr} {ty : Expr}, WScoped d ty →
      (∀ x ∈ args, WScoped d x) →
      iotaCertsFull r env (d + 1) (shiftFrom p ty)
          (args.map (shiftFrom p)) =
        iotaCertsFull r env d ty args := by
  intro args
  induction args with
  | nil => intro ty _ _; rfl
  | cons arg rest ihrest =>
    intro ty hwty hwargs
    have hwarg : WScoped d arg := hwargs arg (List.mem_cons_self ..)
    have hwrest : ∀ x ∈ rest, WScoped d x :=
      fun x hx => hwargs x (List.mem_cons_of_mem _ hx)
    match ty with
    | .forallE ty' body =>
      have hwty' : WScoped d ty' ∧ WScoped d body := by
        simpa only [WScoped] using hwty
      show (do
          let ta ← r.infer (d + 1) (shiftFrom p arg)
          if ← r.defeq (d + 1) ta (shiftFrom p ty') then
            iotaCertsFull r env (d + 1)
              ((shiftFrom p body).instantiate1 (shiftFrom p arg))
              (rest.map (shiftFrom p))
          else pure false : CheckM Bool) =
        (do
          let ta ← r.infer d arg
          if ← r.defeq d ta ty' then
            iotaCertsFull r env d (body.instantiate1 arg) rest
          else pure false : CheckM Bool)
      have hrest := ihrest (WScoped.instantiate1_gen hwarg 0 hwty'.2) hwrest
      rw [shiftFrom_instantiate1_gen] at hrest
      refine bind_congr _ (ih.infer hpd hwarg) ?_
      intro ta hta
      refine bind_congr_eq
        (ih.defeq hpd (ih.wsInfer hta hwarg)
          hwty'.1) ?_
      intro bb _
      refine ite_congr' (fun _ => ?_) (fun _ => rfl)
      exact hrest
    | .bvar i => rfl
    | .fvar idx ty'' => rw [shiftFrom_fvar]; rfl
    | .sort u => rfl
    | .const n' us => rfl
    | .app f a => rfl
    | .lam ty'' body' => rfl
    | .letE ty'' v' b' => rfl
    | .lit l => rfl
    | .proj sp i' e' => rfl

/-- The fabricated projections commute with the shift (the `.proj`
nodes by `shiftFrom`'s own clause). -/
private theorem etaProjs_shift (p : Nat) (T : Name) (b : Expr) (nF : Nat) :
    etaProjs T (shiftFrom p b) nF
      = List.map (shiftFrom p) (etaProjs T b nF) := by
  unfold etaProjs
  rw [List.map_map]
  rfl

private theorem etaFabArgsE_shift (p : Nat) (T : Name)
    (targs : List Expr) (major : Expr) (nF : Nat) :
    etaFabArgsE T (List.map (shiftFrom p) targs) (shiftFrom p major)
      nF = List.map (shiftFrom p) (etaFabArgsE T targs major nF) := by
  unfold etaFabArgsE
  rw [List.map_append, etaProjs_shift]

private theorem defEqList_shift (_henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) :
    ∀ {as bs : List Expr}, (∀ x ∈ as, WScoped d x) →
      (∀ x ∈ bs, WScoped d x) →
      defEqList r env (d + 1) (as.map (shiftFrom p))
          (bs.map (shiftFrom p)) =
        defEqList r env d as bs := by
  intro as
  induction as with
  | nil =>
    intro bs _ _
    cases bs <;> rfl
  | cons a as ihas =>
    intro bs hwas hwbs
    cases bs with
    | nil => rfl
    | cons b bs =>
      have hwa : WScoped d a := hwas a (List.mem_cons_self ..)
      have hwb : WScoped d b := hwbs b (List.mem_cons_self ..)
      show ((do
          if ← r.defeq (d + 1) (shiftFrom p a)
              (shiftFrom p b) then
            defEqList r env (d + 1)
              (as.map (shiftFrom p)) (bs.map (shiftFrom p))
          else pure false : CheckM Bool)) = _
      refine bind_congr_eq (ih.defeq hpd hwa hwb) ?_
      intro bb _
      refine ite_congr' (fun _ => ?_) (fun _ => rfl)
      exact ihas (fun x hx => hwas x (List.mem_cons_of_mem _ hx))
        (fun x hx => hwbs x (List.mem_cons_of_mem _ hx))

/-- The lazy delta same-head spine congruence is invariant under the
shift: the head constants and levels are shift-fixed, the spine
lengths are preserved, and the argument comparisons commute
(`defEqList_shift`). -/
private theorem defeqSpine_shift (_henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {a b : Expr}
    (hwa : WScoped d a) (hwb : WScoped d b) :
    defeqSpine r env (d + 1) (shiftFrom p a)
      (shiftFrom p b) = defeqSpine r env d a b := by
  unfold defeqSpine
  rw [getAppFn_shiftFrom]
  cases hfa : a.getAppFn <;> try rfl
  case fvar => rw [shiftFrom_fvar]
  case const n us =>
  dsimp only
  rw [getAppFn_shiftFrom]
  cases hfb : b.getAppFn <;> try rfl
  case fvar => rw [shiftFrom_fvar]; rfl
  case const n' us' =>
  dsimp only
  rw [getAppArgs_shiftFrom, getAppArgs_shiftFrom]
  simp only [List.length_map]
  refine ite_congr' (fun _ => ?_) (fun _ => rfl)
  cases Level.isEquivList us us' with
  | none => rfl
  | some r =>
    cases r with
    | true =>
      rw [← List.map_reverse, ← List.map_reverse]
      exact defEqList_shift _henv ih hpd
        (fun x hx => hwa.getAppArgs x (List.mem_reverse.mp hx))
        (fun x hx => hwb.getAppArgs x (List.mem_reverse.mp hx))
    | false => rfl

private theorem proofIrrel_shift (_henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {a b : Expr}
    (hwa : WScoped d a) (hwb : WScoped d b) :
    proofIrrel r (d + 1) (shiftFrom p a)
        (shiftFrom p b) =
      proofIrrel r d a b := by
  simp only [proofIrrel]
  refine bind_congr _ (ih.inferIO hpd hwa) ?_
  intro ta hta
  have hwta : WScoped d ta := ih.wsIO hta hwa
  refine bind_congr _ (ih.inferIO hpd hwta) ?_
  intro tta htta
  have hwtta : WScoped d tta := ih.wsIO htta hwta
  refine bind_congr _ (ih.whnf hpd hwtta) ?_
  intro w _
  cases w <;> try rfl
  case fvar => rw [shiftFrom_fvar]
  case sort u =>
  refine bind_congr_eq rfl ?_
  intro okA _
  refine bind_congr _ (ih.inferIO hpd hwb) ?_
  intro tb htb
  have hwtb : WScoped d tb := ih.wsIO htb hwb
  refine bind_congr _ (ih.inferIO hpd hwtb) ?_
  intro ttb httb
  have hwttb : WScoped d ttb := ih.wsIO httb hwtb
  refine bind_congr _ (ih.whnf hpd hwttb) ?_
  intro w' _
  cases w' <;> try rfl
  case fvar => rw [shiftFrom_fvar]

private theorem structEtaCertWith_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {a b wtb : Expr}
    (hwa : WScoped d a) (hwb : WScoped d b) (hwwtb : WScoped d wtb) :
    structEtaCertWith r env (d + 1) (shiftFrom p a)
        (shiftFrom p b) (shiftFrom p wtb) =
      structEtaCertWith r env d a b wtb := by
  simp only [structEtaCertWith]
  rw [getAppFn_shiftFrom]
  cases hfa : a.getAppFn <;> try rfl
  case fvar => rw [shiftFrom_fvar]
  case const c us =>
  simp only [shiftFrom]
  cases hfc : env.find? c with
  | none => rfl
  | some ci =>
    cases ci <;> try rfl
    case ctorInfo cvc cnP cnF _ =>
    simp only [getAppArgs_shiftFrom, List.length_map]
    refine ite_congr' (fun _ => ?_) (fun _ => rfl)
    rw [getAppFn_shiftFrom]
    cases hfw : wtb.getAppFn <;> try rfl
    case fvar => rw [shiftFrom_fvar]
    case const T us' =>
    simp only [shiftFrom]
    cases hfT : env.find? T with
    | none => rfl
    | some ciT =>
      cases ciT <;> try rfl
      case indInfo cvT caps =>
      dsimp only
      cases env.findTable? T with
      | none => rfl
      | some tbl =>
      dsimp only
      refine ite_congr' (fun _ => ?_) (fun _ => rfl)
      refine bind_congr_eq rfl ?_
      intro okl _
      refine ite_congr' (fun _ => ?_) (fun _ => rfl)
      have h2 := defEqList_shift henv ih hpd (as := a.getAppArgs.take tbl.numParams)
        (bs := wtb.getAppArgs)
        (fun x hx => hwa.getAppArgs x (List.mem_of_mem_take hx))
        (fun x hx => hwwtb.getAppArgs x hx)
      rw [List.map_take] at h2
      refine bind_congr_eq h2 ?_
      intro b₃ _
      refine ite_congr' (fun _ => ?_) (fun _ => rfl)
      have hlist := etaProjs_shift p T b tbl.numFields
      have hwprojs : ∀ x ∈ etaProjs T b tbl.numFields,
          WScoped d x := by
        intro x hx
        unfold etaProjs at hx
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
        simpa [WScoped] using hwb
      have h3 := defEqList_shift henv ih hpd (as := a.getAppArgs.drop tbl.numParams)
        (bs := etaProjs T b tbl.numFields)
        (fun x hx => hwa.getAppArgs x (List.mem_of_mem_drop hx))
        hwprojs
      rw [List.map_drop, ← hlist] at h3
      exact h3

/-- `etaCtorShape` reads the head constant and the spine length, both
shift-invariant. -/
private theorem etaCtorShape_shiftFrom {env : Env} (p : Nat) (e : Expr) :
    etaCtorShape env (shiftFrom p e) = etaCtorShape env e := by
  unfold etaCtorShape
  rw [getAppFn_shiftFrom, getAppArgs_shiftFrom, List.length_map]
  generalize e.getAppFn = f
  cases f <;> try rfl
  case fvar => rw [shiftFrom_fvar]

/-- `etaCtorPartial` reads the head constant and the spine length, both
shift-invariant. -/
private theorem etaCtorPartial_shiftFrom {env : Env} (p : Nat) (e : Expr) :
    etaCtorPartial env (shiftFrom p e) = etaCtorPartial env e := by
  unfold etaCtorPartial
  rw [getAppFn_shiftFrom, getAppArgs_shiftFrom, List.length_map]
  generalize e.getAppFn = f
  cases f <;> try rfl
  case fvar => rw [shiftFrom_fvar]

private theorem structEtaFull_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {a b : Expr}
    (hwa : WScoped d a) (hwb : WScoped d b) :
    structEtaFull r env (d + 1) (shiftFrom p a)
        (shiftFrom p b) =
      structEtaFull r env d a b := by
  simp only [structEtaFull]
  rw [etaCtorShape_shiftFrom]
  refine ite_congr' (fun _ => ?_) (fun _ => rfl)
  refine bind_congr _ (ih.inferIO hpd hwb) ?_
  intro tb htb
  have hwtb : WScoped d tb := ih.wsIO htb hwb
  refine bind_congr _ (ih.whnf hpd hwtb) ?_
  intro wtb hwtb'
  exact structEtaCertWith_shift henv ih hpd hwa hwb
    (ih.wsWhnf hwtb' hwtb)

private theorem structEtaExpand_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p : Nat} :
    ∀ (k d : Nat) {a b t : Expr}, p ≤ d → WScoped d a → WScoped d b → WScoped d t →
      structEtaExpand r env k (d + 1) (shiftFrom p a)
          (shiftFrom p b) (shiftFrom p t) =
        structEtaExpand r env k d a b t
  | 0, d, a, b, t, hpd, hwa, hwb, _ => by
    simp only [structEtaExpand]
    exact structEtaFull_shift henv ih hpd hwa hwb
  | k + 1, d, a, b, t, hpd, hwa, hwb, hwt => by
    cases t with
    | forallE dom body =>
      simp only [WScoped] at hwt
      simp only [shiftFrom, structEtaExpand]
      have h := structEtaExpand_shift henv ih k (d + 1) (p := p) (by omega)
        (show WScoped (d + 1) (Expr.app a (.fvar d dom)) by
          simp only [WScoped]; exact ⟨hwa.mono (Nat.le_succ d), Nat.lt_succ_self d, hwt.1⟩)
        (show WScoped (d + 1) (Expr.app b (.fvar d dom)) by
          simp only [WScoped]; exact ⟨hwb.mono (Nat.le_succ d), Nat.lt_succ_self d, hwt.1⟩)
        (WScoped.instantiate1 hwt.1 0 hwt.2)
      rw [shiftFrom_instantiate1 hpd, shiftFrom_app, shiftFrom_app,
        shiftFrom_fvar_ge hpd] at h
      exact h
    | fvar i ty =>
      simp only [shiftFrom]
      split <;> simp [structEtaExpand]
    | _ => simp [shiftFrom, structEtaExpand]

private theorem structEtaCert_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {a b : Expr}
    (hwa : WScoped d a) (hwb : WScoped d b) :
    structEtaCert r env (d + 1) (shiftFrom p a)
        (shiftFrom p b) =
      structEtaCert r env d a b := by
  simp only [structEtaCert]
  rw [etaCtorShape_shiftFrom, etaCtorPartial_shiftFrom]
  refine ite_congr' (fun _ => structEtaFull_shift henv ih hpd hwa hwb) (fun _ => ?_)
  cases etaCtorPartial env a with
  | none => rfl
  | some k =>
  dsimp only
  rw [ioNeutral_shiftFrom]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr _ (ih.inferIO hpd hwa) ?_
  intro ta hta
  have hwta : WScoped d ta := ih.wsIO hta hwa
  refine bind_congr _ (ih.inferIO hpd hwb) ?_
  intro tb htb
  have hwtb : WScoped d tb := ih.wsIO htb hwb
  refine bind_congr_eq (ih.defeq hpd hwtb hwta) ?_
  intro ok _
  exact ite_congr' (fun _ => structEtaExpand_shift henv ih k d hpd hwa hwb hwta)
    (fun _ => rfl)

private theorem isPropType_shift (_henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {T : Expr}
    (hwT : WScoped d T) :
    isPropType r (d + 1) (shiftFrom p T) =
      isPropType r d T := by
  simp only [isPropType]
  refine bind_congr _ (ih.inferIO hpd hwT) ?_
  intro tt htt
  have hwtt : WScoped d tt := ih.wsIO htt hwT
  refine bind_congr _ (ih.whnf hpd hwtt) ?_
  intro w _
  cases w <;> try rfl
  case fvar => rw [shiftFrom_fvar]

private theorem majorIsProof_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) (rules : List RecRule) {m : Expr}
    (hwm : WScoped d m) :
    majorIsProof r env (d + 1) rules (shiftFrom p m) =
      majorIsProof r env d rules m := by
  simp only [majorIsProof, notProofFast_shiftFrom, isProofFast_shiftFrom]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr _ (ih.inferIO hpd hwm) ?_
  intro t ht
  exact isPropType_shift henv ih hpd (ih.wsIO ht hwm)

private theorem unitLikeFields_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p : Nat} {ul : Nat → Expr → CheckM Bool}
    (hul : ∀ (d : Nat) (e : Expr), p ≤ d → WScoped d e →
      ul (d + 1) (shiftFrom p e) = ul d e) :
    ∀ (n d : Nat) {t : Expr}, p ≤ d → WScoped d t →
      unitLikeFields r ul n (d + 1) (shiftFrom p t) =
        unitLikeFields r ul n d t
  | 0, d, t, _, _ => by simp only [unitLikeFields]
  | n + 1, d, t, hpd, hwt => by
    cases t with
    | forallE dom body =>
      simp only [WScoped] at hwt
      simp only [shiftFrom, unitLikeFields]
      have h := unitLikeFields_shift henv ih hul n (d + 1) (by omega)
        (WScoped.instantiate1 hwt.1 0 hwt.2)
      rw [shiftFrom_instantiate1 hpd] at h
      refine bind_congr_eq (isPropType_shift henv ih hpd hwt.1) ?_
      intro pr _
      refine ite_congr' (fun _ => h) (fun _ => ?_)
      refine bind_congr_eq (hul d dom hpd hwt.1) ?_
      intro u _
      exact ite_congr' (fun _ => h) (fun _ => rfl)
    | fvar i ty =>
      simp only [shiftFrom]
      split <;> simp [unitLikeFields]
    | _ => simp [shiftFrom, unitLikeFields]

/-- `unitLikeShape` reads the head and the stored records, and builds the
field telescope from closed constructor types: it commutes with the
shift. -/
theorem unitLikeShape_shiftFrom (henv : EnvWF env) (p : Nat) (w : Expr) :
    unitLikeShape env (shiftFrom p w) =
      (unitLikeShape env w).map fun x => (shiftFrom p x.1, x.2) := by
  unfold unitLikeShape
  rw [getAppFn_shiftFrom]
  cases hfn : w.getAppFn <;> try rfl
  case fvar => rw [shiftFrom_fvar]; rfl
  case const S us =>
  simp only [shiftFrom]
  cases hfS : env.find? S with
  | none => rfl
  | some ci =>
    cases ci <;> try rfl
    case indInfo cvS caps =>
    dsimp only
    rw [getAppArgs_shiftFrom, List.length_map]
    by_cases h1 : caps.eta = true ∧ us.length = cvS.levelParams.length
    · rw [ite_eq_left h1, ite_eq_left h1]
      cases hT : env.findTable? S with
      | none => rfl
      | some tbl =>
      dsimp only
      by_cases h2 : w.getAppArgs.length = tbl.numParams
      · rw [ite_eq_left h2, ite_eq_left h2]
        cases hfC : env.find? tbl.ctor with
        | none => rfl
        | some ci =>
          cases ci <;> try rfl
          case ctorInfo cvC nPc nFc _ =>
          dsimp only
          have hc : (cvC.type.instantiateLevelParams cvC.levelParams us).hasFvar = false := by
            rw [hasFvar_instantiateLevelParams]
            exact (henv.consts _ (Env.find?_mem hfC)).1
          rw [unitFieldTele_shiftFrom hc]
          cases unitFieldTele (cvC.type.instantiateLevelParams cvC.levelParams us)
            tbl.numParams w.getAppArgs <;> rfl
      · rw [ite_eq_right h2, ite_eq_right h2]; rfl
    · rw [ite_eq_right h1, ite_eq_right h1]; rfl

/-- The field telescope of a well-scoped instance is well-scoped. -/
theorem unitLikeShape_WScoped (henv : EnvWF env) {d : Nat} {w tele : Expr} {n : Nat}
    (hw : WScoped d w) (h : unitLikeShape env w = some (tele, n)) : WScoped d tele := by
  obtain ⟨S, us, _, _, _, cvC, _, _, _, -, -, -, -, -, -, hfC, -, ht⟩ := unitLikeShape_some h
  have hc : (cvC.type.instantiateLevelParams cvC.levelParams us).hasFvar = false := by
    rw [hasFvar_instantiateLevelParams]
    exact (henv.consts _ (Env.find?_mem hfC)).1
  exact unitFieldTele_WScoped hc (fun x hx => WScoped.getAppArgs hw x hx) ht

private theorem unitLikeStruct_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p : Nat} {ul : Nat → Expr → CheckM Bool}
    (hul : ∀ (d : Nat) (e : Expr), p ≤ d → WScoped d e →
      ul (d + 1) (shiftFrom p e) = ul d e)
    {d : Nat} {w : Expr} (hpd : p ≤ d) (hww : WScoped d w) :
    unitLikeStruct r ul env (d + 1) (shiftFrom p w) =
      unitLikeStruct r ul env d w := by
  unfold unitLikeStruct
  rw [unitLikeShape_shiftFrom henv]
  cases hsh : unitLikeShape env w with
  | none => rfl
  | some x =>
    obtain ⟨tele, n⟩ := x
    exact unitLikeFields_shift henv ih hul n d hpd (unitLikeShape_WScoped henv hww hsh)

private theorem unitLikeLoop_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p : Nat} :
    ∀ (f d : Nat) {T : Expr}, p ≤ d → WScoped d T →
      unitLikeLoop r env f (d + 1) (shiftFrom p T) =
        unitLikeLoop r env f d T
  | 0, d, T, _, _ => by simp only [unitLikeLoop]
  | f + 1, d, T, hpd, hwT => by
    simp only [unitLikeLoop]
    refine bind_congr _ (ih.whnf hpd hwT) ?_
    intro w hw
    have hww : WScoped d w := ih.wsWhnf hw hwT
    have hS := unitLikeStruct_shift henv ih
      (fun d' e hpd' hwe => unitLikeLoop_shift henv ih f d' hpd' hwe) hpd hww
    cases w with
    | forallE dom body =>
      simp only [WScoped] at hww
      simp only [shiftFrom]
      have h := unitLikeLoop_shift henv ih f (d + 1) (p := p) (by omega)
        (WScoped.instantiate1 hww.1 0 hww.2)
      rw [shiftFrom_instantiate1 hpd] at h
      exact h
    | fvar i ty =>
      rw [shiftFrom_fvar] at hS ⊢
      exact hS
    | _ => exact hS

private theorem structUnitCert_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {a b : Expr}
    (hwa : WScoped d a) (hwb : WScoped d b) :
    structUnitCert r env (d + 1) (shiftFrom p a)
        (shiftFrom p b) =
      structUnitCert r env d a b := by
  simp only [structUnitCert]
  refine bind_congr _ (ih.inferIO hpd hwa) ?_
  intro ta hta
  have hwta : WScoped d ta := ih.wsIO hta hwa
  refine bind_congr _ (ih.whnf hpd hwta) ?_
  intro wta hwta'
  have hwwta : WScoped d wta := ih.wsWhnf hwta' hwta
  rw [isForallE_shiftFrom, ioNeutral_shiftFrom]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr_eq (unitLikeLoop_shift henv ih unitLikeFuel d hpd hwwta) ?_
  intro u _
  refine ite_congr' (fun _ => ?_) (fun _ => rfl)
  refine bind_congr _ (ih.inferIO hpd hwb) ?_
  intro tb htb
  have hwtb : WScoped d tb := ih.wsIO htb hwb
  refine bind_congr _ (ih.whnf hpd hwtb) ?_
  intro wtb hwtb'
  rw [isForallE_shiftFrom, ioNeutral_shiftFrom]
  exact ite_congr' (fun _ => rfl)
    (fun _ => ih.defeq hpd hwwta (ih.wsWhnf hwtb' hwtb))
private theorem etaCert_shift (_henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d)
    {ty₁ body₁ : Expr} {b : Expr}
    (hwty₁ : WScoped d ty₁) (hwbody₁ : WScoped d body₁)
    (hwb : WScoped d b) :
    etaCert mode r env (d + 1) (shiftFrom p ty₁)
        (shiftFrom p body₁) (shiftFrom p b) =
      etaCert mode r env d ty₁ body₁ b := by
  simp only [etaCert]
  rw [ioNeutral_shiftFrom]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr _ (ih.inferIO hpd hwb) ?_
  intro tb htb
  have hwtb : WScoped d tb := ih.wsIO htb hwb
  refine bind_congr _ (ih.whnf hpd hwtb) ?_
  intro wtb hwtb'
  cases wtb <;> try rfl
  case fvar => rw [shiftFrom_fvar]
  case forallE ty₂ body₂ =>
    have hwPi : WScoped d (Expr.forallE ty₂ body₂) :=
      ih.wsWhnf hwtb' hwtb
    simp only [WScoped] at hwPi
    simp only [shiftFrom]
    refine bind_congr_eq (ih.defeq hpd hwPi.1 hwty₁) ?_
    intro bb _
    refine ite_congr' (fun _ => ?_) (fun _ => rfl)
    have hwb₁ : WScoped (d + 1) (body₁.instantiate1 (.fvar d ty₁)) :=
      WScoped.instantiate1 hwty₁ 0 hwbody₁
    have h := ih.defeq (p := p) (d := d + 1) (by omega) hwb₁
      (show WScoped (d + 1) (Expr.app b (.fvar d ty₁)) by
        simp only [WScoped]
        exact ⟨hwb.mono (Nat.le_succ d), Nat.lt_succ_self d, hwty₁⟩)
    rw [shiftFrom_instantiate1 hpd, show
        shiftFrom p (Expr.app b (.fvar d ty₁)) =
          Expr.app (shiftFrom p b) (.fvar (d + 1) (shiftFrom p ty₁))
      from by rw [shiftFrom_app, shiftFrom_fvar_ge hpd]] at h
    refine bind_congr_eq h ?_
    intro bb₂ _
    refine ite_congr' (fun _ => ?_) (fun _ => rfl)
    refine ite_congr' (fun _ => ?_) (fun _ => rfl)
    have hi := ih.infer (p := p) (d := d + 1) (by omega) hwb₁
    rw [shiftFrom_instantiate1 hpd] at hi
    refine bind_congr _ hi ?_
    intro t₁ ht₁
    have hwt₁ : WScoped (d + 1) t₁ := ih.wsInfer ht₁ hwb₁
    have hcod : WScoped (d + 1) (body₂.instantiate1 (.fvar d ty₁)) :=
      WScoped.instantiate1 hwty₁ 0 hwPi.2
    have hde := ih.defeq (p := p) (d := d + 1) (by omega) hwt₁ hcod
    rw [shiftFrom_instantiate1 hpd] at hde
    refine bind_congr_eq hde ?_
    intro _ _
    rfl

/-- The hoisted `Prop`-branch test (task #168): the fast arm reads
head symbols only, which the shift preserves (`notProofFast_shiftFrom`);
the slow branch is `proofIrrel_shift`'s `Prop` branch. -/
private theorem propIrrel_shift (_henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {a b : Expr}
    (hwa : WScoped d a) (hwb : WScoped d b) :
    propIrrel r env (d + 1) (shiftFrom p a)
        (shiftFrom p b) =
      propIrrel r env d a b := by
  simp only [propIrrel, notProofFast_shiftFrom, isProofFast_shiftFrom]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr _ (ih.inferIO hpd hwa) ?_
  intro ta hta
  have hwta : WScoped d ta := ih.wsIO hta hwa
  refine bind_congr _ (ih.inferIO hpd hwta) ?_
  intro tta htta
  have hwtta : WScoped d tta := ih.wsIO htta hwta
  refine bind_congr _ (ih.whnf hpd hwtta) ?_
  intro w _
  cases w <;> try rfl
  case fvar => rw [shiftFrom_fvar]
  case sort u =>
  refine bind_congr_eq rfl ?_
  intro okA _
  refine bind_congr _ (ih.inferIO hpd hwb) ?_
  intro tb htb
  have hwtb : WScoped d tb := ih.wsIO htb hwb
  refine bind_congr _ (ih.inferIO hpd hwtb) ?_
  intro ttb httb
  have hwttb : WScoped d ttb := ih.wsIO httb hwtb
  refine bind_congr _ (ih.whnf hpd hwttb) ?_
  intro w' _
  cases w' <;> try rfl
  case fvar => rw [shiftFrom_fvar]

/-- The projection fire's arity check reads the spine's length only. -/
private theorem projCertAt_shift {p : Nat} (v : Bool) (c : Name) (args : List Expr) :
    projCertAt env v c (args.map (shiftFrom p)) = projCertAt env v c args := by
  simp only [projCertAt, projCert, teleArityOk, List.length_map]

private theorem majorToCtor_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) (recName : Name) (isK : Bool)
    (rules : List RecRule) {major : Expr} (hwmaj : WScoped d major) :
    majorToCtor mode r env (d + 1) recName isK rules
        (shiftFrom p major) =
      (majorToCtor mode r env d recName isK rules major).map
        (shiftFrom p) := by
  simp only [majorToCtor]
  rw [isCtorApp_shiftFrom]
  refine ite_rel _ (fun _ => rfl) (fun _ => ?_)
  cases rules with
  | nil => rfl
  | cons rl rest =>
    cases rest with
    | cons rl' rest' => rfl
    | nil =>
      dsimp only
      cases hfr : env.find? rl.ctor with
      | none => rfl
      | some ci =>
        cases ci <;> try rfl
        case ctorInfo cvj cnP cnF T =>
        dsimp only
        cases hfT : env.find? T with
        | none => rfl
        | some ciT =>
          cases ciT <;> try rfl
          case indInfo cvT caps =>
          dsimp only
          refine ite_rel _ (fun _ => ?_) (fun _ => ?_)
          · -- K rescue
            refine bind_rel _ _ (ih.inferIO hpd hwmaj) ?_
            intro tmaj₀ htmaj₀
            have hwtmaj₀ : WScoped d tmaj₀ :=
              ih.wsIO htmaj₀ hwmaj
            refine bind_rel _ _ (ih.whnf hpd hwtmaj₀) ?_
            intro tmaj htmaj
            have hwtmaj : WScoped d tmaj :=
              ih.wsWhnf htmaj hwtmaj₀
            rw [getAppFn_shiftFrom]
            cases hfn : tmaj.getAppFn <;> try rfl
            case fvar => rw [shiftFrom_fvar]; rfl
            case const T' ust =>
            simp only [shiftFrom]
            refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
            rw [getAppArgs_shiftFrom, List.length_map]
            refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
            have hfab : Expr.mkAppN (Expr.const rl.ctor ust)
                ((List.map (shiftFrom p) tmaj.getAppArgs).take cnP) =
                shiftFrom p (Expr.mkAppN (.const rl.ctor ust)
                  (tmaj.getAppArgs.take cnP)) := by
              rw [shiftFrom_mkAppN, List.map_take]
              rfl
            rw [hfab]
            have hwfab : WScoped d (Expr.mkAppN (.const rl.ctor ust)
                (tmaj.getAppArgs.take cnP)) := by
              refine Expr.WScoped.mkAppN (by simp [WScoped]) ?_
              intro x hx
              exact hwtmaj.getAppArgs x (List.mem_of_mem_take hx)
            rw [wscopedB_shiftFrom _ hpd, looseBVarsBounded_shiftFrom,
              fvarLeaves_all_contains_shiftFrom hpd hwfab hwmaj]
            refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
            refine bind_rel _ _ (ih.inferIO hpd hwfab) ?_
            intro tfab htfab
            have hwtfab : WScoped d tfab :=
              ih.wsIO htfab hwfab
            refine bind_rel_eq _ (ih.defeq hpd hwtmaj hwtfab) ?_
            intro bde _
            refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
            -- Task #342 (r1): proof irrelevance is now gated on
            -- `mode.verifiedChecks`; the gate itself shifts trivially
            -- (`ite_congr'`, both arms unconditionally `rfl`/`proofIrrel_shift`).
            refine bind_rel_eq _
                (ite_congr' (fun _ => proofIrrel_shift henv ih hpd hwfab hwmaj)
                  (fun _ => rfl)) ?_
            intro bb _
            exact ite_rel _ (fun _ => rfl) (fun _ => rfl)
          · -- the structure-eta rescue, then the `And`-only rescue
            cases etaRescueTable? (env.findTable? T) rl.ctor cvj cvT caps with
            | none => ?_
            | some tbl => ?_
            rotate_left
            · -- structure-eta rescue
              dsimp only
              refine bind_rel _ _ (ih.inferIO hpd hwmaj) ?_
              intro tmaj₀ htmaj₀
              have hwtmaj₀ : WScoped d tmaj₀ :=
                ih.wsIO htmaj₀ hwmaj
              refine bind_rel _ _ (ih.whnf hpd hwtmaj₀) ?_
              intro tmaj htmaj
              have hwtmaj : WScoped d tmaj :=
                ih.wsWhnf htmaj hwtmaj₀
              rw [getAppFn_shiftFrom]
              cases hfn : tmaj.getAppFn <;> try rfl
              case fvar => rw [shiftFrom_fvar]; rfl
              case const T' ust =>
              simp only [shiftFrom]
              rw [getAppArgs_shiftFrom, List.length_map]
              refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
              -- the walk to the sort reads the closed former alone
              refine bind_rel_eq _ rfl fun nz _ => ?_
              refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
              rw [etaFabArgsE_shift]
              have hfab : Expr.mkAppN (Expr.const tbl.ctor ust)
                  (List.map (shiftFrom p)
                    (etaFabArgsE T tmaj.getAppArgs major
                      tbl.numFields)) =
                  shiftFrom p (Expr.mkAppN (.const tbl.ctor ust)
                    (etaFabArgsE T tmaj.getAppArgs major
                      tbl.numFields)) := by
                rw [shiftFrom_mkAppN]
                rfl
              rw [hfab]
              have hwfabArgs : ∀ x ∈ etaFabArgsE T tmaj.getAppArgs
                  major tbl.numFields, WScoped d x := by
                intro x hx
                unfold etaFabArgsE at hx
                rcases List.mem_append.mp hx with hx | hx
                · exact hwtmaj.getAppArgs x hx
                · unfold etaProjs at hx
                  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
                  simpa [WScoped] using hwmaj
              have hwfab : WScoped d (Expr.mkAppN (.const tbl.ctor ust)
                  (etaFabArgsE T tmaj.getAppArgs major
                    tbl.numFields)) :=
                Expr.WScoped.mkAppN (by simp [WScoped]) hwfabArgs
              rw [wscopedB_shiftFrom _ hpd, looseBVarsBounded_shiftFrom,
                fvarLeaves_all_contains_shiftFrom hpd hwfab hwmaj]
              exact ite_rel _ (fun _ => rfl) (fun _ => rfl)
            · -- the `And`-only rescue (or no rescue)
              dsimp only
              refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
              refine bind_rel _ _ (ih.inferIO hpd hwmaj) ?_
              intro tmaj₀ htmaj₀
              have hwtmaj₀ : WScoped d tmaj₀ :=
                ih.wsIO htmaj₀ hwmaj
              refine bind_rel _ _ (ih.whnf hpd hwtmaj₀) ?_
              intro tmaj htmaj
              have hwtmaj : WScoped d tmaj :=
                ih.wsWhnf htmaj hwtmaj₀
              rw [getAppFn_shiftFrom]
              cases hfn : tmaj.getAppFn <;> try rfl
              case fvar => rw [shiftFrom_fvar]; rfl
              case const T' ust =>
              simp only [shiftFrom]
              rw [getAppArgs_shiftFrom, List.length_map]
              refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
              have hlist : List.map (shiftFrom p) tmaj.getAppArgs ++
                  [Expr.proj T 0 (shiftFrom p major),
                    Expr.proj T 1 (shiftFrom p major)] =
                  List.map (shiftFrom p)
                    (tmaj.getAppArgs ++
                      [Expr.proj T 0 major, Expr.proj T 1 major]) := by
                rw [List.map_append]; rfl
              rw [hlist]
              have hfab : Expr.mkAppN (Expr.const rl.ctor ust)
                  (List.map (shiftFrom p)
                    (tmaj.getAppArgs ++
                      [Expr.proj T 0 major, Expr.proj T 1 major])) =
                  shiftFrom p (Expr.mkAppN (.const rl.ctor ust)
                    (tmaj.getAppArgs ++
                      [Expr.proj T 0 major, Expr.proj T 1 major])) := by
                rw [shiftFrom_mkAppN]
                rfl
              rw [hfab]
              have hwfabArgs : ∀ x ∈ tmaj.getAppArgs ++
                  [Expr.proj T 0 major, Expr.proj T 1 major], WScoped d x := by
                intro x hx
                rcases List.mem_append.mp hx with hx | hx
                · exact hwtmaj.getAppArgs x hx
                · have hx' : x = Expr.proj T 0 major ∨
                      x = Expr.proj T 1 major := by simpa using hx
                  rcases hx' with rfl | rfl <;> simpa [WScoped] using hwmaj
              have hwfab : WScoped d (Expr.mkAppN (.const rl.ctor ust)
                  (tmaj.getAppArgs ++
                    [Expr.proj T 0 major, Expr.proj T 1 major])) :=
                Expr.WScoped.mkAppN (by simp [WScoped]) hwfabArgs
              rw [wscopedB_shiftFrom _ hpd, looseBVarsBounded_shiftFrom,
                fvarLeaves_all_contains_shiftFrom hpd hwfab hwmaj]
              refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
              refine bind_rel _ _ (ih.inferIO hpd hwfab) ?_
              intro tfab htfab
              have hwtfab : WScoped d tfab :=
                ih.wsIO htfab hwfab
              refine bind_rel_eq _ (ih.defeq hpd hwtmaj hwtfab) ?_
              intro bde _
              refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
              -- Task #342 (r1): the `And` branch's proof irrelevance,
              -- gated the same way as the K branch's.
              refine bind_rel_eq _
                  (ite_congr' (fun _ => proofIrrel_shift henv ih hpd hwfab hwmaj)
                    (fun _ => rfl)) ?_
              intro bb _
              exact ite_rel _ (fun _ => rfl) (fun _ => rfl)

/-- The scoping of an iota reduct (the `iotaRec` slice of the
`whnfPres_WScoped` proof, factored for the bisimulation). -/
theorem iotaRec_WScoped (henv : EnvWF env) (hs : CoreFns.Scoped r)
    {d : Nat} {e e'' : Expr}
    (h : iotaRec mode r env d e = .ok (some e''))
    (hw : WScoped d e) : WScoped d e'' := by
  obtain ⟨c, us, cv, mI, rP, isK, rules, major, cj, usj,
    cvj, cnP, cnF, induct, rl, hfn, hfc, hlen, -, hprep,
    hmfn, hfj,
    hrule,
    hml, hlev, hpeq, hmcerts, -, rfl⟩ :=
    iotaRec_inv h
  have hargs : ∀ x, x ∈ e.getAppArgs → WScoped d x :=
    fun x hx => hw.getAppArgs x hx
  have hrf : rl.rhs.hasFvar = false := by
    obtain ⟨-, -, -, -, -, hrules⟩ := henv.consts _ (Env.find?_mem hfc)
    exact (hrules cv mI rP isK rules rfl rl (List.mem_of_find?_eq_some hrule)).1
  have hmajw : WScoped d major := prepareMajor_WScoped hs.wsWhnf hprep
    (hargs _ (getD_mem (by omega)))
  refine RecRule.iotaReduct_WScoped hrf ?_
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hargs _ (List.mem_of_mem_take hx)
  · exact hmajw.getAppArgs _ (List.mem_of_mem_drop hx)

/-- Shifting commutes with the literal-major conversion (the string
branch reduces a closed term, invariant under shifting). -/
private theorem litMajorToCtor_shift (_henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) :
    ∀ {e : Expr}, WScoped d e →
    litMajorToCtor r env (d + 1) (shiftFrom p e) =
      (litMajorToCtor r env d e).map (shiftFrom p)
  | .lit (.strVal s), _ => by
    show litMajorToCtor r env (d + 1) (.lit (.strVal s)) = _
    simp only [litMajorToCtor]
    split
    · have hres := ih.whnf (p := p) hpd (strLitToConstructor_WScoped s d)
      rw [strLitToConstructor_shiftFrom] at hres
      exact hres
    · rfl
  | .lit (.byteArrayVal b), _ => by
    show litMajorToCtor r env (d + 1) (.lit (.byteArrayVal b)) = _
    simp only [litMajorToCtor]
    split
    · show pure (byteLitToConstructor b) = pure (shiftFrom p (byteLitToConstructor b))
      rw [byteLitToConstructor_shiftFrom]
    · rfl
  | .lit (.natVal n), _ => by
    show pure (litToCtorIfNat env (shiftFrom p (.lit (.natVal n)))) = _
    rw [litToCtorIfNat_shiftFrom]
    rfl
  | .bvar i, _ => by
    show pure (litToCtorIfNat env (shiftFrom p (.bvar i))) = _
    rw [litToCtorIfNat_shiftFrom]
    rfl
  | .sort u, _ => by
    show pure (litToCtorIfNat env (shiftFrom p (.sort u))) = _
    rw [litToCtorIfNat_shiftFrom]
    rfl
  | .const n us, _ => by
    show pure (litToCtorIfNat env (shiftFrom p (.const n us))) = _
    rw [litToCtorIfNat_shiftFrom]
    rfl
  | .fvar idx ty, _ => by
    rw [shiftFrom_fvar]
    show pure (litToCtorIfNat env (.fvar (shiftIdx p idx) (shiftTy p idx ty))) = _
    rw [show (litToCtorIfNat env (.fvar (shiftIdx p idx) (shiftTy p idx ty))) =
      .fvar (shiftIdx p idx) (shiftTy p idx ty) from rfl]
    rw [show (litMajorToCtor r env d (.fvar idx ty)) =
      pure (.fvar idx ty) from rfl]
    rw [show (Except.map (shiftFrom p) (pure (Expr.fvar idx ty)) :
        CheckM Expr) = pure (shiftFrom p (.fvar idx ty)) from rfl]
    rw [shiftFrom_fvar]
  | .app f a, _ => by
    show pure (litToCtorIfNat env (shiftFrom p (.app f a))) = _
    rw [litToCtorIfNat_shiftFrom]
    rfl
  | .lam ty body, _ => by
    show pure (litToCtorIfNat env (shiftFrom p (.lam ty body))) = _
    rw [litToCtorIfNat_shiftFrom]
    rfl
  | .forallE ty body, _ => by
    show pure (litToCtorIfNat env (shiftFrom p (.forallE ty body))) = _
    rw [litToCtorIfNat_shiftFrom]
    rfl
  | .letE ty v body, _ => by
    show pure (litToCtorIfNat env (shiftFrom p (.letE ty v body))) = _
    rw [litToCtorIfNat_shiftFrom]
    rfl
  | .proj sn i pe, _ => by
    show pure (litToCtorIfNat env (shiftFrom p (.proj sn i pe))) = _
    rw [litToCtorIfNat_shiftFrom]
    rfl

/-- Shifting commutes with the projection-scrutinee literal conversion
(the string branch reduces a closed term, invariant under shifting). -/
private theorem projLitToCtor_shift (_henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) :
    ∀ {e : Expr}, WScoped d e →
    projLitToCtor r env (d + 1) (shiftFrom p e) =
      (projLitToCtor r env d e).map (shiftFrom p)
  | .lit (.strVal s), _ => by
    show projLitToCtor r env (d + 1) (.lit (.strVal s)) = _
    simp only [projLitToCtor]
    split
    · have hres := ih.whnf (p := p) hpd (strLitToConstructor_WScoped s d)
      rw [strLitToConstructor_shiftFrom] at hres
      exact hres
    · rfl
  | .lit (.byteArrayVal b), _ => by
    show projLitToCtor r env (d + 1) (.lit (.byteArrayVal b)) = _
    simp only [projLitToCtor]
    split
    · show pure (byteLitToConstructor b) = pure (shiftFrom p (byteLitToConstructor b))
      rw [byteLitToConstructor_shiftFrom]
    · rfl
  | .lit (.natVal n), _ => rfl
  | .bvar i, _ => rfl
  | .sort u, _ => rfl
  | .const n us, _ => rfl
  | .fvar idx ty, _ => by
    rw [shiftFrom_fvar]
    show pure (Expr.fvar (shiftIdx p idx) (shiftTy p idx ty)) = _
    rw [show (projLitToCtor r env d (.fvar idx ty)) =
      pure (.fvar idx ty) from rfl]
    rw [show (Except.map (shiftFrom p) (pure (Expr.fvar idx ty)) :
        CheckM Expr) = pure (shiftFrom p (.fvar idx ty)) from rfl]
    rw [shiftFrom_fvar]
  | .app f a, _ => rfl
  | .lam ty body, _ => rfl
  | .forallE ty body, _ => rfl
  | .letE ty v body, _ => rfl
  | .proj sn i pe, _ => rfl

/-- The projection rule commutes with the shift. -/
private theorem reduceProjCore_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {sn : Name} {i : Nat}
    {c : Expr} (hw : WScoped d c) :
    reduceProjCore mode r env (d + 1) sn i (shiftFrom p c) =
      (reduceProjCore mode r env d sn i c).map
        (Option.map (shiftFrom p)) := by
  unfold reduceProjCore
  refine bind_rel _ _ (projLitToCtor_shift henv ih hpd hw) ?_
  intro e₃ he₃
  have hwe₃ : WScoped d e₃ := by
    rcases projLitToCtor_inv he₃ with rfl | ⟨s, -, -, hred⟩ | ⟨b, -, -, rfl⟩
    · exact hw
    · exact ih.wsWhnf hred (strLitToConstructor_WScoped s d)
    · exact byteLitToConstructor_WScoped b d
  cases hfp : env.findProj? sn i with
  | none => rfl
  | some entry =>
    dsimp only
    rw [getAppFn_shiftFrom]
    cases hfn : e₃.getAppFn <;> try rfl
    case fvar => rw [shiftFrom_fvar]; rfl
    case const k us₂ =>
    simp only [shiftFrom]
    simp only [getAppArgs_shiftFrom, List.length_map]
    refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
    rw [projCertAt_shift]
    refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
    simp only [pure, Except.pure, map_ok, Option.map_some]
    rw [getD_map_shiftFrom]
private theorem iotaIndexOk_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d)
    {mI rP cnP : Nat} {tyCtor : Expr} (htel : tyCtor.hasFvar = false)
    {margs idx : List Expr} (hwm : ∀ x ∈ margs, WScoped d x)
    (hwi : ∀ x ∈ idx, WScoped d x) :
    iotaIndexOk r env (d + 1) mI rP cnP tyCtor
        (margs.map (shiftFrom p)) (idx.map (shiftFrom p)) =
      iotaIndexOk r env d mI rP cnP tyCtor margs idx := by
  by_cases hmr : mI = rP
  · simp only [iotaIndexOk, ite_eq_left hmr]
  · simp only [iotaIndexOk, ite_eq_right hmr]
    have hres := piResidual_shiftFrom (p := p) margs tyCtor
    rw [shiftFrom_eq_self_of_not_hasFvar htel] at hres
    rw [hres]
    cases hresid : piResidual tyCtor margs with
    | none => rfl
    | some residual =>
      simp only [Option.map_some]
      have hwres : WScoped d residual :=
        piResidual_WScoped hresid (WScoped.of_not_hasFvar htel) hwm
      have h4 := defEqList_shift henv ih hpd
        (as := residual.getAppArgs.drop cnP) (bs := idx)
        (fun x hx => hwres.getAppArgs x (List.mem_of_mem_drop hx)) hwi
      simp only [List.map_drop] at h4
      rw [← getAppArgs_shiftFrom] at h4
      exact h4

private theorem isStrLit_shiftFrom {p : Nat} {e : Expr} :
    (shiftFrom p e).isStrLit = e.isStrLit := by
  cases e <;> first | rfl | (rw [shiftFrom_fvar]; done) | (rw [shiftFrom_fvar]; rfl)

/-- The major chain commutes with the shift, in either order. -/
private theorem prepareMajor_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) (recName : Name) (isK : Bool)
    (rules : List RecRule) {major : Expr} (hwmaj : WScoped d major) :
    prepareMajor mode r env (d + 1) recName isK rules
        (shiftFrom p major) =
      (prepareMajor mode r env d recName isK rules major).map
        (shiftFrom p) := by
  simp only [prepareMajor]
  by_cases hk : isK = true
  · rw [ite_eq_left hk, ite_eq_left hk]
    refine bind_rel _ _ (majorToCtor_shift henv ih hpd recName isK rules hwmaj) ?_
    intro m₁ hm₁
    have hw₁ : WScoped d m₁ := by
      rcases majorToCtor_inv hm₁ with rfl | ⟨hwsc, -, -, -⟩
      · exact hwmaj
      · exact WScoped.of_wscopedB hwsc
    rw [isCtorApp_shiftFrom]
    exact ite_rel _ (fun _ => litMajorToCtor_shift henv ih hpd hw₁) (fun _ => rfl)
  · rw [ite_eq_right hk, ite_eq_right hk, isStrLit_shiftFrom]
    -- the chain after the first rescue attempt (task #342 R2), at any
    -- scoped intermediate major
    have tail : ∀ {mE : Expr}, WScoped d mE →
        (if (isCtorApp env (shiftFrom p mE) && !(shiftFrom p mE).isNatSuccApp) = true then
            pure (shiftFrom p mE)
          else do
            if ← majorIsProof r env (d + 1) rules (shiftFrom p mE) then pure (shiftFrom p mE) else
            let major₀ ← r.whnf (d + 1) (shiftFrom p mE)
            let major₁ ← litMajorToCtor r env (d + 1) major₀
            majorToCtor mode r env (d + 1) recName isK rules major₁) =
          (if (isCtorApp env mE && !mE.isNatSuccApp) = true then pure mE
            else do
              if ← majorIsProof r env d rules mE then pure mE else
              let major₀ ← r.whnf d mE
              let major₁ ← litMajorToCtor r env d major₀
              majorToCtor mode r env d recName isK rules major₁).map
            (shiftFrom p) := by
      intro mE hwE
      rw [isCtorApp_shiftFrom, isNatSuccApp_shiftFrom]
      refine ite_rel _ (fun _ => rfl) (fun _ => ?_)
      refine bind_rel_eq _ (majorIsProof_shift henv ih hpd rules hwE) ?_
      intro b _
      refine ite_rel _ (fun _ => rfl) (fun _ => ?_)
      refine bind_rel _ _ (ih.whnf hpd hwE) ?_
      intro m₀ hm₀
      have hw₀ : WScoped d m₀ := ih.wsWhnf hm₀ hwE
      refine bind_rel _ _ (litMajorToCtor_shift henv ih hpd hw₀) ?_
      intro m₁ hm₁
      have hw₁ : WScoped d m₁ := by
        rcases litMajorToCtor_inv hm₁ with rfl | ⟨s, -, -, hred⟩ | ⟨b, -, -, rfl⟩
        · exact litToCtorIfNat_WScoped hw₀
        · exact ih.wsWhnf hred (strLitToConstructor_WScoped s d)
        · exact byteLitToConstructor_WScoped b d
      exact majorToCtor_shift henv ih hpd recName isK rules hw₁
    by_cases hs : major.isStrLit = true
    · rw [ite_eq_left hs, ite_eq_left hs]
      exact tail hwmaj
    · rw [ite_eq_right hs, ite_eq_right hs]
      refine bind_rel _ _ (majorToCtor_shift henv ih hpd recName isK rules hwmaj) ?_
      intro m₁ hm₁
      have hw₁ : WScoped d m₁ := by
        rcases majorToCtor_inv hm₁ with rfl | ⟨hwsc, -, -, -⟩
        · exact hwmaj
        · exact WScoped.of_wscopedB hwsc
      exact tail hw₁

private theorem iotaRec_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {e : Expr}
    (hwe : WScoped d e) :
    iotaRec mode r env (d + 1) (shiftFrom p e) =
      (iotaRec mode r env d e).map
        (Option.map (shiftFrom p)) := by
  simp only [iotaRec]
  rw [getAppFn_shiftFrom]
  cases hfn : e.getAppFn <;> try rfl
  case fvar => rw [shiftFrom_fvar]; rfl
  case const c us =>
  simp only [shiftFrom]
  cases hfc : env.find? c with
  | none => rfl
  | some ci =>
    cases ci <;> try rfl
    case recInfo cv mI rP isK rules =>
    dsimp only
    simp only [getAppArgs_shiftFrom, List.length_map]
    refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
    rw [getD_map_shiftFrom]
    have hwgd : WScoped d (e.getAppArgs.getD mI (.bvar 0)) :=
      wscoped_getD (fun x hx => hwe.getAppArgs x hx) _
    refine bind_rel _ _ (prepareMajor_shift henv ih hpd c isK rules hwgd) ?_
    intro major hmaj
    have hwmaj : WScoped d major := prepareMajor_WScoped ih.wsWhnf hmaj hwgd
    rw [getAppFn_shiftFrom]
    cases hmfn : major.getAppFn <;> try rfl
    case fvar => rw [shiftFrom_fvar]; rfl
    case const cj usj =>
    simp only [shiftFrom]
    cases hfj : env.find? cj with
    | none => rfl
    | some cij =>
      cases cij <;> try rfl
      case ctorInfo cvj cnP cnF _ =>
      dsimp only
      cases hrule : rules.find? (fun r' => r'.ctor == cj) with
      | none => rfl
      | some rl =>
        dsimp only
        simp only [getAppArgs_shiftFrom, List.length_map]
        refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
        -- the level comparand does not read the argument spine
        rw [recFireComparands_fst_congr rl cv.levelParams us
            cvj.levelParams (e.getAppArgs.map (shiftFrom p))
            e.getAppArgs rP]
        -- the stored nested instantiations are fvar-free (`EnvWF`)
        have hpins : ∀ lvls pins, rl.fire = .nested lvls pins →
            ∀ pin ∈ pins, pin.hasFvar = false := by
          intro lvls pins hf' pin hpin
          obtain ⟨-, -, -, -, g5⟩ :=
            (henv.consts _ (Env.find?_mem hfc)).2.2.2.2.2 cv mI rP isK rules rfl rl
              (List.mem_of_find?_eq_some hrule)
          exact ((g5 lvls pins hf').2.2.1 pin hpin).1
        have h1 := defEqList_shift henv ih hpd
          (as := major.getAppArgs.take cnP)
          (bs := (recFireComparands rl cnP cv.levelParams us
            cvj.levelParams e.getAppArgs rP).2)
          (fun x hx => hwmaj.getAppArgs x (List.mem_of_mem_take hx))
          (recFireComparands_snd_WScoped rl cv.levelParams us
            cvj.levelParams e.getAppArgs rP
            (fun x hx => hwe.getAppArgs x hx) hpins)
        rw [← recFireComparands_snd_shift rl cv.levelParams us
          cvj.levelParams e.getAppArgs rP hpins,
          List.map_take] at h1
        have htel₂ : (cvj.type.instantiateLevelParams cvj.levelParams
            usj).hasFvar = false := by
          rw [hasFvar_instantiateLevelParams]
          exact (henv.consts _ (Env.find?_mem hfj)).1
        refine bind_rel_eq _ ?_ ?_
        · -- Task #342 (r1): the whole case-3 decision is now gated on
          -- `mode.verifiedChecks`, one `by_cases` outside the existing
          -- case split's; at the trusted mode both sides are
          -- `pure true`, closed by the `rw` alone.
          by_cases hμ : mode.verifiedChecks = true
          · rw [ite_eq_left hμ, ite_eq_left hμ]
            -- the split reads the closed former alone
            refine bind_congr_eq rfl fun c3 _ => ?_
            by_cases h3 : c3 = true
            · rw [ite_eq_left h3, ite_eq_left h3]
              refine bind_congr_eq rfl ?_
              intro b₀ _
              refine ite_congr' (fun _ => ?_) (fun _ => rfl)
              refine bind_congr_eq h1 ?_
              intro b₁ _
              refine ite_congr' (fun _ => ?_) (fun _ => rfl)
              have h3c := iotaCertsFull_shift henv ih hpd
                (ty := cvj.type.instantiateLevelParams cvj.levelParams usj)
                (WScoped.of_not_hasFvar htel₂)
                (args := major.getAppArgs)
                (fun x hx => hwmaj.getAppArgs x hx)
              rw [shiftFrom_eq_self_of_not_hasFvar htel₂] at h3c
              refine bind_congr_eq h3c ?_
              intro b₃ _
              refine ite_congr' (fun _ => ?_) (fun _ => rfl)
              -- the index comparison (only where indices exist): the closed
              -- telescope peeled along the shifted spines
              have hidx := iotaIndexOk_shift henv ih hpd htel₂
                (mI := mI) (rP := rP) (cnP := cnP)
                (margs := major.getAppArgs) (idx := (e.getAppArgs.take mI).drop rP)
                (fun x hx => hwmaj.getAppArgs x hx)
                (fun x hx => hwe.getAppArgs x
                  (List.mem_of_mem_take (List.mem_of_mem_drop hx)))
              simp only [List.map_drop, List.map_take] at hidx
              exact hidx
            · rw [ite_eq_right h3, ite_eq_right h3]
          · rw [ite_eq_right hμ, ite_eq_right hμ]
        intro b₄ _
        refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
        have hrhs : ((rl.rhs.lamBody (rP + rl.nfields)).instantiateLevelParams cv.levelParams
            us).hasFvar = false := by
          obtain ⟨-, -, -, -, -, hrules⟩ := henv.consts _ (Env.find?_mem hfc)
          obtain ⟨hrf, -, -, -, -⟩ := hrules cv mI rP isK rules rfl rl
            (List.mem_of_find?_eq_some hrule)
          rw [hasFvar_instantiateLevelParams]
          exact Expr.hasFvar_lamBody _ hrf
        have hout : rl.iotaReduct cv.levelParams us rP
            ((List.map (shiftFrom p) e.getAppArgs).take rP ++
              (List.map (shiftFrom p) major.getAppArgs).drop cnP) =
            shiftFrom p (rl.iotaReduct cv.levelParams us rP
              (e.getAppArgs.take rP ++
                major.getAppArgs.drop cnP)) := by
          rw [RecRule.iotaReduct_eq_instSpine, RecRule.iotaReduct_eq_instSpine,
            shiftFrom_instSpine, shiftFrom_eq_self_of_not_hasFvar hrhs, List.map_append,
            List.map_take, List.map_drop]
          simp only [List.length_append, List.length_take, List.length_drop, List.length_map]
        rw [hout]
        rfl

/-! ## The body step lemmas -/

private theorem whnfCore_step (henv : EnvWF env)
    (ih : ShiftClaims r) : WhnfCoreShift (whnfCoreBody mode r env) := by
  intro c p d hpd e hw
  match e with
  | .bvar i => rfl
  | .sort u => rfl
  | .fvar idx ty =>
    rw [shiftFrom_fvar]
    simp only [whnfCoreBody, pure, Except.pure, map_ok, shiftFrom_fvar]
  | .forallE ty body => rfl
  | .lam ty body => rfl
  | .const n us => rfl
  | .lit l => rfl
  | .letE ty v body =>
    -- ζ: the body at the value
    simp only [WScoped] at hw
    show whnfCoreBody mode r env c (d + 1)
        (.letE (shiftFrom p ty) (shiftFrom p v) (shiftFrom p body)) =
      (whnfCoreBody mode r env c d (.letE ty v body)).map
        (shiftFrom p)
    simp only [whnfCoreBody]
    have h := ih.whnfCore (c := c) hpd (WScoped.instantiate1_gen hw.2.1 0 hw.2.2)
    rw [shiftFrom_instantiate1_gen] at h
    exact h
  | .app f a =>
    simp only [WScoped] at hw
    rw [shiftFrom_app]
    simp only [whnfCoreBody]
    refine bind_rel _ _ (ih.whnfCore hpd hw.1) ?_
    intro f' hf'
    have hwf' : WScoped d f' := ih.wsCore hf' hw.1
    have hiota : ∀ (f'' : Expr), WScoped d f'' →
        (iotaRec mode r env (d + 1)
            (.app (shiftFrom p f'') (shiftFrom p a)) >>= fun o =>
          match o with
          | some e'' => r.whnfCore c (d + 1) e''
          | none => pure (.app (shiftFrom p f'') (shiftFrom p a))) =
        ((iotaRec mode r env d (.app f'' a) >>= fun o =>
          match o with
          | some e'' => r.whnfCore c d e''
          | none => pure (.app f'' a)).map (shiftFrom p)) := by
      intro f'' hwf''
      have hwapp : WScoped d (Expr.app f'' a) := by
        simp only [WScoped]; exact ⟨hwf'', hw.2⟩
      refine bind_rel _ _ (iotaRec_shift henv ih hpd hwapp) ?_
      intro o ho
      cases o with
      | none => rfl
      | some e'' =>
        exact ih.whnfCore hpd (iotaRec_WScoped henv ih.toScoped ho hwapp)
    cases f' with
    | lam ty₁ body₁ =>
      simp only [WScoped] at hwf'
      dsimp only [shiftFrom]
      -- uniform β: the reduct step, no certificate
      have h := ih.whnfCore (c := c) hpd
        (WScoped.instantiate1_gen hw.2 0 hwf'.2)
      rw [shiftFrom_instantiate1_gen] at h
      exact h
    | bvar i => exact hiota _ hwf'
    | fvar idx ty =>
      have h := hiota _ hwf'
      simp only [shiftFrom_fvar] at h ⊢
      exact h
    | sort u => exact hiota _ hwf'
    | const n' us => exact hiota _ hwf'
    | forallE ty' body' => exact hiota _ hwf'
    | letE ty' v' body' => exact hiota _ hwf'
    | lit l => exact hiota _ hwf'
    | proj s' i' e' => exact hiota _ hwf'
    | app f'' a'' => exact hiota _ hwf'
  | .proj sn i pe =>
    simp only [WScoped] at hw
    show whnfCoreBody mode r env c (d + 1)
        (.proj sn i (shiftFrom p pe)) =
      (whnfCoreBody mode r env c d (.proj sn i pe)).map
        (shiftFrom p)
    cases c
    · simp only [whnfCoreBody, Bool.false_eq_true, ↓reduceIte]
      refine bind_rel (shiftFrom p) _ (ih.whnf hpd hw) ?_
      intro e₂ he₂
      have hwe₂ : WScoped d e₂ := ih.wsWhnf he₂ hw
      refine bind_rel _ _ (reduceProjCore_shift henv ih hpd hwe₂) ?_
      intro o ho
      cases o with
      | none => rfl
      | some m =>
        simp only [Option.map_some]
        exact ih.whnfCore hpd (reduceProjCore_pres (WScoped d)
          (fun hx => hx.getAppArgs) (fun h hx => ih.wsWhnf h hx)
          (fun s _ => strLitToConstructor_WScoped s d) (fun b _ => byteLitToConstructor_WScoped b d)
          ho hwe₂)
    · simp only [whnfCoreBody, ↓reduceIte]
      refine bind_rel (shiftFrom p) _ (ih.whnfCore hpd hw) ?_
      intro e₂ he₂
      have hwe₂ : WScoped d e₂ := ih.wsCore he₂ hw
      refine bind_rel _ _ (reduceProjCore_shift henv ih hpd hwe₂) ?_
      intro o ho
      cases o with
      | none => rfl
      | some m =>
        simp only [Option.map_some]
        exact ih.whnfCore hpd (reduceProjCore_pres (WScoped d)
          (fun hx => hx.getAppArgs) (fun h hx => ih.wsWhnf h hx)
          (fun s _ => strLitToConstructor_WScoped s d) (fun b _ => byteLitToConstructor_WScoped b d)
          ho hwe₂)


/-- `recEtaPartial` reads the head constant and the spine length, both
shift-invariant. -/
private theorem recEtaPartial_shiftFrom {env : Env} (p : Nat) (e : Expr) :
    recEtaPartial env (shiftFrom p e) = recEtaPartial env e := by
  unfold recEtaPartial
  rw [getAppFn_shiftFrom, getAppArgs_shiftFrom, List.length_map]
  generalize e.getAppFn = f
  cases f <;> try rfl
  case fvar => rw [shiftFrom_fvar]

/-- The scoping of the reduced η-expansion (task #632). -/
theorem recEtaTele_WScoped (henv : EnvWF env) (hs : CoreFns.Scoped r) :
    ∀ (k d : Nat) {f T e : Expr},
      recEtaTele mode r env k d f T = .ok (some e) →
      WScoped d f → WScoped d T → WScoped d e
  | 0, _, _, _, _, h, hwf, _ => iotaRec_WScoped henv hs (recEtaTele_zero_inv h).1 hwf
  | k + 1, d, f, T, _, h, hwf, hwT => by
    obtain ⟨dom, body, e', hw, hr, rfl⟩ := recEtaTele_succ_inv h
    have hwW := hs.wsWhnf hw hwT
    simp only [WScoped] at hwW
    have h' := recEtaTele_WScoped henv hs k (d + 1) hr
      (by simp only [WScoped]; exact ⟨hwf.mono (Nat.le_succ d), Nat.lt_succ_self d, hwW.1⟩)
      (WScoped.instantiate1 hwW.1 0 hwW.2)
    simp only [WScoped]
    exact ⟨hwW.1, WScoped.abstract1 0 h'⟩

private theorem recEtaTele_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p : Nat} :
    ∀ (k d : Nat) {f T : Expr}, p ≤ d → WScoped d f → WScoped d T →
      recEtaTele mode r env k (d + 1) (shiftFrom p f) (shiftFrom p T) =
        (recEtaTele mode r env k d f T).map (Option.map (shiftFrom p))
  | 0, d, f, T, hpd, hwf, hwT => by
    simp only [recEtaTele]
    refine bind_rel _ _ (iotaRec_shift henv ih hpd hwf) ?_
    intro o ho
    cases o with
    | none => rfl
    | some e =>
      have hwe : WScoped d e := iotaRec_WScoped henv ih.toScoped ho hwf
      dsimp only [Option.map]
      by_cases hv : mode.verifiedChecks = true
      · simp only [hv, ↓reduceIte]
        refine bind_rel _ _ (ih.infer hpd hwe) ?_
        intro te hte
        have hwte : WScoped d te := ih.wsInfer hte hwe
        refine bind_rel_eq _ (ih.defeq hpd hwte hwT) ?_
        intro v _
        cases v <;> rfl
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        rfl
  | k + 1, d, f, T, hpd, hwf, hwT => by
    simp only [recEtaTele]
    refine bind_rel _ _ (ih.whnf hpd hwT) ?_
    intro w hw
    have hwW := ih.wsWhnf hw hwT
    cases w with
    | forallE dom body =>
      simp only [WScoped] at hwW
      simp only [shiftFrom]
      have h := recEtaTele_shift henv ih k (d + 1) (p := p) (by omega)
        (show WScoped (d + 1) (Expr.app f (.fvar d dom)) by
          simp only [WScoped]; exact ⟨hwf.mono (Nat.le_succ d), Nat.lt_succ_self d, hwW.1⟩)
        (WScoped.instantiate1 hwW.1 0 hwW.2)
      rw [shiftFrom_instantiate1 hpd, shiftFrom_app, shiftFrom_fvar_ge hpd] at h
      refine bind_rel _ _ h ?_
      intro o _
      cases o with
      | none => rfl
      | some e =>
        show pure _ = Except.map _ (pure _)
        rw [← shiftFrom_abstract1 hpd]; rfl
    | fvar i ty =>
      simp only [shiftFrom]
      by_cases hi : i ≥ p <;> simp only [hi, ↓reduceIte] <;> rfl
    | _ => rfl

private theorem recEtaCert_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {a b : Expr}
    (hwa : WScoped d a) (hwb : WScoped d b) :
    recEtaCert mode r env (d + 1) (shiftFrom p a) (shiftFrom p b) =
      recEtaCert mode r env d a b := by
  simp only [recEtaCert]
  rw [ioNeutral_shiftFrom, recEtaPartial_shiftFrom]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  cases recEtaPartial env b with
  | none => rfl
  | some k =>
  dsimp only
  refine bind_congr _ (ih.inferIO hpd hwb) ?_
  intro tb htb
  have hwtb : WScoped d tb := ih.wsIO htb hwb
  refine bind_congr _ (recEtaTele_shift henv ih k d hpd hwb hwtb) ?_
  intro o ho
  cases o with
  | none => rfl
  | some lam => exact ih.defeq hpd hwa (recEtaTele_WScoped henv ih.toScoped k d ho hwb hwtb)

private theorem stuckIrrel_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {a b : Expr}
    (hwa : WScoped d a) (hwb : WScoped d b) :
    stuckIrrel mode r env (d + 1) (shiftFrom p a) (shiftFrom p b) =
      stuckIrrel mode r env d a b := by
  simp only [stuckIrrel]
  refine bind_congr_eq (recEtaCert_shift henv ih hpd hwa hwb) ?_
  intro b₁ _
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr_eq (recEtaCert_shift henv ih hpd hwb hwa) ?_
  intro b₂ _
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr_eq (structEtaCert_shift henv ih hpd hwa hwb) ?_
  intro b₃ _
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr_eq (structEtaCert_shift henv ih hpd hwb hwa) ?_
  intro b₄ _
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr_eq (structUnitCert_shift henv ih hpd hwa hwb) ?_
  intro b₅ _
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  exact proofIrrel_shift henv ih hpd hwa hwb

/-- The reduction *loop* commutes with the shift, by induction on its
own step budget (task #106); the per-step head normalization comes
from the record's claims `ih`. -/
theorem whnfLoop_shift (henv : EnvWF env)
    (ih : ShiftClaims r) :
    ∀ (n : Nat) {p d : Nat}, p ≤ d → ∀ {e : Expr}, WScoped d e →
      whnfLoop r env (d + 1) n (shiftFrom p e) =
        (whnfLoop r env d n e).map (shiftFrom p) := by
  intro n
  induction n with
  | zero => intro p d hpd e hw; rfl
  | succ n ihN =>
  intro p d hpd e hw
  simp only [whnfLoop, whnfStep]
  refine bind_rel _ _ (ih.whnfCore hpd hw) ?_
  intro e₁ he₁
  have hwe₁ : WScoped d e₁ := ih.wsCore he₁ hw
  refine bind_rel _ _ (reduceNat_shift henv ih hpd hwe₁) ?_
  intro o ho
  cases o with
  | some e₂ =>
    simp only [Option.map_some]
    have hwe₂ : WScoped d e₂ := by
      rcases reduceNat_inv ho with ⟨k, rfl⟩ | ⟨bn, rfl⟩ <;>
        simp [WScoped]
    rw [isLit_shiftFrom]
    by_cases hl : e₂.isLit = true
    · rw [ite_eq_left hl, ite_eq_left hl]; rfl
    · rw [ite_eq_right hl, ite_eq_right hl]; exact ihN hpd hwe₂
  | none =>
    rw [unfoldDefinition_shiftFrom henv]
    cases hu : unfoldDefinition env e₁ with
    | none => rfl
    | some e₂ =>
      simp only [Option.map_some]
      exact ihN hpd (unfoldDefinition_WScoped henv hu hwe₁)

private theorem whnf_step (henv : EnvWF env)
    (ih : ShiftClaims r) : ExprShift (whnfBody r env) := by
  intro p d hpd e hw
  exact whnfLoop_shift henv ih whnfLoopFuel hpd hw

private theorem infer_step (henv : EnvWF env)
    (ih : ShiftClaims r) : ExprShift (inferBody r env) := by
  intro p d hpd e hw
  match e with
  | .bvar i => rfl
  | .letE ty v body =>
    -- official `infer_let`: the type's sort, the value against the
    -- type, the body at the value
    simp only [WScoped] at hw
    show inferBody r env (d + 1)
        (.letE (shiftFrom p ty) (shiftFrom p v) (shiftFrom p body)) =
      (inferBody r env d (.letE ty v body)).map
        (shiftFrom p)
    simp only [inferBody]
    refine bind_rel (shiftFrom p) _ (ih.infer hpd hw.1) ?_
    intro tty htty
    have hwtty : WScoped d tty := ih.wsInfer htty hw.1
    refine bind_rel_eq _ (ensureSort_shift henv ih hpd hwtty) ?_
    intro u _
    refine bind_rel (shiftFrom p) _ (ih.infer hpd hw.2.1) ?_
    intro tv htv
    have hwtv : WScoped d tv := ih.wsInfer htv hw.2.1
    refine bind_rel_eq _ (ih.defeq hpd hwtv hw.1) ?_
    intro bb _
    refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
    have h := ih.infer hpd (WScoped.instantiate1_gen hw.2.1 0 hw.2.2)
    rw [shiftFrom_instantiate1_gen] at h
    exact h
  | .sort u => rfl
  | .lit (.natVal n) =>
    show inferBody r env (d + 1) (.lit (.natVal n)) =
      (inferBody r env d (.lit (.natVal n))).map
        (shiftFrom p)
    simp only [inferBody]
    exact ite_rel _ (fun _ => rfl) (fun _ => rfl)
  | .lit (.strVal str) =>
    show inferBody r env (d + 1) (.lit (.strVal str)) =
      (inferBody r env d (.lit (.strVal str))).map
        (shiftFrom p)
    simp only [inferBody]
    exact ite_rel _ (fun _ => rfl) (fun _ => rfl)
  | .lit (.byteArrayVal b) =>
    show inferBody r env (d + 1) (.lit (.byteArrayVal b)) =
      (inferBody r env d (.lit (.byteArrayVal b))).map
        (shiftFrom p)
    simp only [inferBody]
    exact ite_rel _ (fun _ => rfl) (fun _ => rfl)
  | .fvar idx ty =>
    simp only [WScoped] at hw
    rw [shiftFrom_fvar]
    simp only [inferBody]
    rw [ite_eq_left (show shiftIdx p idx < d + 1 by
          simp only [shiftIdx]; split <;> omega),
        ite_eq_left hw.1]
    by_cases hp : p ≤ idx
    · simp [shiftTy, hp, pure, Except.pure]
    · simp only [shiftTy, ite_eq_right hp, pure, Except.pure, map_ok]
      rw [shiftFrom_eq_self (fvarsBelow_mono (by omega) hw.2.fvarsBelow)]
  | .const n us =>
    show inferBody r env (d + 1) (.const n us) =
      (inferBody r env d (.const n us)).map (shiftFrom p)
    simp only [inferBody]
    cases hf : env.find? n with
    | none => rfl
    | some ci =>
      dsimp only
      refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
      have hty : (ci.toConstantVal.type.instantiateLevelParams
          ci.toConstantVal.levelParams us).hasFvar = false := by
        rw [hasFvar_instantiateLevelParams]
        exact (henv.consts _ (Env.find?_mem hf)).1
      simp only [pure, Except.pure, map_ok,
        shiftFrom_eq_self_of_not_hasFvar hty]
  | .forallE ty body =>
    simp only [WScoped] at hw
    show inferBody r env (d + 1)
        (.forallE (shiftFrom p ty) (shiftFrom p body)) =
      (inferBody r env d (.forallE ty body)).map
        (shiftFrom p)
    simp only [inferBody]
    refine bind_rel _ _ (ih.infer hpd hw.1) ?_
    intro tty htty
    refine bind_rel _ _
      (ih.whnf hpd (ih.wsInfer htty hw.1)) ?_
    intro w _
    cases w <;> try rfl
    case fvar => rw [shiftFrom_fvar]; rfl
    case sort u =>
    have hwo : WScoped (d + 1) (body.instantiate1 (.fvar d ty)) :=
      WScoped.instantiate1 hw.1 0 hw.2
    have hbody := ih.infer (p := p) (d := d + 1) (by omega) hwo
    rw [shiftFrom_instantiate1 hpd] at hbody
    refine bind_rel _ _ hbody ?_
    intro bt hbt
    have hwbt : WScoped (d + 1) bt :=
      ih.wsInfer hbt hwo
    refine bind_rel_eq _ (ensureSort_shift henv ih (p := p)
      (d := d + 1) (by omega) hwbt) ?_
    intro v _
    rfl
  | .lam ty body =>
    simp only [WScoped] at hw
    show inferBody r env (d + 1)
        (.lam (shiftFrom p ty) (shiftFrom p body)) =
      (inferBody r env d (.lam ty body)).map
        (shiftFrom p)
    simp only [inferBody]
    refine bind_rel _ _ (ih.infer hpd hw.1) ?_
    intro tty htty
    refine bind_rel _ _
      (ih.whnf hpd (ih.wsInfer htty hw.1)) ?_
    intro w _
    cases w <;> try rfl
    case fvar => rw [shiftFrom_fvar]; rfl
    case sort u =>
    have hwo : WScoped (d + 1) (body.instantiate1 (.fvar d ty)) :=
      WScoped.instantiate1 hw.1 0 hw.2
    have hbody := ih.infer (p := p) (d := d + 1) (by omega) hwo
    rw [shiftFrom_instantiate1 hpd] at hbody
    refine bind_rel _ _ hbody ?_
    intro bt hbt
    have hwbt : WScoped (d + 1) bt :=
      ih.wsInfer hbt hwo
    show pure _ = Except.map _ (pure _)
    rw [← shiftFrom_abstract1 hpd]; rfl
  | .app f a =>
    simp only [WScoped] at hw
    rw [shiftFrom_app]
    simp only [inferBody]
    refine bind_rel _ _ (ih.infer hpd hw.1) ?_
    intro tf htf
    refine bind_rel _ _
      (ih.whnf hpd (ih.wsInfer htf hw.1)) ?_
    intro w hww
    cases w <;> try rfl
    case fvar => rw [shiftFrom_fvar]; rfl
    case forallE ty' body' =>
    have hwPi : WScoped d (Expr.forallE ty' body') :=
      ih.wsWhnf hww (ih.wsInfer htf hw.1)
    simp only [WScoped] at hwPi
    refine bind_rel _ _ (ih.infer hpd hw.2) ?_
    intro ta hta
    -- the argument check at the argument's mode (task #353): the
    -- shift keeps an `eagerReduce _ _` argument one
    have hdeq : defeqArg r (d + 1) (shiftFrom p a)
        (shiftFrom p ta) (shiftFrom p ty') =
        defeqArg r d a ta ty' := by
      unfold defeqArg
      rw [isEagerReduce_shiftFrom]
      split
      · exact ih.defeqE hpd (ih.wsInfer hta hw.2) hwPi.1
      · exact ih.defeq hpd (ih.wsInfer hta hw.2) hwPi.1
    refine bind_rel_eq _ hdeq ?_
    intro bb _
    refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
    rw [← shiftFrom_instantiate1_gen]
    rfl
  | .proj sn i pe =>
    simp only [WScoped] at hw
    show inferBody r env (d + 1)
        (.proj sn i (shiftFrom p pe)) =
      (inferBody r env d (.proj sn i pe)).map
        (shiftFrom p)
    simp only [inferBody]
    refine bind_rel _ _ (ih.infer hpd hw) ?_
    intro te hte
    refine bind_rel _ _
      (ih.whnf hpd (ih.wsInfer hte hw)) ?_
    intro w hww
    rw [getAppFn_shiftFrom]
    cases hfn : w.getAppFn <;> try rfl
    case fvar => rw [shiftFrom_fvar]; rfl
    case const T us₂ =>
    simp only [shiftFrom]
    cases hfp : env.findProj? T i with
    | none => rfl
    | some entry =>
      dsimp only
      simp only [getAppArgs_shiftFrom, List.length_map]
      refine ite_rel _ (fun hc => ?_) (fun _ => rfl)
      -- task #175 S1: the body's instantiation commutes with the
      -- shift — the body is fvar-free, so the shift passes to the
      -- spine and the subject
      obtain ⟨-, hlen, -⟩ := hc
      have hsh := ProjEntry.typeAt_shiftFrom (p := p) henv hfp us₂ hlen pe
      -- the guard reads the entry and the levels, not the subject or
      -- the depth: one run on both sides, then the residual
      generalize checkProjGuard r.inferIO r.whnf env entry us₂ = g
      cases g with
      | error _ => rfl
      | ok _ =>
        rw [← hsh]
        rfl

/-- The io body commutes with the shift (task #172 B4): `infer_step`'s
walk at the io grade.  Its record is the one the io body recurses over
(the knot's io view), whose `infer` slot is the io slot. -/
private theorem inferIO_step (henv : EnvWF env)
    (ih : ShiftClaims r) : ExprShift (inferBodyIO r env) := by
  intro p d hpd e hw
  match e with
  | .bvar i => rfl
  | .letE ty v body =>
    -- official `infer_let` at `infer_only`: the body at the value
    simp only [WScoped] at hw
    show inferBodyIO r env (d + 1)
        (.letE (shiftFrom p ty) (shiftFrom p v) (shiftFrom p body)) =
      (inferBodyIO r env d (.letE ty v body)).map
        (shiftFrom p)
    simp only [inferBodyIO]
    have h := ih.infer hpd (WScoped.instantiate1_gen hw.2.1 0 hw.2.2)
    rw [shiftFrom_instantiate1_gen] at h
    exact h
  | .sort u => rfl
  | .lit (.natVal n) =>
    show inferBodyIO r env (d + 1) (.lit (.natVal n)) =
      (inferBodyIO r env d (.lit (.natVal n))).map
        (shiftFrom p)
    simp only [inferBodyIO]
    exact ite_rel _ (fun _ => rfl) (fun _ => rfl)
  | .lit (.strVal str) =>
    show inferBodyIO r env (d + 1) (.lit (.strVal str)) =
      (inferBodyIO r env d (.lit (.strVal str))).map
        (shiftFrom p)
    simp only [inferBodyIO]
    exact ite_rel _ (fun _ => rfl) (fun _ => rfl)
  | .lit (.byteArrayVal b) =>
    show inferBodyIO r env (d + 1) (.lit (.byteArrayVal b)) =
      (inferBodyIO r env d (.lit (.byteArrayVal b))).map
        (shiftFrom p)
    simp only [inferBodyIO]
    exact ite_rel _ (fun _ => rfl) (fun _ => rfl)
  | .fvar idx ty =>
    simp only [WScoped] at hw
    rw [shiftFrom_fvar]
    simp only [inferBodyIO]
    rw [ite_eq_left (show shiftIdx p idx < d + 1 by
          simp only [shiftIdx]; split <;> omega),
        ite_eq_left hw.1]
    by_cases hp : p ≤ idx
    · simp [shiftTy, hp, pure, Except.pure]
    · simp only [shiftTy, ite_eq_right hp, pure, Except.pure, map_ok]
      rw [shiftFrom_eq_self (fvarsBelow_mono (by omega) hw.2.fvarsBelow)]
  | .const n us =>
    show inferBodyIO r env (d + 1) (.const n us) =
      (inferBodyIO r env d (.const n us)).map (shiftFrom p)
    simp only [inferBodyIO]
    cases hf : env.find? n with
    | none => rfl
    | some ci =>
      dsimp only
      refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
      have hty : (ci.toConstantVal.type.instantiateLevelParams
          ci.toConstantVal.levelParams us).hasFvar = false := by
        rw [hasFvar_instantiateLevelParams]
        exact (henv.consts _ (Env.find?_mem hf)).1
      simp only [pure, Except.pure, map_ok,
        shiftFrom_eq_self_of_not_hasFvar hty]
  | .forallE ty body =>
    simp only [WScoped] at hw
    show inferBodyIO r env (d + 1)
        (.forallE (shiftFrom p ty) (shiftFrom p body)) =
      (inferBodyIO r env d (.forallE ty body)).map
        (shiftFrom p)
    simp only [inferBodyIO]
    refine bind_rel _ _ (ih.infer hpd hw.1) ?_
    intro tty htty
    refine bind_rel _ _
      (ih.whnf hpd (ih.wsInfer htty hw.1)) ?_
    intro w _
    cases w <;> try rfl
    case fvar => rw [shiftFrom_fvar]; rfl
    case sort u =>
    have hwo : WScoped (d + 1) (body.instantiate1 (.fvar d ty)) :=
      WScoped.instantiate1 hw.1 0 hw.2
    have hbody := ih.infer (p := p) (d := d + 1) (by omega) hwo
    rw [shiftFrom_instantiate1 hpd] at hbody
    refine bind_rel _ _ hbody ?_
    intro bt hbt
    have hwbt : WScoped (d + 1) bt :=
      ih.wsInfer hbt hwo
    refine bind_rel_eq _ (ensureSort_shift henv ih (p := p)
      (d := d + 1) (by omega) hwbt) ?_
    intro v _
    rfl
  | .lam ty body =>
    simp only [WScoped] at hw
    show inferBodyIO r env (d + 1)
        (.lam (shiftFrom p ty) (shiftFrom p body)) =
      (inferBodyIO r env d (.lam ty body)).map
        (shiftFrom p)
    simp only [inferBodyIO]
    -- task #168 stage 2: no domain-sort run at the io λ clause
    have hwo : WScoped (d + 1) (body.instantiate1 (.fvar d ty)) :=
      WScoped.instantiate1 hw.1 0 hw.2
    have hbody := ih.infer (p := p) (d := d + 1) (by omega) hwo
    rw [shiftFrom_instantiate1 hpd] at hbody
    refine bind_rel _ _ hbody ?_
    intro bt hbt
    have hwbt : WScoped (d + 1) bt :=
      ih.wsInfer hbt hwo
    show pure _ = Except.map _ (pure _)
    rw [← shiftFrom_abstract1 hpd]; rfl
  | .app f a =>
    simp only [WScoped] at hw
    rw [shiftFrom_app]
    simp only [inferBodyIO]
    refine bind_rel _ _ (ih.infer hpd hw.1) ?_
    intro tf htf
    refine bind_rel _ _
      (ih.whnf hpd (ih.wsInfer htf hw.1)) ?_
    intro w hww
    cases w <;> try rfl
    case fvar => rw [shiftFrom_fvar]; rfl
    case forallE ty' body' =>
    have hwPi : WScoped d (Expr.forallE ty' body') :=
      ih.wsWhnf hww (ih.wsInfer htf hw.1)
    simp only [WScoped] at hwPi
    dsimp only [shiftFrom]
    -- the io application checks no argument (task #346)
    simp only [pure, Except.pure, map_ok]
    rw [← shiftFrom_instantiate1_gen]
  | .proj sn i pe =>
    simp only [WScoped] at hw
    show inferBodyIO r env (d + 1)
        (.proj sn i (shiftFrom p pe)) =
      (inferBodyIO r env d (.proj sn i pe)).map
        (shiftFrom p)
    simp only [inferBodyIO]
    refine bind_rel _ _ (ih.infer hpd hw) ?_
    intro te hte
    refine bind_rel _ _
      (ih.whnf hpd (ih.wsInfer hte hw)) ?_
    intro w hww
    rw [getAppFn_shiftFrom]
    cases hfn : w.getAppFn <;> try rfl
    case fvar => rw [shiftFrom_fvar]; rfl
    case const T us₂ =>
    simp only [shiftFrom]
    cases hfp : env.findProj? T i with
    | none => rfl
    | some entry =>
      dsimp only
      simp only [getAppArgs_shiftFrom, List.length_map]
      refine ite_rel _ (fun hc => ?_) (fun _ => rfl)
      -- task #175 S1: the body's instantiation commutes with the
      -- shift — the body is fvar-free, so the shift passes to the
      -- spine and the subject
      obtain ⟨-, hlen, -⟩ := hc
      have hsh := ProjEntry.typeAt_shiftFrom (p := p) henv hfp us₂ hlen pe
      -- the guard reads the entry and the levels, not the subject or
      -- the depth: one run on both sides, then the residual
      generalize checkProjGuard r.infer r.whnf env entry us₂ = g
      cases g with
      | error _ => rfl
      | ok _ =>
        rw [← hsh]
        rfl

/-- The constructor shortcut's target is read off a closed term, which
the shift fixes. -/
private theorem ctorTarget_shiftFrom {p : Nat} {e : Expr} :
    ctorTarget env (shiftFrom p e) = ctorTarget env e := by
  unfold ctorTarget
  rw [hasFvar_shiftFrom]
  cases h : e.hasFvar
  · rw [shiftFrom_eq_self_of_not_hasFvar h]
  · rfl

/-- The constructor shortcut's gate ignores the shift. -/
private theorem ctorTargetFor_shiftFrom {p : Nat} {eager : Bool} {o e : Expr} :
    ctorTargetFor env eager (shiftFrom p o) (shiftFrom p e) = ctorTargetFor env eager o e := by
  unfold ctorTargetFor
  rw [hasFvar_shiftFrom, ctorTarget_shiftFrom]

/-- A head normal form's head against a constructor ignores the shift
(the head is read only when it is a constant). -/
private theorem ctorHeadAgainst_shiftFrom {p : Nat} {c : Name} {w : Expr} :
    ctorHeadAgainst env c (shiftFrom p w) = ctorHeadAgainst env c w := by
  unfold ctorHeadAgainst
  rw [getAppFn_shiftFrom]
  generalize w.getAppFn = f
  cases f <;> try rfl
  case fvar => rw [shiftFrom_fvar]

/-- A lazy-delta step's outcome under a map of its pair. -/
private def DeltaStep.mapE (σ : Expr → Expr) : DeltaStep → DeltaStep
  | .cont a b => .cont (σ a) (σ b)
  | .eq => .eq
  | .diff => .diff
  | .unknown => .unknown

/-- The lazy-delta loop's outcome under a map of its stuck pair. -/
private def LazyRes.mapE (σ : Expr → Expr) : LazyRes → LazyRes
  | .verdict v => .verdict v
  | .unknown a b => .unknown (σ a) (σ b)

private theorem headIsProj_shiftFrom {p : Nat} {e : Expr} :
    (shiftFrom p e).headIsProj = e.headIsProj := by
  unfold Expr.headIsProj
  rw [getAppFn_shiftFrom]
  cases e.getAppFn <;> first | rfl | (rw [shiftFrom_fvar]; done) | (rw [shiftFrom_fvar]; rfl)

private theorem isNatZero_shiftFrom {p : Nat} {e : Expr} :
    (shiftFrom p e).isNatZero = e.isNatZero := by
  cases e <;> first | rfl | (rw [shiftFrom_fvar]; done) | (rw [shiftFrom_fvar]; rfl)

private theorem natPred?_shiftFrom {p : Nat} {e : Expr} :
    (shiftFrom p e).natPred? = e.natPred?.map (shiftFrom p) := by
  match e with
  | .lit (.natVal 0) => rfl
  | .lit (.natVal (n + 1)) => rfl
  | .lit (.strVal _) | .lit (.byteArrayVal _) => rfl
  | .app (.const c []) x =>
    simp only [shiftFrom, Expr.natPred?]
    split <;> rfl
  | .app (.const c (u :: us)) x => rfl
  | .app (.fvar i t) x =>
    simp only [shiftFrom]
    split <;> rfl
  | .app (.bvar _) _ | .app (.sort _) _ | .app (.app _ _) _ | .app (.lam _ _) _
  | .app (.forallE _ _) _ | .app (.letE _ _ _) _ | .app (.lit _) _
  | .app (.proj _ _ _) _ => rfl
  | .bvar _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _
  | .proj _ _ _ => rfl
  | .fvar i t =>
    simp only [shiftFrom]
    split <;> rfl

/-- The innermost level of `defeqBinders` is shift-invariant. -/
private theorem defeqBindersInner_shift (_henv : EnvWF env)
    (ih : ShiftClaims r) (lam : Bool) {p d : Nat} (hpd : p ≤ d) {b₁ b₂ : Expr}
    (hw₁ : WScoped (d + 1) b₁) (hw₂ : WScoped (d + 1) b₂) :
    defeqBindersInner mode r lam (d + 1) (shiftFrom p b₁)
        (shiftFrom p b₂) =
      defeqBindersInner mode r lam d b₁ b₂ := by
  simp only [defeqBindersInner]
  refine bind_congr_eq (ih.defeq (p := p) (d := d + 1) (by omega) hw₁ hw₂) ?_
  intro bb _
  refine ite_congr' (fun _ => ?_) (fun _ => rfl)
  refine ite_congr' (fun _ => ?_) (fun _ => rfl)
  refine bind_congr _ (ih.infer (p := p) (d := d + 1) (by omega) hw₁) ?_
  intro t₁ ht₁
  refine bind_congr _ (ih.infer (p := p) (d := d + 1) (by omega) hw₂) ?_
  intro t₂ ht₂
  refine bind_congr_eq (ih.defeq (p := p) (d := d + 1) (by omega)
    (ih.wsInfer ht₁ hw₁) (ih.wsInfer ht₂ hw₂)) ?_
  intro _ _
  rfl

private theorem binderPair?_shiftFrom {p : Nat} (lam : Bool) (B₁ B₂ : Expr) :
    Expr.binderPair? lam (shiftFrom p B₁) (shiftFrom p B₂) =
      (Expr.binderPair? lam B₁ B₂).map fun q =>
        (shiftFrom p q.1, shiftFrom p q.2.1, shiftFrom p q.2.2.1, shiftFrom p q.2.2.2) := by
  cases lam <;> cases B₁ <;> cases B₂ <;> (try rw [shiftFrom_fvar]) <;> (try rw [shiftFrom_fvar]) <;>
    simp [shiftFrom, Expr.binderPair?]

/-- A binder of either kind is well scoped iff its parts are. -/
private theorem WScoped_binderOf {d : Nat} {lam : Bool} {t b : Expr}
    (h : WScoped d (Expr.binderOf lam t b)) : WScoped d t ∧ WScoped d b := by
  cases lam <;> simpa [Expr.binderOf, WScoped] using h

/-- One level's domain comparison is shift-invariant. -/
private theorem defeqDomain_shift (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d)
    {fvs : List Expr} {ty₁ ty₂ dom₂ : Expr} (hfv : ∀ v ∈ fvs, WScoped d v)
    (hwt₁ : WScoped d ty₁) (hwd : WScoped d dom₂) :
    defeqDomain r (d + 1) (fvs.map (shiftFrom p)) (shiftFrom p ty₁)
        (shiftFrom p ty₂) (shiftFrom p dom₂) =
      defeqDomain r d fvs ty₁ ty₂ dom₂ := by
  unfold defeqDomain
  rw [shiftFrom_beq]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  rw [← shiftFrom_instantiateList]
  exact ih.defeq hpd (WScoped.instantiateList hfv 0 hwt₁) hwd

/-- The binder-telescope comparison is shift-invariant (by induction on
its descent budget). -/
private theorem defeqBinders_shift (henv : EnvWF env)
    (ih : ShiftClaims r) (lam : Bool) :
    ∀ (k : Nat) {p d : Nat}, p ≤ d → ∀ {fvs : List Expr} {ty₁ body₁ ty₂ body₂ : Expr},
      (∀ v ∈ fvs, WScoped d v) →
      WScoped d ty₁ → WScoped d body₁ → WScoped d ty₂ → WScoped d body₂ →
      defeqBinders mode r lam k (d + 1) (fvs.map (shiftFrom p))
          (shiftFrom p ty₁) (shiftFrom p body₁) (shiftFrom p ty₂) (shiftFrom p body₂) =
        defeqBinders mode r lam k d fvs ty₁ body₁ ty₂ body₂
  | k, p, d, hpd, fvs, ty₁, body₁, ty₂, body₂, hfv, hwt₁, hwb₁, hwt₂, hwb₂ => by
    rw [defeqBinders.eq_def, defeqBinders.eq_def]
    dsimp only
    have hD₂ : WScoped d (ty₂.instantiateList fvs) := WScoped.instantiateList hfv 0 hwt₂
    rw [← shiftFrom_instantiateList, defeqDomain_shift ih hpd hfv hwt₁ hD₂]
    refine bind_congr_eq rfl ?_
    intro bb _
    refine ite_congr' (fun _ => ?_) (fun _ => rfl)
    have hfv' : ∀ v ∈ Expr.fvar d (ty₂.instantiateList fvs) :: fvs, WScoped (d + 1) v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · simp only [WScoped]; exact ⟨Nat.lt_succ_self d, hD₂⟩
      · exact WScoped.mono (Nat.le_succ d) (hfv v hv)
    have hmap : Expr.fvar (d + 1) (shiftFrom p (ty₂.instantiateList fvs)) :: fvs.map (shiftFrom p) =
        (Expr.fvar d (ty₂.instantiateList fvs) :: fvs).map (shiftFrom p) := by
      rw [List.map_cons, shiftFrom_fvar_ge hpd]
    rw [hmap, binderPair?_shiftFrom]
    cases hlp : Expr.binderPair? lam body₁ body₂ with
    | none =>
      rw [← shiftFrom_instantiateList, ← shiftFrom_instantiateList]
      cases k <;> exact defeqBindersInner_shift henv ih lam hpd
        (WScoped.instantiateList hfv' 0 (WScoped.mono (Nat.le_succ d) hwb₁))
        (WScoped.instantiateList hfv' 0 (WScoped.mono (Nat.le_succ d) hwb₂))
    | some q =>
      obtain ⟨t₁, b₁, t₂, b₂⟩ := q
      cases k with
      | zero =>
        rw [← shiftFrom_instantiateList, ← shiftFrom_instantiateList]
        exact defeqBindersInner_shift henv ih lam hpd
          (WScoped.instantiateList hfv' 0 (WScoped.mono (Nat.le_succ d) hwb₁))
          (WScoped.instantiateList hfv' 0 (WScoped.mono (Nat.le_succ d) hwb₂))
      | succ k =>
        obtain ⟨rfl, rfl⟩ := Expr.binderPair?_some hlp
        obtain ⟨h₁, h₂⟩ := WScoped_binderOf hwb₁
        obtain ⟨h₃, h₄⟩ := WScoped_binderOf hwb₂
        dsimp only [Option.map_some]
        exact defeqBinders_shift henv ih lam k (by omega) hfv'
          (WScoped.mono (Nat.le_succ d) h₁) (WScoped.mono (Nat.le_succ d) h₂)
          (WScoped.mono (Nat.le_succ d) h₃) (WScoped.mono (Nat.le_succ d) h₄)

/-- The easy cases are shift-invariant. -/
private theorem quickDefEq_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {a b : Expr}
    (hwa : WScoped d a) (hwb : WScoped d b) :
    quickDefEq mode r (d + 1) (shiftFrom p a) (shiftFrom p b) =
      quickDefEq mode r d a b := by
  unfold quickDefEq
  rw [shiftFrom_beq]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  cases a <;> cases b <;>
    first
    | rfl
    | (simp only [shiftFrom_fvar]; done)
    | (simp only [shiftFrom_fvar]; rfl)
    | skip
  case forallE.forallE ty₁ body₁ ty₂ body₂ =>
    simp only [WScoped] at hwa hwb
    simp only [shiftFrom]
    have h := defeqBinders_shift (mode := mode) henv ih false bindersFuel hpd (fvs := []) (by simp)
      hwa.1 hwa.2 hwb.1 hwb.2
    simp only [List.map_nil] at h
    rw [h]
  case lam.lam ty₁ body₁ ty₂ body₂ =>
    simp only [WScoped] at hwa hwb
    simp only [shiftFrom]
    have h := defeqBinders_shift (mode := mode) henv ih true bindersFuel hpd (fvs := []) (by simp)
      hwa.1 hwa.2 hwb.1 hwb.2
    simp only [List.map_nil] at h
    rw [h]

/-- Offsets are shift-invariant. -/
private theorem defeqOffset_shift
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {a b : Expr}
    (hwa : WScoped d a) (hwb : WScoped d b) :
    defeqOffset r (d + 1) (shiftFrom p a) (shiftFrom p b) =
      defeqOffset r d a b := by
  unfold defeqOffset
  rw [isNatZero_shiftFrom, isNatZero_shiftFrom, isLit_shiftFrom, isLit_shiftFrom,
    natPred?_shiftFrom, natPred?_shiftFrom]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  cases hx : a.natPred? <;> cases hy : b.natPred? <;> try rfl
  rename_i x y
  simp only [Option.map_some]
  refine bind_congr_eq (ih.defeq hpd (natPred?_WScoped hx hwa)
    (natPred?_WScoped hy hwb)) ?_
  intro v _
  rfl

/-- `try_unfold_proj_app` commutes with the shift. -/
private theorem tryUnfoldProjApp_shift
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {e : Expr}
    (hw : WScoped d e) :
    tryUnfoldProjApp r (d + 1) (shiftFrom p e) =
      (tryUnfoldProjApp r d e).map (Option.map (shiftFrom p)) := by
  unfold tryUnfoldProjApp
  rw [headIsProj_shiftFrom]
  refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
  refine bind_rel (shiftFrom p) _ (ih.whnfCore hpd hw) ?_
  intro e' _
  rw [shiftFrom_beq]
  exact ite_rel _ (fun _ => rfl) (fun _ => rfl)

/-- The end of a step commutes with the shift. -/
private theorem deltaQuick_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {a b : Expr}
    (hwa : WScoped d a) (hwb : WScoped d b) :
    deltaQuick mode r (d + 1) (shiftFrom p a) (shiftFrom p b) =
      (deltaQuick mode r d a b).map (DeltaStep.mapE (shiftFrom p)) := by
  unfold deltaQuick
  refine bind_rel_eq _ (quickDefEq_shift henv ih hpd hwa hwb) ?_
  intro o _
  match o with
  | none => rfl
  | some true => rfl
  | some false => rfl

/-- The scoping of the step's and the loop's pairs. -/
private theorem lazyDeltaStep_WScoped (henv : EnvWF env) (hs : CoreFns.Scoped r)
    {d : Nat} {a b a' b' : Expr}
    (h : lazyDeltaStep mode r env d a b = .ok (.cont a' b'))
    (hwa : WScoped d a) (hwb : WScoped d b) : WScoped d a' ∧ WScoped d b' :=
  lazyDeltaStep_pres (WScoped d) (fun hu hx => unfoldDefinition_WScoped henv hu hx)
    hs.wsCore h hwa hwb

private theorem lazyDeltaReduction_WScoped (henv : EnvWF env) (hs : CoreFns.Scoped r)
    {d n : Nat}
    {a b a₁ b₁ : Expr}
    (h : lazyDeltaReduction mode eager r env d n a b =
      .ok (.unknown a₁ b₁))
    (hwa : WScoped d a) (hwb : WScoped d b) : WScoped d a₁ ∧ WScoped d b₁ :=
  lazyDeltaReduction_pres (WScoped d) (fun hu hx => unfoldDefinition_WScoped henv hu hx)
    hs.wsCore n h hwa hwb

/-- One unfolding put through the cheap `whnfCore`, then the step's end,
commutes with the shift. -/
private theorem unfoldQuickL_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {a b : Expr}
    (hwa : WScoped d a) (hwb : WScoped d b) :
    (match unfoldDefinition env (shiftFrom p a) with
      | some a₂ => do
        let a₃ ← r.whnfCore true (d + 1) a₂
        deltaQuick mode r (d + 1) a₃ (shiftFrom p b)
      | none => pure .unknown) =
    (match unfoldDefinition env a with
      | some a₂ => do
        let a₃ ← r.whnfCore true d a₂
        deltaQuick mode r d a₃ b
      | none => pure .unknown).map (DeltaStep.mapE (shiftFrom p)) := by
  rw [unfoldDefinition_shiftFrom henv]
  cases hu : unfoldDefinition env a with
  | none => rfl
  | some a₂ =>
    simp only [Option.map_some]
    have hwa₂ := unfoldDefinition_WScoped henv hu hwa
    refine bind_rel (shiftFrom p) _ (ih.whnfCore hpd hwa₂) ?_
    intro a₃ ha₃
    exact deltaQuick_shift henv ih hpd (ih.wsCore ha₃ hwa₂) hwb

private theorem unfoldQuickR_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {a b : Expr}
    (hwa : WScoped d a) (hwb : WScoped d b) :
    (match unfoldDefinition env (shiftFrom p b) with
      | some b₂ => do
        let b₃ ← r.whnfCore true (d + 1) b₂
        deltaQuick mode r (d + 1) (shiftFrom p a) b₃
      | none => pure .unknown) =
    (match unfoldDefinition env b with
      | some b₂ => do
        let b₃ ← r.whnfCore true d b₂
        deltaQuick mode r d a b₃
      | none => pure .unknown).map (DeltaStep.mapE (shiftFrom p)) := by
  rw [unfoldDefinition_shiftFrom henv]
  cases hu : unfoldDefinition env b with
  | none => rfl
  | some b₂ =>
    simp only [Option.map_some]
    have hwb₂ := unfoldDefinition_WScoped henv hu hwb
    refine bind_rel (shiftFrom p) _ (ih.whnfCore hpd hwb₂) ?_
    intro b₃ hb₃
    exact deltaQuick_shift henv ih hpd hwa (ih.wsCore hb₃ hwb₂)

/-- One lazy-delta step commutes with the shift. -/
private theorem lazyDeltaStep_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {a b : Expr}
    (hwa : WScoped d a) (hwb : WScoped d b) :
    lazyDeltaStep mode r env (d + 1) (shiftFrom p a) (shiftFrom p b) =
      (lazyDeltaStep mode r env d a b).map
        (DeltaStep.mapE (shiftFrom p)) := by
  unfold lazyDeltaStep
  rw [unfoldableHead_shiftFrom, unfoldableHead_shiftFrom]
  cases hda : unfoldableHead env a <;> cases hdb : unfoldableHead env b <;> dsimp only
  · rfl
  · refine bind_rel (Option.map (shiftFrom p)) _ (tryUnfoldProjApp_shift ih hpd hwa) ?_
    intro o ho
    cases o with
    | some a₂ =>
      simp only [Option.map_some]
      have hwa₂ : WScoped d a₂ := by
        simp only [tryUnfoldProjApp, Bind.bind, Except.bind] at ho
        split at ho
        · cases hw : r.whnfCore false d a with
          | error err => rw [hw] at ho; exact nomatch ho
          | ok x =>
          rw [hw] at ho
          dsimp only at ho
          split at ho
          · simp [pure, Except.pure] at ho
          · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at ho
            subst ho
            exact ih.wsCore hw hwa
        · simp [pure, Except.pure] at ho
      exact deltaQuick_shift henv ih hpd hwa₂ hwb
    | none => exact unfoldQuickR_shift henv ih hpd hwa hwb
  · refine bind_rel (Option.map (shiftFrom p)) _ (tryUnfoldProjApp_shift ih hpd hwb) ?_
    intro o ho
    cases o with
    | some b₂ =>
      simp only [Option.map_some]
      have hwb₂ : WScoped d b₂ := by
        simp only [tryUnfoldProjApp, Bind.bind, Except.bind] at ho
        split at ho
        · cases hw : r.whnfCore false d b with
          | error err => rw [hw] at ho; exact nomatch ho
          | ok x =>
          rw [hw] at ho
          dsimp only at ho
          split at ho
          · simp [pure, Except.pure] at ho
          · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at ho
            subst ho
            exact ih.wsCore hw hwb
        · simp [pure, Except.pure] at ho
      exact deltaQuick_shift henv ih hpd hwa hwb₂
    | none => exact unfoldQuickL_shift henv ih hpd hwa hwb
  · rw [headHint_shiftFrom, headHint_shiftFrom]
    refine ite_rel _ (fun _ => unfoldQuickL_shift henv ih hpd hwa hwb) (fun _ => ?_)
    refine ite_rel _ (fun _ => unfoldQuickR_shift henv ih hpd hwa hwb) (fun _ => ?_)
    rw [sameConstHeads_shiftFrom]
    have hsp : ∀ g : Bool,
        (if g then defeqSpine r env (d + 1) (shiftFrom p a)
          (shiftFrom p b) else pure false) =
        (if g then defeqSpine r env d a b else pure false) := by
      intro g
      cases g
      · rfl
      · exact defeqSpine_shift henv ih hpd hwa hwb
    refine bind_rel_eq _ (hsp _) ?_
    intro bb _
    refine ite_rel _ (fun _ => rfl) (fun _ => ?_)
    rw [unfoldDefinition_shiftFrom henv, unfoldDefinition_shiftFrom henv]
    cases hua : unfoldDefinition env a <;> cases hub : unfoldDefinition env b <;>
      simp only [Option.map_some, Option.map_none] <;> try rfl
    rename_i a₂ b₂
    have hwa₂ := unfoldDefinition_WScoped henv hua hwa
    have hwb₂ := unfoldDefinition_WScoped henv hub hwb
    refine bind_rel (shiftFrom p) _ (ih.whnfCore hpd hwa₂) ?_
    intro a₃ ha₃
    refine bind_rel (shiftFrom p) _ (ih.whnfCore hpd hwb₂) ?_
    intro b₃ hb₃
    exact deltaQuick_shift henv ih hpd (ih.wsCore ha₃ hwa₂)
      (ih.wsCore hb₃ hwb₂)

/-- The lazy-delta loop commutes with the shift, by induction on its
own step budget. -/
private theorem lazyDeltaReduction_shift (henv : EnvWF env)
    (ih : ShiftClaims r) :
    ∀ (n : Nat) {p d : Nat}, p ≤ d → ∀ {a b : Expr}, WScoped d a → WScoped d b →
      lazyDeltaReduction mode eager r env (d + 1) n (shiftFrom p a)
          (shiftFrom p b) =
        (lazyDeltaReduction mode eager r env d n a b).map
          (LazyRes.mapE (shiftFrom p)) := by
  intro n
  induction n with
  | zero => intro p d _ a b _ _; rfl
  | succ n ihN =>
  intro p d hpd a b hwa hwb
  simp only [lazyDeltaReduction]
  refine bind_rel_eq _ (defeqOffset_shift ih hpd hwa hwb) ?_
  intro o _
  cases o with
  | some v => rfl
  | none =>
  dsimp only
  simp only [hasFvar_shiftFrom]
  refine bind_rel (Option.map (shiftFrom p)) _ (reduceNatIf_shift henv ih hpd hwa _) ?_
  intro oa hoa
  cases oa with
  | some a₂ =>
    simp only [Option.map_some]
    have hwa₂ : WScoped d a₂ := by
      rcases reduceNat_inv (reduceNatIf_some hoa) with ⟨k, rfl⟩ | ⟨bn, rfl⟩ <;>
        simp [WScoped]
    refine bind_rel id _ ?_ (fun v _ => rfl)
    rw [ih.defeq hpd hwa₂ hwb]
    cases r.defeq d a₂ b <;> rfl
  | none =>
  dsimp only
  refine bind_rel (Option.map (shiftFrom p)) _ (reduceNatIf_shift henv ih hpd hwb _) ?_
  intro ob hob
  cases ob with
  | some b₂ =>
    simp only [Option.map_some]
    have hwb₂ : WScoped d b₂ := by
      rcases reduceNat_inv (reduceNatIf_some hob) with ⟨k, rfl⟩ | ⟨bn, rfl⟩ <;>
        simp [WScoped]
    refine bind_rel id _ ?_ (fun v _ => rfl)
    rw [ih.defeq hpd hwa hwb₂]
    cases r.defeq d a b₂ <;> rfl
  | none =>
  dsimp only
  refine bind_rel (DeltaStep.mapE (shiftFrom p)) _
    (lazyDeltaStep_shift henv ih hpd hwa hwb) ?_
  intro st hst
  cases st with
  | cont a' b' =>
    obtain ⟨hwa', hwb'⟩ := lazyDeltaStep_WScoped henv ih.toScoped hst hwa hwb
    exact ihN hpd hwa' hwb'
  | eq => rfl
  | diff => rfl
  | unknown => rfl

/-- `lazy_delta_proj_reduction` is shift-invariant. -/
private theorem lazyDeltaProjReduction_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {sn : Name} {i : Nat} :
    ∀ (n : Nat) {p d : Nat}, p ≤ d → ∀ {a b : Expr}, WScoped d a → WScoped d b →
      lazyDeltaProjReduction mode r env (d + 1) sn i n
          (shiftFrom p a) (shiftFrom p b) =
        lazyDeltaProjReduction mode r env d sn i n a b := by
  intro n
  induction n with
  | zero => intro p d _ a b _ _; rfl
  | succ n ihN =>
  intro p d hpd a b hwa hwb
  simp only [lazyDeltaProjReduction]
  refine bind_congr (DeltaStep.mapE (shiftFrom p))
    (lazyDeltaStep_shift henv ih hpd hwa hwb) ?_
  intro st hst
  have hpc : ∀ {x : Expr}, WScoped d x → ∀ {o : Option Expr},
      reduceProjCore mode r env d sn i x = .ok o →
      ∀ {m : Expr}, o = some m → WScoped d m := by
    intro x hx o ho m hm
    subst hm
    exact reduceProjCore_pres (WScoped d) (fun hx => hx.getAppArgs)
      (fun h hx => ih.wsWhnf h hx)
      (fun s _ => strLitToConstructor_WScoped s d) (fun b _ => byteLitToConstructor_WScoped b d) ho hx
  cases st
  case cont a' b' =>
    obtain ⟨hwa', hwb'⟩ := lazyDeltaStep_WScoped henv ih.toScoped hst hwa hwb
    exact ihN hpd hwa' hwb'
  case eq => rfl
  all_goals
    simp only [DeltaStep.mapE]
    refine bind_congr (Option.map (shiftFrom p)) (reduceProjCore_shift henv ih hpd hwa) ?_
    intro ox hox
    cases ox with
    | none => exact ih.defeq hpd hwa hwb
    | some x =>
    simp only [Option.map_some]
    refine bind_congr (Option.map (shiftFrom p)) (reduceProjCore_shift henv ih hpd hwb) ?_
    intro oy hoy
    cases oy with
    | none => exact ih.defeq hpd hwa hwb
    | some y => exact ih.defeq hpd (hpc hwa hox rfl) (hpc hwb hoy rfl)

/-- The proj/proj check is shift-invariant. -/
private theorem defeqProjPair_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {a b : Expr}
    (hwa : WScoped d a) (hwb : WScoped d b) :
    defeqProjPair mode r env (d + 1) (shiftFrom p a)
        (shiftFrom p b) =
      defeqProjPair mode r env d a b := by
  unfold defeqProjPair
  cases a with
  | proj s₁ i₁ e₁ =>
    cases b with
    | proj s₂ i₂ e₂ =>
      simp only [WScoped] at hwa hwb
      exact ite_congr' (fun _ => lazyDeltaProjReduction_shift henv ih _ hpd hwa hwb)
        (fun _ => rfl)
    | fvar => first | rfl | (rw [shiftFrom_fvar]; try rfl)
    | _ => rfl
  | fvar => first | rfl | (rw [shiftFrom_fvar]; try rfl)
  | _ => rfl

/-- The stuck comparison is shift-invariant. -/
private theorem defeqStuck_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {wa wb : Expr}
    (hwwa : WScoped d wa) (hwwb : WScoped d wb) :
    defeqStuck mode r env (d + 1) (shiftFrom p wa)
        (shiftFrom p wb) =
      defeqStuck mode r env d wa wb := by
  unfold defeqStuck
  have hstuck : stuckIrrel mode r env (d + 1) (shiftFrom p wa)
      (shiftFrom p wb) = stuckIrrel mode r env d wa wb :=
    stuckIrrel_shift henv ih hpd hwwa hwwb
  cases wa <;> cases wb <;>
    try (first
      | exact hstuck
      | (try simp only [shiftFrom_fvar] at hstuck
         simp only [shiftFrom_fvar]
         exact hstuck))
  case lit.app l f x =>
    simp only [WScoped] at hwwb
    cases l with
    | strVal str =>
      cases f <;>
        try (first
          | exact hstuck
          | (simp only [shiftFrom_app, shiftFrom_fvar] at hstuck ⊢
             exact hstuck))
      case const cn cus =>
      refine ite_congr' (fun _ => ?_) (fun _ => hstuck)
      have hres := ih.defeq (p := p) hpd
        (strLitToConstructor_WScoped str d)
        (show WScoped d (Expr.app (.const cn cus) x) by
          simp only [WScoped]; exact ⟨trivial, hwwb.2⟩)
      rw [strLitToConstructor_shiftFrom] at hres
      exact hres
    | natVal nn =>
      cases f <;>
        try (first
          | exact hstuck
          | (simp only [shiftFrom_app, shiftFrom_fvar] at hstuck ⊢
             exact hstuck))
    | byteArrayVal bb =>
      cases f <;>
        try (first
          | exact hstuck
          | (simp only [shiftFrom_app, shiftFrom_fvar] at hstuck ⊢
             exact hstuck))
  case app.lit f x l =>
    simp only [WScoped] at hwwa
    cases l with
    | strVal str =>
      cases f <;>
        try (first
          | exact hstuck
          | (simp only [shiftFrom_app, shiftFrom_fvar] at hstuck ⊢
             exact hstuck))
      case const cn cus =>
      refine ite_congr' (fun _ => ?_) (fun _ => hstuck)
      have hres := ih.defeq (p := p) hpd
        (show WScoped d (Expr.app (.const cn cus) x) by
          simp only [WScoped]; exact ⟨trivial, hwwa.2⟩)
        (strLitToConstructor_WScoped str d)
      rw [strLitToConstructor_shiftFrom] at hres
      exact hres
    | natVal nn =>
      cases f <;>
        try (first
          | exact hstuck
          | (simp only [shiftFrom_app, shiftFrom_fvar] at hstuck ⊢
             exact hstuck))
    | byteArrayVal bb =>
      cases f <;>
        try (first
          | exact hstuck
          | (simp only [shiftFrom_app, shiftFrom_fvar] at hstuck ⊢
             exact hstuck))
  case fvar.fvar idx₁ ty₁ idx₂ ty₂ =>
    simp only [shiftFrom_fvar] at hstuck ⊢
    rw [shiftIdx_beq]
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case const.const n us n' us' =>
    refine ite_congr' (fun _ => ?_) (fun _ => hstuck)
    refine bind_congr_eq rfl ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case app.app f₁ a₁ f₂ a₂ =>
    -- spine-wise congruence (task #106): one head comparison and the
    -- argument lists pairwise, all shift-invariant
    have hwa' : WScoped d (Expr.app f₁ a₁) := hwwa
    have hwb' : WScoped d (Expr.app f₂ a₂) := hwwb
    simp only [shiftFrom_app] at hstuck ⊢
    have hargs₁ : (Expr.app (shiftFrom p f₁) (shiftFrom p a₁)).getAppArgs
        = (Expr.app f₁ a₁).getAppArgs.map (shiftFrom p) :=
      getAppArgs_shiftFrom (.app f₁ a₁)
    have hargs₂ : (Expr.app (shiftFrom p f₂) (shiftFrom p a₂)).getAppArgs
        = (Expr.app f₂ a₂).getAppArgs.map (shiftFrom p) :=
      getAppArgs_shiftFrom (.app f₂ a₂)
    have hfn₁ : (Expr.app (shiftFrom p f₁) (shiftFrom p a₁)).getAppFn
        = shiftFrom p (Expr.app f₁ a₁).getAppFn :=
      getAppFn_shiftFrom (.app f₁ a₁)
    have hfn₂ : (Expr.app (shiftFrom p f₂) (shiftFrom p a₂)).getAppFn
        = shiftFrom p (Expr.app f₂ a₂).getAppFn :=
      getAppFn_shiftFrom (.app f₂ a₂)
    rw [hargs₁, hargs₂, List.length_map, List.length_map, hfn₁, hfn₂]
    refine ite_congr' (fun _ => ?_) (fun _ => hstuck)
    refine bind_congr_eq (ih.defeq hpd hwa'.getAppFn hwb'.getAppFn) ?_
    intro b₁ _
    refine ite_congr' (fun _ => ?_) (fun _ => hstuck)
    refine bind_congr_eq
      (defEqList_shift henv ih hpd hwa'.getAppArgs hwb'.getAppArgs) ?_
    intro b₂ _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case lam.fvar ty1 body1 ix tt =>
    simp only [WScoped] at hwwa
    have he := etaCert_shift (mode := mode) henv ih hpd hwwa.1 hwwa.2 hwwb
    try simp only [shiftFrom_fvar] at he
    try simp only [shiftFrom_fvar] at hstuck
    try simp only [shiftFrom_fvar]
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case lam.sort ty1 body1 u =>
    simp only [WScoped] at hwwa
    have he := etaCert_shift (mode := mode) henv ih hpd hwwa.1 hwwa.2 hwwb
    try simp only [shiftFrom_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case lam.const ty1 body1 cn cus =>
    simp only [WScoped] at hwwa
    have he := etaCert_shift (mode := mode) henv ih hpd hwwa.1 hwwa.2 hwwb
    try simp only [shiftFrom_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case lam.app ty1 body1 ff aa =>
    simp only [WScoped] at hwwa
    have he := etaCert_shift (mode := mode) henv ih hpd hwwa.1 hwwa.2 hwwb
    try simp only [shiftFrom_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case lam.forallE ty1 body1 fty fbody =>
    simp only [WScoped] at hwwa
    have he := etaCert_shift (mode := mode) henv ih hpd hwwa.1 hwwa.2 hwwb
    try simp only [shiftFrom_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case lam.lit ty1 body1 ll =>
    simp only [WScoped] at hwwa
    have he := etaCert_shift (mode := mode) henv ih hpd hwwa.1 hwwa.2 hwwb
    try simp only [shiftFrom_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case lam.proj ty1 body1 ps pi2 pe2 =>
    simp only [WScoped] at hwwa
    have he := etaCert_shift (mode := mode) henv ih hpd hwwa.1 hwwa.2 hwwb
    try simp only [shiftFrom_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case fvar.lam ix tt ty2 body2 =>
    simp only [WScoped] at hwwb
    have he := etaCert_shift (mode := mode) henv ih hpd hwwb.1 hwwb.2 hwwa
    try simp only [shiftFrom_fvar] at he
    try simp only [shiftFrom_fvar] at hstuck
    try simp only [shiftFrom_fvar]
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case sort.lam u ty2 body2 =>
    simp only [WScoped] at hwwb
    have he := etaCert_shift (mode := mode) henv ih hpd hwwb.1 hwwb.2 hwwa
    try simp only [shiftFrom_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case const.lam cn cus ty2 body2 =>
    simp only [WScoped] at hwwb
    have he := etaCert_shift (mode := mode) henv ih hpd hwwb.1 hwwb.2 hwwa
    try simp only [shiftFrom_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case app.lam ff aa ty2 body2 =>
    simp only [WScoped] at hwwb
    have he := etaCert_shift (mode := mode) henv ih hpd hwwb.1 hwwb.2 hwwa
    try simp only [shiftFrom_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case forallE.lam fty fbody ty2 body2 =>
    simp only [WScoped] at hwwb
    have he := etaCert_shift (mode := mode) henv ih hpd hwwb.1 hwwb.2 hwwa
    try simp only [shiftFrom_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case lit.lam ll ty2 body2 =>
    simp only [WScoped] at hwwb
    have he := etaCert_shift (mode := mode) henv ih hpd hwwb.1 hwwb.2 hwwa
    try simp only [shiftFrom_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case proj.lam ps pi2 pe2 ty2 body2 =>
    simp only [WScoped] at hwwb
    have he := etaCert_shift (mode := mode) henv ih hpd hwwb.1 hwwb.2 hwwa
    try simp only [shiftFrom_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)

/-- The lazy comparison commutes with the shift. -/
private theorem defeqLazy_shift (henv : EnvWF env)
    (ih : ShiftClaims r) {p d : Nat} (hpd : p ≤ d) {a b : Expr}
    (hwa : WScoped d a) (hwb : WScoped d b) :
    defeqLazy mode eager r env (d + 1) (shiftFrom p a)
        (shiftFrom p b) =
      defeqLazy mode eager r env d a b := by
  unfold defeqLazy
  refine bind_congr_eq (quickDefEq_shift henv ih hpd hwa hwb) ?_
  intro o₀ _
  cases o₀ with
  | some v => rfl
  | none =>
  dsimp only
  refine bind_congr_eq (propIrrel_shift henv ih hpd hwa hwb) ?_
  rintro rpi -
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr _ (ih.whnfCore hpd hwa) ?_
  intro wa hwa'
  refine bind_congr _ (ih.whnfCore hpd hwb) ?_
  intro wb hwb'
  have hwwa : WScoped d wa := ih.wsCore hwa' hwa
  have hwwb : WScoped d wb := ih.wsCore hwb' hwb
  refine bind_congr_eq (quickDefEq_shift henv ih hpd hwwa hwwb) ?_
  intro o _
  cases o with
  | some v => rfl
  | none =>
  dsimp only
  refine bind_congr (LazyRes.mapE (shiftFrom p))
    (lazyDeltaReduction_shift henv ih _ hpd hwwa hwwb) ?_
  intro lr hlr
  cases lr with
  | verdict v => rfl
  | unknown a₁ b₁ =>
  obtain ⟨hwa₁, hwb₁⟩ := lazyDeltaReduction_WScoped henv ih.toScoped hlr hwwa hwwb
  simp only [LazyRes.mapE]
  refine bind_congr_eq (defeqProjPair_shift henv ih hpd hwa₁ hwb₁) ?_
  rintro rp -
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  rw [headIsProj_shiftFrom, headIsProj_shiftFrom]
  refine ite_congr' (fun _ => defeqStuck_shift henv ih hpd hwa₁ hwb₁) (fun _ => ?_)
  refine bind_congr _ (ih.whnfCore hpd hwa₁) ?_
  intro a₂ ha₂
  refine bind_congr _ (ih.whnfCore hpd hwb₁) ?_
  intro b₂ hb₂
  rw [shiftFrom_beq, shiftFrom_beq]
  exact ite_congr' (fun _ => defeqStuck_shift henv ih hpd hwa₁ hwb₁)
    (fun _ => ih.defeq hpd (ih.wsCore ha₂ hwa₁)
      (ih.wsCore hb₂ hwb₁))

private theorem defeq_step (henv : EnvWF env)
    (ih : ShiftClaims r) : DefEqShift (defeqBody mode eager r env) := by
  intro p d hpd a b hwa hwb
  simp only [defeqBody]
  rw [shiftFrom_beq]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  -- the constructor shortcut: its guards read the sides' fvar ranges and
  -- closed constructor applications, both shift-invariant
  rw [ctorTargetFor_shiftFrom, ctorTargetFor_shiftFrom]
  split
  · refine bind_congr (shiftFrom p) (ih.whnf hpd hwa) ?_
    intro w hw
    have hww : WScoped d w := ih.wsWhnf hw hwa
    rw [ctorHeadAgainst_shiftFrom]
    split
    · exact defeqLazy_shift henv ih hpd hww hwb
    · rfl
    · exact defeqLazy_shift henv ih hpd hwa hwb
  · split
    · refine bind_congr (shiftFrom p) (ih.whnf hpd hwb) ?_
      intro w hw
      have hww : WScoped d w := ih.wsWhnf hw hwb
      rw [ctorHeadAgainst_shiftFrom]
      split
      · exact defeqLazy_shift henv ih hpd hwa hww
      · rfl
      · exact defeqLazy_shift henv ih hpd hwa hwb
    · exact defeqLazy_shift henv ih hpd hwa hwb

end Helpers

/-! ## The knot

Fixpoint induction with the knot in view (`knot_induct_le`), one claim per
slot: the shift equation.  The equations relate two runs of the same slot
(`admissible_apply2_eq`/`3_eq`, the two-point admissibility of `KnotInduct`).
The scoping the walks read is not a claim of the induction: the approximation
lies below the knot, so its successes are the knot's, whose scoping is proved
already (`whnfCore_WScoped`, `whnf_WScoped`, `inferTypeCore_WScoped`,
`inferTypeIO_WScoped`). -/

/-- The claim at a term-valued slot of shape depth → term. -/
private theorem admissible_exprSlot :
    admissible (fun f : Nat → Expr → CheckM Expr => ExprShift f) :=
  admissible_pi _ fun p => admissible_pi _ fun d => admissible_pi _ fun _ =>
    admissible_pi _ fun e => admissible_pi _ fun _ =>
      admissible_apply2_eq (d + 1) d (shiftFrom p e) e _ (CheckM.map_bot (shiftFrom p))

/-- The claim at `whnfCore`'s slot (argument order of the knot:
depth, term, cheap flag). -/
private theorem admissible_whnfCoreSlot :
    admissible (fun wc : Nat → Expr → Bool → CheckM Expr =>
      WhnfCoreShift (fun c d e => wc d e c)) :=
  admissible_pi _ fun c => admissible_pi _ fun p => admissible_pi _ fun d =>
    admissible_pi _ fun _ => admissible_pi _ fun e => admissible_pi _ fun _ =>
      admissible_apply3_eq (d + 1) d (shiftFrom p e) e c c _ (CheckM.map_bot (shiftFrom p))

/-- The claim at a definitional-equality slot. -/
private theorem admissible_defeqSlot :
    admissible (fun f : Nat → Expr → Expr → CheckM Bool => DefEqShift f) :=
  admissible_pi _ fun p => admissible_pi _ fun d => admissible_pi _ fun _ =>
    admissible_pi _ fun a => admissible_pi _ fun b => admissible_pi _ fun _ =>
      admissible_pi _ fun _ =>
        admissible_apply3_eq (d + 1) d (shiftFrom p a) a (shiftFrom p b) b id rfl

/-- Below the knot, a record's slots preserve scoping: the knot's do. -/
private theorem CoreFns.Scoped.of_le {env : Env} (henv : EnvWF env) {r : CoreFns}
    (h : r ⊑ pureFns mode eager env) : CoreFns.Scoped r :=
  { wsCore := fun hx => whnfCore_WScoped henv (CheckM.ok_of_le (h.1 _ _ _) hx)
    wsWhnf := fun hx => whnf_WScoped henv (CheckM.ok_of_le (h.2.1 _ _) hx)
    wsInfer := fun hx => inferTypeCore_WScoped henv (CheckM.ok_of_le (h.2.2.1 _ _) hx)
    wsIO := fun hx => inferTypeIO_WScoped henv (CheckM.ok_of_le (h.2.2.2.2.2 _ _) hx) }

/-- The io view below the knot's io view: its `infer` slot is the io slot. -/
private theorem CoreFns.Scoped.of_le_io {env : Env} (henv : EnvWF env) {r : CoreFns}
    (h : r.ioView ⊑ (pureFns mode eager env).ioView) : CoreFns.Scoped r.ioView :=
  { wsCore := fun hx => whnfCore_WScoped henv (CheckM.ok_of_le (h.1 _ _ _) hx)
    wsWhnf := fun hx => whnf_WScoped henv (CheckM.ok_of_le (h.2.1 _ _) hx)
    wsInfer := fun hx => inferTypeIO_WScoped henv (CheckM.ok_of_le (h.2.2.1 _ _) hx)
    wsIO := fun hx => inferTypeIO_WScoped henv (CheckM.ok_of_le (h.2.2.2.2.2 _ _) hx) }

/-- The approximation record satisfies the claims when its slots do (its
scoping from lying below the knot). -/
private theorem knotRec_claims {wc : Bool → Nat → Expr → Bool → CheckM Expr}
    {io inf wh : Bool → Nat → Expr → CheckM Expr} {dq : Bool → Nat → Expr → Expr → CheckM Bool}
    (hwc : ∀ eager, WhnfCoreShift (fun c d e => wc eager d e c))
    (hio : ∀ eager, ExprShift (io eager)) (hdq : ∀ eager, DefEqShift (dq eager))
    (hinf : ∀ eager, ExprShift (inf eager)) (hwh : ∀ eager, ExprShift (wh eager))
    (hs : CoreFns.Scoped (knotRec wc io dq inf wh eager)) :
    ShiftClaims (knotRec wc io dq inf wh eager) :=
  { toScoped := hs, whnfCore := hwc eager, whnf := hwh eager, infer := hinf eager,
    defeq := hdq eager, defeqE := hdq true, inferIO := hio eager }

/-- **The bisimulation**: every entry point of the knot commutes with
the fvar shift. -/
theorem shiftClaims {env : Env} (henv : EnvWF env) (eager : Bool) :
    ShiftClaims (pureFns mode eager env) := by
  have h := knot_induct_le mode env
    (fun _ wc => WhnfCoreShift (fun c d e => wc d e c)) (fun _ f => ExprShift f)
    (fun _ f => ExprShift f) (fun _ f => ExprShift f) (fun _ dq => DefEqShift dq)
    (fun _ => admissible_whnfCoreSlot) (fun _ => admissible_exprSlot)
    (fun _ => admissible_exprSlot) (fun _ => admissible_exprSlot) (fun _ => admissible_defeqSlot)
    (fun _ _ _ _ _ hwc hio hdq hinf hwh hle eager => whnfCore_step henv
      (knotRec_claims hwc hio hdq hinf hwh (.of_le henv (hle eager))))
    (fun _ _ _ _ _ hwc hio hdq hinf hwh hle eager => whnf_step henv
      (knotRec_claims hwc hio hdq hinf hwh (.of_le henv (hle eager))))
    (fun _ _ _ _ _ hwc hio hdq hinf hwh hle eager => infer_step henv
      (knotRec_claims hwc hio hdq hinf hwh (.of_le henv (hle eager))))
    (fun _ _ _ _ hwc hio hdq hwh hle eager => inferIO_step henv
      { toScoped := .of_le_io henv (hle eager), whnfCore := hwc eager, whnf := hwh eager,
        infer := hio eager, defeq := hdq eager, defeqE := hdq true, inferIO := hio eager })
    (fun _ _ _ _ _ hwc hio hdq hinf hwh hle eager => defeq_step henv
      (knotRec_claims hwc hio hdq hinf hwh (.of_le henv (hle eager))))
  exact knotRec_claims (fun e => (h e).1) (fun e => (h e).2.2.2.2) (fun e => (h e).2.2.2.1)
    (fun e => (h e).2.2.1) (fun e => (h e).2.1) (.of_le henv PartialOrder.rel_refl)

/-! ## Depth invariance -/

section DepthInv

variable {env : Env}

private theorem whnfCore_depth_succ (henv : EnvWF env)
    {d : Nat} {e : Expr} {c : Bool} (hw : WScoped d e) :
    whnfCore mode eager env (d + 1) e c = whnfCore mode eager env d e c := by
  have h : whnfCore mode eager env (d + 1) (shiftFrom d e) c =
      (whnfCore mode eager env d e c).map (shiftFrom d) :=
    (shiftClaims henv eager).whnfCore (Nat.le_refl d) hw
  rw [shiftFrom_eq_self hw.fvarsBelow] at h
  rw [h]
  cases hres : whnfCore mode eager env d e c with
  | error err => rfl
  | ok r =>
    simp [shiftFrom_eq_self (whnfCore_WScoped henv hres hw).fvarsBelow]

private theorem whnf_depth_succ (henv : EnvWF env)
    {d : Nat} {e : Expr} (hw : WScoped d e) :
    whnf mode eager env (d + 1) e = whnf mode eager env d e := by
  have h : whnf mode eager env (d + 1) (shiftFrom d e) =
      (whnf mode eager env d e).map (shiftFrom d) :=
    (shiftClaims henv eager).whnf (Nat.le_refl d) hw
  rw [shiftFrom_eq_self hw.fvarsBelow] at h
  rw [h]
  cases hres : whnf mode eager env d e with
  | error err => rfl
  | ok r =>
    simp [shiftFrom_eq_self (whnf_WScoped henv hres hw).fvarsBelow]

private theorem inferTypeCore_depth_succ (henv : EnvWF env)
    {d : Nat} {e : Expr} (hw : WScoped d e) :
    inferTypeCore mode eager env (d + 1) e = inferTypeCore mode eager env d e := by
  have h : inferTypeCore mode eager env (d + 1) (shiftFrom d e) =
      (inferTypeCore mode eager env d e).map (shiftFrom d) :=
    (shiftClaims henv eager).infer (Nat.le_refl d) hw
  rw [shiftFrom_eq_self hw.fvarsBelow] at h
  rw [h]
  cases hres : inferTypeCore mode eager env d e with
  | error err => rfl
  | ok r =>
    simp [shiftFrom_eq_self
      (inferTypeCore_WScoped henv hres hw).fvarsBelow]

private theorem isDefEqCore_depth_succ (henv : EnvWF env)
    {d : Nat} {a b : Expr} (hwa : WScoped d a) (hwb : WScoped d b) :
    isDefEqCore mode eager env (d + 1) a b = isDefEqCore mode eager env d a b := by
  have h := (shiftClaims (mode := mode) henv eager).defeq (Nat.le_refl d) hwa hwb
  rwa [shiftFrom_eq_self hwa.fvarsBelow, shiftFrom_eq_self hwb.fvarsBelow]
    at h

private theorem whnfCore_depth_le (henv : EnvWF env)
    {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) {e : Expr} {c : Bool} (hw : WScoped d₁ e) :
    whnfCore mode eager env d₂ e c = whnfCore mode eager env d₁ e c := by
  obtain ⟨k, rfl⟩ : ∃ k, d₂ = d₁ + k := ⟨d₂ - d₁, by omega⟩
  clear hle
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show d₁ + (k + 1) = (d₁ + k) + 1 from rfl,
      whnfCore_depth_succ henv (hw.mono (by omega)), ih]

private theorem whnf_depth_le (henv : EnvWF env)
    {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) {e : Expr} (hw : WScoped d₁ e) :
    whnf mode eager env d₂ e = whnf mode eager env d₁ e := by
  obtain ⟨k, rfl⟩ : ∃ k, d₂ = d₁ + k := ⟨d₂ - d₁, by omega⟩
  clear hle
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show d₁ + (k + 1) = (d₁ + k) + 1 from rfl,
      whnf_depth_succ henv (hw.mono (by omega)), ih]

private theorem inferTypeCore_depth_le (henv : EnvWF env)
    {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) {e : Expr} (hw : WScoped d₁ e) :
    inferTypeCore mode eager env d₂ e = inferTypeCore mode eager env d₁ e := by
  obtain ⟨k, rfl⟩ : ∃ k, d₂ = d₁ + k := ⟨d₂ - d₁, by omega⟩
  clear hle
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show d₁ + (k + 1) = (d₁ + k) + 1 from rfl,
      inferTypeCore_depth_succ henv (hw.mono (by omega)), ih]

private theorem isDefEqCore_depth_le (henv : EnvWF env)
    {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) {a b : Expr} (hwa : WScoped d₁ a)
    (hwb : WScoped d₁ b) :
    isDefEqCore mode eager env d₂ a b = isDefEqCore mode eager env d₁ a b := by
  obtain ⟨k, rfl⟩ : ∃ k, d₂ = d₁ + k := ⟨d₂ - d₁, by omega⟩
  clear hle
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show d₁ + (k + 1) = (d₁ + k) + 1 from rfl,
      isDefEqCore_depth_succ henv (hwa.mono (by omega))
        (hwb.mono (by omega)), ih]

private theorem inferTypeIO_depth_succ (henv : EnvWF env)
    {d : Nat} {e : Expr} (hw : WScoped d e) :
    inferTypeIO mode eager env (d + 1) e = inferTypeIO mode eager env d e := by
  have h : inferTypeIO mode eager env (d + 1) (shiftFrom d e) =
      (inferTypeIO mode eager env d e).map (shiftFrom d) :=
    (shiftClaims henv eager).inferIO (Nat.le_refl d) hw
  rw [shiftFrom_eq_self hw.fvarsBelow] at h
  rw [h]
  cases hres : inferTypeIO mode eager env d e with
  | error err => rfl
  | ok r =>
    simp [shiftFrom_eq_self
      (inferTypeIO_WScoped henv hres hw).fvarsBelow]

private theorem inferTypeIO_depth_le (henv : EnvWF env)
    {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) {e : Expr} (hw : WScoped d₁ e) :
    inferTypeIO mode eager env d₂ e = inferTypeIO mode eager env d₁ e := by
  obtain ⟨k, rfl⟩ : ∃ k, d₂ = d₁ + k := ⟨d₂ - d₁, by omega⟩
  clear hle
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show d₁ + (k + 1) = (d₁ + k) + 1 from rfl,
      inferTypeIO_depth_succ henv (hw.mono (by omega)), ih]

/-- **Depth invariance of head normalization**: `whnfCore`'s result
does not depend on the ambient binder depth, for inputs well-scoped at
both depths. -/
theorem whnfCore_depth_inv (henv : EnvWF env)
    {d₁ d₂ : Nat} {e : Expr} {c : Bool} (h₁ : e.wscopedB d₁ = true)
    (h₂ : e.wscopedB d₂ = true) :
    whnfCore mode eager env d₁ e c = whnfCore mode eager env d₂ e c := by
  rcases Nat.le_total d₁ d₂ with hle | hle
  · exact (whnfCore_depth_le henv hle (WScoped.of_wscopedB h₁)).symm
  · exact whnfCore_depth_le henv hle (WScoped.of_wscopedB h₂)

/-- **Depth invariance of the reduction loop**. -/
theorem whnf_depth_inv (henv : EnvWF env)
    {d₁ d₂ : Nat} {e : Expr} (h₁ : e.wscopedB d₁ = true)
    (h₂ : e.wscopedB d₂ = true) :
    whnf mode eager env d₁ e = whnf mode eager env d₂ e := by
  rcases Nat.le_total d₁ d₂ with hle | hle
  · exact (whnf_depth_le henv hle (WScoped.of_wscopedB h₁)).symm
  · exact whnf_depth_le henv hle (WScoped.of_wscopedB h₂)

/-- **Depth invariance of inference**. -/
theorem inferTypeCore_depth_inv (henv : EnvWF env)
    {d₁ d₂ : Nat} {e : Expr} (h₁ : e.wscopedB d₁ = true)
    (h₂ : e.wscopedB d₂ = true) :
    inferTypeCore mode eager env d₁ e = inferTypeCore mode eager env d₂ e := by
  rcases Nat.le_total d₁ d₂ with hle | hle
  · exact (inferTypeCore_depth_le henv hle
      (WScoped.of_wscopedB h₁)).symm
  · exact inferTypeCore_depth_le henv hle (WScoped.of_wscopedB h₂)

/-- **Depth invariance of the io inference slot** (task #172 B4). -/
theorem inferTypeIO_depth_inv (henv : EnvWF env)
    {d₁ d₂ : Nat} {e : Expr} (h₁ : e.wscopedB d₁ = true)
    (h₂ : e.wscopedB d₂ = true) :
    inferTypeIO mode eager env d₁ e = inferTypeIO mode eager env d₂ e := by
  rcases Nat.le_total d₁ d₂ with hle | hle
  · exact (inferTypeIO_depth_le henv hle
      (WScoped.of_wscopedB h₁)).symm
  · exact inferTypeIO_depth_le henv hle (WScoped.of_wscopedB h₂)

/-- **Depth invariance of definitional equality**. -/
theorem isDefEqCore_depth_inv (henv : EnvWF env)
    {d₁ d₂ : Nat} {a b : Expr} (ha₁ : a.wscopedB d₁ = true)
    (hb₁ : b.wscopedB d₁ = true) (ha₂ : a.wscopedB d₂ = true)
    (hb₂ : b.wscopedB d₂ = true) :
    isDefEqCore mode eager env d₁ a b = isDefEqCore mode eager env d₂ a b := by
  rcases Nat.le_total d₁ d₂ with hle | hle
  · exact (isDefEqCore_depth_le henv hle (WScoped.of_wscopedB ha₁)
      (WScoped.of_wscopedB hb₁)).symm
  · exact isDefEqCore_depth_le henv hle (WScoped.of_wscopedB ha₂)
      (WScoped.of_wscopedB hb₂)

end DepthInv

end ConLeche
