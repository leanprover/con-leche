module

public import ConLeche.Cached.LoopSpec
public import ConLeche.Kernel.CheckMOrder

@[expose] public section

/-!
# The record of the cached core's entry points, and its order

`CoreFnsC` is to the cached core what `CoreFns` is to the pure one: the entry points the bodies
call.  The order on it is pointwise over the flat order of `CheckM`
(`ConLeche/Kernel/CheckMOrder.lean`), so the cached knot (`ConLeche/Cached/CoreC.lean`) is tied by
`partial_fixpoint`, with no fuel.

**A `class`, for the compiler alone.**  Nothing is found by instance resolution, and every body
takes its record explicitly.  The compiler specialises a function to a value of a class type even
where that value mentions variables (here the knot's address: mode, index, flag), and to no other
record.  So the knot's bodies (all `@[specialize]`) compile to functions that call one another
and the entry points directly: no record is built and nothing is called through a closure.
-/

namespace ConLeche.Cached
open Lean.Order

/-- The entry points of the cached core. -/
class CoreFnsC where
  whnfCore : CoreAt → Nat → Expr → CheckCM Expr
  whnf : Nat → Expr → CheckCM Expr
  whnfIn : Nat → Expr → CheckCM Expr
  whnfRule : Nat → Expr → CheckCM Expr
  infer : Bool → Nat → Expr → CheckCM Expr
  defeq : Nat → Expr → Expr → CheckCM Bool
  defeqE : Nat → Expr → Expr → CheckCM Bool

/-- The record as a nested `PProd` of its slots. -/
abbrev CoreFnsC.Tup := ((CoreAt → Nat → Expr → CheckCM Expr) ×'
    (Nat → Expr → CheckCM Expr) ×' (Nat → Expr → CheckCM Expr) ×' (Nat → Expr → CheckCM Expr) ×'
    (Bool → Nat → Expr → CheckCM Expr) ×'
    (Nat → Expr → Expr → CheckCM Bool) ×' (Nat → Expr → Expr → CheckCM Bool))

def CoreFnsC.toTup (r : CoreFnsC) : CoreFnsC.Tup :=
  ⟨r.whnfCore, r.whnf, r.whnfIn, r.whnfRule, r.infer, r.defeq, r.defeqE⟩

@[instance_reducible] def CoreFnsC.order : PartialOrder CoreFnsC where
  rel r s := r.toTup ⊑ s.toTup
  rel_refl := PartialOrder.rel_refl
  rel_trans h₁ h₂ := PartialOrder.rel_trans h₁ h₂
  rel_antisymm {r s} h₁ h₂ := by
    have := PartialOrder.rel_antisymm h₁ h₂
    cases r; cases s; cases this; rfl
attribute [instance] CoreFnsC.order

section
variable {γ : Sort u} [PartialOrder γ]

@[partial_fixpoint_monotone]
theorem CoreFnsC.monotone_mk
    (a : γ → CoreAt → Nat → Expr → CheckCM Expr) (b c d : γ → Nat → Expr → CheckCM Expr)
    (e : γ → Bool → Nat → Expr → CheckCM Expr) (f g : γ → Nat → Expr → Expr → CheckCM Bool)
    (ha : monotone a) (hb : monotone b) (hc : monotone c) (hd : monotone d)
    (he : monotone e) (hf : monotone f) (hg : monotone g) :
    monotone (fun x => (CoreFnsC.mk (a x) (b x) (c x) (d x) (e x) (f x) (g x) : CoreFnsC)) :=
  fun _ _ h => ⟨ha _ _ h, hb _ _ h, hc _ _ h, hd _ _ h, he _ _ h, hf _ _ h, hg _ _ h⟩

variable (r : γ → CoreFnsC) (hr : monotone r)
include hr

@[partial_fixpoint_monotone]
theorem CoreFnsC.monotone_whnfCore (c d e) : monotone (fun x => (r x).whnfCore c d e) :=
  monotone_apply e _ (monotone_apply d _ (monotone_apply c _ fun _ _ h => (hr _ _ h).1))
@[partial_fixpoint_monotone]
theorem CoreFnsC.monotone_whnf (d e) : monotone (fun x => (r x).whnf d e) :=
  monotone_apply e _ (monotone_apply d _ fun _ _ h => (hr _ _ h).2.1)
@[partial_fixpoint_monotone]
theorem CoreFnsC.monotone_whnfIn (d e) : monotone (fun x => (r x).whnfIn d e) :=
  monotone_apply e _ (monotone_apply d _ fun _ _ h => (hr _ _ h).2.2.1)
@[partial_fixpoint_monotone]
theorem CoreFnsC.monotone_whnfRule (d e) : monotone (fun x => (r x).whnfRule d e) :=
  monotone_apply e _ (monotone_apply d _ fun _ _ h => (hr _ _ h).2.2.2.1)
@[partial_fixpoint_monotone]
theorem CoreFnsC.monotone_infer (i d e) : monotone (fun x => (r x).infer i d e) :=
  monotone_apply e _ (monotone_apply d _ (monotone_apply i _ fun _ _ h => (hr _ _ h).2.2.2.2.1))
@[partial_fixpoint_monotone]
theorem CoreFnsC.monotone_defeq (d a b) : monotone (fun x => (r x).defeq d a b) :=
  monotone_apply b _ (monotone_apply a _ (monotone_apply d _
    fun _ _ h => (hr _ _ h).2.2.2.2.2.1))
@[partial_fixpoint_monotone]
theorem CoreFnsC.monotone_defeqE (d a b) : monotone (fun x => (r x).defeqE d a b) :=
  monotone_apply b _ (monotone_apply a _ (monotone_apply d _
    fun _ _ h => (hr _ _ h).2.2.2.2.2.2))

end

/-! ## The operations on the state that take a computation -/

section
variable {γ : Sort u} [PartialOrder γ]

@[partial_fixpoint_monotone]
theorem outsideM.monotone {α : Type} (x : γ → CheckCM α) (h : monotone x) :
    monotone (fun c => outsideM (x c)) := by
  unfold outsideM
  repeat' (first | assumption | exact monotone_apply _ _ h | monotonicity)

@[partial_fixpoint_monotone]
theorem inBodyM.monotone (v : Option Nat) (x : γ → CheckCM Expr) (h : monotone x) :
    monotone (fun c => inBodyM v (x c)) := by
  unfold inBodyM
  repeat' (first | assumption | exact monotone_apply _ _ h | monotonicity)

@[partial_fixpoint_monotone]
theorem ifHypsM.monotone {α : Type} (x : γ → Unit → CheckCM (Option α)) (h : monotone x) :
    monotone (fun c => ifHypsM (x c)) := by
  unfold ifHypsM
  repeat' (first | assumption | exact monotone_apply () _ h | monotonicity)

@[partial_fixpoint_monotone]
theorem withEagerMemos.monotone {α : Type} (eager : Bool) (x : γ → CheckCM α) (h : monotone x) :
    monotone (fun c => withEagerMemos eager (x c)) := by
  unfold withEagerMemos
  repeat' (first | assumption | exact monotone_apply _ _ h | monotonicity)

end

/-! ## Steps between related computations -/

/-- A bind is monotone in both of its parts. -/
theorem CheckCM.bind_le {α β : Type} {x y : CheckCM α} {f g : α → CheckCM β} (h : x ⊑ y)
    (hf : ∀ a, f a ⊑ g a) : x >>= f ⊑ y >>= g :=
  PartialOrder.rel_trans (MonoBind.bind_mono_left h) (MonoBind.bind_mono_right hf)

end ConLeche.Cached
