module

public import ConLeche.Kernel.Inductives.RecCheck
import ConLeche.Verify.Subst
import ConLeche.Verify.Abstract
import ConLeche.Verify.Shift
import ConLeche.Verify.AbstractRange
public import ConLeche.Verify.SubstFvars

public section

/-!
# The calls' syntactic tie to the walk's recorded normal forms

K.53′ (`targetCallOk`'s last step) compares, up to the free variables'
annotations (`Expr.eraseFVarTys`), the callee's major type under the
called field's telescope with the walk's RECORDED normal form of that
field (`NestCtorNf.ty`, read back, opened at the rule's field variables,
`targetFieldNfs`).  This file turns that comparison into facts about the
walk's own normal form:

* `Expr.eraseFVarTys_eq_iff` — the comparison IS erasure equality;
* `targetPiDomsWith_close` — the recorded telescope, read back and opened
  at the rule's fields, is the walk's normal forms with every hole, field
  and parameter variable moved at once (`Expr.substFvars`).
-/

namespace ConLeche

namespace Expr

/-! ## The comparison K.53′ runs up to -/

/-- **K.53′'s comparison is erasure equality.** -/
theorem eraseFVarTys_eq_iff : ∀ {a b : Expr}, a.eraseFVarTys = b.eraseFVarTys ↔ ErasedEq a b := by
  intro a
  induction a <;> intro b <;> cases b <;>
    simp_all [eraseFVarTys, replaceFVars, ErasedEq, and_comm, and_left_comm]

/-! ## Reading a closed telescope back and opening it -/

/-- One binder closed (`abstract1`), the holes replaced, reopened at `x`:
the variable is `x` itself. -/
theorem replaceFVars_abstract1_instantiate1 {f : Nat → Option Expr} {v : Nat}
    (hfv : f v = none) (hf : ∀ i y, f i = some y → y.looseBVarsBounded 0 = true) (x : Expr) :
    ∀ (T : Expr) (k : Nat), T.looseBVarsBounded k = true →
      ((T.abstract1 v k).replaceFVars f).instantiate1 x k
        = T.replaceFVars (fun i => if i = v then some x else f i) := by
  intro T
  induction T with
  | bvar j =>
    intro k hb
    simp only [looseBVarsBounded, decide_eq_true_eq] at hb
    simp only [abstract1, replaceFVars, instantiate1]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | fvar i ty _ =>
    intro k _
    by_cases hiv : i = v
    · subst hiv
      simp [abstract1, replaceFVars]
    · simp only [abstract1, ite_eq_right hiv, replaceFVars]
      cases hfi : f i with
      | none => simp
      | some y =>
        simp only [Option.getD_some]
        exact instantiate1_eq_self (looseBVarsBounded_mono (Nat.zero_le k) (hf i y hfi))
  | _ =>
    intro k hb
    simp only [looseBVarsBounded, Bool.and_eq_true, abstract1, replaceFVars, instantiate1] at hb ⊢ <;>
      grind

/-- Closing variable `d` commutes with a replacement that leaves `d` and the variables above `b`
alone and maps to terms below `b`. -/
theorem replaceFVars_abstract1 {g : Nat → Option Expr} {b d : Nat}
    (le : b ≤ d) (rest : ∀ i, b ≤ i → g i = none)
    (below : ∀ i x, g i = some x → x.fvarsBelow b) (e : Expr) :
    ∀ k, (e.abstract1 d k).replaceFVars g = (e.replaceFVars g).abstract1 d k := by
  induction e with
  | fvar i ty =>
    intro k
    by_cases hi : i = d
    · subst i
      rw [abstract1, ite_eq_left rfl, replaceFVars, replaceFVars, rest _ le, Option.getD_none]
      simp [abstract1]
    simp only [abstract1, ite_eq_right hi, replaceFVars]
    cases h : g i with
    | none => simp [abstract1, hi]
    | some x => exact (abstract1_eq_self (fvarsBelow_mono le (below i x h))).symm
  | _ => simp_all [abstract1, replaceFVars]

/-- A closed telescope under such a replacement: the binders and the body replaced. -/
theorem replaceFVars_closeTelescope {g : Nat → Option Expr} {bs : List Expr} {b d : Nat} {w : Expr}
    (le : b ≤ d) (rest : ∀ i, b ≤ i → g i = none)
    (below : ∀ i x, g i = some x → x.fvarsBelow b) :
    (closeTelescope bs d w).replaceFVars g =
      closeTelescope (bs.map (·.replaceFVars g)) d (w.replaceFVars g) := by
  induction bs generalizing d with
  | nil => rfl
  | cons a as ih =>
    simp only [closeTelescope, replaceFVars, List.map_cons,
      replaceFVars_abstract1 le rest below, ih (Nat.le_trans le (Nat.le_succ _))]

/-- A replacement distributes over an application spine. -/
theorem replaceFVars_mkAppN (g : Nat → Option Expr) (f : Expr) (as : List Expr) :
    (f.mkAppN as).replaceFVars g = (f.replaceFVars g).mkAppN (as.map (·.replaceFVars g)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

end Expr

open Expr in
/-- A telescope closed over well-scoped pieces is well scoped. -/
theorem closeTelescope_wscoped :
    ∀ (nds : List Expr) (i : Nat) (body : Expr),
      (∀ (k : Nat) (nd : Expr), nds[k]? = some nd → WScoped (i + k) nd) →
      WScoped (i + nds.length) body → WScoped i (closeTelescope nds i body) := by
  intro nds
  induction nds with
  | nil =>
    intro i body _ hb
    simpa [closeTelescope] using hb
  | cons dom bs ih =>
    intro i body h hb
    simp only [closeTelescope, WScoped]
    refine ⟨by simpa using h 0 _ rfl, WScoped.abstract1 0 (ih (i + 1) body
      (fun k nd hk => ?_) ?_)⟩
    · have := h (k + 1) nd (by simpa using hk)
      rwa [show i + (k + 1) = i + 1 + k by omega] at this
    · rw [show i + 1 + bs.length = i + (List.length (dom :: bs)) by simp; omega]
      exact hb

/-- A closed telescope has no loose bound variable, when its domains and
body have none. -/
theorem closeTelescope_bounded :
    ∀ (nds : List Expr) (hi : Nat) (cur : Expr),
      (∀ nd ∈ nds, nd.looseBVarsBounded 0 = true) → cur.looseBVarsBounded 0 = true →
      (closeTelescope nds hi cur).looseBVarsBounded 0 = true
  | [], _, _, _, hc => hc
  | nd :: rest, hi, cur, hn, hc => by
    simp only [closeTelescope, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨hn _ List.mem_cons_self, looseBVarsBounded_abstract1 _ 0
      (closeTelescope_bounded rest (hi + 1) cur (fun x hx => hn x (List.mem_cons_of_mem _ hx)) hc)⟩

/-- The substitution a recorded telescope's `l`-th domain, opened at the
rule's fields `xs`, carries: the fields `hi ..< hi + l` to `xs`, the rest
as `f` (the read-back). -/
@[expose] def extendF (f : Nat → Option Expr) (hi : Nat) (xs : List Expr) : Nat → Option Expr :=
  fun i => if hi ≤ i ∧ i < hi + xs.length then xs[i - hi]? else f i

theorem targetPiDomsWith_length :
    ∀ (xs : List Expr) (e : Expr) (doms : List Expr), targetPiDomsWith xs e = some doms →
      doms.length = xs.length
  | [], _, doms, h => by simp only [targetPiDomsWith, Option.some.injEq] at h; subst h; rfl
  | x :: xs, e, doms, h => by
    match e, h with
    | .forallE d b, h =>
      simp only [targetPiDomsWith] at h
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [targetPiDomsWith_length xs _ r hr]

/-- **A recorded telescope, read back and opened at the rule's fields**
(`targetFieldNfs`'s opening of `NestCtorNf.ty`): its `l`-th domain is the
walk's `l`-th normal form with the read-back `f` and the first `l` fields
moved to the rule's. -/
theorem targetPiDomsWith_close :
    ∀ (nds : List Expr) (hi : Nat) (cur : Expr) (f : Nat → Option Expr)
      (fvs doms : List Expr),
      (∀ i, hi ≤ i → f i = none) → (∀ i y, f i = some y → y.looseBVarsBounded 0 = true) →
      (∀ x ∈ fvs, x.looseBVarsBounded 0 = true) →
      (∀ nd ∈ nds, nd.looseBVarsBounded 0 = true) → cur.looseBVarsBounded 0 = true →
      fvs.length ≤ nds.length →
      targetPiDomsWith fvs ((closeTelescope nds hi cur).replaceFVars f) = some doms →
      ∀ l d, doms[l]? = some d → ∃ nd : Expr, nds[l]? = some nd ∧
        d = nd.replaceFVars (extendF f hi (fvs.take l))
  | _, _, _, _, [], doms, _, _, _, _, _, _, h, l, d, hd => by
    simp only [targetPiDomsWith, Option.some.injEq] at h
    subst h; exact nomatch hd
  | [], _, _, _, _ :: _, _, _, _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | nd :: rest, hi, cur, f, x :: xs, doms, hf, hfc, hx, hn, hc, hlen, h, l, d, hd => by
    have hT : (closeTelescope rest (hi + 1) cur).looseBVarsBounded 0 = true :=
      closeTelescope_bounded rest (hi + 1) cur (fun y hy => hn y (List.mem_cons_of_mem _ hy)) hc
    simp only [closeTelescope, Expr.replaceFVars, targetPiDomsWith] at h
    rw [Expr.replaceFVars_abstract1_instantiate1 (hf hi (Nat.le_refl _)) hfc x _ 0 hT] at h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    cases l with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hd
      subst hd
      refine ⟨_, rfl, ?_⟩
      congr 1
      funext i
      simp only [extendF]
      split
      · rename_i h'; simp at h'; omega
      · rfl
    | succ l =>
      simp only [List.getElem?_cons_succ] at hd
      have hl : l < xs.length := by
        have := (List.getElem?_eq_some_iff.mp hd).1
        rw [targetPiDomsWith_length xs _ r hr] at this; exact this
      obtain ⟨nd', hnd', rfl⟩ := targetPiDomsWith_close rest (hi + 1) cur
        (fun i => if i = hi then some x else f i) xs r
        (fun i hi' => by rw [ite_eq_right (by omega)]; exact hf i (by omega))
        (fun i y hy => by
          by_cases hih : i = hi
          · rw [ite_eq_left hih] at hy; cases hy; exact hx _ List.mem_cons_self
          · rw [ite_eq_right hih] at hy; exact hfc i y hy)
        (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        (fun y hy => hn y (List.mem_cons_of_mem _ hy)) hc (by simpa using hlen) hr l d hd
      refine ⟨nd', by simpa using hnd', ?_⟩
      congr 1
      funext i
      simp only [extendF, List.take_succ_cons, List.length_cons, List.length_take,
        Nat.min_eq_left (Nat.le_of_lt hl)]
      by_cases h1 : i = hi
      · subst h1
        have e1 : (i ≤ i ∧ i < i + (l + 1)) := ⟨Nat.le_refl _, by omega⟩
        have e2 : ¬ (i + 1 ≤ i ∧ i < i + 1 + l) := by omega
        simp [e1, e2]
      · by_cases h2 : hi + 1 ≤ i ∧ i < hi + 1 + l
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
          obtain ⟨k, rfl⟩ : ∃ k, i = hi + 1 + k := ⟨i - (hi + 1), by omega⟩
          rw [show hi + 1 + k - (hi + 1) = k by omega, show hi + 1 + k - hi = k + 1 by omega]
          rfl
        · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right (by omega)]


/-! ## One substitution for the read-back and the renaming -/

namespace Expr

/-- **The read-back as a parallel substitution**: below `b`, replacing the
mapped variables (keeping the others, up to their annotations) is
`substFvars` at a substitution agreeing with it. -/
theorem replaceFVars_erasedEq_substFvars {g : Nat → Option Expr} {b D : Nat} {s : Nat → Expr}
    (hs : ∀ v, v < b → ∀ ty, ErasedEq ((g v).getD (.fvar v ty)) (s v)) :
    ∀ (X : Expr), X.fvarsBelow b → ErasedEq (X.replaceFVars g) (substFvars b D s X) := by
  intro X
  induction X with
  | fvar i ty _ =>
    intro h
    simp only [fvarsBelow] at h
    simp only [replaceFVars, substFvars, ite_eq_left h]
    exact hs i h ty
  | _ => simp only [fvarsBelow, replaceFVars, substFvars, ErasedEq] at * <;> grind

/-- `substFvars` keeps erasure equality. -/
theorem ErasedEq.substFvars {b D : Nat} {s : Nat → Expr} :
    ∀ {x y : Expr}, ErasedEq x y → ErasedEq (Expr.substFvars b D s x) (Expr.substFvars b D s y) := by
  intro x
  induction x with
  | fvar i ty _ =>
    intro y h
    cases y <;> simp only [ErasedEq] at h
    subst h
    by_cases hi : i < b
    · simp only [Expr.substFvars, ite_eq_left hi]; exact ErasedEq.rfl _
    · simp only [Expr.substFvars, ite_eq_right hi]; simp [ErasedEq]
  | _ =>
    intro y h
    cases y <;> simp only [ErasedEq] at h <;> simp only [Expr.substFvars, ErasedEq] <;> grind

end Expr

/-- The domains `targetPiDomsWith` reads at the variables of an opening are their annotations. -/
theorem targetPiDomsWith_openPisAtFvars {n d : Nat} {e : Expr} {vs : List Expr} {body : Expr}
    (op : openPisAtFvars n e d = some (vs, body)) :
    targetPiDomsWith vs e = some (vs.map Expr.fvarTypeD) := by
  induction n generalizing e d vs with
  | zero =>
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at op
    obtain ⟨rfl, rfl⟩ := op
    rfl
  | succ n ih =>
    cases e <;> simp only [openPisAtFvars, reduceCtorEq] at op
    split at op
    · rename_i _ _ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj op)
      simp [targetPiDomsWith, ih h, Expr.fvarTypeD]
    exact nomatch op

end ConLeche
