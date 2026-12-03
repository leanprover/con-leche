module

public import ConLeche.IsModel
public import ConLeche.Model.RuleEqsSound
import ConLeche.Semantics.EvalGen

public section

/-!
# The ι equations read through the constructor, on values (task #643)

`RuleHolds` states a rule's ι equation over the stream recursor's binders, with the fields'
domains read through the constructor in de Bruijn form (`iotaPartsAt`: the constructor's type
past its parameters, instantiated at the prefix's first variables); the generator states its
rules over the class's constructor telescope `tyD` in free-variable form (`instPisWith` at the
class's parameters).  This module reads the two alike on values.

* `forallBinders_apply` — `ForallBinders` at a fit of its binders (the converse of
  `forallBinders_of_fits`);
* `ctorFields_tele` — the fields' telescope read through the constructor at a prefix spine `xs`
  is the class's constructor telescope at the parameters' values `xs.take cnP`.
-/

namespace ConLeche.Unique

open ConLeche.SetTheory ConLeche.Sem ConLeche.SetModel ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Expr Name Level BVarIdx ForallBinders push ρ₀ σ₀)

universe u

variable {V : Type u} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-- **`ForallBinders` at a fit of its binders**: the converse of `forallBinders_of_fits`. -/
theorem forallBinders_apply {P : (BVarIdx → V) → Prop} (B : Expr) :
    ∀ (ds : List Expr) (ρ : BVarIdx → V), ForallBinders V M φ ds ρ P →
      ∀ vs, FitsS (evalTele M φ σ₀ ds.length ρ (ds.foldr .forallE B)) vs → P (pushList vs ρ)
  | [], _, h, [], _ => h
  | _ :: ds, ρ, h, x :: vs, hf => by
    simp only [List.length_cons, List.foldr_cons, evalTele, FitsS_cons] at hf
    exact forallBinders_apply B ds (push x ρ) (h x hf.1) vs hf.2
  | _ :: _, _, _, [], hf => by simp only [List.length_cons, List.foldr_cons, evalTele] at hf; exact hf.elim

/-- **The fields read through the constructor are the class's constructor telescope** (plain
rule): the constructor type `T` past its `cnP` parameters, instantiated at the prefix's first
`cnP` variables (`iotaPartsAt`'s `fieldDoms` over its conclusion), read at a prefix spine `xs`,
has the value telescope of `T` instantiated at closed parameters `ds` (`instPisWith`, the
generator's `tyD`) whose values are `xs.take cnP`. -/
theorem ctorFields_tele (σ : Nat → V) {T body concl tyD : Expr} {ds : List Expr}
    {cnP nF rP : Nat} {xs : List V}
    (hT0 : T.looseBVarsBounded 0 = true) (hs : (T.stripPis (cnP + nF)).isSome = true)
    {pds : List Expr} (hb : T.stripPis cnP = some (pds, body)) (hcr : cnP ≤ rP)
    (hxl : xs.length = rP)
    {fds : List Expr}
    (hfd : (body.instantiateLift ((List.range cnP).map fun i => Expr.bvar (rP - 1 - i)).reverse
      0).stripPis nF = some (fds, concl))
    (hds : ConLeche.instPisWith ds T = some tyD) (hdl : ds.length = cnP)
    (hdb : ∀ a ∈ ds, a.looseBVarsBounded 0 = true)
    (hdv : ds.map (eval M φ σ ρ₀) = xs.take cnP) :
    evalTele M φ σ nF (pushList xs ρ₀) (fds.foldr .forallE concl) =
      evalTele M φ σ nF ρ₀ tyD := by
  obtain ⟨hTeq, hpl⟩ := stripPis_eq_foldr cnP hb
  obtain ⟨hfeq, -⟩ := stripPis_eq_foldr nF hfd
  have hbs : (body.stripPis nF).isSome = true := by
    rw [hTeq, ← hpl, stripPis_foldr_add] at hs
    simpa using hs
  have hbB : body.looseBVarsBounded cnP = true := by
    have := looseBVarsBounded_foldr_body pds (hTeq ▸ hT0); simpa [hpl] using this
  rw [← hfeq, evalTele_instantiateLift _ nF body 0 _ hbs]
  rw [(evalTele_instPisWith σ ds ρ₀ nF hds hdb (by rw [hdl]; exact hs)).1, hdv, hdl,
    show piBody cnP T = body by rw [hTeq, ← hpl, piBody_foldr]]
  refine evalTele_congr_ρ nF hbs hbB fun j hj => ?_
  have e1 : pushList (xs.take cnP) ρ₀ j = xs[cnP - 1 - j]'(by omega) := by
    have := pushList_rev (xs.take cnP) ρ₀ (n := cnP) (by simp; omega) (cnP - 1 - j) (by omega)
    rw [show cnP - 1 - (cnP - 1 - j) = j by omega] at this
    rw [this, List.getElem_take]
  rw [e1]
  simp only [ilV, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.add_zero, List.length_reverse,
    List.length_map, List.length_range, hj, ↓reduceDIte, List.getElem_reverse, List.getElem_map,
    List.getElem_range, eval_bvar]
  exact pushList_rev xs ρ₀ hxl (cnP - 1 - j) (by omega)

/-- A list's applications on values. -/
theorem eval_mkAppN_appList (σ : Nat → V) (ρ : BVarIdx → V) (f : Expr) (as : List Expr) :
    eval M φ σ ρ (Expr.mkAppN f as) = appList (eval M φ σ ρ f) (as.map (eval M φ σ ρ)) := by
  rw [eval_mkAppN]
  unfold appList
  rw [List.foldl_map]

/-- **A rule's ι equation on values** (`iotaEqMk`, the shape `RuleHolds` reads) at a prefix spine
`xs` and fields `fs`: the left-hand side is the recursor at its own levels applied to `xs`, the
indices' values and the constructor at `us` applied to the parameters' values (in the prefix's
context) and `fs`; the right-hand side is the closed rule applied to `xs` and `fs`. -/
theorem iotaEqMk_eval (σ : Nat → V) (cv : ConLeche.ConstantVal) (rP : Nat) (pre : List Expr)
    (rl : ConLeche.RecRule) (pt : ConLeche.IotaParts) {xs fs : List V} (hxl : xs.length = rP)
    (hfl : fs.length = rl.nfields) (hrb : rl.rhs.looseBVarsBounded 0 = true) :
    eval M φ σ (pushList (xs ++ fs) ρ₀) (ConLeche.iotaEqMk cv rP pre rl pt).lhs =
      appList (M cv.name (cv.levelParams.map fun n => Level.eval φ (.param n)))
        (xs ++ pt.idx.map (eval M φ σ (pushList (xs ++ fs) ρ₀)) ++
          [appList (M rl.ctor (pt.us.map (Level.eval φ)))
            (pt.params.map (eval M φ σ (pushList xs ρ₀)) ++ fs)]) ∧
    eval M φ σ (pushList (xs ++ fs) ρ₀) (ConLeche.iotaEqMk cv rP pre rl pt).rhs =
      appList (eval M φ σ ρ₀ rl.rhs) (xs ++ fs) := by
  have hxs : ((List.range rP).map fun i => Expr.bvar (rP + rl.nfields - 1 - i)).map
      (eval M φ σ (pushList (xs ++ fs) ρ₀)) = xs := by
    refine map_eval_bvars _ _ _ hxl fun i hi => ?_
    have := pushList_rev (xs ++ fs) ρ₀ (n := rP + rl.nfields) (by simp [hxl, hfl]) i (by omega)
    rw [this, List.getElem_append_left]
  have hfs : ((List.range rl.nfields).map fun j => Expr.bvar (rl.nfields - 1 - j)).map
      (eval M φ σ (pushList (xs ++ fs) ρ₀)) = fs := by
    refine map_eval_bvars _ _ _ hfl fun i hi => ?_
    rw [pushList_append, pushList_rev fs _ hfl i hi]
  have hps : (pt.params.map (·.liftLooseBVars rl.nfields 0)).map
      (eval M φ σ (pushList (xs ++ fs) ρ₀)) = pt.params.map (eval M φ σ (pushList xs ρ₀)) := by
    rw [List.map_map]
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply]
    rw [eval_liftLooseBVars, pushList_append]
    congr 1; funext i
    simp only [liftV, Nat.not_lt_zero, ↓reduceIte]
    rw [pushList_ge _ _ _ (by omega), hfl, Nat.add_sub_cancel]
  constructor
  · simp only [ConLeche.iotaEqMk]
    rw [eval_mkAppN_appList, List.map_append, List.map_append, hxs, List.map_singleton,
      eval_mkAppN_appList, List.map_append, hps, hfs, eval_const, eval_const, List.map_map]
    rfl
  · simp only [ConLeche.iotaEqMk]
    rw [eval_mkAppN_appList, List.map_append, hxs, hfs,
      eval_congr_ρ (k := 0) hrb fun i hi => absurd hi (Nat.not_lt_zero _)]

end ConLeche.Unique
