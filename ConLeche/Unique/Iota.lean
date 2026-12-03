module

import ConLeche.IsModel
import ConLeche.Model.RuleEqsSound
public import ConLeche.Semantics.EvalGen
import ConLeche.Model.IotaReadSem
public import ConLeche.Verify.Inductives.IotaRead
import ConLeche.Verify.InstLevels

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

/-- A term without free variables reads none. -/
theorem fvarsBelow_zero_of_noFvar : ∀ {e : Expr}, e.hasFvar = false → Expr.fvarsBelow 0 e := by
  intro e
  induction e <;> simp_all [Expr.fvarsBelow, Expr.hasFvar]

/-- **The fields read through the constructor are the class's constructor telescope** (plain
rule): the constructor type `T` past its `cnP` parameters, instantiated at the prefix's first
`cnP` variables (`iotaPartsAt`'s `fieldDoms` over its conclusion), read at a prefix spine `xs`,
has the value telescope of `T` instantiated at closed parameters `ds` (`instPisWith`, the
generator's `tyD`) whose values are `xs.take cnP`. -/
theorem ctorFields_tele (σ σ' : Nat → V) {T body concl tyD : Expr} {ds : List Expr}
    {cnP nF rP : Nat} {xs : List V}
    (hT0 : T.looseBVarsBounded 0 = true) (hTf : T.hasFvar = false) (hs : (T.stripPis (cnP + nF)).isSome = true)
    {pds : List Expr} (hb : T.stripPis cnP = some (pds, body)) (hcr : cnP ≤ rP)
    (hxl : xs.length = rP)
    {fds : List Expr}
    (hfd : (body.instantiateLift ((List.range cnP).map fun i => Expr.bvar (rP - 1 - i)).reverse
      0).stripPis nF = some (fds, concl))
    (hds : ConLeche.instPisWith ds T = some tyD) (hdl : ds.length = cnP)
    (hdb : ∀ a ∈ ds, a.looseBVarsBounded 0 = true)
    (hdv : ds.map (eval M φ σ ρ₀) = xs.take cnP) :
    evalTele M φ σ' nF (pushList xs ρ₀) (fds.foldr .forallE concl) =
      evalTele M φ σ nF ρ₀ tyD := by
  obtain ⟨hTeq, hpl⟩ := stripPis_eq_foldr cnP hb
  obtain ⟨hfeq, -⟩ := stripPis_eq_foldr nF hfd
  have hbs : (body.stripPis nF).isSome = true := by
    rw [hTeq, ← hpl, stripPis_foldr_add] at hs
    simpa using hs
  have hbB : body.looseBVarsBounded cnP = true := by
    have := looseBVarsBounded_foldr_body pds (hTeq ▸ hT0); simpa [hpl] using this
  have hbf : Expr.fvarsBelow 0 body := fvarsBelow_zero_of_noFvar (hasFvar_foldr_body pds (hTeq ▸ hTf))
  rw [← hfeq, evalTele_instantiateLift _ nF body 0 _ hbs,
    evalTele_congr_σ (d := 0) (σ' := σ) (fun _ h => absurd h (Nat.not_lt_zero _)) nF _ hbf]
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

/-- **A fit of the constructor's field domains is a fit of the stream's**, where they are equal
up to equivalent levels (`fitsS_lvlEq`'s converse: the values are one). -/
theorem fitsS_lvlEq_rev {σ : Nat → V} : ∀ (ds' ds : List Expr) (b' b : Expr) {ρ : BVarIdx → V}
    {vs : List V}, ConLeche.listRel Expr.lvlEq ds' ds = true →
    FitsS (evalTele M φ σ ds.length ρ (ds.foldr .forallE b)) vs →
    FitsS (evalTele M φ σ ds'.length ρ (ds'.foldr .forallE b')) vs
  | [], [], _, _, _, [], _, _ => trivial
  | [], [], _, _, _, _ :: _, _, h => nomatch h
  | _ :: _, _ :: _, _, _, _, [], _, h => nomatch h
  | d' :: ds', d :: ds, b', b, ρ, x :: vs, hr, h => by
    simp only [ConLeche.listRel, Bool.and_eq_true] at hr
    simp only [List.length_cons, List.foldr_cons, evalTele, FitsS_cons] at h ⊢
    rw [eval_lvlEq _ _ ρ hr.1]
    exact ⟨h.1, fitsS_lvlEq_rev ds' ds b' b hr.2 h.2⟩
  | [], _ :: _, _, _, _, _, hr, _ | _ :: _, [], _, _, _, _, hr, _ => by
    simp [ConLeche.listRel] at hr

/-- **A plain rule's ι equation, read through its constructor, at a prefix spine and the class's
fields** (a fit of the constructor's field domains is one of the stream's, `hfit`): `RuleHolds`' binders over the stream's parts `p'`,
whose indices, levels and parameters are the constructor's (`p`, `ruleReadsB_inv`), are fitted by
a prefix spine `xs` and fields `fs` of the class's constructor telescope `tyD` (the constructor
type instantiated at closed parameters `ds` whose values are `xs.take cnP`); the equation then
reads on values. -/
theorem ruleHolds_ctor (σ : Nat → V) {cv cvj : ConLeche.ConstantVal} {cnP mI rP : Nat}
    {rl : ConLeche.RecRule} {pre : List Expr} {p' p : ConLeche.IotaParts}
    (hp : ConLeche.iotaPartsAt cvj cnP mI rP rl = some p) (hplain : rl.fire = .plain)
    (hidx : p'.idx = p.idx) (hus : p'.us = p.us) (hps : p'.params = p.params)
    {xs : List V}
    (hfit : ∀ (b b' : Expr) (vs : List V),
      FitsS (evalTele M φ σ₀ p.fieldDoms.length (pushList xs ρ₀) (p.fieldDoms.foldr .forallE b)) vs →
      FitsS (evalTele M φ σ₀ p'.fieldDoms.length (pushList xs ρ₀) (p'.fieldDoms.foldr .forallE b')) vs)
    (hH : ForallBinders V M φ (pre ++ p'.fieldDoms) ρ₀ fun ρ =>
      eval M φ σ₀ ρ (ConLeche.iotaEqMk cv rP pre rl p').lhs =
        eval M φ σ₀ ρ (ConLeche.iotaEqMk cv rP pre rl p').rhs)
    (hT0 : cvj.type.looseBVarsBounded 0 = true) (hTf : cvj.type.hasFvar = false)
    (hs : (cvj.type.stripPis (cnP + rl.nfields)).isSome = true)
    {tyD : Expr} {ds : List Expr} (hds : ConLeche.instPisWith ds cvj.type = some tyD)
    (hdb : ∀ a ∈ ds, a.looseBVarsBounded 0 = true) (hrb : rl.rhs.looseBVarsBounded 0 = true)
    {fs : List V} (hxl : xs.length = rP) (B : Expr)
    (hx : FitsS (evalTele M φ σ₀ pre.length ρ₀ (pre.foldr .forallE B)) xs)
    (hdv : ds.map (eval M φ σ ρ₀) = xs.take cnP) (hdl : ds.length = cnP)
    (hfs : FitsS (evalTele M φ σ rl.nfields ρ₀ tyD) fs) :
    appList (M cv.name (cv.levelParams.map fun n => Level.eval φ (.param n)))
        (xs ++ p.idx.map (eval M φ σ₀ (pushList (xs ++ fs) ρ₀)) ++
          [appList (M rl.ctor (p.us.map (Level.eval φ))) (xs.take cnP ++ fs)]) =
      appList (eval M φ σ₀ ρ₀ rl.rhs) (xs ++ fs) := by
  obtain ⟨pd, ctorBody, concl, hcb, hfdS, hplen, -, hpp⟩ := ConLeche.iotaPartsAt_inv hp
  have hlv : rl.ctorLevels cvj.levelParams = cvj.levelParams.map .param := by
    unfold ConLeche.RecRule.ctorLevels; rw [hplain]
  rw [hlv, Expr.instantiateLevelParams_self] at hcb
  have hip : rl.iotaParams rP cnP = (List.range (min cnP rP)).map fun i => .bvar (rP - 1 - i) := by
    unfold ConLeche.RecRule.iotaParams; rw [hplain]
  have hcr : cnP ≤ rP := by
    have := hplen; rw [hip, List.length_map, List.length_range] at this; omega
  rw [hip, Nat.min_eq_left hcr] at hfdS
  have hfl : fs.length = rl.nfields := hfs.length_eq
  have htele := ctorFields_tele σ σ₀ hT0 hTf hs hcb hcr hxl hfdS hds hdl hdb hdv
  rw [← htele] at hfs
  obtain ⟨lhs, rhs, he', he⟩ := ConLeche.iotaEqMk_sides cv rP pre rl hidx hus hps
  rw [he'] at hH
  have hvf : FitsS (evalTele M φ σ₀ (pre ++ p'.fieldDoms).length ρ₀
      ((pre ++ p'.fieldDoms).foldr .forallE B)) (xs ++ fs) := by
    refine (fitsS_foldr_append pre _ B ρ₀ xs fs ?_).mpr ⟨?_, ?_⟩
    · have := hx.length_eq; simpa using this
    · rw [evalTele_foldr_body pre _ B]; exact hx
    · obtain ⟨-, hl⟩ := stripPis_eq_foldr _ hfdS
      exact hfit concl B fs (fitsS_len hl.symm hfs)
  have hP := forallBinders_apply B _ ρ₀ hH (xs ++ fs) hvf
  have hE := iotaEqMk_eval σ₀ cv rP pre rl p hxl (by omega) hrb (M := M) (φ := φ)
  rw [he] at hE
  have hpv : p.params.map (eval M φ σ₀ (pushList xs ρ₀)) = xs.take cnP := by
    rw [hpp, hip, Nat.min_eq_left hcr]
    refine map_eval_bvars _ _ _ (by simp; omega) fun i hi => ?_
    rw [pushList_rev xs ρ₀ hxl i (by omega), List.getElem_take]
  rw [hpv] at hE
  rw [← hE.1, ← hE.2, hP]

end ConLeche.Unique
